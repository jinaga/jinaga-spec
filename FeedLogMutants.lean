import JinagaSpec.FeedLogCases

/-!
# Mutants of the merged feed-log append (jinaga-spec#158)

The plausible wrong versions of `State.step` (`JinagaSpec/FeedLog.lean`), as
one machine with a flag per mistake. With no flag set it answers every case
as `State.step` does, which the vector generator checks. Each flag names the
theorem of `Proofs/FeedLog.lean` it breaks:

- `unlockBeforeCommit`: the lock is released once the writer has read `W`,
  before its insert commits (an advisory lock released early). The next writer
  reads the committed `W` and takes the same positions. Breaks `reach_dense`
  (positions unique) and `delivered`.
- `publishAtBegin`: `W` is committed when positions are allocated, before the
  tuples commit. Breaks `no_late_publication` and `delivered`.
- `sequence`: positions come from a sequence, taken without the lock and not
  rolled back, and a commit moves `W` up to its own last position
  (jinaga-server#203's commit-order hole). Breaks `no_late_publication`
  (commit order) and `reach_dense` (a rollback leaves a gap).
- `twoStatements`: a reader reads the rows in one statement and `W` in a
  later one. Breaks `reach_caught`.
- `noDedup`: no unique key on the tuple. Breaks `reach_tup_nodup`, so a tuple
  is delivered twice.
- `noTombstone`: a removal marks only a row already inserted. Breaks
  `remove_stable`, so a tuple removed before its insert is delivered.

And of `State158.step`, the rolling upgrade (`upgradeMutants`):

- `unguarded`: the merged writer appends at `W + 1` and sets `N = W + 1`
  whatever is reserved. Breaks `inv158_reach` (two rows at one position), so
  a reader's bookmark passes a tuple it never receives.
-/
namespace JinagaSpec.FeedLog

structure Mutant where
  unlockBeforeCommit : Bool := false
  publishAtBegin : Bool := false
  sequence : Bool := false
  twoStatements : Bool := false
  noDedup : Bool := false
  noTombstone : Bool := false

/-- Whether the mutant allocates positions when the writer begins, rather
than as the transaction commits. -/
def Mutant.early (m : Mutant) : Bool := m.unlockBeforeCommit || m.publishAtBegin || m.sequence

structure MState where
  db : Db := {}
  /-- The sequence's last value. -/
  seq : Nat := 0
  lock : Option Nat := none
  /-- Each writer in flight: the position before its first, and its tuples. -/
  inflight : List (Nat × Nat × List Nat) := []
  readers : Nat → Reader := fun _ => {}

/-- Insert the tuples at `base + 1, …`, skipping one already in the log, and
move `W` up to the last. -/
def insertAt (d : Db) (base : Nat) (ts : List Nat) : Db :=
  { d with rows := placeRows d.rows (base + 1) ts, mark := max d.mark (base + ts.length) }

/-- `Db.append` with no unique key. -/
def appendNoDedup (d : Db) (ts : List Nat) : Db :=
  ts.foldl (fun d t => { d with mark := d.mark + 1, rows := d.rows ++ [⟨d.mark + 1, t⟩] }) d

def MState.view (m : Mutant) (s : MState) (rd : Reader) : Db :=
  match rd.snap with
  | some v => if m.twoStatements then { v with mark := s.db.mark } else v
  | none => s.db

def MState.answer (m : Mutant) (s : MState) : Event → Option (List Row × Nat)
  | .read r limit => some ((s.view m (s.readers r)).page (s.readers r).bookmark limit)
  | _ => none

def MState.step (m : Mutant) (s : MState) : Event → MState
  | .begin w ts =>
    if s.inflight.any (·.1 == w) then s
    else if m.sequence then
      { s with seq := s.seq + ts.length, inflight := s.inflight ++ [(w, s.seq, ts)] }
    else if s.lock.isSome then s
    else
      let lock := if m.unlockBeforeCommit then none else some w
      let db := if m.publishAtBegin then { s.db with mark := s.db.mark + ts.length } else s.db
      { s with lock, db, inflight := s.inflight ++ [(w, s.db.mark, ts)] }
  | .commit w =>
    match s.inflight.find? (·.1 == w) with
    | none => s
    | some (_, base, ts) =>
      let db := if m.early then insertAt s.db base ts
        else if m.noDedup then appendNoDedup s.db ts else s.db.append ts
      { s with db, lock := if s.lock == some w then none else s.lock,
               inflight := s.inflight.filter (·.1 != w) }
  | .abort w =>
    { s with lock := if s.lock == some w then none else s.lock,
             inflight := s.inflight.filter (·.1 != w) }
  | .remove t =>
    if m.noTombstone && !s.db.rows.any (·.tup == t) then s
    else { s with db := { s.db with removed := t :: s.db.removed } }
  | .snap r => { s with readers := setReader s.readers r { s.readers r with snap := some s.db } }
  | .read r limit =>
    let rd := s.readers r
    let (p, b) := (s.view m rd).page rd.bookmark limit
    { s with readers := setReader s.readers r { bookmark := b, snap := none, got := rd.got ++ p } }

/-- The answers of a case's events under the mutant. -/
def mutantAnswers (m : Mutant) : List Event → List (Option (List Row × Nat)) :=
  answersOf {} (MState.step m) (MState.answer m)

def feedLogMutants : List (String × Mutant) := [
  ("unlockBeforeCommit", { unlockBeforeCommit := true }),
  ("publishAtBegin", { publishAtBegin := true }),
  ("sequence", { sequence := true }),
  ("twoStatements", { twoStatements := true }),
  ("noDedup", { noDedup := true }),
  ("noTombstone", { noTombstone := true })
]

/-- The merged writer with no check of `N = W + 1`. -/
def State158.unguarded (s : State158) : Event158 → State158
  | .append ts =>
    let log := s.db.log.append ts
    { s with db := { s.db with next := log.mark + 1, log } }
  | e => s.step e

def upgradeMutants : List (String × (State158 → Event158 → State158)) := [
  ("unguarded", State158.unguarded)
]

/-- Each case catches the mutants it names, by answering differently from
`oracle`; every mutant is caught. -/
def checkFamily {ε μ : Type} (cases : List (Case ε)) (oracle : List ε → List (Option (List Row × Nat)))
    (mutants : List (String × μ)) (run : μ → List ε → List (Option (List Row × Nat))) : Except String Unit := do
  for c in cases do
    for label in c.catches do
      match mutants.find? (·.1 == label) with
      | none => throw s!"feed log case {c.name}: no mutant named {label}"
      | some (_, m) =>
        unless run m c.events != oracle c.events do
          throw s!"feed log case {c.name} does not catch the mutant \"{label}\""
  for (label, _) in mutants do
    unless cases.any (·.catches.contains label) do
      throw s!"no feed log vector catches the mutant \"{label}\""

/-- The mutant family with no flag set answers every case as `State.step`
does, and both families are caught. -/
def checkCases : Except String Unit := do
  for c in cases do
    unless mutantAnswers {} c.events == answers c.events do
      throw s!"feed log case {c.name}: the mutant family differs from State.step"
  checkFamily cases answers feedLogMutants mutantAnswers
  checkFamily upgradeCases answers158 upgradeMutants fun step => answersOf {} step State158.answer

end JinagaSpec.FeedLog
