import JinagaSpec.FeedLogCases
import JinagaSpec.FeedLogRecoveryCases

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

And of `CState.step`, the watermark cache (`cacheMutants`), each named for
the theorem of `Proofs/FeedLogCache.lean` it breaks:

- `noToken`: a read's offer is taken whatever invalidated since its token.
  Breaks `deliver_fresh` and `done_fresh`.
- `invalidateBeforeCommit`: a process invalidates when its append takes the
  lock, not after it commits. Breaks `done_fresh`.
- `keepWhileDeaf`: the entry is kept while the listener is down, and when it
  comes back. Breaks `stale_in_flight`: a notification lost while it was down
  leaves the entry stale with none in flight.
- `answerAcrossGeneration`: an entry answers a bookmark of any generation.
  Breaks `answers_le`.
- `advanceBookmark`: an entry also answers a bookmark of its generation below
  its watermark, with the watermark as the bookmark. Breaks `stutters`.
- `lowerOnRefill`: an offer replaces the entry even with a lower watermark of
  its generation. Breaks `refill_mono`.

And of `Recovery.State.step`, the crash recovery (`recoveryMutants`), each
named for the theorem of `Proofs/FeedLogRecovery.lean` it breaks:

- `maxCompleted`: `m` advances to the largest fact id whose log work has
  completed. Breaks `high_safe`, so `quiet_exact`: a fact completed out of
  order passes one still pending, and recovery skips it.
- `noFloor`: `m`'s bound ignores the saves whose result has not come back.
  Breaks `high_safe`: a save's result can come back after a later save's.
- `earlyMark`: a fact counts as done once its inverses are queried, before
  its calls commit (`m` written before the log work). Breaks `high_safe`.
- `noRemoveReplay`: recovery reruns only the appends. Breaks `quiet_exact`:
  a removal lost in the crash is never made.
- `noDedup`: the append inserts a tuple already holding a position. Breaks
  `reach_log` (so `reach_inv`'s unique tuples): a replay delivers a tuple
  twice.
- `noRecovery`: nothing is rerun at startup, as jinaga-server is today.
  Breaks `pending_cover`, so `quiet_exact`.
- `noGeneration`: a call writes whatever generation the instance is in, as
  jinaga-server's calls do today. Breaks `quiet_exact`: an add queried before
  a re-initialization lands in the new generation, after the removal that
  excludes it went to the old one.
- `dropLost`: a failed save is dropped, floor and all, without looking its
  facts up, as jinaga-server does today. Breaks `pending_cover`: a save
  whose insert committed and whose reply was lost is never worked.
- `noFence`: an insert is admitted whatever epoch it carries. Breaks
  `admitted_awaited` and `pending_cover`: a dead process's save commits
  after recovery read `known`.
- `fenceAfterRead`: recovery reads `known` before the epoch is bumped.
  Breaks `admitted_awaited` and `pending_cover`, through the same late
  commit in the window between.
- `failDone`: a failed call drops the fact from the pending work. Breaks
  `pending_cover`: `m` passes a fact whose append never committed.
- `deployNoEvict`: deployment sets `m` without evicting the logs. Breaks
  `high_safe`: the facts below `m` written before `m` existed are counted
  done.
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
  | .snap r => { s with readers := setAt s.readers r { s.readers r with snap := some s.db } }
  | .read r limit =>
    let rd := s.readers r
    let (p, b) := (s.view m rd).page rd.bookmark limit
    { s with readers := setAt s.readers r { bookmark := b, snap := none, got := rd.got ++ p } }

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

/-! ## The watermark cache -/

structure CacheMutant where
  noToken : Bool := false
  invalidateBeforeCommit : Bool := false
  keepWhileDeaf : Bool := false
  answerAcrossGeneration : Bool := false
  advanceBookmark : Bool := false
  lowerOnRefill : Bool := false

/-- The bookmark the cache answers a read from `b` with, if it answers. -/
def CacheMutant.answers (m : CacheMutant) (c : Proc) (b : Bookmark) : Option Bookmark :=
  match c.live, c.entry with
  | true, some e =>
    if (m.answerAcrossGeneration || e.gen == b.gen) && e.pos ≤ b.pos then some b
    else if m.advanceBookmark && e.gen == b.gen then some e
    else none
  | _, _ => none

def CacheMutant.offer (m : CacheMutant) (c : Proc) (t : Nat) (seen : Bookmark) : Proc :=
  if c.live && (m.noToken || t == c.seq) then
    { c with entry := some (match c.entry with
      | some e => if !m.lowerOnRefill && e.gen = seen.gen && seen.pos ≤ e.pos then e else seen
      | none => seen) }
  else c

def CState.mstep (m : CacheMutant) (s : CState) (e : CEvent) : CState :=
  match e with
  | .begin p _ =>
    let s' := { s with base := s.base.step e }
    if m.invalidateBeforeCommit && s.base.holder.isNone then
      { s' with procs := setAt s.procs p ((s.procs p).invalidate s.cur) }
    else s'
  | .done _ => if m.invalidateBeforeCommit then s else s.step e
  | .listen p | .deaf p =>
    if m.keepWhileDeaf then
      { s with procs := setAt s.procs p { s.procs p with live := e matches .listen _, queue := [] } }
    else s.step e
  | .offer r =>
    match s.pending r with
    | some ⟨p, t, some seen⟩ => { s with procs := setAt s.procs p (m.offer (s.procs p) t seen), pending := setAt s.pending r none }
    | _ => s
  | .read p r limit =>
    let rd := s.base.readers r
    match m.answers (s.procs p) rd.bookmark with
    | some b => { s with base := { s.base with readers := setAt s.base.readers r { rd with bookmark := b } } }
    | none => { s with base := s.base.readAt r limit, procs := setAt s.procs p (m.offer (s.procs p) (s.procs p).seq s.cur) }
  | _ => s.step e

def CState.manswer (m : CacheMutant) (s : CState) : CEvent → Option (List Row × Bookmark × Bool)
  | .read p r limit =>
    let b := (s.base.readers r).bookmark
    match m.answers (s.procs p) b with
    | some b' => some ([], b', true)
    | none => let x := s.base.inst.page b limit; some (x.1, x.2, false)
  | e => s.answer e

def mutantCacheAnswers (m : CacheMutant) : List CEvent → List (Option (List Row × Bookmark × Bool)) :=
  answersOf {} (CState.mstep m) (CState.manswer m)

def cacheMutants : List (String × CacheMutant) := [
  ("noToken", { noToken := true }),
  ("invalidateBeforeCommit", { invalidateBeforeCommit := true }),
  ("keepWhileDeaf", { keepWhileDeaf := true }),
  ("answerAcrossGeneration", { answerAcrossGeneration := true }),
  ("advanceBookmark", { advanceBookmark := true }),
  ("lowerOnRefill", { lowerOnRefill := true })
]

/-- Each case catches the mutants it names, by answering differently from
`oracle`; every mutant is caught. -/
def checkFamily {ε μ α : Type} [BEq α] (cases : List (Case ε)) (oracle : List ε → List (Option α))
    (mutants : List (String × μ)) (run : μ → List ε → List (Option α)) : Except String Unit := do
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
  for c in cacheCases do
    unless mutantCacheAnswers {} c.events == cacheAnswers c.events do
      throw s!"feed log cache case {c.name}: the mutant family differs from CState.step"
  checkFamily cacheCases cacheAnswers cacheMutants mutantCacheAnswers

namespace Recovery

structure Mutant where
  maxCompleted : Bool := false
  noFloor : Bool := false
  earlyMark : Bool := false
  noRemoveReplay : Bool := false
  noDedup : Bool := false
  noRecovery : Bool := false
  noGeneration : Bool := false
  dropLost : Bool := false
  noFence : Bool := false
  fenceAfterRead : Bool := false
  failDone : Bool := false
  deployNoEvict : Bool := false

def Mutant.bound (m : Mutant) (s : State) : Nat :=
  if m.maxCompleted then top (s.done.map (·.1))
  else
    let outstanding := if m.noFloor then [] else s.proc.outstanding
    let work := if m.earlyMark then s.proc.work.filter (·.2 matches .fresh | .noted _) else s.proc.work
    ({ s.proc with outstanding, work } : Proc).bound

def Mutant.step (m : Mutant) (f : Feed) (s : State) : Event → State
  | .save k i =>
    if (s.flight.any (·.1 == k) && m.noFence || s.flight.contains (k, s.epoch)) && top s.facts < i then
      { s with facts := s.facts ++ [i], flight := s.flight.filter (·.1 != k),
               saved := if s.proc.outstanding.any (·.1 == k) then s.saved ++ [(k, i)] else s.saved }
    else s
  | .lost k =>
    if m.dropLost && s.proc.outstanding.any (·.1 == k) then
      { s with flight := s.flight.filter (·.1 != k), saved := s.saved.filter (·.1 != k),
               proc := { s.proc with outstanding := s.proc.outstanding.filter (·.1 != k) } }
    else s.step f (.lost k)
  | .fail i => if m.failDone then { s with proc := { s.proc with work := s.proc.work.filter (·.1 != i) } } else s.step f (.fail i)
  | .fence =>
    if m.fenceAfterRead then { s with epoch := s.epoch + 1, proc := { s.proc with epoch := s.epoch + 1 } }
    else s.step f .fence
  | .deploy => if m.deployNoEvict then { s with high := top s.facts } else s.step f .deploy
  | .remove i =>
    match s.proc.phaseOf i with
    | some (.queried h g) =>
      { s with proc := s.proc.setPhase i (.removed h g),
               db := if g = s.gen || m.noGeneration then s.db.removeAll (f.removes s.facts i h) else s.db }
    | _ => s
  | .append i =>
    match s.proc.phaseOf i with
    | some (.removed h g) =>
      let s' := { s with proc := { s.proc with work := s.proc.work.filter (·.1 != i) } }
      let ts := f.adds s.facts i h
      let db := if m.noDedup then FeedLog.appendNoDedup s.db ts else s.db.append ts
      if g = s.gen || m.noGeneration then { s' with db, done := s.done ++ [(i, h)] } else s'
    | _ => s
  | .advance => if s.up then { s with high := max s.high (m.bound s) } else s
  | .recover =>
    if !s.up && (s.proc.epoch == s.epoch || m.fenceAfterRead) then
      let phase := if m.noRemoveReplay then Phase.removed (top s.facts) s.gen else .fresh
      let work := if m.noRecovery then [] else (s.facts.filter (s.high < ·)).map (·, phase)
      { s with up := true, proc := { known := top s.facts, work, epoch := s.epoch } }
    else s
  | e => s.step f e

def mutantOutcome (m : Mutant) (c : RCase) : Outcome :=
  (c.events.foldl (m.step c.feed) (init c.feed)).outcome

def recoveryMutants : List (String × Mutant) := [
  ("maxCompleted", { maxCompleted := true }),
  ("noFloor", { noFloor := true }),
  ("earlyMark", { earlyMark := true }),
  ("noRemoveReplay", { noRemoveReplay := true }),
  ("noDedup", { noDedup := true }),
  ("noRecovery", { noRecovery := true }),
  ("noGeneration", { noGeneration := true }),
  ("dropLost", { dropLost := true }),
  ("noFence", { noFence := true }),
  ("fenceAfterRead", { fenceAfterRead := true }),
  ("failDone", { failDone := true }),
  ("deployNoEvict", { deployNoEvict := true })
]

/-- Every case ends quiet, serving the feed's results (`quiet_exact`); the
mutant family with no flag set ends each case as `State.step` does; each case
catches the mutants it names, and every mutant is caught. -/
def checkCases : Except String Unit := do
  for c in recoveryCases do
    let s := (init c.feed).run c.feed c.events
    unless s.up && s.proc.outstanding.isEmpty && s.proc.work.isEmpty do
      throw s!"recovery case {c.name} does not end quiet"
    unless s.served.mergeSort (· ≤ ·) == c.feed.results s.facts do
      throw s!"recovery case {c.name} serves {s.served}, not the results {c.feed.results s.facts}"
    unless mutantOutcome {} c == outcome c do
      throw s!"recovery case {c.name}: the mutant family differs from State.step"
    for label in c.catches do
      match recoveryMutants.find? (·.1 == label) with
      | none => throw s!"recovery case {c.name}: no mutant named {label}"
      | some (_, m) =>
        unless mutantOutcome m c != outcome c do
          throw s!"recovery case {c.name} does not catch the mutant \"{label}\""
  for (label, _) in recoveryMutants do
    unless recoveryCases.any (·.catches.contains label) do
      throw s!"no recovery vector catches the mutant \"{label}\""

end Recovery

end JinagaSpec.FeedLog
