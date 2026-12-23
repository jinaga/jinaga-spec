import JinagaSpec.FeedLog

/-!
# Crash recovery for the feed log: a durable high-water mark

jinaga-server appends to a feed log after the save that brings the tuples
commits, on the save's connection (`FeedLog.lean`'s merged writer, one call
per removal and one per append). If the process dies between the save's
commit and its log work, nothing reruns that work: the log stays ready with
the save's tuples missing, or with a tuple it should have removed. This file
states the fix, and `Proofs/FeedLogRecovery.lean` proves it.

## The protocol

A durable *high-water mark* `m` (one row, its own table): every committed
fact with id `≤ m` has had its log work committed.

- **Save.** Unchanged: a save commits its facts under the save lock, so fact
  ids commit in id order. The process records the save as outstanding when it
  issues it, with a *floor*: the largest fact id it knew committed then
  (`known`). The save's ids are larger than the floor, whatever order the
  saves' results come back in.
- **Return.** When the save's result comes back, its facts become *pending*
  work, and `known` rises to them.
- **Log work.** Per pending fact: the inverses are queried (`query`, at the
  graph committed then, and the instance's generation then), the removal call
  commits (`remove`), then the append call (`append`), each one transaction,
  each writing only if the instance is still of the generation the queries
  read. Then the fact is no longer pending. A call that fails (`fail`) rolls
  back and the fact's work starts over; nothing is evicted.
- **Advance.** `m := max m bound`, where `bound` is the least of `known`, the
  floor of every outstanding save, and `i - 1` for every pending fact `i`
  (`Proc.bound`). It may run at any time, in its own transaction or in an
  append's.
- **Crash.** Every uncommitted step and all of the process's memory are lost.
  Committed facts, the log and `m` are not.
- **Recovery.** At startup, before any save: `known :=` the largest committed
  fact id, and every committed fact with id `> m` is pending, its log work
  rerun through the same steps. Duplicates are absorbed by the log's unique
  key and its tombstones.
- **Re-initialization.** An instance evicted and initialized again (in one
  step here; `initialize`'s own argument is not modelled) holds the backfill
  of the committed facts, in a new generation, and its readers start over.

## The model

A feed is a list of possible tuples, each named by its index: the facts it
holds and the witnesses (sets of facts) that would exclude it. A tuple is in
the feed's results over committed facts `G` when its facts are committed and
no witness is (one unnested negative level, the shapes jinaga-server logs).
The inverses of fact `i` over the facts committed up to horizon `h` (fact ids
commit in order, so the graph a statement reads is `G` up to its largest
committed id) append the tuples holding `i` that are in the results there,
and remove the tuples whose facts are committed there with a witness holding
`i` (`Feed.adds`, `Feed.removes`).

`done` and `saved` are ghosts: the facts whose log work has committed in the
current generation, each with the horizon of its removal, and the saves
committed whose result has not come back. The port keeps `saved`, which
stands for the results in flight, and not `done`.
-/
namespace JinagaSpec.FeedLog.Recovery

open JinagaSpec.FeedLog (Db Reader setAt)

/-- A possible tuple: the facts it holds, and the witnesses that exclude it. -/
structure Tuple where
  facts : List Nat
  witnesses : List (List Nat)
  deriving DecidableEq, Repr

/-- A feed's possible tuples, each named by its index. -/
abbrev Feed := List Tuple

/-- The largest of the numbers, `0` for none. -/
def top (xs : List Nat) : Nat := xs.foldr max 0

/-- Every fact of `xs` is committed (in `G`) at or below horizon `h`. -/
def within (G : List Nat) (h : Nat) (xs : List Nat) : Bool := xs.all fun x => G.contains x && x ≤ h

def Tuple.excluded (G : List Nat) (h : Nat) (t : Tuple) : Bool := t.witnesses.any (within G h)

/-- In the feed's results over the facts committed up to `h`. -/
def Tuple.holds (G : List Nat) (h : Nat) (t : Tuple) : Bool := within G h t.facts && !t.excluded G h

/-- The tuples satisfying `p`, by index. -/
def Feed.select (f : Feed) (p : Tuple → Bool) : List Nat :=
  (List.range f.length).filter fun i => (f[i]?.map p).getD false

/-- The feed's results over the committed facts. -/
def Feed.results (f : Feed) (G : List Nat) : List Nat := f.select (·.holds G (top G))

/-- The tuples fact `i`'s add inverses return at horizon `h`. -/
def Feed.adds (f : Feed) (G : List Nat) (i h : Nat) : List Nat :=
  f.select fun t => t.facts.contains i && t.holds G h

/-- The tuples fact `i`'s remove inverses return at horizon `h`. -/
def Feed.removes (f : Feed) (G : List Nat) (i h : Nat) : List Nat :=
  f.select fun t => within G h t.facts && t.witnesses.any fun w => w.contains i && within G h w

/-- A removal call: each tuple marked removed, as `FeedLog`'s `remove` does. -/
def _root_.JinagaSpec.FeedLog.Db.removeAll (d : Db) (ts : List Nat) : Db :=
  ts.foldl (fun d t => { d with removed := t :: d.removed }) d

/-- A removal or an append call, with the tuples it carries. -/
inductive Call where
  | append (ts : List Nat)
  | remove (ts : List Nat)

def _root_.JinagaSpec.FeedLog.Db.call (d : Db) : Call → Db
  | .append ts => d.append ts
  | .remove ts => d.removeAll ts

/-- A log initialized over the committed facts: their results, appended. -/
def backfill (f : Feed) (G : List Nat) : Db := (({} : Db)).append (f.results G)

/-- Where a pending fact's log work stands. -/
inductive Phase where
  | fresh
  /-- The inverses were queried at horizon `h`, generation `gen`. -/
  | queried (h gen : Nat)
  /-- And the removal call has committed (or written nothing, if the
  generation moved). -/
  | removed (h gen : Nat)
  deriving DecidableEq, Repr

/-- The process's memory, lost in a crash. -/
structure Proc where
  /-- The largest fact id known committed. -/
  known : Nat := 0
  /-- The saves issued whose result has not come back, each with its floor. -/
  outstanding : List (Nat × Nat) := []
  /-- The facts whose log work has not committed. -/
  work : List (Nat × Phase) := []

/-- How far `m` may advance: below every pending fact and every outstanding
save's ids, and no further than the facts known committed. -/
def Proc.bound (p : Proc) : Nat :=
  (p.outstanding.map (fun e : Nat × Nat => e.2) ++ p.work.map (fun e : Nat × Phase => e.1 - 1)).foldr min p.known

def Proc.phaseOf (p : Proc) (i : Nat) : Option Phase := (p.work.find? (·.1 == i)).map (·.2)

def Proc.setPhase (p : Proc) (i : Nat) (ph : Phase) : Proc :=
  { p with work := p.work.map fun e => if e.1 = i then (i, ph) else e }

structure State where
  db : Db
  readers : Nat → Reader := fun _ => {}
  /-- The committed facts. -/
  facts : List Nat := []
  /-- The durable high-water mark `m`. -/
  high : Nat := 0
  /-- The instance's generation, and the horizon of its backfill. -/
  gen : Nat := 0
  start : Nat := 0
  up : Bool := true
  proc : Proc := {}
  /-- Ghost: the facts whose log work committed in this generation, each with
  the horizon its removal read (the backfill's for those it covers). -/
  done : List (Nat × Nat) := []
  /-- Ghost: the saves committed whose result has not come back. -/
  saved : List (Nat × Nat) := []

/-- The steps of an interleaving. -/
inductive Event where
  /-- A save is issued. -/
  | issue (k : Nat)
  /-- Save `k` commits fact `i`. -/
  | save (k i : Nat)
  /-- Save `k`'s result comes back (or its failure). -/
  | ret (k : Nat)
  | query (i : Nat)
  | remove (i : Nat)
  | append (i : Nat)
  | fail (i : Nat)
  | advance
  | crash
  | recover
  | reinit
  | snap (r : Nat)
  | read (r limit : Nat)
  deriving Repr

def State.step (f : Feed) (s : State) : Event → State
  | .issue k =>
    if s.up && !s.proc.outstanding.any (·.1 == k) && !s.saved.any (·.1 == k) then
      { s with proc := { s.proc with outstanding := s.proc.outstanding ++ [(k, s.proc.known)] } }
    else s
  | .save k i =>
    if s.proc.outstanding.any (·.1 == k) && !s.saved.any (·.1 == k) && top s.facts < i then
      { s with facts := s.facts ++ [i], saved := s.saved ++ [(k, i)] }
    else s
  | .ret k =>
    let outstanding := s.proc.outstanding.filter (·.1 != k)
    match s.saved.find? (·.1 == k) with
    | some (_, i) =>
      { s with saved := s.saved.filter (·.1 != k),
               proc := { known := max s.proc.known i, outstanding, work := s.proc.work ++ [(i, .fresh)] } }
    | none => { s with proc := { s.proc with outstanding } }
  | .query i =>
    if s.proc.phaseOf i = some .fresh then { s with proc := s.proc.setPhase i (.queried (top s.facts) s.gen) }
    else s
  | .remove i =>
    match s.proc.phaseOf i with
    | some (.queried h g) =>
      { s with proc := s.proc.setPhase i (.removed h g),
               db := if g = s.gen then s.db.removeAll (f.removes s.facts i h) else s.db }
    | _ => s
  | .append i =>
    match s.proc.phaseOf i with
    | some (.removed h g) =>
      let s' := { s with proc := { s.proc with work := s.proc.work.filter (·.1 != i) } }
      if g = s.gen then { s' with db := s.db.append (f.adds s.facts i h), done := s.done ++ [(i, h)] } else s'
    | _ => s
  | .fail i => { s with proc := s.proc.setPhase i .fresh }
  | .advance => if s.up then { s with high := max s.high s.proc.bound } else s
  | .crash => { s with up := false, proc := {}, saved := [] }
  | .recover =>
    if s.up then s
    else { s with up := true,
                  proc := { known := top s.facts, work := (s.facts.filter (s.high < ·)).map (·, .fresh) } }
  | .reinit =>
    { s with db := backfill f s.facts, readers := fun _ => {}, gen := s.gen + 1, start := top s.facts,
             done := s.facts.map (·, top s.facts) }
  | .snap r => { s with readers := setAt s.readers r { s.readers r with snap := some s.db } }
  | .read r limit => { s with readers := setAt s.readers r ((s.readers r).read s.db limit) }

def State.run (f : Feed) (s : State) (es : List Event) : State := es.foldl (State.step f) s

/-- The log of the empty graph, before any save. -/
def init (f : Feed) : State := { db := backfill f [] }

/-- A state some interleaving reaches. -/
def Reach (f : Feed) (s : State) : Prop := ∃ es, s = (init f).run f es

/-- The live process has no save outstanding and no log work pending. -/
def State.Quiet (s : State) : Prop := s.up = true ∧ s.proc.outstanding = [] ∧ s.proc.work = []

/-- What a reader may be served: the tuples holding a position, not removed. -/
def _root_.JinagaSpec.FeedLog.Db.content (d : Db) (t : Nat) : Prop := t ∈ d.rows.map (·.tup) ∧ t ∉ d.removed

/-- The log and its readers, as `FeedLog`'s merged model sees them. -/
def State.log (s : State) : FeedLog.State := { db := s.db, readers := s.readers }

def Event.isReinit : Event → Bool
  | .reinit => true
  | _ => false

/-- A read of reader `r` with a page of at least one row (`FeedLog.Reads`). -/
def Reads (r : Nat) : Event → Bool
  | .read q limit => q == r && 0 < limit
  | _ => false

end JinagaSpec.FeedLog.Recovery
