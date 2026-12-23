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
- **Lost reply.** A save that fails may have committed: the insert commits
  and its reply is lost. So the process keeps the floor and looks the save's
  facts up by hash; each found above the floor becomes pending, and only then
  is the floor dropped (`lost`). Assumed: a save the process has learned
  failed can no longer commit (the fence does not ensure it, for the save
  carries the live epoch). A failed lookup keeps the floor, and is tried
  again (or treated as a crash).
- **Epoch fence.** A durable *epoch*: each insert carries its process's
  epoch, and the insert function refuses a stale one, checking once it holds
  the save lock. A save of a dead process can still commit until then.
- **Log work.** Per pending fact: the instance's generation is noted
  (`generation`), the inverses are queried (`query`, at the graph committed
  then, which may be of a later generation), the removal call
  commits (`remove`), then the append call (`append`), each one transaction,
  each writing only if the instance is still of the generation the queries
  read. Then the fact is no longer pending. A call that fails (`fail`) rolls
  back and the fact's work starts over; nothing is evicted.
- **Advance.** `m := max m bound`, where `bound` is the least of `known`, the
  floor of every outstanding save, and `i - 1` for every pending fact `i`
  (`Proc.bound`). It may run at any time, in its own transaction or in an
  append's, with `bound` computed earlier: `bound` never falls but in a
  crash or a recovery (`bound_mono`, `early_advance`).
- **Crash.** Every uncommitted step and all of the process's memory are lost.
  Committed facts, the log and `m` are not, and neither are its inserts in
  flight: they may still commit, until the fence.
- **Recovery.** At startup, before any save: the epoch is bumped under the
  save lock (`fence`), and only then `known :=` the largest committed
  fact id, and every committed fact with id `> m` is pending, its log work
  rerun through the same steps. Duplicates are absorbed by the log's unique
  key and its tombstones.
- **Re-initialization.** An instance evicted and initialized again (in one
  step here; `initialize`'s own argument is not modelled) holds the backfill
  of the committed facts, in a new generation, and its readers start over.
- **Deployment.** With no `m` row yet: every log is evicted and initialized
  again, then `m :=` the largest committed fact id (`deploy`).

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

`done`, `saved` and `flight` are ghosts: the facts whose log work has
committed in the current generation, each with the horizon of its removal;
the saves committed whose result has not come back; and the saves issued
that may still commit, each with the epoch it carries, a dead process's
among them. The port keeps `saved` and `flight`, which stand for the results
and the inserts in flight, and not `done`.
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
  /-- The instance's generation `gen` was noted, before the queries. -/
  | noted (gen : Nat)
  /-- The inverses were queried at horizon `h`, generation `gen` noted. -/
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
  /-- The epoch the process's inserts carry: `0` until it has fenced. -/
  epoch : Nat := 0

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
  /-- The durable epoch: an insert carrying another is refused. -/
  epoch : Nat := 1
  proc : Proc := { epoch := 1 }
  /-- Ghost: the facts whose log work committed in this generation, each with
  the horizon its removal read (the backfill's for those it covers). -/
  done : List (Nat × Nat) := []
  /-- Ghost: the saves committed whose result has not come back. -/
  saved : List (Nat × Nat) := []
  /-- Ghost: the saves issued that may still commit, each with its epoch. -/
  flight : List (Nat × Nat) := []

/-- The steps of an interleaving. -/
inductive Event where
  /-- A save is issued. -/
  | issue (k : Nat)
  /-- Save `k` commits fact `i`. -/
  | save (k i : Nat)
  /-- Save `k`'s result comes back. -/
  | ret (k : Nat)
  /-- Save `k` fails, committed or not, and its facts are looked up. -/
  | lost (k : Nat)
  | generation (i : Nat)
  | query (i : Nat)
  | remove (i : Nat)
  | append (i : Nat)
  | fail (i : Nat)
  | advance
  | crash
  | fence
  | recover
  | reinit
  | deploy
  | snap (r : Nat)
  | read (r limit : Nat)
  deriving Repr

/-- The process learns save `k`'s outcome: the fact it committed, if any,
becomes pending, and only then is its floor dropped. -/
def State.learn (s : State) (k : Nat) : State :=
  let outstanding := s.proc.outstanding.filter (·.1 != k)
  match s.saved.find? (·.1 == k) with
  | some (_, i) =>
    { s with saved := s.saved.filter (·.1 != k),
             proc := { s.proc with known := max s.proc.known i, outstanding, work := s.proc.work ++ [(i, .fresh)] } }
  | none => { s with proc := { s.proc with outstanding } }

/-- Evicted and initialized again over the committed facts. -/
def State.reinit (f : Feed) (s : State) : State :=
  { s with db := backfill f s.facts, readers := fun _ => {}, gen := s.gen + 1, start := top s.facts,
           done := s.facts.map (·, top s.facts) }

def State.step (f : Feed) (s : State) : Event → State
  | .issue k =>
    if s.up && !s.proc.outstanding.any (·.1 == k) && !s.saved.any (·.1 == k) && !s.flight.any (·.1 == k) then
      { s with proc := { s.proc with outstanding := s.proc.outstanding ++ [(k, s.proc.known)] },
               flight := s.flight ++ [(k, s.proc.epoch)] }
    else s
  | .save k i =>
    if s.flight.contains (k, s.epoch) && top s.facts < i then
      { s with facts := s.facts ++ [i], flight := s.flight.filter (·.1 != k),
               saved := if s.proc.outstanding.any (·.1 == k) then s.saved ++ [(k, i)] else s.saved }
    else s
  | .ret k => if s.saved.any (·.1 == k) then s.learn k else s
  | .lost k =>
    if s.proc.outstanding.any (·.1 == k) then { s with flight := s.flight.filter (·.1 != k) }.learn k else s
  | .generation i =>
    if s.proc.phaseOf i = some .fresh then { s with proc := s.proc.setPhase i (.noted s.gen) } else s
  | .query i =>
    match s.proc.phaseOf i with
    | some (.noted g) => { s with proc := s.proc.setPhase i (.queried (top s.facts) g) }
    | _ => s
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
  | .fence => if s.up then s else { s with epoch := s.epoch + 1, proc := { s.proc with epoch := s.epoch + 1 } }
  | .recover =>
    if !s.up && s.proc.epoch == s.epoch then
      { s with up := true,
               proc := { known := top s.facts, work := (s.facts.filter (s.high < ·)).map (·, .fresh),
                         epoch := s.epoch } }
    else s
  | .reinit => s.reinit f
  | .deploy => { s.reinit f with high := top s.facts }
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
  | .reinit | .deploy => true
  | _ => false

/-- A crash or a recovery: the only steps that may lower `bound`. -/
def Event.restarts : Event → Bool
  | .crash | .recover => true
  | _ => false

/-- A read of reader `r` with a page of at least one row (`FeedLog.Reads`). -/
def Reads (r : Nat) : Event → Bool
  | .read q limit => q == r && 0 < limit
  | _ => false

end JinagaSpec.FeedLog.Recovery
