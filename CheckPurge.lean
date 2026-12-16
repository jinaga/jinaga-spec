import CheckFeeds

/-!
# Purge screens (jinaga-spec#165 T19)

The mutants and screens of T19, kept apart from `CheckFeeds.lean`'s feed
mutants: cut G under purge conditions and its guard's mutants, purge on
save, trigger fetching with its three purges and purge records, who may
read a record (T19b, stopped), and guarded reads with purge on save
(T19b). `check-feeds purge` and `check-feeds mutants` run them
(`CheckFeedsMain.lean`); `check-feeds trigger seeds n` and `check-feeds
reach seeds n` are the random screens of trigger fetching and of the
record read's permissions, not run by `scripts/verify.sh`, and
`check-feeds guarded seeds n` the guarded screens, of which
`scripts/verify.sh` runs 20 seeds.
-/
open JinagaSpec Build

/-! ## Purge conditions (jinaga-spec#165 T19)

Cut G under purge conditions (`Specification.feedsUnder`) is screened on the
purge vectors (`purgeCases`) for P under the purge conditions, monotone
cover, the page and the purge statement (`purge_withheld`). Each wrong guard
fails one of them on a named vector. -/

/-- Each purge condition of the form `t` that `pg` names, with the other
negative conditions of the match it is written on. -/
def purgeSiblings (t : Specification) (pg : List Name) : List (List Match × List (List Match)) :=
  t.allMatches.flatMap fun x =>
    (x.negatives.filter (isPurgeLevel pg)).map fun ns => (ns, x.negatives.filter (!isPurgeLevel pg ·))

/-- A purge condition's excluding feed with the other negative conditions of
its match added before its level: the trigger withheld while the root is
otherwise excluded. -/
def guardPurgeFeed (t : Specification) (pg : List Name) (f : Specification) : Specification :=
  match (purgeSiblings t pg).find? fun (ns, _) => (names f.matchList).contains (purgeTag ns) with
  | none => f
  | some (ns, sibs) =>
    let k := f.matchList.length - (level ns).length
    { f with matchList := sibs.foldl (fun Q n => addLast (.existential false n) Q) (f.matchList.take k) ++ f.matchList.drop k }

/-- The wrong guards: none, the purge conditions walked where written, the
guard in both directions (the trigger withheld while the root is otherwise
excluded, its siblings guarded), and the guard reversed (the trigger
withheld while the root is otherwise excluded, its siblings not guarded). -/
def purgeMutants : List (String × (PurgeCase → List Specification)) :=
  let noGuard := fun (c : PurgeCase) => let t := c.feed.spec.purgeForm c.pcs; (t, buildFeedsBy (.grant t.grantCtx) t)
  let trigger := fun (c : PurgeCase) (t : Specification) (fs : List Specification) => fs.map (guardPurgeFeed t (t.purgeTags c.pcs))
  [("purge: no guard", fun c => (noGuard c).2),
   ("purge: purge conditions walked where written", fun c =>
      let w := withDistinctLabels c.feed.spec; buildFeedsBy (.grant (w.purgeCtx c.pcs)) w),
   ("purge: the guard in both directions", fun c => trigger c (c.feed.spec.purgeForm c.pcs) (c.feed.spec.feedsUnder c.pcs)),
   ("purge: the guard reversed", fun c => let (t, fs) := noGuard c; trigger c t fs)]

/-- The wrong statements of P under purge conditions: P without the purge
guard (`GrantCtx.purgeGuards`), which permits the hold of a cancelled order.
Each names the purge tags P is read under. -/
def purgeStatementMutants : List (String × (PurgeCase → List Name)) :=
  [("P without the purge guard", fun _ => [])]

/-- The statements that fail of the feeds `fs` on a purge case: P under the
purge conditions, monotone cover, the page, and, where the purge spares what
the read permits, the purge statement. -/
def purgeCaseFails (fs : List Specification) (c : PurgeCase) : List String :=
  let s := c.feed.spec
  let t := s.purgeForm c.pcs
  let pg := t.purgeTags c.pcs
  let g := c.feed.graph
  let env := c.feed.env
  let delivered := fun G => fs.flatMap fun f => (f.tuples G env).flatten
  let keep := g.purgeKeeps c.pcs c.root
  [("P", !withholdsPOn t fs g env (fun _ => false) pg),
   ("monotone", !monotoneHolds s g env delivered),
   ("page", (pageExtras s g env (delivered g)).any (!pageHolds fs s g env (delivered g) ·)),
   ("purge", c.spares && !((deliver fs g env).all keep && withholdsOn fs g env keep))]
    |>.filterMap fun (n, b) => if b then some n else none

def purgeOnCases : IO UInt32 := do
  for c in purgeCases do
    -- The theorems the screens stand for assume every descendant well formed and rooted.
    unless isWellFormedDeep c.feed.spec && isRootedDeep c.feed.spec do
      throw <| IO.userError s!"{c.feed.name} is not well formed and rooted"
    let t := c.feed.spec.purgeForm c.pcs
    let pg := t.purgeTags c.pcs
    let fs := c.feed.spec.feedsUnder c.pcs
    let fails := purgeCaseFails fs c
    unless fails.isEmpty do throw <| IO.userError s!"feedsUnder fails {fails} on {c.feed.name}"
    unless withholdPChecks t fs pg do throw <| IO.userError s!"withholdPChecks refuses feedsUnder on {c.feed.name}"
    unless purgeSpares t pg c.pcs c.feed.graph c.feed.env c.root == c.spares do
      throw <| IO.userError s!"purgeSpares is not {c.spares} on {c.feed.name}"
    -- the purge statement without `purgeSpares`: false where the purge does not spare what is permitted
    unless c.spares || !(deliver fs c.feed.graph c.feed.env).all (c.feed.graph.purgeKeeps c.pcs c.root) do
      throw <| IO.userError s!"{c.feed.name} no longer shows the purge theorem needs purgeSpares"
  -- Monotone cover rules out the guard in both directions: a replica that held the order before the
  -- cancellation and the hold is sent neither.
  for (label, mu) in purgeMutants.filter (·.1 == "purge: the guard in both directions") do
    for c in purgeCases.filter (·.feed.name == "purge-sibling-guarded") do
      unless (purgeCaseFails (mu c) c).contains "monotone" do
        throw <| IO.userError s!"the mutant \"{label}\" no longer breaks monotone cover on {c.feed.name}"
  let cut ← reportMutants "purge" <| purgeMutants.map fun (label, mu) =>
    (label, (purgeCases.filter fun c => !(purgeCaseFails (mu c) c).isEmpty).map (·.feed.name))
  -- A wrong P is caught where the purge spares what the right P permits and not what it permits:
  -- the purge theorem no longer reaches a vector it should.
  let stmt ← reportMutants "purge statement" <| purgeStatementMutants.map fun (label, pgOf) =>
    (label, (purgeCases.filter fun c =>
      let t := c.feed.spec.purgeForm c.pcs
      c.spares && !purgeSpares t (pgOf c) c.pcs c.feed.graph c.feed.env c.root).map (·.feed.name))
  return max cut stmt

/-! ## Purge on save (jinaga-spec#165 T19, explored 2026-12-15)

A candidate, screened here before any statement is proved: the replicator
purges when it saves, deciding each purge on the store as saved, so a fact
that a trigger it already holds would purge is dropped as it arrives
(`savePurged`). Each history replays a purge vector's graph in an order:
one fact per save in the graph's order, the triggers last, or the triggers
(with their ancestors) first so that the rest arrive late. On every history
the store holds no fact a trigger it holds purges, is closed, and, read by
any feeds, cut G's under the purge conditions or production's without the
guard, sends no fact the vector's purge removes, and still sends the
triggers, but on `purge-positive-sibling`, whose cancellation's feed joins
the payment the purge removes. The mutants each fail one of those on a
named history.

Two statements the stage would need are false here, and the screens below
show their counterexamples (`docs/tiers.md`, T19, "Purge on save"):
convergence after the replica's own purge, and independence of arrival
order under the purge of each root as jinaga-spec#20 defines it. -/

/-- The purge vector named `n`. -/
def purgeCaseNamed (n : String) : Option PurgeCase := purgeCases.find? (·.feed.name == n)

/-- The ids of a store, sorted. -/
def idsOf (g : Graph) : List FactId := (g.map (·.id)).mergeSort (· ≤ ·)

/-- A save that keeps, of the store with the batch's new facts, what
`keep` keeps for each root `roots` names. -/
def saveBy (roots : Graph → Graph → List FactId) (keep : Graph → FactId → FactId → Bool) (g : Graph) (B : List Fact) : Graph :=
  let g' := g ++ g.newIn B
  g'.part fun id => (roots g g').all fun r => keep g' r id

/-- The mutants of purge on save. -/
def saveMutants : List (String × (List PurgeCondition → Graph → List Fact → Graph)) :=
  let held := fun pcs (_ g' : Graph) => g'.roots pcs
  [("no purge", fun _ g B => g ++ g.newIn B),
   -- jinaga.js's `PurgeManager.triggerPurge`: only a root a saved fact triggers is purged.
   ("purge only the roots a saved fact triggers", fun pcs => saveBy
      (fun g g' => (g'.roots pcs).filter fun r => (g'.drop g.length).any fun b => (g'.triggers pcs r).contains b.id)
      (·.purgeKeeps pcs)),
   ("purge the trigger and its ancestors too", fun pcs => saveBy (held pcs)
      fun g' r id => id == r || !(g'.ancestorsOf [id]).contains r),
   -- The successors of a dropped fact kept: only the root's own successors are purged.
   ("drop a purged fact, keep its successors", fun pcs => saveBy (held pcs)
      fun g' r id => id == r || !(g'.preds id).contains r || (g'.ancestorsOf (g'.triggers pcs r)).contains id)]

/-- The histories of a purge vector: the graph one fact per save, in its
order, with its triggers last, and with its triggers and their ancestors
first. Each save carries the fact's predecessors, as a batch does, so a
fact whose predecessor a purge removed arrives with it again. -/
def purgeHistories (c : PurgeCase) : List (String × List (List Fact)) :=
  let g := c.feed.graph
  let early := g.ancestorsOf (g.triggers c.pcs c.root)
  let (trig, rest) := g.partition fun f => (g.triggers c.pcs c.root).contains f.id
  let (first, late) := g.partition fun f => early.contains f.id
  let batch := fun (f : Fact) => g.filter fun x => (g.ancestorsOf [f.id]).contains x.id
  [("in order", g.map batch), ("triggers last", (rest ++ trig).map batch), ("triggers first", (first ++ late).map batch)]

/-- What fails of a store built by `save` on a history of a purge case: the
store invariant (no held fact a held trigger purges), closure, the purged
facts sent by cut G under the purge conditions or by production's feeds,
and the triggers withheld. -/
def saveFails (save : List PurgeCondition → Graph → List Fact → Graph) (c : PurgeCase) (h : List (List Fact)) : List String :=
  let S := h.foldl (save c.pcs) []
  let g := c.feed.graph
  let env := c.feed.env
  let sends := fun fs => (deliver fs S env).all (g.purgeKeeps c.pcs c.root)
  let triggers := fun fs => (g.triggers c.pcs c.root).all fun t => !(deliver fs g env).contains t || (deliver fs S env).contains t
  [("invariant", (S.purgeRoots c.pcs).length != S.length),
   ("closed", !isClosed [] S),
   ("purged fact sent", !sends (c.feed.spec.feedsUnder c.pcs) || !sends c.feed.spec.feeds),
   ("trigger withheld", !triggers (c.feed.spec.feedsUnder c.pcs))]
    |>.filterMap fun (n, b) => if b then some n else none

/-- A late fact with a successor: an order is cancelled, then its hold and
the hold's note arrive. -/
def lateSuccessor : Option (PurgeCase × List (List Fact)) :=
  (purgeCaseNamed "purge-sibling-guarded").map fun c => (c, [[⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩],
       [⟨3, "Hold", [("order", 1)]⟩, ⟨4, "Note", [("hold", 3)]⟩]])

/-- **Convergence after the replica's own purge is false**: a replica that
held what the feeds delivered before the trigger, with its predecessors,
and then what they deliver from the purged store, purged by the triggers it
holds, reads what the replicator no longer reads. The read's feeds never
send the trigger: it reaches the purged fact by a role it does not walk back
to the root. Each is the history of a negative vector of `purgeSpares`: the
order as a given, the smallest (`purge-root-as-given`), the line by its product, the review's read (`purge-line-by-product`), and every
match guarded, with the cancelled order in another store
(`purge-untyped-descendant`), so no check of the read's text refuses it;
and a paid order (`purge-positive-sibling`), whose cancellation's feed joins
the payment the purge removes, so the trigger is never sent. -/
def convergenceCounterexamples : List (String × Specification × List (String × FactId) × List Fact × Fact) :=
  [("the order a given", spec [("o", "Order")] [unknown "h" "Hold" [path [role "order" "Order"] "o"]] (fact "h"), [("o", 1)],
      [⟨1, "Order", []⟩, ⟨3, "Hold", [("order", 1)]⟩], ⟨2, "Cancelled", [("order", 1)]⟩),
   ("line by product", spec [("p", "Product")] [unknown "l" "Line" [path [role "product" "Product"] "p"]] (fact "l"), [("p", 0)],
      [⟨0, "Product", []⟩, ⟨4, "Store", []⟩, ⟨1, "Order", [("store", 4)]⟩, ⟨3, "Line", [("order", 1), ("product", 0)]⟩],
      ⟨2, "Cancelled", [("order", 1)]⟩),
   ("untyped descendant, every match guarded", ordersUnlessHeld true, [("s", 0)],
      [⟨0, "Store", []⟩, ⟨9, "Store", []⟩, ⟨1, "Order", [("store", 9)]⟩, ⟨5, "Order", [("store", 0), ("split", 1)]⟩],
      ⟨2, "Cancelled", [("order", 1)]⟩),
   ("a positive sibling", spec [("s", "Store")] [unknown "o" "Order" [path [role "store" "Store"] "s",
        exists' [unknown "p" "Paid" [path [role "order" "Order"] "o"]],
        notExists [unknown "h" "Hold" [path [role "order" "Order"] "o"]],
        notExists [unknown "c" "Cancelled" [path [role "order" "Order"] "o"]]]] (fact "o"), [("s", 0)],
      [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨4, "Paid", [("order", 1)]⟩],
      ⟨2, "Cancelled", [("order", 1)]⟩)]

/-- The replicator's and the purged replica's reads after the history: the
store before the trigger, saved, then the trigger, saved. -/
def convergenceReads (s : Specification) (givens : List (String × FactId)) (before : List Fact) (trigger : Fact) :
    List (List (Option FactId)) × List (List (Option FactId)) :=
  let env := s.bindGivens (s.given.map fun l => (givens.lookup l.name).getD 0)
  let fs := s.feedsUnder [cancelPurge]
  let S0 := savePurged [cancelPurge] [] before
  let S1 := savePurged [cancelPurge] S0 [trigger]
  let held := fun (S : Graph) => S.filter fun f => (S.ancestorsOf (deliver fs S env ++ givens.map (·.2))).contains f.id
  let R := savePurged [cancelPurge] (savePurged [cancelPurge] [] (held S0)) (held S1)
  (s.read S1 env, s.read R env)

/-- A batch is closed: its root, the batch. -/
def closePurge : PurgeCondition :=
  spec [("b", "Batch")] [unknown "k" "Closed" [path [role "batch" "Batch"] "b"]] (.composite [])

/-- **The purge of each root depends on arrival order**: two roots, an order
and a batch; the order's cancellation also points at the batch and at a
line of the order. Received all at once, the batch's closing purges the
cancellation and the cancellation purges the other line; the line received
last, after the cancellation is gone, is kept. -/
def orderDependence : List PurgeCondition × List (List Fact) × List (List Fact) :=
  let o : Fact := ⟨1, "Order", []⟩
  let b : Fact := ⟨2, "Batch", []⟩
  let x : Fact := ⟨3, "Line", [("order", 1)]⟩
  let y : Fact := ⟨4, "Line", [("order", 1)]⟩
  let c : Fact := ⟨5, "Cancelled", [("order", 1), ("batch", 2), ("line", 3)]⟩
  let k : Fact := ⟨6, "Closed", [("batch", 2)]⟩
  ([cancelPurge, closePurge], [[o, b, x, y, c, k]], [[o, b, x, c, k], [o, y]])

def purgeSaveOnCases : IO UInt32 := do
  for c in purgeCases do
    for (n, h) in purgeHistories c do
      let fails := saveFails savePurged c h
      -- The purge removes the payment the cancellation's feed joins (a positive sibling): the trigger is
      -- withheld from then on, so a replica that held the paid order never learns it was cancelled.
      -- A graph that breaks `sparesTriggers`: the purge of the other order removes the first's cancellation.
      if c.feed.name == "purge-triggers-not-spared" then
        IO.println s!"  purge on save, purge-triggers-not-spared ({n}): fails {fails}"
      else unless fails == (if c.feed.name == "purge-positive-sibling" then ["trigger withheld"] else []) do
        throw <| IO.userError s!"purge on save fails {fails} on {c.feed.name}, {n}"
  let some (lc, lh) := lateSuccessor | throw <| IO.userError "no vector purge-sibling-guarded"
  unless (saveFails savePurged lc lh).isEmpty do throw <| IO.userError "purge on save fails on the late successor"
  for (n, s, givens, before, trigger) in convergenceCounterexamples do
    let (replicator, replica) := convergenceReads s givens before trigger
    IO.println s!"  {n}: the replicator reads {replicator}, the purged replica {replica}"
    unless replicator != replica do
      throw <| IO.userError s!"{n} no longer shows that a purged replica need not converge"
  let (pcs, h1, h2) := orderDependence
  let ids := fun (h : List (List Fact)) => idsOf (h.foldl (savePurged pcs) [])
  IO.println s!"  the purge of each root, two arrival orders: {ids h1}, {ids h2}"
  unless ids h1 != ids h2 do throw <| IO.userError "the purge of each root no longer depends on arrival order"
  reportMutants "purge on save" <| saveMutants.map fun (label, save) =>
    (label, ((lc, "late successor", lh) :: purgeCases.flatMap fun c => (purgeHistories c).map fun (n, h) => (c, n, h)).filterMap
      fun (c, n, h) => if (saveFails save c h).all (saveFails savePurged c h).contains then none else some s!"{c.feed.name} ({n})")

/-! ## Trigger fetching (jinaga-spec#165 T19, explored 2026-12-15)

The user's next design, screened before any statement: every replica, the
replicator included, purges on save, and a replica that holds a fact of a
purge condition's root type reads that root's purge condition, given the
root, as a feed, and purges when a trigger arrives. A store is closed, so a
replica holding a purged fact holds its root, and the purge conditions say
which held facts are roots, with no model of roles.

A replica here is the replicator's store paged to a fixpoint (`fetchAll`):
what each read's feeds deliver, with predecessors, and, for each root it
holds, what the trigger read delivers, saved with the replica's own purge.
A history is a schedule of saves at the replicator and fetches by the
replica, ending with a fetch to the fixpoint. Three purges are screened:

* `savePurged` (above): #20's purge of each held root, decided on the store
  as saved. The trigger read delivers the root's triggers on the
  replicator's store.
* `saveGlobal`: every trigger of every held root, and its ancestors, spared
  from every purge (a change to #20's purge of the other root). The trigger
  read delivers triggers.
* `saveRecorded`: #20's purge of each root, decided on every fact the store
  has saved: the store keeps, for each root it purged, the ids its purge
  spares (the root's triggers and their ancestors), after the facts
  themselves are gone. The trigger read delivers that record, ids only.

Each fails convergence or arrival-order independence on a named history but
the last, which holds on every history here, under purge conditions whose
every result lies below one of its facts (`isTopped`, decided
from the purge condition's text). -/

/-- A store with its purge records: each root it purged, with the ids that
root's purge spares. Only `saveRecorded` writes records. -/
structure Kept where
  g : Graph
  recs : List (FactId × List FactId) := []

/-- A purge on save that may take records (`saveRecorded`). -/
abbrev Saver := List PurgeCondition → Kept → List Fact → List (FactId × List FactId) → Kept

/-- The facts of `g` whose type is the given type of a purge condition: the
roots a replica reads the triggers of. -/
def rootsIn (pcs : List PurgeCondition) (g : Graph) : List FactId :=
  (g.filter (isRootType pcs ·.type)).map (·.id)

/-- `savePurged` (#20's purge of each held root, decided on the store), and
the purge that spares every trigger and its ancestors from every root. -/
def perRoot : Saver := fun pcs H B _ => { g := savePurged pcs H.g B }

def purgeGlobal (pcs : List PurgeCondition) (g : Graph) : Graph :=
  let T := g.ancestorsOf ((g.roots pcs).flatMap (g.triggers pcs))
  g.part fun id => T.contains id || (g.roots pcs).all fun r => id == r || !(g.ancestorsOf [id]).contains r

def global : Saver := fun pcs H B _ => { g := purgeGlobal pcs (H.g ++ H.g.newIn B) }

/-- **Purge on save with records**: the batch's new facts and the records
`recs` received added, each held root's triggers on the store recorded with
their ancestors, and every fact some recorded root's purge removes dropped.
`spare r` is what the purge of `r` spares of a record (`Graph.purgeKeeps`'s
exceptions); the mutant that drops the trigger passes none. -/
def saveRecordedBy (spare : List FactId → List FactId) : Saver := fun pcs H B recs =>
  let g := H.g ++ H.g.newIn B
  let all := (H.recs ++ recs ++ (g.roots pcs).map fun r => (r, g.ancestorsOf (g.triggers pcs r))).eraseDups
  let K := fun r => spare ((all.filter (·.1 == r)).flatMap (·.2))
  { g := g.part fun id => all.all fun (r, _) => id == r || !(g.ancestorsOf [id]).contains r || (K r).contains id, recs := all }

def saveRecorded : Saver := saveRecordedBy id

/-- A replica's fetch, to a fixpoint: from the replicator's store `R`, what
the reads deliver, with predecessors, and, for the roots `roots` picks, the
trigger read (the triggers, with predecessors, or the records). -/
structure Fetch where
  /-- The roots whose trigger read the replica asks for, given the replicator's store, the
  replica's, and what the reads deliver. -/
  roots : List PurgeCondition → Graph → Graph → List FactId → List FactId := fun pcs _ Q _ => rootsIn pcs Q
  /-- The trigger read delivers the records rather than the triggers. -/
  records : Bool := false

def fetchAll (pcs : List PurgeCondition) (save : Saver) (how : Fetch) (reads : List (List Specification × Env))
    (R Q : Kept) : Kept :=
  (List.range (R.g.length + 2)).foldl (fun Q _ =>
    let ids := reads.flatMap fun (fs, env) => deliver fs R.g env
    let rs := how.roots pcs R.g Q.g ids
    let tids := if how.records then [] else rs.flatMap (R.g.triggers pcs)
    let anc := R.g.ancestorsOf (ids ++ tids)
    save pcs Q (R.g.filter (anc.contains ·.id)) (if how.records then R.recs.filter (rs.contains ·.1) else [])) Q

/-- A step of a history: a batch saved at the replicator, or a fetch by the replica. -/
abbrev Step := Option (List Fact)

/-- The replicator's store and the replica's after a history, ending with a fetch. -/
def runHistory (pcs : List PurgeCondition) (atR atQ : Saver) (how : Fetch) (reads : List (List Specification × Env))
    (steps : List Step) : Kept × Kept :=
  (steps ++ [none]).foldl (fun (R, Q) st => match st with
    | some B => (atR pcs R B [], Q)
    | none => (R, fetchAll pcs atQ how reads R Q)) ({ g := [] }, { g := [] })

/-- A design: the replicator's purge, the replica's, and how it fetches. -/
structure Design where
  atR : Saver
  atQ : Saver
  how : Fetch := {}

/-- What fails of a design on a history, for the read `s` given `env`, read
by the feeds `fs`: the reads differ (convergence), or a store holds a fact
its own purge removes (the store invariant: saving nothing more drops
nothing). -/
def fetchFails (d : Design) (pcs : List PurgeCondition) (s : Specification) (fs : List Specification) (env : Env)
    (steps : List Step) : List String :=
  let (R, Q) := runHistory pcs d.atR d.atQ d.how [(fs, env)] steps
  [("converge", s.read R.g env != s.read Q.g env),
   ("invariant", (d.atR pcs R [] []).g.length != R.g.length || (d.atQ pcs Q [] []).g.length != Q.g.length)]
    |>.filterMap fun (n, b) => if b then some n else none

/-- The designs screened: trigger fetching under each purge. -/
def designs : List (String × Design) :=
  [("#20 per root, triggers fetched", { atR := perRoot, atQ := perRoot }),
   ("every trigger spared, triggers fetched", { atR := global, atQ := global }),
   ("#20 per root with records, records fetched", { atR := saveRecorded, atQ := saveRecorded, how := { records := true } })]

/-- The mutants of the design with records (mutants first, before any statement). -/
def fetchMutants : List (String × Design) :=
  let recd : Design := { atR := saveRecorded, atQ := saveRecorded, how := { records := true } }
  let fetching := fun (roots : List PurgeCondition → Graph → Graph → List FactId → List FactId) =>
    { recd with how := { records := true, roots } }
  [("no trigger fetch", fetching fun _ _ _ _ => []),
   ("fetch only for roots a read walked", fetching fun pcs _ Q ids => (rootsIn pcs Q).filter ids.contains),
   ("fetch but no local purge", { recd with atQ := fun _ H B recs => { g := H.g ++ H.g.newIn B, recs := H.recs ++ recs } }),
   -- The rules share the trigger read only with a reader whose reads already deliver a trigger of the root.
   ("fetch with the trigger read refused by rules", fetching fun pcs R Q ids =>
      (rootsIn pcs Q).filter fun r => (R.triggers pcs r).any ids.contains),
   ("a local purge that removes the trigger", { recd with atQ := saveRecordedBy fun _ => [] })]

/-- Each purge vector's histories with the replica fetching after every save. -/
def fetchHistories : List (String × PurgeCase × List Step) :=
  purgeCases.flatMap fun c => (purgeHistories c).map fun (n, h) => (s!"{c.feed.name} ({n})", c, h.flatMap ([some ·, none]))

private def rl := role

/-- The lines of an order, given the order. -/
def linesOf : Specification := spec [("o", "Order")] [unknown "l" "Line" [path [rl "order" "Order"] "o"]] (fact "l")

/-- A history named for what it shows, with its purge conditions, its read, the givens and its steps. -/
abbrev Named := String × List PurgeCondition × Specification × List (String × FactId) × List Step

/-- **A trigger purged by another root.** Orders 1 and 7; order 7 cancelled
(c7); order 1 cancelled by a fact (c1) that also points at order 7; a line
of order 1. The replica reads the line, then c1 and c7 reach the
replicator together: the purge of order 7 removes c1, so the trigger read
of order 1 on the replicator's store is empty, and the replica keeps the
line the replicator purged. -/
def triggerPurgedByAnother : Named :=
  let o1 : Fact := ⟨1, "Order", []⟩
  let o7 : Fact := ⟨7, "Order", []⟩
  let c7 : Fact := ⟨8, "Cancelled", [("order", 7)]⟩
  let c1 : Fact := ⟨2, "Cancelled", [("order", 1), ("other", 7)]⟩
  let l : Fact := ⟨3, "Line", [("order", 1)]⟩
  ("a trigger purged by another root", [cancelPurge], linesOf, [("o", 1)], [some [o1], some [l], none, some [o7, c7, c1]])

/-- **An ancestor of another root's trigger.** Order 1 and its line 3,
cancelled (2); batch 4 closed (5) by a fact that also points at line 3.
Sparing every trigger and its ancestors keeps the line on the replicator;
the replica, which holds no fact of the batch, purges it. -/
def ancestorOfAnotherTrigger : Named :=
  let o1 : Fact := ⟨1, "Order", []⟩
  let l : Fact := ⟨3, "Line", [("order", 1)]⟩
  let c1 : Fact := ⟨2, "Cancelled", [("order", 1)]⟩
  let b : Fact := ⟨4, "Batch", []⟩
  let k : Fact := ⟨5, "Closed", [("batch", 4), ("line", 3)]⟩
  ("an ancestor of another root's trigger", [cancelPurge, closePurge], linesOf, [("o", 1)],
    [some [o1], some [l], none, some [c1], some [b, l, k]])

/-- **One purge condition, and no store of facts alone both converges and
ignores arrival order.** Orders 1 and 7, line 3 of order 1, order 1
cancelled (2), and order 7 cancelled by a fact (8) that also points at line
3; line 9 of order 7 comes last. A replica reading the lines of order 1
holds order 1, line 3 and, by its trigger read, cancellation 2: the same
whether cancellation 8 exists or not. So it purges line 3, and a store that
keeps cancellation 8 keeps line 3 (closure) and is not converged on. A
store that drops cancellation 8 then holds what it would hold had order 7
never been cancelled, so it keeps line 9 if it arrives last and not if it
arrives first (`arrivalOrders`). This history is the first branch. -/
def lineBelowAnotherTrigger : Named :=
  let o1 : Fact := ⟨1, "Order", []⟩
  let o7 : Fact := ⟨7, "Order", []⟩
  let l : Fact := ⟨3, "Line", [("order", 1)]⟩
  let c1 : Fact := ⟨2, "Cancelled", [("order", 1)]⟩
  let c7 : Fact := ⟨8, "Cancelled", [("order", 7), ("line", 3)]⟩
  ("one purge condition: an ancestor of another order's cancellation", [cancelPurge], linesOf, [("o", 1)],
    [some [o1], some [l], none, some [o7], some [c1], some [l, c7]])

/-- The histories of `convergenceCounterexamples` (purge on save without
trigger fetching), each with a fetch before the trigger. -/
def earlierCounterexamples : List Named :=
  convergenceCounterexamples.map fun (n, s, givens, before, trigger) =>
    (n, [cancelPurge], s, givens, before.map (some [·]) ++ [none, some [trigger]])

/-- **Arrival order.** Each entry is one set of facts in two schedules.
The first three show #20's purge of each root on the store depending on the
order, where sparing every trigger (`global`) and the records do not: one
purge condition with a trigger purged by another root; one with an
ancestor of another order's cancellation (`lineBelowAnotherTrigger`'s
facts, line 9 of order 7 last); two roots, the cancellation purged by the
batch's closing (`orderDependence`). The fourth, a purge condition that is
not `isTopped`, defeats `global` and the records too. -/
def arrivalOrders : List (String × List PurgeCondition × List (List Fact) × List (List Fact)) :=
  let o1 : Fact := ⟨1, "Order", []⟩
  let o7 : Fact := ⟨7, "Order", []⟩
  let c7 : Fact := ⟨8, "Cancelled", [("order", 7)]⟩
  let c1 : Fact := ⟨2, "Cancelled", [("order", 1), ("other", 7)]⟩
  let l : Fact := ⟨3, "Line", [("order", 1)]⟩
  let cu : Fact := ⟨1, "Customer", []⟩
  let r : Fact := ⟨2, "Order", [("customer", 1)]⟩
  let a : Fact := ⟨3, "Note", [("customer", 1), ("order", 2)]⟩
  let c : Fact := ⟨4, "Cancelled", [("order", 2)]⟩
  let d : Fact := ⟨5, "Flag", [("customer", 1)]⟩
  let (pcs, h1, h2) := orderDependence
  let l3 : Fact := ⟨3, "Line", [("order", 1)]⟩
  let c2 : Fact := ⟨2, "Cancelled", [("order", 1)]⟩
  let c8 : Fact := ⟨8, "Cancelled", [("order", 7), ("line", 3)]⟩
  let l9 : Fact := ⟨9, "Line", [("order", 7)]⟩
  [("one purge condition, a trigger purged by another root", [cancelPurge], [[o1, o7, c7, c1, l]], [[o1, o7, c7, c1], [l]]),
   ("one purge condition, an ancestor of another order's cancellation", [cancelPurge], [[o1, o7, l3, c2, c8, l9]], [[o1, o7, l3, c2, c8], [l9]]),
   ("two roots, the cancellation purged by the batch's closing", pcs, h1, h2),
   ("a purge condition not topped, breaking sparesTriggers", [cancelPurge, noteFlagPurge], [[cu, r, a, c, d]], [[cu, r, a, c], [d]])]

def triggerFetchOnCases : IO UInt32 := do
  unless [cancelPurge, deletePurge, closePurge].all (·.isTopped) && !noteFlagPurge.isTopped do
    throw <| IO.userError "isTopped no longer separates the purge conditions"
  let named := earlierCounterexamples ++ [triggerPurgedByAnother, ancestorOfAnotherTrigger, lineBelowAnotherTrigger]
  let failsOn := fun (d : Design) =>
    (fetchHistories.filterMap fun (n, c, st) =>
      let fails := fetchFails d c.pcs c.feed.spec (c.feed.spec.feedsUnder c.pcs) c.feed.env st ++
        fetchFails d c.pcs c.feed.spec c.feed.spec.feeds c.feed.env st
      if fails.isEmpty then none else some n) ++
    (named.filterMap fun (n, pcs, s, givens, st) =>
      let env := s.bindGivens (s.given.map fun l => (givens.lookup l.name).getD 0)
      if (fetchFails d pcs s (s.feedsUnder pcs) env st).isEmpty then none else some n)
  -- Which histories each design fails; the record design fails none.
  let expect : List (String × List String) :=
    [("#20 per root, triggers fetched", ["a trigger purged by another root"]),
     ("every trigger spared, triggers fetched", ["an ancestor of another root's trigger", "one purge condition: an ancestor of another order's cancellation"]),
     ("#20 per root with records, records fetched", [])]
  for (n, d) in designs do
    let f := failsOn d
    IO.println s!"  {n}: fails convergence or the store invariant on {f}"
    unless f == (expect.lookup n).getD [] do throw <| IO.userError s!"{n} fails on {f}"
  for (n, pcs, h1, h2) in arrivalOrders do
    let ids := fun (save : Saver) (h : List (List Fact)) =>
      idsOf (h.foldl (fun H B => save pcs H B []) { g := [] }).g
    let pr := (ids perRoot h1, ids perRoot h2)
    let gl := (ids global h1, ids global h2)
    let rc := (ids saveRecorded h1, ids saveRecorded h2)
    IO.println s!"  {n}: #20 per root {pr}, every trigger spared {gl}, with records {rc}"
    unless pr.1 != pr.2 do throw <| IO.userError s!"{n}: #20's purge of each root no longer depends on the order"
    unless (rc.1 == rc.2) == pcs.all (·.isTopped) && (gl.1 == gl.2) == pcs.all (·.isTopped) do
      throw <| IO.userError s!"{n}: order independence of the records or of global no longer follows isTopped"
  -- Order independence with records on every vector history, triggers first and last included.
  for c in purgeCases do
    let ids := fun (h : List (List Fact)) => idsOf (h.foldl (fun H B => saveRecorded c.pcs H B []) { g := [] }).g
    let all := ids [c.feed.graph]
    for (n, h) in purgeHistories c do
      unless ids h == all do throw <| IO.userError s!"with records, {c.feed.name} ({n}) depends on the order"
  -- Requirement 3 with records: neither cut G under the purge conditions nor production's cut sends from the
  -- replicator's store a fact the vector's purge removes, on every history.
  for c in purgeCases do
    for (n, h) in purgeHistories c do
      let R := h.foldl (fun H B => saveRecorded c.pcs H B []) { g := [] }
      let keep := c.feed.graph.purgeKeeps c.pcs c.root
      unless [c.feed.spec.feedsUnder c.pcs, c.feed.spec.feeds].all (fun fs => (deliver fs R.g c.feed.env).all keep) do
        throw <| IO.userError s!"with records, {c.feed.name} ({n}) sends a purged fact"
  -- The extra feeds: one trigger read per root the replica holds and purge condition on its type.
  let reads := fetchHistories.map fun (_, c, st) =>
    let Q := (runHistory c.pcs saveRecorded saveRecorded { records := true } [(c.feed.spec.feedsUnder c.pcs, c.feed.env)] st).2
    (rootsIn c.pcs Q.g).length
  IO.println s!"  trigger reads per replica, over {reads.length} vector histories: at most {reads.foldl max 0}, in all {reads.foldl (· + ·) 0}"
  -- The trigger read as a feed of facts sends triggers the read does not permit (statement P); records send ids.
  let beyond := purgeCases.filter fun c =>
    let t := c.feed.spec.purgeForm c.pcs
    let g := c.feed.graph
    (g.triggers c.pcs c.root).any (!(t.permitted g c.feed.env (t.purgeTags c.pcs)).contains ·)
  IO.println s!"  triggers the read does not permit, on {beyond.length} of {purgeCases.length} purge vectors: {beyond.map (·.feed.name)}"
  unless !beyond.isEmpty do throw <| IO.userError "every trigger is now permitted by the read"
  reportMutants "trigger fetch" <| fetchMutants.map fun (n, d) => (n, failsOn d)

/-- A random graph for the trigger-fetch screen: orders, batches, lines,
cancellations, closings and notes, each role pointing at an earlier fact,
mostly of the role's type but sometimes of any (the replicator knows no
model of roles). -/
def genPurgeGraph (n : Nat) : Gen Graph := do
  let mut g : Graph := []
  for i in [0:n] do
    let ty ← pick ["Order", "Order", "Batch", "Line", "Line", "Cancelled", "Closed", "Note"]
    let mut ps : List (String × FactId) := []
    if i > 0 then
      for (rn, rt) in [("order", "Order"), ("batch", "Batch"), ("line", "Line"), ("other", "")] do
        if ← chance 1 2 then
          let typed := g.filter (·.type == rt)
          let p ← if !typed.isEmpty && (← chance 3 4) then pick typed else pick g
          ps := ps ++ [(rn, p.id)]
    g := g ++ [⟨i, ty, ps⟩]
  return g

/-- A schedule of closed batches: a random unsent fact with all its
ancestors, a fetch by the replica now and then. -/
def genSchedule (g : Graph) : Gen (List Step) := do
  let mut left := g.map (·.id)
  let mut out : List Step := []
  for _ in [0:g.length] do
    if left.isEmpty then break
    let x ← pick left
    let anc := g.ancestorsOf [x]
    left := left.filter (!anc.contains ·)
    out := out ++ [some (g.filter (anc.contains ·.id))]
    if ← chance 1 2 then out := out ++ [none]
  return out

/-- **Screen of the record design on random graphs** (`check-feeds
trigger seeds n`, not run by `scripts/verify.sh`): on each graph and two
random schedules of closed batches, the replica reads what the replicator
reads, for four reads and both cuts, and the replicator's store does not
depend on the schedule. Prints each design's failures. -/
def triggerScreen (seeds perSeed : Nat) : IO UInt32 := do
  let pcs := [cancelPurge, closePurge]
  let rd := fun (gv gt : String) (ms : List Match) => spec [(gv, gt)] ms (fact (ms.head!.unknown.name))
  let reads : List (String × Specification) :=
    [("Order", linesOf),
     ("Batch", rd "b" "Batch" [unknown "x" "Line" [path [rl "batch" "Batch"] "b"]]),
     ("Batch", rd "b" "Batch" [unknown "o" "Order" [path [rl "batch" "Batch"] "b",
        notExists [unknown "c" "Cancelled" [path [rl "order" "Order"] "o"]]]]),
     ("Line", rd "l" "Line" [unknown "n" "Note" [path [rl "line" "Line"] "l"]])]
  let mut fails : Std.HashMap String Nat := {}
  let mut orders := 0
  let mut ordersPerRoot := 0
  let mut total := 0
  for seed in [1:seeds + 1] do
    let mut gen : StdGen × Nat := (mkStdGen seed, 0)
    for _ in [0:perSeed] do
      let ((g, h1, h2), g') := (do
        let g ← genPurgeGraph (5 + (← below 5))
        return (g, ← genSchedule g, ← genSchedule g)).run gen
      gen := g'
      total := total + 1
      let store := fun (sv : Saver) (h : List Step) => idsOf (runHistory pcs sv sv {} [] h).1.g
      if store saveRecorded h1 != store saveRecorded h2 then orders := orders + 1
      if store perRoot h1 != store perRoot h2 then ordersPerRoot := ordersPerRoot + 1
      for (n, d) in designs do
        let bad := reads.any fun (gt, s) => (g.filter (·.type == gt)).any fun x =>
          let env := s.bindGivens [x.id]
          [s.feedsUnder pcs, s.feeds].any fun fs => [h1, h2].any fun h => !(fetchFails d pcs s fs env h).isEmpty
        if bad then fails := fails.insert n (fails.getD n 0 + 1)
  IO.println s!"{total} graphs; the replicator's store depends on the schedule on {ordersPerRoot} with #20 per root, on {orders} with records"
  for (n, _) in designs do IO.println s!"  {n}: fails on {fails.getD n 0}"
  return if orders == 0 && fails.getD "#20 per root with records, records fetched" 0 == 0 then 0 else 1

/-! ## Who may read a record (jinaga-spec#165 T19b, 2026-12-15, stopped)

T19 proposed that a record read be permitted when the root is within
`/load`'s reach for the reader (`Replicator.load`: the facts a page served
to the reader named, and their ancestors, on the current store). That
reach is computed on the store as purged. Once the purge removes the
served fact below a root, the root is no longer an ancestor of anything
the reader was served, so the read is refused just when the replica needs
the record. This happens whether or not `Session.refresh` dropped the
served fact.

The screen runs the record design with four permissions, each with the
served ids kept for good or refreshed to what the pages name now:

* `loadNow`: `/load`'s reach on the current store (T19's proposal);
* `beforePurge` (option A): also every root whose record a save wrote
  while the reader's reach on that save's store, before its purge, held it;
* `tombstones` (option B): records also keep the ids their purge removed,
  and the reach goes from a removed id to its root;
* `anyHeld`: every root the replica holds (holding the id is permission,
  which T19 rejected). -/

/-- Who may read a record. -/
inductive RecordPerm | loadNow | beforePurge | tombstones | anyHeld
deriving BEq

/-- The replicator, one replica, and what the replicator remembers about that
replica's reader: the ids its pages named (`served`), the roots granted before
a purge (option A) and the ids each record's purge removed (option B). -/
structure ReachState where
  R : Kept := { g := [] }
  Q : Kept := { g := [] }
  served : List FactId := []
  granted : List FactId := []
  removed : List (FactId × FactId) := []

/-- The roots whose record the replica's reader may read. -/
def ReachState.reach (p : RecordPerm) (st : ReachState) : List FactId :=
  match p with
  | .tombstones => (List.range (st.R.g.length + st.removed.length + 2)).foldl (fun xs _ =>
      (st.R.g.ancestorsOf (xs ++ (st.removed.filter (xs.contains ·.2)).map (·.1))).eraseDups) st.served
  | .beforePurge => st.R.g.ancestorsOf st.served ++ st.granted
  | _ => st.R.g.ancestorsOf st.served

/-- A history under the record design, the record read permitted by `p`. The
served ids are refreshed at each page when `refresh` is set. -/
def runReach (p : RecordPerm) (refresh : Bool) (pcs : List PurgeCondition) (reads : List (List Specification × Env))
    (steps : List Step) : ReachState :=
  (steps ++ [none]).foldl (fun st step => match step with
    | some B =>
      let pre : Graph := st.R.g ++ st.R.g.newIn B
      let R' : Kept := saveRecorded pcs st.R B []
      let gone : List FactId := (pre.filter fun (f : Fact) => !R'.g.any fun (y : Fact) => y.id == f.id).map Fact.id
      let roots : List FactId := R'.recs.map Prod.fst
      { st with R := R',
                removed := st.removed ++ gone.flatMap fun x => (roots.filter fun r => x != r && (pre.ancestorsOf [x]).contains r).map (·, x),
                granted := st.granted ++ roots.filter (pre.ancestorsOf st.served).contains }
    | none => (List.range (st.R.g.length + 2)).foldl (fun st _ =>
        let ids := reads.flatMap fun (fs, env) => deliver fs st.R.g env
        let st := { st with served := if refresh then ids else (st.served ++ ids).eraseDups }
        let rs := (rootsIn pcs st.Q.g).filter fun r => p == RecordPerm.anyHeld || (st.reach p).contains r
        let anc := st.R.g.ancestorsOf ids
        { st with Q := saveRecorded pcs st.Q (st.R.g.filter (anc.contains ·.id)) (st.R.recs.filter (rs.contains ·.1)) }) st)
    {}

/-- The permissions screened, with the served ids kept or refreshed. -/
def recordPerms : List (String × RecordPerm × Bool) :=
  [("/load's reach, served kept", .loadNow, false), ("/load's reach, served refreshed", .loadNow, true),
   ("A: reach before the purge, served kept", .beforePurge, false), ("A: reach before the purge, served refreshed", .beforePurge, true),
   ("B: records keep removed ids, served kept", .tombstones, false), ("B: records keep removed ids, served refreshed", .tombstones, true),
   ("any held root, served kept", .anyHeld, false), ("any held root, served refreshed", .anyHeld, true)]

/-- The read under permission `p` converges on a history: the replica reads what the replicator reads. -/
def reachConverges (p : RecordPerm) (refresh : Bool) (pcs : List PurgeCondition) (s : Specification) (fs : List Specification)
    (env : Env) (steps : List Step) : Bool :=
  let st := runReach p refresh pcs [(fs, env)] steps
  s.read st.R.g env == s.read st.Q.g env

/-- **The smallest counterexample to `/load`'s reach**: the lines of order 1;
the order and line 3, a fetch, then cancellation 2. The replicator purges line
3 and records `(1, [2, 1])`; the replica's reader was served line 3, but line 3
is gone from the replicator's store, so order 1 is in no reach and the replica
keeps the line. -/
def reachSmallest : Named :=
  ("lines of order 1: the order and line 3, a fetch, then cancellation 2", [cancelPurge], linesOf, [("o", 1)],
    [some [⟨1, "Order", []⟩, ⟨3, "Line", [("order", 1)]⟩], none, some [⟨2, "Cancelled", [("order", 1)]⟩]])

/-- The histories of each permission that do not converge, vector histories and named. -/
def reachFails (p : RecordPerm) (refresh : Bool) : List String :=
  let named := earlierCounterexamples ++ [triggerPurgedByAnother, ancestorOfAnotherTrigger, lineBelowAnotherTrigger, reachSmallest]
  (fetchHistories.filterMap fun (n, c, st) =>
    if [c.feed.spec.feedsUnder c.pcs, c.feed.spec.feeds].all (reachConverges p refresh c.pcs c.feed.spec · c.feed.env st)
    then none else some n) ++
  (named.filterMap fun (n, pcs, s, givens, st) =>
    let env := s.bindGivens (s.given.map fun l => (givens.lookup l.name).getD 0)
    if [s.feeds, s.feedsUnder pcs].all (reachConverges p refresh pcs s · env st) then none else some n)

def recordReachOnCases : IO UInt32 := do
  for (n, p, refresh) in recordPerms do
    let f := reachFails p refresh
    IO.println s!"  record read, {n}: does not converge on {f.length}: {f}"
    -- `/load`'s reach fails on the smallest history either way; A and B with the served ids kept,
    -- and any held root, converge on every history.
    let expectFail := p == .loadNow || (p == .tombstones && refresh)
    unless (f.contains reachSmallest.1) == expectFail && (f.isEmpty == !expectFail) do
      throw <| IO.userError s!"record read, {n}: the screen changed: {f}"
  return 0

/-- **The permissions on random graphs** (`check-feeds reach seeds n`, not run by
`scripts/verify.sh`), the graphs, schedules and reads of `triggerScreen`. -/
def reachScreen (seeds perSeed : Nat) : IO UInt32 := do
  let pcs := [cancelPurge, closePurge]
  let rd := fun (gv gt : String) (ms : List Match) => spec [(gv, gt)] ms (fact (ms.head!.unknown.name))
  let reads : List (String × Specification) :=
    [("Order", linesOf),
     ("Batch", rd "b" "Batch" [unknown "x" "Line" [path [rl "batch" "Batch"] "b"]]),
     ("Batch", rd "b" "Batch" [unknown "o" "Order" [path [rl "batch" "Batch"] "b",
        notExists [unknown "c" "Cancelled" [path [rl "order" "Order"] "o"]]]]),
     ("Line", rd "l" "Line" [unknown "n" "Note" [path [rl "line" "Line"] "l"]])]
  let mut fails : Std.HashMap String Nat := {}
  let mut total := 0
  for seed in [1:seeds + 1] do
    let mut gen : StdGen × Nat := (mkStdGen seed, 0)
    for _ in [0:perSeed] do
      let ((g, h1, h2), g') := (do
        let g ← genPurgeGraph (5 + (← below 5))
        return (g, ← genSchedule g, ← genSchedule g)).run gen
      gen := g'
      total := total + 1
      for (n, p, refresh) in recordPerms do
        let bad := reads.any fun (gt, s) => (g.filter (·.type == gt)).any fun x =>
          let env := s.bindGivens [x.id]
          [s.feedsUnder pcs, s.feeds].any fun fs => [h1, h2].any fun h => !reachConverges p refresh pcs s fs env h
        if bad then fails := fails.insert n (fails.getD n 0 + 1)
  IO.println s!"{total} graphs"
  for (n, _) in recordPerms do IO.println s!"  record read, {n}: does not converge on {fails.getD n 0}"
  return 0

/-! ## Guarded reads and purge on save (jinaga-spec#165 T19b)

The records stop above showed no permission for a purge record converges
without per-reader state, so T19b keeps #20's purge on save (`savePurged`)
and asks the reads to be guarded (`Specification.isGuardedRead`). These
screens stand in for the three theorems of T19b not yet proved, on graphs of
a small model (`guardedModel`) with roles that sometimes point at any
earlier fact, since the replicator knows no model:

* **Trigger delivery.** The feeds of a guarded read deliver the triggers of
  every root they deliver (`deliversTriggers`).
* **Pair convergence.** A replica that holds what a guarded top-level read
  `T` delivers, and for each root `T` reads what a secondary read `S` given
  that root delivers, all with predecessors and purged on save, reads what
  the replicator reads: `T`, and `S` given each root `T`'s feeds still
  deliver. The replicator's store is `purgeRoots` of every fact saved, in
  any arrival order. Hypotheses: `sparesTriggers` on the graph, and
  `purgeSpares` for `T` at every root and for `S` at every root but its
  given (the graph hypothesis of `feedsUnder_purge`).
* **Bounded oracle.** A guarded read never returns a root with a trigger, so
  a secondary read given a root it permits never shows a purge; and a root
  it would return but for its triggers has them delivered by its feeds, so
  a refusal shows nothing the feeds do not already send.

Each screen also counts the statement mutants it refutes: the store as what
the replica was ever sent, `S` given every root `T` ever read, the store
without `sparesTriggers`, and the oracle of an unguarded read. -/

/-- The model of the guarded screens: each type with its roles. `K` is a
clerk of a store `R`, `Z` a clerk's suspension, `A` an order, `L` a line, `H` a hold, `N` a note on a line, `X`
a cancellation, `Y` a line's removal. -/
def guardedModel : List (Name × List (Name × Name)) :=
  [("K", [("r", "R")]), ("Z", [("k", "K")]), ("A", [("k", "K")]), ("A", [("k", "K")]), ("L", [("a", "A")]), ("L", [("a", "A")]), ("H", [("a", "A")]), ("N", [("l", "L")]), ("X", [("a", "A")]), ("Y", [("l", "L")])]

/-- A graph of `guardedModel`: two stores, then facts with each role to an
earlier fact of its type, sometimes to two; with chance `u` in 6, a role
`z` to any earlier fact. -/
def genModelGraph (size u : Nat) : Gen Graph := do
  let mut facts : Graph := [⟨0, "R", []⟩, ⟨1, "R", []⟩]
  for i in [2:size] do
    let (ty, roles) ← pick guardedModel
    let mut preds : List (String × Nat) := []
    let mut ok := true
    for (rn, rt) in roles do
      let ts := facts.filter (·.type == rt)
      if ts.isEmpty then ok := false else
        preds := preds ++ [(rn, (← pick ts).id)]
        if ← chance 1 8 then preds := preds ++ [(rn, (← pick ts).id)]
    if !ok then continue
    if ← chance u 6 then preds := preds ++ [("z", (← pick facts).id)]
    facts := facts ++ [⟨i, ty, preds⟩]
  return facts

/-- An order is cancelled; a line is removed; an order is cancelled and held
(two matches joined only through the order: not `isTopped`). -/
def cancelA : PurgeCondition := spec [("o", "A")] [unknown "c" "X" [path [rl "a" "A"] "o"]] (.composite [])
def removeL : PurgeCondition := spec [("l", "L")] [unknown "y" "Y" [path [rl "l" "L"] "l"]] (.composite [])
def cancelHeldA : PurgeCondition :=
  spec [("o", "A")] [unknown "c" "X" [path [rl "a" "A"] "o"], unknown "e" "H" [path [rl "a" "A"] "o"]] (.composite [])

/-- The purge conditions of a run, and the guard of an order `o`. -/
def guardedPcs : List (List PurgeCondition × (Name → Condition)) :=
  [([cancelA], fun o => notExists [unknown (o ++ "x") "X" [path [rl "a" "A"] o]]),
   ([cancelA, removeL], fun o => notExists [unknown (o ++ "x") "X" [path [rl "a" "A"] o]]),
   ([cancelHeldA], fun o => notExists [unknown (o ++ "x") "X" [path [rl "a" "A"] o], unknown (o ++ "e") "H" [path [rl "a" "A"] o]])]

/-- A line match below `o`, guarded when lines are roots. -/
def genLine (lroot : Bool) (n o : Name) : Gen Match := do
  let mut cs := [path [rl "a" "A"] o]
  if lroot then cs := cs ++ [notExists [unknown (n ++ "y") "Y" [path [rl "l" "L"] n]]]
  if ← chance 1 3 then cs := cs ++ [notExists [unknown (n ++ "n") "N" [path [rl "l" "L"] n]]]
  return unknown n "L" cs

/-- A top-level read of a store's orders by its clerks, suspended or not,
guarded by `guard`, with holds, payments, lines and notes. -/
def genTop (lroot : Bool) (guard : Name → Condition) : Gen Specification := do
  let k := unknown "k" "K" ([path [rl "r" "R"] "s"] ++
    if ← chance 1 2 then [notExists [unknown "z" "Z" [path [rl "k" "K"] "k"]]] else [])
  let mut cs := [path [rl "k" "K"] "k", guard "o"]
  if ← chance 1 2 then cs := cs ++ [notExists [unknown "h" "H" [path [rl "a" "A"] "o"]]]
  if ← chance 1 4 then cs := cs ++ [exists' [unknown "p" "H" [path [rl "a" "A"] "o"]]]
  if ← chance 1 3 then cs := (cs.take 1) ++ (cs.drop 2) ++ [guard "o"]
  let mut ms := [k, unknown "o" "A" cs]
  if ← chance 1 3 then ms := ms ++ [← genLine lroot "l" "o"]
  let mut comps : List Component := [.fact "o" "o"]
  if ← chance 1 2 then
    let l ← genLine lroot "cl" "o"
    let inner : Projection := if ← chance 1 2 then .composite [.fact "cl" "cl",
        .specification "notes" [unknown "cn" "N" [path [rl "l" "L"] "cl"]] (.composite [.fact "cn" "cn"])]
      else .composite [.fact "cl" "cl"]
    comps := comps ++ [.specification "lines" [l] inner]
  if ← chance 1 3 then comps := comps ++ [.specification "holds" [unknown "ch" "H" [path [rl "a" "A"] "o"]] (.composite [.fact "ch" "ch"])]
  return spec [("s", "R")] ms (.composite comps)

/-- A secondary read given an order. -/
def genSecondary (lroot : Bool) : Gen Specification := do
  match ← below 3 with
  | 0 => return spec [("o", "A")] [← genLine lroot "l" "o"] (.composite [.fact "l" "l",
      .specification "notes" [unknown "n2" "N" [path [rl "l" "L"] "l"]] (.composite [.fact "n2" "n2"])])
  | 1 => return spec [("o", "A")] [unknown "h" "H" [path [rl "a" "A"] "o"]] (fact "h")
  | _ => return spec [("o", "A")] [← genLine lroot "l" "o", unknown "n" "N" [path [rl "l" "L"] "l"]] (fact "n")

/-- The replicator's store, the replica's, the roots `T` has read at the
replica, and every fact a read has delivered. -/
structure PairState where
  R : Graph := []
  Q : Graph := []
  roots : List FactId := []
  ever : List FactId := []

/-- The orders `T` reads on `g`. -/
def readRoots (pcs : List PurgeCondition) (T : Specification) (g : Graph) (env : Env) : List FactId :=
  ((T.read g env).flatten.filterMap id).filter fun x => (g.factOf x).any (isRootType pcs ·.type)

/-- The replica's fetch, to a fixpoint: what `T` delivers, and `S` given
each root `T` has read, with predecessors, purged on save. -/
def pairFetch (pcs : List PurgeCondition) (T S : Specification) (env : Env) (st : PairState) : PairState :=
  (List.range (st.R.length + 3)).foldl (fun st _ =>
    let ids := ((T, env) :: st.roots.map fun r => (S, S.bindGivens [r])).flatMap fun (s, e) => deliver (s.feedsUnder pcs) st.R e
    let anc := st.R.ancestorsOf (ids ++ T.given.filterMap (env ·.name) ++ st.roots)
    let Q := savePurged pcs st.Q (st.R.filter (anc.contains ·.id))
    { st with Q, ever := (st.ever ++ ids).eraseDups, roots := (st.roots ++ readRoots pcs T Q env).eraseDups }) st

/-- A schedule of saves at the replicator and fetches, ending with a fetch. -/
def pairRun (pcs : List PurgeCondition) (T S : Specification) (env : Env) (steps : List Step) : PairState :=
  (steps ++ [none]).foldl (fun st step => match step with
    | some B => { st with R := savePurged pcs st.R B }
    | none => pairFetch pcs T S env st) {}

/-! ### Roots inside conditions (jinaga-spec#165 T19b)

Clause (b) refuses every match of a root's type inside a condition other
than a purge condition. Each narrower clause screened was refuted by a case
this generator did not produce at first (`purge-guard-root-in-*`,
`purge-guard-root-beside-root`, `purge-guard-root-in-root`), so it is kept
as it is. The screen now draws those shapes too: it checks that every read
`isGuardedRead` admits delivers its triggers (none of these is admitted),
and counts the refused reads that do not. -/

/-- A clerk's read with an order written inside its conditions: in a
positive or a negative condition, sometimes two deep, sometimes beside a
suspension, a positive sibling, a sibling that holds another root (an
order, or a line reached by `z`, guarded when lines are roots), or a hold
and a line on the order. Sometimes, instead, a read of guarded orders with
a guarded line, of the order or reached by `z`, in a positive condition on
the order. -/
def genNested (lroot : Bool) (guard : Name → Condition) : Gen Specification := do
  let line := fun (n : Name) (cs : List Condition) =>
    unknown n "L" (cs ++ if lroot then [notExists [unknown (n ++ "y") "Y" [path [rl "l" "L"] n]]] else [])
  if ← chance 1 4 then
    let lp := if ← chance 1 2 then path [rl "a" "A"] "o" else path [rl "z" "K"] "k"
    return spec [("s", "R")] [unknown "k" "K" [path [rl "r" "R"] "s"],
      unknown "o" "A" [path [rl "k" "K"] "k", guard "o", exists' [line "l" [lp]]]] (fact "o")
  let mut ocs := [path [rl "k" "K"] "k", guard "o"]
  if ← chance 1 3 then ocs := ocs ++ [notExists [unknown "h" "H" [path [rl "a" "A"] "o"]]]
  if ← chance 1 3 then ocs := ocs ++ [exists' [unknown "l" "L" [path [rl "a" "A"] "o",
    notExists [unknown "n" "N" [path [rl "l" "L"] "l"]]]]]
  if ← chance 1 4 then ocs := ocs ++ [notExists [line "m" [path [rl "a" "A"] "o"]]]
  let o := unknown "o" "A" ocs
  let inner : Condition ← do
    if ← chance 1 4 then
      -- Two deep: a suspension of the clerk, then the order beside it.
      let w := unknown "w" "Z" [path [rl "k" "K"] "k"]
      let wrap := if ← chance 1 2 then exists' [o] else notExists [o]
      pure (if ← chance 2 3 then exists' [.mk w.unknown (w.conditions ++ [wrap])] else notExists [.mk w.unknown (w.conditions ++ [wrap])])
    else pure (if ← chance 2 3 then exists' [o] else notExists [o])
  let mut kcs := [path [rl "r" "R"] "s", inner]
  if ← chance 1 2 then kcs := kcs ++ [notExists [unknown "z" "Z" [path [rl "k" "K"] "k"]]]
  if ← chance 1 3 then kcs := kcs ++ [exists' [unknown "y" "Z" [path [rl "k" "K"] "k"]]]
  if ← chance 1 2 then
    -- A sibling that holds another root, negative or positive.
    let sib := if ← chance 1 2 then line "l2" [path [rl "z" "K"] "k"] else unknown "o2" "A" [path [rl "k" "K"] "k", guard "o2"]
    kcs := kcs ++ [if ← chance 2 3 then notExists [sib] else exists' [sib]]
  if ← chance 1 4 then kcs := kcs.rotateRight 1
  let mut comps : List Component := [.fact "k" "k"]
  if ← chance 1 3 then comps := comps ++ [.specification "orders" [unknown "co" "A" [path [rl "k" "K"] "k", guard "co"]]
    (.composite [.fact "co" "co"])]
  return spec [("s", "R")] [unknown "k" "K" kcs] (.composite comps)

/-- **Roots inside conditions on random graphs**: trigger delivery for
each read `isGuardedRead` admits, and, for each it refuses, whether it
delivers a root without its trigger. -/
def nestedScreen (seeds perSeed : Nat) : IO (Std.HashMap String (Nat × Nat)) := do
  let mut stats : Std.HashMap String (Nat × Nat) := {}
  let tally := fun (m : Std.HashMap String (Nat × Nat)) (k : String) (fail : Bool) =>
    let (n, f) := m.getD k (0, 0); m.insert k (n + 1, if fail then f + 1 else f)
  for seed in [1:seeds + 1] do
    let mut gen : StdGen × Nat := (mkStdGen seed, 0)
    for i in [0:perSeed] do
      let (pcs, guard) := guardedPcs.getD (i % 3) ([], fun _ => path [] "")
      let ((T, g, env), g') := (do
        let T ← genNested (pcs.length == 2) guard
        let g ← genModelGraph (10 + (← below 10)) (← pick [0, 1, 3])
        return (T, g, T.bindGivens [← pick [0, 1]])).run gen
      gen := g'
      unless feedReady T do continue
      let ok := deliversTriggers pcs (T.feedsUnder pcs) g env
      if T.isGuardedRead pcs then stats := tally stats "trigger delivery, the nested reads isGuardedRead admits" !ok
      else stats := tally stats "mutant: a root inside any condition, on the reads isGuardedRead refuses" !ok
  return stats

/-- The first form of `Graph.sparesTriggers`: no root's purge removes
another root's trigger, or an ancestor of one, whether or not it keeps that
root. The screen counts the runs where only the weak form holds. -/
def sparesTriggersStrong (g : Graph) (pcs : List PurgeCondition) : Bool :=
  (g.roots pcs).all fun r => (g.roots pcs).all fun r' =>
    r == r' || (g.ancestorsOf (g.triggers pcs r)).all (g.purgeKeeps pcs r')

/-- **The guarded screens on random graphs** (`check-feeds guarded seeds n`;
`scripts/verify.sh` runs a few seeds through `purgeScreens`): counts, per
statement, the runs it is checked on and fails on. A statement of T19b fails
on none; each mutant fails on some. -/
def guardedScreen (seeds perSeed : Nat) : IO (Std.HashMap String (Nat × Nat)) := do
  let mut stats : Std.HashMap String (Nat × Nat) := {}
  let tally := fun (m : Std.HashMap String (Nat × Nat)) (k : String) (fail : Bool) =>
    let (n, f) := m.getD k (0, 0); m.insert k (n + 1, if fail then f + 1 else f)
  for seed in [1:seeds + 1] do
    let mut gen : StdGen × Nat := (mkStdGen seed, 0)
    for i in [0:perSeed] do
      let (pcs, guard) := guardedPcs.getD (i % 3) ([], fun _ => path [] "")
      let lroot := pcs.length == 2
      let ((T, U, S, g, h1, h2, env), g') := (do
        let T ← genTop lroot guard
        let U ← genTop lroot fun _ => path [rl "k" "K"] "k"
        let S ← genSecondary (lroot && (← chance 1 2))
        let g ← genModelGraph (10 + (← below 10)) (← pick [0, 1, 3])
        return (T, U, S, g, ← genSchedule g, ← genSchedule g, T.bindGivens [← pick [0, 1]])).run gen
      gen := g'
      unless feedReady T && feedReady S && T.isGuardedRead pcs && !U.isGuardedRead pcs do continue
      let F := T.feedsUnder pcs
      let rs := g.roots pcs
      -- Trigger delivery, and the oracle: no root with a trigger is read.
      stats := tally stats "trigger delivery" !(deliversTriggers pcs F g env)
      stats := tally stats "oracle: a guarded read returns no root with a trigger" ((readRoots pcs T g env).any rs.contains)
      -- The mutant: an unguarded read returns a root, and the secondary read given it shows the purge.
      stats := tally stats "mutant: an unguarded read hides the purge" ((readRoots pcs U g env).any fun r => rs.contains r &&
        !sameSet (S.read g (S.bindGivens [r])) (S.read (g.purgeRoots pcs) (S.bindGivens [r])))
      let A := pairRun pcs T S env h1
      let B := pairRun pcs T S env h2
      let sp := fun (s : Specification) (e : Env) (skip : Option FactId) =>
        let t := s.purgeForm pcs
        rs.all fun r => skip == some r || purgeSpares t (t.purgeTags pcs) pcs g e r
      let hypsS := (A.roots ++ B.roots).all fun r => sp S (S.bindGivens [r]) (some r)
      let hyps := sp T env none && hypsS
      let st := g.sparesTriggers pcs
      let storeIs := fun (P : Graph) => idsOf A.R == idsOf P && idsOf B.R == idsOf P
      let readsT := fun (x : PairState) => sameSet (T.read x.Q env) (T.read x.R env)
      let readsS := fun (x : PairState) (roots : List FactId) =>
        roots.all fun r => sameSet (S.read x.Q (S.bindGivens [r])) (S.read x.R (S.bindGivens [r]))
      let live := fun (x : PairState) => x.roots.filter (deliver F x.R env).contains
      let weakOnly := st && !sparesTriggersStrong g pcs
      if st then stats := tally stats "store is purgeRoots, any order" !(storeIs (g.purgeRoots pcs))
      else stats := tally stats "mutant: store is purgeRoots without sparesTriggers" !(storeIs (g.purgeRoots pcs))
      if weakOnly then stats := tally stats "store is purgeRoots, any order: of which only the weak sparesTriggers holds" !(storeIs (g.purgeRoots pcs))
      let conv := [A, B].all fun x => readsT x && readsS x (live x)
      if st && sp T env none && !hypsS then
        stats := tally stats "mutant: pair convergence without purgeSpares for S at the other roots" !conv
      unless st && hyps do continue
      let hit := A.ever.any fun φ => !(g.purgeRoots pcs).any (·.id == φ)
      stats := tally stats "runs with hypotheses where a purged fact was sent" !hit
      stats := tally stats "pair convergence" !conv
      if weakOnly then stats := tally stats "pair convergence: of which only the weak sparesTriggers holds" !conv
      stats := tally stats "mutant: S converges given every root T read" !([A, B].all fun x => readsS x x.roots)
      stats := tally stats "mutant: replica's store is the replicator's, cut to what was sent" !([A, B].all fun x =>
        idsOf x.Q == idsOf (x.R.filter fun f => (g.ancestorsOf (x.ever ++ T.given.filterMap (fun l => env l.name) ++ x.roots)).contains f.id))
      -- The oracle is bounded: a root `T` would read but for its triggers has them delivered by `T`'s feeds.
      stats := tally stats "oracle bounded" !([A, B].all fun x => (x.R.roots pcs).all fun r =>
        let ts := x.R.triggers pcs r
        !(readRoots pcs T (x.R.part fun id => !(x.R.ancestorsOf [id]).any ts.contains) env).contains r ||
          ts.all (deliver F x.R env).contains)
  return stats

/-- Order 1 cancelled (2), held (3), then the cancellation revoked (4),
under a purge condition that is not of #20's shape (`revocablePurge`). -/
def shapeHistory : Graph :=
  [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩, ⟨3, "Hold", [("order", 1)]⟩,
    ⟨4, "Revoked", [("cancelled", 2)]⟩]

/-- An order with a line and the line's note; the line removed (4), the
order cancelled (5): two roots, the line below the order. -/
def nestedHistory : Graph :=
  [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Line", [("order", 1)]⟩, ⟨3, "Note", [("line", 2)]⟩,
    ⟨4, "Removed", [("line", 2)]⟩, ⟨5, "Cancelled", [("order", 1)]⟩]

def nestedPcs : List PurgeCondition := [cancelPurge, removePurge]

/-- A store's guarded orders (`T`), the notes of an order's lines (`S`),
and the history: order 4 with line 6 and its note 7, a fetch, then line 6
removed (8). -/
def otherRootHistory : Specification × Specification × List Step :=
  (spec [("s", "R")] [unknown "k" "K" [path [rl "r" "R"] "s"],
      unknown "o" "A" [path [rl "k" "K"] "k", notExists [unknown "ox" "X" [path [rl "a" "A"] "o"]]]] (fact "o"),
   spec [("o", "A")] [unknown "l" "L" [path [rl "a" "A"] "o"], unknown "n" "N" [path [rl "l" "L"] "l"]] (fact "n"),
   [some [⟨0, "R", []⟩, ⟨3, "K", [("r", 0)]⟩, ⟨4, "A", [("k", 3)]⟩, ⟨6, "L", [("a", 4)]⟩, ⟨7, "N", [("l", 6)]⟩], none,
    some [⟨8, "Y", [("l", 6)]⟩]])

/-- The statements of T19b fail on no run; each mutant fails on some. -/
def guardedOnScreen (seeds perSeed : Nat) : IO UInt32 := do
  let stats := (← nestedScreen seeds perSeed).fold (fun m k v => m.insert k v) (← guardedScreen seeds perSeed)
  let mut bad := false
  for (k, (n, f)) in stats.toList.mergeSort (fun a b => a.1 ≤ b.1) do
    IO.println s!"  {k}: fails on {f} of {n}"
    let mutant := k.startsWith "mutant"
    -- The hypothesis on `S` at the other roots is refuted on a named history (`otherRootHistory`); random
    -- runs refute it rarely (5 of 66 over 400 seeds).
    if (mutant && f == 0 && !k.endsWith "other roots") || (!mutant && !k.startsWith "runs with" && f > 0) then bad := true
    if k.startsWith "runs with" && f == n then bad := true
  if bad then throw <| IO.userError "a guarded statement failed, or a mutant passed"
  return 0

/-- The guarded vectors: trigger delivery holds on each guarded read, and
the two reads with the order inside a condition, guarded but for clause (b)
of `isGuardedBy`, fail it; every root of `purge-triggers-not-spared` is
purged in one order and not the other; the arrival orders of the records
stop all break `sparesTriggers`. -/
def guardedOnCases : IO UInt32 := do
  for c in purgeCases do
    let ok := deliversTriggers c.pcs (c.feed.spec.feedsUnder c.pcs) c.feed.graph c.feed.env
    if c.feed.spec.isGuardedRead c.pcs && isUnchained c.pcs && !ok then throw <| IO.userError s!"{c.feed.name}: a guarded read withholds a trigger"
    if c.feed.name.startsWith "purge-guard-root-" && ok then
      throw <| IO.userError s!"{c.feed.name} no longer shows clause (b) is needed"
  for (n, pcs, h1, _) in arrivalOrders do
    if Graph.sparesTriggers (h1.flatten.foldl (fun (g : Graph) f => g ++ g.newIn [f]) []) pcs then
      throw <| IO.userError s!"{n}: arrival order matters, but the graph keeps sparesTriggers"
  for c in purgeCases do
    let all := idsOf (c.feed.graph.purgeRoots c.pcs)
    for (n, h) in purgeHistories c do
      if c.feed.graph.sparesTriggers c.pcs && idsOf (h.foldl (savePurged c.pcs) []) != all then
        throw <| IO.userError s!"{c.feed.name} ({n}): sparesTriggers holds, but the store is not purgeRoots"
  -- `isShaped` is a hypothesis of the store: a revocation arriving after the purge takes the trigger away,
  -- and the hold the purge removed does not come back, with `sparesTriggers` holding.
  let sh := shapeHistory
  let shStore := idsOf (sh.foldl (fun g f => savePurged [revocablePurge] g [f]) [])
  IO.println s!"  a purge condition not of #20's shape: the store {shStore}, purgeRoots {idsOf (Graph.purgeRoots sh [revocablePurge])}"
  unless !revocablePurge.isShaped && sh.sparesTriggers [revocablePurge] && shStore != idsOf (sh.purgeRoots [revocablePurge]) do
    throw <| IO.userError "the history no longer shows isShaped is needed"
  -- A vector is outside the guarantee (`givenUp`) exactly when one of its defining conditions fails.
  for c in purgeCases do
    let t := c.feed.spec.purgeForm c.pcs
    let inside := c.feed.spec.isGuardedRead c.pcs && purgeSpares t (t.purgeTags c.pcs) c.pcs c.feed.graph c.feed.env c.root &&
      c.pcs.all (·.isShaped) && c.pcs.all (·.isTopped) && isUnchained c.pcs && c.feed.graph.sparesTriggers c.pcs
    unless inside == c.givenUp.isEmpty do throw <| IO.userError s!"{c.feed.name}: givenUp does not match its conditions"
  -- `S` needs `purgeSpares` at the other roots: a line of the order is removed, its note purged, and `S`,
  -- which does not guard the line, never sends the removal (seed 130 of `check-feeds guarded`, cut down).
  let (T, S, h) := otherRootHistory
  let pcs := [cancelA, removeL]
  let env := T.bindGivens [0]
  let x := pairRun pcs T S env h
  let sS := S.purgeForm pcs
  IO.println s!"  another root's purge: the replicator reads {S.read x.R (S.bindGivens [4])}, the replica {S.read x.Q (S.bindGivens [4])}"
  unless T.isGuardedRead pcs && !purgeSpares sS (sS.purgeTags pcs) pcs (h.filterMap id).flatten (S.bindGivens [4]) 6 &&
      !sameSet (S.read x.R (S.bindGivens [4])) (S.read x.Q (S.bindGivens [4])) do
    throw <| IO.userError "the history no longer shows S needs purgeSpares at the other roots"
  -- A nested root purged with its parent is inside `sparesTriggers`: an order cancelled and its line removed.
  let nested := nestedHistory
  let all := idsOf (nested.purgeRoots nestedPcs)
  let orders := [[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 5, 4], [0, 1, 5, 2, 3, 4], [0, 1, 2, 4, 3, 5]].map fun o =>
    idsOf (o.foldl (fun g i => savePurged nestedPcs g (nested.filter ((nested.ancestorsOf [i]).contains ·.id))) [])
  IO.println s!"  an order and its line both purged: four arrival orders {orders}, purgeRoots {all}"
  unless nested.sparesTriggers nestedPcs && orders.all (· == all) do
    throw <| IO.userError "the nested roots are no longer inside sparesTriggers, or depend on the order"
  let some c := purgeCaseNamed "purge-triggers-not-spared" | throw <| IO.userError "no vector purge-triggers-not-spared"
  let stores := (purgeHistories c).map fun (_, h) => idsOf (h.foldl (savePurged c.pcs) [])
  IO.println s!"  purge-triggers-not-spared, three arrival orders: {stores}"
  unless stores.eraseDups.length > 1 do throw <| IO.userError "purge-triggers-not-spared no longer depends on the order"
  return 0

/-- Every T19 screen that `scripts/verify.sh` runs. -/
def purgeScreens : IO UInt32 := do
  return max (max (max (← purgeOnCases) (← purgeSaveOnCases)) (← triggerFetchOnCases))
    (max (← recordReachOnCases) (max (← guardedOnCases) (← guardedOnScreen 20 100)))
