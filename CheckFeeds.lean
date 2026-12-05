import JinagaSpec
import CheckGen
import JinagaSpec.FeedCases

/-!
# Randomized check of feeds

`lake exe check-feeds mutants` checks that each mutant below is caught by a
named vector, and `lake exe check-feeds claims [seed]` checks only the rule
feeds and the correspondences (`correspondencesAgree`, jinaga-spec#114),
whose claims no theorem proves; `scripts/verify.sh` runs those two, and
`scripts/audit.sh` the whole check (jinaga-spec#106).

`lake exe check-feeds [seed] [reuse]` checks, on random well-formed
specifications and graphs, the requirements of chapter 12. Feeds are built
from the renamed specification (`withDistinctLabels`), so with `reuse`, whose
specifications may declare a label twice in one descendant, it also checks that
the renamed specification reads what the specification reads:

* **shape** — every feed has path conditions, and negative conditions over
  matches with only path conditions (`buildFeeds_feedShape`), and binds each of
  its labels once.
* **antitone** — a tuple a feed finds after a fresh batch arrives, all of whose
  facts were there before, was a tuple before (`feed_antitone`): tuples are
  never inserted behind a bookmark.
* **cover** — a replica that holds the givens and every fact the feeds deliver,
  with their predecessors, and any other facts of the graph it likes, reads
  what the replicator reads, child specifications' results included.
* **page** — on that replica each feed has the tuples it has on the whole
  graph (`feeds_local`): a page does not depend on the facts the feeds do not
  deliver.
* **deferral** — a new client is not sent the details of an entity that is
  excluded and whose exclusion nothing has cancelled, a child specification's
  facts about it included.

* **connected** — each mutant of `isConnectedDeep` (`connectedMutants`,
  `CheckGen.lean`), on some specification, the named ones included, accepts a
  feed that is a product, a feed `isConnected` refuses, or a specification
  `isConnected` refuses (`isConnected_asFeed`), or refuses an unused given that
  jinaga/jinaga-spec#60 allows (`connectedBreaks`).

* **rule feeds** — each specification with at most `maxWritten` matches in
  all, at every depth (every order of them is enumerated here), as a rule's
  share specification, written again, its unknowns renamed and in another
  order the scope allows, at every level, child specifications included
  (`rewriteSpecification`): the same normal form (`normalize_rewrites`), so
  the same feeds (`Rule.feeds_normalize`, jinaga-spec#104), and each normal
  form mutant (`normalFormMutants`) caught on some rule, the named
  `tiedUnknowns` included; each of its feeds joined and of
  the feeds' shape; page on a replica of what they deliver, on three graphs;
  every feed of every connected writing in every order (`everyWriting`, which
  `Specification.writings` prunes) one with a rule feed (`Rule.feeds`, one of
  each normal form), so that neither the pruning nor the deduplication loses
  a feed; and, when the specification is rooted and joined as written
  (`isFeedable`), each of its own feeds one with a rule feed (T7 for rule
  feeds, which no theorem proves). The specifications on which one connected
  order, the first of the normal form, loses one of the rule's own feeds are
  counted (`oneOrderLoses`), and `commentsAndTags` written comments first
  must be one: that is why a rule's feeds are those of every connected
  writing.

A third of the specifications have child specifications, two deep at most
(`genChildSpec`).

Exact deferral is impossible (`exact_deferral_impossible`): `checkExact` tries
feed sets that withhold a contested exclusion's details, and each must break
consistency or append-only on the theorem's graphs.

Each mutant changes one rule of `buildFeeds`. Every one must be caught by one
of the checks, or the check is not testing that rule. The mutants are one
builder, `buildFeedsWith`, parameterized over the rule that varies;
`buildFeeds` itself stays as the specification reads, and is checked to make the
same feeds as the mutant family with no rule changed.
-/
open JinagaSpec Build

/-- Which rule of `buildFeeds` a mutant changes. -/
structure Mutant where
  /-- Each negative condition emits an excluding feed. -/
  excludes : Bool := true
  /-- An excluding feed stops at its condition's level. -/
  excludingStops : Bool := true
  /-- A feed is filtered by each negative condition. -/
  filters : Bool := true
  /-- A filter is the condition's level, rather than the whole condition. -/
  filtersLevel : Bool := true
  /-- Each negative condition is restored through a canceller's level. -/
  restores : Bool := true
  /-- A restoring feed drops the negative conditions of the fact it restores. -/
  restoringDrops : Bool := true
  /-- A positive feed goes on to each child specification. -/
  children : Bool := true
  /-- A restoring feed goes on to each child specification too. -/
  restoredChildren : Bool := true
  /-- A child specification's feeds go on from the parent's feed with its filters. -/
  childFilters : Bool := true
  /-- An excluding feed goes on to each child specification too. -/
  excludedChildren : Bool := false
  /-- Which feeds are kept. -/
  keep : Specification → Bool := traversesSuccessors

mutual
  /-- The positive feeds of a level after `pre`, each tagged with whether it was
  restored, and its excluding feeds. -/
  partial def levelWith (mu : Mutant) (pre : List Match × Bool) :
      List Match → List (List Match × Bool) × List (List Match)
    | [] => ([pre], [])
    | m :: rest =>
      let (units, exc) := unitWith mu pre m
      let rs := units.map (levelWith mu · rest)
      (rs.flatMap (·.1), exc ++ rs.flatMap (·.2))

  partial def unitWith (mu : Mutant) (pre : List Match × Bool) (m : Match) :
      List (List Match × Bool) × List (List Match) := Id.run do
    let mut pos := [(pre.1 ++ (flatten [m]).map Match.paths, pre.2)]
    let mut exc := []
    for ns in negativesOf [m] do
      let lvl := level ns
      let chain := if mu.restoringDrops then lvl
        else (flatten ns).map fun | .mk u cs => .mk u (cs.filterMap fun
          | .path pc => some (.path pc)
          | .existential false ms => some (.existential false (level ms))
          | _ => none)
      let mut next := []
      for (P, restored) in pos do
        if mu.excludes then
          if mu.excludingStops then exc := exc ++ [P ++ lvl] else next := next ++ [(P ++ lvl, restored)]
        next := next ++ [(if mu.filters then addLast (.existential false (if mu.filtersLevel then lvl else ns)) P else P,
          restored)]
        if mu.restores then
          for ns' in negativesOf ns do
            let (rp, re) := levelWith mu (P ++ chain, true) ns'
            next := next ++ rp
            exc := exc ++ re
      pos := next
    return (pos, exc)
end

mutual
  /-- A positive feed, and the feeds it goes on to through each child
  specification of `p`. -/
  partial def projectionWith (mu : Mutant) (p : Projection) : List Match × Bool → List (List Match)
    | (P, restored) =>
      P :: if mu.children && (mu.restoredChildren || !restored) then
        p.children.flatMap fun (ms, q) =>
          withChildren mu q (levelWith mu (if mu.childFilters then P else P.map Match.paths, restored) ms)
      else []

  /-- The feeds of a walk: each positive feed with what it goes on to, and each
  excluding feed. -/
  partial def withChildren (mu : Mutant) (p : Projection) :
      List (List Match × Bool) × List (List Match) → List (List Match)
    | (pos, exc) =>
      pos.flatMap (projectionWith mu p) ++
        if mu.excludedChildren then exc.flatMap fun E => projectionWith mu p (E, false) else exc
end

def toFeeds (s : Specification) (keep : Specification → Bool) (Fs : List (List Match)) : List Specification :=
  (Fs.map (asFeed s.given)).filter keep

def buildFeedsWith (mu : Mutant) (s : Specification) : List Specification :=
  toFeeds s mu.keep (withChildren mu s.projection (levelWith mu ([], false) s.matchList))

def deliveredWith (mu : Mutant) (s : Specification) (g : Graph) (env : Env) : List FactId :=
  (buildFeedsWith mu s).flatMap fun f => (f.tuples g env).flatten

def mutants : List (String × Mutant) := [
  ("no excluding feeds", { excludes := false }),
  ("an excluding feed goes on with the rest of the level", { excludingStops := false }),
  ("no filters", { filters := false }),
  ("a filter is the whole condition", { filtersLevel := false }),
  ("no restoring feeds", { restores := false }),
  ("a restoring feed keeps the negative conditions of the fact it restores", { restoringDrops := false }),
  ("no child specification feeds", { children := false }),
  ("a restoring feed does not go on to child specifications", { restoredChildren := false }),
  ("a child specification's feeds drop the parent's filters", { childFilters := false }),
  ("an excluding feed goes on to child specifications", { excludedChildren := true }),
  ("only feeds whose first match walks to a successor are kept",
    { keep := fun f => match f.matchList with
        | m :: _ => m.conditions.any fun | .path pc => !pc.rolesLeft.isEmpty | _ => false
        | [] => false })]

/-! ## Levels, for comparison

The feeds of 13daae9: one per level, with no filters. They cover the
specification, but a new client downloads the details of every excluded entity. -/

partial def levels (pre ms : List Match) : List (List Match) :=
  let flat := flatten ms
  let here := pre ++ flat.map Match.paths
  here :: (flat.flatMap Match.negatives).flatMap (levels here)

def levelsDelivered (s : Specification) (g : Graph) (env : Env) : List FactId :=
  (toFeeds s traversesSuccessors (levels [] s.matchList)).flatMap fun f => (f.tuples g env).flatten

/-! ## Deferral

A new client must not receive the details of an entity that is excluded by a
negative condition, none of whose witnesses has any cancelling fact
(`feeds_defer`). Each feed must be a feed of some descendant, binding only its
labels, that carries no such details of the descendant's entities. Over the
descendant's top level, joined: for each prefix `p` through a match `m`, and
each negative condition of `m` that is witnessed at `p` and none of whose
witnesses has a fact of any of its own negative conditions, no tuple of the
feed binds `p` and goes on to a match after `m`. -/

def keyOn (names : List Name) (e : Env) : List (Option FactId) := names.map e

/-- How many excluded, uncancelled prefixes of `d`'s matches the feed `f` carries
past their match. A prefix binds the top-level matches through `m`, each with
its positive conditions joined: those are part of the entity. Its details are
the top-level matches after `m`, a child specification's included. -/
def violationsOn (d : Specification) (G : Graph) (env : Env) (f : Specification) : Nat := Id.run do
  let ts := evalMatches G env f.matchList
  let fn := names f.matchList
  let mut n := 0
  for i in [0:d.matchList.length] do
    let pre := flatten (d.matchList.take (i + 1))
    let later := names (flatten (d.matchList.drop (i + 1)))
    if later.any fn.contains then
      for p in evalMatches G env (pre.map Match.paths) do
        for ns in negativesOf ((d.matchList.drop i).take 1) do
          let witnesses := evalMatches G p (level ns)
          let uncancelled := witnesses.all fun w => (negativesOf ns).all fun ns' => (evalMatches G w (level ns')).isEmpty
          if !witnesses.isEmpty && uncancelled then
            if ts.any fun τ => keyOn (names pre) τ == keyOn (names pre) p &&
                later.any fun y => fn.contains y && (τ y).isSome then
              n := n + 1
  return n

/-- How many feeds are not a feed of a descendant of `s`, binding only its
labels, that carries none of its excluded, uncancelled entities' details. -/
def deferViolations (s : Specification) (G : Graph) (env : Env) (feeds : List Specification) : Nat :=
  (feeds.filter fun f => !s.descendants.any fun d =>
    (names f.matchList).all (declaredMatches d.matchList).contains && violationsOn d G env f == 0).length

/-! ## What a new client downloads

Events of a tenant, each with a history of names; most deleted, some of those
restored. A new client holds what the feeds deliver and its predecessors. -/

def eventsSpec : Specification :=
  spec [("t", "Tenant")]
    [unknown "e" "Event" [path [role "tenant" "Tenant"] "t",
      notExists [unknown "d" "Delete" [path [role "event" "Event"] "e",
        notExists [unknown "x" "Restore" [path [role "delete" "Delete"] "d"]]]]],
     unknown "n" "Name" [path [role "event" "Event"] "e"]]
    (.composite [.fact "event" "e", .fact "name" "n"])

/-- `events` events with `history` names each; event `i` is deleted when
`i % 5 < 3`, and its delete restored when `i % 5 = 0`. -/
def eventsGraph (events history : Nat) : Graph := Id.run do
  let mut g : Graph := [⟨0, "Tenant", []⟩]
  let mut id := 1
  for i in [0:events] do
    let e := id
    g := g ++ [⟨e, "Event", [("tenant", 0)]⟩]
    id := id + 1
    for _ in [0:history] do
      g := g ++ [⟨id, "Name", [("event", e)]⟩]
      id := id + 1
    if i % 5 < 3 then
      let d := id
      g := g ++ [⟨d, "Delete", [("event", e)]⟩]
      id := id + 1
      if i % 5 == 0 then
        g := g ++ [⟨id, "Restore", [("delete", d)]⟩]
        id := id + 1
  return g

def newClientFacts (s : Specification) (g : Graph) (env : Env) (D : List FactId) : Nat :=
  (replica s g env D []).length

def measureDownload : IO Unit := do
  let g := eventsGraph 50 10
  let env := eventsSpec.bindGivens [0]
  let levels := newClientFacts eventsSpec g env (levelsDelivered eventsSpec g env)
  let feeds := newClientFacts eventsSpec g env (delivered eventsSpec g env)
  let results := (eventsSpec.read g env).length
  IO.println s!"new client, 50 events of 10 names, 30 deleted, 10 of those restored: graph {g.length} facts, {results} results; levels download {levels}, feeds {feeds}"


/-! ## The checks -/

def feedShape (ms : List Match) : Bool :=
  ms.all fun m => m.conditions.all fun
    | .path _ => true
    | .existential false ns => ns.all (·.conditions.all (·.isPath))
    | .existential true _ => false

/-- `feeds_cover`'s conclusion on one graph: a replica holding what the feeds
deliver reads what the replicator reads. `readsOf` lists exactly the results
`Specification.Reads` gives, up to `Result.SetEq` (`reads_iff_readsOf`), and
`sameResults` compares the two lists by `Result.key`. -/
def coverHolds (s : Specification) (g : Graph) (env : Env) (D extra : List FactId) : Bool :=
  sameResults (s.readsOf (replica s g env D extra) env) (s.readsOf g env)

/-- Tuples of `f` after `B` whose facts were all in `g` were tuples before. -/
def antitoneHolds (f : Specification) (g : Graph) (B : List Fact) (env : Env) : Bool :=
  let before := f.tuples g env
  (f.tuples (g ++ B) env).all fun t => t.any (fun id => B.any (·.id == id)) || before.contains t

/-! ## Exact deferral

`exact_deferral_impossible`: no feeds of `contested` are consistent,
append-only, and withhold the name of an event whose one delete stands. Each
candidate below tries to withhold it, and must break one of the other two on
the theorem's graphs: an event, its delete, a restore, `N` revokes of the
restore, and an unrevoke of each, but for one. -/

open Build in
/-- The restore filtered by its whole condition: a nested negative condition. -/
def wholeRestore : Specification :=
  spec [("t", "Tenant")]
    [unknown "e" "Event" [path [role "tenant" "Tenant"] "t"],
     unknown "d" "Delete" [path [role "event" "Event"] "e"],
     unknown "x" "Restore" [path [role "delete" "Delete"] "d", notExists Contested.vs],
     unknown "n" "Name" [path [role "event" "Event"] "e"]]
    (.composite [])

open Build in
/-- The unrevokes, without the name. -/
def unrevokes : Specification :=
  spec [("t", "Tenant")]
    [unknown "e" "Event" [path [role "tenant" "Tenant"] "t"],
     unknown "d" "Delete" [path [role "event" "Event"] "e"],
     unknown "x" "Restore" [path [role "delete" "Delete"] "d"],
     unknown "v" "Revoke" [path [role "restore" "Restore"] "x"],
     unknown "z" "Unrevoke" [path [role "revoke" "Revoke"] "v"]]
    (.composite [])

/-- `buildFeeds` without the restoring feed that delivers the name through an
unrevoke, which is also the feed that delivers the unrevokes. -/
def withoutRestore : List Specification :=
  (buildFeeds contested).filter fun f => !((names f.matchList).contains "z" && (names f.matchList).contains "n")

def exactCandidates : List (String × List Specification) := [
  ("buildFeeds", buildFeeds contested),
  ("no restoring feed through an unrevoke", unrevokes :: withoutRestore),
  ("the restore filtered by its whole condition", wholeRestore :: unrevokes :: withoutRestore)]

/-- Whether the feeds are consistent, append-only and exact on the theorem's
graphs with `N` revokes. -/
def exactOn (Fs : List Specification) (N : Nat) : Bool × Bool × Bool := Id.run do
  let env := Contested.env0
  let all := List.range N
  let full := Contested.graph N all ++ [Contested.name]
  let mut consistent := coverHolds contested full env (deliver Fs full env) []
  -- Only batches whose ids increase, as `AppendOnly` requires: the name (id 4)
  -- arriving after the full graph would not be one.
  let mut appendOnly := true
  let mut exact := true
  for i in all do
    let G := Contested.graph N (all.erase i) ++ [Contested.name]
    consistent := consistent && coverHolds contested G env (deliver Fs G env) []
    -- `AppendOnly` is for a batch with larger ids: the last unrevoke.
    if i + 1 == N then
      appendOnly := appendOnly && Fs.all fun f => antitoneHolds f G [Contested.unrevoke i] env
    exact := exact && !(deliver Fs G env).contains Contested.name.id
  return (consistent, appendOnly, exact)

/-- Each candidate must break consistency, append-only or exactness. -/
def checkExact : IO Bool := do
  let mut ok := true
  for (label, Fs) in exactCandidates do
    let rs := [1, 2, 3].map (exactOn Fs)
    let c := rs.all (·.1)
    let a := rs.all (·.2.1)
    let e := rs.all (·.2.2)
    IO.println s!"exact deferral, {label}: consistent {c}, append-only {a}, exact {e}"
    if c && a && e then ok := false
  return ok

structure Tally where
  specs : Nat := 0
  graphs : Nat := 0
  feeds : Nat := 0
  facts : Nat := 0
  shape : Nat := 0
  antitone : Nat := 0
  cover : Nat := 0
  page : Nat := 0
  defer : Nat := 0
  first : Option String := none

def report (s : Specification) (g : Graph) (env : Env) (what : String) : String :=
  s!"{what}\n{describeSpecification s}\ngraph: {g.map fun f => (f.id, f.type, f.predecessors)}\n" ++
    s!"givens: {s.given.map fun l => (l.name, env l.name)}"

/-- **page** (`feeds_local`): on a replica of what `feeds` deliver (`D`), each
of them has the tuples it has on the whole graph. -/
def pageHolds (feeds : List Specification) (s : Specification) (G : Graph) (env : Env) (D extra : List FactId) : Bool :=
  feeds.all fun f => sameSet (f.tuples (replica s G env D extra) env) (f.tuples G env)

/-- A mutant is caught on a graph when a replica of its feeds reads something
else, a tuple of one of its feeds appears behind a bookmark, a page of one of
its feeds differs on the replica, or it sends a new client the details of an
excluded entity. -/
def caughtOn (mu : Mutant) (s : Specification) (G : Graph) (env : Env) (B : List Fact) (extra : List FactId) : Bool :=
  !coverHolds s G env (deliveredWith mu s G env) extra ||
    (buildFeedsWith mu s).any (fun f => !antitoneHolds f G B env) ||
    !pageHolds (buildFeedsWith mu s) s G env (deliveredWith mu s G env) extra ||
    deferViolations s G env (buildFeedsWith mu s) > 0

/-- A feed case catches a mutant when, with no extra facts or with all of them,
a replica of its feeds breaks a statement, or when, as the case's facts arrive
in the order written, one of its feeds finds a tuple behind a bookmark. -/
def caseCatches (mu : Mutant) (c : FeedCase) : Bool :=
  let all := c.graph.map (·.id)
  [[], all].any (fun extra => caughtOn mu c.spec c.graph c.env [] extra) ||
    (List.range c.graph.length).any fun k =>
      (buildFeedsWith mu c.spec).any fun f => !antitoneHolds f (c.graph.take k) (c.graph.drop k) c.env

/-- `lake exe check-feeds mutants`: each mutant is caught by some feed vector,
and the mutant family with no rule changed is `buildFeeds`. It is the part of
this check that `scripts/verify.sh` runs; the random search for new vectors is
`scripts/audit.sh`'s. The connectivity mutants are `lake exe vectors`'s. -/
def mutantsOnCases : IO UInt32 := do
  let cases := feedCases.map fun c => { c with spec := withDistinctLabels c.spec }
  for c in cases do
    unless sameSet ((buildFeeds c.spec).map (·.matchList)) ((buildFeedsWith {} c.spec).map (·.matchList)) do
      throw <| IO.userError s!"buildFeeds differs from the mutant family on {c.name}"
  reportMutants "feed" <| mutants.map fun (label, mu) => (label, (cases.filter (caseCatches mu)).map (·.name))

/-- What a connectivity check gets wrong on `s`: it accepts a feed that is a
product, one its path conditions do not join (`pathsJoin`); it accepts a feed
`isConnected` refuses; it accepts a specification `isConnected` refuses; or it
refuses an unused given on a specification that is otherwise connected
(jinaga/jinaga-spec#60). The first two are clauses of `ConnectedDescendants`
itself, so `isConnectedDeep` breaks neither by definition, and a zero there
tests only that `connectedWith {}` agrees with it. The third is
`isConnected_asFeed`, and the fourth says `ConnectedDescendants` has no
clause about unused givens. What the counts show is that each mutant is
caught. -/
def connectedBreaks (check : Specification → Bool) (s : Specification) : List Bool :=
  [check s && (buildFeeds s).any (!pathsJoin ·),
   check s && (buildFeeds s).any (!isConnected ·),
   check s && !isConnected s,
   !check s && connectedWith {} s && !connectedWith { coverage := true } s]

/-! ## Every writing

`Specification.writings` in every order the scope allows, unpruned: what the
pruning (`cutOrders`, `Condition.isPlain`) is checked against. -/

/-- Every order of `xs` that puts each item after every item it `needs`, for
`n` at least the length of `xs`. -/
def ordersOf {α : Type} (needs : α → α → Bool) : Nat → List α → List (List α)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | n + 1, xs => (picks xs).flatMap fun (x, rest) =>
    if rest.any (needs x) then [] else (ordersOf needs n rest).map (x :: ·)

mutual
  partial def everyLevel (ms : List Match) : List (List Match) :=
    (ordersOf (fun x y => Match.needs x.1 y.1) ms.length (ms.map fun m => (m, everyMatch m))).flatMap
      fun o => choices (o.map (·.2))

  partial def everyMatch : Match → List Match
    | .mk u cs => (everyConditions cs).map (.mk u ·)

  partial def everyConditions (cs : List Condition) : List (List Condition) :=
    let ws := cs.filterMap fun
      | .existential e ms => some ((everyLevel ms).map (.existential e ·))
      | .path _ => none
    (ordersOf (fun _ _ => false) ws.length ws).flatMap fun o =>
      (choices o).map (cs.filter (·.isPath) ++ ·)
end

mutual
  partial def everyProjection : Projection → List Projection
    | .fact l => [.fact l]
    | .composite cs => (everyComponents cs).map .composite

  partial def everyComponents : List Component → List (List Component)
    | [] => [[]]
    | .specification n ms p :: cs => (everyLevel ms).flatMap fun ms' => (everyProjection p).flatMap fun p' =>
      (everyComponents cs).map (.specification n ms' p' :: ·)
    | c :: cs => (everyComponents cs).map (c :: ·)
end

/-- Normal forms that are not canonical (jinaga-spec#104), each caught when a
rule and the rule written again (`rewriteSpecification`) get different ones. -/
def normalFormMutants : List (String × (Specification → Specification)) := [
  ("sort, keeping the names", fun s => s.erase.sorted),
  ("number the unknowns in the sorted order", fun s => let n := s.erase.sorted; n.named n.unknowns),
  -- The first leaf in the invariant order (`firstLeaf e.cell e.inv`) is the
  -- canonical leaf on every named vector: it differs only where refinement
  -- after individualization ties two names no automorphism maps (two strongly
  -- regular graphs of one parameter set, too large for a vector).
  ("take the first leaf in each target cell's own order, not the least",
    fun s => let e := s.erase; e.named (firstLeaf e.cell (fun _ => []) e.unknowns.length [] e.unknowns))
]

/-- A group's documents and tags, the unknowns named as given: two matches
that differ, so a sort that reads the names orders them by name. -/
def documentsAndTags (d t : Name) : Specification :=
  spec [("g", "Group")]
    [unknown d "Document" [path [role "group" "Group"] "g"],
     unknown t "Tag" [path [role "group" "Group"] "g"]]
    (.composite [.fact "document" d, .fact "tag" t])

/-- Named pairs of one rule written twice, for `lake exe check-feeds mutants`. -/
def writtenTwice : List (String × Specification × Specification) := [
  ("tiedUnknowns", tiedUnknowns false, tiedUnknowns true),
  ("commentsAndTags", commentsAndTags false, commentsAndTags true),
  ("documentsAndTags, the names exchanged", documentsAndTags "d" "t", documentsAndTags "t" "d"),
  ("cycles, of three first and of four first", cycles true, cycles false)]

/-- The correspondences as `Specification.correspondences` found them before
canonical labelling (jinaga-spec#114): each bijection of the givens under
which some bijection of the top-level nodes makes the forms equivalent. The
oracle the canonical pairing is checked against. -/
def exhaustiveCorrespondences (s t : Specification) : List (List (Name × Name)) :=
  let F := s.form
  let F' := t.form
  if s.canonical && t.canonical then
    (bijections s.usedGiven t.usedGiven).filter fun γ =>
      (bijections F.nodes F'.nodes).any fun lam => fresh lam γ && F.equiv (lam ++ γ) F'
  else []

/-- The canonical pairing finds every correspondence the exhaustive search
does, and no other; `none` when the forms have too many nodes to search. -/
def correspondencesAgree (s t : Specification) : Option Bool :=
  if s.form.nodes.length ≤ 6 && t.form.nodes.length ≤ 6 then
    some (s.correspondences t == exhaustiveCorrespondences s t)
  else none

/-- The canonical key decides the correspondences (`CanonKeySound` and
`CanonKeyComplete`, `CanonKey.lean`, which the feed identity assumes,
jinaga-spec#115): for each bijection `γ` of the used givens, the forms inside
the givens in `γ`'s two orders have one canonical key exactly when the
exhaustive search finds `γ`. `none` when the forms have too many nodes to
search, or either specification is not canonical. -/
def canonKeysAgree (s t : Specification) : Option Bool :=
  if s.canonical && t.canonical && s.form.nodes.length ≤ 6 && t.form.nodes.length ≤ 6 then
    let found := exhaustiveCorrespondences s t
    some ((bijections s.usedGiven t.usedGiven).all fun γ =>
      ((s.form.canon (γ.map (·.1))).2 == (t.form.canon (γ.map (·.2))).2) == found.contains γ)
  else none

def everyWriting (s : Specification) : List Specification :=
  let n := s.erase.normalize
  ((everyLevel n.matchList).flatMap fun ms => (everyProjection n.projection).map fun p =>
    { n with matchList := ms, projection := p }).filter isWellFormedDeep

def main (args : List String) : IO UInt32 := do
  if args.head? == some "mutants" then
    for (name, a, b) in writtenTwice do
      unless a.normalize.beq b.normalize do throw <| IO.userError s!"{name} has two normal forms"
    let normal ← reportMutants "normal form" <| normalFormMutants.map fun (label, mu) =>
      (label, (writtenTwice.filter fun (_, a, b) => !(mu a).beq (mu b)).map (·.1))
    return max normal (← mutantsOnCases)
  -- `claims`: only the rule feeds, which hold claims no theorem proves.
  let claims := args.head? == some "claims"
  let args := if claims then args.drop 1 else args
  let seed := (args.head?.bind String.toNat?).getD 1
  let reuse := args.contains "reuse"
  let mut gen : StdGen × Nat := (mkStdGen seed, 0)
  let mut t : Tally := {}
  let mut caught : List Nat := mutants.map fun _ => 0
  -- For the connectivity check and each of its mutants, the specifications on
  -- which it breaks each statement of `connectedBreaks`.
  let mut refused := 0
  let mut renamed := 0
  -- jinaga-spec#104: specifications written every way, those with no
  -- connected writing, rule feeds, and specifications on which one connected
  -- order loses one of the rule's own feeds.
  let mut written := 0
  let mut corrChecked := 0
  let mut keysChecked := 0
  let mut unconnectable := 0
  let mut ruleFeedCount := 0
  let mut oneOrderLoses := 0
  let mut boundTight := 0
  let mut boundOver := 0
  let mut everyCount := 0
  let mut prunedCount := 0
  let mut normalCaught : List Nat := normalFormMutants.map fun _ => 0
  let mut reorderGen : StdGen × Nat := (mkStdGen (seed + 1299709), 0)
  let checks : List ConnectedMutant := {} :: connectedMutants.map (·.2)
  let tally (breaks : List (List Nat)) (s : Specification) : List (List Nat) :=
    (breaks.zip checks).map fun (ns, mu) =>
      (ns.zip (connectedBreaks (connectedWith mu) s)).map fun (n, b) => if b then n + 1 else n
  -- The named specifications first: the feed cases, and the well-formed ones of
  -- the well-formedness vectors.
  let mut breaks : List (List Nat) :=
    ((feedCases.map (withDistinctLabels ·.spec)) ++ ((wellFormedCases.map (·.spec)).filter isWellFormedDeep)).foldl tally
      (checks.map fun _ => [0, 0, 0, 0])
  for c in feedCases do
    -- Feeds are built from the renamed specification (jinaga/jinaga-spec#71).
    let c := { c with spec := withDistinctLabels c.spec }
    unless feedReady c.spec do
      throw <| IO.userError s!"feed case {c.name} is not well-formed, or repeats a label"
    -- The production builder makes the mutant family's feeds, with no rule changed.
    unless sameSet ((buildFeeds c.spec).map (·.matchList)) ((buildFeedsWith {} c.spec).map (·.matchList)) do
      throw <| IO.userError s!"buildFeeds differs from the mutant family on {c.name}"
    let all := c.graph.map (·.id)
    for extra in [[], all] do
      unless coverHolds c.spec c.graph c.env (delivered c.spec c.graph c.env) extra do
        t := { t with cover := t.cover + 1 }
        if t.first.isNone then t := { t with first := some (report c.spec c.graph c.env s!"cover, case {c.name}, extra {extra}") }
      unless pageHolds (buildFeeds c.spec) c.spec c.graph c.env (delivered c.spec c.graph c.env) extra do
        t := { t with page := t.page + 1 }
        if t.first.isNone then t := { t with first := some (report c.spec c.graph c.env s!"page, case {c.name}, extra {extra}") }
    if deferViolations c.spec c.graph c.env (buildFeeds c.spec) > 0 then
      t := { t with defer := t.defer + 1 }
      if t.first.isNone then t := { t with first := some (report c.spec c.graph c.env s!"deferral, case {c.name}") }
    caught := (caught.zip mutants).map fun (n, (_, mu)) => if caseCatches mu c then n + 1 else n
  for _ in [0:600] do
    let (s, g) := (match t.specs % 3 with
      | 0 => genFeedSpec
      | 1 => genChildSpec
      | _ => genSpec false 3 reuse).run gen
    gen := g
    unless isWellFormedDeep s do
      throw <| IO.userError s!"the generator made a specification that is not well-formed:\n{describeSpecification s}"
    -- With `reuse`, a specification may repeat a label; feeds are built from
    -- the renamed one (`withDistinctLabels`), which reads the same.
    let original := s
    let s := withDistinctLabels s
    if describeSpecification s != describeSpecification original then renamed := renamed + 1
    t := { t with specs := t.specs + 1 }
    unless connectedWith {} s == isConnectedDeep s do
      throw <| IO.userError s!"isConnectedDeep differs from the mutant family:\n{describeSpecification s}"
    if !isConnectedDeep s then refused := refused + 1
    breaks := tally breaks s
    let feeds := buildFeeds s
    unless sameSet (feeds.map (·.matchList)) ((buildFeedsWith {} s).map (·.matchList)) do
      throw <| IO.userError s!"buildFeeds differs from the mutant family:\n{describeSpecification s}"
    t := { t with feeds := t.feeds + feeds.length }
    for f in feeds do
      let names := f.matchList.map (·.unknown.name)
      unless feedShape f.matchList && names.eraseDups.length == names.length do
        t := { t with shape := t.shape + 1 }
        if t.first.isNone then t := { t with first := some s!"shape\n{describeSpecification s}\nfeed:\n{describeSpecification f}" }
    let mut found := mutants.map fun _ => false
    for _ in [0:if claims then 0 else 30] do
      let ((G, env, B, extra), g) := (do
        let G ← if t.specs % 3 == 0 then genAcyclicGraph s 8 else genFeedGraph s 8
        let env ← genEnv s G
        let B ← genBatch s G 2
        let extra ← repeatGen (← below 3) (below 8)
        return (G, env, B, extra) : Gen (Graph × Env × List Fact × List FactId)).run gen
      gen := g
      t := { t with graphs := t.graphs + 1 }
      let D := delivered s G env
      t := { t with facts := t.facts + D.eraseDups.length }
      unless sameResults (original.readsOf G env) (s.readsOf G env) do
        throw <| IO.userError s!"the renamed specification reads something else:\n{describeSpecification original}"

      for f in feeds do
        unless antitoneHolds f G B env do
          t := { t with antitone := t.antitone + 1 }
          if t.first.isNone then t := { t with first := some (report s G env s!"antitone, batch {B.map fun f => (f.id, f.type, f.predecessors)}") }
      unless coverHolds s G env D extra do
        t := { t with cover := t.cover + 1 }
        if t.first.isNone then t := { t with first := some (report s G env s!"cover, extra {extra}") }
      unless pageHolds feeds s G env D extra do
        t := { t with page := t.page + 1 }
        if t.first.isNone then t := { t with first := some (report s G env s!"page, extra {extra}") }
      if deferViolations s G env feeds > 0 then
        t := { t with defer := t.defer + 1 }
        if t.first.isNone then t := { t with first := some (report s G env "deferral") }
      found := (found.zip mutants).map fun (was, (_, mu)) => was || caughtOn mu s G env B extra
    caught := (caught.zip found).map fun (n, b) => if b then n + 1 else n
    -- The rule sharing the specification, and the same rule written again.
    if writtenSize original ≤ maxWritten then
      written := written + 1
      let R : Rule := { share := original, user := none }
      let (s', reorderGen') := (rewriteSpecification original).run reorderGen
      reorderGen := reorderGen'
      let R' : Rule := { R with share := s' }
      unless R'.share.normalize.beq R.share.normalize do
        throw <| IO.userError s!"rewriteSpecification changed the normal form:\n{describeSpecification original}"
      normalCaught := (normalCaught.zip normalFormMutants).map fun (n, (_, mu)) =>
        if (mu s').beq (mu original) then n else n + 1
      -- The correspondences the canonical pairing finds are the exhaustive
      -- search's (jinaga-spec#114): the rule and the rule written again, and
      -- each pair of its own feeds.
      for (a, b) in (original, s') :: original.feeds.flatMap fun f => original.feeds.map (f, ·) do
        match correspondencesAgree a b with
        | some true => corrChecked := corrChecked + 1
        | some false =>
          corrChecked := corrChecked + 1
          if t.first.isNone then t := { t with first := some s!"correspondences differ from the exhaustive search's\n{describeSpecification a}\n{describeSpecification b}" }
        | none => pure ()
        match canonKeysAgree a b with
        | some true => keysChecked := keysChecked + 1
        | some false =>
          keysChecked := keysChecked + 1
          if t.first.isNone then t := { t with first := some s!"the canonical key does not decide the correspondences\n{describeSpecification a}\n{describeSpecification b}" }
        | none => pure ()
      -- The loader's bound on the writings (`Specification.writingBound`,
      -- jinaga-spec#101) holds, before the well-formedness filter too.
      let n := original.normalize
      let unfiltered := (levelWritings n.matchList).length * (projectionWritings n.projection).length
      if unfiltered > original.writingBound then
        boundOver := boundOver + 1
        if t.first.isNone then t := { t with first := some s!"{unfiltered} writings, over the bound {original.writingBound}\n{describeSpecification original}" }
      boundTight := boundTight + (if unfiltered == original.writingBound then 1 else 0)
      -- `Rule.feeds`, from the connected writings enumerated once.
      let ws := R.connectedWritings
      let fs := firstOfNormalForms [] (firstOfSorted [] (ws.flatMap (·.feeds)))
      let fs' := R'.feeds
      unless fs.length == fs'.length && (fs.zip fs').all fun (f, f') => f.beq f' do
        throw <| IO.userError s!"a rule written again has other feeds:\n{describeSpecification original}"
      if ws.isEmpty then unconnectable := unconnectable + 1
      ruleFeedCount := ruleFeedCount + fs.length
      -- Every order: the pruned writings and the deduplicated feeds lose none.
      let every := (everyWriting original).filter (·.isFeedable)
      everyCount := everyCount + every.length
      prunedCount := prunedCount + ws.length
      unless (firstOfNormalForms [] (firstOfSorted [] (every.flatMap (·.feeds)))).all fun f => fs.any f.equivalent do
        t := { t with shape := t.shape + 1 }
        if t.first.isNone then t := { t with first := some s!"a writing in another order has a feed no rule feed is one with\n{describeSpecification original}" }
      for f in fs do
        unless isJoined f && feedShape f.matchList do
          t := { t with shape := t.shape + 1 }
          if t.first.isNone then t := { t with first := some s!"rule feed\n{describeSpecification original}\nfeed:\n{describeSpecification f}" }
      -- T7 for rule feeds: a rule rooted and joined as written keeps a feed
      -- equivalent to each of its own.
      if original.erase.isFeedable then
        unless original.feeds.all fun f => fs.any f.equivalent do
          t := { t with shape := t.shape + 1 }
          if t.first.isNone then t := { t with first := some s!"feed_own\n{describeSpecification original}" }
        let one := (ws.take 1).flatMap (·.feeds)
        unless original.feeds.all fun f => one.any f.equivalent do oneOrderLoses := oneOrderLoses + 1
      -- Three graphs, from the reordering's generator, so the random
      -- specifications are those of the other checks.
      for _ in [0:3] do
        let ((G, env, extra), g) := (do
          let G ← if written % 3 == 0 then genAcyclicGraph s 8 else genFeedGraph s 8
          let env ← genEnv s G
          let extra ← repeatGen (← below 3) (below 8)
          return (G, env, extra) : Gen (Graph × Env × List FactId)).run reorderGen
        reorderGen := g
        unless pageHolds fs s G env (deliver fs G env) extra do
          t := { t with page := t.page + 1 }
          if t.first.isNone then t := { t with first := some (report s G env s!"page of the rule feeds, extra {extra}") }
  -- The named rule whose unknowns tie: one normal form however written.
  unless (tiedUnknowns false).normalize.beq (tiedUnknowns true).normalize do
    throw <| IO.userError "tiedUnknowns has two normal forms"
  -- The named rules: tiedUnknowns, and each normal-form vector pair that is
  -- one writing. Random rules rarely tie in a way that tells the leaf orders
  -- apart (`cycles-of-three-and-four` does), so a mutant is caught on them
  -- however the seed falls.
  let named := (tiedUnknowns false, tiedUnknowns true) ::
    normalFormCases.filterMap fun c => if c.same then c.other.map (c.share, ·) else none
  normalCaught := (normalCaught.zip normalFormMutants).map fun (n, (_, mu)) =>
    n + (named.filter fun (a, b) => !(mu a).beq (mu b)).length
  if claims then
    IO.println s!"rule feeds: {written} specifications as rules, {prunedCount} connected writings of {everyCount} in every order, {ruleFeedCount} rule feeds; {t.shape} with a feed lost or misshapen, {t.page} pages wrong"
    IO.println s!"writing bound: exceeded on {boundOver} of {written} specifications as rules, reached on {boundTight}"
    IO.println s!"correspondences: the canonical pairing's checked against the exhaustive search's on {corrChecked} pairs"
    IO.println s!"canonical keys: equal exactly for the exhaustive search's correspondences on {keysChecked} pairs"
    if let some r := t.first then IO.println s!"\nFIRST FAILURE\n{r}"
    return if t.first.isNone && boundOver == 0 && written > 0 then 0 else 1
  measureDownload
  unless (← checkExact) do
    IO.println "a candidate defers exactly while consistent and append-only"
    return 1
  IO.println s!"specifications {t.specs}, graphs {t.graphs}, feeds {t.feeds}, facts delivered {t.facts}, renamed {renamed}"
  IO.println s!"shape: {t.shape} feeds wrong"
  IO.println s!"antitone: {t.antitone} wrong"
  IO.println s!"cover: {t.cover} wrong"
  IO.println s!"page: {t.page} wrong"
  IO.println s!"deferral: {t.defer} wrong"
  IO.println s!"rule feeds: {written} specifications as rules, {unconnectable} with no connected writing, {prunedCount} connected writings of {everyCount} in every order, {ruleFeedCount} rule feeds; one connected order loses a rule's own feed on {oneOrderLoses}"
  IO.println s!"writing bound: exceeded on {boundOver} of {written} specifications as rules, reached on {boundTight}"
  for ((label, _), n) in mutants.zip caught do
    IO.println s!"  mutant \"{label}\": caught on {n} of {t.specs + feedCases.length} specifications"
  for ((label, _), n) in normalFormMutants.zip normalCaught do
    IO.println s!"  normal form mutant \"{label}\": caught on {n} of {written + named.length} rules written again, the named pairs included"
  if normalCaught.any (· == 0) then
    IO.println "a normal form mutant is caught on no rule"
    return 1
  let fmt (ns : List Nat) := s!"accepts a product feed on {ns[0]!}, a feed isConnected refuses on {ns[1]!}, a specification isConnected refuses on {ns[2]!}; refuses an unused given on {ns[3]!}"
  IO.println s!"connected: isConnectedDeep refuses {refused} of {t.specs} random specifications; on those and the named ones, it {fmt breaks[0]!}"
  for ((label, _), ns) in connectedMutants.zip breaks.tail do
    IO.println s!"  connectivity mutant \"{label}\": caught, it {fmt ns}"
  let checkOk := breaks[0]!.all (· == 0) && breaks.tail.all (·.any (· > 0))
  unless checkOk do
    IO.println "the connectivity check breaks a statement, or a mutant of it is caught on none"
    return 1
  -- `commentsAndTags` written tags first: the first connected writing of
  -- its normal form is comments first (canonical labelling, jinaga-spec#114),
  -- whose feeds hold none of the tags-first feed that stops at the removed
  -- tags (`feeds-of-another-order`).
  let R : Rule := { share := commentsAndTags true, user := none }
  let one := (R.connectedWritings.take 1).flatMap (·.feeds)
  if R.share.feeds.all fun f => one.any f.equivalent then
    IO.println "one connected order keeps every feed of commentsAndTags written tags first"
    return 1
  match t.first with
  | none => return (if caught.any (· == 0) then 1 else 0)
  | some r => IO.println s!"\nFIRST FAILURE\n{r}"; return 1
