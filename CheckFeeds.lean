import JinagaSpec
import CheckGen
import JinagaSpec.FeedCases
import JinagaSpec.PurgeCases

/-!
# Mutants of feeds and of the normal form

`lake exe check-feeds mutants` checks that each mutant below is caught by a
named vector: the mutants of `buildFeeds` on the feed vectors, and the normal
form mutants on rules written twice. The statements the mutants of
`buildFeeds` break are proved: `feeds_cover` and `feeds_cover_renamed`,
`feed_antitone`, `feeds_local` and `feeds_defer`. The randomized check that
screened them before their proofs, with `buildFeeds_feedShape`,
`withDistinctLabels_readsOf`, `exact_deferral_impossible` and the
connectivity statements, was removed (jinaga-spec#106); the connectivity
mutants are `lake exe vectors`'s. The randomized checks of the claims about
rule feeds, and the membership mutants, coverage and timing, were removed
with `Rule.feeds` and the membership search (jinaga-spec#134, phase 2); the
claims that still apply are open (`docs/findings.md`, "Open claims",
jinaga-spec#145).

Each mutant of `buildFeeds` changes one rule of it. The mutants are one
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

/-! ## Deferral

A new client must not receive the details of an entity that is excluded by a
negative condition, none of whose witnesses has any cancelling fact.
`positionalHolds` is `feeds_defer`'s conclusion, which `buildFeeds` meets
(`feeds_defer`) and the dependent cut meets of a tier's read with only the
givens bound (`dependentFeeds_defer_tier`). Cut at what each condition depends
on (`dependentFeeds`, jinaga-spec#156), it fails of other reads
(`positionalMisses`): an entity is `m` with the matches it needs (`needed`),
and its details are the matches after it that need it, directly or through
others, so a feed may join `m` to a match that does not need it, as the read
itself does. `violationsOn` checks that dependency form
(`dependentFeeds_defer`) of the dependent mutants. -/

def keyOn (names : List Name) (e : Env) : List (Option FactId) := names.map e

/-- How many excluded, uncancelled entities of `d`'s top level the feed `f`
carries the details of. An entity binds a match `m` with the matches it needs,
each with its positive conditions joined; its details are the top-level
matches after `m` that need it, a child specification's included. -/
def violationsOn (d : Specification) (G : Graph) (env : Env) (f : Specification) : Nat := Id.run do
  let ts := evalMatches G env f.matchList
  let fn := names f.matchList
  let ms := d.matchList
  let mut n := 0
  for i in [0:ms.length] do
    let m := ms[i]!
    let pre := flatten (needed m (ms.take i) ++ [m])
    let after := (List.range ms.length).filter fun j =>
      i < j && (needed ms[j]! (ms.take j)).any (·.unknown.name == m.unknown.name)
    let later := names (flatten (after.map (ms[·]!)))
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

/-- `feeds_defer`'s conclusion as the theorem states it: each feed binds only
labels of some descendant and, wherever it binds a label of a top-level match
after `m`, each of its tuples passes `m`'s negative conditions. Unlike
`violationsOn`, a tuple need not bind `m`. -/
def positionalHolds (s : Specification) (G : Graph) (env : Env) (feeds : List Specification) : Bool :=
  let passes := fun (τ : Env) (ns : List Match) => (evalMatches G τ (level ns)).isEmpty ||
    (evalMatches G τ (level ns)).any fun x => (negativesOf ns).any fun ns' => !(evalMatches G x (level ns')).isEmpty
  feeds.all fun f => s.descendants.any fun d =>
    (names f.matchList).all (declaredMatches d.matchList).contains &&
      (List.range d.matchList.length).all fun i =>
        !(names (flatten (d.matchList.drop (i + 1)))).any (names f.matchList).contains ||
          (evalMatches G env f.matchList).all fun τ => (negativesOf (d.matchList.drop i |>.take 1)).all (passes τ)

/-- `dependentFeeds_defer`'s conclusion, and with `bindsM` `ownFeeds_defer`'s:
each feed binds only labels of some descendant and, wherever it binds a label
of a top-level match `x` that needs `m` (and, with `bindsM`, a label of `m`),
each of its tuples passes `m`'s negative conditions. -/
def dependencyHolds (bindsM : Bool) (s : Specification) (G : Graph) (env : Env) (feeds : List Specification) : Bool :=
  let passes := fun (τ : Env) (ns : List Match) => (evalMatches G τ (level ns)).isEmpty ||
    (evalMatches G τ (level ns)).any fun x => (negativesOf ns).any fun ns' => !(evalMatches G x (level ns')).isEmpty
  feeds.all fun f => s.descendants.any fun d =>
    let ms := d.matchList
    let binds := fun (x : Match) => (names (flatten [x])).any (names f.matchList).contains
    (names f.matchList).all (declaredMatches ms).contains &&
      (List.range ms.length).all fun i => (List.range ms.length).all fun j =>
        !(i < j && (needed ms[j]! (ms.take j)).any (·.unknown.name == ms[i]!.unknown.name) && binds ms[j]! &&
          (!bindsM || binds ms[i]!)) ||
          (evalMatches G env f.matchList).all fun τ => (negativesOf [ms[i]!]).all (passes τ)

/-- The vectors on which the positional deferral `feeds_defer` proves of
`buildFeeds` fails of `dependentFeeds` (`docs/findings.md`, T10), each with the
labels other than the givens its environment binds. The first is not hosted
(`isHostedDeep`: the archive joins the folder, not its host); the second is,
and fails only with `d` bound, which `dependentFeeds_defer_hosted` rules out. -/
def positionalMisses : List (String × List (Name × FactId)) :=
  [("dependent-positional-deferral", []), ("dependent-positional-deferral-bound", [("d", 2)])]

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

/-- Every predecessor-closed part of `g`, in its order: each state a replica
may have held. -/
def downSets (g : Graph) : List Graph :=
  g.foldl (fun acc f => acc.flatMap fun S =>
    if f.predecessors.all fun (_, p) => S.any (·.id == p) then [S, S ++ [f]] else [S]) [[]]

/-- `MonotoneCover`'s conclusion on one graph (`Specification.feeds_monotone`):
for every state `g0` a replica held earlier, a replica holding what the feeds
delivered on `g0` and what they deliver on `g` reads what the replicator
reads. With `g0` empty it is `feeds_cover`'s. -/
def monotoneHolds (s : Specification) (g : Graph) (env : Env) (delivered : Graph → List FactId) : Bool :=
  let dg := delivered g
  (downSets g).all fun g0 => coverHolds s g env (delivered g0 ++ dg) []

/-- Tuples of `f` after `B` whose facts were all in `g` were tuples before. -/
def antitoneHolds (f : Specification) (g : Graph) (B : List Fact) (env : Env) : Bool :=
  let before := f.tuples g env
  (f.tuples (g ++ B) env).all fun t => t.any (fun id => B.any (·.id == id)) || before.contains t

/-- **page** (`feeds_local`): on a replica of what `feeds` deliver (`D`), each
of them has the tuples it has on the whole graph. -/
def pageHolds (feeds : List Specification) (s : Specification) (G : Graph) (env : Env) (D extra : List FactId) : Bool :=
  feeds.all fun f => sameSet (f.tuples (replica s G env D extra) env) (f.tuples G env)

/-- For each fact of `G` outside `held`, every fact of `G` but it and its
successors: the largest replicas of `held` that lack it. -/
def dropOnes (G : Graph) (held : List FactId) : List (List FactId) :=
  (G.filter (!held.contains ·.id)).map fun w =>
    let succ := G.foldl (fun S f => if f.predecessors.any (S.contains ·.2) then f.id :: S else S) [w.id]
    (G.filter (!succ.contains ·.id)).map (·.id)

/-- The extra facts the page is checked with: none, all, and each drop-one
replica (`dropOnes`) of what `D` and the givens hold. -/
def pageExtras (s : Specification) (G : Graph) (env : Env) (D : List FactId) : List (List FactId) :=
  [[], G.map (·.id)] ++ dropOnes G (closure G (D ++ givenIds s env))

/-- A mutant is caught on a graph when a replica of its feeds reads something
else, a tuple of one of its feeds appears behind a bookmark, a page of one of
its feeds differs on the replica, or it sends a new client the details of an
excluded entity. -/
def caughtOn (mu : Mutant) (s : Specification) (G : Graph) (env : Env) (B : List Fact) (extra : List FactId) : Bool :=
  (buildFeedsWith mu s).any (fun f => !antitoneHolds f G B env) ||
    !pageHolds (buildFeedsWith mu s) s G env (deliveredWith mu s G env) extra ||
    !positionalHolds s G env (buildFeedsWith mu s)

/-- A feed case catches a mutant when a replica of its feeds does not converge
(`monotoneHolds`), when, with no extra facts or with all of them, a replica of
its feeds breaks another statement, or when, as the case's facts arrive in the
order written, one of its feeds finds a tuple behind a bookmark. -/
def caseCatches (mu : Mutant) (c : FeedCase) : Bool :=
  let all := c.graph.map (·.id)
  !monotoneHolds c.spec c.graph c.env (deliveredWith mu c.spec · c.env) ||
    [[], all].any (fun extra => caughtOn mu c.spec c.graph c.env [] extra) ||
    (List.range c.graph.length).any fun k =>
      (buildFeedsWith mu c.spec).any fun f => !antitoneHolds f (c.graph.take k) (c.graph.drop k) c.env

/-! ## The walk

The walk (`walkFeeds`, `Walk.lean`) makes `buildFeeds`' feeds in the same
order (`walkFeeds_eq`) and enters only a branch that yields one
(`levelWalk_ne_nil`, `negWalk_ne_nil`). Its mutants are one walk,
`levelWalkWith`, parameterized over the test that decides whether to enter a
branch. Each is caught by a feed vector whose `feeds` are not the partial
feeds it builds: it builds one it drops, or misses one. -/

/-- Which part of the walk's test a mutant changes. -/
structure WalkMutant where
  /-- Enter only a branch that yields a feed; otherwise build every partial
  feed, as `buildFeeds` does, and drop afterwards. -/
  prunes : Bool := true
  /-- The test reads what a branch adds, not only the partial feed it starts from. -/
  adds : Bool := true
  /-- What a level adds includes its negative conditions, at any depth. -/
  deep : Bool := true
  /-- What a branch adds includes the conditions after it. -/
  later : Bool := true
  /-- What a branch adds includes what follows the level: the continuation. -/
  follows : Bool := true

def WalkMutant.grows (mu : WalkMutant) (ms : List Match) : Bool :=
  if mu.deep then deepWalks ms else walksSuccessor (level ms)

/-- Whether to enter a branch: the partial feed it starts from walks a
successor edge (`base`), or what it adds does (`extra`). -/
def WalkMutant.enters (mu : WalkMutant) (base extra : Bool) : Bool :=
  !mu.prunes || base || (mu.adds && extra)

partial def projectionGrowsWith (mu : WalkMutant) (p : Projection) : Bool :=
  mu.follows && p.children.any fun (ms, q) => mu.grows ms || projectionGrowsWith mu q

mutual
  partial def levelWalkWith (mu : WalkMutant) (k : List Match → List (List Match)) (kg : Bool) (P : List Match) :
      List Match → List (List Match)
    | [] => k P
    | m :: rest => negWalkWith mu (fun Q => levelWalkWith mu k kg Q rest) (kg || mu.grows rest) (P ++ level [m]) (negativesOf [m])

  partial def negWalkWith (mu : WalkMutant) (k : List Match → List (List Match)) (kg : Bool) (Q : List Match) :
      List (List Match) → List (List Match)
    | [] => k Q
    | ns :: rest =>
      let after := (mu.follows && kg) || (mu.later && rest.any mu.grows)
      let E := Q ++ level ns
      (if mu.enters (walksSuccessor E) false then [E] else []) ++
        ((if mu.enters (walksSuccessor Q) after then negWalkWith mu k kg (addLast (.existential false (level ns)) Q) rest
          else []) ++
          (negativesOf ns).flatMap fun ns' =>
            if mu.enters (walksSuccessor E) (after || mu.grows ns') then levelWalkWith mu (fun Q' => negWalkWith mu k kg Q' rest) after E ns'
            else [])
end

partial def projectionWalkWith (mu : WalkMutant) (p : Projection) (P : List Match) : List (List Match) :=
  (if mu.enters (walksSuccessor P) false then [P] else []) ++ p.children.flatMap fun (ms, q) =>
    if mu.enters (walksSuccessor P) (mu.grows ms || projectionGrowsWith mu q) then
      levelWalkWith mu (projectionWalkWith mu q) (projectionGrowsWith mu q) P ms
    else []

/-- The partial feeds a mutant walk builds. -/
def walkWith (mu : WalkMutant) (s : Specification) : List (List Match) :=
  levelWalkWith mu (projectionWalkWith mu s.projection) (projectionGrowsWith mu s.projection) [] s.matchList

def walkMutants : List (String × WalkMutant) := [
  ("build every partial feed, and drop afterwards", { prunes := false }),
  ("enter a branch only when the partial feed it starts from walks a successor edge", { adds := false }),
  ("a level adds what its matches walk, not its negative conditions'", { deep := false }),
  ("a branch adds nothing of the conditions after it", { later := false }),
  ("a branch adds nothing of what follows the level", { follows := false })]

/-- A feed case catches a walk mutant when the partial feeds the mutant
builds are not the vector's `feeds`: it builds one it drops, or misses one. -/
def walkCaseCatches (mu : WalkMutant) (c : FeedCase) : Bool :=
  ((walkWith mu c.spec).map (asFeed c.spec.given)).map (·.matchList) != (buildFeeds c.spec).map (·.matchList)

/-! ## The dependent cut (jinaga-spec#156)

Cut at what each condition depends on (`dependentFeeds`), an excluding feed
holds the closure of its unit within the feed so far, then the condition's
level (`Cut`). Its mutants are one builder, `dependentWith`, parameterized
over the rule of the cut that varies; `dependentFeeds` stays as the
specification reads, and is checked to make the same feeds as the family with
no rule changed. Each mutant is caught by a named feed vector on which one of
the statements below fails: a replica of the feeds reads something else
(`feeds_cover`), a tuple appears behind a bookmark (`feed_antitone`), a page
differs on the replica (`feeds_local`), a new client gets the details of an
excluded entity, details being what needs it (`violationsOn`), the vector's
other order has feeds of other keys, or a feed has a key no writing of the
read has (`writtenKeys`). -/

/-- Which rule of the dependent cut a mutant changes. -/
structure DepMutant where
  /-- An excluding feed is cut at what its condition depends on, not at the
  whole feed so far. -/
  dependent : Bool := true
  /-- The matches a unit needs through others of them count, not only those
  it names. -/
  transitive : Bool := true
  /-- A needed match keeps the states of its conditions: filtered, or the
  restoration's chain. -/
  keepsStates : Bool := true
  /-- The unit's matches are all kept, not only the condition's match and
  those that enclose it. -/
  keepsUnit : Bool := true
  /-- A child specification's cut holds the whole parent feed. -/
  pinsParent : Bool := true
  /-- Within the unit, the states of the matches the condition's match needs
  are kept (`priorMatches`), not only those of the matches that enclose it. -/
  keepsNeededInUnit : Bool := true
  /-- Without `keepsNeededInUnit`, the states of every match that encloses
  the condition's match are kept, not only the one it is written in. -/
  keepsEnclosing : Bool := true
  /-- An excluding feed holds the context and the unit's whole level, with no
  filter (#156, option 3), not what its condition depends on. -/
  wholeLevel : Bool := false
  /-- An excluding feed holds the states of every condition of the unit walked
  before it, not only those of the matches it depends on (#156, option 5). -/
  keepsAllStates : Bool := false
  /-- A unit keeps every match of the level written before it, not only those
  it needs: the cut follows the order the level is written in. -/
  keepsBefore : Bool := false
  /-- A restoration's inner levels are cut from the whole feed so far, not
  from the excluding feed at the condition they restore. -/
  restoresFromWhole : Bool := false
  /-- Only the top level is cut at what each condition depends on: a
  restoration's levels and a child specification's are cut as written. -/
  topOnly : Bool := false
  /-- An excluding feed is cut at what its condition's own paths need
  (`Cut.ownFeed`, `ownFeeds`, jinaga-spec#165 T16), not at what its unit
  needs through its other conditions. -/
  own : Bool := false
  /-- With `own`, the seed holds the unit's path conditions. -/
  ownHostPaths : Bool := true
  /-- With `own`, the seed holds the conditions whose states the feed keeps. -/
  ownStates : Bool := true
  /-- With `own`, the seed holds the condition with the conditions inside it,
  not only its level. -/
  ownDeep : Bool := true
  /-- A restoration's inner levels are cut from its own level alone, without
  the excluding feed's context. -/
  restoresFromLevel : Bool := false
  /-- An excluding feed holds every partner of the unit, before and after it,
  each with the states of its conditions: the partners' negatives guard the
  witnesses, symmetrically (T18, cut B'). -/
  keepsPartners : Bool := false
  /-- Cut G (`Cutting.grant`) with the form's grant context: each cut taken
  at its unit naming its grants written before it. -/
  grant : Option GrantCtx := none
  /-- With `grant`, the matches before the unit name their own grants too
  (`Cutting.hostsOf`), so a cut that keeps a match keeps its grants. -/
  grantHosts : Bool := true
  /-- With `grant`, T18's screened form instead: the unit's grant closure
  after the cut, each grant with its negative conditions' levels as filters. -/
  grantFilters : Bool := false

/-- The mutant a level below the top is cut with. -/
def DepMutant.below (mu : DepMutant) : DepMutant := if mu.topOnly then { mu with dependent := false } else mu

mutual
  /-- For each match `flatten` joins into the level, the labels of the
  matches that enclose it: `priorMatches` without the matches it needs. With
  `direct`, only the match it is written in. -/
  def enclosingMatches (direct : Bool) (outer : List Name) : List Match → List (List Name)
    | [] => []
    | .mk u cs :: rest =>
      outer :: (enclosingConditions direct (if direct then [u.name] else outer ++ [u.name]) cs ++
        enclosingMatches direct outer rest)

  def enclosingConditions (direct : Bool) (outer : List Name) : List Condition → List (List Name)
    | [] => []
    | .path _ :: cs => enclosingConditions direct outer cs
    | .existential false _ :: cs => enclosingConditions direct outer cs
    | .existential true ms :: cs => enclosingMatches direct outer ms ++ enclosingConditions direct outer cs
end

/-- The grant closure of `m`: its grants and the matches they need, without
`m` and the matches it needs. T18's form, which the mutant of cut G with
filters only reads. -/
def JinagaSpec.GrantCtx.closure (k : GrantCtx) (L : List Match) (m : Match) : List Match :=
  let nd := (needed m (beforeIn L m)).map (·.unknown.name) ++ [m.unknown.name]
  let names := (k.grants L m).flatMap fun p => (needed p (beforeIn L p) ++ [p]).map (·.unknown.name)
  L.filter fun x => names.contains x.unknown.name && !nd.contains x.unknown.name

/-- A match with its negative conditions as filters of their levels: how
T18's screened cut G held a grant, and how the mutant that keeps every
partner holds one. -/
def Match.withFilters (x : Match) : Match :=
  .mk x.unknown (x.paths.conditions ++ x.negatives.map fun ns => .existential false (level ns))

def DepMutant.unit (mu : DepMutant) (X P before : List Match) (m : Match) (after : List Match) : Cut :=
  if mu.keepsPartners then ⟨holdersOf [m], [], m, fun _ =>
    X ++ P.filter (fun x => (declaredMatches before).contains x.unknown.name) ++ level [m] ++ (flatten after).map Match.withFilters⟩ else
  if mu.wholeLevel then ⟨(holdersOf [m]).map fun (h, _) => (h, []), [], m, fun _ => X ++ level (before ++ m :: after)⟩ else
  let (host, hosts, extra) := match mu.grant with
    | none => (m, before, [])
    | some k => if mu.grantFilters then (m, before, (flatten (k.closure (before ++ m :: after) m)).map Match.withFilters) else
        (m.withGrants (k.grants (before ++ [m]) m),
          if mu.grantHosts then before.mapIdx (fun i (x : Match) => x.withGrants (k.grants (before.take i ++ [x]) x)) else before, [])
  let ns := fun seed => if mu.keepsBefore then before else if mu.transitive then needed seed hosts else before.filter seed.needs
  let kept := fun seed => if mu.keepsStates then (P.filter fun x => (declaredMatches (ns seed)).contains x.unknown.name)
    else (P.filter fun x => (names (flatten (ns seed))).contains x.unknown.name).map Match.paths
  let holders := if mu.keepsNeededInUnit then holdersOf [m] else
    ((flatten [m]).zip (enclosingMatches (!mu.keepsEnclosing) [] [m])).flatMap fun (x, e) => x.negatives.map fun _ => (x.unknown.name, e)
  ⟨holders, [], host, fun seed => X ++ kept seed ++ level [m] ++ extra⟩

/-- `Cut.ownFeed` with the rule `mu` changes. -/
def DepMutant.ownFeed (mu : DepMutant) (c : Cut) (N : List Match) : List Match :=
  let cond := fun n => if mu.ownDeep then n else level n
  c.feedAt (.mk c.host.unknown ((if mu.ownHostPaths then (level [c.host]).flatMap (·.conditions) else []) ++
    ((cond N :: if mu.ownStates then c.held.map (cond ·.2.1) else []).map (.existential false ·))))

/-- What the excluding feed at the cut's next condition holds before its
level; `um` names the unit's matches. -/
def DepMutant.feed (mu : DepMutant) (c : Cut) (um : List Name) : List Match :=
  let (h, around) := c.holders.headD ("", [])
  if mu.keepsAllStates then c.states.foldl Cut.state (c.baseOf c.host)
  else if mu.keepsUnit then c.feed
  else { c with baseOf := fun seed => (c.baseOf seed).filter fun x =>
    !um.contains x.unknown.name || x.unknown.name == h || around.contains x.unknown.name }.feed

mutual
  partial def depLevel (mu : DepMutant) (k : List Match → List (List Match)) (X P before : List Match) :
      List Match → List (List Match)
    | [] => k P
    | m :: rest =>
      depNeg mu (fun Q => depLevel mu k X Q (before ++ [m]) rest) (mu.unit X P before m rest) (names (level [m]))
        (P ++ level [m]) (negativesOf [m])

  partial def depNeg (mu : DepMutant) (k : List Match → List (List Match)) (c : Cut) (um : List Name)
      (Q : List Match) : List (List Match) → List (List Match)
    | [] => k Q
    | ns :: rest =>
      let E := (if !mu.dependent then Q else if mu.own then mu.ownFeed c ns else mu.feed c um) ++ level ns
      E :: (depNeg mu k (c.next ns none) um (addLast (.existential false (level ns)) Q) rest ++
        (negativesOf ns).flatMap fun ns' =>
          depLevel mu.below (fun Q' => depNeg mu k (c.next ns (some (Q'.drop Q.length))) um Q' rest)
            (if mu.restoresFromWhole then Q ++ level ns else if mu.restoresFromLevel then level ns else E) (Q ++ level ns) [] ns')
end

partial def depProjection (mu : DepMutant) (p : Projection) (P : List Match) : List (List Match) :=
  P :: p.children.flatMap fun (ms, q) =>
    if mu.pinsParent then depLevel mu.below (depProjection mu q) P P [] ms else depLevel mu.below (depProjection mu q) [] P P ms

def dependentWith (mu : DepMutant) (s : Specification) : List Specification :=
  feedsOf s (depLevel mu (depProjection mu s.projection) [] [] [] s.matchList)

def depMutants : List (String × DepMutant) := [
  ("dependent: cut at the whole feed so far, as written", { dependent := false }),
  ("dependent: only the matches the unit names, not those they need", { transitive := false }),
  ("dependent: a needed match without the states of its conditions", { keepsStates := false }),
  ("dependent: only the condition's match of the unit, and those that enclose it", { keepsUnit := false }),
  ("dependent: a child specification's cut holds only what its unit needs of the parent feed", { pinsParent := false }),
  ("dependent: within a unit, keep only the enclosing matches' states", { keepsNeededInUnit := false }),
  ("dependent: within a unit, keep only the state of the match the condition is written in", { keepsNeededInUnit := false, keepsEnclosing := false }),
  ("dependent: cut at the context and the unit's whole level, unfiltered (#156, option 3)", { wholeLevel := true }),
  ("dependent: keep the states of every condition of the unit walked before (#156, option 5)", { keepsAllStates := true }),
  ("dependent: keep every match of the level written before the unit", { keepsBefore := true }),
  ("dependent: a restoration's inner levels cut from the whole feed so far", { restoresFromWhole := true }),
  ("dependent: only the top level cut at what each condition depends on, the levels below cut as written", { topOnly := true }),
  ("dependent: keep every partner, with its states (T18, cut B')", { keepsPartners := true })]

/-- The wrong cuts G (jinaga-spec#165 T18b), each with the form's grant
context supplied by `grantWith`. -/
def grantMutants : List (String × DepMutant) := [
  ("grant: T18's form, each grant after the cut with its conditions' levels as filters", { grantFilters := true }),
  ("grant: the matches before the unit without their grants (no `hostsOf`)", { grantHosts := false })]

/-- Cut G of a read with the rule `mu` changes, of its placed form, as
`Specification.grantFeeds`. -/
def grantWith (mu : DepMutant) (s : Specification) : List Specification :=
  let t := s.withholdForm
  dependentWith { mu with grant := some t.grantCtx } t

/-- The statements cut G is screened for that fail of the mutant `mu` on a
feed case: P where the read passes `isGrantsBefore`, monotone cover, and the
page. -/
def grantCaseFails (mu : DepMutant) (c : FeedCase) : List String :=
  let fs := grantWith mu c.spec
  let t := c.spec.withholdForm
  let delivered := fun G => fs.flatMap fun f => (f.tuples G c.env).flatten
  [("P", t.isGrantsBefore && !withholdsPOn t fs c.graph c.env (fun _ => false)),
   ("monotone", !monotoneHolds c.spec c.graph c.env delivered),
   ("page", (pageExtras c.spec c.graph c.env (delivered c.graph)).any (!pageHolds fs c.spec c.graph c.env (delivered c.graph) ·))]
    |>.filterMap fun (n, b) => if b then some n else none

/-- The wrong own-paths cuts (jinaga-spec#165 T16), each caught as a
dependent mutant is (`depCaseCatches`). -/
def ownMutants : List (String × DepMutant) := [
  ("own: the seed without the unit's paths", { own := true, ownHostPaths := false }),
  ("own: the seed without the conditions whose states the feed keeps", { own := true, ownStates := false }),
  ("own: the seed holds the condition's level only", { own := true, ownDeep := false }),
  ("own: a restoration's inner levels cut from its level alone", { own := true, restoresFromLevel := true })]

/-! ## Canonical placement (jinaga-spec#156, option B)

The dependency cut reads which match a condition is written on, so option B
cuts the specification placed (`placedFeeds`, `Specification.place`). Its
mutants are one placement, `placeWith`, parameterized over the rule that
varies, each cut at what each condition depends on (`dependentFeeds`); each is
caught by a feed vector whose `moved` writing, the same read with its
conditions on other matches, gets feeds of other keys. -/

/-- Which rule of the canonical placement a mutant changes. -/
structure PlaceMutant where
  /-- Conditions are moved at all. -/
  places : Bool := true
  /-- Positive existential conditions move too, not only negative ones. -/
  movesPositive : Bool := true
  /-- The match a condition is written on counts as one it names. -/
  countsHost : Bool := false

/-- `placeLevel` with the rule `pm` changes. -/
partial def placeLevelWith (pm : PlaceMutant) (ms : List Match) : List Match :=
  let ms := ms.map fun m => .mk m.unknown (m.conditions.map fun
    | .existential e b => .existential e (placeLevelWith pm b)
    | c => c)
  let cs := ms.zipIdx.flatMap fun (m, j) => (m.conditions.filter (!·.isPath)).map (·, j)
  let host := fun (c : Condition) (j : Nat) =>
    if !pm.places || !(pm.movesPositive || c matches .existential false _) then j
    else if pm.countsHost then max (hostOf ms c) j else hostOf ms c
  ms.zipIdx.map fun (m, i) =>
    .mk m.unknown (m.conditions.filter (·.isPath) ++ (cs.filter fun (c, j) => host c j == i).map (·.1))

partial def placeProjectionWith (pm : PlaceMutant) : Projection → Projection
  | .composite cs => .composite (cs.map fun
    | .specification n ms p => .specification n (placeLevelWith pm ms) (placeProjectionWith pm p)
    | c => c)
  | p => p

def placedWith (pm : PlaceMutant) (s : Specification) : List Specification :=
  dependentFeeds { s with matchList := placeLevelWith pm s.matchList, projection := placeProjectionWith pm s.projection }

def placeMutants : List (String × PlaceMutant) := [
  ("placed: no placement, each condition cut where it is written", { places := false }),
  ("placed: only negative conditions move", { movesPositive := false }),
  ("placed: the match a condition is written on counts as one it names", { countsHost := true })]

/-- A feed case catches a placement mutant when its feeds differ in keys from
those of its `moved` writing, or of its other order (`reordered`). -/
def placeCaseCatches (pm : PlaceMutant) (c : FeedCase) : Bool :=
  let keys := fun s => (placedWith pm (withDistinctLabels s)).map Specification.feedKey
  [c.reordered, c.moved].any fun o => o.any fun t => !sameSet (keys c.spec) (keys t)

/-- The feed keys of every writing of `s` (`Specification.writings`), each cut
as written (`writtenFeeds`): a rule that shares `s` has these. -/
def writtenKeys (s : Specification) : List (List Label × List Nat) :=
  s.writings.flatMap fun w => (Specification.writtenFeeds w).map Specification.feedKey

/-- The statements that fail of a dependent mutant on a feed case:
`caseCatches`'s, with the dependent details (`cover`, `page`, `defer`,
`antitone`); a feed of a read apart is not canonical (`canonical`,
`dependentFeeds_canonical`): it names a label it does not bind; it and its
other order (`reordered`) have feeds of different keys (`reorder`), or an
order apart other read keys (`readKeys`); or one of its feeds has the key of
no feed of a writing of the read (`written`, theorem 5). -/
def depCaseFails (mu : DepMutant) (c : FeedCase) (only : String → Bool := fun _ => true) : List String :=
  let fs := dependentWith mu c.spec
  let delivered := fun G => fs.flatMap fun f => (f.tuples G c.env).flatten
  let keys := fun s => (dependentWith mu (withDistinctLabels s)).map Specification.feedKey
  let checks : List (String × (Unit → Bool)) :=
    [("monotone", fun _ => !monotoneHolds c.spec c.graph c.env delivered),
    ("page", fun _ => (pageExtras c.spec c.graph c.env (delivered c.graph)).any
      (!pageHolds fs c.spec c.graph c.env (delivered c.graph) ·)),
    ("defer", fun _ => deferViolations c.spec c.graph c.env fs > 0),
    ("antitone", fun _ => (List.range c.graph.length).any (fun k => fs.any fun f =>
      !antitoneHolds f (c.graph.take k) (c.graph.drop k) c.env)),
    ("canonical", fun _ => c.spec.isApart && fs.any (!·.canonical)),
    ("reorder", fun _ => c.reordered.any fun t => !sameSet (keys c.spec) (keys t)),
    ("readKeys", fun _ => c.spec.isApart && c.spec.reorderings.any fun t => t.isApart &&
      !sameSet ((dependentWith mu c.spec).map Specification.readKey) ((dependentWith mu t).map Specification.readKey)),
    ("written", fun _ => fs.any fun f => !(writtenKeys c.spec).contains f.feedKey)]
  checks.filterMap fun (n, b) => if only n && b () then some n else none

/-- A feed case catches a dependent mutant when one of the statements fails on
it (`depCaseFails`). -/
def depCaseCatches (mu : DepMutant) (c : FeedCase) : Bool := !(depCaseFails mu c).isEmpty

/-- The feed vectors on which the own-paths cut fails theorem 5: a feed it
cuts is a feed of no writing of the read cut as written (jinaga-spec#165 T16,
`docs/tiers.md`). -/
def ownUnwritten : List String := ["documents-unless-linked", "own-paths-team-alerts", "own-defer-through-a-sibling-condition",
  "own-defer-hosted-deleted-folder"]

/-- The statements of `depCaseFails` not proved of the own-paths cut, which
`check-feeds mutants` screens `ownFeeds` against. Cover, canonicity and
antitone are proved for every cut but the written one (T16); the page
(`cutFeeds_local`, T17), deferral of what a feed binds (`ownFeeds_defer`,
T17: a tuple that binds an excluded entity, as `violationsOn` counts, binds a
label of it) and the read keys of an order apart (`ownReadKeys_reorders`,
T17) too. The feed keys of the other order, each renamed (`reorder`), stay
screened: renaming is not in the order statement, as for the dependent cut.
Theorem 5 is false of it (`ownUnwritten`). -/
def ownUnproved : List String := ["reorder", "written"]

/-- A feed case catches an own-paths mutant when a statement the own-paths
cut keeps fails of it: any of `depCaseFails` but theorem 5. -/
def ownCaseCatches (mu : DepMutant) (c : FeedCase) : Bool := (depCaseFails mu c).any (· != "written")

/-! ## Placement onto the givens (jinaga-spec#165 T14)

`Specification.placeGivens` places each level (`Specification.place`), then
lifts each top-level condition that names no match onto a gate bound to a
given (`Specification.liftGivens`). Its mutants are one lift, `liftWith`,
parameterized over the given each condition goes to, and two placements
that do not lift. Each changes the candidate pair's decision on a named
established vector (`placed`), the rule written as the read, or the results
of a named feed vector. -/

/-- `Specification.liftGivens` with the given each condition is lifted onto chosen by `host`. -/
def liftWith (host : Specification → Condition → Option Label) (s : Specification) : Specification :=
  let host := host s
  let lifted := s.matchList.flatMap fun m => m.conditions.filter (host · |>.isSome)
  let onto := s.given.filter fun l => lifted.any (host · == some l)
  let links := onto.zip (freshLabels s.labels onto.length)
  let gates := links.map fun (l, x) => gateMatch x l (lifted.filter (host · == some l))
  let kept := s.matchList.map fun m => .mk m.unknown (m.conditions.filter (host · |>.isNone))
  { s with matchList := gates ++ relabelMatches (gateLabel links) kept }

/-- Every condition `givenHost` lifts, onto one gate, bound to the first given
that takes one, as `reduceGivenConditions` builds its gate. -/
def oneGateHost (s : Specification) (c : Condition) : Option Label :=
  let h := givenHost s.given s.matchList
  if (h c).isSome then (s.given.filter fun l => s.matchList.any fun m => m.conditions.any (h · == some l)).head?
  else none

/-- A condition that names no match onto the first given it names, joined by
the level or not. -/
def firstNamedHost (s : Specification) : Condition → Option Label
  | .path _ => none
  | c@(.existential _ cms) => if s.matchList.any (c.freeLabels.contains ·.unknown.name) then none
      else (usedGivens s.given (cms.map Match.paths)).head?

/-- Every top-level existential condition on the level's last match: the
latest binder, where `relocateConditions` would leave none earlier. -/
def lastPlace (s : Specification) : Specification :=
  let ms := s.matchList
  let cs := ms.flatMap (·.conditions.filter (!·.isPath))
  { s with matchList := ms.zipIdx.map fun (m, i) =>
      Match.mk m.unknown (m.conditions.filter (·.isPath) ++ (if i + 1 == ms.length then cs else [])) }

/-- Each condition of a top-level existential condition's matches that names
none of them moved out, beside the existential condition: across its boundary. -/
def crossBoundary (s : Specification) : Specification :=
  let cross := fun (m : Match) => Match.mk m.unknown (m.conditions.flatMap fun
    | .existential e cms =>
      let keep := fun (c : Condition) => c.isPath || c.freeLabels.any (cms.map (·.unknown.name)).contains
      .existential e (cms.map fun n => .mk n.unknown (n.conditions.filter keep)) ::
        cms.flatMap fun n => n.conditions.filter (!keep ·)
    | c => [c])
  let t := s.placeGivens
  { t with matchList := t.matchList.map cross }

def givensMutants : List (String × (Specification → Specification)) := [
  ("givens: no gates, each level placed only", Specification.place),
  ("givens: every condition on the level's last match", lastPlace),
  ("givens: one gate for every lifted condition, on the first given that takes one",
    fun s => liftWith oneGateHost s.place),
  ("givens: a gate on the first given the condition names, joined or not",
    fun s => liftWith firstNamedHost s.place),
  ("givens: a condition moved out of the existential condition it is written in", crossBoundary)]

/-- The shape test's decision on the read `s`, with the rule written as `s`,
both placed by `place` before they are collapsed and cut: `Policy.shares`
when `place` is `Specification.placeGivens` (checked on every placed case
below). -/
def admitsPlacedBy (place : Specification → Specification) (s : Specification) : Bool :=
  let fs := (place s).collapsed.feeds
  let est := establish (if isWellFormedDeep (place s) && isRootedDeep (place s) then (place s).collapsed.feeds.filter isJoined else [])
  !fs.isEmpty && fs.all (sharesIn est ·)

/-- The policy whose one rule shares `r` with everyone. -/
def policyOf (r : Specification) : Policy := {
  hash := id
  contentHash := fun _ => none
  fits := fun _ _ => true
  mayCreate := fun _ _ _ => true
  rules := [{ share := r, user := none }] }

/-- A graph that holds one fact twice (the reviewer's counterexample to
`placeGivens_read` without its hypothesis on the graph). No history builds
it: a save stores each fact once (`Graph.newIn`, `Replicator.run_nodup`), and
the second element records that the save `[fg, fg]` stores `fg` once. The read
`(g: T) { u: U [u->g = g, !E { e: E [e->g = g] }] } => u` binds the doubled fact
only as a given, so as written it reads the U once; placed onto the givens,
the gate on `g` ranges over both copies and reads it twice. As sets the two
agree (`placeGivens_mem_read`, `placeGivens_reads`). -/
def doubledGiven : Specification × Graph × Graph × Env :=
  let s := spec [("g", "T")]
    [unknown "u" "U" [path [role "g" "T"] "g", notExists [unknown "e" "E" [path [role "g" "T"] "g"]]]] (fact "u")
  let fg : Fact := ⟨1, "T", []⟩
  let fu : Fact := ⟨2, "U", [("g", 1)]⟩
  let P : Policy := {
    hash := id
    contentHash := fun _ => none
    fits := fun _ _ => true
    mayCreate := fun _ _ _ => true
    rules := [] }
  (s, [fg, fg, fu], (Replicator.run P [.save [fg, fg]]).store, s.bindGivens [1])

/-- A read whose given is named twice: every descendant well formed, rooted,
and declaring each label once, but placed onto its givens it declares the
condition's `e` twice, once under each gate (`["given", "e", "given2", "e",
"u"]`). So `distinct_placeGivens_descendants` needs the givens named once
(`Specification.givensNamedOnce`), as `Specification.Apart` does. The
dependent cut renames apart first (`Specification.dependentCut`,
`withDistinctLabels_distinct`), so T11's `dependentFeeds_local_distinct`
applies to a placed form all the same. -/
def givenNamedTwice : Specification :=
  spec [("g", "T"), ("g", "T")]
    [unknown "u" "U" [path [role "g" "T"] "g", notExists [unknown "e" "E" [path [role "g" "T"] "g"]]]] (fact "u")

/-! ## The canonical order (jinaga-spec#156, canonical order + written cut)

`canonFeeds` cuts the specification in canonical order as written
(`Specification.canonOrder`). Its mutants are one order, `canonOrderWith`,
parameterized over the rule that varies; each is caught by a named vector:
its writings (`reordered`, `moved`, a rule's `rewritten`) get feeds of other
keys, one of its feeds is a product though the specification is product free
and bridged, a statement fails, or its feeds are the dependent cut's
(`dependentFeeds`) and the mutant's are not. -/

/-- Which rule of the canonical order a mutant changes. -/
structure CanonMutant where
  /-- Matches are put in canonical order at all. -/
  orders : Bool := true
  /-- Conditions are placed (`arrange`) at all. -/
  places : Bool := true
  /-- The candidates are the matches joined to what is placed. -/
  connects : Bool := true
  /-- The key counts the conditions naming the match before its structure. -/
  condsFirst : Bool := true
  /-- Ties are decided by the labels' names, not the labelling. -/
  byName : Bool := false
  /-- A condition written twice is kept once before the order
  (`Specification.collapse`). -/
  collapsesFirst : Bool := false
  /-- A condition written twice is kept once after the order. -/
  collapsesAfter : Bool := true
  /-- The order is computed again after the collapse. -/
  reorders : Bool := true
  /-- The structure reads a match's path conditions from both ends, not
  only those written on it. -/
  spreadsPaths : Bool := true
  /-- The key counts the existential conditions naming the match, not those
  written on it. -/
  countsNaming : Bool := true

/-- `levelOrder` with the rule `mu` changes. -/
def levelOrderWith (mu : CanonMutant) (rank : Name → Nat) (ctx : List Name) (ms : List Match) : List Nat :=
  if !mu.orders then List.range ms.length else
  let es := unitEdges ms
  let units := ms.map (·.unknown.name)
  let d := costOf (ctx ++ units) (dists ctx units es)
  let name := fun i => units.getD i ""
  greedy (fun i j => mu.connects && joins es (name i) (name j))
    (fun i => mu.connects && es.any fun (a, pc) => a == name i && ctx.contains pc.labelRight)
    (fun i => match ms[i]? with
      | some m =>
        let x := m.unknown.name
        let cs := existentials ms
        let written := m.conditions.filter (!·.isPath)
        let k := unitKey rank ctx ms d m
        let k := if mu.countsNaming then k else
          k.take 3 ++ [cs.length - naming written false x, cs.length - naming written true x] ++ k.drop 5
        let k := if mu.spreadsPaths then k else
          k.take 5 ++ nameKey m.unknown.type ++ listKey id (sortKeys ((unitEdges ms).filterMap fun (a, pc) =>
            if a == x then some (listKey roleKey pc.rolesLeft ++ endKey ctx ms pc.labelRight ++ listKey roleKey pc.rolesRight)
            else none)) ++ [rank x]
        if mu.condsFirst then k else k.take 3 ++ k.drop 5
      | none => [])
    ms.length [] (List.range ms.length)

def orderedNamesWith (mu : CanonMutant) (rank : Name → Nat) (ctx : List Name) (ms : List Match) : List Name :=
  (permuteBy (levelOrderWith mu rank ctx ms) ms).map (·.unknown.name)

def levelStepWith (mu : CanonMutant) (rank : Name → Nat) (ctx : List Name) (ms inner : List Match) : List Match :=
  let L := permuteBy (levelOrderWith mu rank ctx ms) inner
  if mu.places then arrange rank (ctx ++ orderedNamesWith mu rank ctx ms) L else L

mutual
  partial def canonInWith (mu : CanonMutant) (rank : Name → Nat) (ctx : List Name) : List Match → List Match
    | [] => []
    | .mk u cs :: rest => .mk u (canonCondsWith mu rank ctx cs) :: canonInWith mu rank ctx rest

  partial def canonCondsWith (mu : CanonMutant) (rank : Name → Nat) (ctx : List Name) : List Condition → List Condition
    | [] => []
    | .path pc :: cs => .path pc :: canonCondsWith mu rank ctx cs
    | .existential e ns :: cs =>
      .existential e (levelStepWith mu rank ctx ns (canonInWith mu rank (ctx ++ orderedNamesWith mu rank ctx ns) ns)) ::
        canonCondsWith mu rank ctx cs
end

def canonLevelWith (mu : CanonMutant) (rank : Name → Nat) (ctx : List Name) (ms : List Match) : List Match :=
  levelStepWith mu rank ctx ms (canonInWith mu rank (ctx ++ orderedNamesWith mu rank ctx ms) ms)

partial def canonProjectionWith (mu : CanonMutant) (rank : Name → Nat) (ctx : List Name) : Projection → Projection
  | .composite cs => .composite (cs.map fun
    | .specification n ms p => .specification n (canonLevelWith mu rank ctx ms)
        (canonProjectionWith mu rank (ctx ++ orderedNamesWith mu rank ctx ms) p)
    | c => c)
  | p => p

/-- `Specification.canonOrder` with the rule `mu` changes. -/
def canonOrderWith (mu : CanonMutant) (s : Specification) : Specification :=
  -- The order is computed once, not at every lookup of the rank.
  let o := if mu.byName then s.unknowns.mergeSort fun a b => decide (a ≤ b) else (spreadSpec s).leafOrder
  let rank := rankIn o
  let ctx := s.given.map (·.name)
  { s with matchList := canonLevelWith mu rank ctx s.matchList,
           projection := canonProjectionWith mu rank (ctx ++ orderedNamesWith mu rank ctx s.matchList) s.projection }

/-- `canonFeeds` with the rule `mu` changes. -/
def canonFeedsWith (mu : CanonMutant) (s : Specification) : List Specification :=
  let t := withDistinctLabels s
  let o := canonOrderWith mu (if mu.collapsesFirst then t.collapse else t)
  let o := if mu.collapsesAfter then o.collapse else o
  writtenFeeds (if mu.reorders then canonOrderWith mu o else o)

def canonMutants : List (String × CanonMutant) := [
  ("canonical: no canonical order, cut as written", { orders := false, places := false }),
  ("canonical: matches in canonical order, conditions where written", { places := false }),
  ("canonical: no preference for the matches joined to what is placed", { connects := false }),
  ("canonical: structure before the conditions naming a match", { condsFirst := false }),
  ("canonical: ties decided by the labels' names", { byName := true }),
  ("canonical: no collapse, a condition written twice kept twice", { collapsesAfter := false, reorders := false }),
  ("canonical: collapse only before the order", { collapsesFirst := true, collapsesAfter := false, reorders := false }),
  ("canonical: collapse before and after the order, ordered once", { collapsesFirst := true, reorders := false }),
  ("canonical: collapse after the order, not ordered again", { reorders := false }),
  ("canonical: a match's structure reads only the path conditions written on it", { spreadsPaths := false }),
  ("canonical: the key counts the existential conditions written on a match, not those naming it", { countsNaming := false })]

/-- Some feed of a product free, bridged specification is a product. -/
def cutsAProduct (s : Specification) (fs : List Specification) : Bool :=
  isProductFree s && isBridged s && fs.any fun f => !isLinked (level f.matchList)

/-- The feeds' keys are all keys of the dependent cut's feeds (`dependentFeeds`). -/
def isDependentCut (s : Specification) (fs : List Specification) : Bool :=
  let dep := (dependentFeeds (withDistinctLabels s)).map Specification.feedKey
  fs.all fun f => dep.contains f.feedKey

/-- A feed case catches a canonical order mutant when its writings get feeds
of other keys, one of its feeds is a product, a statement fails of them
(`feeds_cover`, `feeds_defer` on the specification in canonical order), or
the canonical feeds are the dependent cut's and the mutant's are not. -/
def canonCaseCatches (mu : CanonMutant) (c : FeedCase) : Bool :=
  let fs := canonFeedsWith mu c.spec
  let keys := fun s => (canonFeedsWith mu s).map Specification.feedKey
  ([c.reordered, c.moved, c.rewritten].any fun o => o.any fun t => !sameSet (keys c.spec) (keys t)) ||
    cutsAProduct c.spec fs ||
    !monotoneHolds c.spec c.graph c.env (fun G => fs.flatMap fun f => (f.tuples G c.env).flatten) ||
    !positionalHolds c.spec.inCanonOrder c.graph c.env fs ||
    (isDependentCut c.spec (canonFeeds c.spec) && !isDependentCut c.spec fs)

/-- A rule of an established vector catches a canonical order mutant when one
of its share specification's feeds is a product, or the rule written again
(`rewritten`) gets feeds of other keys. -/
def canonRuleCatches (mu : CanonMutant) (c : EstablishedCase) : Bool :=
  let keys := fun s => (canonFeedsWith mu (Specification.collapsed s)).map Specification.feedKey
  cutsAProduct c.rule.share (canonFeedsWith mu c.rule.share) ||
    c.rewritten.any fun t => !sameSet (keys c.rule.share) (keys t)

/-- A feed case catches a canonical order mutant by the statement of
`canonFeeds_writing` alone: one of its other writings, a writing of it
(`Specification.isWritingOf`, which compares the two renamed apart), both
well formed with each given named once (`isWellFormedDeep`,
`Specification.givensNamedOnce`), gets feeds of other keys, in order
(`Specification.readKey`). -/
def canonWritingCatches (mu : CanonMutant) (c : FeedCase) : Bool :=
  let keys := fun s => (canonFeedsWith mu s).map Specification.readKey
  let ok := fun s => isWellFormedDeep s && s.givensNamedOnce
  [c.reordered, c.moved, c.rewritten].any fun o => o.any fun t =>
    ok c.spec && ok t && c.spec.isWritingOf t && keys c.spec != keys t

/-- The canonical order mutants that keep every writing's keys, so that
`canonFeeds_writing` holds of them: each breaks another requirement, and is
caught by it (`canonCaseCatches`, `canonRuleCatches`). Two are proved to keep
them, on reads apart: no collapse (`canonOrder_feeds_writing`), and collapse
after the order, not ordered again (`canonOrder_collapse_feeds_writing`); a
collapse missing, or not followed by the order again, shows only between a
read and the read with a condition repeated, which is not a writing of it
(`Specification.WritingOf` counts a condition written twice twice). Two are
only checked: the candidates and the order of the key's criteria change which
feeds a read has, not whether two writings share them (a product,
`load-swapped-givens`; a statement, or the dependent cut,
`tagged-documents-typed`). -/
def keepsWritings : List String := [
  "canonical: no preference for the matches joined to what is placed",
  "canonical: structure before the conditions naming a match",
  "canonical: no collapse, a condition written twice kept twice",
  "canonical: collapse after the order, not ordered again"]

/-- Wrong checks of `Specification.isWritingOf`, each caught when it says
otherwise than `isWritingOf` of a feed case and one of its other writings. -/
def writingMutants : List (String × (Specification → Specification → Bool)) := [
  ("not spread: one normal form", fun s t => specKey s.normalize == specKey t.normalize),
  ("spread, sorted, not renamed", fun s t => specKey (spreadSpec s).sorted == specKey (spreadSpec t).sorted),
  ("every other writing is one", fun _ _ => true),
  ("not renamed apart", fun s t => specKey (spreadSpec s).normalize == specKey (spreadSpec t).normalize)]

def writingCaseCatches (mu : Specification → Specification → Bool) (c : FeedCase) : Bool :=
  [c.reordered, c.moved, c.rewritten].any fun o => o.any fun t => mu c.spec t != c.spec.isWritingOf t

/-- Rule sides (jinaga-spec#165 T13, T15): each maps a rule's share
specification to its feeds, before `establish`. `Rule.feeds` is the first
caught by none; the others are the plausible wrong ones. -/
def ruleSideMutants : List (String × (Specification → List Specification)) := [
  ("rule side: drop every feed of a rule with a product (per rule, as isFeedable dropped a writing)", fun r =>
    let d := r.feedForm.feeds; if d.all isJoined then d else []),
  ("rule side: not placed onto the givens", fun r => r.collapsed.feeds.filter isJoined),
  ("rule side: no collapse", fun r => (dependentFeeds (withDistinctLabels r.placeGivens)).filter isJoined),
  ("rule side: cut the collapsed normal form, which need not be a writing", fun r =>
    r.placeGivens.normalize.collapsed.feeds.filter isJoined),
  ("rule side: cut as written, per feed", fun r => r.feedForm.writtenFeeds.filter isJoined),
  ("rule side: no joinedness filter", fun r => r.feedForm.feeds)]

/-- A rule side caught on the read `s` and the rule that shares it, its share
`r`: the statement of `Rule.shares_read` fails (a canonical feed of the read
that must be shared, `readFeeds`, that no established feed shares), or that
of `Rule.established_spec` (an established feed that is not one of the
rule's feeds, `ruleOK`). Unless told otherwise, the read's feeds are the
joined feeds of its feed form, and the rule's those of its share's. -/
def ruleSideCatches (mu : Specification → List Specification) (s r : Specification)
    (readFeeds : Specification → List Specification := fun s => s.feedForm.feeds.filter isJoined)
    (ruleOK : Specification → Specification → Bool := fun r e => (r.feedForm.feeds.filter isJoined).any (·.beq e)) : Bool :=
  let est := establish (mu r)
  ((readFeeds s).any fun f => f.canonical && !sharesIn est f) || est.any (!ruleOK r ·)

/-- The joined feeds of a cut of the feed form, and joinedness of the rule's:
the rule side of the dependent and own-paths cuts. -/
def joinedOf (cut : Specification → List Specification) (s : Specification) : List Specification :=
  (cut (withDistinctLabels s.feedForm)).filter isJoined

/-- The product-free, bridged feed vectors whose other writing gets
`placedFeeds` of other keys: option B's dependent cut reads which end a path
condition is written on (`documents-of-one-author`, `docs/findings.md`). -/
def placedMisses : List String := ["documents-of-one-author"]

/-- The product-free, bridged feed vectors on which `placedFeeds` cuts a
product: team alerts, whose dependent cut has a product placed or not
(jinaga-spec#165 T14, example 2). -/
def placedProducts : List String := ["own-paths-team-alerts"]

/-- `lake exe check-feeds mutants`: each mutant of `buildFeeds` and of the
walk is caught by some feed vector, and each mutant family with no rule
changed is `buildFeeds`, or the walk. -/
def mutantsOnCases : IO UInt32 := do
  let cases := feedCases.map fun c => { c with spec := withDistinctLabels c.spec }
  for c in cases do
    unless sameSet ((buildFeeds c.spec).map (·.matchList)) ((buildFeedsWith {} c.spec).map (·.matchList)) do
      throw <| IO.userError s!"buildFeeds differs from the mutant family on {c.name}"
  let feed ← reportMutants "feed" <| mutants.map fun (label, mu) => (label, (cases.filter (caseCatches mu)).map (·.name))
  for c in cases do
    unless walkWith {} c.spec == walk .written c.spec do
      throw <| IO.userError s!"the walk differs from the walk mutant family on {c.name}"
  let walk ← reportMutants "walk" <| walkMutants.map fun (label, mu) => (label, (cases.filter (walkCaseCatches mu)).map (·.name))
  for c in cases do
    unless (dependentWith {} c.spec).map (·.matchList) == (dependentFeeds c.spec).map (·.matchList) do
      throw <| IO.userError s!"dependentFeeds differs from the dependent mutant family on {c.name}"
    if depCaseCatches {} c then
      throw <| IO.userError s!"a statement fails of dependentFeeds on {c.name}"
  for (name, bound) in positionalMisses do
    let some c := cases.find? (·.name == name) | throw <| IO.userError s!"no feed case {name}"
    let env : Env := fun n => (bound.lookup n).orElse fun _ => c.env n
    unless positionalHolds c.spec c.graph env (buildFeeds c.spec) do
      throw <| IO.userError s!"feeds_defer fails of buildFeeds on {c.name}"
    if positionalHolds c.spec c.graph env (dependentFeeds c.spec) then
      throw <| IO.userError s!"the positional deferral now holds of dependentFeeds on {c.name}"
    if bound.isEmpty == isHostedDeep c.spec then
      throw <| IO.userError s!"{c.name}: the positional deferral fails of a hosted read only with a label bound but the givens"
  for c in cases.filter (·.name == "dependent-positional-deferral-hosted") do
    unless isHostedDeep c.spec && !isForked c.spec && positionalHolds c.spec c.graph c.env (dependentFeeds c.spec) do
      throw <| IO.userError s!"{c.name} is not a hosted read outside the tiers on which the positional deferral holds"
  -- The dependency form of deferral holds of the dependent cut and not of the own-paths cut, which
  -- meets it only where the feed binds `m` (`ownFeeds_defer`, jinaga-spec#165 T17).
  for c in cases.filter (·.name == "own-defer-through-a-sibling-condition") do
    unless !isHostedDeep c.spec && dependencyHolds false c.spec c.graph c.env (dependentFeeds c.spec) &&
        !dependencyHolds false c.spec c.graph c.env (ownFeeds c.spec) &&
        dependencyHolds true c.spec c.graph c.env (ownFeeds c.spec) do
      throw <| IO.userError s!"{c.name} no longer separates the dependency form of deferral for the own-paths cut"
  -- The own-paths cut sends the facts of a match for an excluded match it needs only through a
  -- negative condition, on a hosted read too; the dependent cut withholds them. Every form of
  -- deferral holds of both cuts here, the own cut's vacuously: no tuple of {d, x} binds the folder
  -- (jinaga-spec#165 T17, from the review).
  for c in cases.filter (·.name == "own-defer-hosted-deleted-folder") do
    let D := fun fs => deliver fs c.graph c.env
    unless isHostedDeep c.spec && (evalMatches c.graph c.env c.spec.matchList).isEmpty &&
        !(D (dependentFeeds c.spec)).contains 3 && !(D (dependentFeeds c.spec)).contains 4 &&
        (D (ownFeeds c.spec)).contains 3 && (D (ownFeeds c.spec)).contains 4 &&
        dependencyHolds false c.spec c.graph c.env (dependentFeeds c.spec) &&
        dependencyHolds false c.spec c.graph c.env (ownFeeds c.spec) &&
        positionalHolds c.spec c.graph c.env (ownFeeds c.spec) do
      throw <| IO.userError s!"{c.name} no longer shows the own-paths cut sending a document of a deleted folder"
  -- Closure (a) of the page: the mutant fails only on a drop-one replica.
  for c in cases.filter (·.name == "dependent-page-enclosing") do
    let D := fun (fs : List Specification) => fs.flatMap fun f => (f.tuples c.graph c.env).flatten
    let pageOn := fun fs extra => pageHolds fs c.spec c.graph c.env (D fs) extra
    let direct := dependentWith { keepsNeededInUnit := false, keepsEnclosing := false } c.spec
    unless isContextChain c.spec && pageOn (dependentFeeds c.spec) [6] && pageOn (writtenFeeds c.spec) [6] &&
        pageOn direct [] && !pageOn direct [6] && (pageExtras c.spec c.graph c.env (D direct)).any (!pageOn direct ·) do
      throw <| IO.userError s!"{c.name} no longer separates the cut that keeps only the direct enclosing state on a drop-one replica"
  -- Theorem 5 gives a writing, not a feedable one: every dependent feed of this read is a feed some
  -- writing of it cuts as written, and the rule cut from its placed form establishes each joined one.
  for c in cases.filter (·.name == "dependent-unestablished-writing") do
    let R : Rule := { share := c.spec, user := none }
    unless (dependentFeeds c.spec).all (fun f => (writtenKeys c.spec).contains f.feedKey) &&
        c.spec.feedForm.feeds.all (fun f => !isJoined f || R.shares f) do
      throw <| IO.userError s!"{c.name}: theorem 5 or the rule side no longer holds"
  -- The rule side, on every feed case: production's (`Rule.shares_read`), the rule written as
  -- the read, with its projections erased (`Rule.established_erase`) and with its unknowns
  -- renamed (checked, not proved); the dependent cut's and the own-paths cut's also in the
  -- read's other order (`Rule.sharesBy_read_reorders`, `Rule.ownShares_read_reorders`). In
  -- another order production's rule shares the read except on a pure product, where the match
  -- written first is the grant (`docs/tiers.md`, T18b).
  let joinedOK := fun (_ e : Specification) => isJoined e
  let mut orderMisses : List String := []
  for c in cases do
    let gs := c.spec.given.map (·.name)
    let renamed := fun (s : Specification) => s.relabel fun x => if gs.contains x then x else x ++ "_r"
    for r in [c.spec, renamed c.spec, c.spec.erase] do
      if ruleSideCatches (fun r => ({ share := r, user := none } : Rule).feeds) c.spec r then
        throw <| IO.userError s!"the rule side fails its statement on {c.name}"
    let others := c.reordered.toList.flatMap fun t => [t, renamed t]
    if others.any (ruleSideCatches (fun r => ({ share := r, user := none } : Rule).feeds) c.spec) then
      orderMisses := orderMisses ++ [c.name]
    for r in [c.spec, renamed c.spec, c.spec.erase] ++ others do
      if ruleSideCatches (fun r => ({ share := r, user := none } : Rule).feedsBy .dependent) c.spec r
          (joinedOf dependentFeeds) joinedOK then
        throw <| IO.userError s!"the dependent cut's rule side fails its statement on {c.name}"
      if ruleSideCatches (fun r => ({ share := r, user := none } : Rule).feedsBy .own) c.spec r
          (joinedOf ownFeeds) joinedOK then
        throw <| IO.userError s!"the own-paths rule side fails its statement on {c.name}"
  unless orderMisses.isEmpty do
    throw <| IO.userError s!"production's rule in the read's other order misses {orderMisses}"
  -- The pure product, written in each order: each is a reordering of the other, both are bound
  -- (every feed joined, through the organization both name), and neither's rule shares the
  -- other's read under cut G; the dependent cut's rule does. So order is false of cut G even
  -- when no grant product is served (`docs/tiers.md`, T18b).
  let some mf := cases.find? (·.name == "grant-pure-product-membership-first") | throw <| IO.userError "no pure product"
  let some df := cases.find? (·.name == "grant-pure-product-document-first") | throw <| IO.userError "no pure product"
  let prodRule := fun (r : Specification) => ({ share := r, user := none } : Rule).feeds
  let depRule := fun (r : Specification) => ({ share := r, user := none } : Rule).feedsBy .dependent
  unless mf.spec.placeGivens.erase.collapsed.isReorderOf df.spec.placeGivens.erase.collapsed &&
      mf.spec.isBindable && df.spec.isBindable &&
      ruleSideCatches prodRule mf.spec df.spec && ruleSideCatches prodRule df.spec mf.spec &&
      !ruleSideCatches depRule mf.spec df.spec (joinedOf dependentFeeds) joinedOK &&
      !ruleSideCatches depRule df.spec mf.spec (joinedOf dependentFeeds) joinedOK do
    throw <| IO.userError "the pure product's two writings no longer separate production's rule side from the dependent cut's"
  -- Theorem 5 is proved of the dependent cut (`dependentFeeds_written`), not of cut G: checked
  -- here, on every feed case each feed production asks for is one some writing of its feed form
  -- cuts as written.
  let unwritten := (cases.filter fun c =>
    let k := writtenKeys c.spec.withholdForm
    c.spec.feedForm.feeds.any fun f => !k.contains f.feedKey).map (·.name)
  unless unwritten.isEmpty do
    throw <| IO.userError s!"a feed of production is cut as written by no writing of {unwritten}"
  -- A read the written cut admitted and the dependent cut refuses, for a product only the dependent
  -- cut makes (jinaga-spec#165 T13): no rule establishes it, and `Proof.bound` refuses it (T15b);
  -- and a reordering of the written forms that is not one of the collapsed forms.
  let cx : Proof := { spec := productOnlyWhenCut, givens := [0, 1] }
  unless !cx.bound && productOnlyWhenCut.feedForm.feeds.any (!isJoined ·) &&
      !(policyOf productOnlyWhenCut).shares cx do
    throw <| IO.userError "productOnlyWhenCut no longer has a product feed, or is bound or shared"
  let sib : Proof := { spec := siblingConditionsShareName, givens := [0] }
  unless siblingConditionsShareName.isReorderOf siblingConditionsSwapped &&
      !siblingConditionsShareName.collapsed.isReorderOf siblingConditionsSwapped.collapsed &&
      (policyOf siblingConditionsSwapped).shares sib do
    throw <| IO.userError "siblingConditionsSwapped no longer reorders the read only as written, or is refused"
  -- The established cases whose read is the rule's share: two have a product in the placed cut.
  let sameRule := establishedCases.filter fun c => c.read.any (·.beq c.rule.share)
  for c in sameRule do
    if ruleSideCatches (fun r => ({ share := r, user := none } : Rule).feeds) c.rule.share c.rule.share then
      throw <| IO.userError s!"the rule side fails its statement on {c.name}"
  let ruleSide ← reportMutants "rule side" <| ruleSideMutants.map fun (label, mu) =>
    (label, (cases.filter fun c => ruleSideCatches mu c.spec c.spec).map (·.name) ++
      (sameRule.filter fun c => ruleSideCatches mu c.rule.share c.rule.share).map (·.name))
  for c in cases do
    unless isHostedDeep c.spec == isHostedDeep (withDistinctLabels c.spec) do
      throw <| IO.userError s!"renaming changes whether {c.name} is hosted"
  let dep ← reportMutants "dependent" <| depMutants.map fun (label, mu) =>
    (label, (cases.filter (depCaseCatches mu)).map (·.name))
  -- Cut G (T18b): the family with only `grant` set makes `Specification.grantFeeds`, and each
  -- wrong form fails a statement G is screened for: T18's filters break convergence on
  -- `grant-reinstated-membership`, and dropping `hostsOf` breaks the page on `grant-kept-match`.
  for c in cases do
    unless (grantWith {} c.spec).map describeSpecification == c.spec.grantFeeds.map describeSpecification do
      throw <| IO.userError s!"grantFeeds differs from the grant mutant family on {c.name}"
  let grant ← reportMutants "grant" <| grantMutants.map fun (label, mu) =>
    (label, (cases.filter fun c => !(grantCaseFails mu c).isEmpty).map (·.name))
  for (label, mu, name, stmt) in [("filters", ({ grantFilters := true } : DepMutant), "grant-reinstated-membership", "monotone"),
      ("hostsOf", { grantHosts := false }, "grant-kept-match", "page")] do
    for c in cases.filter (·.name == name) do
      unless (grantCaseFails mu c).contains stmt do
        throw <| IO.userError s!"the grant mutant without {label} no longer fails {stmt} on {name}"
  -- Monotone cover is what rules out a cut whose excluding feeds guard each other (T18): cut B'
  -- keeps every partner with its states, and on `withhold-closed-group-item` a replica that held
  -- the group and the item before the closure and the removal is sent neither.
  for c in cases.filter (·.name == "withhold-closed-group-item") do
    unless (depCaseFails { keepsPartners := true } c).contains "monotone" &&
        monotoneHolds c.spec c.graph c.env (fun G => (c.spec.feedForm.feeds).flatMap fun f => (f.tuples G c.env).flatten) do
      throw <| IO.userError "monotone cover no longer separates production from cut B' on withhold-closed-group-item"
  -- The own-paths cut (jinaga-spec#165 T16), a candidate: the family with only `own` set makes
  -- `ownFeeds`; of the statements not proved of it (`ownUnproved`), all hold but theorem 5, which
  -- fails exactly on `ownUnwritten`.
  for c in cases do
    unless (dependentWith { own := true } c.spec).map (·.matchList) == (ownFeeds c.spec).map (·.matchList) do
      throw <| IO.userError s!"ownFeeds differs from the own-paths mutant family on {c.name}"
    let fails := depCaseFails { own := true } c ownUnproved.contains
    unless fails == (if ownUnwritten.contains c.name then ["written"] else []) do
      throw <| IO.userError s!"ownFeeds fails {fails} on {c.name}"
  let own ← reportMutants "own paths" <| ownMutants.map fun (label, mu) =>
    (label, (cases.filter (ownCaseCatches mu)).map (·.name))
  for c in cases do
    unless (placedWith {} c.spec).map (·.matchList) == (placedFeeds c.spec).map (·.matchList) do
      throw <| IO.userError s!"placedFeeds differs from the placement mutant family on {c.name}"
    if isProductFree c.spec && isBridged c.spec then
      let fails := depCaseCatches {} { c with spec := c.spec.place } || placeCaseCatches {} c
      if fails && !placedMisses.contains c.name then
        throw <| IO.userError s!"a statement fails of placedFeeds on {c.name}"
      if !fails && placedMisses.contains c.name then
        throw <| IO.userError s!"placedFeeds now agrees on {c.name}: drop it from placedMisses"
      -- What option B's checks are for (`ProductFree.lean`): no feed is a product.
      if (placedFeeds c.spec).any (fun f => !isLinked (level f.matchList)) && !placedProducts.contains c.name then
        throw <| IO.userError s!"a feed of placedFeeds is a product on {c.name}"
  let placed ← reportMutants "placement" <| placeMutants.map fun (label, pm) =>
    (label, (cases.filter fun c => !placedMisses.contains c.name && placeCaseCatches pm c).map (·.name))
  -- T14: placement onto the givens keeps the results, and is the lift family's. That it keeps
  -- every descendant well formed is proved (`wellFormed_placeGivens_descendants`, T15a).
  let placedCases := establishedCases.filter (·.placed)
  for c in cases do
    unless c.spec.placeGivens.read c.graph c.env == c.spec.read c.graph c.env do
      throw <| IO.userError s!"placeGivens changes the results of {c.name}"
  -- On a graph that holds a fact twice, placement repeats the rows: the same set, not the same list.
  -- No history builds that graph: the save that names the fact twice stores it once.
  let (s, g, stored, env) := doubledGiven
  unless s.read g env == [[some 2]] && s.place.read g env == [[some 2]] &&
      s.placeGivens.read g env == [[some 2], [some 2]] do
    throw <| IO.userError s!"the doubled-given graph no longer shows placeGivens repeating rows: {s.placeGivens.read g env}"
  unless stored.map (·.id) == [1] do
    throw <| IO.userError s!"a save that names a fact twice stored {stored.length} facts, not one"
  -- Placement keeps distinct labels only when the givens are named once.
  let t := givenNamedTwice
  unless isWellFormedDeep t && isDistinctLabelsDeep t && !t.givensNamedOnce && !isDistinctLabelsDeep t.placeGivens do
    throw <| IO.userError s!"a given named twice no longer shows placement declaring a label twice"
  for s in cases.map (·.spec) ++ placedCases.filterMap (·.read) do
    unless (liftWith (fun t => givenHost t.given t.matchList) s.place).beq s.placeGivens do
      throw <| IO.userError s!"placeGivens differs from the lift mutant family on {describeSpecification s}"
  for c in placedCases do
    for s in c.read.toList do
      unless admitsPlacedBy Specification.placeGivens s == (policyOf s).shares { spec := s, givens := List.range s.given.length } do
        throw <| IO.userError s!"Policy.shares differs from the placement mutant family on {c.name}"
  -- A mutant is caught by a read it changes, a decision it changes, or failing that the placed
  -- form an established vector records (`placedRead`): since jinaga-spec#165 T18b no feed of a
  -- read with two conditioned gates is joined, so one gate for both refuses what placement
  -- onto each given refuses, and only the placed form tells them apart.
  let givens ← reportMutants "placement onto the givens" <| givensMutants.map fun (label, mu) =>
    let decided := (cases.filter fun c => (mu c.spec).read c.graph c.env != c.spec.read c.graph c.env).map (·.name) ++
      (placedCases.filter fun c => c.read.any fun s => admitsPlacedBy mu s != admitsPlacedBy Specification.placeGivens s).map (·.name)
    (label, if decided.isEmpty then
      (placedCases.filter fun c => c.read.any fun s => !(mu s).beq s.placeGivens).map (fun c => c.name ++ " (placed form)")
    else decided)
  for c in cases do
    unless (canonFeedsWith {} c.spec).map (·.matchList) == (canonFeeds c.spec).map (·.matchList) do
      throw <| IO.userError s!"canonFeeds differs from the canonical order mutant family on {c.name}"
    if canonCaseCatches {} c then throw <| IO.userError s!"a statement fails of canonFeeds on {c.name}"
    if canonWritingCatches {} c then throw <| IO.userError s!"canonFeeds_writing fails on {c.name}"
  for c in establishedCases do
    if canonRuleCatches {} c then throw <| IO.userError s!"a statement fails of canonFeeds on the rule of {c.name}"
  let canon ← reportMutants "canonical order" <| canonMutants.map fun (label, mu) =>
    (label, (cases.filter (canonCaseCatches mu)).map (·.name) ++
      (establishedCases.filter (canonRuleCatches mu)).map (·.name))
  for (label, mu) in canonMutants do
    if keepsWritings.contains label && cases.any (canonWritingCatches mu) then
      throw <| IO.userError s!"canonFeeds_writing now catches \"{label}\": drop it from keepsWritings"
  let canonWriting ← reportMutants "canonical order, by canonFeeds_writing" <|
    (canonMutants.filter fun (label, _) => !keepsWritings.contains label).map fun (label, mu) =>
      (label, (cases.filter (canonWritingCatches mu)).map (·.name))
  let writing ← reportMutants "writing check" <| writingMutants.map fun (label, mu) =>
    (label, (feedCases.filter (writingCaseCatches mu)).map (·.name))
  return max (max (max (max (max (max (max (max (max (max feed walk) dep) own) placed) givens) canon) canonWriting) writing) ruleSide) grant

/-- Normal forms that are not canonical (jinaga-spec#104), each caught when a
rule and the rule written again (`writtenTwice`) get different ones. -/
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


/-! ## Withholding (jinaga-spec#165 T18)

`Withholds` (`Withhold.lean`): each feed delivers, from any part of the graph
that keeps what the read's placed form reaches, what it delivers from the
whole graph. It is checked on two parts, what the read reaches alone and that
with the odd facts besides, on every feed vector, of each cut applied to the
read as written. `withholdChecks` is checked of each cut applied to the
placed form, the form production cuts. The cuts that over-deliver are its
mutants. -/

/-- What `s` reaches on `g`: what its placed form reaches, the reach
`Withholds` takes. -/
def reachedOn (s : Specification) (g : Graph) (env : Env) : List FactId := s.withholdForm.reached g env

/-- `Withholds` fails of the feeds `Fs` of `s` on `g`, at one of the two parts. -/
def withholdFails (s : Specification) (Fs : List Specification) (g : Graph) (env : Env) : Bool :=
  let r := reachedOn s g env
  !withholdsOn Fs g env r.contains || !withholdsOn Fs g env (fun φ => r.contains φ || φ % 2 == 1)

/-- The cuts whose withholding is checked. -/
def withholdCuts : List (String × (Specification → List Specification)) :=
  [("buildFeeds", buildFeeds), ("dependentFeeds", dependentFeeds), ("ownFeeds", ownFeeds)]

/-- The cuts that send what the read does not reach, each caught by a named
vector: the own-paths cut and its mutants, and the feed and dependent mutants
that send an excluded entity's details. -/
def withholdMutants : List (String × (Specification → List Specification)) :=
  [("own: the own-paths cut", ownFeeds)] ++
  (mutants.filter (·.1 ∈ ["an excluding feed goes on with the rest of the level", "no filters",
    "a child specification's feeds drop the parent's filters", "an excluding feed goes on to child specifications"])).map
    (fun (l, mu) => (l, buildFeedsWith mu)) ++
  (depMutants.filter (·.1 ∈ ["dependent: a needed match without the states of its conditions",
    "dependent: cut at the context and the unit's whole level, unfiltered (#156, option 3)"])).map
    (fun (l, mu) => (l, dependentWith mu)) ++
  ownMutants.map (fun (l, mu) => (l, dependentWith mu))

/-- The vectors on which each cut, applied to the read as written, sends a
fact the placed form does not reach. A condition written on a later match
than the one it names is placed before the cut in production; as written,
every cut sends the later match (`withhold-condition-on-the-later-match`,
`dependent-positional-deferral`). A condition naming only the given is moved
onto a gate in production, and the gate is named in the later matches
(jinaga-spec#165, T18); as written, every cut sends the folders of a frozen
group (`withhold-frozen-group`, `own-defer-through-a-sibling-condition`), and
the dependent and own cuts the items of a closed one
(`withhold-closed-group-item`). Cut as written, an excluding feed holds
the matches before its unit, so the written cut also sends a match beside an
excluded one, which the read reaches through no row
(`withhold-product-revoked-membership`, `nested-level-reordered`). -/
def cutSends : List (String × List String) :=
  [("buildFeeds", ["dependent-positional-deferral", "withhold-condition-on-the-later-match",
     "withhold-product-revoked-membership", "nested-level-reordered", "withhold-frozen-group",
     "own-defer-through-a-sibling-condition"]),
   ("dependentFeeds", ["dependent-positional-deferral", "withhold-condition-on-the-later-match", "withhold-frozen-group",
     "own-defer-through-a-sibling-condition", "withhold-closed-group-item", "grant-catalog"]),
   ("ownFeeds", ["dependent-positional-deferral", "own-defer-hosted-deleted-folder", "withhold-condition-on-the-later-match",
     "withhold-frozen-group", "own-defer-through-a-sibling-condition", "withhold-closed-group-item", "grant-catalog"])]

/-- `Specification.grantCtx` without gate chains: a mutant (`check-feeds`,
feed endpoint). -/
def gateOnlyCtx (s : Specification) : GrantCtx :=
  let gs := s.given.map (·.name)
  { givens := gs
    gates := s.matchList.filterMap fun m => match m.paths.conditions with
      | [.path pc] => if pc.rolesLeft.isEmpty && pc.rolesRight.isEmpty && gs.contains pc.labelRight
          then some (m.unknown.name, pc.labelRight) else none
      | _ => none }

/-- `Specification.feeds`, with the grant context `ctx`. -/
def feedsWithCtx (ctx : Specification → GrantCtx) (s : Specification) : List Specification :=
  let t := withDistinctLabels s
  buildFeedsBy (.grant (ctx t)) t

/-- `Specification.isFeedBindable`, its feeds cut with the grant context `ctx`. -/
def feedBindableWith (ctx : Specification → GrantCtx) (s : Specification) : Bool :=
  isWellFormedDeep s && isConnectedEach s.placeGivens && isRootedDeep s &&
    (feedsWithCtx ctx s.feedForm).all isJoined && s.givensNamedOnce &&
    (withDistinctLabels s.feedForm).isGrantsBefore && (withDistinctLabels s.feedForm).isGrantsOutside

/-- `Specification.isBindable`, its feeds cut with the grant context `ctx`. -/
def bindableWith (ctx : Specification → GrantCtx) (s : Specification) : Bool :=
  feedBindableWith ctx s && (feedsWithCtx ctx s.feedForm).all (feedBindableWith ctx)

/-- The vectors on which each cut, applied to the placed form, fails
`withholdChecks`, a sufficient check. The dependent cut, production's, fails
it on none. -/
def formFailsCheck : List (String × List String) :=
  [("buildFeeds", ["dependent-positional-deferral", "dependent-positional-deferral-bound",
     "dependent-positional-deferral-hosted", "withhold-product-revoked-membership", "dependent-unestablished-writing", "nested-level-reordered",
     "child-level-reordered", "tagged-documents-tag-first", "deleted-and-archived-documents",
     "repeated-condition-counted-twice", "bridged-product-through-a-positive-condition", "own-paths-team-alerts",
     "withhold-product-deleted-document", "withhold-frozen-group", "withhold-closed-group-item", "grant-sprint-board",
     "grant-catalog", "grant-pure-product-membership-first", "grant-pure-product-document-first", "grant-reinstated-membership",
     "grant-kept-match", "grant-through-a-child-gate", "grant-revoked-exemption"]),
   ("dependentFeeds", []),
   ("ownFeeds", ["own-defer-through-a-sibling-condition", "own-defer-hosted-deleted-folder", "documents-unless-linked",
     "own-paths-team-alerts"])]

def withholdOnCases (cases : List FeedCase) : IO UInt32 := do
  for c in cases do
    let form := c.spec.withholdForm
    for (label, cut) in withholdCuts do
      -- Applied to the read as written, on the case's graph.
      if withholdFails c.spec (cut c.spec) c.graph c.env != ((cutSends.lookup label).getD []).contains c.name then
        throw <| IO.userError s!"{label} withholds on {c.name} other than the vectors say"
      -- Applied to the placed form: the sufficient check of `withholds_of_checks`, on every graph.
      let passes := withholdChecks form (cut form)
      if passes == ((formFailsCheck.lookup label).getD []).contains c.name then
        throw <| IO.userError s!"{label} of the placed form of {c.name} {if passes then "passes" else "fails"} withholdChecks, unlike the vectors"
      if passes && withholdFails c.spec (cut form) c.graph c.env then
        throw <| IO.userError s!"{label} of the placed form of {c.name} passes withholdChecks and sends a detail"
  let find := fun (name : String) => do
    let some c := cases.find? (·.name == name) | throw <| IO.userError s!"no feed case {name}"
    pure c
  let reach := fun (name : String) (yes no : List FactId) => do
    let c ← find name
    let r := reachedOn c.spec c.graph c.env
    unless yes.all r.contains && !no.any r.contains do
      throw <| IO.userError s!"{name}: the read reaches {r}, not {yes} without {no}"
  -- What each cut, applied to the read as written, sends on the case's graph.
  let sends := fun (name label : String) (ids : List FactId) => do
    let c ← find name
    let some cut := withholdCuts.lookup label | throw <| IO.userError s!"no cut {label}"
    let d := (deliver (cut c.spec) c.graph c.env).eraseDups.mergeSort (· ≤ ·)
    unless d == ids do throw <| IO.userError s!"{name}: {label} sends {d}, not {ids}"
  -- The excluded root and its trigger are reached, the details below them not (edge 4).
  reach "own-defer-hosted-deleted-folder" [0, 1, 2] [3, 4]
  -- A positive condition joins its level: a project with no membership is not reached (edge 2).
  reach "withhold-project-without-membership" [0, 1, 4, 5, 6] [2, 3]
  -- A child's contexts hold the enclosing level whole, guarded (edge 3).
  reach "withhold-child-names-no-parent-match" [0, 1, 2] [3]
  -- A row holds the level whole, guarded: a document beside a revoked membership is not reached.
  reach "withhold-product-revoked-membership" [0, 1, 2, 3, 4] [5]
  -- Of the placed form, a condition excludes the match it names, wherever it is written.
  reach "withhold-condition-on-the-later-match" [0, 1, 2] [3]
  -- Two gaps, open: each cut sends the comment of a document deleted again, whose first deletion
  -- is restored (`Passes` is one level deep), and the dependent cut sends the hold of a
  -- cancelled order, which a purge on the cancellation removes (T19).
  for label in ["buildFeeds", "dependentFeeds", "ownFeeds"] do
    sends "withhold-deleted-again" label [1, 2, 3, 4, 5]
  sends "withhold-purge-sibling-condition" "buildFeeds" [1, 2]
  sends "withhold-purge-sibling-condition" "dependentFeeds" [1, 2, 3]
  -- What production (cut G of the placed form) sends, of a read with no results.
  let prod := fun (name : String) (ids : List FactId) => do
    let c ← find name
    let d := (deliver c.spec.feedForm.feeds c.graph c.env).eraseDups.mergeSort (· ≤ ·)
    unless c.spec.read c.graph c.env == [] && d == ids do
      throw <| IO.userError s!"{name}: production sends {d}, not {ids}, or the read has results"
  -- The known leaks: production sends the facts of a partner excluded by a row whose own
  -- negative condition's witness context no guard of the row covers. Each read is refused: the
  -- first writes a grant after its host (`isGrantsBefore`), the second writes it as a positive
  -- condition on the host (`isGrantsOutside`).
  prod "withhold-product-deleted-document" [2, 3, 4, 5, 6]
  prod "withhold-revoked-grant-on-the-match" [2, 3, 5]
  for c in cases.filter (withholdLeaks.contains ·.name) do
    unless !c.spec.isBindable && (!c.spec.withholdForm.isGrantsBefore || !c.spec.withholdForm.isGrantsOutside) do
      throw <| IO.userError s!"{c.name}: a known leak is bound, or passes both grant refusals"
  -- With the gate named in the later matches, a condition on the given guards them: production
  -- sends the frozen or closed group and its freeze or closure, and no folder, document or item.
  prod "withhold-frozen-group" [0, 2]
  prod "withhold-closed-group-item" [0, 1]
  -- Cut G (T18b): a grant travels with what it grants, applied down the chain. P from the check
  -- (`withholdsP_of_checks`): production passes `withholdPChecks` on every case that passes
  -- `isGrantsBefore`. Convergence and the page are proved (`Specification.feeds_monotone`,
  -- `grantFeeds_local`), so they are not screened here (jinaga-spec#106).
  let pFails := (cases.filter fun c => c.spec.withholdForm.isGrantsBefore &&
    !withholdPChecks c.spec.withholdForm c.spec.feedForm.feeds).map (·.name)
  unless pFails.isEmpty do
    throw <| IO.userError s!"production fails withholdPChecks on {pFails}"
  -- T18c: a guard of a context below a grant has its witness evaluated in a plain context of
  -- what the read permits, which holds the grant (`Specification.permittedContextsBy`). The
  -- over-broad extension backs every restoring feed without a context: it passes the exemption's
  -- restoring feed of `grant-revoked-exemption` filtered by a comment the read does not read,
  -- whose delivery changes when the comment is purged.
  let backAllRestoring := fun (t : Specification) (Fs : List Specification) =>
    let rn := (t.grantLevels.flatMap restorationLevels).flatMap declaredMatches
    withholdPChecks t (Fs.filter fun f => !f.matchList.any (rn.contains ·.unknown.name)) &&
      Fs.all fun f => feedOK (t.given.map (·.name)) f.matchList
  let c ← find "grant-revoked-exemption"
  let t := c.spec.withholdForm
  let comment := fun (m : Match) => match m with
    | .mk u cs => if u.type == "Document" then
        Match.mk u (cs ++ [notExists [unknown "c9" "Comment" [path [role "document" "Document"] u.name]]]) else m
  let byComment := c.spec.feedForm.feeds.map fun f =>
    if f.matchList.any (·.unknown.type == "Exemption") then { f with matchList := f.matchList.map comment } else f
  unless withholdPChecks t c.spec.feedForm.feeds && backAllRestoring t c.spec.feedForm.feeds && backAllRestoring t byComment &&
      !withholdPChecks t byComment && !withholdsPOn t byComment c.graph c.env (fun _ => false) do
    throw <| IO.userError "grant-revoked-exemption: the check does not back the exemption's restoring feed, or the mutant that backs every restoring feed survives"
  -- On `grant-kept-match` without the revocation and the deletion, the hiding's feed sends the
  -- live membership (3), which what the comment needs binds.
  for c in cases.filter (·.name == "grant-kept-match") do
    let g := c.graph.filter fun f => f.id != 4 && f.id != 6
    unless withholdsPOn c.spec.withholdForm c.spec.feedForm.feeds g c.env (fun _ => false) &&
        (deliver c.spec.feedForm.feeds g c.env).contains 3 do
      throw <| IO.userError "grant-kept-match: production does not send the live membership as permitted"
  -- Where cut G differs from the dependent cut: only where a host has a grant.
  let dep := fun (c : FeedCase) => dependentFeeds c.spec.withholdForm
  let gChanged := (cases.filter fun c =>
    c.spec.feedForm.feeds.map describeSpecification != (dep c).map describeSpecification).map (·.name)
  unless gChanged == ["grant-through-a-child-gate", "grant-revoked-exemption", "grant-sprint-board", "grant-catalog", "grant-pure-product-membership-first", "grant-pure-product-document-first",
      "grant-reinstated-membership", "grant-kept-match", "dependent-unestablished-writing"] do
    throw <| IO.userError s!"cut G changes the feeds of {gChanged}"
  -- What the dependent cut sent, against production, where the dependent cut sent what the read
  -- does not permit.
  let gSends := fun (name : String) (depIds gIds : List FactId) => do
    let c ← find name
    let srt := fun (l : List FactId) => l.eraseDups.mergeSort (· ≤ ·)
    unless srt (deliver (dep c) c.graph c.env) == depIds && srt (deliver c.spec.feedForm.feeds c.graph c.env) == gIds &&
        !withholdsPOn c.spec.withholdForm (dep c) c.graph c.env (fun _ => false) do
      throw <| IO.userError s!"{name}: the dependent cut and production do not send {depIds} and {gIds}"
  gSends "grant-sprint-board" [1, 2, 3, 4] [1, 4]
  gSends "grant-catalog" [2, 3] []
  gSends "grant-pure-product-membership-first" [3, 4] []
  -- The reinstated membership: the dependent cut already withholds here; production sends the
  -- reinstatement too (5), the state its walk needs to see the grant restored.
  let c ← find "grant-reinstated-membership"
  unless (deliver (dep c) c.graph c.env).eraseDups.mergeSort (· ≤ ·) == [2, 3, 4, 6, 7] &&
      (deliver c.spec.feedForm.feeds c.graph c.env).eraseDups.mergeSort (· ≤ ·) == [2, 3, 4, 5, 6, 7] do
    throw <| IO.userError "grant-reinstated-membership: the dependent cut and production do not send [2, 3, 4, 6, 7] and [2, 3, 4, 5, 6, 7]"
  -- Random reads with grants: production passes `withholdPChecks` on every bound read
  -- (`Specification.isBindable`). This is the part of P that stays checked, not proved. Passing
  -- both grant refusals is not enough: what a host needs can have a grant written after it,
  -- which P permits only together and cut G does not carry; each such read measured has a
  -- product feed, and is refused for it.
  let mut gst : StdGen × Nat := (mkStdGen 23, 0)
  let mut gReads := 0
  for i in [0:120] do
    let (s0, g') := (if i % 3 == 0 then genFeedSpec else genGrantSpec).run gst
    gst := g'
    unless feedReady s0 && (declaredMatches s0.matchList).length ≤ 8 do continue
    unless s0.isBindable do continue
    gReads := gReads + 1
    unless withholdPChecks s0.withholdForm s0.feedForm.feeds do
      throw <| IO.userError s!"production fails withholdPChecks on a bound read:\n{describeSpecification s0}"
  IO.println s!"Cut G: production passes withholdPChecks on every feed case and {gReads} random bound reads; it differs from the dependent cut only where grants exist"
  -- A bound read's feeds all pass the feed endpoint's check (`Replicator.feed_of_bound`). Placing
  -- a feed's gate again leaves a gate bound to a gate, which `Specification.grantCtx` reads as a
  -- gate of the same given; the mutant that does not refuses the sprint board, whose complete
  -- feed it cuts as a product.
  let reads := cases.map (fun c => (c.name, c.spec)) ++ establishedCases.filterMap fun c => c.read.map (c.name, ·)
  unless reads.all (fun (_, s) => bindableWith Specification.grantCtx s == s.isBindable) do
    throw <| IO.userError "bindableWith no longer restates Specification.isBindable"
  if (← reportMutants "feed endpoint" [("grantCtx: a gate bound to a gate is not a gate",
      (reads.filter fun (_, s) => bindableWith gateOnlyCtx s != s.isBindable).map (·.1))]) != 0 then
    throw <| IO.userError "a feed endpoint mutant is not caught"
  unless withholdLeaks.all ((cases.map (·.name)).contains ·) do
    throw <| IO.userError "a known production leak names no feed case"
  -- A given excluded by its condition: through the gate, the gate's condition guards every
  -- match that names the given (edge 1); reduced, the gate names nothing, but it is in each row,
  -- so its condition guards the row (edge 2).
  for c in gateCases do
    let s := withDistinctLabels c.spec.gated
    unless withholdChecks s (dependentFeeds s) && withholdChecks s (buildFeeds s) do
      throw <| IO.userError s!"the feeds of {c.name} through its gate fail withholdChecks"
  for c in gateCases.filter (·.name == "given-condition") do
    let gated := withDistinctLabels c.spec.gated
    let reduced := withDistinctLabels (reduceGivenConditions (givenConditionsLabel c.spec) c.spec)
    let on := fun (s : Specification) => s.reached c.graph (s.bindGivens [0])
    unless (on gated).contains 0 && !(on gated).contains 1 && !(on reduced).contains 1 do
      throw <| IO.userError s!"{c.name}: the closed group's item is reached, through the gate or without it"
  reportMutants "withholding" <| withholdMutants.map fun (label, cut) =>
    (label, (cases.filter fun c => withholdFails c.spec (cut c.spec) c.graph c.env).map (·.name))

/-- The screen of `Withholds` on random specifications and graphs (`check-feeds withhold`),
not run by `scripts/verify.sh`: each cut applied to the read as written, on
each graph; and applied to the placed form, `withholdChecks`, and on each
graph where it fails. -/
def withholdScreen (seeds : Nat) (perSeed : Nat) : IO UInt32 := do
  let mut written : Std.HashMap String Nat := {}
  let mut placed : Std.HashMap String Nat := {}
  let mut checks : Std.HashMap String Nat := {}
  let mut total := 0
  let mut specs := 0
  for seed in [1:seeds + 1] do
    let mut gen : StdGen × Nat := (mkStdGen seed, 0)
    for i in [0:perSeed] do
      let ((s, gs), g') := (do
        let s ← if i % 2 == 0 then genFeedSpec else genChildSpec
        let mut out := []
        for k in [0:4] do
          let g ← if k % 2 == 0 then genFeedGraph s (6 + 3 * k) else genAcyclicGraph s (6 + 3 * k)
          let env ← genEnv s g
          -- Every other graph, a label besides the givens bound too.
          let env ← if k % 2 == 1 && !g.isEmpty then do
              let x ← pick (declaredMatches s.matchList)
              let φ ← pick g
              pure (env.bind x φ.id)
            else pure env
          out := out ++ [(g, env)]
        return (s, out)).run gen
      gen := g'
      unless feedReady s do continue
      specs := specs + 1
      let form := s.withholdForm
      for (label, cut) in withholdCuts do
        let passes := withholdChecks form (cut form)
        unless passes do
          checks := checks.insert label (checks.getD label 0 + 1)
          if label == "dependentFeeds" then IO.println s!"CHECK {label} seed {seed} #{i}: {describeSpecification s}"
        for (g, env) in gs do
          if withholdFails s (cut s) g env then
            written := written.insert label (written.getD label 0 + 1)
          -- A cut that passes the check withholds on every graph (`withholds_of_checks`).
          if !passes && withholdFails s (cut form) g env then
            placed := placed.insert label (placed.getD label 0 + 1)
            if label == "dependentFeeds" then IO.println s!"FAIL {label} seed {seed} #{i}: {describeSpecification s}"
      total := total + gs.length
  IO.println s!"{total} graphs; cuts of the read as written that send a detail: {written.toList}"
  IO.println s!"cuts of the placed form that send a detail: {placed.toList}"
  IO.println s!"{specs} specifications; cuts of the placed form failing withholdChecks: {checks.toList}"
  return if placed.contains "dependentFeeds" then 1 else 0

/-! ## Purge conditions (jinaga-spec#165 T19)

Cut G under purge conditions (`Specification.feedsUnder`) is screened on the
purge vectors (`purgeCases`) for P under the purge conditions, monotone
cover, the page and the purge statement (`purge_withheld`). Each wrong guard
fails one of them on a named vector. -/

/-- Each purge condition of the form `t` that `pg` names, with the other
negative conditions of the match it is written on. -/
def purgeSiblings (t : Specification) (pg : List Name) : List (List Match × List (List Match)) :=
  (deepMatches (t.matchList ++ (t.projection.paths.map (·.1)).flatten)).flatMap fun x =>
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

/-- The roots `g` holds that a trigger it holds purges. -/
def heldRoots (pcs : List PurgeCondition) (g : Graph) : List FactId :=
  (g.map (·.id)).filter fun r => !(g.triggers pcs r).isEmpty

/-- The store without each fact a trigger it holds purges: every held
root's purge (`Graph.purge`), each decided on `g`. -/
def purgeHeld (pcs : List PurgeCondition) (g : Graph) : Graph :=
  g.part fun id => (heldRoots pcs g).all fun r => g.purgeKeeps pcs r id

/-- Purge on save: the batch's new facts added, then the purge of every
held root, so an arriving fact a held trigger purges is dropped. -/
def savePurged (pcs : List PurgeCondition) (g : Graph) (B : List Fact) : Graph := purgeHeld pcs (g ++ g.newIn B)

/-- A save that keeps, of the store with the batch's new facts, what
`keep` keeps for each root `roots` names. -/
def saveBy (roots : Graph → Graph → List FactId) (keep : Graph → FactId → FactId → Bool) (g : Graph) (B : List Fact) : Graph :=
  let g' := g ++ g.newIn B
  g'.part fun id => (roots g g').all fun r => keep g' r id

/-- The mutants of purge on save. -/
def saveMutants : List (String × (List PurgeCondition → Graph → List Fact → Graph)) :=
  let held := fun pcs (_ g' : Graph) => heldRoots pcs g'
  [("no purge", fun _ g B => g ++ g.newIn B),
   -- jinaga.js's `PurgeManager.triggerPurge`: only a root a saved fact triggers is purged.
   ("purge only the roots a saved fact triggers", fun pcs => saveBy
      (fun g g' => (heldRoots pcs g').filter fun r => (g'.drop g.length).any fun b => (g'.triggers pcs r).contains b.id)
      (·.purgeKeeps pcs)),
   ("purge the trigger and its ancestors too", fun pcs => saveBy (held pcs)
      fun g' r id => id == r || !(g'.ancestorsOf [id]).contains r),
   -- The successors of a dropped fact kept: only the root's own successors are purged.
   ("drop a purged fact, keep its successors", fun pcs => saveBy (held pcs)
      fun g' r id => id == r || !(g'.preds id).contains r || (g'.ancestorsOf (g'.triggers pcs r)).contains id)]

/-- The histories of a purge vector: the graph one fact per save, in its
order, with its triggers last, and with its triggers and their ancestors
first. -/
def purgeHistories (c : PurgeCase) : List (String × List (List Fact)) :=
  let g := c.feed.graph
  let early := g.ancestorsOf (g.triggers c.pcs c.root)
  let (trig, rest) := g.partition fun f => (g.triggers c.pcs c.root).contains f.id
  let (first, late) := g.partition fun f => early.contains f.id
  [("in order", g.map ([·])), ("triggers last", (rest ++ trig).map ([·])), ("triggers first", (first ++ late).map ([·]))]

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
  [("invariant", (purgeHeld c.pcs S).length != S.length),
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
      unless fails == (if c.feed.name == "purge-positive-sibling" then ["trigger withheld"] else []) do
        throw <| IO.userError s!"purge on save fails {fails} on {c.feed.name}, {n}"
  let some (lc, lh) := lateSuccessor | throw <| IO.userError "no vector purge-sibling-guarded"
  unless (saveFails savePurged lc lh).isEmpty do throw <| IO.userError "purge on save fails on the late successor"
  for (n, s, givens, before, trigger) in convergenceCounterexamples do
    let (replicator, replica) := convergenceReads s givens before trigger
    IO.println s!"  {n}: the replicator reads {replicator}, the purged replica {replica}"
    unless replicator != replica do
      throw <| IO.userError s!"{n} no longer shows that a purged replica need not converge"
  let (pcs, h1, h2) := orderDependence
  let ids := fun (h : List (List Fact)) => ((h.foldl (savePurged pcs) []).map (·.id)).mergeSort (· ≤ ·)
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
  (g.filter fun f => pcs.any (·.given.any (·.type == f.type))).map (·.id)

/-- `savePurged` (#20's purge of each held root, decided on the store), and
the purge that spares every trigger and its ancestors from every root. -/
def perRoot : Saver := fun pcs H B _ => { g := savePurged pcs H.g B }

def purgeGlobal (pcs : List PurgeCondition) (g : Graph) : Graph :=
  let T := g.ancestorsOf ((heldRoots pcs g).flatMap (g.triggers pcs))
  g.part fun id => T.contains id || (heldRoots pcs g).all fun r => id == r || !(g.ancestorsOf [id]).contains r

def global : Saver := fun pcs H B _ => { g := purgeGlobal pcs (H.g ++ H.g.newIn B) }

/-- **Purge on save with records**: the batch's new facts and the records
`recs` received added, each held root's triggers on the store recorded with
their ancestors, and every fact some recorded root's purge removes dropped.
`spare r` is what the purge of `r` spares of a record (`Graph.purgeKeeps`'s
exceptions); the mutant that drops the trigger passes none. -/
def saveRecordedBy (spare : List FactId → List FactId) : Saver := fun pcs H B recs =>
  let g := H.g ++ H.g.newIn B
  let all := (H.recs ++ recs ++ (heldRoots pcs g).map fun r => (r, g.ancestorsOf (g.triggers pcs r))).eraseDups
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

/-- A purge condition with two matches joined only through its given: not
`topped`. -/
def notePurge : PurgeCondition :=
  spec [("cu", "Customer")] [unknown "a" "Note" [path [rl "customer" "Customer"] "cu"],
    unknown "d" "Flag" [path [rl "customer" "Customer"] "cu"]] (.composite [])

/-- **Every result of the purge condition lies below one of its facts**:
its given and each unknown is the last unknown's fact or an ancestor of it,
through path conditions that walk only to predecessors
(`[u->roles = v]`). A batch closed under predecessors that brings a
result's last fact brings the whole result, so a store finds the result
however the facts arrive. Decided from the purge condition's text. -/
def isTopped (pc : PurgeCondition) : Bool :=
  match pc.matchList.getLast? with
  | none => false
  | some last =>
    let up := fun (m : Match) => m.conditions.filterMap fun
      | .path p => if p.rolesRight.isEmpty && !p.rolesLeft.isEmpty then some p.labelRight else none
      | _ => none
    let reach := (List.range (pc.matchList.length + 1)).foldl (fun xs _ =>
      (xs ++ (pc.matchList.filter (xs.contains ·.unknown.name)).flatMap up).eraseDups) [last.unknown.name]
    (pc.given.map (·.name) ++ pc.matchList.map (·.unknown.name)).all reach.contains

/-- **Arrival order.** Each pair is one set of facts in two schedules: the
first (`[1, 7, c7, c1]` then a line) shows #20's purge of each root on the
store depends on the order for a single purge condition; the second, a
purge condition that is not `topped`, defeats the records too. -/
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
   ("a purge condition not topped", [cancelPurge, notePurge], [[cu, r, a, c, d]], [[cu, r, a, c], [d]])]

def triggerFetchOnCases : IO UInt32 := do
  unless [cancelPurge, deletePurge, closePurge].all isTopped && !isTopped notePurge do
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
      ((h.foldl (fun H B => save pcs H B []) { g := [] }).g.map (·.id)).mergeSort (· ≤ ·)
    let pr := (ids perRoot h1, ids perRoot h2)
    let rc := (ids saveRecorded h1, ids saveRecorded h2)
    IO.println s!"  {n}: #20 per root {pr}, with records {rc}"
    unless pr.1 != pr.2 do throw <| IO.userError s!"{n}: #20's purge of each root no longer depends on the order"
    unless (rc.1 == rc.2) == pcs.all isTopped do
      throw <| IO.userError s!"{n}: the records' order independence no longer follows topped"
  -- Order independence with records on every vector history, triggers first and last included.
  for c in purgeCases do
    let ids := fun (h : List (List Fact)) => ((h.foldl (fun H B => saveRecorded c.pcs H B []) { g := [] }).g.map (·.id)).mergeSort (· ≤ ·)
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
      let store := fun (sv : Saver) (h : List Step) => ((runHistory pcs sv sv {} [] h).1.g.map (·.id)).mergeSort (· ≤ ·)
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

def main (args : List String) : IO UInt32 := do
  match args with
  | "mutants" :: _ =>
    for (name, a, b) in writtenTwice do
      unless a.normalize.beq b.normalize do throw <| IO.userError s!"{name} has two normal forms"
    let normal ← reportMutants "normal form" <| normalFormMutants.map fun (label, mu) =>
      (label, (writtenTwice.filter fun (_, a, b) => !(mu a).beq (mu b)).map (·.1))
    let withhold ← withholdOnCases (feedCases.map fun c => { c with spec := withDistinctLabels c.spec })
    return max (max (max (max (max normal (← mutantsOnCases)) withhold) (← purgeOnCases)) (← purgeSaveOnCases)) (← triggerFetchOnCases)
  | ["withhold", seeds, n] => withholdScreen seeds.toNat! n.toNat!
  | ["trigger", seeds, n] => triggerScreen seeds.toNat! n.toNat!
  | ["purge"] => return max (max (← purgeOnCases) (← purgeSaveOnCases)) (← triggerFetchOnCases)
  | _ => IO.println "usage: check-feeds mutants"; return 2
