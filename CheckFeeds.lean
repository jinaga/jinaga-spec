import JinagaSpec
import CheckGen
import JinagaSpec.FeedCases

/-!
# Mutants of feeds, and the claims about rule feeds no theorem proves

`lake exe check-feeds mutants` checks that each mutant below is caught by a
named vector: the mutants of `buildFeeds` on the feed vectors, the normal form
mutants on rules written twice, and the membership mutants. The statements the
mutants of `buildFeeds` break are proved: `feeds_cover` and
`feeds_cover_renamed`, `feed_antitone`, `feeds_local` and `feeds_defer`. The
randomized check that screened them before their proofs, with
`buildFeeds_feedShape`, `withDistinctLabels_readsOf`,
`exact_deferral_impossible` and the connectivity statements, was removed
(jinaga-spec#106); the connectivity mutants are `lake exe vectors`'s.

`lake exe check-feeds claims [seed]` checks, on random specifications of at
most `maxWritten` matches each written as a rule, the claims about rule feeds
no theorem proves (jinaga-spec#104, jinaga-spec#101; docs/findings.md, "Not
proved"):

* every feed of every connected writing in every order (`everyWriting`, which
  `Specification.writings` prunes) is one with a rule feed (`Rule.feeds`, one
  of each normal form), so that neither the pruning nor the deduplication
  loses a feed;
* each rule feed is joined and of the feeds' shape, and pages alike on a
  replica of what the rule feeds deliver, on three graphs;
* T7 for rule feeds: a rule rooted and joined as written (`isFeedable`) keeps
  a feed equivalent to each of its own;
* `Specification.writingBound` bounds the writings, before the
  well-formedness filter too;
* the Hamiltonian reduction (jinaga-spec#116): the rule `hamRule G` shares the
  path's feed exactly when `G` has a Hamiltonian path.

It also checks that one connected order is not enough: `commentsAndTags`
written tags first keeps a feed the first connected writing of its normal form
loses (`feeds-of-another-order`). The claims are all about `Rule.feeds`,
writings and the flat search, which jinaga-spec#134's second phase deletes.

`lake exe check-feeds membership-coverage [seed]` measures how often the
membership search needs the definition, and `lake exe check-feeds
membership-timing [dump DIR]` times it (jinaga-spec#116).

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
and the mutant family with no rule changed is `buildFeeds`. -/
def mutantsOnCases : IO UInt32 := do
  let cases := feedCases.map fun c => { c with spec := withDistinctLabels c.spec }
  for c in cases do
    unless sameSet ((buildFeeds c.spec).map (·.matchList)) ((buildFeedsWith {} c.spec).map (·.matchList)) do
      throw <| IO.userError s!"buildFeeds differs from the mutant family on {c.name}"
  reportMutants "feed" <| mutants.map fun (label, mu) => (label, (cases.filter (caseCatches mu)).map (·.name))

/-! ## Membership mutants (jinaga-spec#116)

The plausible wrong ways to decide whether a feed is one of a rule's
(`Rule.searchShares`), each a change to the definition it is checked against
(`writingFeedsOf`, `Specification.correspondences`): a correspondence that
need not be one to one; one that ignores roles; only the writing the rule is
written in; and feeds built with no restore branches. Each must be caught by
a named membership vector (`membershipCases`), on which the family with
nothing changed agrees with the search. -/

/-- Which part of membership a mutant changes. -/
structure MembershipMutant where
  /-- The correspondence of the top-level facts is one to one. -/
  injective : Bool := true
  /-- Path conditions are compared with their roles. -/
  roles : Bool := true
  /-- Every connected writing counts, not only the one the rule is written in. -/
  allOrders : Bool := true
  /-- Feeds restore through a canceller's level. -/
  restores : Bool := true

mutual
  partial def eraseRolesMatch : Match → Match
    | .mk u cs => .mk u (cs.map eraseRolesCondition)

  partial def eraseRolesCondition : Condition → Condition
    | .path pc => .path { pc with rolesLeft := pc.rolesLeft.map ({ · with name := "" }),
                                  rolesRight := pc.rolesRight.map ({ · with name := "" }) }
    | .existential b ms => .existential b (ms.map eraseRolesMatch)
end

/-- Every map of `xs` into `ys` that keeps types, one to one or not. -/
def typedMaps (xs ys : List Label) : List (List (Name × Name)) :=
  xs.foldr (fun x acc => (ys.filter (·.type == x.type)).flatMap fun y => acc.map ((x.name, y.name) :: ·)) [[]]

/-- `s` and `t` are one form under some map of their top-level facts, not
necessarily one to one. -/
def correspondsLoosely (s t : Specification) : Bool :=
  s.canonical && t.canonical && (bijections s.usedGiven t.usedGiven).any fun γ =>
    (typedMaps s.form.nodes t.form.nodes).any fun lam =>
      lam.all (fun (a, b) => γ.all fun (c, d) => a != c && b != d) && s.form.equiv (lam ++ γ) t.form

/-- Whether `R` shares `f`, by the definition with `mu`'s change. -/
def sharesWith (mu : MembershipMutant) (R : Rule) (f : Specification) : Bool :=
  let erase (s : Specification) := if mu.roles then s else { s with matchList := s.matchList.map eraseRolesMatch }
  let ws := if mu.allOrders then (writingsOf (erase R.share).normalize).filter Specification.isFeedable
    else [erase R.share]
  let feeds := ws.flatMap fun W => if mu.restores then W.feeds else buildFeedsWith { restores := false } W
  feeds.any fun f' => if mu.injective then !((erase f).correspondences f').isEmpty else correspondsLoosely (erase f) f'

def membershipMutants : List (String × MembershipMutant) := [
  ("not one to one", { injective := false }),
  ("roles ignored", { roles := false }),
  ("written order only", { allOrders := false }),
  ("restore branches dropped", { restores := false })]

/-- The membership cases small enough to enumerate every writing of. -/
def enumerableMembershipCases : List MembershipCase :=
  membershipCases.filter fun c => c.graph.all (·.size ≤ 3)

/-- A fragment the search is trusted on wider than `Specification.isSearchFragment`,
or a search trusted further than `Specification.flatCorresponds` trusts it. -/
structure FragmentMutant where
  /-- Positive existential conditions are flat too. -/
  positive : Bool := false
  /-- Equalities (path conditions with no roles) are flat too. -/
  equalities : Bool := false
  /-- Child specifications are allowed. -/
  children : Bool := false
  /-- A label may be declared twice. -/
  repeats : Bool := false
  /-- Only `found` counts: `unknown` is not left to the definition. -/
  noFallback : Bool := false

/-- `Condition.isFlat`, with `mu`'s change. -/
def isFlatWith (mu : FragmentMutant) (owner : Name) : Condition → Bool
  | .path pc => mu.equalities || pc.hasRoles
  | .existential b [.mk _ cs] => (!b || mu.positive) && cs.all fun
    | .path pc => (mu.equalities || pc.hasRoles) && pc.labelRight == owner
    | .existential .. => false
  | .existential .. => false

/-- `Specification.isSearchFragment`, with `mu`'s change. -/
def isSearchFragmentWith (mu : FragmentMutant) (n : Specification) : Bool :=
  n.matchList.all (fun m => m.conditions.all (isFlatWith mu m.unknown.name)) &&
    (mu.children || n.projection.children.isEmpty) && (mu.repeats || (declaredMatches n.matchList).Nodup) &&
    !(declaredMatches n.matchList).any (n.given.map (·.name)).contains

/-- `Rule.correspondencesOf`, dispatching by `mu`'s fragment. -/
def correspondencesWith (mu : FragmentMutant) (R : Rule) (f : Specification) : List (List (Name × Name)) :=
  let n := R.share.normalize
  let search (γ : List (Name × Name)) :=
    if mu.noFallback then f.canonical && flatSearch n f γ == some .found else n.flatCorresponds f γ
  if isSearchFragmentWith mu n then (injections f.usedGiven n.given).filter search
  else R.correspondencesOf f

def fragmentMutants : List (String × FragmentMutant) := [
  ("positive conditions in the fragment", { positive := true }),
  ("equalities in the fragment", { equalities := true }),
  ("child specifications in the fragment", { children := true }),
  ("repeated labels in the fragment", { repeats := true }),
  ("fallback dropped", { noFallback := true })]

/-- `lake exe check-feeds mutants`, for membership: on each enumerable case
the search agrees with the definition, and each mutant of the definition and
of the fragment is caught by a case that names it. -/
def membershipMutantsOnCases : IO UInt32 := do
  for c in enumerableMembershipCases do
    unless sharesWith {} c.rule c.feed == c.rule.searchShares c.feed do
      throw <| IO.userError s!"membership case {c.name}: the search differs from the definition"
  let definition ← reportMutants "membership" <| membershipMutants.map fun (label, mu) =>
    (label, (enumerableMembershipCases.filter fun c =>
      c.catches.contains label && sharesWith mu c.rule c.feed != c.rule.searchShares c.feed).map (·.name))
  let fragment ← reportMutants "membership fragment" <| fragmentMutants.map fun (label, mu) =>
    (label, (enumerableMembershipCases.filter fun c =>
      c.catches.contains label && correspondencesWith mu c.rule c.feed != c.rule.correspondencesOf c.feed).map (·.name))
  return max definition fragment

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

def everyWriting (s : Specification) : List Specification :=
  let n := s.erase.normalize
  ((everyLevel n.matchList).flatMap fun ms => (everyProjection n.projection).map fun p =>
    { n with matchList := ms, projection := p }).filter isWellFormedDeep

/-- A random rule for the membership search (jinaga-spec#116): two givens,
two to five matches, each joined to an earlier label by a path with roles,
some with negative conditions on one match of paths to their owner (the
fragment, `Specification.isSearchFragment`); and, one rule in three, a
condition outside it: a positive condition holding a negative one, a
negative condition on two matches, or one nested in another. -/
def genMembershipRule : Gen Specification := do
  let types ← pick [["A"], ["A", "B"]]
  let roles : Gen (List Role) := do repeatGen ((← below 2) + 1) (do return role (← pick ["x", "y"]) (← pick types))
  let outside ← chance 1 3
  let mut scope := ["p1", "p2"]
  let mut ms : List Match := []
  for i in [0:(← below 4) + 2] do
    let u := s!"u{i + 1}"
    let mut cs := [path (← roles) (← pick scope) (← roles)]
    if ← chance 1 3 then cs := cs ++ [path (← roles) (← pick scope) (← roles)]
    for _ in [0:(← below 3)] do
      let x := s!"n{← fresh}"
      let inner : Match := .mk { name := x, type := ← pick types } [path (← roles) u (← roles)]
      let other : Match := .mk { name := s!"q{← fresh}", type := ← pick types } [path (← roles) x (← roles)]
      let k4 ← below 4
      let kind := if outside then k4 else 0
      let r1 ← roles
      let r2 ← roles
      cs := cs ++ [match kind with
        | 0 => notExists [inner]
        | 1 => exists' [.mk other.unknown [path r1 u r2, notExists [inner]]]
        | 2 => notExists [inner, other]
        | _ => notExists [.mk inner.unknown (inner.conditions ++ [notExists [other]])]]
    ms := ms ++ [.mk { name := u, type := ← pick types } cs]
    scope := scope ++ [u]
  return { given := givens [("p1", "A"), ("p2", ← pick types)], matchList := ms, projection := .fact s!"u{ms.length}" }

/-- `lake exe check-feeds membership-coverage SEED`: how much the membership
search decides on `count` random rules (`genMembershipRule`), each asked for
its own writing feeds and those of the rule before: the number of rules, those
in the fragment, requested feeds, correspondences tried in the fragment and
the verdicts the search gave them (found, the definition consulted, none).
That the dispatch agrees with the definition is proved
(`Rule.correspondencesOf_eq`), so it is not checked again; the counts measure
how often the search needs the definition, which no theorem bounds. -/
def membershipRandom (seed count : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut gen : StdGen × Nat := (mkStdGen (seed + 7919), 0)
  let mut rules := 0; let mut inFragment := 0; let mut feeds := 0; let mut tried := 0
  let mut found := 0; let mut unknown := 0; let mut refused := 0
  let mut previous : List Specification := []
  for _ in [0:count] do
    let (s, g) := genMembershipRule.run gen
    gen := g
    unless isWellFormedDeep s do continue
    let n := s.normalize
    rules := rules + 1
    let own := writingFeedsOf n
    if n.isSearchFragment then
      inFragment := inFragment + 1
      for f in own.take 6 ++ previous.take 6 do
        feeds := feeds + 1
        if f.canonical then
          for γ in injections f.usedGiven n.given do
            tried := tried + 1
            match flatSearch n f γ with
            | some .found => found := found + 1
            | some .unknown => unknown := unknown + 1
            | none => refused := refused + 1
    previous := own
  return (rules, inFragment, feeds, tried, found, unknown, refused)

/-- The Hamiltonian reduction (`MembershipCases.lean`) on random graphs: on
three vertices, the rule shares the path's feed by the definition
(`writingFeedsOf`) exactly when the graph has a Hamiltonian path; on four to
seven, the search says so too, run on the share specification as written, whose
normal form takes seconds to find. The counts of graphs, of those with a
Hamiltonian path, and of disagreements. -/
def hamiltonianClaims (seed : Nat) : Nat × Nat × Nat := Id.run do
  let mut wrong := 0
  let mut count := 0
  let mut positive := 0
  for i in [0:60] do
    let n := if i < 30 then 3 else 4 + i % 4
    let G := randomDigraph n (i % (2 * n) + 1) (seed * 1000 + i) false
    let R := hamRule G
    let f := pathFeed n
    let byDefinition := if n ≤ 3 then (writingFeedsOf R.share.normalize).any fun f' => !(f.correspondences f').isEmpty else G.hasHamPath
    count := count + 1
    if G.hasHamPath then positive := positive + 1
    -- On four to seven vertices the search runs on the share specification
    -- itself, which `flatCorresponds_iff` covers only in the fragment.
    let bySearch := if n ≤ 3 then R.searchShares f else (injections f.usedGiven R.share.given).any (R.share.flatCorresponds f)
    if byDefinition != G.hasHamPath || bySearch != G.hasHamPath || !R.share.isSearchFragment then wrong := wrong + 1
  return (count, positive, wrong)

/-- Milliseconds to compute `x`, and `x`. -/
def timed {α : Type} (x : Unit → α) : IO (Nat × α) := do
  let t0 ← IO.monoMsNow
  let a ← IO.lazyPure x
  return ((← IO.monoMsNow) - t0, a)

/-- `lake exe check-feeds membership-timing`: the membership search on the
eight-negative fixture and on Hamiltonian instances of 6 to 12 vertices, with
and without a Hamiltonian path; the rule's normal form, which a loader
computes once, apart from the search a request runs on it. With `dump DIR`,
it writes each instance to `DIR` for the port (`npx tsx
run-membership-vectors.ts DIR`). -/
def membershipTiming (dump : Option System.FilePath) : IO UInt32 := do
  let mut wrong := 0
  let fixtures := (membershipCases.filter (·.name.startsWith "eight")).map fun c =>
    (c.name, c.rule, c.feed, c.rule.searchShares c.feed)
  let graphs := [6, 8, 10, 12].flatMap fun n =>
    [(s!"hamiltonian-{n}-planted", randomDigraph n n 7 true), (s!"hamiltonian-{n}-none", nonHamiltonian n (2 * n) 7),
     (s!"hamiltonian-{n}-bipartite", lopsidedBipartite n)]
  for (name, R, f, expected) in fixtures ++ graphs.map fun (name, G) => (name, hamRule G, pathFeed G.size, G.hasHamPath) do
    let (tn, n) ← timed fun _ => R.share.normalize
    let (ts, found) ← timed fun _ => (injections f.usedGiven n.given).any (n.flatCorresponds f)
    if found != expected || !n.isSearchFragment then wrong := wrong + 1
    if let some dir := dump then
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / s!"{name}.json") <| (Lean.Json.mkObj [("name", name), ("share", specificationToJson R.share),
        ("feed", specificationToJson f), ("expected", Lean.Json.bool expected)]).pretty ++ "\n"
    IO.println s!"{name}: {R.share.matchList.length} matches, normal form {tn} ms; search {found} in {ts} ms; expected {expected}"
  return if wrong == 0 then 0 else 1

/-- `lake exe check-feeds claims SEED`: the claims about rule feeds no theorem
proves, on 600 random specifications, those of at most `maxWritten` matches
written as rules; the first failure, if any. -/
def claims (seed : Nat) : IO UInt32 := do
  let mut gen : StdGen × Nat := (mkStdGen seed, 0)
  let mut graphGen : StdGen × Nat := (mkStdGen (seed + 1299709), 0)
  let mut first : Option String := none
  let mut written := 0
  let mut everyCount := 0
  let mut prunedCount := 0
  let mut ruleFeedCount := 0
  let mut lost := 0
  let mut pages := 0
  let mut boundOver := 0
  let mut boundTight := 0
  for i in [0:600] do
    let (original, g) := (match i % 3 with
      | 0 => genFeedSpec
      | 1 => genChildSpec
      | _ => genSpec false 3 false).run gen
    gen := g
    unless isWellFormedDeep original do
      throw <| IO.userError s!"the generator made a specification that is not well-formed:\n{describeSpecification original}"
    unless writtenSize original ≤ maxWritten do continue
    written := written + 1
    let s := withDistinctLabels original
    let R : Rule := { share := original, user := none }
    -- The loader's bound on the writings (`Specification.writingBound`,
    -- jinaga-spec#101) holds, before the well-formedness filter too.
    let n := original.normalize
    let unfiltered := (levelWritings n.matchList).length * (projectionWritings n.projection).length
    if unfiltered > original.writingBound then
      boundOver := boundOver + 1
      if first.isNone then first := some s!"{unfiltered} writings, over the bound {original.writingBound}\n{describeSpecification original}"
    boundTight := boundTight + (if unfiltered == original.writingBound then 1 else 0)
    -- `Rule.feeds`, from the connected writings enumerated once.
    let ws := R.connectedWritings
    let fs := firstOfNormalForms [] (firstOfSorted [] (ws.flatMap (·.feeds)))
    ruleFeedCount := ruleFeedCount + fs.length
    -- Every order: the pruned writings and the deduplicated feeds lose none.
    let every := (everyWriting original).filter (·.isFeedable)
    everyCount := everyCount + every.length
    prunedCount := prunedCount + ws.length
    unless (firstOfNormalForms [] (firstOfSorted [] (every.flatMap (·.feeds)))).all fun f => fs.any f.equivalent do
      lost := lost + 1
      if first.isNone then first := some s!"a writing in another order has a feed no rule feed is one with\n{describeSpecification original}"
    for f in fs do
      unless isJoined f && feedShape f.matchList do
        lost := lost + 1
        if first.isNone then first := some s!"rule feed\n{describeSpecification original}\nfeed:\n{describeSpecification f}"
    -- T7 for rule feeds: a rule rooted and joined as written keeps a feed
    -- equivalent to each of its own.
    if original.erase.isFeedable then
      unless original.feeds.all fun f => fs.any f.equivalent do
        lost := lost + 1
        if first.isNone then first := some s!"feed_own\n{describeSpecification original}"
    for _ in [0:3] do
      let ((G, env, extra), g) := (do
        let G ← if written % 3 == 0 then genAcyclicGraph s 8 else genFeedGraph s 8
        let env ← genEnv s G
        let extra ← repeatGen (← below 3) (below 8)
        return (G, env, extra) : Gen (Graph × Env × List FactId)).run graphGen
      graphGen := g
      unless pageHolds fs s G env (deliver fs G env) extra do
        pages := pages + 1
        if first.isNone then first := some (report s G env s!"page of the rule feeds, extra {extra}")
  IO.println s!"rule feeds: {written} specifications as rules, {prunedCount} connected writings of {everyCount} in every order, {ruleFeedCount} rule feeds; {lost} with a feed lost or misshapen, {pages} pages wrong"
  let (graphs, positive, hamWrong) := hamiltonianClaims seed
  IO.println s!"Hamiltonian reduction: {hamWrong} of {graphs} random graphs ({positive} with a Hamiltonian path) disagree"
  if hamWrong > 0 && first.isNone then first := some "the Hamiltonian reduction disagrees on a random graph"
  IO.println s!"writing bound: exceeded on {boundOver} of {written} specifications as rules, reached on {boundTight}"
  -- `commentsAndTags` written tags first: the first connected writing of
  -- its normal form is comments first (canonical labelling, jinaga-spec#114),
  -- whose feeds hold none of the tags-first feed that stops at the removed
  -- tags (`feeds-of-another-order`).
  let R : Rule := { share := commentsAndTags true, user := none }
  let one := (R.connectedWritings.take 1).flatMap (·.feeds)
  if R.share.feeds.all fun f => one.any f.equivalent then
    if first.isNone then first := some "one connected order keeps every feed of commentsAndTags written tags first"
  if let some r := first then IO.println s!"\nFIRST FAILURE\n{r}"
  return if first.isNone && written > 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  let seed (rest : List String) := (rest.head?.bind String.toNat?).getD 1
  match args with
  | "membership-timing" :: rest => membershipTiming (((rest.dropWhile (· != "dump")).drop 1).head?.map System.FilePath.mk)
  | "membership-coverage" :: rest =>
    let (rules, inFragment, asked, tried, found, unknown, refusedM) := membershipRandom (seed rest) 300
    IO.println s!"membership coverage: {rules} random rules, {inFragment} in the fragment; {asked} requested feeds of those; {tried} correspondences tried: {found} found, {unknown} decided by the definition, {refusedM} refused"
    return if found > 0 then 0 else 1
  | "mutants" :: _ =>
    for (name, a, b) in writtenTwice do
      unless a.normalize.beq b.normalize do throw <| IO.userError s!"{name} has two normal forms"
    let normal ← reportMutants "normal form" <| normalFormMutants.map fun (label, mu) =>
      (label, (writtenTwice.filter fun (_, a, b) => !(mu a).beq (mu b)).map (·.1))
    return max normal (max (← mutantsOnCases) (← membershipMutantsOnCases))
  | "claims" :: rest => claims (seed rest)
  | _ => IO.println "usage: check-feeds mutants | claims [seed] | membership-coverage [seed] | membership-timing [dump DIR]"; return 2
