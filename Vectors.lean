import Lean.Data.Json
import JinagaSpec
import CheckGen
import ContentMutants
import LabelMutants
import FeedLogMutants

/-!
# Conformance vectors

`lake exe vectors [dir]` writes one JSON file per case to `dir/split/`. Each
holds a specification and the split this oracle computes for it. A port passes
when its own split of the same specification equals `expected`.

It also writes `dir/inverse/`: for each case, a specification, a graph, the
subscription's givens and a fresh fact or batch of facts, with the results
gained and lost, the inverses `candidates` builds and reorders, the
candidates they find, and, where they are exact for rows, the adds and removes
of the exact inverses (`vectors/README.md`).
-/
open Lean (Json)
open JinagaSpec

def caseToJson (c : Case) : Json :=
  let split := splitBeforeFirstSuccessor c.spec
  let text : Option Specification → Json
    | none => Json.null
    | some s => Json.str (describeSpecification s)
  -- The rule's own given, `given[0]` in `jinaga.js`: the fact under
  -- authorization, which the constructor refuses to let the tail read.
  let given0Name := match c.spec.given with
    | g0 :: _ => g0.name
    | [] => ""
  Json.mkObj [
    ("name", c.name),
    ("description", c.description),
    ("source", c.source),
    ("specification", specificationToJson c.spec),
    ("text", describeSpecification c.spec),
    ("expected", Json.mkObj [
      ("head", optionToJson specificationToJson split.head),
      ("tail", optionToJson specificationToJson split.tail),
      ("headText", text split.head),
      ("tailText", text split.tail),
      ("tailReadsGiven", tailReadsGiven split given0Name)])]

def wellFormedCaseToJson (c : WellFormedCase) : Json :=
  Json.mkObj [
    ("name", c.name),
    ("description", c.description),
    ("source", c.source),
    ("specification", specificationToJson c.spec),
    ("text", describeSpecification c.spec),
    ("violates", Json.arr (c.violates.map Json.str).toArray),
    ("expected", Json.mkObj [("wellFormed", isWellFormedDeep c.spec), ("connected", isConnectedDeep c.spec),
      ("productFree", isProductFree c.spec), ("bridged", isBridged c.spec),
      ("givensNamedOnce", c.spec.givensNamedOnce)])]

/-- The vector's verdict comes from the oracle, but each case states which rules
a reader expects it to violate, and a disagreement is an error, not a vector.
Every vector states `connected`, the oracle's verdict, and a port is held to it
on every vector. A case's intent is checked against it only when the case is
well formed, since one that is not may be disconnected too, and its `violates`
need not say so. -/
def checkIntent (c : WellFormedCase) : IO Unit := do
  let wellFormed := c.violates.all (["connected", "productFree", "bridged", "givensNamedOnce"].contains ·)
  if c.spec.givensNamedOnce == c.violates.contains "givensNamedOnce" then
    throw <| IO.userError s!"{c.name}: the oracle says givensNamedOnce={c.spec.givensNamedOnce}, but the case violates {c.violates}"
  if isWellFormedDeep c.spec != wellFormed then
    throw <| IO.userError s!"{c.name}: the oracle says wellFormed={isWellFormedDeep c.spec}, but the case violates {c.violates}"
  if wellFormed && isConnectedDeep c.spec == c.violates.contains "connected" then
    throw <| IO.userError s!"{c.name}: the oracle says connected={isConnectedDeep c.spec}, but the case violates {c.violates}"
  -- Option B's checks (jinaga-spec#156) are stated of connected cases only: a
  -- disconnected one is a product too, and its `violates` need not say so.
  if wellFormed && isConnectedDeep c.spec &&
      (isProductFree c.spec == c.violates.contains "productFree" || isBridged c.spec == c.violates.contains "bridged") then
    throw <| IO.userError s!"{c.name}: the oracle says productFree={isProductFree c.spec}, bridged={isBridged c.spec}, but the case violates {c.violates}"

/-- A feed's matches, a given joining what it is joined to. -/
private def joinedThroughGivens (ms : List Match) : Bool :=
  match ms.map (·.unknown.name) with
  | [] => true
  | y :: rest => (y :: rest).all (closure (pathEdges ms) y).contains

/-- Mutants of the product checks (jinaga-spec#156), each with the check it
changes one rule of: `isProductFree` or `isBridged`. On every connected
vector `isBridged` refuses what `isProductFree` does, so a mutant is held to
the check it mutates, not to their conjunction. -/
def bridgedMutants : List (String × (Specification → Bool)) := [
  ("no bridged check", fun _ => true),
  ("bridged: a given joins the matches it is joined to",
    fun s => (canonFeeds s).all fun f => joinedThroughGivens (level f.matchList)),
  ("bridged: read on the feeds cut as written, not in canonical order",
    fun s => (writtenFeeds (withDistinctLabels s)).all fun f => isLinked (level f.matchList))]

def productMutants : List (String × (Specification → Bool) × (Specification → Bool)) := [
  ("product-free: a given joins the matches it is joined to", isProductFree,
    fun s => (withDistinctLabels s).levels.all fun x => joinedThroughGivens (x.1 ++ level x.2)),
  ("product-free: read by name, not renamed apart", isProductFree,
    fun s => s.levels.all fun x => isLinked (x.1 ++ level x.2))] ++
  bridgedMutants.map fun (label, mu) => (label, isBridged, mu)

/-- Each mutant of a product check disagrees with that check on some
well-formed, connected vector. -/
def checkProductMutants (cases : List WellFormedCase) : IO Unit := do
  for (label, check, mu) in productMutants do
    let catches := cases.filter fun c => isWellFormedDeep c.spec && isConnectedDeep c.spec && mu c.spec != check c.spec
    if catches.isEmpty then
      throw <| IO.userError s!"no well-formedness vector catches the product mutant \"{label}\""
    IO.println s!"  mutant \"{label}\": caught by {catches.map (·.name)}"
  -- `canonFeeds_joined` with each mutant of `isBridged` in its place: some
  -- vector the mutant accepts has a product feed in canonical order.
  let product := fun (c : WellFormedCase) => (canonFeeds c.spec).any fun f => !isLinked (level f.matchList)
  for (label, mu) in bridgedMutants do
    let fails := cases.filter fun c => mu c.spec && product c
    if fails.isEmpty then
      throw <| IO.userError s!"canonFeeds_joined holds of the bridged mutant \"{label}\" on every vector"
    IO.println s!"  canonFeeds_joined fails of the mutant \"{label}\" on {fails.map (·.name)}"
  -- `bridged_writing` with each mutant of `isBridged` in its place: two
  -- product vectors, one a writing of the other, that the mutant decides
  -- differently. `isBridged` decides every such pair alike.
  let writings := productCases.flatMap fun a => (productCases.filter fun b =>
    a.name != b.name && isWellFormedDeep a.spec && isWellFormedDeep b.spec && a.spec.givensNamedOnce &&
      b.spec.givensNamedOnce && a.spec.isWritingOf b.spec).map (a, ·)
  if writings.any fun (a, b) => isBridged a.spec != isBridged b.spec then
    throw <| IO.userError "bridged_writing fails of isBridged on a vector"
  for (label, mu) in bridgedMutants do
    let fails := writings.filter fun (a, b) => mu a.spec != mu b.spec
    IO.println s!"  bridged_writing fails of the mutant \"{label}\" on {fails.map fun (a, b) => (a.name, b.name)}"
    -- The one mutant that reads the order written must break it.
    if label.endsWith "not in canonical order" && fails.isEmpty then
      throw <| IO.userError s!"bridged_writing holds of the mutant \"{label}\" on every pair"

/-- Each mutant of the connectivity check disagrees with `isConnectedDeep` on
some well-formed vector, and `connectedWith {}` is `isConnectedDeep` on all of
them. -/
def checkConnectedMutants : IO Unit := do
  for c in wellFormedCases do
    if connectedWith {} c.spec != isConnectedDeep c.spec then
      throw <| IO.userError s!"{c.name}: connectedWith differs from isConnectedDeep"
  for (label, mu) in connectedMutants do
    unless wellFormedCases.any (fun c => isWellFormedDeep c.spec && connectedWith mu c.spec != isConnectedDeep c.spec) do
      throw <| IO.userError s!"no well-formedness vector catches the connectivity mutant \"{label}\""

def rowToJson (row : Row) : Json :=
  Json.arr (row.map fun | some id => Json.num id | none => Json.null).toArray

def rowsToJson (rows : List Row) : Json := Json.arr (rows.eraseDups.map rowToJson).toArray

def factToJson (f : Fact) : Json :=
  Json.mkObj [("id", Json.num f.id), ("type", f.type),
    ("predecessors", Json.arr (f.predecessors.map fun (role, id) =>
      Json.mkObj [("role", role), ("id", Json.num id)]).toArray)]

def inverseToJson (i : Specification) : Json :=
  Json.mkObj [("specification", specificationToJson i), ("text", describeSpecification i)]

def inverseVector (c : InverseCase) : Json :=
  let g' := c.graph ++ c.batch
  let old := c.conditioned.read c.graph c.env
  let new := c.conditioned.read g' c.env
  let is := inverses c.reduced
  -- A vector with conditions on its givens also shows their reduction.
  let reduced := if c.conditioned.conditions.isEmpty then [] else [("reduced", inverseToJson c.reduced)]
  -- A batch of one is written as `fact`, so a port that reads only single
  -- facts reads those vectors unchanged.
  let arrived := match c.batch with
    | [f] => ("fact", factToJson f)
    | B => ("batch", Json.arr (B.map factToJson).toArray)
  Json.mkObj [
    ("name", c.name),
    ("description", c.description),
    ("source", c.source),
    ("specification", conditionedToJson c.conditioned),
    ("text", describeConditioned c.conditioned),
    ("rowLabels", Json.arr (c.spec.projection.labels.map Json.str).toArray),
    ("givens", Json.mkObj (c.givens.map fun (n, id) => (n, Json.num id))),
    ("graph", Json.arr (c.graph.map factToJson).toArray),
    arrived,
    ("expected", Json.mkObj <| reduced ++ [
      ("gained", rowsToJson (new.filter (!old.contains ·))),
      ("lost", rowsToJson (old.filter (!new.contains ·))),
      ("inverses", Json.arr (is.map inverseToJson).toArray),
      ("reordered", Json.arr (is.map (inverseToJson ∘ reorderOrSelf)).toArray),
      ("candidates", rowsToJson (candidates c.reduced c.env c.graph c.batch))] ++
      -- The exact inverses' changes, where they are exact for rows.
      (if projectsUnknowns c.reduced then
        let (adds, removes) := changes c.reduced c.env c.graph c.batch
        [("exact", Json.mkObj [("adds", rowsToJson adds), ("removes", rowsToJson removes)])]
      else []))]

/-- Random specifications, each with a graph and a fresh batch that change its
result, from a fixed seed, so that a port is held to shapes nobody chose. A
batch of `size` facts has at least one that names another, in a random order. -/
def randomInverseCases (namePrefix : String) (size count : Nat) : List InverseCase := Id.run do
  let mut gen : StdGen × Nat := (mkStdGen (7 + size - 1), 0)
  let mut out : List InverseCase := []
  for _ in [0:2000] do
    if out.length ≥ count then break
    let (s, g) := (genSpec 3 true).run gen
    gen := g
    -- Only specifications jinaga.js's `invertSpecification` accepts: every
    -- label joined to the others, and every given used, since jinaga.js
    -- counts every given. The named cases show unused givens
    -- (jinaga/jinaga-spec#60).
    unless isConnected s && usedGivens s.given s.matchList == s.given do continue
    for _ in [0:200] do
      let ((store, env, B), g) := (do
        let st ← genGraph s 8
        let env ← genEnv s st
        return (st, env, ← genBatch s st size) : Gen (Graph × Env × List Fact)).run gen
      gen := g
      -- The givens are stored facts; the named cases show a given arriving.
      let givens := s.given.map fun l => (l.name, (env l.name).getD 0)
      let linked := size == 1 || B.any fun f => B.any (·.predecessors.any (·.2 == f.id))
      if linked && !sameSet (s.read store env) (s.read (store ++ B) env) then
        out := out ++ [{ name := s!"{namePrefix}{out.length + 1}"
                         description := if size == 1
                           then "A random well-formed specification, graph and fresh fact that change the result."
                           else "A random well-formed specification, graph and fresh batch, some of whose facts name others, that change the result."
                         source := s!"lake exe vectors, seed {7 + size - 1}"
                         spec := s, givens := givens, graph := store, batch := B }]
        break
  return out

mutual
  /-- Some condition, at any depth, satisfies `p`. -/
  partial def anyConditionIn (p : Condition → Bool) : List Match → Bool
    | [] => false
    | .mk _ cs :: rest => cs.any (anyCondition p) || anyConditionIn p rest

  partial def anyCondition (p : Condition → Bool) (c : Condition) : Bool :=
    p c || match c with
      | .existential _ ms => anyConditionIn p ms
      | .path _ => false
end

mutual
  /-- Some match, at any depth, declares a name already in scope. -/
  partial def redeclares (scope : List Name) : List Match → Bool
    | [] => false
    | .mk u cs :: rest => scope.contains u.name ||
        cs.any (fun | .existential _ ms => redeclares (u.name :: scope) ms | .path _ => false) ||
        redeclares (u.name :: scope) rest
end

/-- What the inverse vectors must show between them, each with the test that
a case shows it. `lake exe vectors` refuses to write a set in which no case
shows one, so a change to the generator cannot quietly drop a shape a port
must handle. -/
def inverseCoverage : List (String × (InverseCase → Bool)) := [
  ("an exists condition", fun c => anyConditionIn (fun | .existential true _ => true | _ => false) c.spec.matchList),
  ("a notExists condition", fun c => anyConditionIn (fun | .existential false _ => true | _ => false) c.spec.matchList),
  ("an existential condition with several matches",
    fun c => anyConditionIn (fun | .existential _ (_ :: _ :: _) => true | _ => false) c.spec.matchList),
  ("an existential condition inside another",
    fun c => anyConditionIn (fun | .existential _ ms => anyConditionIn (!·.isPath) ms | _ => false) c.spec.matchList),
  ("several givens", fun c => c.spec.given.length > 1),
  ("a composite projection", fun c => match c.spec.projection with | .composite _ => true | _ => false),
  ("a batch of several facts", fun c => c.batch.length > 1),
  ("a condition on a given", fun c => !c.conditioned.conditions.isEmpty),
  ("a batch that holds one of the subscription's givens",
    fun c => c.givens.any fun (_, id) => c.batch.any (·.id == id)),
  ("an inverse that cannot be reordered", fun c => (inverses c.spec).any fun i => (reorderChecked i).isNone),
  ("a reuse that jinaga.js's invertSpecification brings into scope, and renaming first does not", fun c =>
    let redeclared (s : Specification) := match invertSpecification s with
      | .ok is => is.any fun i => redeclares [] (i.given :: i.matchList)
      | .error _ => false
    redeclared c.spec && !redeclared (withDistinctLabels c.spec))]


/-! ## Feed vectors -/

/-- Results with child specifications', as sets at every depth: each result's
child results sorted by `Result.key`, without repeats, and so the results. -/
partial def resultsToJson (rs : List Result) : Json :=
  let sorted := (rs.map fun r => (r.key, r)).mergeSort (fun a b => a.1 ≤ b.1)
  let unique := sorted.foldr (fun x acc => if acc.any (·.1 == x.1) then acc else x :: acc) []
  Json.arr (unique.map fun (_, .mk row cs) =>
    Json.mkObj [("row", rowToJson row), ("children", Json.arr (cs.map resultsToJson).toArray)]).toArray

/-! ## How many partial feeds the walk builds

The walk (`levelWalk`, `negWalk`, `projectionWalk`, `Walk.lean`) counted: one
for each partial feed it builds, `P ++ level [m]` at each match of a level, the
excluding feed `Q ++ level ns` at each negative condition it visits, and the
filtered feed `addLast …` at each filtered branch it enters. A port counts the
same (`built`, `ports/typescript/feed-builder.ts`), so a walk that builds
every partial feed and then filters (`buildFeeds`) fails the vector. -/

mutual
  partial def levelBuilt (k : List Match → Nat) (kg : Bool) (P : List Match) : List Match → Nat
    | [] => k P
    | m :: rest => 1 + negBuilt (fun Q => levelBuilt k kg Q rest) (kg || deepWalks rest) (P ++ level [m]) (negativesOf [m])

  partial def negBuilt (k : List Match → Nat) (kg : Bool) (Q : List Match) : List (List Match) → Nat
    | [] => k Q
    | ns :: rest =>
      let after := kg || rest.any deepWalks
      let E := Q ++ level ns
      1 + (if walksSuccessor Q || after then 1 + negBuilt k kg (addLast (.existential false (level ns)) Q) rest else 0) +
        ((negativesOf ns).map fun ns' =>
          if walksSuccessor E || after || deepWalks ns' then levelBuilt (fun Q' => negBuilt k kg Q' rest) after E ns' else 0).sum
end

partial def projectionBuilt (p : Projection) (P : List Match) : Nat :=
  (p.children.map fun (ms, q) =>
    if walksSuccessor P || deepWalks ms || projectionGrows q then levelBuilt (projectionBuilt q) (projectionGrows q) P ms
    else 0).sum

/-- How many partial feeds the walk of `s` builds. -/
def walkBuilt (s : Specification) : Nat :=
  levelBuilt (projectionBuilt s.projection) (projectionGrows s.projection) [] s.matchList

def feedVector (c : FeedCase) : Json :=
  let env := c.env
  -- A port renames reused labels before it builds feeds (jinaga/jinaga-spec#71).
  let s := withDistinctLabels c.spec
  let renamed := if describeSpecification s == describeSpecification c.spec then []
    else [("renamed", inverseToJson s)]
  let nested := if c.spec.projection.children.isEmpty then []
    else [("nestedResults", resultsToJson (c.spec.readsOf c.graph env))]
  -- The other order (jinaga-spec#156): whether its feeds have the same keys,
  -- cut at what each condition depends on and cut as written.
  let keys (build : Specification → List Specification) (s : Specification) :=
    (build (withDistinctLabels s)).map Specification.feedKey
  let reordered := match c.reordered with
    | none => []
    | some t => [("reordered", specificationToJson t), ("reorderedText", Json.str (describeSpecification t)),
      ("reorderedSameKeys", Json.bool (sameSet (keys dependentFeeds c.spec) (keys dependentFeeds t))),
      ("reorderedSameKeysAsWritten", Json.bool (sameSet (keys buildFeeds c.spec) (keys buildFeeds t))),
      ("reorderedSameKeysCanon", Json.bool (sameSet (keys canonFeeds c.spec) (keys canonFeeds t))),
      ("reorderedIsWriting", Json.bool (c.spec.isWritingOf t))]
  -- The same read with its conditions on other matches (option B): whether
  -- its feeds have the same keys, placed and cut at what each condition
  -- depends on, and cut there unplaced.
  let moved := match c.moved with
    | none => []
    | some t => [("moved", specificationToJson t), ("movedText", Json.str (describeSpecification t)),
      ("movedSameKeys", Json.bool (sameSet (keys placedFeeds c.spec) (keys placedFeeds t))),
      ("movedSameKeysUnplaced", Json.bool (sameSet (keys dependentFeeds c.spec) (keys dependentFeeds t))),
      ("movedSameKeysCanon", Json.bool (sameSet (keys canonFeeds c.spec) (keys canonFeeds t))),
      ("movedIsWriting", Json.bool (c.spec.isWritingOf t)),
      ("movedIsReorder", Json.bool (c.spec.isReorderOf t))]
  -- Other orders of the read apart (jinaga-spec#156, `dependentReadKeys_reorders`).
  let readKeys := fun s => (dependentFeeds s).map Specification.readKey
  let reorderings := if !c.spec.isApart then [] else [("reorderings", Json.arr (c.spec.reorderings.map fun t =>
    Json.mkObj [("specification", specificationToJson t), ("text", Json.str (describeSpecification t)),
      ("apart", Json.bool t.isApart), ("reorderOf", Json.bool (c.spec.isReorderOf t)),
      ("sameReadKeys", Json.bool (sameSet (readKeys c.spec) (readKeys t))),
      ("sameReadKeysAsWritten", Json.bool (sameSet ((buildFeeds c.spec).map Specification.readKey)
        ((buildFeeds t).map Specification.readKey)))]).toArray)]
  let rewritten := match c.rewritten with
    | none => []
    | some t => [("rewritten", specificationToJson t), ("rewrittenText", Json.str (describeSpecification t)),
      ("rewrittenSameKeysCanon", Json.bool (sameSet (keys canonFeeds c.spec) (keys canonFeeds t))),
      ("rewrittenIsWriting", Json.bool (c.spec.isWritingOf t))]
  Json.mkObj [
    ("name", c.name),
    ("description", c.description),
    ("source", c.source),
    ("specification", specificationToJson c.spec),
    ("text", describeSpecification c.spec),
    ("rowLabels", Json.arr (c.spec.projection.labels.map Json.str).toArray),
    ("givens", Json.mkObj (c.givens.map fun (n, id) => (n, Json.num id))),
    ("graph", Json.arr (c.graph.map factToJson).toArray),
    ("expected", Json.mkObj (renamed ++ [
      ("feeds", Json.arr ((buildFeeds s).map inverseToJson).toArray),
      ("dependentFeeds", Json.arr ((dependentFeeds s).map inverseToJson).toArray),
      ("ownFeeds", Json.arr ((ownFeeds s).map inverseToJson).toArray),
      ("placedFeeds", Json.arr ((placedFeeds s).map inverseToJson).toArray),
      ("canonFeeds", Json.arr ((canonFeeds s).map inverseToJson).toArray),
      ("built", Lean.toJson (walkBuilt s)),
      ("hosted", Json.bool (isHostedDeep c.spec)),
      ("delivered", Json.arr (((delivered s c.graph env).eraseDups.mergeSort (· ≤ ·)).map fun (id : FactId) => Json.num id).toArray),
      ("reached", Json.arr ((((c.spec.withholdForm.reached c.graph env).eraseDups).mergeSort (· ≤ ·)).map fun (id : FactId) => Json.num id).toArray),
      ("withholds", let r := c.spec.withholdForm.reached c.graph env
        Json.mkObj [("feeds", Json.bool (withholdsOn (buildFeeds s) c.graph env r.contains)),
          ("dependentFeeds", Json.bool (withholdsOn (dependentFeeds s) c.graph env r.contains)),
          ("ownFeeds", Json.bool (withholdsOn (ownFeeds s) c.graph env r.contains)),
          ("feedFormFeeds", Json.bool (withholdsOn c.spec.feedForm.feeds c.graph env r.contains))]),
      ("withholdSends", let ids := (fun (Fs : List Specification) =>
          Json.arr (((deliver Fs c.graph env).eraseDups.mergeSort (· ≤ ·)).map fun (id : FactId) => Json.num id).toArray)
        Json.mkObj [("feeds", ids (buildFeeds s)), ("dependentFeeds", ids (dependentFeeds s)), ("ownFeeds", ids (ownFeeds s)),
          ("feedFormFeeds", ids c.spec.feedForm.feeds)]),
      ("withholdChecks", let t := c.spec.withholdForm
        Json.mkObj [("feeds", Json.bool (withholdChecks t (buildFeeds t))),
          ("dependentFeeds", Json.bool (withholdChecks t (dependentFeeds t))),
          ("ownFeeds", Json.bool (withholdChecks t (ownFeeds t)))]),
      ("withholdLeak", Json.bool (withholdLeaks.contains c.name)),
      ("permitted", Json.arr ((((c.spec.withholdForm.permitted c.graph env).eraseDups).mergeSort (· ≤ ·)).map fun (id : FactId) => Json.num id).toArray),
      ("grantFeeds", Json.arr (c.spec.grantFeeds.map inverseToJson).toArray),
      ("grantsBefore", Json.bool c.spec.withholdForm.isGrantsBefore),
      ("grantsOutside", Json.bool c.spec.withholdForm.isGrantsOutside),
      ("withholdPChecks", Json.bool (withholdPChecks c.spec.withholdForm c.spec.grantFeeds)),
      ("grantSends", Json.arr (((deliver c.spec.grantFeeds c.graph env).eraseDups.mergeSort (· ≤ ·)).map fun (id : FactId) => Json.num id).toArray),
      ("withholdsP", let t := c.spec.withholdForm
        Json.mkObj [("feedFormFeeds", Json.bool (withholdsPOn t c.spec.feedForm.feeds c.graph env (fun _ => false))),
          ("grantFeeds", Json.bool (withholdsPOn t c.spec.grantFeeds c.graph env (fun _ => false)))]),
      ("results", rowsToJson (c.spec.read c.graph env))] ++ nested ++ reordered ++ moved ++ rewritten ++ reorderings))]

/-- Random specifications shaped like an application's, each with a graph on
which every one of at least three levels delivers a fact, from a fixed seed. -/
def randomFeedCases (count : Nat) (gen : Gen Specification := genFeedSpec) (seed : Nat := 11)
    (pfx : String := "random") : List FeedCase := Id.run do
  let mut st : StdGen × Nat := (mkStdGen seed, 0)
  let mut out : List FeedCase := []
  for _ in [0:4000] do
    if out.length ≥ count then break
    let (s, g) := gen.run st
    st := g
    let ((G, env), g) := (do
      let G ← genFeedGraph s 8
      return (G, ← genEnv s G) : Gen (Graph × Env)).run st
    st := g
    -- Every level delivers something: the results, the facts that exclude
    -- some, and the facts that cancel those.
    let results := s.read G env
    let feeds := buildFeeds s
    let missed := feeds.length ≥ 3 && feeds.all fun f => !(f.tuples G env).isEmpty
    -- A port refuses a specification that is not `ConnectedDescendants`.
    if !results.isEmpty && missed && isConnectedDeep s then
      out := out ++ [{ name := s!"{pfx}-{out.length + 1}"
                       description := "A random specification shaped like an application's, and a graph on which each of its levels delivers a fact."
                       source := s!"lake exe vectors, seed {seed}"
                       spec := s, givens := s.given.map fun l => (l.name, (env l.name).getD 0), graph := G }]
  return out

/-- What the feed vectors must show between them. -/
def feedCoverage : List (String × (FeedCase → Bool)) := [
  ("a notExists condition", fun c => anyConditionIn (fun | .existential false _ => true | _ => false) c.spec.matchList),
  ("a notExists condition inside another",
    fun c => anyConditionIn (fun | .existential false ms => anyConditionIn (fun | .existential false _ => true | _ => false) ms | _ => false) c.spec.matchList),
  ("an exists condition inside a notExists",
    fun c => anyConditionIn (fun | .existential false ms => anyConditionIn (fun | .existential true _ => true | _ => false) ms | _ => false) c.spec.matchList),
  ("several givens", fun c => c.spec.given.length > 1),
  ("a composite projection", fun c => match c.spec.projection with | .composite _ => true | _ => false),
  ("a feed that is dropped", fun c => (buildFeeds c.spec).isEmpty),
  ("a child specification", fun c => !c.spec.projection.children.isEmpty),
  ("a child specification of a child specification",
    fun c => c.spec.projection.children.any fun (_, q) => !q.children.isEmpty),
  ("a notExists condition inside a child specification",
    fun c => c.spec.projection.children.any fun (ms, _) =>
      anyConditionIn (fun | .existential false _ => true | _ => false) ms),
  ("a child specification of an entity a notExists excludes",
    fun c => !c.spec.projection.children.isEmpty &&
      anyConditionIn (fun | .existential false _ => true | _ => false) c.spec.matchList)]


/-! ## Renaming vectors -/

def distinctLabelsVector (c : DistinctLabelsCase) : Json :=
  let s := withDistinctLabels c.spec
  Json.mkObj [
    ("name", c.name),
    ("description", c.description),
    ("source", c.source),
    ("specification", specificationToJson c.spec),
    ("text", describeSpecification c.spec),
    ("wellFormed", isWellFormedDeep c.spec),
    ("connected", isConnectedDeep c.spec),
    ("distinctLabels", isDistinctLabelsDeep c.spec),
    ("expected", Json.mkObj [
      ("specification", specificationToJson s),
      ("text", describeSpecification s),
      ("unchanged", describeSpecification s == describeSpecification c.spec),
      ("connected", isConnectedDeep s)])]

/-- What the renaming vectors must show between them (jinaga/jinaga-spec#71). -/
def distinctLabelsCoverage : List String := [
  "sibling-conditions-share-a-name", "condition-and-later-match-share-a-name", "sibling-children-share-a-name",
  "repeated-reserved-name", "candidate-taken", "repeated-label-with-next", "repeated-label-without-next",
  "nothing-repeated", "two-chains-share-a-name", "given-condition-shares-a-name"]

/-- The theorems of `Proofs/DistinctLabels.lean`, on each case. -/
def checkDistinctLabels (c : DistinctLabelsCase) : IO Unit := do
  let s := withDistinctLabels c.spec
  -- `withDistinctLabels_distinct`
  unless isDistinctLabelsDeep s do
    throw <| IO.userError s!"distinct-labels case {c.name}: the renamed specification repeats a label"
  if isWellFormedDeep c.spec then
    -- `withDistinctLabels_descendants_wellFormed`
    unless isWellFormedDeep s do
      throw <| IO.userError s!"distinct-labels case {c.name}: the renamed specification is not well formed"
    -- `withDistinctLabels_eq_self_of_wellFormed`
    if feedReady c.spec != (describeSpecification s == describeSpecification c.spec) then
      throw <| IO.userError s!"distinct-labels case {c.name}: renamed exactly when it repeats no label, or not"

/-! ## Chain vectors (jinaga-spec#165, T1 and T2) -/

/-- What a mutant of the chain rule changes. Each is a plausible wrong
rule; some case of `chainCases` (`polar` false) or `polarCases` (`polar`
true) must decide it otherwise (`checkChainCases`). Dropping the requirement
that an existential condition name only its host (clause 2), keeping that it
have a match, is not among them: it changes nothing (`chain_freeLabels`). -/
structure ChainMutant where
  /-- The rule is the polar chain's (clause 3'), not the chain's. -/
  polar : Bool := false
  childMayJoinGiven : Bool := false
  joinAnyEarlier : Bool := false
  pathAnywhere : Bool := false
  noClause3 : Bool := false
  negativesOnly : Bool := false
  positivesOnly : Bool := false
  negativeFirst : Bool := false
  positiveFirst : Bool := false
  flattenedNegatives : Bool := false
  emptyExistential : Bool := false
  lastEnclosing : Bool := false
  beforeReduction : Bool := false

/-- The chain rule with a mutant's change, on a level whose first match may
join `targets`, after the matches `earlier` of the level. -/
partial def mutantMatches (mu : ChainMutant) (targets earlier : List Name) : List Match → Bool
  | [] => true
  | .mk u cs :: rest =>
    let ps := pathsOf cs
    let allowed := if mu.joinAnyEarlier then targets ++ earlier else targets
    let c1 := if mu.pathAnywhere then ps.length == 1 && ps.all (allowed.contains ·.labelRight)
      else match cs with
        | .path pc :: tl => allowed.contains pc.labelRight && (pathsOf tl).isEmpty
        | _ => false
    let es := cs.filterMap fun | .existential e ms => some (e, ms) | .path _ => none
    let pos := (es.filter (·.1)).length
    -- The negative conditions of the match, and, `flattenedNegatives`, of the
    -- matches its positive conditions lift into its level.
    let neg := (es.filter (!·.1)).length + if mu.flattenedNegatives then
      ((es.filter (·.1)).flatMap fun (_, ms) => ms.flatMap fun m => m.conditions.filter fun
        | .existential false _ => true | _ => false).length else 0
    let order := es.map (·.1)
    let c3 := mu.noClause3 ||
      if mu.negativesOnly then neg ≤ 1
      else if mu.positivesOnly then pos ≤ 1
      else if mu.polar then pos ≤ 1 && neg ≤ 1 &&
        (!mu.negativeFirst || order != [true, false]) && (!mu.positiveFirst || order != [false, true])
      else es.length ≤ 1
    let c2 := es.all fun (e, ms) => (mu.emptyExistential || !ms.isEmpty) &&
      (Condition.existential e ms).freeLabels.all (· == u.name) && mutantMatches mu [u.name] [] ms
    c1 && c2 && c3 && mutantMatches mu [u.name] (earlier ++ [u.name]) rest

partial def mutantProjection (mu : ChainMutant) (givens enc last : List Name) (p : Projection) : Bool :=
  p.children.all fun (ms, q) =>
    let t := if mu.lastEnclosing then last else childTargets givens enc
    let t := if mu.childMayJoinGiven then t ++ givens else t
    let names := ms.map (·.unknown.name)
    mutantMatches mu t [] ms && mutantProjection mu givens (enc ++ names) (if names.isEmpty then last else [names.getLast!]) q

def mutantIsChain (mu : ChainMutant) (c : ConditionedSpecification) : Bool :=
  let s := if mu.beforeReduction then c.spec else reduceGivenConditions (givenConditionsLabel c) c
  let gs := s.given.map (·.name)
  let names := s.matchList.map (·.unknown.name)
  mutantMatches mu gs [] s.matchList && mutantProjection mu gs names (if names.isEmpty then gs else [names.getLast!]) s.projection

def chainMutants : List (String × ChainMutant) := [
  ("a child's first match may join a given", { childMayJoinGiven := true }),
  ("a match may join any earlier match of its level", { joinAnyEarlier := true }),
  ("the path condition may be written after an existential condition", { pathAnywhere := true }),
  ("no limit on a match's existential conditions", { noClause3 := true }),
  ("clause 3 counts negative conditions only (the issue's text)", { negativesOnly := true }),
  ("an existential condition may have no match", { emptyExistential := true }),
  ("a child joins the last match of the level enclosing it (variant B)", { lastEnclosing := true }),
  ("checked before the givens' conditions are reduced", { beforeReduction := true })]

/-- The mutants of clause 3', the polar chain's. -/
def polarMutants : List (String × ChainMutant) := [
  ("the first tier's clause 3: one existential condition", {}),
  ("no limit on a match's existential conditions", { polar := true, noClause3 := true }),
  ("any number of positive conditions (the issue's T2)", { polar := true, negativesOnly := true }),
  ("any number of negative conditions", { polar := true, positivesOnly := true }),
  ("the negative condition must be written first", { polar := true, negativeFirst := true }),
  ("the positive condition must be written first", { polar := true, positiveFirst := true }),
  ("count the negative conditions a positive one lifts into the level", { polar := true, flattenedNegatives := true })]

def chainErrorToJson (e : ChainError) : Json :=
  Json.mkObj [
    ("clause", match e.clause with
      | .joinsBefore => "joinsBefore" | .namesOnlyHost => "namesOnlyHost" | .oneExistential => "oneExistential"
      | .onePerPolarity => "onePerPolarity"),
    ("label", e.label), ("names", Json.arr (e.names.map Json.str).toArray)]

/-- `chainErrors`, or `polarChainErrors` if `polar`. -/
def chainErrorsOf (polar : Bool) (c : ConditionedSpecification) : List ChainError :=
  if polar then c.polarChainErrors else c.chainErrors

def chainVector (polar : Bool) (c : ChainCase) : Json :=
  let s := reduceGivenConditions (givenConditionsLabel c.spec) c.spec
  Json.mkObj [
    ("name", c.name), ("description", c.description), ("source", c.source),
    ("specification", conditionedToJson c.spec), ("text", describeConditioned c.spec),
    ("reduced", specificationToJson s),
    (if polar then "polarChain" else "chain", (chainErrorsBy polar s).isEmpty), ("apart", s.isApart),
    ("writtenEqualsCanonical", !c.differs),
    ("renamed", specificationToJson (withDistinctLabels s)),
    ("errors", Json.arr (c.errors.map chainErrorToJson).toArray)]

/-- The theorems of `Proofs/Chain.lean` and `Proofs/ChainFeeds.lean` on each
case, and each mutant of the rule caught by some case: the chain's
(`polar` false) or the polar chain's. -/
def checkChainCases (polar : Bool) (cases : List ChainCase) (mutants : List (String × ChainMutant))
    (clauses : List ChainClause) : IO Unit := do
  for cl in clauses do
    unless cases.any (·.errors.any (·.clause == cl)) do
      throw <| IO.userError s!"no chain vector breaks {repr cl}"
  for c in cases do
    let s := reduceGivenConditions (givenConditionsLabel c.spec) c.spec
    let tier := fun t => (chainErrorsBy polar t).isEmpty
    unless chainErrorsOf polar c.spec == c.errors do
      throw <| IO.userError s!"chain case {c.name}: the refusals are not the case's"
    unless mutantIsChain { polar } c.spec == tier s do
      throw <| IO.userError s!"chain case {c.name}: the unmutated rule decides it otherwise"
    let keys := fun (fs : List Specification) => fs.map Specification.readKey
    if (keys (buildFeeds s) != keys (canonFeeds s)) != c.differs then
      throw <| IO.userError s!"chain case {c.name}: the feeds cut as written are canonical: {!c.differs}, not as the case says"
    if tier s && !s.isApart then
      -- `polarChain_tier_renamed`: renamed apart, it is in the tier, apart.
      let t := withDistinctLabels s
      unless tier t && t.isApart && keys (buildFeeds t) == keys (canonFeeds s) do
        throw <| IO.userError s!"chain case {c.name}: renamed apart, it is not in the tier apart with the canonical keys"
    if tier s && s.isApart then
      -- `chain_canonFeeds` and `chain_bridged`.
      unless (buildFeeds s).map describeSpecification == (canonFeeds s).map describeSpecification do
        throw <| IO.userError s!"chain case {c.name}: the feeds cut as written are not canonical"
      unless isBridged s do
        throw <| IO.userError s!"chain case {c.name} has a product feed"
      -- `Specification.inCanonOrder_chainBy`.
      unless describeSpecification s.inCanonOrder == describeSpecification s.positivesLast do
        throw <| IO.userError s!"chain case {c.name}: in canonical order it is not as written, positives last"
      -- Argued, not proved (docs/findings.md): on a chain, cutting each
      -- excluding feed at what its condition depends on cuts it as written.
      unless (dependentFeeds s).map describeSpecification == (buildFeeds s).map describeSpecification do
        throw <| IO.userError s!"chain case {c.name}: the dependent feeds differ from the feeds as written"
    -- `isChain_polar`.
    if isChain s && !isPolarChain s then
      throw <| IO.userError s!"chain case {c.name} is a chain and not a polar chain"
  for (label, mu) in mutants do
    let catches := cases.filter fun c =>
      mutantIsChain mu c.spec != (chainErrorsBy polar (reduceGivenConditions (givenConditionsLabel c.spec) c.spec)).isEmpty
    if catches.isEmpty then
      throw <| IO.userError s!"no chain vector catches the mutant \"{label}\""
    IO.println s!"  {if polar then "polar chain" else "chain"} mutant \"{label}\": caught by {catches.map (·.name)}"

/-! ## Gate vectors (jinaga-spec#165, T3) -/

/-- The gate with the given named by the gate in a part of the
specification only: the moved conditions (`conds`), the matches (`body`),
the projection (`proj`). All three is `gateGivenConditions`. -/
def gatePartly (conds body proj : Bool) (c : ConditionedSpecification) : Specification :=
  let x := givenConditionsLabel c
  match c.given.find? (!·.2.isEmpty) with
  | some (g0, _) =>
    let σ := substLabel g0.name x
    { c.spec with
      matchList := .mk { name := x, type := g0.type }
        (.path { rolesLeft := [], labelRight := g0.name, rolesRight := [] } ::
          (if conds then relabelConditions σ c.conditions else c.conditions)) ::
          (if body then relabelMatches σ c.matchList else c.matchList)
      projection := if proj then relabelProjection σ c.projection else c.projection }
  | none => c.spec

/-- The specification with the match after its first, if that match's first
condition joins a given (`anyGiven`) or the given the first match is bound to
(`x = g`), read as joining the first match: the clause 1 exemption, checked
on the reduction or the gate. -/
def afterGateJoins (anyGiven : Bool) (s : Specification) : Specification :=
  match s.matchList with
  | gate :: .mk u (.path pc :: cs) :: ms =>
    let gs := match gate.conditions with
      | .path q :: _ => if anyGiven then s.given.map Label.name else [q.labelRight]
      | _ => []
    if gs.contains pc.labelRight then
      { s with matchList := gate :: .mk u (.path { pc with labelRight := gate.unknown.name } :: cs) :: ms }
    else s
  | _ => s

/-- A result as text, child specifications' included, to compare two. -/
partial def resultText : Result → String
  | .mk row cs => s!"{row}" ++ "[" ++ ", ".intercalate (cs.map fun rs => "{" ++ ", ".intercalate (rs.map resultText) ++ "}") ++ "]"

/-- A mutant of the third tier: the specification its feeds are built from,
and what it accepts. A case catches it when it decides the case otherwise, or
accepts it while its feeds are a product or, renamed apart and cut as
written, not the canonical ones (`gate_tier`'s conclusion). -/
structure GateMutant where
  normalize : ConditionedSpecification → Specification
  accepts : ConditionedSpecification → Bool

def gateConclusion (s : Specification) : Bool :=
  isBridged s && (buildFeeds (withDistinctLabels s)).map Specification.readKey == (canonFeeds s).map Specification.readKey

def gateMutants : List (String × GateMutant) := [
  ("the checker reads the given as the gate; feeds from the reduction (teach the checkers)",
    { normalize := fun c => reduceGivenConditions (givenConditionsLabel c) c, accepts := (·.isGateChain) }),
  ("the issue's exemption, literally: the reduction, the match after the gate may join its given",
    { normalize := fun c => reduceGivenConditions (givenConditionsLabel c) c,
      accepts := fun c => isChain (afterGateJoins false (reduceGivenConditions (givenConditionsLabel c) c)) }),
  ("the moved conditions name the gate, the matches and projection still the given; the checker reads the given as the gate",
    { normalize := gatePartly true false false, accepts := (·.isGateChain) }),
  ("child specifications still name the given",
    { normalize := gatePartly true true false, accepts := fun c => isChain (gatePartly true true false c) }),
  ("the match after the gate may join any given",
    { normalize := (·.gated), accepts := fun c => isChain (afterGateJoins true c.gated) }),
  ("checked on the reduction (the first tier)",
    { normalize := fun c => reduceGivenConditions (givenConditionsLabel c) c,
      accepts := fun c => isChain (reduceGivenConditions (givenConditionsLabel c) c) })]

def gateVector (c : GateCase) : Json :=
  let s := c.spec.gated
  let reduced := reduceGivenConditions (givenConditionsLabel c.spec) c.spec
  let keys := fun (fs : List Specification) => fs.map Specification.readKey
  Json.mkObj [
    ("name", c.name), ("description", c.description), ("source", c.source),
    ("specification", conditionedToJson c.spec), ("text", describeConditioned c.spec),
    ("gated", specificationToJson s),
    ("gateChain", c.spec.isGateChain), ("apart", s.isApart),
    ("writtenEqualsCanonical", !c.differs),
    ("bridged", isBridged s), ("reducedBridged", isBridged reduced),
    ("keysAsReduced", keys (canonFeeds s) == keys (canonFeeds reduced)),
    ("renamed", specificationToJson (withDistinctLabels s)),
    ("errors", Json.arr (c.errors.map chainErrorToJson).toArray)]

/-- The theorems of `Proofs/Gate.lean` on each case, the first tier's cases
read through the gate, and each mutant of the tier caught by some case. -/
def checkGateCases : IO Unit := do
  for cl in [ChainClause.joinsBefore, .namesOnlyHost, .oneExistential] do
    unless gateCases.any (·.errors.any (·.clause == cl)) do
      throw <| IO.userError s!"no gate vector breaks {repr cl}"
  let keys := fun (fs : List Specification) => fs.map Specification.readKey
  for c in gateCases do
    let s := c.spec.gated
    -- The mutants' restatement of the gate is the gate.
    unless describeSpecification (gatePartly true true true c.spec) == describeSpecification s do
      throw <| IO.userError s!"gate case {c.name}: gatePartly true true true is not gateGivenConditions"
    -- Checked, not proved: the gate keeps the reduction's results, child
    -- specifications' included, at every prefix of the case's graph.
    let reducedSpec := reduceGivenConditions (givenConditionsLabel c.spec) c.spec
    for k in List.range (c.graph.length + 1) do
      let gr := c.graph.take k
      let env := s.bindGivens (List.range s.given.length)
      unless (s.readsOf gr env).map resultText == (reducedSpec.readsOf gr env).map resultText do
        throw <| IO.userError s!"gate case {c.name}: through the gate, other results on the first {k} facts"
    unless c.spec.gateChainErrors == c.errors do
      throw <| IO.userError s!"gate case {c.name}: the refusals are not the case's"
    unless c.spec.given.any (!·.2.isEmpty) do
      throw <| IO.userError s!"gate case {c.name} has no condition on a given"
    if (keys (buildFeeds s) != keys (canonFeeds s)) != c.differs then
      throw <| IO.userError s!"gate case {c.name}: the feeds cut as written are canonical: {!c.differs}, not as the case says"
    -- Checked, not proved: the gate keeps the reduction's feed keys.
    let reduced := reduceGivenConditions (givenConditionsLabel c.spec) c.spec
    unless keys (canonFeeds s) == keys (canonFeeds reduced) do
      throw <| IO.userError s!"gate case {c.name}: the gate changes the feeds' keys"
    -- `gate_tier`, from the client's one check.
    if c.spec.inGateTier && !gateConclusion s then
      throw <| IO.userError s!"gate case {c.name}: renamed apart, a chain whose feeds are a product or not canonical"
    if c.spec.isGateChain && s.isApart then
      unless (buildFeeds s).map describeSpecification == (canonFeeds s).map describeSpecification do
        throw <| IO.userError s!"gate case {c.name}: the feeds cut as written are not canonical"
  -- `gateChain_of_chain`: without conditions on the givens, the third tier is the first.
  for c in chainCases do
    if c.spec.given.all (·.2.isEmpty) && c.spec.isGateChain != isChain c.spec.spec then
      throw <| IO.userError s!"chain case {c.name}: through the gate, decided otherwise"
  for (label, mu) in gateMutants do
    let catches := gateCases.filter fun c =>
      mu.accepts c.spec != c.spec.isGateChain || (mu.accepts c.spec && !gateConclusion (mu.normalize c.spec))
    if catches.isEmpty then
      throw <| IO.userError s!"no gate vector catches the mutant \"{label}\""
    IO.println s!"  gate mutant \"{label}\": caught by {catches.map (·.name)}"

/-! ## Context-chain vectors (jinaga-spec#165, T4) -/

/-- What a mutant of the context-chain rule changes. Each is a plausible
wrong rule; some case of `contextChainCases` must decide it otherwise
(`checkContextChainCases`). -/
structure ContextMutant where
  laterJoinsContext : Bool := false
  keyGate : Bool := false
  repeatedPath : Bool := false
  pathFirst : Bool := false
  onePath : Bool := false
  hostOnly : Bool := false
  childNoContext : Bool := false
  noClause3 : Bool := false
  oneExistential : Bool := false
  conditionJoinsContext : Bool := false
  laterJoinsContextOnly : Bool := false
  shallow : Bool := false
  /-- The sixth tier's rule: a later match joins an earlier match of its
  level and may join anything in scope, and an existential condition may
  name the earlier matches of its host's level. -/
  forks : Bool := false
  /-- With `forks`, an existential condition names only its host and the
  context, not the earlier matches of its host's level. -/
  conditionNoEarlier : Bool := false
  /-- With `forks`, a later match makes no join beyond its targets. -/
  laterNoExtra : Bool := false
  /-- With `forks`, a later match joins an earlier match of its own level,
  not a match of its context (T6 as first stated). -/
  laterOwnLevel : Bool := false

/-- The context-chain rule with a mutant's change, on a level whose context
is `ctx`, whose next match joins one of `targets` and may join `extra`, after
the matches `earlier` of the level, the givens `gs`. -/
partial def ctxMutantMatches (mu : ContextMutant) (gs ctx extra targets earlier : List Name) : List Match → Bool
  | [] => true
  | .mk u cs :: rest =>
    let ps := pathsOf cs
    let c1 := ps.any (targets.contains ·.labelRight) &&
      ps.all (fun pc => targets.contains pc.labelRight || extra.contains pc.labelRight) &&
      (mu.repeatedPath || decide ps.Nodup) && (!mu.onePath || ps.length == 1) &&
      (!mu.pathFirst || (cs.dropWhile (·.isPath)).all (!·.isPath))
    let es := cs.filterMap fun | .existential e ms => some (e, ms) | .path _ => none
    let c3 := mu.noClause3 || (if mu.oneExistential then es.length ≤ 1
      else (es.filter (·.1)).length ≤ 1 && (es.filter (!·.1)).length ≤ 1)
    let inner := (if mu.hostOnly then [] else ctx) ++
      (if mu.keyGate || (mu.forks && !mu.conditionNoEarlier) then earlier else []) ++ [u.name]
    let c2 := es.all fun (e, ms) => !ms.isEmpty && (Condition.existential e ms).freeLabels.all inner.contains &&
      (mu.shallow || ctxMutantMatches mu gs inner inner (if mu.conditionJoinsContext then inner else [u.name]) [] ms)
    let scope := earlier ++ [u.name]
    let ctxMatches := if mu.laterOwnLevel then [] else ctx.filter (!gs.contains ·)
    c1 && c2 && c3 && ctxMutantMatches mu gs ctx
      (if mu.forks then (if mu.laterNoExtra then [] else ctx ++ scope) else if mu.laterJoinsContext then ctx else [])
      ((if mu.laterJoinsContextOnly then ctx else []) ++ (if mu.forks then ctxMatches ++ scope else [u.name])) scope rest

partial def ctxMutantProjection (mu : ContextMutant) (givens enc : List Name) (p : Projection) : Bool :=
  p.children.all fun (ms, q) =>
    let ctx := givens ++ enc
    ctxMutantMatches mu givens ctx (if mu.childNoContext then [] else ctx) (childTargets givens enc) [] ms &&
      ctxMutantProjection mu givens (enc ++ ms.map (·.unknown.name)) q

def ctxMutantIsContextChain (mu : ContextMutant) (c : ConditionedSpecification) : Bool :=
  let s := reduceGivenConditions (givenConditionsLabel c) c
  let gs := s.given.map (·.name)
  ctxMutantMatches mu gs gs gs gs [] s.matchList && ctxMutantProjection mu gs (s.matchList.map (·.unknown.name)) s.projection

def contextChainMutants : List (String × ContextMutant) := [
  ("a later match may join the context", { laterJoinsContext := true }),
  ("an existential condition may join an earlier match of its host's level (the key gate)", { keyGate := true }),
  ("a path condition may be written twice", { repeatedPath := true }),
  ("the path conditions must be written first (T1)", { pathFirst := true }),
  ("a match has one path condition (T1)", { onePath := true }),
  ("an existential condition joins its host only (T1)", { hostOnly := true }),
  ("a child joins only what it may join first", { childNoContext := true }),
  ("no limit on a match's existential conditions", { noClause3 := true }),
  ("at most one existential condition on a match (T1)", { oneExistential := true })]

/-- The fifth tier's mutants, each with whether it accepts a specification
whose feeds or levels are a product (`contextChains_tier` rules it out). -/
def severalMutants : List (String × ContextMutant × Bool) := [
  ("at most one existential condition of each polarity on a match (T4)", {}, false),
  ("an existential condition's first match may join the context instead of its host",
    { noClause3 := true, conditionJoinsContext := true }, true),
  ("a later match may join the context instead of the match before it",
    { noClause3 := true, laterJoinsContextOnly := true }, true),
  ("an existential condition's level is not checked", { noClause3 := true, shallow := true }, true)]

/-- The sixth tier's mutants, each with whether it accepts a specification
whose feeds or levels are a product (`forked_tier` rules it out). -/
def forkMutants : List (String × ContextMutant × Bool) := [
  ("a later match joins the match before it only (T5)", { noClause3 := true }, false),
  ("a later match may join a given instead of a match in scope",
    { noClause3 := true, forks := true, laterJoinsContextOnly := true }, true),
  ("a later match joins an earlier match of its own level, not a match of its context",
    { noClause3 := true, forks := true, laterOwnLevel := true }, false),
  ("an existential condition's first match may join anything in scope instead of its host",
    { noClause3 := true, forks := true, conditionJoinsContext := true }, true),
  ("an existential condition's level is not checked", { noClause3 := true, forks := true, shallow := true }, true),
  ("an existential condition names only its host and the context",
    { noClause3 := true, forks := true, conditionNoEarlier := true }, false),
  ("a later match makes no join beyond its targets", { noClause3 := true, forks := true, laterNoExtra := true }, false),
  ("a path condition may be written twice", { noClause3 := true, forks := true, repeatedPath := true }, false)]

/-- Each match's existential conditions written in the reverse order, at
every depth: another writing of the same read. -/
partial def reverseMatches (ms : List Match) : List Match :=
  ms.map fun (.mk u cs) => .mk u ((cs.filter (·.isPath)) ++ (cs.filterMap fun
    | .existential e ns => some (Condition.existential e (reverseMatches ns))
    | .path _ => none).reverse)

partial def reverseProjection : Projection → Projection
  | .composite cs => .composite (cs.map fun
    | .specification n ms p => .specification n (reverseMatches ms) (reverseProjection p)
    | c => c)
  | p => p

def reversedSpec (s : Specification) : Specification :=
  { s with matchList := reverseMatches s.matchList, projection := reverseProjection s.projection }

/-- Every feed of a writing, renamed apart and cut as written, is joined. -/
def linkedFeeds (s : Specification) : Bool := (buildFeeds (withDistinctLabels s)).all fun f => isLinked (level f.matchList)

/-- The keys of a writing's feeds, renamed apart and cut as written, as a set. -/
def writtenKeySet (s : Specification) : List (Option (List Label × List Label × List Nat)) :=
  ((buildFeeds (withDistinctLabels s)).map Specification.readKey).eraseDups

def contextChainVector (c : ContextChainCase) : Json :=
  let s := reduceGivenConditions (givenConditionsLabel c.spec) c.spec
  let sameKeys := fun (a b : List (Option (List Label × List Label × List Nat))) => a.all b.contains && b.all a.contains
  Json.mkObj [
    ("name", c.name), ("description", c.description), ("source", c.source),
    ("specification", conditionedToJson c.spec), ("text", describeConditioned c.spec),
    ("reduced", specificationToJson s),
    ("contextChain", isContextChain s), ("apart", s.isApart),
    ("sorted", specificationToJson s.sortPaths),
    ("writtenEqualsCanonical", c.written), ("sortedEqualsCanonical", c.sorted),
    ("renamed", specificationToJson (withDistinctLabels s)),
    ("errors", Json.arr (c.errors.map chainErrorToJson).toArray),
    ("several", isContextChainBy true s),
    ("severalErrors", Json.arr ((contextChainErrorsBy true s).map chainErrorToJson).toArray),
    ("linked", linkedFeeds s), ("productFree", isProductFree s),
    ("reversed", specificationToJson (reversedSpec s)), ("reversedLinked", linkedFeeds (reversedSpec s)),
    ("reversedKeysEqual", sameKeys (writtenKeySet s) (writtenKeySet (reversedSpec s))),
    ("forked", isForked s),
    ("forkErrors", Json.arr ((forkErrors s).map chainErrorToJson).toArray),
    ("rooted", isRootedDeep (withDistinctLabels s)),
    ("feedSizes", Json.arr ((buildFeeds (withDistinctLabels s)).map (Json.num ·.matchList.length)).toArray),
    ("dependentFeedSizes", Json.arr ((buildFeedsBy .dependent (withDistinctLabels s)).map (Json.num ·.matchList.length)).toArray)]

/-- The theorems of `Proofs/ContextChain.lean` and
`Proofs/ContextChainFeeds.lean` on each case, and each mutant of the rule
caught by some case. -/
def checkContextChainCases : IO Unit := do
  for cl in [ChainClause.joinsBefore, .namesOnlyHost, .onePerPolarity] do
    unless contextChainCases.any (·.errors.any (·.clause == cl)) do
      throw <| IO.userError s!"no context-chain vector breaks {repr cl}"
  unless contextChainCases.any (fun c => !c.written && c.sorted) do
    throw <| IO.userError "no context-chain vector needs its path conditions sorted"
  for c in contextChainCases do
    let s := reduceGivenConditions (givenConditionsLabel c.spec) c.spec
    let feeds := fun (fs : List Specification) => fs.map describeSpecification
    let keys := fun (fs : List Specification) => fs.map Specification.readKey
    unless c.spec.contextChainErrors == c.errors do
      throw <| IO.userError s!"context-chain case {c.name}: the refusals are not the case's"
    unless ctxMutantIsContextChain {} c.spec == isContextChain s do
      throw <| IO.userError s!"context-chain case {c.name}: the unmutated rule decides it otherwise"
    unless (feeds (buildFeeds s) == feeds (canonFeeds s)) == c.written do
      throw <| IO.userError s!"context-chain case {c.name}: the feeds cut as written are canonical: {!c.written}"
    unless (feeds (buildFeeds s.sortPaths) == feeds (canonFeeds s)) == c.sorted do
      throw <| IO.userError s!"context-chain case {c.name}: the feeds sorted are canonical: {!c.sorted}"
    -- `Specification.sortPaths_idem`
    unless describeSpecification s.sortPaths.sortPaths == describeSpecification s.sortPaths do
      throw <| IO.userError s!"context-chain case {c.name}: sorting twice is not sorting once"
    if isPolarChain s then
      -- `Specification.ChainBy.contextChain`, `Specification.ChainBy.sortPaths`
      unless isContextChain s && describeSpecification s.sortPaths == describeSpecification s.positivesLast do
        throw <| IO.userError s!"context-chain case {c.name}: a chain that is not a context chain, sorted its positive conditions last"
    if isContextChain s && s.isApart then
      -- `contextChain_canonFeeds`, `contextChain_bridged`
      unless c.sorted && isBridged s do
        throw <| IO.userError s!"context-chain case {c.name}: sorted, the feeds are not canonical, or one is a product"
    if isContextChain s && !s.isApart then
      -- `contextChain_tier_renamed`
      let t := withDistinctLabels s
      unless isContextChain t && t.isApart && keys (buildFeeds t.sortPaths) == keys (canonFeeds s) do
        throw <| IO.userError s!"context-chain case {c.name}: renamed apart, not a context chain apart with the canonical keys"
  for (label, mu) in contextChainMutants do
    let catches := contextChainCases.filter fun c =>
      ctxMutantIsContextChain mu c.spec != isContextChain (reduceGivenConditions (givenConditionsLabel c.spec) c.spec)
    if catches.isEmpty then
      throw <| IO.userError s!"no context-chain vector catches the mutant \"{label}\""
    IO.println s!"  context-chain mutant \"{label}\": caught by {catches.map (·.name)}"
  -- The fifth tier (`contextChains_tier`, `contextChains_tier_renamed`): of a
  -- context chain with several conditions apart, every feed cut as written is
  -- joined, in this writing and in its conditions reversed, and no level is a
  -- product. Its clause-3 refusals are the fourth tier's, and only they go.
  unless contextChainCases.any (fun c =>
      let s := reduceGivenConditions (givenConditionsLabel c.spec) c.spec
      isContextChainBy true s && !isContextChain s &&
        !((writtenKeySet s).all (writtenKeySet (reversedSpec s)).contains && (writtenKeySet (reversedSpec s)).all (writtenKeySet s).contains)) do
    throw <| IO.userError "no context-chain vector writes several conditions whose order changes the feeds"
  for c in contextChainCases do
    let s := reduceGivenConditions (givenConditionsLabel c.spec) c.spec
    unless contextChainErrorsBy true s == c.errors.filter (·.clause != .onePerPolarity) do
      throw <| IO.userError s!"context-chain case {c.name}: the fifth tier's refusals are not the fourth's but clause 3"
    unless ctxMutantIsContextChain { noClause3 := true } c.spec == isContextChainBy true s do
      throw <| IO.userError s!"context-chain case {c.name}: the unmutated fifth tier decides it otherwise"
    if isContextChainBy true s && s.isApart then
      unless linkedFeeds s && linkedFeeds (reversedSpec s) && isProductFree s &&
          isContextChainBy true (reversedSpec s) && (reversedSpec s).isApart do
        throw <| IO.userError s!"context-chain case {c.name}: a feed or a level of the fifth tier is a product"
    if isContextChainBy true s && !s.isApart then
      let t := withDistinctLabels s
      unless isContextChainBy true t && t.isApart && linkedFeeds s && isProductFree s do
        throw <| IO.userError s!"context-chain case {c.name}: renamed apart, not of the fifth tier apart, or a product"
  for (label, mu, breaks) in severalMutants do
    let catches := contextChainCases.filter fun c =>
      ctxMutantIsContextChain mu c.spec != isContextChainBy true (reduceGivenConditions (givenConditionsLabel c.spec) c.spec)
    if catches.isEmpty then
      throw <| IO.userError s!"no context-chain vector catches the fifth tier's mutant \"{label}\""
    -- A mutant that widens the tier is caught where what it accepts is a product.
    if breaks && !catches.any (fun c =>
        let s := reduceGivenConditions (givenConditionsLabel c.spec) c.spec
        !linkedFeeds s || !isProductFree s) then
      throw <| IO.userError s!"the fifth tier's mutant \"{label}\" is caught by no product"
    IO.println s!"  fifth-tier mutant \"{label}\": caught by {catches.map (·.name)}"
  -- The sixth tier (`forked_tier`, `forked_tier_renamed`): of a forked
  -- specification apart, every feed cut as written is joined, in this writing
  -- and in its conditions reversed, no level is a product, and every
  -- descendant is rooted. A context chain of either tier is forked
  -- (`Specification.ContextChainBy.forks`).
  for c in contextChainCases do
    let s := reduceGivenConditions (givenConditionsLabel c.spec) c.spec
    unless isForked s == c.forked && ctxMutantIsContextChain { noClause3 := true, forks := true } c.spec == c.forked do
      throw <| IO.userError s!"context-chain case {c.name}: the sixth tier does not decide it as the case says"
    if isContextChainBy true s && !isForked s then
      throw <| IO.userError s!"context-chain case {c.name}: of the fifth tier and not forked"
    if isForked s && s.isApart then
      unless linkedFeeds s && linkedFeeds (reversedSpec s) && isProductFree s && isRootedDeep s &&
          isForked (reversedSpec s) do
        throw <| IO.userError s!"context-chain case {c.name}: a feed or a level of the sixth tier is a product, or a match is not rooted"
    if isForked s && !s.isApart then
      let t := withDistinctLabels s
      unless isForked t && t.isApart && linkedFeeds s && isProductFree s && isRootedDeep t do
        throw <| IO.userError s!"context-chain case {c.name}: renamed apart, not of the sixth tier apart, or a product"
  unless contextChainCases.any (fun c => c.forked &&
      let s := withDistinctLabels (reduceGivenConditions (givenConditionsLabel c.spec) c.spec)
      ((buildFeeds s).zip (buildFeedsBy .dependent s)).any fun (w, d) => w.matchList.length > d.matchList.length) do
    throw <| IO.userError "no forked context-chain vector has a written feed larger than its dependent cut"
  for (label, mu, breaks) in forkMutants do
    let catches := contextChainCases.filter fun c =>
      ctxMutantIsContextChain mu c.spec != isForked (reduceGivenConditions (givenConditionsLabel c.spec) c.spec)
    if catches.isEmpty then
      throw <| IO.userError s!"no context-chain vector catches the sixth tier's mutant \"{label}\""
    if breaks && !catches.any (fun c =>
        let s := reduceGivenConditions (givenConditionsLabel c.spec) c.spec
        !linkedFeeds s || !isProductFree s) then
      throw <| IO.userError s!"the sixth tier's mutant \"{label}\" is caught by no product"
    IO.println s!"  sixth-tier mutant \"{label}\": caught by {catches.map (·.name)}"

/-! ## Cascade vectors -/

namespace CascadeVectors
open JinagaSpec.Cascade

/-- An array's items in a canonical order, so the file does not depend on the
order of the tree's list. -/
def sortJson (xs : List Lean.Json) : Lean.Json := Lean.Json.arr (xs.mergeSort fun a b => a.compress ≤ b.compress).toArray

/-- A model value as JSON. A map whose keys are all strings is an object. A map
keyed by node keys is an array of a copied row (`Tree.copy`): its children, as
the plain output gives them. -/
partial def valueJson : JinagaSpec.Cascade.Json → Lean.Json
  | .int n => Lean.Json.num n
  | .str s => Lean.Json.str s
  | .list vs => Lean.Json.arr (vs.map valueJson).toArray
  | .map es =>
    if es.all (fun e => match e.1 with | .str _ => true | _ => false) then
      Lean.Json.mkObj (es.map fun e => (match e.1 with | .str k => k | _ => "", valueJson e.2))
    else sortJson (es.map fun e => valueJson e.2)

def propsJson (ps : Props) : List (String × Lean.Json) := ps.entries.map fun (k, v) => (k, valueJson v)

/-- A node as the output shows it: its props, and each of its arrays. -/
def nodeJson (T : Tree) : Nat → Level → Key → Props → Lean.Json
  | 0, _, _, ps => Lean.Json.mkObj (propsJson ps)
  | n + 1, l, k, ps => Lean.Json.mkObj (propsJson ps ++ (T.arraysOf l k).map fun a =>
      (a, sortJson ((T.keysIn l k a).filterMap fun ck =>
        (T.get (l ++ [a], ck)).map fun c => nodeJson T n (l ++ [a]) ck c.props)))

/-- The output: the root rows, as `toPipelinePlainOutput` gives them. -/
def outputJson (T : Tree) : Lean.Json :=
  sortJson ((T.filter (·.1.1 = [])).map fun e => nodeJson T T.length [] e.1.2 e.2.props)

def typeOf : JinagaSpec.Cascade.Json → String
  | .int _ => "number"
  | .str _ => "string"
  | _ => "unknown"

def addsAt (ops : List Op) (l : Level) : List Props :=
  ops.filterMap fun | .add l' _ _ ps => if l' = l then some ps else none | _ => none

/-- A level's declared scalars and arrays, from every row the operations add:
the descriptor is complete. -/
partial def nodeDescriptor (ops : List Op) (l : Level) : Lean.Json :=
  let names : List (String × String) := dedup ((addsAt ops l).flatMap fun ps => ps.entries.map fun (k, v) => (k, typeOf v))
  let arrays : List String := dedup (ops.filterMap fun
    | .add l' _ _ _ => if l'.length = l.length + 1 ∧ l'.take l.length = l then l'.getLast? else none
    | _ => none)
  Lean.Json.mkObj [
    ("scalars", Lean.Json.arr (names.map fun (k, t) => Lean.Json.mkObj [("name", k), ("type", t)]).toArray),
    ("arrays", Lean.Json.arr (arrays.map fun a => Lean.Json.mkObj [("name", Lean.Json.str a), ("type", nodeDescriptor ops (l ++ [a]))]).toArray)]

/-- The operations on one input, the primary (`none`) or a source. -/
def opsOf (ops : List (Option Source × Op)) (src : Option Source) : List Op :=
  ops.filterMap fun (s, op) => if s = src then some op else none

def opJson (ops : List (Option Source × Op)) : Option Source × Op → Lean.Json
  | (src, op) =>
    let (name, l, keys, ps) : String × Level × List Nat × Props := match op with
      | .add l r rest ps => ("add", l, r :: rest, ps)
      -- The TypeScript's remove takes the row's props: those it was added with.
      | .remove l r rest => ("remove", l, r :: rest, ((opsOf ops src).findSome? fun
          | .add l' r' rest' ps => if l' = l ∧ r' = r ∧ rest' = rest then some ps else none
          | _ => none).getD CMap.empty)
    Lean.Json.mkObj ((src.toList.map fun q => ("source", Lean.Json.str q)) ++ [("op", Lean.Json.str name),
      ("path", Lean.Json.arr (l.map Lean.Json.str).toArray),
      ("keys", Lean.Json.arr (keys.map fun n => Lean.Json.str (toString n)).toArray),
      ("props", Lean.Json.mkObj (propsJson ps))])

def predJson : Pred → Lean.Json
  | .gt p n => Lean.Json.mkObj [("op", "gt"), ("property", p), ("value", Lean.Json.num n)]
  | .lt p n => Lean.Json.mkObj [("op", "lt"), ("property", p), ("value", Lean.Json.num n)]
  | .eq p v => Lean.Json.mkObj [("op", "eq"), ("property", p), ("value", valueJson v)]

def exprJson : Expr → Lean.Json
  | .prop p => Lean.Json.mkObj [("op", "prop"), ("property", p)]
  | .lit v => Lean.Json.mkObj [("op", "lit"), ("value", valueJson v)]
  | .add a b => Lean.Json.mkObj [("op", "add"), ("left", exprJson a), ("right", exprJson b)]
  | .cond P a b => Lean.Json.mkObj [("op", "cond"), ("predicate", predJson P), ("then", exprJson a), ("else", exprJson b)]

def strs (l : List String) : Lean.Json := Lean.Json.arr (l.map Lean.Json.str).toArray

/-- A step as a builder call; `ops` give a secondary pipeline's source descriptor. -/
partial def stepJson (ops : List (Option Source × Op)) : PStep → Lean.Json
  | .groupBy G C sc => Lean.Json.mkObj [("step", "groupBy"), ("scope", strs sc), ("by", strs G), ("as", C)]
  | .sum a p q => Lean.Json.mkObj [("step", "sum"), ("array", a), ("property", p), ("as", q)]
  | .count a q => Lean.Json.mkObj [("step", "count"), ("array", a), ("as", q)]
  | .min a p q => Lean.Json.mkObj [("step", "min"), ("array", a), ("property", p), ("as", q)]
  | .max a p q => Lean.Json.mkObj [("step", "max"), ("array", a), ("property", p), ("as", q)]
  | .dropProperty p => Lean.Json.mkObj [("step", "dropProperty"), ("property", p)]
  | .flatten P C O sc => Lean.Json.mkObj [("step", "flatten"), ("scope", strs sc), ("parent", P), ("child", C),
      ("as", O)]
  | .filter P sc => Lean.Json.mkObj [("step", "filter"), ("scope", strs sc), ("predicate", predJson P)]
  | .defineProperty q e D => Lean.Json.mkObj [("step", "defineProperty"), ("as", q), ("expr", exprJson e),
      ("deps", strs D)]
  | .cumulativeSum a O P => Lean.Json.mkObj [("step", "cumulativeSum"), ("array", a),
      ("orderBy", strs O), ("properties", strs P)]
  | .replaceToDelta e v O D => Lean.Json.mkObj [("step", "replaceToDelta"), ("entity", e), ("event", v),
      ("orderBy", strs O), ("properties", strs (D.map (·.1))), ("outputs", strs (D.map (·.2)))]
  | .pickByMin a p q => Lean.Json.mkObj [("step", "pickByMin"), ("array", a), ("property", p), ("as", q)]
  | .pickByMax a p q => Lean.Json.mkObj [("step", "pickByMax"), ("array", a), ("property", p), ("as", q)]
  | .enrich src r S K q w => Lean.Json.mkObj (([("step", "enrich"), ("source", Lean.Json.str src),
      ("pipeline", Lean.Json.mkObj [("root", r), ("source", nodeDescriptor (opsOf ops (some src)) []),
        ("steps", Lean.Json.arr (S.map (stepJson ops)).toArray)]),
      ("primaryKey", strs K), ("as", Lean.Json.str q)] : List (String × Lean.Json)) ++ w.toList.map fun ps => ("whenMissing", Lean.Json.mkObj (propsJson ps)))

/-- The level an ordered step sorts, the names it sorts by, and the names whose
values it adds or subtracts. -/
def ordered : PStep → Option (Level × List String × List String)
  | .cumulativeSum a O P => some ([a], O, P)
  | .replaceToDelta e v O D => some ([e, v], O, D.map (·.1))
  | _ => none

/-- The integers in a value. -/
partial def ints : JinagaSpec.Cascade.Json → List Int
  | .int n => [n]
  | .str _ => []
  | .list vs => vs.flatMap ints
  | .map es => es.flatMap fun (k, v) => ints k ++ ints v

/-- A value's type, as the ordered steps compare it: 0 a number, 1 a string. -/
def kind : Option JinagaSpec.Cascade.Json → Nat
  | some (.int _) => 0
  | some (.str _) => 1
  | _ => 2

/-- An expression and every expression inside it. -/
def subexprs : Expr → List Expr
  | .add a b => .add a b :: (subexprs a ++ subexprs b)
  | .cond P a b => .cond P a b :: (subexprs a ++ subexprs b)
  | e => [e]

/-- Refuse a pipeline's steps outside what the model and the TypeScript agree
on, given the stages of what its input holds after each prefix of the
operations, and each source's input after it. Each check holds in every input
the operations pass through: a descriptor declares every name a row ever
carried, and a value that passes through can leave its mark on an ordered
step's list. -/
partial def checkSteps (name : String) (steps : List PStep) (prefixes : List (List (String × Tree)))
    (sources : List (Source → Tree)) : IO Unit := do
  -- The TypeScript holds values as JavaScript numbers, exact only up to
  -- 2^53 - 1: every value a step reads or computes must be within it.
  let safe : Int := 2 ^ 53 - 1
  unless prefixes.all fun st => st.all fun (_, T) => T.all fun e =>
      e.2.props.entries.all fun (_, v) => (ints v).all fun i => -safe ≤ i ∧ i ≤ safe do
    throw <| IO.userError s!"cascade case {name}: an integer is outside JavaScript's safe range"
  for (s, j) in steps.zipIdx do
    let inputs := prefixes.filterMap fun st => st[j]?.map (·.2)
    -- After `.in(...).filter(...)` the builder stays in the scope, so the steps
    -- after it would be scoped too.
    if s matches .filter _ (_ :: _) then
      unless j + 1 = steps.length do
        throw <| IO.userError s!"cascade case {name}: a scoped filter is followed by another step"
    -- The siblings an ordered step sorts must compare by their values alone:
    -- each order-by value present and of one type, and no two siblings tied.
    for (l, O, P) in (ordered s).toList do
      for T in inputs do
        let nodes := T.filter (·.1.1 = l)
        for p in O do
          let kinds := nodes.map fun e => kind (e.2.props p)
          unless kinds.all (· = kinds.headD 0) ∧ kinds.all (· < 2) do
            throw <| IO.userError s!"cascade case {name}: the values of {p} at {l} are not all numbers or all strings"
        for p in P do
          unless nodes.all fun e => (e.2.props p).all (· matches .int _) do
            throw <| IO.userError s!"cascade case {name}: a value of {p} at {l} is not a number"
        for x in nodes do
          for y in nodes do
            if x.1 ≠ y.1 ∧ x.2.parent = y.2.parent ∧ O.map x.2.props = O.map y.2.props then
              throw <| IO.userError s!"cascade case {name}: two siblings at {l} tie on {O}"
    match s with
    | .sum a p _ =>
      unless inputs.all fun T => (T.filter (·.1.1 = [a])).all fun e => e.2.props p matches some (.int _) do
        throw <| IO.userError s!"cascade case {name}: a child of {a} has no number {p} to sum"
    -- A pick compares the values it finds as numbers, converting a string
    -- with `Number()`: they must be numbers, and no two siblings tied.
    | .pickByMin a p _ | .pickByMax a p _ =>
      for T in inputs do
        let nodes := (T.filter (·.1.1 = [a])).filter fun e => (e.2.props p).isSome
        unless nodes.all fun e => e.2.props p matches some (.int _) do
          throw <| IO.userError s!"cascade case {name}: a value of {p} in {a} is not a number"
        for x in nodes do
          for y in nodes do
            if x.1 ≠ y.1 ∧ x.2.parent = y.2.parent ∧ x.2.props p = y.2.props p then
              throw <| IO.userError s!"cascade case {name}: two children in {a} tie on {p}"
    -- A flattened child's names, and its arrays' names, must avoid every
    -- name its parents ever carried.
    | .flatten P C _ sc =>
      let parents := inputs.flatMap fun T => T.namesAt (sc ++ [P])
      let children := inputs.flatMap fun T =>
        (T.filter (·.1.1 = sc ++ [P, C])).flatMap (·.2.props.keys) ++
          (T.filterMap fun e => if e.1.1.length = sc.length + 3 ∧ e.1.1.take (sc.length + 2) = sc ++ [P, C]
            then e.1.1.getLast? else none)
      unless children.all (· ∉ parents) do
        throw <| IO.userError s!"cascade case {name}: a child of {P} shares a name with its parent"
    -- The TypeScript computes from a row's props as added, with only the
    -- dependencies kept current: every other property the expression reads
    -- must keep one value on each row.
    | .defineProperty _ e D =>
      -- A sum inside the expression must be exact too, though no property holds it.
      unless inputs.all fun T => (T.filter (·.1.1 = [])).all fun r => (subexprs e).all fun x =>
          ((x.eval r.2.props).map ints).all (·.all fun i => -safe ≤ i ∧ i ≤ safe) do
        throw <| IO.userError s!"cascade case {name}: a defined property's expression leaves JavaScript's safe range"
      for p in e.reads.filter (· ∉ D) do
        let vals := inputs.flatMap fun T => (T.filter (·.1.1 = [])).map fun e => (e.1.2, e.2.props p)
        for x in vals do
          for y in vals do
            if x.1 = y.1 ∧ x.2 ≠ y.2 then
              throw <| IO.userError s!"cascade case {name}: a defined property reads {p}, which changes, without depending on it"
    -- The secondary pipeline is checked as the primary is. A primary row with
    -- more than one match gets `whenMissing` in the model and the last match
    -- in the TypeScript: the secondary's rows must differ in their collection
    -- key. Source `""` is the model's primary.
    | .enrich src r S _ _ _ =>
      if src = "" then throw <| IO.userError s!"cascade case {name}: a source has an empty name"
      -- An operation names one source: a source's own sources, which
      -- cascade-core nests below it, are not modelled.
      if S.any (· matches .enrich ..) then
        throw <| IO.userError s!"cascade case {name}: the secondary pipeline of {src} enriches in turn"
      let stages := sources.map fun I => PStep.stages r I S (I src)
      checkSteps name S stages sources
      let CK := collectionKey S
      for st in stages do
        let rows := ((st.getLast?.map (·.2)).getD []).filter (·.1.1 = [])
        for x in rows do
          for y in rows do
            if x.1 ≠ y.1 ∧ CK.map x.2.props = CK.map y.2.props then
              throw <| IO.userError s!"cascade case {name}: two rows of {src} share their collection key {CK}"
    | _ => pure ()

/-- Refuse a case outside what the model and the TypeScript agree on, or whose
orders disagree, given the stages its pipeline passes through after the
operations in an order. -/
def checkWith (c : JinagaSpec.Cascade.Case) (stages : List Nat → List (String × Tree)) : IO Unit := do
  let n := c.ops.length
  for o in c.orders do
    unless o.length = n ∧ o.Nodup ∧ o.all (· < n) do
      throw <| IO.userError s!"cascade case {c.name}: an order is not a permutation of its operations"
  let outs := c.orders.map fun o => (outputJson (((stages o).getLast?.map (·.2)).getD [])).compress
  unless outs.all (· = outs.headD "") do
    throw <| IO.userError s!"cascade case {c.name}: its orders give different outputs"
  for o in c.orders do
    let takes := (List.range (o.length + 1)).map o.take
    checkSteps c.name c.steps (takes.map stages) (takes.map c.sources)

def check (c : JinagaSpec.Cascade.Case) : IO Unit := checkWith c c.stages

/-! ### Mutants

Deliberately broken steps: each replaces the denotation of some steps with a
wrong one, built from the model's own steps. A mutant is caught when some case
it applies to changes its expected output, or is refused by the checks. The
cases' own definitions stay unparameterized; steps inside an `enrich`'s
secondary pipeline keep their own denotation. -/

/-- A broken denotation for some steps, from the root scope's name and each
source's input. -/
abbrev Mutant := String → (Source → Tree) → PStep → Option (Tree → Tree)

/-- The reverse of an order. -/
def rev (lt : Key × Props → Key × Props → Bool) : Key × Props → Key × Props → Bool := fun x y => lt y x

def mutants : List (String × Mutant) := [
  ("sum counts instead of summing", fun _ _ => fun
    | .sum a _ q => some (aggregate.F [a] q (fun _ => true) (sumBy fun _ => 1)) | _ => none),
  ("min takes the maximum", fun _ _ => fun
    | .min a p q => some (aggregate.F [a] q (fun _ => true) (maxOf p)) | _ => none),
  ("max takes the minimum", fun _ _ => fun
    | .max a p q => some (aggregate.F [a] q (fun _ => true) (minOf p)) | _ => none),
  ("groupBy ignores its last grouping property", fun r _ => fun
    | .groupBy G C sc => some (scopedF (groupBy.F G.dropLast) C r sc) | _ => none),
  ("filter keeps what it should drop", fun r _ => fun
    | .filter P sc => some (scopedF (fun _ => filter.F (!P.eval ·)) (sc.getLast?.getD r) r sc) | _ => none),
  ("dropProperty drops nothing", fun _ _ => fun
    | .dropProperty _ => some id | _ => none),
  ("flatten forgets its parents' names", fun r _ => fun
    | .flatten P C O sc => some (scopedF (fun _ => flatten.F P C O []) (sc.getLast?.getD r) r sc) | _ => none),
  ("cumulativeSum takes the reverse order", fun _ _ => fun
    | .cumulativeSum a O P => some (cumulativeSum.F [a] (rev (byOrder O)) P) | _ => none),
  ("replaceToDelta takes the reverse order", fun _ _ => fun
    | .replaceToDelta e v O D => some (replaceToDelta.F [e, v] (rev (byOrder O)) D) | _ => none),
  ("pickByMin picks the maximum", fun _ _ => fun
    | .pickByMin a p q => some (pickBy.F [a] (byOrder [p]) (fun ps => (ps p).isSome) q) | _ => none),
  ("enrich ignores whenMissing", fun _ I => fun
    | .enrich src r S K q _ => some fun T => enrich.F "" src [] q K (collectionKey S) none
        fun s => if s = src then PStep.run r I S (I src) else T
    | _ => none),
  ("defineProperty computes no value", fun _ _ => fun
    | .defineProperty q _ _ => some (defineProperty.F [] q fun _ => none) | _ => none)]

/-- The stages of a case's pipeline with a mutant's denotations. -/
def mutantStages (m : Mutant) (c : JinagaSpec.Cascade.Case) (o : List Nat) : List (String × Tree) :=
  c.steps.scanl (fun (r, T) s => (s.root r, ((m r (c.sources o) s).getD (s.denote r (c.sources o))) T))
    (c.root, c.input none o)

/-- For each mutant, in how many of the cases it applies to it changes the
expected output, and in how many more the checks refuse it. Refuse to go on if
a mutant is caught by none. -/
def checkMutants : IO Unit := do
  for (label, m) in mutants do
    let mut changed := 0
    let mut refused := 0
    let mut applicable := 0
    for c in JinagaSpec.Cascade.cases do
      unless c.steps.any fun s => (m c.root (fun _ => []) s).isSome do continue
      applicable := applicable + 1
      if c.orders.any fun o => outputJson (((mutantStages m c o).getLast?.map (·.2)).getD []) != outputJson (c.denote o) then
        changed := changed + 1
      else if (← (checkWith c (mutantStages m c) *> pure false).tryCatch fun _ => pure true) then
        refused := refused + 1
    IO.println s!"  mutant \"{label}\": output changed in {changed} of {applicable} cases, refused in {refused} more"
    if changed + refused = 0 then
      throw <| IO.userError s!"cascade mutant \"{label}\" is caught by no case"

def vector (c : JinagaSpec.Cascade.Case) : Lean.Json :=
  Lean.Json.mkObj [
    ("name", c.name),
    ("description", c.description),
    ("pipeline", Lean.Json.mkObj [
      ("root", c.root),
      ("source", nodeDescriptor (opsOf c.ops none) []),
      ("steps", Lean.Json.arr (c.steps.map (stepJson c.ops)).toArray)]),
    ("ops", Lean.Json.arr (c.ops.map (opJson c.ops)).toArray),
    ("orders", Lean.Json.arr (c.orders.map fun o => Lean.Json.arr (o.map fun (i : Nat) => Lean.Json.num i).toArray).toArray),
    ("expected", outputJson (c.denote (c.orders.headD [])))]

end CascadeVectors

/-! ## Content vectors -/

def JinagaSpec.Response.status : Response → Nat
  | .ok _ | .alreadyStored => 200
  | .stored => 201
  | .badRequest => 400
  | .unauthenticated => 401
  | .forbidden => 403
  | .notUploaded | .factMissing => 404
  | .tooLarge => 413
  | .unprocessable => 422
  | .undecided => 409

def JinagaSpec.Response.code : Response → String
  | .ok _ => "ok"
  | .stored => "stored"
  | .alreadyStored => "already_stored"
  | .badRequest => "bad_request"
  | .unauthenticated => "unauthenticated"
  | .forbidden => "forbidden"
  | .notUploaded => "not_uploaded"
  | .factMissing => "fact_missing"
  | .tooLarge => "too_large"
  | .unprocessable => "unprocessable"
  | .undecided => "undecided"

/-- A 401's challenge, which every 401 carries (jinaga-spec#118). -/
def challenge : List (String × Json) := [("wwwAuthenticate", "Bearer")]

def responseFields (r : Response) : List (String × Json) :=
  [("status", Json.num r.status), ("code", r.code)] ++
    match r with | .ok o => [("bytes", Json.str o)] | .unauthenticated => challenge | _ => []

def responseToJson (r : Response) : Json := Json.mkObj (responseFields r)

def userToJson : Option User → Json
  | some u => Json.num u
  | none => Json.null

/-- Each step's response (none for a save), and the state at the end, with the
handlers `m` makes. -/
def JinagaSpec.ContentCase.runWith (c : ContentCase) (m : Mutant) (prepared : Prepared := .of c.policy) :
    List (Option Response) × Replicator :=
  c.steps.foldl (fun (out, r) step => match step with
    | .event (.save B) => (out ++ [none], stepWith m c.policy r (.save B))
    | .event (.write u k o) => let (r', resp) := writeWith m c.policy r u k o; (out ++ [some resp], r')
    | .read u k gs => (out ++ [some (readWith m c.policy r u k { spec := c.spec, givens := gs } (k := m.prepare prepared))], r)
    | .hold .. | .tick => (out ++ [none], r))
    ([], .empty)

/-- The case's steps, as requests to a cached replicator. -/
def JinagaSpec.ContentCase.requests (c : ContentCase) : List Request :=
  c.steps.map fun
    | .event e => .event e
    | .read u k gs => .read u k { spec := c.spec, givens := gs }
    | .hold u k gs n => .hold u k { spec := c.spec, givens := gs } n
    | .tick => .tick

/-- Each step's response (none for a save) from a cached replicator whose
saves invalidate as `m` makes them. -/
def JinagaSpec.ContentCase.runCached (c : ContentCase) (m : CacheMutant) (prepared : Prepared := .of c.policy) :
    List (Option Response) :=
  (c.requests.foldl (fun (out, s) q => match q with
    | .read u k p => let (s', resp) := s.read c.policy u k p; (out ++ [some resp], s')
    | .event (.write u k o) => (out ++ [some (s.replicator.write c.policy u k o).2], cachedStepWith m prepared s q)
    | _ => (out ++ [none], cachedStepWith m prepared s q)) (([] : List (Option Response)), Cached.empty)).1

/-- Each step's answers to reads that asked to be held, from the holding
endpoint `m` makes, by the id of the read each answers. -/
def JinagaSpec.ContentCase.runHold (c : ContentCase) (m : HoldMutant) (prepared : Prepared := .of c.policy) :
    List (List (Nat × Response)) :=
  (c.requests.foldl (fun (out, s) q => let (s', a) := holdStepWith m prepared s q
    (out ++ [a.map fun (x, r) => (x.id, r)], s')) (([] : List (List (Nat × Response))), MHolding.empty)).1

def answerToJson (x : Held) (r : Response) : Json :=
  Json.mkObj (("hold", Json.num x.id) :: responseFields r)

/-- A rule's refusal at policy load (`Rule.check`), as the vectors name it. -/
def refusalName : RuleRefusal → String
  | .notWellFormed => "notWellFormed"
  | .notRooted => "notRooted"
  | .userNotBound => "userNotBound"
  | .grantAfter => "grantAfter"
  | .grantInside => "grantInside"

def rulesToJson (rules : List Rule) : Json :=
  Json.arr (rules.map fun r =>
    Json.mkObj [("share", specificationToJson r.share), ("shareText", describeSpecification r.share),
      ("normalForm", specificationToJson r.share.normalize),
      ("refusal", match r.check with | some e => Json.str (refusalName e) | none => Json.null),
      ("user", match r.user with | some q => specificationToJson q | none => Json.null),
      ("userText", match r.user with | some q => Json.str (describeSpecification q) | none => Json.null)]).toArray

/-- A normal form vector: a specification and its normal form, with the
normal form's key (`specKey`) and the identity of the canonical key of its
form (`Specification.canonKey`: SHA-512 of its `keyText`, URL-safe base64
with no padding, as a feed's identity is of its key; the key holds the trace,
and is too long to pin itself), and for a pair, the other specification, its
normal form and keys, whether the two are one writing, and the
correspondences of their givens (`Specification.correspondences`). -/
def normalFormVector (c : NormalFormCase) : Json :=
  let numsJson (k : List Nat) : Json := Json.arr (k.map fun (n : Nat) => Json.num (n : Lean.JsonNumber)).toArray
  let canonJson (s : Specification) : Json := match s.canonKey with
    | some k => Json.str (Sha512.base64Url (Sha512.digest (keyText k).toUTF8))
    | none => Json.null
  let pairs (γ : List (Name × Name)) : Json := Json.arr (γ.map fun (a, b) => Json.arr #[Json.str a, Json.str b]).toArray
  Json.mkObj ((([("name", c.name), ("description", c.description), ("share", specificationToJson c.share),
    ("shareText", describeSpecification c.share), ("normalForm", specificationToJson c.share.normalize),
    ("key", numsJson (specKey c.share.normalize)), ("canonicalIdentity", canonJson c.share)] : List (String × Json)) ++
    match c.other with
    | some o => [("other", specificationToJson o), ("otherText", describeSpecification o),
        ("otherNormalForm", specificationToJson o.normalize), ("otherKey", numsJson (specKey o.normalize)),
        ("otherCanonicalIdentity", canonJson o), ("same", Json.bool c.same),
        ("correspondences", Json.arr ((c.share.correspondences o).map pairs).toArray)]
    | none => []) ++
    (if c.renamedBy.isEmpty then [] else
      [("renaming", Json.arr (c.renamedBy.map fun (x, y) => Json.arr #[Json.str x, Json.str y]).toArray),
        ("legalRenaming", Json.bool (c.share.isLegalRenaming (renamingOf c.renamedBy)))]))

def readResponseToJson : ReadResponse → Json
  | .results rs => Json.mkObj [("status", Json.num 200), ("code", "ok"), ("results", resultsToJson rs)]
  | .badRequest => Json.mkObj [("status", Json.num 400), ("code", "bad_request")]
  | .unauthenticated => Json.mkObj ([("status", Json.num 401), ("code", "unauthenticated")] ++ challenge)
  | .forbidden => Json.mkObj [("status", Json.num 403), ("code", "forbidden")]

/-- A content case's fact reads, on the store `r` its steps end with, and
Relevant(u, G) for each of their readers: under its rules, and the same
under the rules written another way, or the generator refuses the case
(`contentRewriteHolds`; no theorem states this agreement). -/
def contentFactReads (c : ContentCase) (r : Replicator) : List (String × Json) := Id.run do
  if c.factReads.isEmpty then return []
  let users : List (Option User) := (c.factReads.map (·.1)).eraseDups
  let mut reads : Array Json := #[]
  for (u, gs) in c.factReads do
    let p : Proof := { spec := c.spec, givens := gs }
    reads := reads.push (Json.mkObj [
      ("read", Json.mkObj [("user", userToJson u), ("givens", Json.arr (gs.map fun (g : Nat) => Json.num g).toArray)]),
      ("expected", readResponseToJson (r.readFacts c.policy u p))])
  return [("rewritten", rulesToJson c.rewritten), ("factReads", Json.arr reads),
    ("relevant", Json.arr (users.map fun u => Json.mkObj [("user", userToJson u),
      ("facts", Json.arr ((relevantTo c.policy r.store u).mergeSort (· ≤ ·) |>.map fun (x : Nat) => Json.num x).toArray)]).toArray)]

/-- Whether a content case's fact reads and Relevant(u, G) are the same under
its rules written another way. -/
def contentRewriteHolds (c : ContentCase) (r : Replicator) : Bool :=
  let P' := { c.policy with rules := c.rewritten }
  (c.factReads.all fun (u, gs) => let p : Proof := { spec := c.spec, givens := gs }
    (r.readFacts c.policy u p).key == (r.readFacts P' u p).key) &&
  (c.factReads.all fun (u, _) =>
    (relevantTo c.policy r.store u).mergeSort (· ≤ ·) == (relevantTo P' r.store u).mergeSort (· ≤ ·))

def contentVector (c : ContentCase) : Except String Json := do
  let P := c.policy
  let mut r : Replicator := .empty
  let mut h : Holding := .empty
  let mut steps : Array Json := #[]
  for (step, q) in c.steps.zip c.requests do
    let (h', as) := h.step P q
    h := h'
    let answers := Json.arr (as.map fun (x, r) => answerToJson x r).toArray
    match step with
    | .event (.save B) =>
      let D := r.store.newIn B
      steps := steps.push (Json.mkObj ([("save", Json.arr (B.map factToJson).toArray),
        ("new", Json.arr (D.map fun b => Json.num b.id).toArray), ("closed", isClosed r.store D),
        ("idsUnique", isIdsUnique r.store D)] ++
        if as.isEmpty then [] else [("answers", answers)]))
      r := r.step P (.save B)
    | .event (.write u k o) =>
      let (r', resp) := r.write P u k o
      steps := steps.push (Json.mkObj [
        ("write", Json.mkObj [("user", userToJson u), ("key", Json.num k), ("bytes", Json.str o)]),
        ("expected", responseToJson resp)])
      r := r'
    | .read u k gs =>
      let p : Proof := { spec := c.spec, givens := gs }
      steps := steps.push (Json.mkObj [
        ("read", Json.mkObj [("user", userToJson u), ("key", Json.num k),
          ("givens", Json.arr (gs.map fun (g : Nat) => Json.num g).toArray)]),
        ("expected", responseToJson (r.read P u k p))])
    | .hold u k gs n =>
      steps := steps.push (Json.mkObj [
        ("hold", Json.mkObj [("user", userToJson u), ("key", Json.num k),
          ("givens", Json.arr (gs.map fun (g : Nat) => Json.num g).toArray), ("ticks", Json.num n)]),
        ("answers", answers)])
    | .tick => steps := steps.push (Json.mkObj [("tick", true), ("answers", answers)])
  unless contentRewriteHolds c r do
    throw s!"content case {c.name}: its rules written another way answer otherwise"
  return Json.mkObj <| ([
    ("name", c.name),
    ("description", c.description),
    ("source", c.source),
    ("specification", specificationToJson c.spec),
    ("text", describeSpecification c.spec),
    ("policy", Json.mkObj [
      ("content", Json.arr (c.content.map fun (k, h, n) =>
        Json.mkObj [("fact", Json.num k), ("hash", Json.str h), ("maxLength", Json.num n)]).toArray),
      ("writers", Json.arr (c.writers.map fun (u, k) => Json.mkObj [("user", Json.num u), ("fact", Json.num k)]).toArray),
      ("rules", rulesToJson c.rules)]),
    ("steps", Json.arr steps),
    ("expected", Json.mkObj [("objects", Json.arr (r.objects.reverse.map fun (k, o) =>
      Json.mkObj [("key", Json.num k), ("bytes", Json.str o)]).toArray)])] : List (String × Json)) ++ contentFactReads c r

/-- The mutant family with no rule changed answers as the specification's
handlers do; each case catches the mutants it names; every mutant is caught by
some case. -/
def checkContentCases : IO Unit := do
  for c in contentCases do
    -- Prepared once for the case: preparing enumerates each rule's writings
    -- and runs the cost check, the most a vector costs to write.
    let k := Prepared.of c.policy
    let real := c.runWith {} k
    let mut r : Replicator := .empty
    let mut oracle := []
    for step in c.steps do
      match step with
      | .event (.save B) => oracle := oracle ++ [none]; r := r.step c.policy (.save B)
      | .event (.write u k o) => let (r', resp) := r.write c.policy u k o; oracle := oracle ++ [some resp]; r := r'
      | .read u k gs => oracle := oracle ++ [some (r.read c.policy u k { spec := c.spec, givens := gs })]
      | .hold .. | .tick => oracle := oracle ++ [none]
    unless real.1 == oracle do
      throw <| IO.userError s!"content case {c.name}: the mutant family differs from the specification's handlers"
    -- `cached_read`: the cached replicator answers as the uncached one.
    unless c.runCached {} k == oracle do
      throw <| IO.userError s!"content case {c.name}: the cached replicator answers differently"
    -- The hold mutant family with no field changed is `Holding.step`.
    let holdOracle := (c.requests.foldl (fun (out, h) q => let (h', a) := h.step c.policy q
      (out ++ [a.map fun (x, r) => (x.id, r)], h')) (([] : List (List (Nat × Response))), Holding.empty)).1
    unless c.runHold {} k == holdOracle do
      throw <| IO.userError s!"content case {c.name}: the hold mutant family differs from Holding.step"
    for label in c.catches do
      let caught ← match mutants.find? (·.1 == label), cacheMutants.find? (·.1 == label),
          holdMutants.find? (·.1 == label) with
        -- A save's vector lists the facts it adds (`new`), so a store that ends otherwise is caught too.
        | some (_, m), _, _ => let (out, r') := c.runWith m k; pure (out != oracle || r'.store.map (·.id) != r.store.map (·.id))
        | none, some (_, m), _ => pure (c.runCached m k != oracle)
        | none, none, some (_, m) => pure (c.runHold m k != holdOracle)
        | none, none, none => throw <| IO.userError s!"content case {c.name}: no mutant named {label}"
      unless caught do
        throw <| IO.userError s!"content case {c.name} does not catch the mutant \"{label}\""
  for label in mutants.map (·.1) ++ cacheMutants.map (·.1) ++ holdMutants.map (·.1) do
    unless contentCases.any (·.catches.contains label) do
      throw <| IO.userError s!"no content vector catches the mutant \"{label}\""

/-! ## Fact read vectors -/

def feedResponseToJson : FeedResponse → Json
  | .page ts => Json.mkObj [("status", Json.num 200), ("code", "ok"),
      ("tuples", Json.arr (ts.map fun t => Json.arr (t.map fun (x : Nat) => Json.num x).toArray).toArray)]
  | .badRequest => Json.mkObj [("status", Json.num 400), ("code", "bad_request")]
  | .unauthenticated => Json.mkObj ([("status", Json.num 401), ("code", "unauthenticated")] ++ challenge)
  | .forbidden => Json.mkObj [("status", Json.num 403), ("code", "forbidden")]

/-- Each feed of the read `p`, as the feed endpoint answers `u` (`Replicator.feed`). -/
def feedAnswers (P : Policy) (r : Replicator) (u : Option User) (p : Proof) : List FeedResponse :=
  p.feeds.map (r.feed P u)

/-- `feedAnswers`, with the checks `m` makes. -/
def feedAnswersWith (m : FactMutant) (k : Prepared) (r : Replicator) (user : Option User) (p : Proof) :
    List FeedResponse :=
  ((k.feeds p).zip (m.distribution.serves k r.store user p)).map fun ((f, css), served) =>
    if k.refuses user fun _ => served then .unauthenticated
    else if !f.bound then .badRequest
    else if !css.any (·.any (!·.isEmpty)) then k.misshapen user .unauthenticated .forbidden
    else if served then .page (f.spec.tuples r.store (f.spec.bindGivens f.givens))
    else k.refused user .unauthenticated .forbidden

/-- Serve each feed of the read `p` to `u` (`Session.serve`), recording its
page for `/load`. -/
def serveFeeds (P : Policy) (s : Session) (u : Option User) (p : Proof) : Session :=
  p.feeds.foldl (fun s f => (s.serve P u f).1) s

/-- The answer to each read and `/load` of the case: a read's, with each of
its feeds' (`feedAnswers`), and the ids `/load` returns; by the
specification, or by the fact read `m` makes. -/
def JinagaSpec.FactReadCase.runWith (c : FactReadCase) (m : Option FactMutant) :
    List (Sum ((Nat × List String) × List FeedResponse) (List FactId)) :=
  (c.steps.foldl (fun (out, s) step => match step with
    | .save B => (out, { s with replicator := s.replicator.step c.policy (.save B) })
    | .read u gs =>
      let p : Proof := { spec := c.spec, givens := gs }
      let r := s.replicator
      match m with
      | some m =>
        let k := m.prepare (.of c.policy)
        let pages := feedAnswersWith m k r u p
        (out ++ [.inl ((readFactsWith m k r u p).key, pages.map (·.key))],
          { s with served := (pages.flatMap fun | .page ts => ts.flatten.map (u, ·) | _ => []) ++ s.served })
      | none => (out ++ [.inl ((r.readFacts c.policy u p).key, (feedAnswers c.policy r u p).map (·.key))],
          serveFeeds c.policy s u p)
    | .load u ids =>
      let loaded := match m with
        | some m => loadWith m s.replicator s.served u ids
        | none => s.replicator.load s.served u ids
      (out ++ [.inr ((loaded.map (·.id)).mergeSort (· ≤ ·))], s))
    (([] : List (Sum ((Nat × List String) × List FeedResponse) (List FactId))), ({ replicator := .empty } : Session))).1

def factReadVector (c : FactReadCase) : Json := Id.run do
  let mut s : Session := { replicator := .empty }
  let mut steps : Array Json := #[]
  for step in c.steps do
    let r := s.replicator
    match step with
    | .save B =>
      steps := steps.push (Json.mkObj [("save", Json.arr (B.map factToJson).toArray)])
      s := { s with replicator := r.step c.policy (.save B) }
    | .read u gs =>
      let p : Proof := { spec := c.spec, givens := gs }
      steps := steps.push (Json.mkObj [
        ("read", Json.mkObj [("user", userToJson u), ("givens", Json.arr (gs.map fun (g : Nat) => Json.num g).toArray)]),
        ("expected", readResponseToJson (r.readFacts c.policy u p)),
        ("feeds", Json.arr ((p.feeds.zip (feedAnswers c.policy r u p)).map fun (f, resp) => Json.mkObj [
          ("text", describeSpecification f.spec),
          ("givens", Json.arr (f.givens.map fun (g : Nat) => Json.num g).toArray),
          ("expected", feedResponseToJson resp)]).toArray)])
      s := serveFeeds c.policy s u p
    | .load u ids =>
      steps := steps.push (Json.mkObj [
        ("load", Json.mkObj [("user", userToJson u), ("ids", Json.arr (ids.map fun (x : Nat) => Json.num x).toArray)]),
        ("expected", Json.arr (((r.load s.served u ids).map (·.id)).mergeSort (· ≤ ·) |>.map fun (x : Nat) => Json.num x).toArray)])
  return Json.mkObj [
    ("name", c.name),
    ("description", c.description),
    ("source", c.source),
    ("specification", specificationToJson c.spec),
    ("text", describeSpecification c.spec),
    ("rules", rulesToJson c.rules),
    ("steps", Json.arr steps)]

/-- The mutants of canonical labelling on the normal form vectors
(`LabelMutants.lean`). With nothing varied the family is the procedure
(`Procedure.normalize_default`, `Procedure.canonKey_default`). Each case
catches the mutants it names, by another normal form (`catches`) or another
canonical key (`catchesByKey`); every mutant of `labelMutants` is caught by
some case; and the search without automorphism pruning (`noAutPruning`) gives
the same normal form and canonical key on every case of at most
`mutantUnknowns` unknowns it finishes. -/
def checkLabelMutants : IO Unit := do
  let specs (c : NormalFormCase) := c.share :: c.other.toList
  let byForm (P : Procedure) (s : Specification) : Bool := (P.normalize s).any (!·.beq s.normalize)
  let byKey (P : Procedure) (s : Specification) : Bool := (P.specCanonKey s).any (· != s.canonKey)
  for c in normalFormCases do
    for (label, how, differs) in c.catches.map (·, "normal form", byForm) ++ c.catchesByKey.map (·, "canonical key", byKey) do
      match labelMutants.find? (·.1 == label) with
      | none => throw <| IO.userError s!"normal form case {c.name}: no mutant named {label}"
      | some (_, P) =>
        unless (specs c).any (differs P) do
          throw <| IO.userError s!"normal form case {c.name} does not catch the mutant \"{label}\" by its {how}"
  for (label, _) in labelMutants do
    let by_ := normalFormCases.filter fun c => c.catches.contains label || c.catchesByKey.contains label
    if by_.isEmpty then throw <| IO.userError s!"no normal form vector catches the mutant \"{label}\""
    IO.println s!"  normal form mutant \"{label}\": caught by {by_.map (·.name)}"
  let (label, P) := noAutPruning
  let (small, large) := normalFormCases.partition fun c => (specs c).all (·.unknowns.length ≤ mutantUnknowns)
  let agrees (s : Specification) : Option Bool := do
    return (← P.normalize s).beq s.normalize && (← P.specCanonKey s) == s.canonKey
  let results := small.map fun c => (c.name, (specs c).mapM agrees)
  if let some (name, _) := results.find? (·.2.any (·.any (!·))) then
    throw <| IO.userError s!"the normal form mutant \"{label}\" changes the result on {name}"
  IO.println (s!"  normal form mutant \"{label}\": the same on every vector it finishes (gives up past {nodeCap} nodes " ++
    s!"on {(results.filter (·.2.isNone)).map (·.1)}; not run past {mutantUnknowns} unknowns, on {large.map (·.name)})")

/-- The fact read mutant family with no rule changed answers as
`Replicator.readFacts`; each case catches the mutants it names; every mutant
is caught by some case. -/
def checkFactReadCases : IO Unit := do
  for c in factReadCases do
    let oracle := c.runWith none
    unless c.runWith (some {}) == oracle do
      throw <| IO.userError s!"fact read case {c.name}: the mutant family differs from Replicator.readFacts or Replicator.feed"
    for label in c.catches do
      match factMutants.find? (·.1 == label) with
      | none => throw <| IO.userError s!"fact read case {c.name}: no mutant named {label}"
      | some (_, m) =>
        unless c.runWith (some m) != oracle do
          throw <| IO.userError s!"fact read case {c.name} does not catch the mutant \"{label}\""
  for (label, _) in factMutants do
    unless factReadCases.any (·.catches.contains label) do
      throw <| IO.userError s!"no fact read vector catches the mutant \"{label}\""

/-! ## Stream vectors -/

/-- The answers each request of the case sends, as `(stream, answer)`: by
`Streams.step`, or by the stream mutant `m`. -/
def JinagaSpec.StreamCase.runWith (c : StreamCase) (m : Option StreamMutant) : List (List (Nat × FeedResponse)) :=
  match m with
  | none => (c.requests.foldl (fun (out, s) q => let (s', a) := s.step c.policy q
      (out ++ [a.map fun (x, r) => (x.id, r.key)], s')) (([] : List (List (Nat × FeedResponse))), Streams.empty)).1
  | some m =>
    let k := Prepared.of c.policy
    (c.requests.foldl (fun (out, s) q => let (s', a) := streamStepWith m k s q
      (out ++ [a.map fun (i, r) => (i, r.key)], s')) (([] : List (List (Nat × FeedResponse))),
        ({ replicator := .empty } : MStreams))).1

def streamVector (c : StreamCase) : Json := Id.run do
  let answers := c.runWith none
  let steps := (c.steps.zip answers).map fun (step, a) =>
    let expected := ("expected", Json.arr (a.map fun (i, r) =>
      Json.mkObj [("stream", Json.num i), ("answer", feedResponseToJson r)]).toArray)
    match step with
    | .save B => Json.mkObj [("save", Json.arr (B.map factToJson).toArray), expected]
    | .subscribe u gs => Json.mkObj [("subscribe", Json.mkObj [("user", userToJson u),
        ("givens", Json.arr (gs.map fun (g : Nat) => Json.num g).toArray)]), expected]
  return Json.mkObj [
    ("name", c.name),
    ("description", c.description),
    ("source", c.source),
    ("feed", specificationToJson c.feed),
    ("text", describeSpecification c.feed),
    ("rules", rulesToJson c.rules),
    ("steps", Json.arr steps.toArray)]

/-- The stream mutant family with no field changed answers as
`Streams.step`; each case catches the mutants it names; every mutant is
caught by some case. -/
def checkStreamCases : IO Unit := do
  for c in streamCases do
    let oracle := c.runWith none
    unless c.runWith (some {}) == oracle do
      throw <| IO.userError s!"stream case {c.name}: the mutant family differs from Streams.step"
    for label in c.catches do
      match streamMutants.find? (·.1 == label) with
      | none => throw <| IO.userError s!"stream case {c.name}: no mutant named {label}"
      | some (_, m) =>
        unless c.runWith (some m) != oracle do
          throw <| IO.userError s!"stream case {c.name} does not catch the mutant \"{label}\""
  for (label, _) in streamMutants do
    unless streamCases.any (·.catches.contains label) do
      throw <| IO.userError s!"no stream vector catches the mutant \"{label}\""

/-! ## Established feed vectors (jinaga-spec#134) -/

/-- An established feed vector, as the mutant `m` answers it (with no field
changed, `Rule.established`, `Rule.candidates` and
`Specification.requestCorrespondences`): the rule, how many writing feeds it
has and how many established feeds they make, each one, with its text, when
there are at most 16; for a read, its feeds (`Specification.collapsed`), each
requested as below, whether some established feed corresponds to each
(`readShared`) and whether to all of them (`readAdmitted`, `Policy.shares`);
and for a request, the requested feed, the size of its
request (`Specification.request`, collapsed; `Form.size`), the places of the
established feeds the counts check leaves (`counted`), of those the size
check leaves (`sized`), of those the histogram check leaves (`candidates`),
and each candidate that corresponds with every correspondence
(`correspondences`). -/
def establishedVector (c : EstablishedCase) (m : EstablishedMutant := {}) : Json :=
  let pairs (γ : List (Name × Name)) : Json := Json.arr (γ.map fun (a, b) => Json.arr #[Json.str a, Json.str b]).toArray
  let ws := m.ruleFeeds c.rule
  let est := m.establish ws
  let shared (est : List Specification) (f : Specification) : Bool := !(m.answer est f).2.2.2.2.isEmpty
  let request : List (String × Json) := match c.feed with
    | none => []
    | some f =>
      let (size, counted, sized, candidates, found) := m.answer est f
      [("feed", specificationToJson f), ("feedText", Json.str (describeSpecification f)),
        ("requestSize", Lean.toJson size), ("counted", Json.arr (counted.map Lean.toJson).toArray),
        ("sized", Json.arr (sized.map Lean.toJson).toArray),
        ("candidates", Json.arr (candidates.map Lean.toJson).toArray),
        ("correspondences", Json.arr (found.map fun ((i : Nat), (γs : List (List (Name × Name)))) =>
          Json.mkObj [("established", Lean.toJson i), ("correspondences", Json.arr (γs.map pairs).toArray)]).toArray)]
  -- The read renamed (jinaga-spec#149): the keys of its feeds and its
  -- admission only when both are well formed, as the port builds no feeds of
  -- a read that is not.
  let renamed (s : Specification) : List (String × Json) := if c.relabelBy.isEmpty then [] else
    let t := m.relabel (renamingOf c.relabelBy) s
    let keys (s : Specification) := (m.readFeeds s).map m.readKey
    [("renaming", pairs c.relabelBy), ("renamed", specificationToJson t), ("renamedText", Json.str (describeSpecification t)),
      ("renamingLegal", Json.bool (m.legal s (renamingOf c.relabelBy))), ("readApart", Json.bool s.isApart),
      ("renamedWellFormed", Json.bool (isWellFormedDeep t))] ++
    if isWellFormedDeep s && isWellFormedDeep t then
      [("renamedSameKeys", Json.bool ((keys s).all (keys t).contains && (keys t).all (keys s).contains)),
        ("renamedReadAdmitted", Json.bool (m.admitRead est (shared est) (m.readFeeds t)).1)]
    else []
  let read : List (String × Json) := match c.read with
    | none => []
    | some s =>
      let fs := m.readFeeds s
      let (admitted, checked) := m.admitRead est (shared est) fs
      -- A read with many feeds lists none of them: their count, and how many
      -- were checked before the read was decided (jinaga-spec#144).
      let listed := if fs.length ≤ 16 then
          [("readFeedsText", Json.arr (fs.map fun f => Json.str (describeSpecification f)).toArray),
            ("readFeeds", Json.arr (fs.map specificationToJson).toArray),
            ("readShared", Json.arr (fs.map fun f => Json.bool (shared est f)).toArray)] else []
      [("read", specificationToJson s), ("readText", Json.str (describeSpecification s))] ++ listed ++
        [("readFeedCount", Lean.toJson fs.length), ("readChecked", Lean.toJson checked), ("readAdmitted", Json.bool admitted)] ++
        -- Both sides cut at what each condition's own paths need (jinaga-spec#165 T16, a candidate).
        (let o := ownEstablished
         let estO := o.establish (o.ruleFeeds c.rule)
         [("ownReadAdmitted", Json.bool (o.admitRead estO (fun f => !(o.answer estO f).2.2.2.2.isEmpty) (o.readFeeds s)).1)]) ++
        (if c.countDistinct then [("readDistinct", Lean.toJson (fs.map Specification.feedKey).eraseDups.length)] else []) ++
        -- The read and the rule placed onto the givens, the form both are cut
        -- from (jinaga-spec#165 T14, T15).
        (if c.placed then
          let ps := c.rule.share.placeGivens
          let pr := s.placeGivens
          [("placedShare", specificationToJson ps), ("placedShareText", Json.str (describeSpecification ps)),
            ("placedRead", specificationToJson pr), ("placedReadText", Json.str (describeSpecification pr))]
          else []) ++
        renamed s
  let readAdmitted (est : List Specification) : List Bool := c.read.toList.map fun s =>
    (m.admitRead est (shared est) (m.readFeeds s)).1
  let rewritten : List (String × Json) := match c.rewritten with
    | none => []
    | some s =>
      let est' := m.establish (m.ruleFeeds { c.rule with share := s })
      [("rewritten", specificationToJson s), ("rewrittenText", Json.str (describeSpecification s)),
        ("rewrittenEstablishedFeeds", Json.arr (est'.map specificationToJson).toArray),
        ("rewrittenEstablishedFeedsText", Json.arr (est'.map fun e => Json.str (describeSpecification e)).toArray),
        ("rewrittenSameFeeds", Json.bool (est'.map describeSpecification == est.map describeSpecification)),
        ("rewrittenSameKeys", Json.bool (est'.map Specification.feedKey == est.map Specification.feedKey))] ++
      (readAdmitted est').map fun b => ("rewrittenReadAdmitted", Json.bool b)
  let texts : List (String × Json) := if est.length ≤ 16 then
      [("establishedFeeds", Json.arr (est.map specificationToJson).toArray),
        ("establishedFeedsText", Json.arr (est.map fun e => Json.str (describeSpecification e)).toArray)] else []
  Json.mkObj ([("name", Json.str c.name), ("description", Json.str c.description), ("source", Json.str "jinaga-spec#134"),
    ("share", specificationToJson c.rule.share), ("shareText", Json.str (describeSpecification c.rule.share)),
    ("ruleFeeds", Lean.toJson ws.length), ("established", Lean.toJson est.length)] ++
    (if c.loads then [("loads", Json.bool c.rule.check.isNone)] else []) ++ texts ++ request ++ read ++ rewritten)

/-- Each case catches the mutants it names, and every mutant is caught by some
case. -/
def checkEstablishedCases : IO Unit := do
  for c in establishedCases do
    for label in c.catches do
      match establishedMutants.find? (·.1 == label) with
      | none => throw <| IO.userError s!"established case {c.name}: no mutant named {label}"
      | some (_, m) =>
        unless establishedVector c m != establishedVector c do
          throw <| IO.userError s!"established case {c.name} does not catch the mutant \"{label}\""
  for (label, _) in establishedMutants do
    unless establishedCases.any (·.catches.contains label) do
      throw <| IO.userError s!"no established vector catches the mutant \"{label}\""

/-! ## Feed identity vectors (jinaga-spec#115) -/

/-- The identity of a feed: its text's SHA-512, URL-safe base64 with no padding. -/
def feedIdentity (f : Feed) : String := Sha512.base64Url (Sha512.digest f.text.toUTF8)

def factRefToJson (r : FactRef) : Json := Json.mkObj [("type", r.type), ("hash", r.hash)]

/-- A feed vector's fields for one feed: the specification, its start, the
serialization (`Feed.text`) and identity of the feed it is, and the names of
its used givens in canonical order (`Feed.canonGivens`; all null if it is
none, `Feed.of`). -/
def feedFields (pre : String) (s : Specification) (start : List (Name × FactRef)) : List (String × Json) :=
  let field (n : String) := if pre.isEmpty then n else pre ++ n.capitalize
  let f := Feed.of s start
  [(field "feed", specificationToJson s), (field "feedText", describeSpecification s),
    (field "start", Json.mkObj (start.map fun (n, r) => (n, factRefToJson r))),
    (field "serialization", match f with | some f => Json.str f.text | none => Json.null),
    (field "identity", match f with | some f => Json.str (feedIdentity f) | none => Json.null),
    (field "canonGivens", match f with
      | some f => Json.arr (f.canonGivens.map fun e => Json.str e.1.name).toArray
      | none => Json.null)]

def feedIdentityVector (c : FeedIdentityCase) : Json :=
  Json.mkObj ([("name", Json.str c.name), ("description", Json.str c.description)] ++ feedFields "" c.feed c.start ++
    match c.other with
    | some (o, st) => feedFields "other" o st ++ [("same", Json.bool c.same)]
    | none => [])

/-- Every order of the items: the first inserted at each place of each order
of the rest. -/
def orderings {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (orderings xs).flatMap fun o => (List.range (o.length + 1)).map fun i => o.take i ++ x :: o.drop i

/-- The items come in the order of their keys. -/
def sortedBy {α : Type} (key : α → List Nat) : List α → Bool
  | a :: b :: rest => decide (key a ≤ key b) && sortedBy key (b :: rest)
  | _ => true

/-- The least of the keys; the first, if several. -/
def leastKey : List (List Nat) → List Nat
  | [] => []
  | k :: ks => minByKey id k ks

/-- The key of the design before jinaga-spec#129, with the used givens in the
order `o`: their types and start facts, then the canonical key of the form
inside them. -/
def keyIn (f : Feed) (o : List (Label × FactRef)) : List Nat :=
  listKey (fun e : Name × FactRef => nameKey e.1 ++ refKey e.2) (o.map typeAndStart) ++
    (f.spec.form.canon (o.map (·.1.name))).2

/-- What a feed-identity mutant must do on the vectors: be caught by a named
vector, give every vector's key, or decide every pair of vectors as the key
does while giving keys of its own. -/
inductive MutantExpect where
  | caught
  | sameKey
  | sameDecisions

/-- The wrong identities a reasonable implementer might compute, each a key
of a feed (jinaga-spec#115), and two right ones: the key of the givens
written in the reverse order, and the key of the design before
jinaga-spec#129, the least over every ordering of the givens. -/
def feedIdentityMutants : List (String × (Feed → List Nat) × MutantExpect) :=
  let formKey (f : Feed) (o : List (Label × FactRef)) := (f.spec.form.canon (o.map (·.1.name))).2
  let noStarts (f : Feed) : Feed := { f with given := f.given.map fun e => (e.1, { type := e.1.type, hash := "" }) }
  [ -- jinaga.js's `computeFeedHash`: the used givens and the unknowns numbered as written, nothing sorted.
    ("the skeleton in written order", fun f =>
      let s := ({ f with given := f.used } : Feed).spec
      let name (x : Name) : Name := match indexIn x (s.given.map (·.name)) with
        | some i => "g" ++ toString i
        | none => canonicalName "u" s.unknowns s.unknowns x
      specKey { s.relabel name with given := s.given.map fun l => { l with name := name l.name } } ++
        listKey refKey (f.used.map (·.2)), .caught),
    ("start facts in written given order", fun f => (noStarts f).key ++ listKey refKey (f.given.map (·.2)), .caught),
    ("ignoring the start facts", fun f => (noStarts f).key, .caught),
    -- The givens coloured by type alone, as every node is, and their start
    -- facts listed after the key in the order the labelling numbers them:
    -- which of the givens a symmetry of the form exchanges it numbers first
    -- depends on how they were written.
    ("givens coloured by type only, start facts in canonical order", fun f =>
      let k := f.form.canon [] noColour
      k.2 ++ listKey refKey ((k.1.filterMap f.start).map (·.2)), .caught),
    -- An unknown equated with a given, `x [x = g]`, merged into it.
    ("ignoring the tuple", fun f =>
      let alias : Match → Option (Name × Name)
        | .mk u [.path ⟨[], y, []⟩] => if f.given.any (·.1.name == y) then some (u.name, y) else none
        | _ => none
      let r := f.matchList.filterMap alias
      Feed.key { f with matchList := relabelMatches (renamingOf r) (f.matchList.filter fun m => (alias m).isNone) }, .caught),
    -- The givens in the first ordering by type that gives the least form, and
    -- their start facts in that order: which ordering that is, among those a
    -- symmetry of the form exchanges, depends on how the givens were written.
    ("an indexing that depends on the assignment picked", fun f =>
      let byType := (orderings f.used).filter (sortedBy fun e => nameKey e.1.type)
      let least := leastKey (byType.map (formKey f))
      match byType.find? (formKey f · == least) with
      | some o => keyIn f o
      | none => [], .caught),
    -- The design before jinaga-spec#129, but taking the first ordering that
    -- lists the givens by type and start fact, not the least key over them.
    ("the first sorted ordering, not the least", fun f =>
      match (orderings f.used).filter (sortedBy fun e => nameKey e.1.type ++ refKey e.2) with
      | o :: _ => keyIn f o
      | [] => [], .caught),
    ("the givens written in the reverse order", fun f => Feed.key { f with given := f.given.reverse }, .sameKey),
    ("the least over every ordering of the givens (before jinaga-spec#129)", fun f =>
      leastKey ((orderings f.used).map (keyIn f)), .sameDecisions)]

/-- The bytes of a hex string. -/
def hexBytes (s : String) : ByteArray :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
  let rec go : List Char → List UInt8
    | a :: b :: rest => (digit a * 16 + digit b).toUInt8 :: go rest
    | _ => []
  ⟨(go s.toList).toArray⟩

/-- The reference SHA-512 gives every content-hash vector's hash
(`vectors/content-hash/`), which Node's crypto and jinaga.js's primitives also
give. -/
def checkSha512 (dir : System.FilePath) : IO Unit := do
  let files ← dir.readDir
  if files.isEmpty then throw <| IO.userError s!"no content-hash vectors in {dir}"
  for e in files do
    let v ← IO.ofExcept (Json.parse (← IO.FS.readFile e.path))
    let bytes : ByteArray := match v.getObjValAs? Nat "ramp" with
      | .ok n => ⟨(List.range n).toArray.map (·.toUInt8)⟩
      | .error _ => hexBytes ((v.getObjValAs? String "bytes").toOption.getD "")
    unless some (Sha512.base64 (Sha512.digest bytes)) == (v.getObjValAs? String "hash").toOption do
      throw <| IO.userError s!"Sha512.digest is not SHA-512 on {e.fileName}"

/-- The reference SHA-512 gives every content-hash vector's hash; each case
with no other feed has no identity; each pair is one feed exactly when the
case says so; each mutant is caught by a named vector, or gives every
vector's key. -/
def checkFeedIdentityCases : IO Unit := do
  -- The content-hash vectors are written by hand, not by this program: read
  -- from the checkout, whatever directory the vectors are written to.
  checkSha512 ("vectors" / "content-hash")
  let pairs := feedIdentityCases.filterMap fun c => do
    let (o, st) ← c.other
    pure (c, (← Feed.of c.feed c.start), (← Feed.of o st))
  for c in feedIdentityCases do
    if c.other.isNone && (Feed.of c.feed c.start).isSome then
      throw <| IO.userError s!"feed identity case {c.name}: a case with no other feed must have no identity"
  for (c, f, g) in pairs do
    unless (f.key == g.key) == c.same do
      throw <| IO.userError s!"feed identity case {c.name}: the keys are not as the case says"
  for (label, m, expect) in feedIdentityMutants do
    let by_ := pairs.filter fun (c, f, g) => (m f == m g) != c.same
    match expect with
    | .caught =>
      if by_.isEmpty then throw <| IO.userError s!"no feed identity vector catches the mutant \"{label}\""
      IO.println s!"  feed identity mutant \"{label}\" caught by {", ".intercalate (by_.map (·.1.name))}"
    | .sameKey =>
      for (c, f, g) in pairs do
        unless m f == f.key && m g == g.key do
          throw <| IO.userError s!"feed identity mutant \"{label}\" changes the key of {c.name}"
      IO.println s!"  feed identity mutant \"{label}\" gives every vector's key"
    | .sameDecisions =>
      if let some (c, _, _) := by_.head? then
        throw <| IO.userError s!"feed identity mutant \"{label}\" decides {c.name} otherwise"
      IO.println s!"  feed identity mutant \"{label}\" decides every vector as the key does"

/-- A purge vector (jinaga-spec#165 T19): cut G under the purge conditions,
what it delivers, what the read permits under them, the checks, and what the
purge of the root keeps. -/
def purgeVector (c : PurgeCase) : Json :=
  let s := c.feed.spec
  let env := c.feed.env
  let g := c.feed.graph
  let t := s.purgeForm c.pcs
  let pg := t.purgeTags c.pcs
  let fs := s.feedsUnder c.pcs
  let ids := fun (l : List FactId) => Json.arr ((l.eraseDups.mergeSort (· ≤ ·)).map fun (id : FactId) => Json.num id).toArray
  Json.mkObj [
    ("name", c.feed.name),
    ("description", c.feed.description),
    ("source", c.feed.source),
    ("specification", specificationToJson s),
    ("text", describeSpecification s),
    ("purgeConditions", Json.arr (c.pcs.map inverseToJson).toArray),
    ("givens", Json.mkObj (c.feed.givens.map fun (n, id) => (n, Json.num id))),
    ("graph", Json.arr (g.map factToJson).toArray),
    ("root", Json.num c.root),
    ("givenUp", c.givenUp),
    ("expected", Json.mkObj [
      ("purgeForm", inverseToJson t),
      ("purgeTags", Json.arr (pg.map Json.str).toArray),
      ("feeds", Json.arr (fs.map inverseToJson).toArray),
      ("delivered", ids (deliver fs g env)),
      ("permitted", ids (t.permitted g env pg)),
      ("withholdPChecks", Json.bool (withholdPChecks t fs pg)),
      ("withholdsP", Json.bool (withholdsPOn t fs g env (g.purgeKeeps c.pcs c.root) pg)),
      ("spares", Json.bool (purgeSpares t pg c.pcs g env c.root)),
      ("triggers", ids (g.triggers c.pcs c.root)),
      ("kept", ids ((g.purge c.pcs c.root).map (·.id))),
      ("deliveredFromPurge", ids (deliver fs (g.purge c.pcs c.root) env)),
      ("guardedRead", Json.bool (s.isGuardedRead c.pcs)),
      ("shaped", Json.arr (c.pcs.map fun pc => Json.bool pc.isShaped).toArray),
      ("topped", Json.arr (c.pcs.map fun pc => Json.bool pc.isTopped).toArray),
      ("deliversTriggers", Json.bool (deliversTriggers c.pcs fs g env)),
      ("roots", ids (g.roots c.pcs)),
      ("sparesTriggers", Json.bool (g.sparesTriggers c.pcs)),
      ("unchained", Json.bool (isUnchained c.pcs)),
      ("purgedRoots", ids ((g.purgeRoots c.pcs).map (·.id)))])]

/-! ## Feed log vectors (jinaga-spec#158) -/

def feedLogRowToJson (r : FeedLog.Row) : Json :=
  Json.mkObj [("position", Json.num r.pos), ("tuple", Json.num r.tup)]

def feedLogEventToJson : FeedLog.Event → Json
  | .begin w ts => Json.mkObj [("begin", Json.mkObj [("writer", Json.num w),
      ("tuples", Json.arr (ts.map fun (t : Nat) => Json.num t).toArray)])]
  | .commit w => Json.mkObj [("commit", Json.mkObj [("writer", Json.num w)])]
  | .abort w => Json.mkObj [("abort", Json.mkObj [("writer", Json.num w)])]
  | .remove t => Json.mkObj [("remove", Json.mkObj [("tuple", Json.num t)])]
  | .snap r => Json.mkObj [("snap", Json.mkObj [("reader", Json.num r)])]
  | .read r l => Json.mkObj [("read", Json.mkObj [("reader", Json.num r), ("limit", Json.num l)])]

def feedLog158EventToJson : FeedLog.Event158 → Json
  | .reserve c => Json.mkObj [("reserve", Json.mkObj [("count", Json.num c)])]
  | .insert f ts => Json.mkObj [("insert", Json.mkObj [("first", Json.num f),
      ("tuples", Json.arr (ts.map fun (t : Nat) => Json.num t).toArray)])]
  | .complete f => Json.mkObj [("complete", Json.mkObj [("first", Json.num f)])]
  | .abort f => Json.mkObj [("abort", Json.mkObj [("first", Json.num f)])]
  | .append ts => Json.mkObj [("append", Json.mkObj [("tuples", Json.arr (ts.map fun (t : Nat) => Json.num t).toArray)])]
  | .remove t => Json.mkObj [("remove", Json.mkObj [("tuple", Json.num t)])]
  | .snap r => Json.mkObj [("snap", Json.mkObj [("reader", Json.num r)])]
  | .read r l => Json.mkObj [("read", Json.mkObj [("reader", Json.num r), ("limit", Json.num l)])]

def feedLogCacheEventToJson : FeedLog.CEvent → Json
  | .begin p ts => Json.mkObj [("begin", Json.mkObj [("process", Json.num p),
      ("tuples", Json.arr (ts.map fun (t : Nat) => Json.num t).toArray)])]
  | .commit p => Json.mkObj [("commit", Json.mkObj [("process", Json.num p)])]
  | .abort p => Json.mkObj [("abort", Json.mkObj [("process", Json.num p)])]
  | .evict p => Json.mkObj [("evict", Json.mkObj [("process", Json.num p)])]
  | .remove t => Json.mkObj [("remove", Json.mkObj [("tuple", Json.num t)])]
  | .done p => Json.mkObj [("done", Json.mkObj [("process", Json.num p)])]
  | .deliver p => Json.mkObj [("deliver", Json.mkObj [("process", Json.num p)])]
  | .listen p => Json.mkObj [("listen", Json.mkObj [("process", Json.num p)])]
  | .deaf p => Json.mkObj [("deaf", Json.mkObj [("process", Json.num p)])]
  | .token p r => Json.mkObj [("token", Json.mkObj [("process", Json.num p), ("reader", Json.num r)])]
  | .stmt r l => Json.mkObj [("stmt", Json.mkObj [("reader", Json.num r), ("limit", Json.num l)])]
  | .offer r => Json.mkObj [("offer", Json.mkObj [("reader", Json.num r)])]
  | .read p r l => Json.mkObj [("read", Json.mkObj [("process", Json.num p), ("reader", Json.num r),
      ("limit", Json.num l)])]

def feedLogPage (a : List FeedLog.Row × Nat) : Json :=
  Json.mkObj [("page", Json.arr (a.1.map feedLogRowToJson).toArray), ("bookmark", Json.num a.2)]

def feedLogCachePage (a : List FeedLog.Row × FeedLog.Bookmark × Bool) : Json :=
  Json.mkObj [("page", Json.arr (a.1.map feedLogRowToJson).toArray),
    ("bookmark", Json.mkObj [("generation", Json.num a.2.1.gen), ("position", Json.num a.2.1.pos)]),
    ("cached", Json.bool a.2.2)]

def recoveryEventToJson : FeedLog.Recovery.Event → Json
  | .issue k => Json.mkObj [("issue", Json.mkObj [("save", Json.num k)])]
  | .save k i => Json.mkObj [("save", Json.mkObj [("save", Json.num k), ("fact", Json.num i)])]
  | .ret k => Json.mkObj [("ret", Json.mkObj [("save", Json.num k)])]
  | .lost k => Json.mkObj [("lost", Json.mkObj [("save", Json.num k)])]
  | .generation i => Json.mkObj [("generation", Json.mkObj [("fact", Json.num i)])]
  | .query i => Json.mkObj [("query", Json.mkObj [("fact", Json.num i)])]
  | .remove i => Json.mkObj [("remove", Json.mkObj [("fact", Json.num i)])]
  | .append i => Json.mkObj [("append", Json.mkObj [("fact", Json.num i)])]
  | .fail i => Json.mkObj [("fail", Json.mkObj [("fact", Json.num i)])]
  | .advance => Json.mkObj [("advance", Json.mkObj [])]
  | .crash => Json.mkObj [("crash", Json.mkObj [])]
  | .fence => Json.mkObj [("fence", Json.mkObj [])]
  | .recover => Json.mkObj [("recover", Json.mkObj [])]
  | .reinit => Json.mkObj [("reinit", Json.mkObj [])]
  | .deploy => Json.mkObj [("deploy", Json.mkObj [])]
  | .snap r => Json.mkObj [("snap", Json.mkObj [("reader", Json.num r)])]
  | .read r l => Json.mkObj [("read", Json.mkObj [("reader", Json.num r), ("limit", Json.num l)])]

def recoveryVector (c : FeedLog.Recovery.RCase) : Json :=
  let nats (xs : List Nat) : Json := Json.arr (xs.map fun (x : Nat) => Json.num x).toArray
  let rows (rs : List FeedLog.Row) : Json := Json.arr (rs.map feedLogRowToJson).toArray
  let s := (FeedLog.Recovery.init c.feed).run c.feed c.events
  Json.mkObj [
    ("name", c.name),
    ("description", c.description),
    ("source", "jinaga-spec FeedLogRecovery.lean"),
    ("feed", Json.arr (c.feed.map fun t => Json.mkObj [("facts", nats t.facts),
      ("witnesses", Json.arr (t.witnesses.map nats).toArray)]).toArray),
    ("steps", Json.arr (c.events.map recoveryEventToJson).toArray),
    ("expected", Json.mkObj [
      ("facts", nats s.facts),
      ("rows", rows s.db.rows),
      ("removed", nats s.db.removed),
      ("high", Json.num s.high),
      ("served", nats s.served),
      ("reader", Json.mkObj [("bookmark", Json.num (s.readers 0).bookmark), ("got", rows (s.readers 0).got)])])]

def feedLogVector {ε α : Type} (toJson : ε → Json) (expected : α → Json) (answers : List ε → List (Option α))
    (c : FeedLog.Case ε) : Json :=
  let steps := (c.events.zip (answers c.events)).map fun (e, a) =>
    match toJson e, a with
    | Json.obj kvs, some a => Json.obj (kvs.insert "expected" (expected a))
    | j, _ => j
  Json.mkObj [
    ("name", c.name),
    ("description", c.description),
    ("source", c.source),
    ("steps", Json.arr steps.toArray)]

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD "vectors"
  let splitDir := root / "split"
  let wfDir := root / "well-formed"
  let inverseDir := root / "inverse"
  let cascadeDir := root / "cascade"
  let feedsDir := root / "feeds"
  let purgeDir := root / "purge"
  IO.FS.createDirAll purgeDir
  for c in purgeCases do
    IO.FS.writeFile (purgeDir / s!"{c.feed.name}.json") ((purgeVector c).pretty ++ "\n")
  let distinctDir := root / "distinct-labels"
  IO.FS.createDirAll distinctDir
  for name in distinctLabelsCoverage do
    unless distinctLabelsCases.any (·.name == name) do
      throw <| IO.userError s!"no distinct-labels vector named {name}"
  for c in distinctLabelsCases do
    checkDistinctLabels c
    IO.FS.writeFile (distinctDir / s!"{c.name}.json") ((distinctLabelsVector c).pretty ++ "\n")
  let chainDir := root / "chain"
  IO.FS.createDirAll chainDir
  checkChainCases false chainCases chainMutants [.joinsBefore, .namesOnlyHost, .oneExistential]
  unless chainCases.any fun c => c.spec.given.any (!·.2.isEmpty) do
    throw <| IO.userError "no chain vector has a condition on a given"
  for c in chainCases do
    IO.FS.writeFile (chainDir / s!"{c.name}.json") ((chainVector false c).pretty ++ "\n")
  let polarDir := root / "polar-chain"
  IO.FS.createDirAll polarDir
  checkChainCases true (polarCases ++ chainCases.filter (·.errors.isEmpty)) polarMutants [.onePerPolarity]
  for c in polarCases do
    IO.FS.writeFile (polarDir / s!"{c.name}.json") ((chainVector true c).pretty ++ "\n")
  let gateDir := root / "gate"
  IO.FS.createDirAll gateDir
  checkGateCases
  for c in gateCases do
    IO.FS.writeFile (gateDir / s!"{c.name}.json") ((gateVector c).pretty ++ "\n")
  let contextChainDir := root / "context-chain"
  IO.FS.createDirAll contextChainDir
  checkContextChainCases
  for c in contextChainCases do
    IO.FS.writeFile (contextChainDir / s!"{c.name}.json") ((contextChainVector c).pretty ++ "\n")
  let contentDir := root / "content"
  IO.FS.createDirAll contentDir
  checkContentCases
  for c in contentCases do
    match contentVector c with
    | .ok v => IO.FS.writeFile (contentDir / s!"{c.name}.json") (v.pretty ++ "\n")
    | .error e => throw <| IO.userError e
  let normalFormDir := root / "normal-form"
  IO.FS.createDirAll normalFormDir
  unless (tiedUnknowns false).normalize.beq (tiedUnknowns true).normalize do
    throw <| IO.userError "tiedUnknowns has two normal forms"
  checkLabelMutants
  for c in normalFormCases do
    if let some o := c.other then
      unless c.share.normalize.beq o.normalize == c.same do
        throw <| IO.userError s!"{c.name}: the normal forms are not as the case says"
    -- A legal renaming keeps the normal form (`normalize_relabel`).
    if !c.renamedBy.isEmpty && c.share.isLegalRenaming (renamingOf c.renamedBy) && !c.same then
      throw <| IO.userError s!"{c.name}: a legal renaming with another normal form"
    IO.FS.writeFile (normalFormDir / s!"{c.name}.json") ((normalFormVector c).pretty ++ "\n")
  let feedIdentityDir := root / "feed-identity"
  IO.FS.createDirAll feedIdentityDir
  checkFeedIdentityCases
  for c in feedIdentityCases do
    IO.FS.writeFile (feedIdentityDir / s!"{c.name}.json") ((feedIdentityVector c).pretty ++ "\n")
  let factReadDir := root / "fact-read"
  IO.FS.createDirAll factReadDir
  checkFactReadCases
  for c in factReadCases do
    IO.FS.writeFile (factReadDir / s!"{c.name}.json") ((factReadVector c).pretty ++ "\n")
  let establishedDir := root / "established"
  IO.FS.createDirAll establishedDir
  checkEstablishedCases
  for c in establishedCases do
    IO.FS.writeFile (establishedDir / s!"{c.name}.json") ((establishedVector c).pretty ++ "\n")
  let feedLogDir := root / "feed-log"
  IO.FS.createDirAll feedLogDir
  match FeedLog.checkCases with
  | .error msg => throw <| IO.userError msg
  | .ok () => pure ()
  for c in FeedLog.cases do
    IO.FS.writeFile (feedLogDir / s!"{c.name}.json")
      ((feedLogVector feedLogEventToJson feedLogPage FeedLog.answers c).pretty ++ "\n")
  let upgradeDir := root / "feed-log-upgrade"
  IO.FS.createDirAll upgradeDir
  for c in FeedLog.upgradeCases do
    IO.FS.writeFile (upgradeDir / s!"{c.name}.json")
      ((feedLogVector feedLog158EventToJson feedLogPage FeedLog.answers158 c).pretty ++ "\n")
  let cacheDir := root / "feed-log-cache"
  IO.FS.createDirAll cacheDir
  for c in FeedLog.cacheCases do
    IO.FS.writeFile (cacheDir / s!"{c.name}.json")
      ((feedLogVector feedLogCacheEventToJson feedLogCachePage FeedLog.cacheAnswers c).pretty ++ "\n")
  let recoveryDir := root / "feed-log-recovery"
  IO.FS.createDirAll recoveryDir
  match FeedLog.Recovery.checkCases with
  | .error msg => throw <| IO.userError msg
  | .ok () => pure ()
  for c in FeedLog.Recovery.recoveryCases do
    IO.FS.writeFile (recoveryDir / s!"{c.name}.json") ((recoveryVector c).pretty ++ "\n")
  let streamDir := root / "feed-stream"
  IO.FS.createDirAll streamDir
  checkStreamCases
  for c in streamCases do
    IO.FS.writeFile (streamDir / s!"{c.name}.json") ((streamVector c).pretty ++ "\n")
  IO.FS.createDirAll feedsDir
  IO.FS.createDirAll splitDir
  IO.FS.createDirAll wfDir
  IO.FS.createDirAll inverseDir
  IO.FS.createDirAll cascadeDir
  let inverseAll := inverseCases ++ randomInverseCases "random-" 1 12 ++ randomInverseCases "random-batch-" 3 6
  for (shape, shows) in inverseCoverage do
    unless inverseAll.any shows do
      throw <| IO.userError s!"no inverse vector shows {shape}"
  for c in inverseAll do
    -- The hypotheses of `read_reduceGivenConditions`, for the label the
    -- reduction picks.
    unless isWellFormed c.reduced do
      throw <| IO.userError s!"inverse case {c.name} is not well-formed"
    if c.conditioned.labels.contains (givenConditionsLabel c.conditioned) then
      throw <| IO.userError s!"inverse case {c.name}: the reduction's label is already used"
    -- The inverses keep the specification's nesting, so a reuse stays out of
    -- scope (jinaga/jinaga-spec#71).
    for i in inverses c.reduced do
      if redeclares (i.given.map (·.name)) i.matchList then
        throw <| IO.userError s!"inverse case {c.name}: an inverse declares a name already in scope"
    if c.unchanged != sameSet (c.conditioned.read c.graph c.env) (c.conditioned.read (c.graph ++ c.batch) c.env) then
      throw <| IO.userError s!"inverse case {c.name} {if c.unchanged then "changes" else "does not change"} the result"
    IO.FS.writeFile (inverseDir / s!"{c.name}.json") ((inverseVector c).pretty ++ "\n")
  for c in cases do
    -- Every specification the split vectors use is one the theorem covers.
    unless isWellFormed c.spec do
      throw <| IO.userError s!"split case {c.name} is not well-formed"
    IO.FS.writeFile (splitDir / s!"{c.name}.json") ((caseToJson c).pretty ++ "\n")
  checkConnectedMutants
  checkProductMutants (wellFormedCases ++ productCases)
  for c in wellFormedCases ++ productCases do
    checkIntent c
    IO.FS.writeFile (wfDir / s!"{c.name}.json") ((wellFormedCaseToJson c).pretty ++ "\n")
  let feedAll := feedCases ++ randomFeedCases 6 ++ randomFeedCases 3 genChildSpec 12 "random-children"
  for (shape, shows) in feedCoverage do
    unless feedAll.any shows do
      throw <| IO.userError s!"no feed vector shows {shape}"
  for c in feedAll do
    let s := withDistinctLabels c.spec
    unless isWellFormedDeep c.spec do
      throw <| IO.userError s!"feed case {c.name} is not well-formed"
    -- `withDistinctLabels_eq_self`, and `withDistinctLabels_distinct`.
    if feedReady c.spec && describeSpecification s != describeSpecification c.spec then
      throw <| IO.userError s!"feed case {c.name} repeats no label, but is renamed"
    unless feedReady s do
      throw <| IO.userError s!"feed case {c.name}: the renamed specification repeats a label"
    unless isConnectedDeep s do
      throw <| IO.userError s!"feed case {c.name} has a disconnected feed or descendant"
    -- The vector's results are what a replica holding what the feeds deliver
    -- reads (`feeds_cover`), child specifications' included. `readsOf` lists
    -- exactly the results `Reads` gives, up to `Result.SetEq`
    -- (`reads_iff_readsOf`); `sameResults` compares them by `Result.key`.
    unless sameResults (c.spec.readsOf (replica c.spec c.graph c.env (delivered s c.graph c.env) []) c.env)
        (c.spec.readsOf c.graph c.env) do
      throw <| IO.userError s!"feed case {c.name}: a replica holding what the feeds deliver reads something else"
    -- Likewise cut at what each condition depends on (jinaga-spec#156), and
    -- each of those feeds has the key of a feed of some writing of the read.
    unless sameResults (c.spec.readsOf (replica c.spec c.graph c.env (deliver (dependentFeeds s) c.graph c.env) []) c.env)
        (c.spec.readsOf c.graph c.env) do
      throw <| IO.userError s!"feed case {c.name}: a replica holding what the dependent feeds deliver reads something else"
    -- Cut at what each condition's own paths need (`ownFeeds`, jinaga-spec#165 T16, a candidate):
    -- a replica holding what those feeds deliver reads the results too (`ownFeeds_cover`).
    unless sameResults (c.spec.readsOf (replica c.spec c.graph c.env (deliver (ownFeeds s) c.graph c.env) []) c.env)
        (c.spec.readsOf c.graph c.env) do
      throw <| IO.userError s!"feed case {c.name}: a replica holding what the own-paths feeds deliver reads something else"
    let written := c.spec.writings.flatMap fun w => (Specification.writtenFeeds w).map Specification.feedKey
    unless (dependentFeeds s).all (written.contains ·.feedKey) do
      throw <| IO.userError s!"feed case {c.name}: a dependent feed has the key of no feed of a writing"
    -- Each other order of a read apart that is apart has the read's dependent
    -- feed keys (`dependentReadKeys_reorders`).
    if c.spec.isApart then
      for t in c.spec.reorderings do
        unless c.spec.isReorderOf t do
          throw <| IO.userError s!"feed case {c.name}: a reordering is not a reorder of the read"
        if t.isApart && c.spec.isReorderOf t &&
            !sameSet ((dependentFeeds c.spec).map Specification.readKey) ((dependentFeeds t).map Specification.readKey) then
          throw <| IO.userError s!"feed case {c.name}: an order apart has other dependent feed keys"
    IO.FS.writeFile (feedsDir / s!"{c.name}.json") ((feedVector c).pretty ++ "\n")
  CascadeVectors.checkMutants
  for c in JinagaSpec.Cascade.cases do
    CascadeVectors.check c
    IO.FS.writeFile (cascadeDir / s!"{c.name}.json") ((CascadeVectors.vector c).pretty ++ "\n")
  IO.println s!"wrote {cases.length} split vectors to {splitDir}, {wellFormedCases.length} well-formedness vectors to {wfDir}, {inverseAll.length} inverse vectors to {inverseDir}, {feedAll.length} feed vectors to {feedsDir}, {distinctLabelsCases.length} renaming vectors to {distinctDir}, {contentCases.length} content vectors to {contentDir}, {factReadCases.length} fact read vectors to {factReadDir}, {streamCases.length} stream vectors to {streamDir}, and {establishedCases.length} established feed vectors to {establishedDir}"
