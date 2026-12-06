import JinagaSpec

/-!
# Random specifications and graphs

Shared by the randomized checks (`Check.lean`, `CheckInverse.lean`). Every
specification `genSpec` makes is well scoped by construction.
-/
open JinagaSpec Build

deriving instance Inhabited for Fact

abbrev Gen := StateM (StdGen × Nat)

def below (n : Nat) : Gen Nat :=
  modifyGet fun (g, k) => let (x, g') := randNat g 0 (n - 1); (x, (g', k))

def chance (num den : Nat) : Gen Bool := do return (← below den) < num

def pick [Inhabited α] (xs : List α) : Gen α := do return xs[← below xs.length]!

def fresh : Gen Nat := modifyGet fun (g, k) => (k, (g, k + 1))

def repeatGen (n : Nat) (x : Gen α) : Gen (List α) := do
  let mut out := []
  for _ in [0:n] do out := (← x) :: out
  return out.reverse

/-! ## Facts and roles in a specification -/

mutual
  def typesInMatches : List Match → List Name
    | [] => []
    | .mk u cs :: rest => u.type :: (typesInConditions cs ++ typesInMatches rest)
  def typesInConditions : List Condition → List Name
    | [] => []
    | c :: cs => typesInCondition c ++ typesInConditions cs
  def typesInCondition : Condition → List Name
    | .path c => (c.rolesLeft ++ c.rolesRight).map (·.predecessorType)
    | .existential _ ms => typesInMatches ms
end

mutual
  def rolesInMatches : List Match → List Role
    | [] => []
    | .mk _ cs :: rest => rolesInConditions cs ++ rolesInMatches rest
  def rolesInConditions : List Condition → List Role
    | [] => []
    | c :: cs => rolesInCondition c ++ rolesInConditions cs
  def rolesInCondition : Condition → List Role
    | .path c => c.rolesLeft ++ c.rolesRight
    | .existential _ ms => rolesInMatches ms
end

/-! ## Random graphs -/

/-- Every type appears, so that a match has candidates. Each fact points, by
each role, to zero, one or two facts of that role's type. -/
def genGraph (s : Specification) (size : Nat) : Gen Graph := do
  let types := (s.given.map (·.type) ++ typesInMatches s.matchList).eraseDups
  let roles := (rolesInMatches s.matchList).eraseDups
  let types := if types.isEmpty then ["T"] else types
  let skeleton : List (Nat × Name) := (List.range size).map fun i => (i, types[i % types.length]!)
  let mut facts : Graph := []
  for (i, type) in skeleton do
    let mut preds : List (Name × Nat) := []
    for role in roles do
      if ← chance 3 4 then
        let targets := (skeleton.filter fun (j, t) => t == role.predecessorType && j != i).map (·.1)
        if !targets.isEmpty then
          preds := (role.name, ← pick targets) :: preds
          if ← chance 1 4 then preds := (role.name, ← pick targets) :: preds
    facts := facts ++ [{ id := i, type := type, predecessors := preds }]
  return facts

def genEnv (s : Specification) (g : Graph) : Gen Env := do
  let mut ids := []
  for l in s.given do
    let candidates := (g.filter (·.type == l.type)).map (·.id)
    let id ← if candidates.isEmpty then pure 0 else pick candidates
    ids := ids ++ [id]
  return s.bindGivens ids

/-! ## Random specifications, well scoped by construction -/

/-- Most specifications use one fact type, so that two walks often meet. -/
def factTypes : Gen (List Name) := do
  return if ← chance 3 4 then ["A"] else ["A", "B"]

def genRoles (types : List Name) : Gen (List Role) := do
  let length ← pick [0, 0, 1, 1, 1, 2]
  repeatGen length (do return role (← pick ["x", "y"]) (← pick types))

def genPath (types scope : List Name) : Gen Condition := do
  return path (← genRoles types) (← pick scope) (← genRoles types)

partial def genMatch (maxDepth : Nat) (types scope : List Name) (name type : Name) (depth : Nat) : Gen Match := do
  let scope' := name :: scope
  let root ← genPath types scope
  let mut conditions := [root]
  for _ in [0:(← below 3)] do
    if depth < maxDepth && (← chance 1 3) then
      let inner ← genMatch maxDepth types scope' s!"e{← fresh}" (← pick types) (depth + 1)
      let mut inners := [inner]
      -- Sometimes a second match, which may join the first.
      if ← chance 1 3 then
        inners := inners ++ [← genMatch maxDepth types (inner.unknown.name :: scope') s!"e{← fresh}" (← pick types) (depth + 1)]
      conditions := conditions ++ [if ← chance 1 2 then exists' inners else notExists inners]
    else
      conditions := conditions ++ [← genPath types scope]
  return .mk { name := name, type := type } conditions

mutual
  /-- Labels declared inside existential conditions, at any depth. -/
  partial def innerNamesMatches : List Match → List Name
    | [] => []
    | .mk _ cs :: rest => cs.flatMap innerNamesCondition ++ innerNamesMatches rest
  partial def innerNamesCondition : Condition → List Name
    | .path _ => []
    | .existential _ ms => ms.map (·.unknown.name) ++ innerNamesMatches ms
end

/-- `maxDepth` bounds how deeply existential conditions nest. With `reuse`, a
match sometimes takes a name an earlier existential condition declared, which
the parser allows because that name went out of scope with the condition. -/
def genSpec (duplicates : Bool := false) (maxDepth : Nat := 2) (reuse : Bool := false) : Gen Specification := do
  let types ← factTypes
  let count ← below 2
  let given := (List.range (count + 1)).map fun i => (s!"p{i + 1}", "A")
  let mut scope := given.map (·.1)
  let mut matchList := []
  for i in [0:(← below 4) + 1] do
    -- Sometimes name an unknown `s{i}`, so that split labels must avoid it.
    let collide ← chance 1 5
    let duplicate ← pick ["p1", "u1", "u2", "s1"]
    let outOfScope := (innerNamesMatches matchList).filter (!scope.contains ·)
    let fresh := if collide then s!"s{i + 1}" else s!"u{i + 1}"
    let name ← if duplicates then pure duplicate
      else if reuse && !outOfScope.isEmpty then do
        if ← chance 1 3 then pick outOfScope else pure fresh
      else pure fresh
    matchList := matchList ++ [← genMatch maxDepth types scope name (← pick types) 0]
    scope := scope ++ [name]
  let labels := (← repeatGen ((← below 2) + 1) (pick scope))
  let projection := match labels with
    | [l] => Projection.fact l
    | ls => Projection.composite (ls.map fun l => .fact l l)
  return { given := givens given, matchList := matchList, projection := projection }

/-- A fact of a type the specification names, with a new id, pointing only into
`store`. Two times in three its type is one the matches' conditions name, so
that it often witnesses an existential condition and removes a result. -/
def genFreshFact (s : Specification) (store : Graph) (id : Nat) : Gen Fact := do
  let types := (s.given.map (·.type) ++ typesInMatches s.matchList).eraseDups
  let inConditions := (s.matchList.flatMap fun m => typesInConditions m.conditions).eraseDups
  let types := if !inConditions.isEmpty && (← chance 2 3) then inConditions else types
  let type ← pick (if types.isEmpty then ["A"] else types)
  let mut preds : List (Name × Nat) := []
  for role in (rolesInMatches s.matchList).eraseDups do
    if ← chance 3 4 then
      let targets := (store.filter (·.type == role.predecessorType)).map (·.id)
      if !targets.isEmpty then
        preds := (role.name, ← pick targets) :: preds
        if ← chance 1 4 then preds := (role.name, ← pick targets) :: preds
  return { id := id, type := type, predecessors := preds }

partial def shuffle [Inhabited α] : List α → Gen (List α)
  | [] => return []
  | xs => do
    let i ← below xs.length
    return xs[i]! :: (← shuffle (xs.eraseIdx i))

/-- A batch of `size` facts, each with a new id and pointing into `store` or at
facts of the batch made before it, listed in a random order. -/
def genBatch (s : Specification) (store : Graph) (size : Nat) : Gen (List Fact) := do
  let mut B := []
  for k in [0:size] do B := B ++ [← genFreshFact s (store ++ B) (8 + k)]
  if size ≤ 1 then return B else shuffle B

def sameSet [BEq α] (a b : List α) : Bool :=
  a.all (b.contains ·) && b.all (a.contains ·)

/-! ## Graphs and specifications for feeds -/

/-- A graph as a replicator holds it: each fact points only to facts saved
before it, so the predecessors of a fact are a small part of the graph. The
first facts are of the givens' types, so the givens have successors. -/
def genAcyclicGraph (s : Specification) (size : Nat) : Gen Graph := do
  let types := (s.given.map (·.type) ++ typesInMatches s.matchList).eraseDups
  let roles := (rolesInMatches s.matchList).eraseDups
  let types := if types.isEmpty then ["T"] else types
  let mut facts : Graph := []
  for i in [0:size] do
    let type ← match s.given[i]? with | some l => pure l.type | none => pick types
    let mut preds : List (Name × Nat) := []
    for role in roles do
      if ← chance 2 3 then
        let targets := (facts.filter (·.type == role.predecessorType)).map (·.id)
        if !targets.isEmpty then
          preds := (role.name, ← pick targets) :: preds
    facts := facts ++ [{ id := i, type := type, predecessors := preds }]
  return facts

/-! ## Specifications shaped like the ones applications write

Each match reaches a successor of an earlier label, the way `successors`
reads, and existential conditions nest the same way: a `Delete` of an event,
a `Restore` of the delete. A role is named for the type it points to. -/

def feedTypes : List Name := ["A", "B", "C"]

def toRole (type : Name) : Role := role type.toLower type

partial def genSuccessor (maxDepth : Nat) (scope : List (Name × Name)) (name : Name) (depth : Nat) : Gen Match := do
  let type ← pick feedTypes
  let (parent, parentType) ← pick scope
  let mut conditions := [path [toRole parentType] parent]
  -- Sometimes a second path condition, joining another label in scope.
  if ← chance 1 4 then
    let (other, otherType) ← pick scope
    conditions := conditions ++ [path [toRole otherType] other]
  for _ in [0:(← below 3)] do
    if depth < maxDepth then
      let inner ← genSuccessor maxDepth ((name, type) :: scope) s!"e{← fresh}" (depth + 1)
      conditions := conditions ++ [if ← chance 1 3 then exists' [inner] else notExists [inner]]
  return .mk { name := name, type := type } conditions

def genFeedSpec : Gen Specification := do
  let given := [("p1", "R")] ++ (if ← chance 1 3 then [("p2", "A")] else [])
  let mut scope := given
  let mut matchList := []
  for i in [0:(← below 2) + 1] do
    let m ← genSuccessor 3 scope s!"u{i + 1}" 0
    matchList := matchList ++ [m]
    scope := scope ++ [(m.unknown.name, m.unknown.type)]
  let labels := matchList.map (·.unknown.name)
  return { given := givens given, matchList := matchList,
           projection := match labels with
             | [l] => .fact l
             | ls => .composite (ls.map fun l => .fact l l) }

instance : Inhabited Projection := ⟨.composite []⟩

/-- A projection of `labels` that also holds up to two child specifications,
each of one or two matches going on from the labels in `scope`, with negative
conditions of their own, and at `depth` 0 child specifications of their own. -/
partial def genChildProjection (scope : List (Name × Name)) (labels : List Name) (depth : Nat) : Gen Projection := do
  let mut components : List Component := labels.map fun l => .fact l l
  for _ in [0:(← below 3)] do
    let mut cscope := scope
    let mut ms := []
    for _ in [0:(← below 2) + 1] do
      let m ← genSuccessor 2 cscope s!"c{← fresh}" 0
      ms := ms ++ [m]
      cscope := cscope ++ [(m.unknown.name, m.unknown.type)]
    let names := ms.map (·.unknown.name)
    let p ← if depth == 0 then genChildProjection cscope names 1 else pure (.composite (names.map fun l => .fact l l))
    components := components ++ [.specification s!"k{← fresh}" ms p]
  return .composite components

/-- A specification from `genFeedSpec` whose projection holds child
specifications, two deep at most. Every label is new. -/
def genChildSpec : Gen Specification := do
  let s ← genFeedSpec
  let scope := s.given.map (fun l => (l.name, l.type)) ++ s.matchList.map fun m => (m.unknown.name, m.unknown.type)
  return { s with projection := ← genChildProjection scope (s.matchList.map (·.unknown.name)) 0 }

/-- A graph of the types and roles `genFeedSpec` uses. Each fact points to
one or two facts saved before it. -/
def genFeedGraph (s : Specification) (size : Nat) : Gen Graph := do
  let mut facts : Graph := []
  for i in [0:size] do
    let type ← match s.given[i]? with | some l => pure l.type | none => pick feedTypes
    let mut preds : List (Name × Nat) := []
    for _ in [0:(← below 2) + 1] do
      if !facts.isEmpty then
        let target ← pick facts
        preds := (target.type.toLower, target.id) :: preds
    facts := facts ++ [{ id := i, type := type, predecessors := preds }]
  return facts

/-- A result, as a string that does not depend on the order of the results of
its child specifications, or on repeated ones, at any depth. -/
partial def JinagaSpec.Result.key : Result → String
  | .mk row cs => s!"({row}" ++ String.join (cs.map fun rs =>
      ";{" ++ ",".intercalate ((rs.map Result.key).eraseDups.mergeSort (· ≤ ·)) ++ "}") ++ ")"

/-- Results compared as sets, at every depth. -/
def sameResults (a b : List Result) : Bool := sameSet (a.map Result.key) (b.map Result.key)

/-- Each descendant is well formed and declares each label once: the hypotheses
of the feeds theorems. -/
def feedReady (s : Specification) : Bool :=
  isWellFormedDeep s && s.descendants.all fun d =>
    (declaredMatches d.matchList).eraseDups.length == (declaredMatches d.matchList).length

/-! ## Mutants of the connectivity check

Checks a port might write in place of `isConnectedDeep`, each wrong in one way
(`mutant-first-statement`). They are one check, `connectedWith`, parameterized
over which of `ConnectedDescendants`'s clauses it keeps, whether it adds the
rule jinaga-spec#60 dropped, and what it asks of
each feed, and `connectedWith {}` is checked to be `isConnectedDeep`. -/

/-- Which clauses of `ConnectedDescendants` a check keeps, and what it asks of
each feed. -/
structure ConnectedMutant where
  /-- Each descendant, as a feed, is connected. -/
  descendants : Bool := true
  /-- Also refuse a given no descendant uses: jinaga-spec#45's rule, which
  jinaga/jinaga-spec#60 dropped. -/
  coverage : Bool := false
  /-- What every feed `buildFeeds` emits passes. -/
  feed : Specification → Bool := isJoined
  /-- Only `isConnected` of the specification, as the inverse checks it. -/
  topLevel : Bool := false

def connectedWith (mu : ConnectedMutant) (s : Specification) : Bool :=
  if mu.topLevel then isConnected s else
  (!mu.descendants || s.descendants.all fun d => isConnected (asFeed d.given d.matchList)) &&
  (!mu.coverage || s.given.all fun l => s.descendants.any fun d => (usedGivens d.given d.matchList).contains l) &&
  (buildFeeds s).all mu.feed

/-- A feed's path conditions alone, its filters dropped, join its matches and
the givens it uses: half of `isJoined`. -/
def pathsJoin (f : Specification) : Bool :=
  isConnected (asFeed f.given (f.matchList.map Match.paths))

/-- Each is wrong in one way. The first two accept `N`, whose excluding feed is
a product. The third accepts B (`negative-condition-joins-two-chains`), whose
filtered feed only its filter joins, since `isConnected` counts the labels a
filter names as joined to its match. The fourth accepts a filter that is
joined to its feed only inside a negative condition of its own
(`negative-condition-joined-only-inside-its-own`). The fifth accepts two chains
of predecessors with no feed, which `isConnected` refuses. The last refuses an
unused given, which jinaga/jinaga-spec#60 allows. -/
def connectedMutants : List (String × ConnectedMutant) := [
  ("isConnected alone, as the inverse checks it", { topLevel := true }),
  ("descendants only, no feed checked", { feed := fun _ => true }),
  ("feeds by isConnected, which a filter joins", { feed := isConnected }),
  ("feeds by their path conditions only", { feed := pathsJoin }),
  ("feeds only, no descendant checked", { descendants := false }),
  ("every given used, the rule of jinaga/jinaga-spec#45", { coverage := true })]

/-- The facts `ids` name, and all their predecessors. -/
def closure (g : Graph) (ids : List FactId) : List FactId := Id.run do
  let mut out := ids.eraseDups
  for _ in [0:g.length] do
    let next := (out ++ out.flatMap fun id => ((g.factOf id).map (·.predecessors.map (·.2))).getD []).eraseDups
    if next.length == out.length then break
    out := next
  return out

def givenIds (s : Specification) (env : Env) : List FactId := s.given.filterMap (env ·.name)

/-- A replica holding the closure of `D`, the givens, and some extra facts of `g`. -/
def replica (s : Specification) (g : Graph) (env : Env) (D : List FactId) (extra : List FactId) : Graph :=
  let held := closure g (D ++ givenIds s env ++ extra)
  g.filter (held.contains ·.id)

/-! ## Writing a specification again -/

/-- The labels a match names in its conditions, at any depth. -/
partial def namedIn (m : Match) : List Name :=
  m.conditions.flatMap fun
    | .path pc => [pc.labelRight]
    | .existential _ ms => ms.flatMap fun m' => m'.unknown.name :: namedIn m'

/-- `ms` in a random order the scope allows: a match after every match whose
unknown it names; each match's conditions, half the time, reversed; and the
matches inside its conditions likewise. -/
partial def reorderMatches (ms : List Match) : Gen (List Match) := do
  let mut rest := []
  for m in ms do
    let mut cs := []
    for c in m.conditions do
      cs := cs ++ [← match c with
        | .existential e ms' => do pure (Condition.existential e (← reorderMatches ms'))
        | c => pure c]
    rest := rest ++ [Match.mk m.unknown (if ← chance 1 2 then cs.reverse else cs)]
  let mut out := []
  for _ in [0:rest.length] do
    let ready := rest.zipIdx.filter fun (m, _) =>
      !rest.any fun m' => m'.unknown.name != m.unknown.name && (namedIn m).contains m'.unknown.name
    if ready.isEmpty then return ms
    let (m, i) := ready[← below ready.length]!
    out := out ++ [m]
    rest := rest.eraseIdx i
  return out

/-- The child specifications of the projection, at every depth, each with
its matches in a random order (`reorderMatches`). -/
partial def reorderProjection : Projection → Gen Projection
  | .composite cs => do
    let mut out := []
    for c in cs do
      out := out ++ [← match c with
        | .specification n ms p => do pure (Component.specification n (← reorderMatches ms) (← reorderProjection p))
        | c => pure c]
    pure (.composite out)
  | p => pure p

/-- The specification in a random order the scope allows, at every level:
its matches, the matches of each condition and of each child
specification (`reorderMatches`, `reorderProjection`). -/
def reorderSpecification (s : Specification) : Gen Specification := do
  pure { s with matchList := ← reorderMatches s.matchList, projection := ← reorderProjection s.projection }

/-- The specification with its unknowns renamed in a random one-to-one way, to
names no given has: a legal renaming (`Specification.LegalRenaming`), every
occurrence of a label renamed alike. -/
def renameSpecification (s : Specification) : Gen Specification := do
  let us := s.unknowns
  let mut order : List Nat := []
  for i in List.range us.length do
    let k ← below (order.length + 1)
    order := order.take k ++ i :: order.drop k
  let start := unknownPrefix s.given ++ "r"
  pure (s.relabel fun x => match indexIn x us with
    | some i => start ++ toString order[i]!
    | none => x)

/-- The specification written again: renamed (`renameSpecification`), then
reordered (`reorderSpecification`), so that `Specification.Rewrites` relates
the two. -/
def rewriteSpecification (s : Specification) : Gen Specification := do
  reorderSpecification (← renameSpecification s)

/-- The matches, at every depth of condition. -/
partial def matchCount (ms : List Match) : Nat :=
  ms.foldl (fun n m => n + 1 + m.conditions.foldl (fun k c => match c with
    | .existential _ ns => k + matchCount ns
    | .path _ => k) 0) 0

/-- The matches of a projection's child specifications, at every depth. -/
partial def projectionMatchCount : Projection → Nat
  | .fact _ => 0
  | .composite cs => cs.foldl (fun n c => match c with
    | .specification _ ms p => n + matchCount ms + projectionMatchCount p
    | _ => n) 0

/-- The matches of a specification, at every depth, its child
specifications' included. -/
def writtenSize (s : Specification) : Nat := matchCount s.matchList + projectionMatchCount s.projection

/-- The most matches, at every depth, of a specification the randomized checks
take as a rule's share specification: a rule's established feeds enumerate
its writings (`Rule.established`), which grow exponentially with them, and `check-feeds`
compares them with every order, which grows factorially. -/
def maxWritten : Nat := 5

/-- For `lake exe check mutants`, `check-inverse mutants` and `check-feeds
mutants`: print which named vectors catch each mutant, and fail if one is
caught by none (`scripts/verify.sh`, jinaga-spec#106). -/
def reportMutants (what : String) (caught : List (String × List String)) : IO UInt32 := do
  let missed := caught.filter (·.2.isEmpty)
  for (label, by_) in caught do
    if by_.isEmpty then IO.println s!"FAIL no named vector catches the {what} mutant \"{label}\""
    else IO.println s!"  mutant \"{label}\": caught by {by_.take 3}{if by_.length > 3 then s!" and {by_.length - 3} more" else ""}"
  IO.println s!"{caught.length - missed.length} of {caught.length} {what} mutants caught by named vectors"
  return if missed.isEmpty then 0 else 1
