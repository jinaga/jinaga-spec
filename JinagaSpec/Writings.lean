import JinagaSpec.Describe
import JinagaSpec.Reorder
import JinagaSpec.WellFormed

/-!
# The writings of a specification (jinaga-spec#104)

A specification's meaning, the solutions of its matches, does not depend on
the order its matches are written in, as long as the scope allows it, nor on
the order of each match's conditions (jinaga-spec#94). Its feeds do: a feed is
cut at a negative condition, and holds the matches written before it
(`Feeds.lean`). So a rule's feeds are not those of the order it happens to be
written in, but those of every order it could be written in
(`Rule.feeds`, `Content.lean`), and two writings of a rule have the same
feeds by construction.

**A writing** of a specification (`Specification.writings`) is the
specification with

* the matches of each level (its own, those of each existential condition at
  any depth, and those of each child specification) in an order that puts
  each match after every match of its level whose unknown it names
  (`ordersOf`, `Match.needs`);
* the existential conditions of each match in any order, after its path
  conditions;

that is well formed (`isWellFormedDeep`). Only the order of the existential
conditions is varied: a feed reads a match's path conditions as a set
(`level`, `Canonical.lean`), but its negative conditions in order
(`negFeeds`), and its positive ones' matches where they are lifted
(`flatten`).

**The same writings for every writing.** The writings are enumerated from the
specification's normal form (`Specification.normalize`), which sorts the
matches of every level and the conditions of every match by their text
(`describeMatch`, `describeCondition`). Two specifications that differ only in
those orders have the same normal form, so the same writings, whatever order
either is written in: invariance is by construction, not by a proof about
the enumeration. Renaming is not covered: a normal form sorted by text
depends on the labels' names.

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-! ## Orders -/

/-- Each item of `xs`, with the others in order. -/
def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: (picks xs).map fun (y, ys) => (y, x :: ys)

/-- Every order of `xs` that puts each item after every item it `needs`, for
`n` at least the length of `xs`. -/
def ordersOf {α : Type} (needs : α → α → Bool) : Nat → List α → List (List α)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | n + 1, xs => (picks xs).flatMap fun (x, rest) =>
    if rest.any (needs x) then [] else (ordersOf needs n rest).map (x :: ·)

/-- Every way of taking one item of each list, in order. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (choices xss).map (x :: ·)

/-- The match names the other's unknown, so it is written after it: in a path
condition, or from inside an existential condition. -/
def Match.needs (m m' : Match) : Bool :=
  m.conditions.any fun c => c.freeLabels.contains m'.unknown.name

/-! ## Projections

A feed has no projection: it reads a specification's matches, and its child
specifications' (`projectionFeeds`). So a writing drops the fact, field and
hash projections, at every depth, and keeps the child specifications. -/

mutual
  def Projection.erase : Projection → Projection
    | .fact _ => .composite []
    | .composite cs => .composite (Component.eraseList cs)
  def Component.eraseList : List Component → List Component
    | [] => []
    | .specification n ms p :: cs => .specification n ms p.erase :: Component.eraseList cs
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => Component.eraseList cs
end

/-- The specification with its fact, field and hash projections dropped, at
every depth; its child specifications kept. -/
def Specification.erase (s : Specification) : Specification := { s with projection := s.projection.erase }

/-! ## The normal form -/

/-- The matches, sorted by their text. -/
def sortMatches (ms : List Match) : List Match :=
  ms.mergeSort fun a b => describeMatch 0 a ≤ describeMatch 0 b

/-- The conditions, sorted by their text. -/
def sortConditions (cs : List Condition) : List Condition :=
  cs.mergeSort fun a b => describeCondition "" 0 a ≤ describeCondition "" 0 b

mutual
  /-- Each match with its conditions in normal form, sorted. -/
  def normalizeEach : List Match → List Match
    | [] => []
    | .mk u cs :: rest => .mk u (sortConditions (normalizeConditions cs)) :: normalizeEach rest

  /-- Each existential condition with its matches in normal form, sorted. -/
  def normalizeConditions : List Condition → List Condition
    | [] => []
    | .path pc :: cs => .path pc :: normalizeConditions cs
    | .existential e ms :: cs => .existential e (sortMatches (normalizeEach ms)) :: normalizeConditions cs
end

mutual
  def normalizeProjection : Projection → Projection
    | .fact l => .fact l
    | .composite cs => .composite (normalizeComponents cs)

  /-- Each child specification with its matches in normal form, sorted. The
  components keep their order. -/
  def normalizeComponents : List Component → List Component
    | [] => []
    | .specification n ms p :: cs =>
      .specification n (sortMatches (normalizeEach ms)) (normalizeProjection p) :: normalizeComponents cs
    | c :: cs => c :: normalizeComponents cs
end

/-- The specification with the matches of every level and the conditions of
every match sorted by their text: the same for two writings of it. -/
def Specification.normalize (s : Specification) : Specification :=
  { s with matchList := sortMatches (normalizeEach s.matchList), projection := normalizeProjection s.projection }

/-! ## Writings -/

mutual
  /-- Every writing of the level `ms`: its matches in each order its scope
  allows, each match written each way. -/
  def levelWritings (ms : List Match) : List (List Match) :=
    (ordersOf (fun x y => Match.needs x.1 y.1) ms.length (matchWritings ms)).flatMap fun o => choices (o.map (·.2))
  termination_by (sizeOf ms, 1)

  /-- Each match, with every writing of it. -/
  def matchWritings : List Match → List (Match × List Match)
    | [] => []
    | .mk u cs :: rest => (.mk u cs, (conditionWritings cs).map (.mk u ·)) :: matchWritings rest
  termination_by ms => (sizeOf ms, 0)

  /-- Every writing of a match's conditions: its path conditions, then its
  existential conditions in each order, each written each way. -/
  def conditionWritings (cs : List Condition) : List (List Condition) :=
    let ws := existentialWritings cs
    (ordersOf (fun _ _ => false) ws.length ws).flatMap fun o => (choices o).map (cs.filter (·.isPath) ++ ·)
  termination_by (sizeOf cs, 1)

  /-- Each existential condition, with every writing of it. -/
  def existentialWritings : List Condition → List (List Condition)
    | [] => []
    | .path _ :: cs => existentialWritings cs
    | .existential e ms :: cs => (levelWritings ms).map (.existential e ·) :: existentialWritings cs
  termination_by cs => (sizeOf cs, 0)
end

mutual
  def projectionWritings : Projection → List Projection
    | .fact l => [.fact l]
    | .composite cs => (componentWritings cs).map .composite

  /-- Every writing of the components: each child specification's matches
  written as a level, and its projection likewise. -/
  def componentWritings : List Component → List (List Component)
    | [] => [[]]
    | .specification n ms p :: cs => (levelWritings ms).flatMap fun ms' => (projectionWritings p).flatMap fun p' =>
      (componentWritings cs).map (.specification n ms' p' :: ·)
    | c :: cs => (componentWritings cs).map (c :: ·)
end

/-- Every writing of the specification in an order the scope allows, its
fact, field and hash projections dropped: the matches of its normal form, at
every level, in each order that puts a match after those whose unknowns it
names, and its existential conditions in each order; each well formed. Two
specifications with the same normal form have the same writings
(`writings_normalize`). -/
def Specification.writings (s : Specification) : List Specification :=
  let n := s.erase.normalize
  ((levelWritings n.matchList).flatMap fun ms => (projectionWritings n.projection).map fun p =>
    { n with matchList := ms, projection := p }).filter isWellFormedDeep

end JinagaSpec
