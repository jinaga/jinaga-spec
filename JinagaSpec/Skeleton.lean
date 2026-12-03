import JinagaSpec.Semantics

/-!
# Skeletons

A feed's *skeleton* is its shape with the labels erased: the facts it walks,
typed and numbered, which of them are givens, and the edges between them.
The distribution rules match a feed by its skeleton
(jinaga/jinaga-spec#82): a feed is covered by a rule feed whose skeleton is
equal to it. This is jinaga.js's `skeletonOfSpecification`
(`src/specification/skeleton.ts`), compared as `skeletonsEqual` and
`permutationsOf` compare (`src/distribution/distribution-engine.ts`):

* The walk visits each match's conditions in order. The right-hand label of a
  path condition that is a given, and not yet a fact of the skeleton, becomes
  one, typed as the given, and an *input* that records the given's position.
* A path condition walks up from its right-hand label's fact, one new fact
  and edge per role, then down to the unknown, one new fact and edge per role
  of its left-hand side. If the unknown already has a fact, the condition's
  last edge goes to that fact instead of a new one. Otherwise the unknown's
  fact is where the walk ends: an alias (`x = d`) walks no role, adds no fact
  and no edge, and names the fact of `d`.
* Facts are numbered from 1 in the order the walk adds them, and edges from 1
  across the whole skeleton, nested conditions included.
* A positive existential condition's edges are the level's own; a negative
  one's go to a not-exists condition of the level, with its own nested ones.
  Neither lets a label it declares, or a given it first names, be named
  after it: jinaga.js keeps the facts the walk added but not the labels.
* Labels are erased, and outputs are not recorded: equality does not read
  them.

Two skeletons are equal (`skeletonsEqual`) when their facts, their edges and
their top-level not-exists conditions' edges are equal as sets, each by
`compareSets`: the same length, and every item of the first in the second.
Nested not-exists conditions and inputs are not compared. Inputs are matched
instead by `permutationsOf`, which assigns each of the rule feed's inputs a
distinct input of the target feed of the same fact type.

Where this differs from jinaga.js, on purpose:

* jinaga.js throws on a path condition whose right-hand label has no fact
  (an unknown with no path condition of its own), or whose two sides end in
  different types. Here the first names fact 0, which no skeleton has, and
  the second is not checked. A bound proof can reach either (vectors
  `label-before-walk` and `type-mismatch`); it is refused with 403, since no
  rule feed that jinaga.js builds has such a skeleton, where jinaga.js
  throws. Two such skeletons can be equal only if a rule is malformed too,
  which is configuration.
* jinaga.js's permutation is indexed by the rule feed's given positions, and
  passed as is to the rule's user query, whose givens are the share
  specification's. `Rule.userProof` (`Content.lean`) matches them by name
  (`docs/findings.md`, "Skeleton equality").

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-- A fact of a skeleton: its index, counted from 1 in the order the walk adds
it, and its type. -/
structure SkeletonFact where
  index : Nat
  type : Name
deriving DecidableEq, Repr

/-- A fact of a skeleton that is a given: the fact's index, and the given's
position in the specification's givens. -/
structure SkeletonInput where
  factIndex : Nat
  inputIndex : Nat
deriving DecidableEq, Repr

/-- An edge, from a successor to a predecessor by a role, the facts by index;
edges are numbered from 1 across the whole skeleton. -/
structure SkeletonEdge where
  index : Nat
  predecessor : Nat
  successor : Nat
  role : Name
deriving DecidableEq, Repr

/-- A negative existential condition: its edges, and its own negative
conditions. -/
inductive NotExistsSkeleton where
  | mk (edges : List SkeletonEdge) (notExists : List NotExistsSkeleton)

def NotExistsSkeleton.edges : NotExistsSkeleton → List SkeletonEdge
  | .mk edges _ => edges

structure Skeleton where
  facts : List SkeletonFact
  inputs : List SkeletonInput
  edges : List SkeletonEdge
  notExists : List NotExistsSkeleton

/-- The walk's state: the facts and inputs so far; how many edges there are,
at every depth; the fact each label names, latest first; and the edges and
not-exists conditions of the level being walked. -/
structure SkeletonWalk where
  facts : List SkeletonFact := []
  inputs : List SkeletonInput := []
  edgeCount : Nat := 0
  known : List (Name × Nat) := []
  edges : List SkeletonEdge := []
  notExists : List NotExistsSkeleton := []

namespace SkeletonWalk

/-- Add a fact of type `type`. -/
def fact (w : SkeletonWalk) (type : Name) : SkeletonWalk × Nat :=
  let i := w.facts.length + 1
  ({ w with facts := w.facts ++ [⟨i, type⟩] }, i)

/-- Add an edge to the level being walked. -/
def edge (w : SkeletonWalk) (predecessor successor : Nat) (role : Name) : SkeletonWalk :=
  { w with edgeCount := w.edgeCount + 1, edges := w.edges ++ [⟨w.edgeCount + 1, predecessor, successor, role⟩] }

/-- One role of a path condition, from the fact `i`: to the fact `target`,
if there is one, or else to a new fact of type `type`. Walking up (`up`), that
fact is the predecessor; walking down, the successor. -/
def step (w : SkeletonWalk) (i : Nat) (role type : Name) (up : Bool) (target : Option Nat) : SkeletonWalk × Nat :=
  let (w, j) := match target with
    | some k => (w, k)
    | none => w.fact type
  (if up then w.edge j i role else w.edge i j role, j)

/-- The path condition `unknown->rolesLeft = labelRight->rolesRight`, as
jinaga.js's `addPathCondition` walks it. The condition's last role ends at the
unknown's fact if it has one already. -/
def path (w : SkeletonWalk) (given : List Label) (unknown : Label) (pc : PathCondition) : SkeletonWalk :=
  let w : SkeletonWalk := match given.zipIdx.find? (·.1.name == pc.labelRight), w.known.lookup pc.labelRight with
    | some (l, n), none =>
      let (w, i) := w.fact l.type
      { w with inputs := w.inputs ++ [⟨i, n⟩], known := (l.name, i) :: w.known }
    | _, _ => w
  let target := w.known.lookup unknown.name
  let last := pc.rolesLeft.length + pc.rolesRight.length - 1
  let (w, i) := pc.rolesRight.zipIdx.foldl (fun ((w, i) : SkeletonWalk × Nat) (r, n) =>
    w.step i r.name r.predecessorType true (if n == last then target else none)) (w, (w.known.lookup pc.labelRight).getD 0)
  let down := (pc.rolesLeft.zip (unknown.type :: pc.rolesLeft.map (·.predecessorType))).reverse
  let (w, i) := down.zipIdx.foldl (fun ((w, i) : SkeletonWalk × Nat) (((r, t), n) : (Role × Name) × Nat) =>
    w.step i r.name t false (if pc.rolesRight.length + n == last then target else none)) (w, i)
  match target with
  | some _ => w
  | none => { w with known := (unknown.name, i) :: w.known }

mutual
  /-- The matches, in order, as jinaga.js's `addEdges` walks them. -/
  def walkMatches (given : List Label) : SkeletonWalk → List Match → SkeletonWalk
    | w, [] => w
    | w, .mk u cs :: rest => walkMatches given (walkConditions given u w cs) rest

  /-- A match's conditions. An existential condition's labels are not known
  after it. -/
  def walkConditions (given : List Label) (u : Label) : SkeletonWalk → List Condition → SkeletonWalk
    | w, [] => w
    | w, .path pc :: cs => walkConditions given u (w.path given u pc) cs
    | w, .existential true ms :: cs => walkConditions given u { walkMatches given w ms with known := w.known } cs
    | w, .existential false ms :: cs =>
      let inner := walkMatches given { w with edges := [], notExists := [] } ms
      let condition := NotExistsSkeleton.mk inner.edges inner.notExists
      walkConditions given u { inner with known := w.known, edges := w.edges, notExists := w.notExists ++ [condition] } cs
end

end SkeletonWalk

/-- The walk of a specification's matches from its givens. -/
def Specification.walk (s : Specification) : SkeletonWalk := SkeletonWalk.walkMatches s.given {} s.matchList

/-- jinaga.js's `skeletonOfSpecification`. -/
def skeletonOf (s : Specification) : Skeleton :=
  let w := s.walk
  { facts := w.facts, inputs := w.inputs, edges := w.edges, notExists := w.notExists }

/-- The label's fact is an input of the specification's skeleton: a given, or
an alias of one whose first path condition is `x = d`, which names the
given's own fact. A later `x = d`, on an unknown the walk already knows,
adds nothing to the skeleton, so the label keeps a fact of its own and is not
an input (vector `alias-after-a-path`). A label with no
fact, a given no path condition names, counts as one too. -/
def Specification.isInput (s : Specification) (l : Name) : Bool :=
  match s.walk.known.lookup l with
  | some i => s.walk.inputs.any (·.factIndex == i)
  | none => true

/-- jinaga.js's `compareSets`: the same length, and every item of `a` equal to
some item of `b`. -/
def compareSets {α : Type} (eq : α → α → Bool) (a b : List α) : Bool :=
  a.length == b.length && a.all fun x => b.any (eq x)

/-- jinaga.js's `skeletonsEqual`: the facts, the edges, and the top-level
not-exists conditions' edges, each equal as sets. -/
def skeletonsEqual (rule target : Skeleton) : Bool :=
  compareSets (· == ·) rule.facts target.facts && compareSets (· == ·) rule.edges target.edges &&
    compareSets (fun c d => compareSets (· == ·) c.edges d.edges) rule.notExists target.notExists

/-- The type of the fact with index `i`. -/
def Skeleton.typeOf (s : Skeleton) (i : Nat) : Option Name := (s.facts.find? (·.index == i)).map (·.type)

/-- jinaga.js's `permutationsOf`: every way to assign each input of the rule's
skeleton a distinct input of the target's whose fact has the same type, each
as the rule input's given position and the fact `start` binds to the target
input's given position. -/
def permutationsOf (start : List FactId) (rule target : Skeleton) : List (List (Nat × FactId)) :=
  go rule.inputs target.inputs
where
  go : List SkeletonInput → List SkeletonInput → List (List (Nat × FactId))
    | [], _ => [[]]
    | r :: rs, ts => ts.zipIdx.flatMap fun (t, j) =>
      match start[t.inputIndex]? with
      | some x => if target.typeOf t.factIndex == rule.typeOf r.factIndex then
          (go rs (ts.eraseIdx j)).map ((r.inputIndex, x) :: ·) else []
      | none => []

end JinagaSpec
