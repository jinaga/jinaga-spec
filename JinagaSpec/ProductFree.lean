import JinagaSpec.Canonical
import JinagaSpec.CanonOrder

/-!
# Product-free specifications (jinaga-spec#156)

A feed whose matches fall into parts that no path condition joins, except
through a given, is a product of those parts: the replicator answers it as a
cross product, and what it delivers grows with the product. jinaga-spec#156
refuses a specification some of whose feeds would be products. Two checks:

* **`ProductFree`**: at every level of the specification renamed apart
  (`withDistinctLabels`: sibling conditions may reuse a label, and `level`
  would join their units by it), the level's units (its matches with every
  positive condition joined in, `level`) and the units of its context are
  joined by their path conditions, a given joining nothing (`Linked`). The
  levels are the specification's matches; each child specification's, in the
  context of its parent's units; and each negative condition's, in the
  context of the units around it (`Specification.levels`).
* **`Bridged`** (fix F, decided 2026-12-08): every feed of the specification
  in canonical order (`canonFeeds`) is joined (`Linked`). An excluding feed
  holds the matches placed before its condition, so a level that is joined as
  a whole can still cut a product: a positive condition that joins two parts
  is placed on the last match it names, possibly after the condition
  (`bridged-product-through-a-positive-condition`). `Bridged` reads the feeds
  themselves, so it refuses exactly the reads with a product feed.

`Linked` reads the units and their path conditions as undirected edges,
never a condition's host or the order of the matches. `Bridged` reads the
canonical order, which every writing of a read has (`canonFeeds_writing`,
for reads whose givens are named once), so two writings of one read are
decided alike. It replaced a check on each negative condition's level, the
units it names and those that do not depend on them (`bridge`), which read
the whole level and so counted units placed after the condition: it accepted
the product above (`docs/findings.md`, "`excluding_joined` is false", and
"Fix F").

The developer's rule: every unknown is joined to the others, not only
through a given; and no excluding feed in canonical order is a product.
"Documents unless the group is closed",
`d: Document [ d->group = g, !E { x: Closed [ x->group = g ] } ]`, is refused:
the closure is joined to the document only through the given. Join it
through a match, or read the closure separately.
-/
namespace JinagaSpec

/-- The path conditions of the matches, each as the pair of labels it joins. -/
def pathEdges (ms : List Match) : List (Name × Name) :=
  ms.flatMap fun m => m.conditions.filterMap fun
    | .path pc => some (m.unknown.name, pc.labelRight)
    | .existential .. => none

/-- The path conditions among the matches' own labels: a label they do not
bind, a given above all, joins nothing. -/
def edgesAmong (ms : List Match) : List (Name × Name) :=
  (pathEdges ms).filter fun p => (ms.map (·.unknown.name)).contains p.2

/-- **The matches are joined by their path conditions**: no union of classes
of those among their own labels separates two of their unknowns. -/
def Linked (ms : List Match) : Prop :=
  ∀ Z : Name → Prop, (∀ p ∈ edgesAmong ms, Z p.1 ↔ Z p.2) →
    ∀ x ∈ ms.map (·.unknown.name), Z x → ∀ y ∈ ms.map (·.unknown.name), Z y

/-- `Linked`, decided (`isLinked_iff`): every unknown is in the first one's
class. -/
def isLinked (ms : List Match) : Bool :=
  match ms.map (·.unknown.name) with
  | [] => true
  | x :: rest => (x :: rest).all (closure (edgesAmong ms) x).contains

/-- Each level of the matches `ms` in the context `X`, with its context: the
level itself, then each of its negative conditions' levels, in the context of
the level's units. -/
def levelsOf (X ms : List Match) : List (List Match × List Match) :=
  (X, ms) :: (negativesOf ms).attach.flatMap fun ⟨ns, _⟩ => levelsOf (X ++ level ms) ns
termination_by sizeOf ms
decreasing_by exact sizeOf_negativesOf ns ‹_›

/-- The levels of each child specification of the projection, in the context
`X` of the units of the levels it goes on from. -/
def projectionLevels (X : List Match) : Projection → List (List Match × List Match)
  | p => p.children.attach.flatMap fun ⟨c, _⟩ => levelsOf X c.1 ++ projectionLevels (X ++ level c.1) c.2
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- Every level of the specification, each with its context. -/
def Specification.levels (s : Specification) : List (List Match × List Match) :=
  levelsOf [] s.matchList ++ projectionLevels (level s.matchList) s.projection

/-- **No level is a product**: at every level of the specification renamed
apart, its units and its context's are joined by their path conditions, a
given joining nothing. -/
def ProductFree (s : Specification) : Prop := ∀ x ∈ (withDistinctLabels s).levels, Linked (x.1 ++ level x.2)

/-- `ProductFree`, decided (`isProductFree_iff`). -/
def isProductFree (s : Specification) : Bool :=
  (withDistinctLabels s).levels.all fun x => isLinked (x.1 ++ level x.2)

/-- **No feed in canonical order is a product**: every feed of the
specification in canonical order (`canonFeeds`) is joined by its path
conditions, a given joining nothing. -/
def Bridged (s : Specification) : Prop := ∀ f ∈ canonFeeds s, Linked (level f.matchList)

/-- `Bridged`, decided (`isBridged_iff`). -/
def isBridged (s : Specification) : Bool := (canonFeeds s).all fun f => isLinked (level f.matchList)

end JinagaSpec
