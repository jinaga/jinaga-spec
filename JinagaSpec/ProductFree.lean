import JinagaSpec.Canonical
import JinagaSpec.CanonOrder

/-!
# Product-free specifications (jinaga-spec#156, option B)

A feed whose matches fall into parts that no path condition joins, except
through a given, is a product of those parts: the replicator answers it as a
cross product, and what it delivers grows with the product. Option B of
jinaga-spec#156 refuses a specification whose levels are products, so that
no feed cut at what its condition depends on (`dependentFeeds`, after
`Specification.place`) is one: checked on the feed vectors
(`lake exe check-feeds mutants`), not proved. Two checks, each over every
level of the specification renamed apart (`withDistinctLabels`; for
`Bridged`, in canonical order too, below): sibling conditions may reuse a
label, and `level` would join their units by it.

* **`ProductFree`**: at every level, the level's units (its matches with
  every positive condition joined in, `level`) and the units of its context
  are joined by their path conditions, a given joining nothing (`Linked`).
  The levels are the specification's matches; each child specification's,
  in the context of its parent's units; and each negative condition's, in
  the context of the units around it (`Specification.levels`).
* **`Bridged`**: for each negative condition of a level, the units it names,
  the units of the level and its context that do not reach one of those by
  their path conditions, and the condition's own units, are joined
  (`bridge`). A negative condition joined to the level only through units
  that depend on what it names is cut, at what it depends on, as a product.

`ProductFree` reads the level's units and their path conditions as
undirected edges, never a condition's host or the order of the matches.
`Bridged` reads which units depend on what a condition names, and a unit
depends on another when a path condition written on it reaches the other:
read as written, that turns on which end a path condition is written on, so
two writings of one read could be decided differently
(`bridged-reads-the-canonical-order`: `x [x->group = g, !E{n [n->x = x]}]
w [w->group = g] y [y->x = x, y->w = w]` was not bridged, the same read with
`y` before `w` and `w = y->w` written on `w` was). So `Bridged` is read on
the specification in canonical order (`Specification.inCanonOrder`), where
each path condition is on its later end: a unit depends on what a condition
names when it is placed after and reaches it, as the excluding feed the
condition is cut at holds it. Every writing has that order, up to the proof
of invariance (`docs/findings.md`).

The developer's rule: every unknown is joined to the others, not only
through a given; and each negative condition is joined to the matches it
does not depend on. "Documents unless the group is closed",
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

/-- The labels of the matches that reach one of `named` by their path
conditions, through others of them: those that depend on what `named` names. -/
def dependents (ms : List Match) (named : List Name) : List Name :=
  (List.range ms.length).foldl (fun xs _ =>
    xs ++ (ms.filter fun m => !xs.contains m.unknown.name &&
      (pathEdges [m]).any fun p => named.contains p.2 || xs.contains p.2).map (·.unknown.name)) []

/-- What a negative condition `ns` of the level `ms`, in the context `X`, must
be joined to: the units it names, the units of the level and the context that
depend on none of those, and its own units. -/
def bridge (X ms ns : List Match) : List Match :=
  let U := X ++ level ms
  let named := (Condition.existential false ns).freeLabels.filter (U.map (·.unknown.name)).contains
  let deps := dependents U named
  U.filter (fun u => named.contains u.unknown.name || !deps.contains u.unknown.name) ++ level ns

/-- **Each negative condition is joined to what it does not depend on**: at
every level of the specification in canonical order (renamed apart, ordered,
collapsed and ordered again), each negative condition, the units it names and
the units that depend on none of those are joined (`bridge`). -/
def Bridged (s : Specification) : Prop :=
  ∀ x ∈ s.inCanonOrder.levels, ∀ ns ∈ negativesOf x.2, Linked (bridge x.1 x.2 ns)

/-- `Bridged`, decided (`isBridged_iff`). -/
def isBridged (s : Specification) : Bool :=
  s.inCanonOrder.levels.all fun x => (negativesOf x.2).all fun ns => isLinked (bridge x.1 x.2 ns)

end JinagaSpec
