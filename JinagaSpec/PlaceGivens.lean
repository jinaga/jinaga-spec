import JinagaSpec.Place
import JinagaSpec.GivenConditions

/-!
# Placement onto the givens (jinaga-spec#165, T14)

A condition belongs where the labels it reads are bound, not where it was
written. `Specification.place` (`Place.lean`) moves each existential condition,
at every level, to the last match of its level it names: the earliest match of
the level at which every label it reads of the level is bound. A condition
that names none of its level's matches has no such match, and `place` puts it
on the level's first match. At the top level its earliest binder is the
givens, and a feed cut at what it depends on joins it to the level's first
match only if that match happens to join the given it reads.

`Specification.placeGivens` places, then moves each top-level existential
condition that names no top-level match onto the givens, in the form the
language already has for a condition on a given (`reduceGivenConditions`): a
new first match bound to the given, `x: T [x = g, ...]`, holding the
conditions. There is one such gate for each given a moved condition goes
onto: the first given that both the level's path conditions and the
condition's own join (`givenHost`). So each condition's gate joins a given its
matches read, which the level joins too (`reduceGivenConditions` puts every
condition on one gate, bound to the first given that has any, which need join
none of the others). A condition with no such given stays where `place` put
it: a gate bound to a given the level does not join would make every feed
that holds it a product.

Only the top level has givens to move onto. A condition inside an existential
condition, or inside a child specification, that names none of its level's
matches stays on that level's first match: moving it out of its existential
condition would change what it means (`hoist`'s two counterexamples,
`docs/findings.md`), and moving it out of a child specification would drop a
parent result where the child had no results.

The gates take labels no part of the specification names (`freshLabels`,
`GivenConditions.lean`, which `givenConditionsLabel` picks from too).
-/
namespace JinagaSpec

/-- Where a top-level condition goes on the givens: an existential condition
that names none of the matches `ms` goes onto the first given that both the
path conditions of `ms` and the path conditions of its own matches name
(`usedGivens`). A gate on a given the level's path conditions do not join
would make the level a product, since such a given is a parameter of the
condition, not a factor of the level (`isJoined`); and a gate on a given the
condition's own matches do not join leaves them a product with the gate. -/
def givenHost (given : List Label) (ms : List Match) : Condition → Option Label
  | .path _ => none
  | c@(.existential _ cms) =>
    if ms.any (c.freeLabels.contains ·.unknown.name) then none
    else (usedGivens (usedGivens given (ms.map Match.paths)) (cms.map Match.paths)).head?

/-- The gate holding the conditions `cs` on the given `l`, labelled `x`, as
`reduceGivenConditions` writes it: `x: T [x = l, cs]`. -/
def gateMatch (x : Name) (l : Label) (cs : List Condition) : Match :=
  .mk { name := x, type := l.type } (.path { rolesLeft := [], labelRight := l.name, rolesRight := [] } :: cs)

/-- Every label a specification names, at every depth. -/
def Specification.labels (s : Specification) : List Name :=
  (ConditionedSpecification.ofSpecification s).labels

/-- The gate's label in place of the given it is bound to, for each pair
`(given, gate)`, and every other label as it is. -/
def gateLabel : List (Label × Name) → Name → Name
  | [], l => l
  | (g, x) :: rest, l => if l = g.name then x else gateLabel rest l

/-- The top level's conditions that go onto a given (`givenHost`) moved onto
gates, one for each such given, in the givens' order, before the matches; and
each gate named in the matches where they named its given (jinaga-spec#165,
T18), so a match that names the given needs the gate, and the gate's
conditions guard it and what it reaches. -/
def Specification.liftGivens (s : Specification) : Specification :=
  let host := givenHost s.given s.matchList
  let lifted := s.matchList.flatMap fun m => m.conditions.filter (host · |>.isSome)
  let onto := s.given.filter fun l => lifted.any (host · == some l)
  let links := onto.zip (freshLabels s.labels onto.length)
  let gates := links.map fun (l, x) => gateMatch x l (lifted.filter (host · == some l))
  let kept := s.matchList.map fun m => .mk m.unknown (m.conditions.filter (host · |>.isNone))
  { s with matchList := gates ++ relabelMatches (gateLabel links) kept }

/-- **The specification placed, onto its givens too**: every existential
condition at every level on the last match of its level it names
(`Specification.place`), and a top-level one that names none on a gate bound
to the first given it names (`Specification.liftGivens`). -/
def Specification.placeGivens (s : Specification) : Specification := s.place.liftGivens

end JinagaSpec
