import JinagaSpec.Split
import JinagaSpec.NormalForm

/-!
# Conditions on a given

jinaga.js lets a given carry existential conditions (`SpecificationGiven`): a
specification `(p1: Root [!E { a: Archived [a->root: Root = p1] }]) { ... }`
has no results while its root is archived. A condition on a given reads the
subscription's givens and nothing else.

`reduceGivenConditions` writes such a specification in the language without
them, so that everything proven about that language applies: it moves every
condition onto a new first match, `x: T [x = g, ...]`, bound to the first given
that has any. An existential condition does not read the match it is written
on, so one match serves the conditions of every given, and it has one solution
when they hold and none when they do not. `Proofs/GivenConditions.lean` proves
that the reduced specification reads the same results
(`read_reduceGivenConditions`), and so that the stream of its candidates is
exact.

The new match needs a label the specification does not use.
`givenConditionsLabel` picks the first of `given`, `given2`, `given3`, ... that
the specification does not name anywhere. The theorems hold for any unused
label, and this one is unused (`givenConditionsLabel_fresh`,
`givenConditionsLabel_unused`).
-/
namespace JinagaSpec

/-- An existential condition on a given: whether its matches must exist, and
the matches. -/
abbrev GivenCondition := Bool × List Match

/-- A specification whose givens carry conditions, as jinaga.js writes it. -/
structure ConditionedSpecification where
  given : List (Label × List GivenCondition)
  matchList : List Match
  projection : Projection

/-- A specification whose givens have no conditions. -/
def ConditionedSpecification.ofSpecification (s : Specification) : ConditionedSpecification :=
  { given := s.given.map (·, []), matchList := s.matchList, projection := s.projection }

/-- The specification without the conditions on its givens. -/
def ConditionedSpecification.spec (c : ConditionedSpecification) : Specification :=
  { given := c.given.map (·.1), matchList := c.matchList, projection := c.projection }

/-- The conditions on every given, in order, as conditions of a match. -/
def ConditionedSpecification.conditions (c : ConditionedSpecification) : List Condition :=
  c.given.flatMap fun (_, gcs) => gcs.map fun (e, ms) => .existential e ms

/-- Every condition on a given holds: its matches have a solution, or have
none, as it asks. -/
def ConditionedSpecification.conditionsHold (c : ConditionedSpecification) (g : Graph) (env : Env) : Bool :=
  c.given.all fun (_, gcs) => gcs.all fun (e, ms) => e == !(evalMatches g env ms).isEmpty

/-- The results a replica reads: none while a condition on a given fails. -/
def ConditionedSpecification.read (c : ConditionedSpecification) (g : Graph) (env : Env) :
    List (List (Option FactId)) :=
  if c.conditionsHold g env then c.spec.read g env else []

/-- The label `y` in place of `g`, and every other label as it is. -/
def substLabel (g y : Name) (l : Name) : Name := if l = g then y else l

/-- Move every condition on a given onto a new first match, labelled `x`, bound
to the first given that has a condition, and name the gate `x` in the matches
where they named that given (jinaga-spec#165, T18): a match that names the
given then needs the gate, so the gate's conditions guard it and what it
reaches. The moved conditions and the projection still name the given. Without
conditions, the specification is unchanged. -/
def reduceGivenConditions (x : Name) (c : ConditionedSpecification) : Specification :=
  match c.given.find? (!·.2.isEmpty) with
  | some (g0, _) =>
    { c.spec with
      matchList := .mk { name := x, type := g0.type }
        (.path { rolesLeft := [], labelRight := g0.name, rolesRight := [] } :: c.conditions) ::
          relabelMatches (substLabel g0.name x) c.matchList }
  | none => c.spec

/-- Every label the specification names: its givens, every label declared or
named at any depth, and every label its projection names, child
specifications' included. -/
def ConditionedSpecification.labels (c : ConditionedSpecification) : List Name :=
  c.given.map (·.1.name) ++ declaredInConditions c.conditions ++ usedInConditions c.conditions ++
    declaredInMatches c.matchList ++ usedInMatches c.matchList ++ c.projection.allLabels

/-- The candidate labels for a new match: `given`, then `given2` up to
`given{n + 1}`. -/
def givenCandidates (n : Nat) : List Name := "given" :: (List.range n).map fun i => s!"given{i + 2}"

/-- The first `k` of `given`, `given2`, `given3`, ... that are not in `used`.
There are `used.length + k + 1` candidates, so `k` of them are free
(`length_freshLabels`). -/
def freshLabels (used : List Name) (k : Nat) : List Name :=
  ((givenCandidates (used.length + k)).filter (!used.contains ·)).take k

/-- The label of the match `reduceGivenConditions` adds: the first of `given`,
`given2`, `given3`, ... that the specification does not name. -/
def givenConditionsLabel (c : ConditionedSpecification) : Name :=
  (freshLabels c.labels 1).head?.getD "given"

end JinagaSpec
