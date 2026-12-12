import JinagaSpec.Chain
import JinagaSpec.WellFormed

/-!
# Conditions on a given, through a gate: the third tier (jinaga-spec#165, T3)

`reduceGivenConditions` moves the conditions on a given `g` onto a new first
match, the **gate** `x: T [x = g, …]`. After it, `x` and `g` name one fact:
the gate's path condition walks no role, so it holds only of the given's own
fact. The reduction names the gate in the matches where they named `g`
(jinaga-spec#165, T18), so the gate's conditions guard them, but it keeps both
names: the moved conditions and the projection still name `g`. That
redundancy is what refuses a condition on a given in the first tier: the moved
conditions name `g`, not the gate they are written on (`given-condition`,
`ChainCases.lean`). Before T18 the match written first still joined `g`, and a
checker that read `g` as joining nothing saw a product where there was none:
the gate and the first match were each joined only to the given, so the
reduction's feed `{x, a}` was not `Linked`, although its form, which merges the
alias, is (`given-condition`, `GateCases.lean`).

`gateGivenConditions` removes the redundancy: it reduces, and names the gate,
`x`, wherever the specification named the given it is bound to, `g`, after the
gate's own path condition: in the moved conditions and in the projection, its
child specifications included, as well as in the matches, where the reduction
already does. Only the gate's `x = g` still
names `g`. Its rows, the facts its projection names, are the reduction's
(`read_gateGivenConditions`, proved); its child specifications' results are
the reduction's on the vectors' graphs (checked, not proved); and its feeds
have the reduction's keys on every vector (checked, not proved). Both checks
are `checkGateCases`, `Vectors.lean`.

**The third tier** is the chain rule after the gate: a specification whose one
given carries one condition is in it when `gateGivenConditions` makes it a
chain (`ConditionedSpecification.GateChain`, decided by `gateChainErrors`).
Several conditions, on one given or on several, land on the one gate and are
refused by clause 3 (a later stage's question), and a condition that names
another given, by clause 2. `gate_tier` (`Proofs/Gate.lean`) is the first
tier's theorem on the gated specification, and the gate has no fan-out: every
solution binds it to the given's own fact (`gate_binds_given`).
-/
namespace JinagaSpec

/-- **Reduce the conditions on the givens onto a gate, and name the gate
wherever the given it is bound to was named.** The gate `x: T [x = g, …]` is
`reduceGivenConditions`'; every other label `g` the specification names, in
the moved conditions, the matches and the projection, is `x`. Without
conditions, the specification is unchanged. -/
def gateGivenConditions (x : Name) (c : ConditionedSpecification) : Specification :=
  match c.given.find? (!·.2.isEmpty) with
  | some (g0, _) =>
    let σ := substLabel g0.name x
    { c.spec with
      matchList := .mk { name := x, type := g0.type }
        (.path { rolesLeft := [], labelRight := g0.name, rolesRight := [] } :: relabelConditions σ c.conditions) ::
          relabelMatches σ c.matchList
      projection := relabelProjection σ c.projection }
  | none => c.spec

/-- The specification a client checks and builds feeds from: its givens'
conditions through the gate, labelled `givenConditionsLabel`. -/
def ConditionedSpecification.gated (c : ConditionedSpecification) : Specification :=
  gateGivenConditions (givenConditionsLabel c) c

/-- **The located refusals of the third tier**: the chain rule's, on the
specification through its gate. -/
def ConditionedSpecification.gateChainErrors (c : ConditionedSpecification) : List ChainError :=
  JinagaSpec.chainErrors c.gated

/-- **Through its gate, a chain** (the third tier, decided by
`isGateChain_iff`). -/
def ConditionedSpecification.GateChain (c : ConditionedSpecification) : Prop := c.gated.Chain

def ConditionedSpecification.isGateChain (c : ConditionedSpecification) : Bool := c.gateChainErrors.isEmpty

/-- **The third tier, as a client checks it**, everything `gate_tier` assumes:
through its gate, every descendant is well formed, the givens are named once,
and, renamed apart (`withDistinctLabels`), it is a chain. -/
def ConditionedSpecification.inGateTier (c : ConditionedSpecification) : Bool :=
  isWellFormedDeep c.gated && (c.given.map (·.1.name)).Nodup && isChain (withDistinctLabels c.gated)

end JinagaSpec
