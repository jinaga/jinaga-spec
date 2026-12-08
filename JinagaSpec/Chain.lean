import JinagaSpec.ProductFree
import JinagaSpec.GivenConditions

/-!
# Chain specifications: the first tier (jinaga-spec#165, T1)

A specification is a **chain** when, after `reduceGivenConditions`, each of
its levels is a chain of matches, each joined to the one before it:

1. **Each match joins the one before it.** A match's first condition is a
   path condition, and it is its only path condition. It joins the match
   immediately before it in its level; the first match of a level joins a
   given (the specification's own matches), an unknown of any enclosing level
   (a child specification's; a given if no enclosing level has a match), or
   the match the condition is written on (an existential condition's).
2. **An existential condition names, from outside itself, the match it is
   written on, and no other.**
3. **A match has at most one existential condition**, of either polarity.

**The tier is `isApart ∧ isChain`**, read after `reduceGivenConditions`.
A client renames apart first (`withDistinctLabels`, as jinaga.js does before
it builds feeds), which makes a read apart if its descendants are well formed
and its givens named once (`withDistinctLabels_apart`), and then checks
`isChain` of the result (`chain_tier_renamed`). Without the renaming a chain
is not enough: a chain whose sibling conditions reuse a label
(`g ← a [!E {d ← a}] ← b [!E {d ← b}]`) is not apart, and its feeds cut as
written differ from the canonical ones (`reused-label`, `ChainCases.lean`).

A chain apart has one writing: the order of each level's matches is forced,
and every condition has one host and one place. So the feeds cut as written
are the feeds in canonical order (`chain_canonFeeds`,
`Proofs/ChainFeeds.lean`), and none is a product (`chain_bridged`). The check
is a short syntactic pass, with a located refusal (`chainErrors`), that a
client can run without the feed builder.

**Why each clause.**

* Clause 1 asks that the path condition be written first. That is needed by
  the proof that a chain is in canonical order (`inCanonOrder_chain`, which
  reads the match as `arrange` writes it, path conditions first); no input is
  known on which the feeds differ without it (`path-not-first`). It costs
  nothing in jinaga.js, whose parser already requires it
  (`matchStructureError`). A later stage should try to remove it.
* A child's first match may join any unknown of any enclosing level, not only
  the last match of the level it hangs from: the rewrite of a fork as one
  child specification per branch hangs two children off two different
  matches of their parent (jinaga.net `MultiProjectionTest.cs:134`). Every
  enclosing unknown is in the context of the child's level, so its order is
  still forced.
* Clause 3 counts existential conditions of either polarity, not only
  negative ones: two of them on one match need an order among themselves,
  which is the next stage's question (`docs/tiers.md`). The issue's text says
  "at most one negative condition", which is inconsistent with its own table;
  this is the table's reading.
* Clause 2 follows from clauses 1 and 3 at every depth (each match of an
  existential condition names the one before it, its first the host:
  `chain_freeLabels`), but for the requirement that the condition have a
  match. It is checked on its own so that a refusal can be located at the
  condition (`ChainClause.namesOnlyHost`); the predicate `Specification.Chain`
  states clauses 1 and 3 and that each existential condition has a match.
  The requirement that it have a match is not for the proof alone: an empty
  condition on a match after the first is hosted, in canonical order, at the
  first, and the feeds differ (`empty-existential`).

**Not every feed is a chain.** The specification's levels are chains, its
feeds need not be: an excluding feed holds the feed so far and the
condition's level, which forks at the condition's host, and a child's level
forks at the unknown it joins (`g ← a ← b [!d]` with a child `c → a`: the
feed `{a, b, c}` forks at `a`). What a chain buys is that each feed is a tree
of the specification's matches joined to one another (`chain_bridged`).

**A condition on a given is never in this tier.** The check reads the
specification after `reduceGivenConditions`, which moves every given's
conditions onto a new first match `x: T [x = g, …]`; the match written first
still joins `g`, not `x` (clause 1), and the moved conditions still name `g`,
not the gate `x` they are now written on (clause 2)
(`ConditionedSpecification.chainErrors`). That the moved conditions name `g`
and not the gate is for a later stage to deal with.
-/
namespace JinagaSpec

/-- The clause of the chain rule a refusal breaks. -/
inductive ChainClause | joinsBefore | namesOnlyHost | oneExistential
deriving Repr, DecidableEq

/-- A refusal: the clause, the label of the match it is located at, and the
labels at fault (what the match's path conditions join, for clause 1; what
the condition names besides its host, for clause 2). -/
structure ChainError where
  clause : ChainClause
  label : Name
  names : List Name
deriving Repr, DecidableEq

/-- Clause 1 on a match: its first condition is a path condition that joins
one of `targets`, and it has no other. -/
def joinsFirst (targets : List Name) : List Condition → Bool
  | .path pc :: rest => targets.contains pc.labelRight && (pathsOf rest).isEmpty
  | _ => false

/-- The number of existential conditions among the conditions. -/
def existentialCount (cs : List Condition) : Nat := (cs.filter (!·.isPath)).length

mutual
  /-- The refusals of a level whose first match may join `targets`. -/
  def matchesErrors (targets : List Name) : List Match → List ChainError
    | [] => []
    | .mk u cs :: rest =>
      (if joinsFirst targets cs then [] else [⟨.joinsBefore, u.name, (pathsOf cs).map (·.labelRight)⟩]) ++
      (if existentialCount cs ≤ 1 then [] else [⟨.oneExistential, u.name, []⟩]) ++
      conditionsErrors u.name cs ++ matchesErrors [u.name] rest

  /-- The refusals of the existential conditions written on the match `host`:
  each names `host` from outside itself, and no other label, and its level is
  a chain from `host`. -/
  def conditionsErrors (host : Name) : List Condition → List ChainError
    | [] => []
    | .path _ :: cs => conditionsErrors host cs
    | .existential e ms :: cs =>
      (if !ms.isEmpty && (Condition.existential e ms).freeLabels.all (· == host) then []
        else [⟨.namesOnlyHost, host, (Condition.existential e ms).freeLabels.filter (· != host)⟩]) ++
      matchesErrors [host] ms ++ conditionsErrors host cs
end

/-- What a child specification's first match may join: an unknown of an
enclosing level, or a given if no enclosing level has a match. -/
def childTargets (givens enclosing : List Name) : List Name := if enclosing.isEmpty then givens else enclosing

/-- The refusals of the child specifications of a projection, `enclosing` the
unknowns of the levels it hangs from. -/
def projectionErrors (givens enclosing : List Name) : Projection → List ChainError
  | p => p.children.attach.flatMap fun ⟨c, _⟩ =>
      matchesErrors (childTargets givens enclosing) c.1 ++
        projectionErrors givens (enclosing ++ c.1.map (·.unknown.name)) c.2
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- **The located refusals of the chain rule**, of a specification whose
givens carry no conditions: none exactly when it is a chain
(`chainErrors_nil_iff`). -/
def chainErrors (s : Specification) : List ChainError :=
  let gs := s.given.map (·.name)
  matchesErrors gs s.matchList ++ projectionErrors gs (s.matchList.map (·.unknown.name)) s.projection

/-- The chain rule reads a specification after its givens' conditions are
reduced: a condition on a given is refused (the cases `given-condition` and
`given-condition-alone`, `ChainCases.lean`). -/
def ConditionedSpecification.chainErrors (c : ConditionedSpecification) : List ChainError :=
  JinagaSpec.chainErrors (reduceGivenConditions (givenConditionsLabel c) c)

/-- **A chain**, decided (`isChain_iff`). -/
def isChain (s : Specification) : Bool := (chainErrors s).isEmpty

/-! ## The predicate -/

mutual
  /-- A level is a chain from `targets`: each match's first condition is a
  path condition, its only one, joining the match before it (the first
  match: one of `targets`), and what follows it is a chain tail. -/
  inductive ChainMatches : List Name → List Match → Prop
    | nil {ts} : ChainMatches ts []
    | cons {ts u pc rest ms} : pc.labelRight ∈ ts → ChainTail u.name rest → ChainMatches [u.name] ms →
        ChainMatches ts (.mk u (.path pc :: rest) :: ms)

  /-- What follows a match's path condition: nothing, or one existential
  condition whose level has a match and is a chain from the match `h`. -/
  inductive ChainTail : Name → List Condition → Prop
    | nil {h} : ChainTail h []
    | existential {h e n ns} : ChainMatches [h] (n :: ns) → ChainTail h [.existential e (n :: ns)]
end

/-- Each child specification is a chain from what it may join
(`childTargets`), and so are its own children. -/
inductive ChainProjection (givens : List Name) : List Name → Projection → Prop
  | mk {enc p} : (∀ c ∈ p.children, ChainMatches (childTargets givens enc) c.1) →
      (∀ c ∈ p.children, ChainProjection givens (enc ++ c.1.map (·.unknown.name)) c.2) →
      ChainProjection givens enc p

/-- **A chain specification**: its matches are a chain from its givens, and
each child specification a chain from the unknowns of the levels enclosing
it (clauses 1 and 3; clause 2 follows, `chain_freeLabels`). -/
def Specification.Chain (s : Specification) : Prop :=
  ChainMatches (s.given.map (·.name)) s.matchList ∧
    ChainProjection (s.given.map (·.name)) (s.matchList.map (·.unknown.name)) s.projection

end JinagaSpec
