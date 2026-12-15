import JinagaSpec.ProductFree
import JinagaSpec.GivenConditions

/-!
# Chain specifications: the first two tiers (jinaga-spec#165, T1 and T2)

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

A **polar chain** (the second tier, T2, `isPolarChain`) relaxes clause 3 only:

3'. **A match has at most one positive and at most one negative existential
   condition**, in either order. Each is a chain from the match, at every
   depth, by the same clause 3'.

Every chain is a polar chain (`Specification.Chain.polar`, `isChain_polar`).
An apart polar chain's feeds cut as written are its feeds in canonical order
with no normalization, and none is a product (`polarChain_tier`): canonical
order moves a match's positive condition after its negative one
(`Specification.inCanonOrder_chainBy`), and the written cut reads a positive
condition only by lifting it into its host's level, wherever it is written
(`buildFeeds_positivesLast`). Two positive conditions on a match are refused:
canonical order sorts them by their structure under the canonical labelling
and collapses a repeat, and the feeds cut as written follow their written
order, so a client would need the canonical labelling to know the
replicator's order (`two-positives-sorted`, `two-positives-repeated`,
`PolarCases.lean`); none of the measured corpora writes two
(`docs/tiers.md`).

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
  the proof that a chain is in canonical order (`inCanonOrder_chain`,
  which reads the match as `arrange` writes it, path conditions first); no input is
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

/-- The clause of the chain rule a refusal breaks. `oneExistential` is
clause 3 of the first tier, `onePerPolarity` the second tier's. -/
inductive ChainClause | joinsBefore | namesOnlyHost | oneExistential | onePerPolarity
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

/-- A positive existential condition. -/
def Condition.isPositive : Condition → Bool
  | .existential e _ => e
  | .path _ => false

@[simp] theorem Condition.isPositive_path (pc : PathCondition) : (Condition.path pc).isPositive = false := rfl
@[simp] theorem Condition.isPositive_existential (e : Bool) (ms : List Match) :
    (Condition.existential e ms).isPositive = e := rfl

/-- The conditions with the positive ones moved last, each part in its order. -/
def positivesLast (cs : List Condition) : List Condition := cs.filter (!·.isPositive) ++ cs.filter (·.isPositive)

/-! ## Moving the conditions a predicate selects last

One rewriting serves two forms: each match's positive conditions moved last
(`Specification.positivesLast`, T2) and each match's purge conditions moved
first (`Specification.purgeOrdered`, T19), which moves the others last. -/

mutual
  /-- Each match's conditions that `p` selects, given the match's unknown,
  moved after its others, each part in its order, at every depth. -/
  def lastIn (p : Label → Condition → Bool) : List Match → List Match
    | [] => []
    | .mk u cs :: rest => .mk u ((lastEach p cs).filter (!p u ·) ++ (lastEach p cs).filter (p u)) :: lastIn p rest

  def lastEach (p : Label → Condition → Bool) : List Condition → List Condition
    | [] => []
    | .path pc :: cs => .path pc :: lastEach p cs
    | .existential e ms :: cs => .existential e (lastIn p ms) :: lastEach p cs
end

mutual
  def lastProjection (p : Label → Condition → Bool) : Projection → Projection
    | .fact l => .fact l
    | .composite cs => .composite (lastComponents p cs)

  def lastComponents (p : Label → Condition → Bool) : List Component → List Component
    | [] => []
    | .specification n ms q :: cs => .specification n (lastIn p ms) (lastProjection p q) :: lastComponents p cs
    | c :: cs => c :: lastComponents p cs
end

/-- The specification with each match's conditions that `p` selects moved
last, at every depth and in every child specification. -/
def Specification.lastBy (p : Label → Condition → Bool) (s : Specification) : Specification :=
  { s with matchList := lastIn p s.matchList, projection := lastProjection p s.projection }

/-- The number of existential conditions of the polarity `e` among the
conditions: positive if `e`, negative if not. -/
def polarCount (e : Bool) (cs : List Condition) : Nat :=
  (cs.filter fun c => !c.isPath && c.isPositive == e).length

/-- **Clause 3** on a match's conditions: at most one existential condition
(the first tier, a chain), or, `polar`, at most one of each polarity (the
second tier, a polar chain). -/
def oneExistential (polar : Bool) (cs : List Condition) : Bool :=
  if polar then polarCount true cs ≤ 1 && polarCount false cs ≤ 1 else existentialCount cs ≤ 1

/-- The clause 3 a refusal names. -/
def clause3 (polar : Bool) : ChainClause := if polar then .onePerPolarity else .oneExistential

mutual
  /-- The refusals of a level whose first match may join `targets`, with
  clause 3 of the first tier, or, `polar`, of the second. -/
  def matchesErrors (polar : Bool) (targets : List Name) : List Match → List ChainError
    | [] => []
    | .mk u cs :: rest =>
      (if joinsFirst targets cs then [] else [⟨.joinsBefore, u.name, (pathsOf cs).map (·.labelRight)⟩]) ++
      (if oneExistential polar cs then [] else [⟨clause3 polar, u.name, []⟩]) ++
      conditionsErrors polar u.name cs ++ matchesErrors polar [u.name] rest

  /-- The refusals of the existential conditions written on the match `host`:
  each names `host` from outside itself, and no other label, and its level is
  a chain from `host`. -/
  def conditionsErrors (polar : Bool) (host : Name) : List Condition → List ChainError
    | [] => []
    | .path _ :: cs => conditionsErrors polar host cs
    | .existential e ms :: cs =>
      (if !ms.isEmpty && (Condition.existential e ms).freeLabels.all (· == host) then []
        else [⟨.namesOnlyHost, host, (Condition.existential e ms).freeLabels.filter (· != host)⟩]) ++
      matchesErrors polar [host] ms ++ conditionsErrors polar host cs
end

/-- What a child specification's first match may join: an unknown of an
enclosing level, or a given if no enclosing level has a match. -/
def childTargets (givens enclosing : List Name) : List Name := if enclosing.isEmpty then givens else enclosing

/-- The refusals of the child specifications of a projection, `enclosing` the
unknowns of the levels it hangs from. -/
def projectionErrors (polar : Bool) (givens enclosing : List Name) : Projection → List ChainError
  | p => p.children.attach.flatMap fun ⟨c, _⟩ =>
      matchesErrors polar (childTargets givens enclosing) c.1 ++
        projectionErrors polar givens (enclosing ++ c.1.map (·.unknown.name)) c.2
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- The located refusals of the chain rule with clause 3 of the first tier,
or, `polar`, of the second, of a specification whose givens carry no
conditions. -/
def chainErrorsBy (polar : Bool) (s : Specification) : List ChainError :=
  let gs := s.given.map (·.name)
  matchesErrors polar gs s.matchList ++ projectionErrors polar gs (s.matchList.map (·.unknown.name)) s.projection

/-- **The located refusals of the chain rule**, of a specification whose
givens carry no conditions: none exactly when it is a chain
(`chainErrors_nil_iff`). -/
def chainErrors : Specification → List ChainError := chainErrorsBy false

/-- **The located refusals of the polar chain rule** (the second tier), of a
specification whose givens carry no conditions: none exactly when it is a
polar chain (`polarChainErrors_nil_iff`). -/
def polarChainErrors : Specification → List ChainError := chainErrorsBy true

/-- The chain rule reads a specification after its givens' conditions are
reduced: a condition on a given is refused (the cases `given-condition` and
`given-condition-alone`, `ChainCases.lean`). -/
def ConditionedSpecification.chainErrors (c : ConditionedSpecification) : List ChainError :=
  JinagaSpec.chainErrors (reduceGivenConditions (givenConditionsLabel c) c)

/-- The polar chain rule, after the givens' conditions are reduced. -/
def ConditionedSpecification.polarChainErrors (c : ConditionedSpecification) : List ChainError :=
  JinagaSpec.polarChainErrors (reduceGivenConditions (givenConditionsLabel c) c)

/-- **A chain**, decided (`isChain_iff`). -/
def isChain (s : Specification) : Bool := (chainErrors s).isEmpty

/-- **A polar chain**, decided (`isPolarChain_iff`). -/
def isPolarChain (s : Specification) : Bool := (polarChainErrors s).isEmpty

/-! ## The predicate -/

mutual
  /-- A level is a chain from `targets`: each match's first condition is a
  path condition, its only one, joining the match before it (the first
  match: one of `targets`), and what follows it is a chain tail. -/
  inductive ChainMatches (polar : Bool) : List Name → List Match → Prop
    | nil {ts} : ChainMatches polar ts []
    | cons {ts u pc rest ms} : pc.labelRight ∈ ts → ChainTail polar u.name rest → ChainMatches polar [u.name] ms →
        ChainMatches polar ts (.mk u (.path pc :: rest) :: ms)

  /-- What follows a match's path condition: nothing, or one existential
  condition, or, `polar`, two of opposite polarities, in either order, each
  with a level that has a match and is a chain from the match `h`. -/
  inductive ChainTail (polar : Bool) : Name → List Condition → Prop
    | nil {h} : ChainTail polar h []
    | existential {h e n ns} : ChainMatches polar [h] (n :: ns) → ChainTail polar h [.existential e (n :: ns)]
    | pair {h e n ns n' ns'} : polar = true → ChainMatches polar [h] (n :: ns) → ChainMatches polar [h] (n' :: ns') →
        ChainTail polar h [.existential e (n :: ns), .existential (!e) (n' :: ns')]
end

/-- Each child specification is a chain from what it may join
(`childTargets`), and so are its own children. -/
inductive ChainProjection (polar : Bool) (givens : List Name) : List Name → Projection → Prop
  | mk {enc p} : (∀ c ∈ p.children, ChainMatches polar (childTargets givens enc) c.1) →
      (∀ c ∈ p.children, ChainProjection polar givens (enc ++ c.1.map (·.unknown.name)) c.2) →
      ChainProjection polar givens enc p

/-- The levels of the specification are chains, with clause 3 of the first
tier, or, `polar`, of the second. -/
def Specification.ChainBy (polar : Bool) (s : Specification) : Prop :=
  ChainMatches polar (s.given.map (·.name)) s.matchList ∧
    ChainProjection polar (s.given.map (·.name)) (s.matchList.map (·.unknown.name)) s.projection

/-- **A chain specification**: its matches are a chain from its givens, and
each child specification a chain from the unknowns of the levels enclosing
it (clauses 1 and 3; clause 2 follows, `chain_freeLabels`). -/
abbrev Specification.Chain : Specification → Prop := Specification.ChainBy false

/-- **A polar chain specification** (the second tier): a chain but that a
match may carry one positive and one negative existential condition. -/
abbrev Specification.PolarChain : Specification → Prop := Specification.ChainBy true

end JinagaSpec
