import JinagaSpec.Chain

/-!
# Context chains: chains with joins to the context (jinaga-spec#165, T4)

A **context chain** is a chain (`Chain.lean`, T1) whose first match of each
level may also join the level's context. After `reduceGivenConditions`, each
level is a chain of matches:

1. **Each match joins the one before it, and the first may also join the
   context.** Each match has a path condition joining the match immediately
   before it in its level, and no other path condition, but that the first
   match of a level joins one of the level's targets and may also join its
   context:

   | level | targets | context |
   |---|---|---|
   | the specification's matches | its givens | its givens |
   | a child specification | an unknown of an enclosing level, a given if none has a match | the givens and every enclosing unknown |
   | an existential condition on `h` | `h` | the context of the level holding `h`, and `h` |

   No path condition is written twice on one match. The path conditions
   may be written in any order, before or after the existential condition.
2. **An existential condition names, from outside itself, the match it is
   written on and the context of its level, and no other**, and has a match.
3. **A match has at most one positive and at most one negative existential
   condition**, in either order (T2's clause 3').

So `u: Employee [u->office = p1  u->user = p2]` (two givens) and
`!E { r: Read [r->message = m  r->user = u] }` (on `m`, `u` a given) are
context chains; the key gate `!E { up: Update [up->record = r  up->location = l] }`,
whose first match joins `l`, another match of the level holding `r`, is not.

**The tier is `isApart ∧ isContextChain`**, read after
`reduceGivenConditions` and renaming apart, as for chains. A context chain
apart has one order: the first match of each level is the only one joined to
the context, and each later one joins only the match before it, so the order
is as written. What the canonical order changes is the order of a match's path
conditions: it writes them first, sorted by their other end's place in the
context, then by their roles (`pathSortKey`), and then the negative
existential condition before the positive one. `Specification.sortPaths` does
the same without the canonical labelling, and the feeds of a context chain cut
as written, once sorted, are its feeds in canonical order
(`contextChain_canonFeeds`, `Proofs/ContextChainFeeds.lean`). A client sorts
with the place of each label in the givens and the enclosing levels as
written, and the role names: no labelling, no costs.

**Why each clause.**

* Only the first match of a level joins the context. A later match that
  joins the context is a second way into the level: the canonical order then
  starts from whichever of the two the costs and the labelling prefer, and the
  excluding feed of a condition written before it can differ
  (`later-match-joins-the-context`, from jinaga.js's
  `connectedDescendantsSpec.ts`, "J! ordered to reach c through x"). That is
  a fork, for the stage that orders forks.
* An existential condition's context holds the match it is written on and the
  context of its level, not the other matches of that level: a join to one of
  those is the key gate, a second join within the level, for a later stage.
* No path condition twice: the canonical order keeps a condition written twice
  once (`Specification.collapse`), so the feeds cut as written would hold it
  twice (`repeated-path`).
* T1's requirement that the path condition be written first is dropped: the
  sort writes it where the canonical order puts it, after the joins to the
  context.

A polar chain (T2) is a context chain (`Specification.ChainBy.contextChain`),
so `isPolarChain s → isContextChain s`, and sorted it is its positive
conditions moved last (`Specification.ChainBy.sortPaths`), a chain of the
first tier as written.
-/
namespace JinagaSpec

/-- Clause 1 on a match: some path condition joins one of `targets`, each
joins one of `targets` or `extra`, and none is written twice. -/
def joinsContext (targets extra : List Name) (cs : List Condition) : Bool :=
  (pathsOf cs).any (targets.contains ·.labelRight) &&
    (pathsOf cs).all (fun pc => targets.contains pc.labelRight || extra.contains pc.labelRight) &&
    decide (pathsOf cs).Nodup

mutual
  /-- The refusals of a level whose context is `ctx`, whose next match joins
  one of `targets` and may also join `extra`. -/
  def ctxMatchesErrors (ctx extra targets : List Name) : List Match → List ChainError
    | [] => []
    | .mk u cs :: rest =>
      (if joinsContext targets extra cs then [] else [⟨.joinsBefore, u.name, (pathsOf cs).map (·.labelRight)⟩]) ++
      (if oneExistential true cs then [] else [⟨.onePerPolarity, u.name, []⟩]) ++
      ctxConditionsErrors ctx u.name cs ++ ctxMatchesErrors ctx [] [u.name] rest

  /-- The refusals of the existential conditions written on the match `host`
  of a level whose context is `ctx`: each names, from outside itself, `host`
  and `ctx` only, and its level is a context chain from `host`, its context
  `ctx` and `host`. -/
  def ctxConditionsErrors (ctx : List Name) (host : Name) : List Condition → List ChainError
    | [] => []
    | .path _ :: cs => ctxConditionsErrors ctx host cs
    | .existential e ms :: cs =>
      (if !ms.isEmpty && (Condition.existential e ms).freeLabels.all (ctx ++ [host]).contains then []
        else [⟨.namesOnlyHost, host, (Condition.existential e ms).freeLabels.filter (!(ctx ++ [host]).contains ·)⟩]) ++
      ctxMatchesErrors (ctx ++ [host]) (ctx ++ [host]) [host] ms ++ ctxConditionsErrors ctx host cs
end

/-- The refusals of the child specifications of a projection, `enclosing` the
unknowns of the levels it hangs from. -/
def ctxProjectionErrors (givens enclosing : List Name) : Projection → List ChainError
  | p => p.children.attach.flatMap fun ⟨c, _⟩ =>
      ctxMatchesErrors (givens ++ enclosing) (givens ++ enclosing) (childTargets givens enclosing) c.1 ++
        ctxProjectionErrors givens (enclosing ++ c.1.map (·.unknown.name)) c.2
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- **The located refusals of the context-chain rule**, of a specification
whose givens carry no conditions: none exactly when it is a context chain
(`contextChainErrors_nil_iff`). -/
def contextChainErrors (s : Specification) : List ChainError :=
  let gs := s.given.map (·.name)
  ctxMatchesErrors gs gs gs s.matchList ++ ctxProjectionErrors gs (s.matchList.map (·.unknown.name)) s.projection

/-- The rule read after the givens' conditions are reduced. -/
def ConditionedSpecification.contextChainErrors (c : ConditionedSpecification) : List ChainError :=
  JinagaSpec.contextChainErrors (reduceGivenConditions (givenConditionsLabel c) c)

/-- **A context chain**, decided (`isContextChain_iff`). -/
def isContextChain (s : Specification) : Bool := (contextChainErrors s).isEmpty

/-! ## The predicate -/

mutual
  /-- A level is a context chain, its context `ctx`: its next match has a path
  condition joining one of `targets`, each joins one of `targets` or `extra`,
  none is written twice, and its existential conditions are a context-chain
  tail; each later match joins the match before it only. -/
  inductive CtxMatches : List Name → List Name → List Name → List Match → Prop
    | nil {ctx extra ts} : CtxMatches ctx extra ts []
    | cons {ctx extra ts u cs ms} : (∃ pc ∈ pathsOf cs, pc.labelRight ∈ ts) →
        (∀ pc ∈ pathsOf cs, pc.labelRight ∈ ts ∨ pc.labelRight ∈ extra) → (pathsOf cs).Nodup →
        CtxTail ctx u.name (cs.filter (!·.isPath)) → CtxMatches ctx [] [u.name] ms →
        CtxMatches ctx extra ts (.mk u cs :: ms)

  /-- A match's existential conditions: none, one, or two of opposite
  polarities in either order, each with a level that has a match and is a
  context chain from the match `h`, its context `ctx` and `h`. -/
  inductive CtxTail : List Name → Name → List Condition → Prop
    | nil {ctx h} : CtxTail ctx h []
    | existential {ctx h e n ns} : CtxMatches (ctx ++ [h]) (ctx ++ [h]) [h] (n :: ns) →
        CtxTail ctx h [.existential e (n :: ns)]
    | pair {ctx h e n ns n' ns'} : CtxMatches (ctx ++ [h]) (ctx ++ [h]) [h] (n :: ns) →
        CtxMatches (ctx ++ [h]) (ctx ++ [h]) [h] (n' :: ns') →
        CtxTail ctx h [.existential e (n :: ns), .existential (!e) (n' :: ns')]
end

/-- Each child specification is a context chain from what it may join, its
context the givens and the enclosing unknowns, and so are its own children. -/
inductive CtxProjection (givens : List Name) : List Name → Projection → Prop
  | mk {enc p} : (∀ c ∈ p.children, CtxMatches (givens ++ enc) (givens ++ enc) (childTargets givens enc) c.1) →
      (∀ c ∈ p.children, CtxProjection givens (enc ++ c.1.map (·.unknown.name)) c.2) →
      CtxProjection givens enc p

/-- **A context chain**: its matches are a context chain from its givens, and
each child specification one from the unknowns of the levels enclosing it
(clauses 1 and 3; clause 2 follows, `ctx_freeLabels`). -/
def Specification.ContextChain (s : Specification) : Prop :=
  CtxMatches (s.given.map (·.name)) (s.given.map (·.name)) (s.given.map (·.name)) s.matchList ∧
    CtxProjection (s.given.map (·.name)) (s.matchList.map (·.unknown.name)) s.projection

/-! ## The normalization: path conditions sorted -/

/-- A match's path conditions in the order the canonical order writes them
(`arrange`): by their other end's place in `C`, then their roles. -/
def sortedPaths (C : List Name) (cs : List Condition) : List Condition :=
  ((pathsOf cs).mergeSort fun a b => pathSortKey C a ≤ pathSortKey C b).map .path

mutual
  /-- Each match of a level, `C` the level's context followed by its unknowns:
  its path conditions sorted and written first, then its negative
  existential conditions, then its positive ones, their levels sorted in
  turn. -/
  def sortIn (C : List Name) : List Match → List Match
    | [] => []
    | .mk u cs :: rest => .mk u (sortedPaths C cs ++ positivesLast (sortExistentials C cs)) :: sortIn C rest

  /-- The existential conditions, each level sorted, its context `C`. -/
  def sortExistentials (C : List Name) : List Condition → List Condition
    | [] => []
    | .path _ :: cs => sortExistentials C cs
    | .existential e ns :: cs => .existential e (sortIn (C ++ ns.map (·.unknown.name)) ns) :: sortExistentials C cs
end

mutual
  /-- Each child specification sorted, `ctx` the givens and the enclosing unknowns. -/
  def sortProjection (ctx : List Name) : Projection → Projection
    | .fact l => .fact l
    | .composite cs => .composite (sortComponents ctx cs)

  def sortComponents (ctx : List Name) : List Component → List Component
    | [] => []
    | .specification n ms p :: cs =>
      .specification n (sortIn (ctx ++ ms.map (·.unknown.name)) ms) (sortProjection (ctx ++ ms.map (·.unknown.name)) p) ::
        sortComponents ctx cs
    | c :: cs => c :: sortComponents ctx cs
end

/-- **The path conditions sorted**: at every depth, each match's path
conditions written first, in the order the canonical order puts them, by
their other end's place in the context (the givens, then the unknowns of each
enclosing level, as written) and then their roles; its existential conditions
after them. What a client computes before cutting the feeds of a context
chain (`contextChain_canonFeeds`). -/
def Specification.sortPaths (s : Specification) : Specification :=
  let C := s.given.map (·.name) ++ s.matchList.map (·.unknown.name)
  { s with matchList := sortIn C s.matchList, projection := sortProjection C s.projection }

end JinagaSpec
