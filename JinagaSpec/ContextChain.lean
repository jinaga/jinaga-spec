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

**The fifth and sixth tiers** are the same rule with two parameters
(`LevelBy several forks`, `tierErrorsBy several forks`). `several` drops
clause 3 (T5, `ContextChainBy true`). `forks` (T6, `Specification.Forked`,
decided by `isForked`) widens clause 1: a later match of a level joins *some*
match in scope, not only the one before it: an earlier match of its level or,
in an existential condition or a child, a match of its context (the host, the
host level's earlier matches, the enclosing unknowns), never only a given;
it may also join anything in scope. An existential condition's first match
joins its host, and the condition may name, besides its host and the
context, the earlier matches of its host's level. Each level carries its
context `ctx`, its scope `extra` and its targets: with `forks`, `ctx` is the
givens, `extra` every match in scope so far, and a later match's targets
what `extra` holds past the givens. With `forks = false`, `extra` is `ctx`
at a level's first match, so the rule is T4's and T5's, and a context chain
is forked (`Specification.ContextChainBy.forks`).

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
  one of `targets` and may also join `extra`. Clause 3 is checked unless
  `several` (the fifth tier). Unless `forks`, a later match joins the one
  before it and nothing else, and an existential condition names its host and
  `ctx`; with `forks` (the sixth tier), `ctx` is the givens, a later match
  joins a match in scope (what `extra` holds past the givens: the level's
  earlier matches and, in a condition or a child, the matches its context
  holds) and may join anything in scope (`extra`), and an existential
  condition may name the scope too. -/
  def ctxMatchesErrors (several forks : Bool) (ctx extra targets : List Name) : List Match → List ChainError
    | [] => []
    | .mk u cs :: rest =>
      (if joinsContext targets extra cs then [] else [⟨.joinsBefore, u.name, (pathsOf cs).map (·.labelRight)⟩]) ++
      (if several || oneExistential true cs then [] else [⟨.onePerPolarity, u.name, []⟩]) ++
      ctxConditionsErrors several forks ctx (bif forks then extra else ctx) u.name cs ++
      ctxMatchesErrors several forks ctx (bif forks then extra ++ [u.name] else [])
        (bif forks then (extra ++ [u.name]).drop ctx.length else [u.name]) rest

  /-- The refusals of the existential conditions written on the match `host`
  of a level whose conditions may name `scope`: each names, from outside
  itself, `host` and `scope` only, and its level is one from `host`, in scope
  `scope` and `host`, its context `ctx ++ [host]` (with `forks`, the givens
  `ctx`). -/
  def ctxConditionsErrors (several forks : Bool) (ctx scope : List Name) (host : Name) : List Condition → List ChainError
    | [] => []
    | .path _ :: cs => ctxConditionsErrors several forks ctx scope host cs
    | .existential e ms :: cs =>
      (if !ms.isEmpty && (Condition.existential e ms).freeLabels.all (scope ++ [host]).contains then []
        else [⟨.namesOnlyHost, host, (Condition.existential e ms).freeLabels.filter (!(scope ++ [host]).contains ·)⟩]) ++
      ctxMatchesErrors several forks (bif forks then ctx else ctx ++ [host]) (scope ++ [host]) [host] ms ++
        ctxConditionsErrors several forks ctx scope host cs
end

/-- The refusals of the child specifications of a projection, `enclosing` the
unknowns of the levels it hangs from. -/
def ctxProjectionErrors (several forks : Bool) (givens enclosing : List Name) : Projection → List ChainError
  | p => p.children.attach.flatMap fun ⟨c, _⟩ =>
      ctxMatchesErrors several forks (bif forks then givens else givens ++ enclosing) (givens ++ enclosing)
          (childTargets givens enclosing) c.1 ++
        ctxProjectionErrors several forks givens (enclosing ++ c.1.map (·.unknown.name)) c.2
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- **The located refusals of a tier from the fourth to the sixth**, of a
specification whose givens carry no conditions: clause 3 checked unless
`several`, forks refused unless `forks`. None exactly when it is one
(`tierErrorsBy_nil_iff`). -/
def tierErrorsBy (several forks : Bool) (s : Specification) : List ChainError :=
  let gs := s.given.map (·.name)
  ctxMatchesErrors several forks gs gs gs s.matchList ++
    ctxProjectionErrors several forks gs (s.matchList.map (·.unknown.name)) s.projection

/-- **The located refusals of the context-chain rule**, of a specification
whose givens carry no conditions, clause 3 checked unless `several`: none
exactly when it is a context chain (`contextChainErrorsBy_nil_iff`). -/
def contextChainErrorsBy (several : Bool) (s : Specification) : List ChainError := tierErrorsBy several false s

/-- The fourth tier's refusals: clause 3 checked. -/
def contextChainErrors (s : Specification) : List ChainError := contextChainErrorsBy false s

/-- The sixth tier's refusals (jinaga-spec#165, T6): forks, and any number of
existential conditions on a match. -/
def forkErrors (s : Specification) : List ChainError := tierErrorsBy true true s

/-- The rule read after the givens' conditions are reduced. -/
def ConditionedSpecification.contextChainErrorsBy (several : Bool) (c : ConditionedSpecification) : List ChainError :=
  JinagaSpec.contextChainErrorsBy several (reduceGivenConditions (givenConditionsLabel c) c)

def ConditionedSpecification.contextChainErrors (c : ConditionedSpecification) : List ChainError :=
  c.contextChainErrorsBy false

def ConditionedSpecification.forkErrors (c : ConditionedSpecification) : List ChainError :=
  JinagaSpec.forkErrors (reduceGivenConditions (givenConditionsLabel c) c)

/-- **A tier from the fourth to the sixth**, decided (`isTierBy_iff`). -/
def isTierBy (several forks : Bool) (s : Specification) : Bool := (tierErrorsBy several forks s).isEmpty

/-- **A context chain**, clause 3 checked unless `several`, decided
(`isContextChainBy_iff`). The fifth tier is `isContextChainBy true`. -/
def isContextChainBy (several : Bool) (s : Specification) : Bool := isTierBy several false s

/-- **A context chain** of the fourth tier, decided (`isContextChain_iff`). -/
def isContextChain (s : Specification) : Bool := isContextChainBy false s

/-- **A forked specification**, the sixth tier, decided (`isForked_iff`). -/
def isForked (s : Specification) : Bool := isTierBy true true s

/-! ## The predicate -/

/-- **The levels of a tier, clause 3 and forks parameters**: the next match
of a level has a path condition joining one of `targets`, each joins one of
`targets` or `extra`, none is written twice; unless `several`, it has at most
one existential condition of each polarity; each of its existential
conditions has a match and a level that is one from the match, its context
what the condition may name and the match. Unless `forks`, a later match
joins the match before it only, and a condition may name `ctx`. With `forks`
(the sixth tier), `ctx` is the givens, and a later match joins a match in
scope (what `extra` holds past the givens: the level's earlier matches and,
in a condition or a child, the matches of its context) and may join anything
in scope (`extra` and the earlier matches), and a condition may name the
scope. -/
inductive LevelBy (several forks : Bool) : List Name → List Name → List Name → List Match → Prop
  | nil {ctx extra ts} : LevelBy several forks ctx extra ts []
  | cons {ctx extra ts u cs ms} : (∃ pc ∈ pathsOf cs, pc.labelRight ∈ ts) →
      (∀ pc ∈ pathsOf cs, pc.labelRight ∈ ts ∨ pc.labelRight ∈ extra) → (pathsOf cs).Nodup →
      (several = true ∨ oneExistential true cs = true) →
      (∀ e ns, .existential e ns ∈ cs → ns ≠ []) →
      (∀ e ns, .existential e ns ∈ cs → LevelBy several forks (bif forks then ctx else ctx ++ [u.name])
        ((bif forks then extra else ctx) ++ [u.name]) [u.name] ns) →
      LevelBy several forks ctx (bif forks then extra ++ [u.name] else [])
        (bif forks then (extra ++ [u.name]).drop ctx.length else [u.name]) ms →
      LevelBy several forks ctx extra ts (.mk u cs :: ms)

/-- **The levels of a context chain, clause 3 a parameter** (the fourth and
fifth tiers): each later match joins the match before it only. -/
abbrev CtxLevel (several : Bool) := LevelBy several false

/-- What each child specification of a projection is, and each of its own,
`enc` the unknowns of the levels it hangs from: `P enc` of its matches. -/
inductive EachChild (P : List Name → List Match → Prop) : List Name → Projection → Prop
  | mk {enc p} : (∀ c ∈ p.children, P enc c.1) → (∀ c ∈ p.children, EachChild P (enc ++ c.1.map (·.unknown.name)) c.2) →
      EachChild P enc p

/-- **A tier from the fourth to the sixth**: its matches are a level from its
givens, and each child specification one from the unknowns of the levels
enclosing it. -/
def Specification.TierBy (several forks : Bool) (s : Specification) : Prop :=
  let gs := s.given.map (·.name)
  LevelBy several forks gs gs gs s.matchList ∧
    EachChild (fun enc ms => LevelBy several forks (bif forks then gs else gs ++ enc) (gs ++ enc) (childTargets gs enc) ms)
      (s.matchList.map (·.unknown.name)) s.projection

/-- **A context chain, clause 3 a parameter**: its matches are a context
chain from its givens, and each child specification one from the unknowns of
the levels enclosing it. With `several`, the fifth tier. -/
def Specification.ContextChainBy (several : Bool) (s : Specification) : Prop := s.TierBy several false

/-- **A context chain** (the fourth tier): its matches are a context chain
from its givens, and each child specification one from the unknowns of the
levels enclosing it, with at most one existential condition of each polarity
on a match (clauses 1 and 3; clause 2 follows, `ctx_freeLabels`). -/
def Specification.ContextChain (s : Specification) : Prop := s.ContextChainBy false

/-- **A forked specification** (the sixth tier, jinaga-spec#165, T6): every
match hangs from an earlier one. Each later match of a level joins some
match in scope that is not a given: an earlier match of its level or, in a
condition or a child, a match of its context; any further path condition joins anything in
scope; an existential condition's first match joins its host, and the
condition may also name the earlier matches of its host's level; any number
of existential conditions on a match. -/
def Specification.Forked (s : Specification) : Prop := s.TierBy true true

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
