import JinagaSpec.Serve

/-!
# Withholding the details of an excluded entity (jinaga-spec#165 T18)

A feed must not deliver the facts a read reaches only through an entity it
excludes, and neither must a rule's feeds (the maintainer's decision on T17):
a negative condition is how a specification or a rule revokes or narrows
access; under jinaga-spec#20's guard a purge is invisible only if the purged
root's descendants are withheld; and replicas forward what they hold.

**Where the read reaches a fact.** A *context* of the read binds a match `x`
of a level together with the matches of the level before it that `x` needs,
directly or through others (`needed`), each with its positive conditions
joined and only its path conditions kept (`level`); then, optionally, the
level of one of `x`'s negative conditions (its witnesses), and below that a
context of the level of one of that condition's own negative conditions (the
witnesses' cancellers), and so on. "Reached through" is the dependency
relation `needed`, not the order the read is written in, so that the notion
does not depend on the writing: a match that does not need an excluded one
is not reached through it, wherever it is written.

**Excluded.** A context's *guards* are the negative conditions of the
matches it needs, at each level it passes through: the conditions of the
entities it is reached through. The context is excluded at a binding where
one of them does not `Passes`: it has a witness nothing has tried to cancel.
So exclusion is of the binding, not of a fact alone: a condition may name
another label than the match it is written on (a freeze that names the group,
written on the folder), and then it excludes the folder together with that
group.

**Reached.** `Specification.reached` is every fact a context binds where
none of its guards excludes it, every given, and the ancestors of each. The
facts a read reaches only through an excluded entity, its *details*, are
those it binds in no other way. The excluded entity itself, and the witness
that excludes it, are reached: a match's own conditions are not among the
guards of its own context. That is jinaga-spec#20's shape: a purge spares
the root and its triggers, and removes what is below the root.

**Withholding** (`Withholds`): a feed delivers the same facts from a graph
and from any part of it that keeps what the read reaches. So no feed delivers
a detail, nor a fact whose delivery depends on one, and removing details (a
purge under #20's guard) changes no feed.
-/
namespace JinagaSpec

/-- The negative condition `ns` passes at `σ` (`Passes`, decided): it has no
witness, or one of its witnesses has a fact of one of its own negative
conditions. -/
def passes (g : Graph) (σ : Env) (ns : List Match) : Bool :=
  (evalMatches g σ (level ns)).isEmpty ||
    (evalMatches g σ (level ns)).any fun w => (negativesOf ns).any fun ns' => !(evalMatches g w (level ns')).isEmpty

/-- The contexts in which the level `ms` reaches a fact, after the matches
`before` of the level, each with its guards. A context binds a match `m` and
the matches before it that `m` needs (`needed`), and goes on, or not, to the
level of one of `m`'s negative conditions and from there to a context of the
level of one of that condition's own. Its guards are the negative conditions
of the matches `m` needs, and those of the contexts below. -/
def contextsIn (before : List Match) : List Match → List (List Match × List (List Match))
  | [] => []
  | m :: rest =>
    let below : List (List Match × List (List Match)) := ([], []) :: (negativesOf [m]).attach.flatMap fun ⟨ns, _⟩ =>
      (level ns, []) :: (negativesOf ns).attach.flatMap fun ⟨ns', _⟩ =>
        (contextsIn [] ns').map fun (c, gs) => (level ns ++ c, gs)
    below.map (fun (c, gs) => (level (needed m before ++ [m]) ++ c, negativesOf (needed m before) ++ gs)) ++
      contextsIn (before ++ [m]) rest
termination_by ms => sizeOf ms
decreasing_by
  all_goals simp_wf
  · rename_i h1 h2
    exact Nat.lt_trans (sizeOf_negativesOf _ h2) (sizeOf_negativesOf_unit _ h1)
  · omega

/-- The contexts of the child specifications of `p`, at every depth, inside
the enclosing matches `E`: each context of a child's matches, after the
enclosing level whole, guarded by every negative condition of it. A child's
results are read per row of the enclosing specification, so a child reaches
nothing through a row the enclosing level excludes, whether or not its
matches name that row's labels; the feeds of a child go on from a feed of the
whole enclosing level, filtered or restored (`projectionFeeds`). -/
def childContexts (E : List Match) : Projection → List (List Match × List (List Match))
  | p => p.children.attach.flatMap fun ⟨c, _⟩ =>
    (contextsIn [] c.1).map (fun (cx, gs) => (level E ++ cx, negativesOf E ++ gs)) ++ childContexts (E ++ c.1) c.2
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- The contexts of a read: those of its matches, and those of its child
specifications at every depth. -/
def Specification.contexts (s : Specification) : List (List Match × List (List Match)) :=
  contextsIn [] s.matchList ++ childContexts s.matchList s.projection

/-- Every given, and every fact a context of `s` binds where each of its
guards passes, on `g`. -/
def Specification.reachedBound (s : Specification) (g : Graph) (env : Env) : List FactId :=
  s.given.filterMap (env ·.name) ++ s.contexts.flatMap fun (c, gs) =>
    ((evalMatches g env c).filter fun σ => gs.all (passes g σ)).flatMap fun σ => (c.map (·.unknown.name)).filterMap σ

/-- **What the read reaches through entities it does not exclude**: every fact
a context binds where each of its guards passes, every given, and the
ancestors of each, on `g`. -/
def Specification.reached (s : Specification) (g : Graph) (env : Env) : List FactId :=
  g.ancestorsOf (s.reachedBound g env)

/-- The part of `g` that `keep` keeps. -/
def Graph.part (g : Graph) (keep : FactId → Bool) : Graph := g.filter (keep ·.id)

/-- **The feeds withhold the details of every excluded entity of `s`**: each
delivers, from any part of `g` that keeps what `s` reaches, what it delivers
from `g`. -/
def Withholds (s : Specification) (Fs : List Specification) : Prop :=
  ∀ (g : Graph) (env : Env) (keep : FactId → Bool), (∀ φ ∈ s.reached g env, keep φ = true) →
    ∀ f ∈ Fs, ∀ φ, φ ∈ deliver [f] (g.part keep) env ↔ φ ∈ deliver [f] g env

/-- `Withholds` at one graph, environment and part, decided: the check the
screens and vectors run. -/
def withholdsOn (Fs : List Specification) (g : Graph) (env : Env) (keep : FactId → Bool) : Bool :=
  let g' := g.part keep
  Fs.all fun f => let a := deliver [f] g' env; let b := deliver [f] g env; a.all b.contains && b.all a.contains


/-! ## A sufficient check

`withholdChecks s Fs` decides a condition under which the feeds `Fs` withhold
the details of every excluded entity of `s` on every graph
(`withholds_of_checks`, `Proofs/Withhold.lean`): each context is hygienic,
each guard of a context has a witness context with fewer matches, and each
feed's labels and filters are backed by contexts whose guards it holds the
states of. -/

/-- The feed `F` holds a state of the negative condition `ns`: it filters by
its level, or has the paths of its level and of the level of one of its own
negative conditions. -/
def guardedBy (F ns : List Match) : Bool :=
  F.any (fun m => m.conditions.any (· == .existential false (level ns))) ||
    (negativesOf ns).any fun ns' => (level ns ++ level ns').all fun m => F.any (·.paths == m)

/-- **The contexts back the feed `F`**: each label of `F` is bound by a
context whose matches' paths `F` has, and whose guards `F` holds the states
of; each filter of `F` is a context's level, after a context whose matches'
paths `F` has and whose guards `F` holds the states of. -/
def backedBy (ctxs : List (List Match × List (List Match))) (F : List Match) : Bool :=
  let has := fun c : List Match => c.all fun m => F.any (·.paths == m)
  (F.all fun x => ctxs.any fun p => p.1.any (·.unknown.name == x.unknown.name) && has p.1 && p.2.all (guardedBy F)) &&
    F.all fun m => m.conditions.all fun
      | .existential false L => ctxs.any fun p => has p.1 && p.2.all (guardedBy F) &&
          ctxs.any fun q => Match.beqList q.1 (p.1 ++ L) && q.2.all fun n => p.2.any (Match.beqList n)
      | _ => true

/-- **Each guard of a context has a witness context**: fewer of the context's
matches with some of its guards, a context, and the guard's level after
them, a context with some of those guards. -/
def witnessClosed (ctxs : List (List Match × List (List Match))) : Bool :=
  ctxs.all fun p => p.2.all fun ns => ctxs.any fun q =>
    decide (q.1.length < p.1.length) && q.1.all (fun m => p.1.any (· == m)) &&
      q.2.all (fun n => p.2.any (Match.beqList n)) &&
      ctxs.any fun r => Match.beqList r.1 (q.1 ++ level ns) && r.2.all fun n => q.2.any (Match.beqList n)

/-- A context is hygienic: path conditions only, scoped, each label once and
no given; its guards scoped in it. -/
def contextOK (G0 : List Name) (p : List Match × List (List Match)) : Bool :=
  p.1.all (·.conditions.all (·.isPath)) && isScopedMatches G0 p.1 && decide (p.1.map (·.unknown.name)).Nodup &&
    p.1.all (fun m => !G0.contains m.unknown.name) && p.2.all (isScopedMatches (G0 ++ p.1.map (·.unknown.name)))

/-- A feed is hygienic: path conditions and filters over path conditions,
scoped, each label once and no given. -/
def feedOK (G0 : List Name) (F : List Match) : Bool :=
  F.all (·.conditions.all fun
    | .path _ => true
    | .existential false L => L.all (·.conditions.all (·.isPath))
    | .existential true _ => false) &&
    isScopedMatches G0 F && decide (F.map (·.unknown.name)).Nodup && F.all (fun m => !G0.contains m.unknown.name)

/-- **The check that the feeds `Fs` withhold the details of every excluded
entity of `s`** (`withholds_of_checks`). -/
def withholdChecks (s : Specification) (Fs : List Specification) : Bool :=
  let G0 := s.given.map (·.name)
  s.contexts.all (contextOK G0) && witnessClosed s.contexts &&
    Fs.all fun f => backedBy s.contexts f.matchList && feedOK G0 f.matchList

end JinagaSpec
