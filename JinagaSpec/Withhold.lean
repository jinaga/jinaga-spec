import JinagaSpec.Serve

/-!
# Withholding the details of an excluded entity (jinaga-spec#165 T18)

A feed must not deliver the facts a read reaches only through an entity it
excludes, and neither must a rule's feeds (the maintainer's decision on T17):
a negative condition is how a specification or a rule revokes or narrows
access; under jinaga-spec#20's guard a purge is invisible only if the purged
root's descendants are withheld; and replicas forward what they hold.

**Where the read reaches a fact.** A level reaches a fact through a *row*:
a binding of all of its matches, each with its positive conditions joined
and only its path conditions kept (`level`), as the read's own rows bind
them. A row is guarded by every negative condition of the level, so a
match is guarded by the conditions of the matches it forms a product with,
not only of those it needs: a project's document beside a revoked
membership is reached through no row (`withhold-product-revoked-membership`),
as a child specification is reached through no row its enclosing level
excludes.

**Where the read reaches what excludes.** A *witness context* binds a match
`x` of a level together with the matches of the level before it that `x`
needs, directly or through others (`needed`), then the level of one of `x`'s
negative conditions (its witnesses), and below that, optionally, a row or a
witness context of the level of one of that condition's own negative
conditions (the witnesses' cancellers), and so on. Its guards are the
negative conditions of the matches `x` needs, at each level it passes
through. So the excluded entity itself, and the witness that excludes it,
are reached: a match's own conditions are not among the guards of its own
witness context. That is jinaga-spec#20's shape: a purge spares the root and
its triggers.

**Excluded.** A context is excluded at a binding where one of its guards
does not `Passes`: the guard has witnesses, and none of them has a fact of
one of the guard's own negative conditions. That is one level deep: a
witness whose canceller is itself cancelled still counts as cancelled
(`withhold-deleted-again`, a known gap: feed filters that nest a negative
inside a negative are a later stage). So exclusion is of the binding, not
of a fact alone: a condition may name another label than the match it is
written on (a freeze that names the group, written on the folder), and then
it excludes the folder together with that group.

**Reached** (`Specification.reached`): every fact a row or a witness context
binds where none of its guards excludes it, every given, and the ancestors
of each. The facts a read reaches only through an excluded entity, its
*details*, are those it binds in no other way.

**Withholding** (`Withholds`): a feed delivers the same facts from a graph
and from any part of it that keeps what the read reaches. So no feed delivers
a detail, nor a fact whose delivery depends on one, and removing details
changes no feed. The requirement is stated on the read's placed form
(`Specification.feedForm`, renamed apart), the form production cuts, so it
does not depend on the match a condition is written on: a document's
condition that names only its folder excludes the folder, written on either
(`withhold-condition-on-the-later-match`). Of the form as written,
`Specification.reached` is not independent of the writing.

A root's purge condition does not guard the root's other conditions here:
an order's hold is reached though the order is cancelled
(`withhold-purge-sibling-condition`). Bringing jinaga-spec#20's purge
definitions in, so that it does, is the next stage (T19).
-/
namespace JinagaSpec

/-- The negative condition `ns` passes at `σ` (`Passes`, decided): it has no
witness, or one of its witnesses has a fact of one of its own negative
conditions. -/
def passes (g : Graph) (σ : Env) (ns : List Match) : Bool :=
  (evalMatches g σ (level ns)).isEmpty ||
    (evalMatches g σ (level ns)).any fun w => (negativesOf ns).any fun ns' => !(evalMatches g w (level ns')).isEmpty

/-- The witness contexts of the level `ms`, after the matches `before` of the
level, each with its guards; with `plain`, also each unit's *plain* context,
which binds the unit and the matches before it that it needs. A witness
context binds a match `m` and the matches before it that `m` needs
(`needed`), then the level of one of `m`'s negative conditions, and goes on,
or not, to a row or a context of the level of one of that condition's own.
Its guards are the negative conditions of the matches `m` needs, and those
of the contexts below. A plain context reaches nothing (`reports` leaves it
out): it is where the witness of a guard is evaluated (`WitnessClosed`). -/
def contextsIn (plain : Bool) (before : List Match) : List Match → List (List Match × List (List Match))
  | [] => []
  | m :: rest =>
    let below : List (List Match × List (List Match)) := (if plain then [([], [])] else []) ++
      (negativesOf [m]).attach.flatMap fun ⟨ns, _⟩ =>
        (level ns, []) :: (negativesOf ns).attach.flatMap fun ⟨ns', _⟩ =>
          ((level ns', negativesOf ns') :: contextsIn plain [] ns').map fun (c, gs) => (level ns ++ c, gs)
    below.map (fun (c, gs) => (level (needed m before ++ [m]) ++ c, negativesOf (needed m before) ++ gs)) ++
      contextsIn plain (before ++ [m]) rest
termination_by ms => sizeOf ms
decreasing_by
  all_goals simp_wf
  · rename_i h1 h2
    exact Nat.lt_trans (sizeOf_negativesOf _ h2) (sizeOf_negativesOf_unit _ h1)
  · omega

/-- The contexts of the level `ms`: its row, the whole level guarded by
every negative condition of it, and its witness contexts (`contextsIn`). -/
def levelContexts (plain : Bool) (ms : List Match) : List (List Match × List (List Match)) :=
  (level ms, negativesOf ms) :: contextsIn plain [] ms

/-- The contexts of the child specifications of `p`, at every depth, inside
the enclosing matches `E`: each context of a child's matches, after the
enclosing level whole, guarded by every negative condition of it. A child's
results are read per row of the enclosing specification, so a child reaches
nothing through a row the enclosing level excludes, whether or not its
matches name that row's labels; the feeds of a child go on from a feed of the
whole enclosing level, filtered or restored (`projectionFeeds`). -/
def childContexts (plain : Bool) (E : List Match) : Projection → List (List Match × List (List Match))
  | p => p.children.attach.flatMap fun ⟨c, _⟩ =>
    (levelContexts plain c.1).map (fun (cx, gs) => (level E ++ cx, negativesOf E ++ gs)) ++ childContexts plain (E ++ c.1) c.2
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- The contexts of a read, its plain ones with `plain`: those of its
matches, and those of its child specifications at every depth. -/
def Specification.contextsBy (plain : Bool) (s : Specification) : List (List Match × List (List Match)) :=
  levelContexts plain s.matchList ++ childContexts plain s.matchList s.projection

/-- Every context of a read, the plain ones included: those its guards'
witnesses are evaluated in. -/
abbrev Specification.contexts : Specification → List (List Match × List (List Match)) := Specification.contextsBy true

/-- The contexts through which a read reaches a fact: its rows and witness
contexts, not the plain ones. -/
abbrev Specification.reports : Specification → List (List Match × List (List Match)) := Specification.contextsBy false

/-- Every given, and every fact a row or a witness context of `s` binds where
each of its guards passes, on `g`. -/
def Specification.reachedBound (s : Specification) (g : Graph) (env : Env) : List FactId :=
  s.given.filterMap (env ·.name) ++ s.reports.flatMap fun (c, gs) =>
    ((evalMatches g env c).filter fun σ => gs.all (passes g σ)).flatMap fun σ => (c.map (·.unknown.name)).filterMap σ

/-- **What the read, as written, reaches through entities it does not
exclude**: every fact a row or a witness context binds where each of its
guards passes, every given, and the ancestors of each, on `g`. Not
independent of the writing: `Withholds` takes it of the placed form. -/
def Specification.reached (s : Specification) (g : Graph) (env : Env) : List FactId :=
  g.ancestorsOf (s.reachedBound g env)

/-- The part of `g` that `keep` keeps. -/
def Graph.part (g : Graph) (keep : FactId → Bool) : Graph := g.filter (keep ·.id)

/-- The feeds withhold the details of every entity the form `t`, as
written, excludes: each delivers, from any part of `g` that keeps what `t`
reaches, what it delivers from `g`. -/
def WithholdsOf (t : Specification) (Fs : List Specification) : Prop :=
  ∀ (g : Graph) (env : Env) (keep : FactId → Bool), (∀ φ ∈ t.reached g env, keep φ = true) →
    ∀ f ∈ Fs, ∀ φ, φ ∈ deliver [f] (g.part keep) env ↔ φ ∈ deliver [f] g env

/-- The form whose contexts state what a read reaches: its placed form,
renamed apart, the form production cuts (`Specification.feeds` of
`Specification.feedForm`, `Rule.feedsBy`). -/
abbrev Specification.withholdForm (s : Specification) : Specification := withDistinctLabels s.feedForm

/-- **The feeds withhold the details of every entity `s` excludes**: each
delivers, from any part of `g` that keeps what the placed form of `s`
reaches, what it delivers from `g`. Stated on the placed form, it does not
depend on the match a condition is written on. -/
abbrev Withholds (s : Specification) (Fs : List Specification) : Prop := WithholdsOf s.withholdForm Fs

/-- `Withholds` at one graph, environment and part, decided: the check the
screens and vectors run. -/
def withholdsOn (Fs : List Specification) (g : Graph) (env : Env) (keep : FactId → Bool) : Bool :=
  let g' := g.part keep
  Fs.all fun f => let a := deliver [f] g' env; let b := deliver [f] g env; a.all b.contains && b.all a.contains


/-! ## A sufficient check

`withholdChecks t Fs` decides a condition under which the feeds `Fs` withhold
the details of every entity the form `t` excludes, on every graph
(`withholds_of_checks`, `Proofs/Withhold.lean`): each context is hygienic,
each guard of a context has a witness context with fewer matches, or as
many and fewer guards, and each feed's labels are backed by rows or witness
contexts, and its filters by contexts, whose guards it holds the states of.
It compares labels, so it decides `Withholds s` of feeds cut from
`s.withholdForm` (`withholds_of_checks`), not of those cut from `s` as
written. -/

/-- The feed `F` holds a state of the negative condition `ns`: it filters by
its level, or has the paths of its level and of the level of one of its own
negative conditions. -/
def guardedBy (F ns : List Match) : Bool :=
  F.any (fun m => m.conditions.any (· == .existential false (level ns))) ||
    (negativesOf ns).any fun ns' => (level ns ++ level ns').all fun m => F.any (·.paths == m)

/-- **The contexts back the feed `F`**: each label of `F` is bound by a row
or a witness context (`reps`) whose matches' paths `F` has, and whose guards
`F` holds the states of; each filter of `F` is a witness context's level,
after a context whose matches' paths `F` has and whose guards `F` holds the
states of. -/
def backedBy (reps ctxs : List (List Match × List (List Match))) (F : List Match) : Bool :=
  let has := fun c : List Match => c.all fun m => F.any (·.paths == m)
  (F.all fun x => reps.any fun p => p.1.any (·.unknown.name == x.unknown.name) && has p.1 && p.2.all (guardedBy F)) &&
    F.all fun m => m.conditions.all fun
      | .existential false L => ctxs.any fun p => has p.1 && p.2.all (guardedBy F) &&
          reps.any fun q => Match.beqList q.1 (p.1 ++ L) && q.2.all fun n => p.2.any (Match.beqList n)
      | _ => true

/-- Each guard of the context `p` has a witness context in `ctxs` (`witnessClosed`). -/
def witnessClosedAt (reps ctxs : List (List Match × List (List Match))) (p : List Match × List (List Match)) : Bool :=
  p.2.all fun ns => ctxs.any fun q =>
    (decide (q.1.length < p.1.length) || decide (q.1.length = p.1.length) && decide (q.2.length < p.2.length)) &&
      q.1.all (fun m => p.1.any (· == m)) && q.2.all (fun n => p.2.any (Match.beqList n)) &&
      reps.any fun r => Match.beqList r.1 (q.1 ++ level ns) && r.2.all fun n => q.2.any (Match.beqList n)

/-- **Each guard of a context has a witness context**: some of the context's
matches with some of its guards, fewer matches or as many and fewer guards,
a context; and the guard's level after them, a witness context (`reps`)
with some of those guards. -/
def witnessClosed (reps ctxs : List (List Match × List (List Match))) : Bool :=
  ctxs.all (witnessClosedAt reps ctxs)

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

/-- **The check that the feeds `Fs` withhold the details of every entity the
form `t` excludes, as written** (`withholds_of_checks`). -/
def withholdChecks (t : Specification) (Fs : List Specification) : Bool :=
  let G0 := t.given.map (·.name)
  t.contexts.all (contextOK G0) && witnessClosed t.reports t.contexts &&
    Fs.all fun f => backedBy t.reports t.contexts f.matchList && feedOK G0 f.matchList

end JinagaSpec
