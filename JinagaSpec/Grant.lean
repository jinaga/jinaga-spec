import JinagaSpec.Withhold

/-!
# Grants, and what a read permits (jinaga-spec#165, T18)

The user's decision (`docs/status.md`): a client receives what convergence
needs (priority 1), never details of an entity it is not permitted to see
(priority 2), no purged fact (priority 3, T19), and otherwise as little as
1–3 allow (priority 4). `WithholdsOf` (`Withhold.lean`) states a weaker
form of 2; this file states 2 as the user decided it.

**A grant.** A partner of a condition's host — another match of the level,
which the host does not need — is a *grant* of the host when it joins a
given that the host and the matches it needs do not reach, and does not
need the host (`GrantCtx.joinsOther`). A gate, a match bound to a given
(`x: T [x = g]`, placement's form of a condition on a given), counts as its
given. The membership that joins the user is a grant of the document; a tag
or a comment that joins only the document is not. When two matches each
join a given the other does not — a pure product — the one written first is
the grant of the other (`GrantCtx.grants`): for a developer, *when two
matches each join a given the other doesn't, the one written first is the
grant*. This is the one place the relation reads the written order.

**Permitted** (`Specification.permitted`). What `Specification.reached`
reaches, except that a witness context binds, besides the host and the
matches it needs, the host's grants, wherever they are written, and,
transitively, what each of those needs and its grants (`GrantCtx.hostNeeds`,
the user's decision of 2026-12-12, jinaga-spec#165 T18b), guarded by their
own negative conditions. It reads neither the cut nor, beyond which of two
grants is the grant (below), the written order. *A grant travels with what it grants*,
applied down the chain: a comment's hiding is permitted only with a live
membership of the document the comment is on. So a fact is permitted
through a witness context only while every grant on that chain exists and
none is revoked; a partner that is not a grant never restricts. A row binds
its grants already.

The depth-2 limit: a witness context below a restoration (a negative
condition inside a negative condition, and deeper) is reached as
`Specification.reached` reaches it, with what the top-level host permits with
it added to its prefix; nothing is stated about grants of the matches of
the restoration's own levels.

**Withholding, as decided** (`WithholdsP`): each feed delivers only
permitted facts, and delivers the same from any part of the graph that keeps
what is permitted, so a purge of what is not permitted changes no feed. (T18
also kept every fact a witness level binds, `witnessed`; T19 dropped that
hypothesis, which the proof never read, and the definition with it.)
-/
namespace JinagaSpec

/-- A context of what a read permits: its prefix, its witness level (empty
for a row), and its guards. -/
abbrev PContext := List Match × List Match × List (List Match)

/-- **What the host `m` permits with it** in its level `L` (jinaga-spec#165
T18b, the user's decision of 2026-12-12): the matches it needs, its grants
(`GrantCtx.grants`, read from the whole level, wherever they are written),
and, transitively, what each of those needs and its grants. *A grant
travels with what it grants*, and with what that grants. Each step adds a
match of `L` or ends, so `L.length` steps reach the closure. It reads no
cut: what cut G holds is checked against it (`withholdPChecks`), not built
into it. -/
def GrantCtx.hostNeeds (k : GrantCtx) (L : List Match) (m : Match) : List Match :=
  let step := fun (ns : List Name) =>
    ns ++ ((L.filter fun x => x.unknown.name == m.unknown.name || ns.contains x.unknown.name).flatMap fun x =>
      needed x (beforeIn L x) ++ k.grants L x).map (·.unknown.name)
  let ns := Nat.repeat step L.length []
  L.filter fun x => x.unknown.name != m.unknown.name && ns.contains x.unknown.name

/-- **The purge conditions guarding the condition `ns`** of the unit `m`
(jinaga-spec#165 T19): those written on the match `ns` is written on, unless
`ns` is one itself. A context of `ns` is permitted only where each passes,
as `guardTrips` cuts it. -/
def GrantCtx.purgeGuards (k : GrantCtx) (m : Match) (ns : List Match) : List (List Match) :=
  if isPurgeLevel k.purges ns then [] else
    ((flatten [m]).filter (·.negatives.contains ns)).flatMap (·.negatives.filter (isPurgeLevel k.purges))

/-- The witness contexts of the level `L`, after its matches `before`
(`contextsIn` with the grants): the host and what it permits with it
(`GrantCtx.hostNeeds`), in the level's order, then the level of one of its
negative conditions and, or not, a context below one of that condition's
own; guarded by the negative conditions of what the host permits with it,
and those of the contexts below. With `plain`, also each *plain* context,
`contextsIn`'s with what the host permits added to its prefix: where the
witness of a guard is evaluated (`withholdPChecks`), not what is permitted;
and the host guarded by the purge conditions of a condition
(`GrantCtx.purgeGuards`), where a guarded condition's witness is. -/
def grantContextsIn (plain : Bool) (k : GrantCtx) (before : List Match) : List Match → List PContext
  | [] => []
  | m :: rest =>
    let nd := k.hostNeeds (before ++ m :: rest) m
    let pre := (before ++ m :: rest).filter fun x => x.unknown.name == m.unknown.name || nd.any (·.unknown.name == x.unknown.name)
    let below : List (List Match × List (List Match)) :=
      (if plain then ([], []) :: (negativesOf [m]).filterMap fun ns =>
        if k.purgeGuards m ns = [] then none else some ([], k.purgeGuards m ns) else []) ++
      (negativesOf [m]).attach.flatMap fun ⟨ns, _⟩ =>
        ((level ns, []) :: (negativesOf ns).attach.flatMap fun ⟨ns', _⟩ =>
          ((level ns', negativesOf ns') :: contextsIn plain [] ns').map fun (c, gs) => (level ns ++ c, gs)).map
            fun (c, gs) => (c, k.purgeGuards m ns ++ gs)
    below.map (fun (c, gs) => (level pre, c, negativesOf nd ++ gs)) ++ grantContextsIn plain k (before ++ [m]) rest

/-- The contexts of a level: its row, guarded by every negative condition of
it, and its witness contexts with grants, its plain ones with `plain`. -/
def grantLevelContexts (plain : Bool) (k : GrantCtx) (ms : List Match) : List PContext :=
  (level ms, [], negativesOf ms) :: grantContextsIn plain k [] ms

/-- The contexts of the child specifications of `p`, at every depth, inside
the enclosing matches `E` (`childContexts` with the grants). -/
def childGrantContexts (plain : Bool) (k : GrantCtx) (E : List Match) : Projection → List PContext
  | p => p.children.attach.flatMap fun ⟨c, _⟩ =>
    (grantLevelContexts plain k c.1).map (fun (pre, w, gs) => (level E ++ pre, w, negativesOf E ++ gs)) ++
      childGrantContexts plain k (E ++ c.1) c.2
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- The contexts of what `s` permits, its plain ones with `plain`, under the
purge conditions `pg` names (`GrantCtx.purges`). -/
def Specification.permittedContextsBy (plain : Bool) (s : Specification) (pg : List Name := []) : List PContext :=
  let k := { s.grantCtx with purges := pg }
  grantLevelContexts plain k s.matchList ++ childGrantContexts plain k s.matchList s.projection

/-- Every context of what `s` permits. -/
abbrev Specification.permittedContexts (s : Specification) (pg : List Name := []) : List PContext :=
  s.permittedContextsBy false pg

/-- **What the read permits**: every given, every fact a context binds where
each of its guards passes, and the ancestors of each, on `g`. -/
def Specification.permitted (s : Specification) (g : Graph) (env : Env) (pg : List Name := []) : List FactId :=
  g.ancestorsOf (s.given.filterMap (env ·.name) ++ (s.permittedContexts pg).flatMap fun (pre, w, gs) =>
    ((evalMatches g env (pre ++ w)).filter fun σ => gs.all (passes g σ)).flatMap fun σ =>
      ((pre ++ w).map (·.unknown.name)).filterMap σ)

/-- **The feeds withhold what the form `t` does not permit** (priority 2, as
the user decided it), under the purge conditions `pg` names: each delivers
only permitted facts, and delivers from any part of `g` that keeps what is
permitted what it delivers from `g`. -/
def WithholdsP (t : Specification) (Fs : List Specification) (pg : List Name := []) : Prop :=
  ∀ (g : Graph) (env : Env), (∀ φ ∈ deliver Fs g env, φ ∈ t.permitted g env pg) ∧
    ∀ keep : FactId → Bool, (∀ φ ∈ t.permitted g env pg, keep φ = true) →
      ∀ f ∈ Fs, ∀ φ, φ ∈ deliver [f] (g.part keep) env ↔ φ ∈ deliver [f] g env

/-- `WithholdsP` at one graph, environment and part, decided: the check the
screens and vectors run. -/
def withholdsPOn (t : Specification) (Fs : List Specification) (g : Graph) (env : Env) (keep : FactId → Bool)
    (pg : List Name := []) : Bool :=
  let r := t.permitted g env pg
  (deliver Fs g env).all r.contains && withholdsOn Fs g env (fun φ => keep φ || r.contains φ)

/-! ## A sufficient check of what a read permits

`withholdPChecks t Fs` decides a condition under which the feeds `Fs`
withhold what `t` does not permit (`withholdsP_of_checks`,
`Proofs/Grant.lean`). It is `withholdChecks` with what a read permits in
place of what it reaches: each context of what `t` permits, its prefix and
witness level as one, backs the feeds' labels and filters. -/

/-- Each context of what `t` permits, its prefix and witness level as one
list of matches, with its guards. -/
def Specification.permittedReps (t : Specification) (pg : List Name := []) : List (List Match × List (List Match)) :=
  (t.permittedContexts pg).map fun (pre, w, gs) => (pre ++ w, gs)

/-- The contexts in which a guard's witness may be evaluated: each context
of what `t` permits, its plain ones included (`permittedContextsBy`), its
prefix and witness level as one. -/
def Specification.permittedCtxs (t : Specification) (pg : List Name := []) : List (List Match × List (List Match)) :=
  (t.permittedContextsBy true pg).map fun (pre, w, gs) => (pre ++ w, gs)

/-- The contexts of `ctxs` that keep a witness context in `ctxs` for each
guard, `n` times over: after as many rounds as there are contexts, those left
are witness-closed among themselves. -/
def closedPart (reps : List (List Match × List (List Match))) :
    Nat → List (List Match × List (List Match)) → List (List Match × List (List Match))
  | 0, ctxs => ctxs
  | n + 1, ctxs => closedPart reps n (ctxs.filter (witnessClosedAt reps ctxs))

/-- **The check that the feeds `Fs` withhold what the form `t` does not
permit** (`withholdsP_of_checks`): `withholdChecks` with the contexts of
what `t` permits, its witness contexts the hygienic contexts of
`permittedCtxs` that are witness-closed among themselves (`closedPart`). -/
def withholdPChecks (t : Specification) (Fs : List Specification) (pg : List Name := []) : Bool :=
  let G0 := t.given.map (·.name)
  let reps := t.permittedReps pg
  let cand := (t.permittedCtxs pg).filter (contextOK G0)
  let ctxs := closedPart reps cand.length cand
  reps.all (contextOK G0) && ctxs.all (contextOK G0) && witnessClosed reps ctxs &&
    Fs.all fun f => backedBy reps ctxs f.matchList && feedOK G0 f.matchList

end JinagaSpec
