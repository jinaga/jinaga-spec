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
matches it needs, the host's grants and what they need
(`GrantCtx.closure`), guarded by the grants' own negative conditions. So a
fact is permitted through a witness context only while every grant of its
host exists and none is revoked; a partner that is not a grant never
restricts. A row binds its grants already.

The depth-2 limit: a witness context below a restoration (a negative
condition inside a negative condition, and deeper) is reached as
`Specification.reached` reaches it, with the grant closure of the top-level
host added to its prefix; nothing is stated about grants of the matches of
the restoration's own levels.

**Withholding, as decided** (`WithholdsP`): each feed delivers only
permitted facts, and delivers the same from any part of the graph that keeps
what is permitted and every fact a witness level binds (`witnessed`), so a
purge of what is neither changes no feed.
-/
namespace JinagaSpec

/-- The givens of a form, and each gate with the given it is bound to. -/
structure GrantCtx where
  givens : List Name
  gates : List (Name × Name)

/-- The givens and gates of the top level of `s`. -/
def Specification.grantCtx (s : Specification) : GrantCtx :=
  let gs := s.given.map (·.name)
  { givens := gs
    gates := s.matchList.filterMap fun m => match m.paths.conditions with
      | [.path pc] => if pc.rolesLeft.isEmpty && pc.rolesRight.isEmpty && gs.contains pc.labelRight
          then some (m.unknown.name, pc.labelRight) else none
      | _ => none }

/-- The givens the path conditions of `ms` join, a gate counting as its given. -/
def GrantCtx.reach (k : GrantCtx) (ms : List Match) : List Name :=
  ((level ms).flatMap (·.conditions)).filterMap fun
    | .path pc => if k.givens.contains pc.labelRight then some pc.labelRight else k.gates.lookup pc.labelRight
    | _ => none

/-- The matches of the level `L` written before `m`. -/
def beforeIn (L : List Match) (m : Match) : List Match := L.takeWhile (·.unknown.name != m.unknown.name)

/-- `p` joins a given that `m` and the matches it needs do not reach, and
does not need `m`. -/
def GrantCtx.joinsOther (k : GrantCtx) (L : List Match) (m p : Match) : Bool :=
  let hr := k.reach (needed m (beforeIn L m) ++ [m])
  (k.reach [p]).any (!hr.contains ·) && !(needed p (beforeIn L p)).any (·.unknown.name == m.unknown.name)

/-- **The grants of `m` in its level `L`**: the matches other than `m` and
those it needs that join a given it does not reach; of two that each join a
given the other does not, the one written first is the grant. -/
def GrantCtx.grants (k : GrantCtx) (L : List Match) (m : Match) : List Match :=
  let nd := (needed m (beforeIn L m)).map (·.unknown.name)
  L.filter fun p => p.unknown.name != m.unknown.name && !nd.contains p.unknown.name && k.joinsOther L m p &&
    (!k.joinsOther L p m || (beforeIn L m).any (·.unknown.name == p.unknown.name))

/-- **The grant closure of `m`**: its grants and the matches they need,
without `m` and the matches it needs, in the level's order. -/
def GrantCtx.closure (k : GrantCtx) (L : List Match) (m : Match) : List Match :=
  let nd := (needed m (beforeIn L m)).map (·.unknown.name) ++ [m.unknown.name]
  let names := (k.grants L m).flatMap fun p => (needed p (beforeIn L p) ++ [p]).map (·.unknown.name)
  L.filter fun x => names.contains x.unknown.name && !nd.contains x.unknown.name

/-- A context of what a read permits: its prefix, its witness level (empty
for a row), and its guards. -/
abbrev PContext := List Match × List Match × List (List Match)

/-- The witness contexts of the level `L`, after its matches `before`
(`contextsIn` with the grants): each host's needed matches, the host, and
its grant closure, then the level of one of its negative conditions and,
or not, a context below one of that condition's own; guarded by the
negative conditions of the needed matches and of the closure, and those of
the contexts below. -/
def grantContextsIn (k : GrantCtx) (before : List Match) : List Match → List PContext
  | [] => []
  | m :: rest =>
    let cl := k.closure (before ++ m :: rest) m
    let below : List (List Match × List (List Match)) := (negativesOf [m]).attach.flatMap fun ⟨ns, _⟩ =>
      (level ns, []) :: (negativesOf ns).attach.flatMap fun ⟨ns', _⟩ =>
        ((level ns', negativesOf ns') :: contextsIn false [] ns').map fun (c, gs) => (level ns ++ c, gs)
    below.map (fun (c, gs) => (level (needed m before ++ [m]) ++ level cl, c,
      negativesOf (needed m before) ++ negativesOf cl ++ gs)) ++ grantContextsIn k (before ++ [m]) rest

/-- The contexts of a level: its row, guarded by every negative condition of
it, and its witness contexts with grants. -/
def grantLevelContexts (k : GrantCtx) (ms : List Match) : List PContext :=
  (level ms, [], negativesOf ms) :: grantContextsIn k [] ms

/-- The contexts of the child specifications of `p`, at every depth, inside
the enclosing matches `E` (`childContexts` with the grants). -/
def childGrantContexts (k : GrantCtx) (E : List Match) : Projection → List PContext
  | p => p.children.attach.flatMap fun ⟨c, _⟩ =>
    (grantLevelContexts k c.1).map (fun (pre, w, gs) => (level E ++ pre, w, negativesOf E ++ gs)) ++
      childGrantContexts k (E ++ c.1) c.2
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- Every context of what `s` permits. -/
def Specification.permittedContexts (s : Specification) : List PContext :=
  grantLevelContexts s.grantCtx s.matchList ++ childGrantContexts s.grantCtx s.matchList s.projection

/-- **What the read permits**: every given, every fact a context binds where
each of its guards passes, and the ancestors of each, on `g`. -/
def Specification.permitted (s : Specification) (g : Graph) (env : Env) : List FactId :=
  g.ancestorsOf (s.given.filterMap (env ·.name) ++ s.permittedContexts.flatMap fun (pre, w, gs) =>
    ((evalMatches g env (pre ++ w)).filter fun σ => gs.all (passes g σ)).flatMap fun σ =>
      ((pre ++ w).map (·.unknown.name)).filterMap σ)

/-- Every fact a witness level of a context binds, its guards ignored: what a
purge must spare for a negative condition to stay decided. -/
def Specification.witnessed (s : Specification) (g : Graph) (env : Env) : List FactId :=
  s.permittedContexts.flatMap fun (pre, w, _) =>
    (evalMatches g env (pre ++ w)).flatMap fun σ => (w.map (·.unknown.name)).filterMap σ

/-- **The feeds withhold what the form `t` does not permit** (priority 2, as
the user decided it): each delivers only permitted facts, and delivers from
any part of `g` that keeps what is permitted and what witness levels bind
what it delivers from `g`. -/
def WithholdsP (t : Specification) (Fs : List Specification) : Prop :=
  ∀ (g : Graph) (env : Env), (∀ φ ∈ deliver Fs g env, φ ∈ t.permitted g env) ∧
    ∀ keep : FactId → Bool, (∀ φ ∈ t.permitted g env, keep φ = true) → (∀ φ ∈ t.witnessed g env, keep φ = true) →
      ∀ f ∈ Fs, ∀ φ, φ ∈ deliver [f] (g.part keep) env ↔ φ ∈ deliver [f] g env

/-- `WithholdsP` at one graph, environment and part, decided: the check the
screens and vectors run. -/
def withholdsPOn (t : Specification) (Fs : List Specification) (g : Graph) (env : Env) (keep : FactId → Bool) : Bool :=
  let r := t.permitted g env
  let w := t.witnessed g env
  (deliver Fs g env).all r.contains && withholdsOn Fs g env (fun φ => keep φ || r.contains φ || w.contains φ)

end JinagaSpec
