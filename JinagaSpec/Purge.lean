import JinagaSpec.GrantFeeds

/-!
# Purge conditions in feeds (jinaga-spec#20, jinaga-spec#165 T19)

A *purge condition* (jinaga-spec#20) is a specification with one given and
no existential condition: once it has a result for a fact of its given's
type, the *root*, the root's descendants may be purged, all but the facts
the condition binds, its *triggers*, and their ancestors (`Graph.purge`).
A read that keeps a root it may still read carries the purge condition as a
negative condition on the root's label: the label is *guarded*
(`Match.isGuarded`), and the condition, written on it, is one of the root's
purge conditions (`Match.purgeNegatives`, compared as jinaga.js compares
them: the same matches, position by position, the given named by the root's
label).

**The guard** (the maintainer's decision on T18, `docs/status.md`). A root's
purge condition guards the root's other conditions: the excluding feed of
each of them holds the purge condition's state, so an order's hold is sent
only for an order that is not cancelled, and the purge condition's own
excluding feed is never guarded, so its trigger is always sent. A cut takes
the purge conditions by their labels (`GrantCtx.purges`,
`Specification.purgeCtx`) and walks each match's purge conditions before its
other conditions (`Specification.purgeOrdered`), so that their states are
there to hold (`guardTrips`). With no purge conditions, nothing changes:
`Specification.feedsUnder [] s` is `s.feeds`.

Purge conditions are model-wide, like distribution rules: jinaga.js keeps
them in its rule set (`RuleSet.purgeConditions`), and `buildFeeds` does not
read them.
-/
namespace JinagaSpec

/-- A purge condition: a specification whose given is the root (jinaga-spec#20). -/
abbrev PurgeCondition := Specification

/-- **A purge condition is well formed** (jinaga-spec#20): one given, and no
existential condition, so that its triggers stay triggers and a purge is
never reversed. -/
def isPurgeCondition (pc : PurgeCondition) : Bool :=
  pc.given.length == 1 && pc.matchList.all (·.conditions.all (·.isPath))

/-- The negative condition of level `ns`, written on the match whose unknown
is `u`, is the purge condition `pc`: `pc`'s given is of `u`'s type, and its
matches are `ns`'s, position by position, with `pc`'s given named `u` and
each of its unknowns named as `ns` names it. -/
def PurgeCondition.isInstance (pc : PurgeCondition) (u : Label) (ns : List Match) : Bool :=
  match pc.given with
  | [g] =>
    let σ : Name → Name := fun x => if x == g.name then u.name else
      ((pc.matchList.zip ns).find? (·.1.unknown.name == x)).elim x (·.2.unknown.name)
    g.type == u.type && ns.length == pc.matchList.length && Match.beqList (relabelMatches σ pc.matchList) ns
  | _ => false

/-- **The purge conditions written on a match**: its negative conditions that
are one of `pcs`. -/
def Match.purgeNegatives (pcs : List PurgeCondition) (x : Match) : List (List Match) :=
  x.negatives.filter fun ns => pcs.any (·.isInstance x.unknown ns)

/-- **A guarded label** (jinaga-spec#20): its match carries every purge
condition on its type as a negative condition. -/
def Match.isGuarded (pcs : List PurgeCondition) (x : Match) : Bool :=
  (pcs.filter fun pc => pc.given.any (·.type == x.unknown.type)).all fun pc => x.negatives.any (pc.isInstance x.unknown)

/-- The labels of the purge conditions written on the matches of `s`, at
every depth, its child specifications' included: each the first match of
its level (`purgeTag`). In a form renamed apart, each names one condition. -/
def Specification.purgeTags (pcs : List PurgeCondition) (s : Specification) : List Name :=
  (deepMatches (s.matchList ++ (s.projection.paths.map (·.1)).flatten)).flatMap fun x =>
    (x.purgeNegatives pcs).map purgeTag

/-- The grant context of `s` under the purge conditions `pcs`: cut G with
each purge condition guarding its root's other conditions. -/
def Specification.purgeCtx (pcs : List PurgeCondition) (s : Specification) : GrantCtx :=
  { s.grantCtx with purges := s.purgeTags pcs }

/-! ## Each match's purge conditions first -/

/-- The condition, written on the match whose unknown is `u`, is one of the
purge conditions `pcs`. -/
def Condition.isPurgeOn (pcs : List PurgeCondition) (u : Label) : Condition → Bool
  | .existential false ns => pcs.any (·.isInstance u ns)
  | _ => false

mutual
  /-- Each match with its purge conditions first, at every depth. -/
  def purgeFirstMatches (pcs : List PurgeCondition) : List Match → List Match
    | [] => []
    | .mk u cs :: ms =>
      .mk u ((purgeFirstConditions pcs cs).filter (·.isPurgeOn pcs u) ++
        (purgeFirstConditions pcs cs).filter (!·.isPurgeOn pcs u)) :: purgeFirstMatches pcs ms

  def purgeFirstConditions (pcs : List PurgeCondition) : List Condition → List Condition
    | [] => []
    | .path pc :: cs => .path pc :: purgeFirstConditions pcs cs
    | .existential e ms :: cs => .existential e (purgeFirstMatches pcs ms) :: purgeFirstConditions pcs cs
end

mutual
  def purgeFirstProjection (pcs : List PurgeCondition) : Projection → Projection
    | .fact l => .fact l
    | .composite cs => .composite (purgeFirstComponents pcs cs)

  def purgeFirstComponents (pcs : List PurgeCondition) : List Component → List Component
    | [] => []
    | .specification n ms p :: cs => .specification n (purgeFirstMatches pcs ms) (purgeFirstProjection pcs p) :: purgeFirstComponents pcs cs
    | c :: cs => c :: purgeFirstComponents pcs cs
end

/-- **The specification with each match's purge conditions written first**,
so that a cut has their states to hold for the match's other conditions
(`guardTrips`). It reads what `s` reads (`purgeOrdered_reads`). -/
def Specification.purgeOrdered (pcs : List PurgeCondition) (s : Specification) : Specification :=
  { s with matchList := purgeFirstMatches pcs s.matchList, projection := purgeFirstProjection pcs s.projection }

/-- The form cut under the purge conditions `pcs`: each match's purge
conditions first, renamed apart. -/
def Specification.purgeForm (pcs : List PurgeCondition) (s : Specification) : Specification :=
  withDistinctLabels (s.purgeOrdered pcs)

/-- **Cut G under the purge conditions `pcs`** (T19): renamed apart, each
match's purge conditions first, each guarding the other conditions on its
match. -/
def Specification.feedsUnder (pcs : List PurgeCondition) (s : Specification) : List Specification :=
  buildFeedsBy (.grant ((s.purgeForm pcs).purgeCtx pcs)) (s.purgeForm pcs)

/-! ## Triggers and the purge -/

/-- **The triggers of the root `r`** (jinaga-spec#20): every fact a result
of a purge condition on `r`'s type binds, its given bound to `r`. -/
def Graph.triggers (g : Graph) (pcs : List PurgeCondition) (r : FactId) : List FactId :=
  match g.factOf r with
  | none => []
  | some f => pcs.flatMap fun pc => match pc.given with
    | [l] => if l.type == f.type then
        (evalMatches g (fun x => if x == l.name then some r else none) pc.matchList).flatMap fun e =>
          pc.matchList.filterMap (e ·.unknown.name)
      else []
    | _ => []

/-- The purge of `r` keeps the fact `id`: it is not a strict descendant of
`r`, or it is a trigger or an ancestor of one. -/
def Graph.purgeKeeps (g : Graph) (pcs : List PurgeCondition) (r id : FactId) : Bool :=
  id == r || !(g.ancestorsOf [id]).contains r || (g.ancestorsOf (g.triggers pcs r)).contains id

/-- **The purge of `r`** (jinaga-spec#20): the graph without the strict
descendants of `r`, but every trigger and its ancestors. -/
def Graph.purge (g : Graph) (pcs : List PurgeCondition) (r : FactId) : Graph := g.part (g.purgeKeeps pcs r)

/-- **The purge of `r` spares what the form `t` permits** under the purge
conditions `pg` names, on `g`: the hypothesis of the purge theorem
(`purge_withheld`), decided (`purgeSpares_iff`). It is the read's part of
jinaga-spec#20: a read that keeps each root it reads guarded permits no fact
the purge removes. -/
def purgeSpares (t : Specification) (pg : List Name) (pcs : List PurgeCondition) (g : Graph) (env : Env) (r : FactId) : Bool :=
  (t.permitted g env pg).all (g.purgeKeeps pcs r)

end JinagaSpec
