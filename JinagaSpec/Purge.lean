import JinagaSpec.GrantFeeds
import JinagaSpec.Chain

/-!
# Purge conditions in feeds (jinaga-spec#20, jinaga-spec#165 T19)

A *purge condition* (jinaga-spec#20) is a specification with one given and
no existential condition: once it has a result for a fact of its given's
type, the *root*, the root's descendants may be purged, all but the facts
the condition binds, its *triggers*, and their ancestors (`Graph.purge`).
A read that keeps a root it may still read carries the purge condition as a
negative condition on the root's label: the condition, written on it, is
one of the root's purge conditions (`Condition.isPurgeOn`, compared as
jinaga.js compares them: the same matches, position by position, the given
named by the root's label).

**The guard** (`docs/status.md`, decided on T18). A root's purge condition
guards the root's other conditions: the excluding feed of each of them holds
the purge condition's state, so an order's hold is sent only for an order
that is not cancelled, and the purge condition's own excluding feed is never
guarded, so its trigger is always sent. The guard runs one way because
guarding both ways leaves neither witness sent once both exist, which breaks
convergence (`check-feeds purge`). A cut takes the purge conditions by their
labels (`GrantCtx.purges`, `Specification.purgeCtx`) and walks each match's
purge conditions before its other conditions (`Specification.purgeOrdered`),
so that their states are there to hold (`guardTrips`). With no purge
conditions, nothing changes: `Specification.feedsUnder [] s` is `s.feeds`.

**What the read alone cannot decide.** The purge statement
(`purge_withheld`) needs `purgeSpares`, a hypothesis on the graph: the purge
of a root spares every fact the read permits. A purge removes every strict
descendant of the root, by any role, and a `Graph` constrains no role's
type or arity. So on some graph a fact the read permits descends from a
cancelled root it never reads: an order that also points at a cancelled
order (`purge-untyped-descendant`), or a hold whose role names a live order
and a cancelled one (`purge-two-valued-role`). No check of the read's text
rules these out; a check needs the model's roles as input, or a hypothesis
on the graph (`docs/findings.md`, T19).

Purge conditions are model-wide, like distribution rules: jinaga.js keeps
them in its rule set (`RuleSet.purgeConditions`), and `buildFeeds` does not
read them.
-/
namespace JinagaSpec

/-- A purge condition: a specification whose given is the root (jinaga-spec#20). -/
abbrev PurgeCondition := Specification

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

/-- The condition, written on the match whose unknown is `u`, is one of the
purge conditions `pcs`: a negative condition that is an instance of one. -/
def Condition.isPurgeOn (pcs : List PurgeCondition) (u : Label) : Condition → Bool
  | .existential false ns => pcs.any (·.isInstance u ns)
  | _ => false

/-- The labels of the purge conditions written on the matches of `s`, at
every depth, its child specifications' included: each the first match of
its level (`purgeTag`). In a form renamed apart, each names one condition. -/
def Specification.purgeTags (pcs : List PurgeCondition) (s : Specification) : List Name :=
  (deepMatches (s.matchList ++ (s.projection.paths.map (·.1)).flatten)).flatMap fun x =>
    (x.negatives.filter fun ns => (Condition.existential false ns).isPurgeOn pcs x.unknown).map purgeTag

/-- The grant context of `s` under the purge conditions `pcs`: cut G with
each purge condition guarding its root's other conditions. -/
def Specification.purgeCtx (pcs : List PurgeCondition) (s : Specification) : GrantCtx :=
  { s.grantCtx with purges := s.purgeTags pcs }

/-! ## Each match's purge conditions first -/

/-- **The specification with each match's purge conditions written first**,
so that a cut has their states to hold for the match's other conditions
(`guardTrips`). It reads what `s` reads (`purgeOrdered_reads`). -/
def Specification.purgeOrdered (pcs : List PurgeCondition) (s : Specification) : Specification :=
  s.lastBy fun u c => !c.isPurgeOn pcs u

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
