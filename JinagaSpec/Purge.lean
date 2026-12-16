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
  s.allMatches.flatMap fun x =>
    (x.negatives.filter fun ns => (Condition.existential false ns).isPurgeOn pcs x.unknown).map purgeTag

/-- The grant context of `s` under the purge conditions `pcs`: cut G with
each purge condition guarding its root's other conditions. -/
def Specification.purgeCtx (pcs : List PurgeCondition) (s : Specification) : GrantCtx :=
  { s.grantCtx with purges := s.purgeTags pcs }

/-! ## Each match's purge conditions first -/

/-- **The specification with each match's purge conditions written first**,
so that a cut has their states to hold for the match's other conditions
(`guardTrips`). It reads what `s` reads (`lastBy_reads`). -/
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
(`purge_withheld`), decided (`purgeSpares_iff`). No check on the read's text
implies it (`purge-untyped-descendant`, `purge-two-valued-role`). -/
def purgeSpares (t : Specification) (pg : List Name) (pcs : List PurgeCondition) (g : Graph) (env : Env) (r : FactId) : Bool :=
  (t.permitted g env pg).all (g.purgeKeeps pcs r)

/-! ## Purge on save, and guarded reads (jinaga-spec#165 T19b)

**Purge on save.** A store decides each root's purge on what it holds
whenever it saves: it adds the batch's new facts, then applies the purge of
every root it holds a trigger of (`Graph.purgeRoots`), so a fact that
arrives below a root whose trigger it holds is dropped as it is saved
(`savePurged`). Every replica does this, the replicator included.

**Guarded reads.** No store keeps a record of what it purged, and the
replicator knows only its rules and the purge conditions: no fact types,
roles or arity. So a replica learns that a root was purged only by
receiving one of its triggers, and the feeds send a trigger only where a
read carries the root's purge condition: on a guarded match, the purge
condition's own excluding feed, which is never guarded (`guardTrips`). A
*guarded read* (`Specification.isGuardedRead`) reaches every root through
such a match: its givens are of no root's type; every match of a root's
type, in the read or a child specification, carries each purge condition
on its type as a negative condition; no condition but a purge condition
holds a path condition through a root's type (jinaga.js's
`hasIntermediateType`); and a match of a root's type written inside a
condition is admitted only where the enclosing match's conditions cannot
hold back its guard's excluding feed: they hold no negative condition but
purge conditions and conditions that themselves hold a root
(`unitConditionsOk`). The screened failure is a clerk's suspension beside
the order's condition, holding back the excluding feed that carries the
order's cancellation. An application reaches a root through a guarded
read, then reads below it with a *secondary* read given the root.

What a guarded read buys is screened, not proved (`check-feeds purge`,
`docs/tiers.md`, T19b): where no trigger is itself a root (`isUnchained`),
its feeds deliver every trigger of each root they deliver, on every
graph; and a replica that reads it, and secondary reads given the roots
it returned, reads what the replicator reads once both
purge on save, where the purge spares what each read permits
(`purgeSpares`). That the replicator's store does not depend on the order
facts arrive in needs purge conditions of #20's shape (`isShaped`) and a
graph where no purge removes the trigger of a root it keeps
(`Graph.sparesTriggers`); both are hypotheses of convergence too. Purge
conditions are also checked to be topped (`isTopped`), but the only
evidence for it is a history that breaks `sparesTriggers` as well, so
whether it is needed is open. -/

/-- **A purge condition of #20's shape**: one given, and no existential
condition (a negative one makes a trigger disappear as facts arrive; a
positive one can reach a fact the purge removes). A `Specification` has no
conditions on its givens; the port also refuses those
(`ports/typescript/purge.ts`). -/
def PurgeCondition.isShaped (pc : PurgeCondition) : Bool :=
  pc.given.length == 1 && pc.matchList.all fun m => m.conditions.all (·.isPath)

/-- The shape `isShaped` decides (`isShaped_iff`). -/
def PurgeCondition.Shaped (pc : PurgeCondition) : Prop :=
  pc.given.length = 1 ∧ ∀ m ∈ pc.matchList, ∀ c ∈ m.conditions, c.isPath = true

/-- Some match of `ms` walks up to `x`: it has a path condition
`m->roles = x`, with at least one role and none on `x`'s side, so `x`'s
fact is an ancestor of the match's. -/
def namesUp (ms : List Match) (x : Name) : Bool :=
  ms.any fun m => m.conditions.any fun
    | .path p => p.labelRight == x && !p.rolesLeft.isEmpty && p.rolesRight.isEmpty
    | .existential .. => false

/-- What `namesUp` decides (`namesUp_iff`). -/
def NamesUp (ms : List Match) (x : Name) : Prop :=
  ∃ m ∈ ms, ∃ p, .path p ∈ m.conditions ∧ p.labelRight = x ∧ p.rolesLeft ≠ [] ∧ p.rolesRight = []

/-- Each match but the last is walked up to from a match after it. -/
def toppedFrom : List Match → Bool
  | [] | [_] => true
  | m :: rest => namesUp rest m.unknown.name && toppedFrom rest

/-- **Every result of the purge condition lies below one of its facts**: it
has a match, its given is walked up to from one, and each match but the
last from a match after it, so the given and every unknown are the last
unknown's fact or ancestors of it. A batch that brings a result's last
fact brings the whole result with it (batches carry their predecessors),
so a store finds the result whatever order the facts arrive in. A purge
condition whose two matches join only through its given is not topped.
The only history where that matters also breaks `Graph.sparesTriggers`, so
whether purge on save needs `isTopped` is open. -/
def PurgeCondition.isTopped (pc : PurgeCondition) : Bool :=
  !pc.matchList.isEmpty && pc.given.all (namesUp pc.matchList ·.name) && toppedFrom pc.matchList

/-- What `isTopped` decides (`isTopped_iff`). -/
def PurgeCondition.Topped (pc : PurgeCondition) : Prop :=
  pc.matchList ≠ [] ∧ (∀ l ∈ pc.given, NamesUp pc.matchList l.name) ∧
    ∀ pre m post, pc.matchList = pre ++ m :: post → post ≠ [] → NamesUp post m.unknown.name

/-- `t` is a root's type: the type of a purge condition's given. -/
def isRootType (pcs : List PurgeCondition) (t : Name) : Bool := pcs.any (·.given.any (·.type == t))

/-- What `isRootType` decides. -/
def RootType (pcs : List PurgeCondition) (t : Name) : Prop := ∃ pc ∈ pcs, ∃ l ∈ pc.given, l.type = t

/-- The roles of a path condition that name a type it passes through, not
the type at either end: on a side with no roles across, all its roles but
the last; on a side that meets the other, all its roles (jinaga.js's
`hasIntermediateType`, `src/purge/purgeCompliance.ts`). -/
def PathCondition.innerRoles (p : PathCondition) : List Role :=
  (if p.rolesRight.isEmpty then p.rolesLeft.dropLast else p.rolesLeft) ++
    (if p.rolesLeft.isEmpty then p.rolesRight.dropLast else p.rolesRight)

/-- The path conditions of a condition: itself, or every path condition of
the matches it holds at any depth. -/
def Condition.paths : Condition → List PathCondition
  | .path p => [p]
  | .existential _ ms => (deepMatches ms).flatMap fun x => x.conditions.filterMap fun
    | .path p => some p
    | .existential .. => none

/-- Some path condition of `c` passes through a root's type. -/
def Condition.passesRoot (pcs : List PurgeCondition) (c : Condition) : Bool :=
  c.paths.any fun p => p.innerRoles.any (isRootType pcs ·.predecessorType)

/-- The match carries each purge condition on its type as a negative
condition on it (none, unless it is of a root's type). -/
def Match.carriesPurge (pcs : List PurgeCondition) (m : Match) : Bool :=
  pcs.all fun pc => !pc.given.any (·.type == m.unknown.type) || m.negatives.any (pc.isInstance m.unknown)

/-- The match is guarded with nothing of a root's type below it: it carries
its purge conditions, and no condition on it, but a purge condition, holds
a match of a root's type at any depth or a path condition through a root's
type. -/
def Match.isGuardedFlat (pcs : List PurgeCondition) (m : Match) : Bool :=
  m.carriesPurge pcs && m.conditions.all fun c => c.isPurgeOn pcs m.unknown ||
    (!(deepConditions [c]).any (isRootType pcs ·.unknown.type) && !c.passesRoot pcs)

/-- Some match of `ms`, at any depth, is of a root's type. -/
def holdsRoot (pcs : List PurgeCondition) (ms : List Match) : Bool := (deepMatches ms).any (isRootType pcs ·.unknown.type)

mutual
/-- The matches inside a condition of a unit that holds a root: a match of a
root's type guarded with nothing of a root's type below it; any other with
no negative condition but one that holds a root. -/
def unitMatchesOk (pcs : List PurgeCondition) : List Match → Bool
  | [] => true
  | .mk u cs :: ms =>
    (if isRootType pcs u.type then (Match.mk u cs).isGuardedFlat pcs else unitConditionsOk pcs u cs) && unitMatchesOk pcs ms

/-- The conditions on the match whose unknown is `u`, in a unit that holds a
root: each a purge condition, a path condition, a positive condition whose
matches pass `unitMatchesOk`, or a negative one that holds a root and
whose matches pass it. -/
def unitConditionsOk (pcs : List PurgeCondition) (u : Label) : List Condition → Bool
  | [] => true
  | c :: cs => (c.isPurgeOn pcs u || match c with
      | .path _ => true
      | .existential true ms => unitMatchesOk pcs ms
      | .existential false ms => holdsRoot pcs ms && unitMatchesOk pcs ms) && unitConditionsOk pcs u cs
end

/-- The match is guarded under the purge conditions `pcs`. It carries each
purge condition on its type, and no condition on it, but a purge
condition, holds a path condition through a root's type. A match of a
root's type written inside a condition is reached through the level of the
match the condition is on, so every excluding feed of a negative condition
in that level sends it, while the nested root's own guard feed is cut with
those negative conditions holding it back
(`purge-guard-root-in-positive-condition`). So either no condition holds a
match of a root's type at any depth (clause (b)), or the conditions hold
no negative condition but purge conditions, conditions that hold a root,
and what is written on a nested root (`unitConditionsOk`). -/
def Match.isGuardedBy (pcs : List PurgeCondition) (m : Match) : Bool :=
  m.carriesPurge pcs && m.conditions.all (fun c => c.isPurgeOn pcs m.unknown || !c.passesRoot pcs) &&
    (m.conditions.all (fun c => c.isPurgeOn pcs m.unknown || !(deepConditions [c]).any (isRootType pcs ·.unknown.type)) ||
      unitConditionsOk pcs m.unknown m.conditions)

/-- **No trigger is a root**: no match of a purge condition is of a root's
type. Where one is, a trigger has triggers of its own, which no feed of a
guarded read sends (`purge-trigger-is-root`): its match sits inside a
purge condition, which no read guards. Checked where the policy loads the
purge conditions (`isUnchained_iff`). -/
def isUnchained (pcs : List PurgeCondition) : Bool :=
  pcs.all fun pc => pc.matchList.all (!isRootType pcs ·.unknown.type)

/-- What `isUnchained` decides. -/
def Unchained (pcs : List PurgeCondition) : Prop :=
  ∀ pc ∈ pcs, ∀ m ∈ pc.matchList, ¬ RootType pcs m.unknown.type

/-- **A guarded read** under the purge conditions `pcs`: no given of a
root's type, and every match of the read and of each child specification
guarded (`Match.isGuardedBy`). Decided from the read's text and the purge
conditions (`isGuardedRead_iff`). -/
def Specification.isGuardedRead (pcs : List PurgeCondition) (s : Specification) : Bool :=
  s.given.all (!isRootType pcs ·.type) && s.descendants.all fun d => d.matchList.all (·.isGuardedBy pcs)

/-- What `Match.carriesPurge` decides. -/
def Match.CarriesPurge (pcs : List PurgeCondition) (m : Match) : Prop :=
  ∀ pc ∈ pcs, (∃ l ∈ pc.given, l.type = m.unknown.type) → ∃ ns ∈ m.negatives, pc.isInstance m.unknown ns = true

/-- What `Match.isGuardedFlat` decides. -/
def Match.GuardedFlat (pcs : List PurgeCondition) (m : Match) : Prop :=
  m.CarriesPurge pcs ∧ ∀ c ∈ m.conditions, c.isPurgeOn pcs m.unknown = true ∨
    ((∀ x ∈ deepConditions [c], ¬ RootType pcs x.unknown.type) ∧
      ∀ p ∈ c.paths, ∀ r ∈ p.innerRoles, ¬ RootType pcs r.predecessorType)

mutual
/-- What `unitMatchesOk` decides. -/
def UnitMatchesOk (pcs : List PurgeCondition) : List Match → Prop
  | [] => True
  | .mk u cs :: ms => (RootType pcs u.type → (Match.mk u cs).GuardedFlat pcs) ∧
    (¬ RootType pcs u.type → UnitConditionsOk pcs u cs) ∧ UnitMatchesOk pcs ms

/-- What `unitConditionsOk` decides. -/
def UnitConditionsOk (pcs : List PurgeCondition) (u : Label) : List Condition → Prop
  | [] => True
  | c :: cs => (c.isPurgeOn pcs u = true ∨ match c with
      | .path _ => True
      | .existential true ms => UnitMatchesOk pcs ms
      | .existential false ms => (∃ x ∈ deepMatches ms, RootType pcs x.unknown.type) ∧ UnitMatchesOk pcs ms) ∧
    UnitConditionsOk pcs u cs
end

/-- What `Match.isGuardedBy` decides. -/
def Match.GuardedBy (pcs : List PurgeCondition) (m : Match) : Prop :=
  m.CarriesPurge pcs ∧
    (∀ c ∈ m.conditions, c.isPurgeOn pcs m.unknown = true ∨ ∀ p ∈ c.paths, ∀ r ∈ p.innerRoles, ¬ RootType pcs r.predecessorType) ∧
    ((∀ c ∈ m.conditions, c.isPurgeOn pcs m.unknown = true ∨ ∀ x ∈ deepConditions [c], ¬ RootType pcs x.unknown.type) ∨
      UnitConditionsOk pcs m.unknown m.conditions)

/-- **A guarded read**, the hypothesis `isGuardedRead` decides
(`isGuardedRead_iff`). -/
def Specification.GuardedRead (pcs : List PurgeCondition) (s : Specification) : Prop :=
  (∀ l ∈ s.given, ¬ RootType pcs l.type) ∧ ∀ d ∈ s.descendants, ∀ m ∈ d.matchList, m.GuardedBy pcs

/-- The roots of `g`: its facts with a trigger. -/
def Graph.roots (g : Graph) (pcs : List PurgeCondition) : List FactId :=
  (g.map (·.id)).filter fun r => !(g.triggers pcs r).isEmpty

/-- **The purge of every root**, each decided on `g`. -/
def Graph.purgeRoots (g : Graph) (pcs : List PurgeCondition) : Graph :=
  g.part fun id => (g.roots pcs).all fun r => g.purgeKeeps pcs r id

/-- **Purge on save**: the batch's new facts added, then the purge of every
root the store holds a trigger of, so an arriving fact below such a root is
dropped. -/
def savePurged (pcs : List PurgeCondition) (g : Graph) (B : List Fact) : Graph :=
  (g ++ g.newIn B).purgeRoots pcs

/-- **The feeds deliver every trigger of each root they deliver**, on `g`:
what a guarded read's feeds are screened to do on every graph, when the
purge conditions are unchained (`check-feeds purge`; not proved). -/
def deliversTriggers (pcs : List PurgeCondition) (Fs : List Specification) (g : Graph) (env : Env) : Bool :=
  (deliver Fs g env).all fun r => (g.triggers pcs r).all (deliver Fs g env).contains

/-- **No purge removes the trigger of a root it keeps**: a root's purge
removes another root's triggers, or their ancestors, only if it removes
that root too. A hypothesis on the graph, decided (`sparesTriggers_iff`);
where it fails, the store a purge on save leaves depends on the order the
facts arrive in (`check-feeds purge`). A nested root purged with its
parent (a line removed, and its order cancelled) is inside it. -/
def Graph.sparesTriggers (g : Graph) (pcs : List PurgeCondition) : Bool :=
  (g.roots pcs).all fun r => (g.roots pcs).all fun r' =>
    !g.purgeKeeps pcs r' r || (g.ancestorsOf (g.triggers pcs r)).all (g.purgeKeeps pcs r')

end JinagaSpec
