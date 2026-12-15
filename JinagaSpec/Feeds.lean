import JinagaSpec.Reorder

/-!
# Feeds

A replica does not run a specification on the replicator. It asks for the
specification's *feeds* (`POST /feeds`), reads each one page by page
(`GET /feeds/{hash}`), loads the facts the pages name together with their
predecessors (`/load`), and runs the specification on what it then holds. This
is chapter 12 of *The Art of Immutable Architecture*.

A feed is a specification with no projection. What it delivers is the facts its
tuples bind to its unknowns (`Specification.tuples`). Three requirements decide
what the feeds are:

1. **Consistency.** A replica holding what the feeds deliver, with their
   predecessors, and any other facts of the replicator's graph, reads what the
   replicator reads, the results of its child specifications included, at
   every depth (`feeds_cover`).
2. **Append-only.** A tuple is never inserted behind a bookmark. So a feed has
   only path conditions, and negative conditions over matches with only path
   conditions, which can only ever remove a tuple (`feed_antitone`).
3. **Deferral.** A new client is not sent the details of an entity that is
   excluded by a negative condition none of whose facts has been cancelled: a
   deleted menu item's names, until it is restored, whether they are later
   matches or a child specification's (`feeds_defer`). No consistent,
   append-only feeds can withhold every excluded entity's details: a contested
   exclusion, a restore revoked twice and one revocation undone, defeats any of
   them (`exact_deferral_impossible`).

## The feeds

Walk the specification's matches, each joined with its positive conditions (as
the inverse algorithm flattens them: `flattenMatches`, `Reorder.lean`). At each
negative condition, every feed so far

* emits an **excluding** feed: itself, then the condition's *level* (its matches,
  positive conditions joined, path conditions only), and stops, since an
  excluded entity's details are deferred;
* goes on **filtered** by the condition's level, which removes an entity once a
  fact excludes it, and never brings it back; and
* goes on **restored**: through the condition's level and then the level of one
  of that level's own negative conditions, walked the same way. This is the
  feed that delivers an entity, and its details, once what excluded it is
  cancelled. It asks nothing more of the excluded fact: any one of its negative
  conditions cancels it.

A feed that walks no successor edge is dropped (`traversesSuccessors`): it
delivers only predecessors of the givens, which a replica already holds.

A feed that completes the specification, filtered or restored, then goes on to
each child specification of the projection, walked the same way after it
(`projectionFeeds`), as chapter 12 extends the ordinary and restoring feeds.
An excluding feed stops before, so a child's facts are deferred with the rest
of an excluded entity's details.

These are the ordinary, excluding and restoring feeds of the chapter. The
requirements settle what the chapter leaves open. An excluding feed stops
(deferral). A restoring feed drops the other negative conditions of the fact it
restores, and a positive condition inside a negative one joins its level
(consistency); `jinaga.js` does neither (`docs/findings.md`). And an excluding
feed is not itself filtered, since what a filter would remove from it a
restoring feed delivers anyway.

## Where an excluding feed is cut (jinaga-spec#156)

Cut as written, an excluding feed holds the whole feed so far, so a read's
feeds depend on the order of its matches and conditions (`buildFeeds`,
`writtenFeeds`). Cut at what its condition depends on (`dependentFeeds`), it
holds the level's context, the matches before the unit that the unit needs
with the states of their conditions, the unit, and the states of the
conditions on the matches of the unit that the condition's match depends on:
those that enclose it and those it needs, at each level (`Cut`); filtered,
restored and complete feeds are the same either way. Each dependent feed of
a read apart has the key of a feed cut as written of some writing apart that
reorders the read (`dependentFeeds_written`, theorem 5). Reads and rules are
both cut at what each condition depends on, from the form
`Specification.feedForm` gives (placed onto the givens, renamed apart,
collapsed), and a rule keeps each joined feed of its cut (`Rule.feeds`,
`Rule.shares_read`, `docs/tiers.md`, T15). `buildFeeds`, cut as written,
is jinaga.js's cut; theorem 5 relates the two.
-/
namespace JinagaSpec

/-- The match with only its path conditions. -/
def Match.paths : Match → Match
  | .mk u cs => .mk u (cs.filter (·.isPath))

/-- The negative conditions of a match: what flattening leaves besides its path
conditions. -/
def Match.negatives : Match → List (List Match)
  | .mk _ cs => cs.filterMap fun
    | .existential false ms => some ms
    | _ => none

/-- Join every positive condition into its level. -/
abbrev flatten (ms : List Match) : List Match := flattenMatches (fun _ => true) ms

/-- A match's negative conditions are the negative conditions among its conditions. -/
theorem Match.mem_negatives {m : Match} {ns : List Match} :
    ns ∈ m.negatives ↔ Condition.existential false ns ∈ m.conditions := by
  obtain ⟨u, cs⟩ := m
  simp only [Match.negatives, Match.conditions, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, h⟩
    cases c with
    | path => simp at h
    | existential e ms => cases e <;> simp_all
  · exact fun h => ⟨_, h, rfl⟩

mutual
  /-- A negative condition left by flattening is smaller than the level it is in. -/
  theorem sizeOf_negatives_flattenMatches (lift : List Match → Bool) :
      ∀ {ms : List Match} {m : Match}, m ∈ flattenMatches lift ms → ∀ ns ∈ m.negatives, sizeOf ns < sizeOf ms
    | [], _, h, _, _ => by simp [flattenMatches] at h
    | .mk u cs :: rest, m, h, ns, hns => by
      have hfl := flattenMatches_cons lift u cs rest
      have hcs : sizeOf cs < sizeOf (Match.mk u cs :: rest) := by simp; omega
      have hrest : sizeOf rest < sizeOf (Match.mk u cs :: rest) := by simp; omega
      rw [hfl] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.lt_trans (List.sizeOf_lt_of_mem
          ((sizeOf_kept_flattenConditions lift cs) _ (Match.mem_negatives.mp hns)) |> fun h => by simp at h; omega) hcs
      · rcases List.mem_append.mp h with h | h
        · exact Nat.lt_trans (sizeOf_lifted_flattenConditions lift h ns hns) hcs
        · exact Nat.lt_trans (sizeOf_negatives_flattenMatches lift h ns hns) hrest

  /-- What flattening keeps of the conditions is among them. -/
  theorem sizeOf_kept_flattenConditions (lift : List Match → Bool) :
      ∀ (cs : List Condition), ∀ c ∈ (flattenConditions lift cs).1, c ∈ cs
    | [], c, h => by simp [flattenConditions] at h
    | c :: cs, d, h => by
      have ih := sizeOf_kept_flattenConditions lift cs
      simp only [flattenConditions] at h
      split at h
      · split at h
        · exact List.mem_cons_of_mem _ (ih d h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih d h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih d h)

  theorem sizeOf_lifted_flattenConditions (lift : List Match → Bool) :
      ∀ {cs : List Condition} {m : Match}, m ∈ (flattenConditions lift cs).2 → ∀ ns ∈ m.negatives, sizeOf ns < sizeOf cs
    | [], _, h, _, _ => by simp [flattenConditions] at h
    | c :: cs, m, h, ns, hns => by
      have hcs : sizeOf cs < sizeOf (c :: cs) := by simp; omega
      simp only [flattenConditions] at h
      split at h
      · rename_i ms
        split at h
        · rcases List.mem_append.mp h with h | h
          · exact Nat.lt_trans (sizeOf_negatives_flattenMatches lift h ns hns) (by simp; omega)
          · exact Nat.lt_trans (sizeOf_lifted_flattenConditions lift h ns hns) hcs
        · exact Nat.lt_trans (sizeOf_lifted_flattenConditions lift h ns hns) hcs
      · exact Nat.lt_trans (sizeOf_lifted_flattenConditions lift h ns hns) hcs
end

/-- A negative condition's level is smaller than the level it is in. -/
theorem sizeOf_negatives_flatten {ms : List Match} {m : Match} (h : m ∈ flatten ms) :
    ∀ ns ∈ m.negatives, sizeOf ns < sizeOf ms :=
  sizeOf_negatives_flattenMatches _ h

/-- A negative condition's level, as a feed continues with it: its matches with
every positive condition joined in, keeping only path conditions. -/
def level (ns : List Match) : List Match := (flatten ns).map Match.paths

/-- The negative conditions of a level: those of its matches, with every
positive condition joined in. -/
def negativesOf (ms : List Match) : List (List Match) := (flatten ms).flatMap Match.negatives

def Match.addCondition (c : Condition) : Match → Match
  | .mk u cs => .mk u (cs ++ [c])

/-- Add a condition to the last match of a feed. Every label a filter names is
bound by then, so it is checked once the feed so far is matched. -/
def addLast (c : Condition) : List Match → List Match
  | [] => []
  | [m] => [m.addCondition c]
  | m :: m' :: ms => m :: addLast c (m' :: ms)

/-- The largest of the conditions' sizes. -/
noncomputable def maxSize (L : List (List Match)) : Nat := (L.map sizeOf).foldr max 0

theorem le_maxSize : ∀ {L : List (List Match)} {ns : List Match}, ns ∈ L → sizeOf ns ≤ maxSize L
  | q :: L, ns, h => by
    simp only [maxSize, List.map_cons, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_maxSize (L := L) h; simp only [maxSize] at this; omega

theorem maxSize_cons (ns : List Match) (L : List (List Match)) : maxSize L ≤ maxSize (ns :: L) := by
  simp only [maxSize, List.map_cons, List.foldr_cons]; omega

theorem maxSize_lt {L : List (List Match)} {b : Nat} (hb : 0 < b) (h : ∀ ns ∈ L, sizeOf ns < b) :
    maxSize L < b := by
  induction L with
  | nil => simpa [maxSize]
  | cons q L ih =>
    simp only [maxSize, List.map_cons, List.foldr_cons] at ih ⊢
    have := h q (List.mem_cons_self ..)
    have := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    omega

theorem maxSize_lex (ns : List Match) (rest : List (List Match)) :
    Prod.Lex (· < ·) (· < ·) (maxSize rest, rest.length) (maxSize (ns :: rest), (ns :: rest).length) := by
  simp only [Prod.lex_def, List.length_cons]; have := maxSize_cons ns rest; omega

theorem sizeOf_negativesOf {ms : List Match} : ∀ ns ∈ negativesOf ms, sizeOf ns < sizeOf ms := by
  intro ns h
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
  exact sizeOf_negatives_flatten hx ns h

theorem sizeOf_negativesOf_unit {m : Match} {rest : List Match} :
    ∀ ns ∈ negativesOf [m], sizeOf ns < sizeOf (m :: rest) := by
  intro ns h
  have h1 := sizeOf_negativesOf ns h
  have h2 : sizeOf [m] ≤ sizeOf (m :: rest) := by
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; cases rest <;> simp <;> omega
  exact Nat.lt_of_lt_of_le h1 h2

set_option hygiene false in
/-- The termination argument of a recursion that walks a level's matches as
`levelFeeds` does, measured by `(sizeOf ms, 0)`, its match named `m` and the
matches after it `rest`: the match's negative conditions, and the rest, are
smaller. Shared by every such recursion. -/
macro "level_decreasing" : tactic => `(tactic| (
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left
       have := maxSize_lt (b := sizeOf (m :: rest)) (by simp; omega) fun p hp => sizeOf_negativesOf_unit p hp
       simpa using this)
    | (apply Prod.Lex.left; omega)))

/-- The termination argument of a recursion that walks negative conditions as
`negFeeds` does, measured by `(maxSize negs, negs.length)`: the rest of the
conditions, and the level of a negative condition of the first. -/
macro "neg_decreasing" : tactic => `(tactic| (
  all_goals simp_wf
  all_goals first
    | exact maxSize_lex _ _
    | exact Prod.Lex.left _ _ (Nat.lt_of_lt_of_le (sizeOf_negativesOf _ ‹_›) (le_maxSize (List.mem_cons_self ..)))))

mutual
  /-- Every label the matches declare, at any depth. -/
  def declaredMatches : List Match → List Name
    | [] => []
    | .mk u cs :: rest => u.name :: (declaredConditions cs ++ declaredMatches rest)

  def declaredConditions : List Condition → List Name
    | [] => []
    | .path _ :: cs => declaredConditions cs
    | .existential _ ms :: cs => declaredMatches ms ++ declaredConditions cs
end

/-- The match names the other's unknown, so it is written after it: in a path
condition, or from inside an existential condition, at any depth. -/
def Match.needs (m m' : Match) : Bool :=
  m.conditions.any fun c => c.freeLabels.contains m'.unknown.name

/-- The matches of `before` that `m` needs, directly or through others of
them, in their order. A match needs only matches before it, so one pass from
the last decides each. -/
def needed (m : Match) (before : List Match) : List Match :=
  before.foldr (fun h acc => if (m :: acc).any (·.needs h) then h :: acc else acc) []

mutual
  /-- For each match `flatten` joins into the level, in its order, the labels
  of the matches whose conditions every writing walks before its own: after
  `outer`, the matches of its level before it (`before`) that it needs, with
  every label they declare, and at each enclosing level, the match that holds
  it and what that one's are (jinaga-spec#156, `needed-sibling-in-a-unit`). -/
  def priorMatches (outer : List Name) (before : List Match) : List Match → List (List Name)
    | [] => []
    | .mk u cs :: rest =>
      let p := outer ++ declaredMatches (needed (.mk u cs) before)
      p :: (priorConditions (p ++ [u.name]) cs ++ priorMatches outer (before ++ [.mk u cs]) rest)

  def priorConditions (outer : List Name) : List Condition → List (List Name)
    | [] => []
    | .path _ :: cs => priorConditions outer cs
    | .existential false _ :: cs => priorConditions outer cs
    | .existential true ms :: cs => priorMatches outer [] ms ++ priorConditions outer cs
end

/-- Each negative condition of the level, in the order of `negativesOf`, with
the label of the match it is written on and the labels of the matches whose
conditions every writing walks before it (`priorMatches`). -/
def holdersOf (ms : List Match) : List (Name × List Name) :=
  ((flatten ms).zip (priorMatches [] [] ms)).flatMap fun (x, e) => x.negatives.map fun _ => (x.unknown.name, e)

/-- What an excluding feed at a negative condition of a unit holds before the
condition's level (jinaga-spec#156). `host`: the unit. `baseOf seed`: the
level's context, the matches before the unit that `seed` needs, with the
states of their conditions, and the unit's matches; the dependent cut's seed
is the unit itself. `holders`: for each condition of the unit still to walk,
the match it is written on and the matches of the unit it depends on
(`priorMatches`). `states`: each condition of the unit walked so far, with
the match it is written on, its level, and its state: filtered (`none`) or
restored, with what the restoration added. -/
structure Cut where
  holders : List (Name × List Name)
  states : List (Name × List Match × Option (List Match))
  host : Match
  baseOf : Match → List Match

/-! ## A root's purge conditions guard its other conditions (jinaga-spec#165 T19)

A *purge condition* (jinaga-spec#20, `Purge.lean`) removes the descendants
of a root once a trigger exists, all but the triggers and their ancestors.
A match that carries one as a negative condition is a guarded root. The
user decided that its purge condition guards its other conditions: the
excluding feed of each other condition on the root holds the state of the
purge condition, so a hold of an order is sent only for an order that is
not cancelled, and the purge condition's own excluding feed is never
guarded, so the trigger is always sent. The guard runs one way, from a
purge condition to its siblings: guarding the purge condition by them too
would leave neither witness sent once both exist, and break convergence.

A cut says which conditions are purge conditions by the label of the first
match of each one's level (`isPurgeLevel`): the forms cut are renamed apart,
so the label names that condition alone. -/

/-- The condition of level `ns` is one of the purge conditions `pg` names. -/
def isPurgeLevel (pg : List Name) (ns : List Match) : Bool := ns.head?.any fun x => pg.contains x.unknown.name

/-- The tag a purge condition's state is held by: the label of the first
match of its level. -/
def purgeTag (ns : List Match) : Name := (ns.head?.map (·.unknown.name)).getD ""

/-- Each purge condition of `T`: the match it is written on, and its tag. -/
def purgeTagsOf (pg : List Name) (T : List ((Name × List Name) × List Match)) : List (Name × Name) :=
  T.filterMap fun t => if isPurgeLevel pg t.2 then some (t.1.1, purgeTag t.2) else none

/-- The tags of the purge conditions on match `y`. -/
def guardHeld (tags : List (Name × Name)) (y : Name) : List Name :=
  tags.filterMap fun (x, c) => if x == y then some c else none

/-- The labels a condition holds, each match's purge conditions held with it. -/
def guardExpand (tags : List (Name × Name)) (pr : List Name) : List Name :=
  (pr.filter fun y => !tags.any (·.2 == y)).flatMap fun y => y :: guardHeld tags y

/-- **A unit's conditions, each purge condition guarding the other conditions
on its match.** `T`: each condition of the unit, with the match it is
written on and the labels of the matches whose states it holds. A purge
condition's state is tagged with its own label (`purgeTag`), and held
wherever a state of its match is, and by each other condition on its match;
never by another purge condition on it. With no purge conditions, `T` is
unchanged (`guardTrips_nil`). -/
def guardTrips (pg : List Name) (T : List ((Name × List Name) × List Match)) : List ((Name × List Name) × List Match) :=
  let tags := purgeTagsOf pg T
  T.map fun t => if isPurgeLevel pg t.2 then ((purgeTag t.2, guardExpand tags t.1.2), t.2)
    else ((t.1.1, guardExpand tags t.1.2 ++ guardHeld tags t.1.1), t.2)

/-- The cut of a unit `m` of a level, after the partial feed `P`, with the
level's context `X` and its matches before the unit `before`: the context,
the matches of `P` that the seed needs declare, and the unit's own. `host`
is what the cut is taken at: the unit, or the unit naming its grants
(`Cutting.hostOf`). `pg` names the purge conditions, which guard the other
conditions on their matches (`guardTrips`). -/
def Cut.unit (pg : List Name) (X P before : List Match) (m host : Match) : Cut :=
  ⟨(guardTrips pg ((holdersOf [m]).zip (negativesOf [m]))).map (·.1), [], host,
    fun seed => X ++ P.filter (fun x => (declaredMatches (needed seed before)).contains x.unknown.name) ++ level [m]⟩

/-- A condition's state, on a feed. -/
def Cut.state (L : List Match) : Name × List Match × Option (List Match) → List Match
  | (_, ns, none) => addLast (.existential false (level ns)) L
  | (_, _, some ms) => L ++ ms

/-- The states the excluding feed at the next condition holds: those of the
conditions walked so far that are written on a match the condition depends
on (`priorMatches`). -/
def Cut.held (c : Cut) : List (Name × List Match × Option (List Match)) :=
  c.states.filter fun s => (c.holders.headD ("", [])).2.contains s.1

/-- What the excluding feed at the next condition holds before its level,
with the matches before the unit that `seed` needs: the base, then the
states it holds. -/
def Cut.feedAt (c : Cut) (seed : Match) : List Match :=
  c.held.foldl Cut.state (c.baseOf seed)

/-- What the excluding feed at the next condition holds before its level,
cut at what the condition depends on: everything the unit needs. -/
def Cut.feed (c : Cut) : List Match := c.feedAt c.host

/-- The unit `m` as an excluding feed at one of its conditions holds it, cut
at what that condition's own paths need (jinaga-spec#165 T16): the path
conditions of the unit's matches, positive conditions joined, and the
negative conditions `ns`, the condition and those whose states the feed
holds. Not the unit's other negative conditions. -/
def Cut.seed (m : Match) (ns : List (List Match)) : Match :=
  .mk m.unknown ((level [m]).flatMap (·.conditions) ++ ns.map (.existential false ·))

/-- What the excluding feed at the condition `N` holds before its level, cut
at what the condition's own paths need (jinaga-spec#165 T16, a candidate):
only the matches before the unit that the unit's paths, `N` and the
conditions whose states it holds need (`Cut.seed`), not those the unit
needs only through its other negative conditions. -/
def Cut.ownFeed (c : Cut) (N : List Match) : List Match :=
  c.feedAt (Cut.seed c.host (N :: c.held.map (·.2.1)))

/-! ## Grants (jinaga-spec#165, T18)

A partner of a condition's host, another match of its level that the host
does not need, is a *grant* of the host when it joins a given that the host
and the matches it needs do not reach, and does not need the host. A gate, a
match bound to a given by a bare path (`x: T [x = g]`, placement's form of a
condition on a given), counts as its given. When two matches each join a
given the other does not, a *pure product*, the one written first is the
grant. Cut at its grants (`Cutting.grant`), an excluding feed holds them,
with what they need and the states of their conditions: *a grant travels
with what it grants* (`docs/status.md`). -/

/-- The givens of a form, and each gate with the given it is bound to. -/
structure GrantCtx where
  givens : List Name
  gates : List (Name × Name)
  /-- The labels of the purge conditions of the form, each the first match of
  its level (`isPurgeLevel`, T19): none unless the cut is taken under purge
  conditions (`Specification.purgeCtx`). -/
  purges : List Name := []
deriving DecidableEq

mutual
  /-- Every match of the list, each followed by those of its conditions at
  any depth, in the order they are written. -/
  def deepMatches : List Match → List Match
    | [] => []
    | .mk u cs :: rest => .mk u cs :: (deepConditions cs ++ deepMatches rest)

  def deepConditions : List Condition → List Match
    | [] => []
    | .path _ :: cs => deepConditions cs
    | .existential _ ms :: cs => deepMatches ms ++ deepConditions cs
end

/-- Every match of `s` at every depth: its matches, inside their conditions,
and in its child specifications (`deepMatches`). -/
abbrev Specification.allMatches (s : Specification) : List Match :=
  deepMatches (s.matchList ++ (s.projection.paths.map (·.1)).flatten)

/-- The givens and gates of `s`, its gates read from every match at every
depth: the top level, inside conditions, and in each child specification
(`Projection.paths`). A match bound by a bare path to an earlier gate is a
gate of that gate's given: placing a feed's gate onto its given again leaves
such a chain (`Specification.placeGivens`), and a developer can write one in
any level. Its forms are renamed apart (`withDistinctLabels`), so a gate's
label names it alone, wherever it is declared. -/
def Specification.grantCtx (s : Specification) : GrantCtx :=
  let gs := s.given.map (·.name)
  { givens := gs
    gates := s.allMatches.foldl (fun gates m => match m.paths.conditions with
      | [.path pc] =>
        if !(pc.rolesLeft.isEmpty && pc.rolesRight.isEmpty) then gates
        else if gs.contains pc.labelRight then gates ++ [(m.unknown.name, pc.labelRight)]
        else match gates.lookup pc.labelRight with
          | some g => gates ++ [(m.unknown.name, g)]
          | none => gates
      | _ => gates) [] }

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

/-- The match `m`, naming each of `gs` in a path condition: what a cut is
taken at so that it holds `gs` and what they need, as if `m` needed them.
Only `needed` reads it; no feed holds it. -/
def Match.withGrants (m : Match) (gs : List Match) : Match :=
  .mk m.unknown (m.conditions ++ gs.map fun p => .path ⟨[], p.unknown.name, []⟩)

/-- Where an excluding feed is cut. -/
inductive Cutting where
  /-- At the whole feed so far, as the specification is written (`writtenFeeds`). -/
  | written
  /-- At what its condition depends on (`Cut.feed`, `dependentFeeds`). -/
  | dependent
  /-- At what its condition's own paths need (`Cut.ownFeed`, `ownFeeds`): a
  candidate (jinaga-spec#165 T16), not production. -/
  | own
  /-- At what its condition depends on and at the host's grants written
  before it, with the states of their conditions (cut G, jinaga-spec#165
  T18b): production. `k`: the form's givens and gates. -/
  | grant (k : GrantCtx)
deriving DecidableEq

/-- The excluding feed at the condition `N` of the partial feed `Q`, with the
cut `c`, before the condition's level. -/
def cutAt : Cutting → Cut → List Match → List Match → List Match
  | .written, _, Q, _ => Q
  | .dependent, c, _, _ => c.feed
  | .own, c, _, N => c.ownFeed N
  | .grant _, c, _, _ => c.feed

/-- What the cut of the unit `m`, after `before` in its level, is taken
at: the unit, or, cut at its grants, the unit naming its grants written
before it. Whether a match before `m` is a grant of it reads only the
matches up to `m`, so a grant written after `m` is not named. -/
def Cutting.hostOf : Cutting → List Match → Match → Match
  | .grant k, before, m => m.withGrants (k.grants (before ++ [m]) m)
  | _, _, m => m

/-- The purge conditions a cut guards their roots' other conditions by: those
of its grant context, none for the other cuts. -/
def Cutting.purges : Cutting → List Name
  | .grant k => k.purges
  | _ => []

/-- The matches of a level before a unit, as its cut reads them to decide
what the cut keeps (`Cut.unit`): as written, or, cut at its grants, each
naming its own grants (`Cutting.hostOf`). So a cut that keeps a match keeps
its grants with their states too, and the filter of that match's condition
is backed by an excluding feed the cut holds the prefix of. -/
def Cutting.hostsOf (dep : Cutting) (L : List Match) : List Match :=
  L.mapIdx fun i x => dep.hostOf (L.take i) x

/-- The cut after the next condition, in the state `st`. -/
def Cut.next (c : Cut) (ns : List Match) (st : Option (List Match)) : Cut :=
  { c with holders := c.holders.tail, states := c.states ++ [((c.holders.headD ("", [])).1, ns, st)] }

mutual
  /-- The feeds of the level `ms`, after the partial feed `P`. Each match joins
  the feed with its positive conditions; then each of its negative conditions
  is walked (`negFeeds`). Each feed that completes the level is handed to `k`,
  which goes on with whatever encloses the level.

  `dep` says where an excluding feed is cut (`cutAt`): at what its
  condition depends on (`Cut`): the level's context `X`, the matches of the
  level before the unit (`before`) that the unit needs, and the unit; at what
  its own paths need; or at the whole feed so far, as the specification is
  written. -/
  def levelFeeds (dep : Cutting) (k : List Match → List (List Match)) (X P before : List Match) :
      List Match → List (List Match)
    | [] => k P
    | m :: rest =>
      negFeeds dep (fun Q => levelFeeds dep k X Q (before ++ [m]) rest)
        (Cut.unit dep.purges X P (dep.hostsOf before) m (dep.hostOf before m))
        (P ++ level [m]) (negativesOf [m])
  termination_by ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  /-- The feeds of the partial feed `Q` with the negative conditions `negs` still
  to walk, `c` the cut of the first. At each, an excluding feed goes on to the
  condition's level and stops; and the feed goes on both filtered by the
  condition's level and restored, through the condition's level and the level
  of one of its own negative conditions, the excluding feed the context of
  that level. -/
  def negFeeds (dep : Cutting) (k : List Match → List (List Match)) (c : Cut) (Q : List Match) :
      List (List Match) → List (List Match)
    | [] => k Q
    | ns :: rest =>
      let E := cutAt dep c Q ns ++ level ns
      E :: (negFeeds dep k (c.next ns none) (addLast (.existential false (level ns)) Q) rest ++
        (negativesOf ns).attach.flatMap fun ⟨ns', _h⟩ =>
          levelFeeds dep (fun Q' => negFeeds dep k (c.next ns (some (Q'.drop Q.length))) Q' rest)
            E (Q ++ level ns) [] ns')
  termination_by negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

/-- Some match walks a successor edge: some path condition of it walks from
the unknown. -/
def walksSuccessor (ms : List Match) : Bool :=
  ms.any fun m => m.conditions.any fun
    | .path pc => !pc.rolesLeft.isEmpty
    | .existential .. => false

/-- A feed walks at least one successor edge. -/
def traversesSuccessors (feed : Specification) : Bool := walksSuccessor feed.matchList

/-- The feeds a positive feed `P`, one that completes its level, goes on to:
itself, and then the feeds of each child specification of the projection,
walked after it, each going on in turn to the child's own projection. An
excluding feed never reaches here, so it carries no child's facts. -/
def projectionFeeds (dep : Cutting) : Projection → List Match → List (List Match)
  | p, P => P :: p.children.attach.flatMap fun ⟨c, _⟩ => levelFeeds dep (projectionFeeds dep c.2) P P [] c.1
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- A list of matches as a feed of `given`: with the givens it uses, and no
projection. -/
def asFeed (given : List Label) (ms : List Match) : Specification :=
  { given := usedGivens given ms, matchList := ms, projection := .composite [] }

/-- Partial feeds of `s` as feeds: each with the givens it uses, and only those
that walk a successor edge. -/
def feedsOf (s : Specification) (Fs : List (List Match)) : List Specification :=
  (Fs.map (asFeed s.given)).filter traversesSuccessors

/-- The feeds of a specification. Its theorems assume `DistinctLabels` of each
of its descendants: every label on the way to a child specification is
declared once, so that a feed binds each of its labels once. A port renames a
specification that repeats one first (`withDistinctLabels`,
`DistinctLabels.lean`), which keeps what it reads and establishes the
hypothesis (`feeds_cover_renamed`, `Proofs/DistinctLabels.lean`). -/
def buildFeedsBy (dep : Cutting) (s : Specification) : List Specification :=
  feedsOf s (levelFeeds dep (projectionFeeds dep s.projection) [] [] [] s.matchList)

/-- The feeds of a writing, each excluding feed cut at the feed so far, as it
is written: jinaga.js's cut, which theorem 5 (`dependentFeeds_written`)
relates to `dependentFeeds`. -/
abbrev writtenFeeds : Specification → List Specification := buildFeedsBy .written

/-- The feeds of a specification cut as written (`writtenFeeds`): jinaga.js's
cut, kept for theorem 5, for the vectors' other orders and for `delivered`.
Production reads and rules are cut by `Specification.feeds`, from the form
`Specification.feedForm` gives (`docs/tiers.md`, T15b). -/
abbrev buildFeeds : Specification → List Specification := buildFeedsBy .written

/-- The feeds of a read, each excluding feed cut at what its condition depends
on (`Cut`), so that a match or a condition the condition does not depend on,
wherever it is written, changes no feed (jinaga-spec#156). Production
reads and rules are cut by it (`Specification.feeds`, T15b). The walk, the
feed shape, cover, canonicity, nodup, deferral, the page and theorem 5 are
proved of it (`docs/tiers.md`, T7 to T12); relabel and legal are not. -/
abbrev dependentFeeds : Specification → List Specification := buildFeedsBy .dependent

/-- The feeds of a read, each excluding feed cut at what its condition's own
paths need (`Cut.ownFeed`): a candidate for reads the dependent cut refuses
for a product (jinaga-spec#165 T16, `docs/tiers.md`), not production. -/
abbrev ownFeeds : Specification → List Specification := buildFeedsBy .own

/-- A feed's tuples on `g`: for each solution, the facts it binds to the feed's
unknowns, in order. These are what a page of the feed names. -/
def Specification.tuples (f : Specification) (g : Graph) (env : Env) : List (List FactId) :=
  (evalMatches g env f.matchList).map fun e => (f.matchList.map (·.unknown.name)).filterMap e

/-- Every fact the feeds `Fs` deliver on `g`. -/
def deliver (Fs : List Specification) (g : Graph) (env : Env) : List FactId :=
  Fs.flatMap fun f => (f.tuples g env).flatten

/-- Every fact the feeds of `s` deliver on `g`. -/
def delivered (s : Specification) (g : Graph) (env : Env) : List FactId := deliver (buildFeeds s) g env

/-- No two matches of the specification, at any depth, declare the same label.
`WellFormed` lets sibling existential conditions reuse a name; joining them
into one level would then bind it twice. -/
def DistinctLabels (s : Specification) : Prop := (declaredMatches s.matchList).Nodup

/-- Each descendant declares each label once: the check of
`∀ d ∈ s.descendants, DistinctLabels d` (`isDistinctLabelsDeep_iff`). -/
def isDistinctLabelsDeep (s : Specification) : Bool := s.descendants.all fun d => decide (declaredMatches d.matchList).Nodup

/-- The first match of a condition's level has a path condition joining
`host`, the match the condition is written on. -/
def joinsHost (host : Name) : List Match → Bool
  | .mk _ cs :: _ => cs.any fun | .path pc => pc.labelRight == host | _ => false
  | [] => false

mutual
  /-- Each existential condition, at any depth, has a first match joining the
  match it is written on (`Hosted`, `hostedMatches_iff`). A tier's levels are
  (`LevelBy.hosted`). -/
  def hostedMatches : List Match → Bool
    | [] => true
    | .mk u cs :: rest => hostedConditions u.name cs && hostedMatches rest

  def hostedConditions (host : Name) : List Condition → Bool
    | [] => true
    | .path _ :: cs => hostedConditions host cs
    | .existential _ ms :: cs => joinsHost host ms && hostedMatches ms && hostedConditions host cs
end

/-- Each descendant is hosted: the check of
`∀ d ∈ s.descendants, Hosted d.matchList` (`isHostedDeep_iff`), the hypothesis
of `dependentFeeds_defer_hosted`. -/
def isHostedDeep (s : Specification) : Bool := s.descendants.all fun d => hostedMatches d.matchList

mutual
  /-- Every match, at any depth, has a path condition. `jinaga.js` refuses a
  match that does not begin with one. -/
  def RootedMatches : List Match → Prop
    | [] => True
    | .mk _ cs :: rest => (∃ c ∈ cs, c.isPath = true) ∧ RootedConditions cs ∧ RootedMatches rest

  def RootedConditions : List Condition → Prop
    | [] => True
    | .path _ :: cs => RootedConditions cs
    | .existential _ ms :: cs => RootedMatches ms ∧ RootedConditions cs
end

mutual
  /-- `RootedMatches`, decided (`isRootedMatches_iff`). -/
  def isRootedMatches : List Match → Bool
    | [] => true
    | .mk _ cs :: rest => cs.any (·.isPath) && isRootedConditions cs && isRootedMatches rest

  def isRootedConditions : List Condition → Bool
    | [] => true
    | .path _ :: cs => isRootedConditions cs
    | .existential _ ms :: cs => isRootedMatches ms && isRootedConditions cs
end

/-- Every match of the specification and of each child specification, at
any depth, has a path condition: `RootedMatches` of each descendant
(`isRootedDeep_iff`). Part of `Proof.bound` (RR-1) and of validating a
policy's rules (`Rule.check`), as jinaga.js's parser and its distribution
rules refuse a match with none (`matchStructureError`). -/
def isRootedDeep (s : Specification) : Bool := s.descendants.all (isRootedMatches ·.matchList)

end JinagaSpec
