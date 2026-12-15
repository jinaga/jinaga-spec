import JinagaSpec.Purge
import JinagaSpec.Proofs.Grant

/-!
# Cut G under purge conditions (jinaga-spec#165 T19)

`Specification.feedsUnder` walks each match's purge conditions first
(`Specification.purgeOrdered`) and cuts with each guarding the other
conditions on its match. Walking them first changes nothing a read
reads (`lastBy_reads`): each match keeps its conditions, in another
order.
-/

namespace JinagaSpec

theorem purgeOrdered_nil (s : Specification) : s.purgeOrdered [] = s :=
  lastBy_of_all (fun _ c => by cases c with | path => rfl | existential e _ => cases e <;> rfl) s

/-! ## Cut G under purge conditions: what cut G owes -/

section
variable {pcs : List PurgeCondition} {s : Specification}

/-- **Cut G under purge conditions covers**: a replica holding what its feeds
deliver reads what the replicator reads (`cutFeeds_cover_renamed`). -/
theorem feedsUnder_cover (hwf : ∀ d ∈ s.descendants, WellFormed d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    {g : Graph} {B : List Fact} (hf : Fresh g B) {env : Env} (henv : Settled B env)
    (hgiv : ∀ l ∈ s.given, g.has env l = true) (hdel : ∀ id ∈ deliver (s.feedsUnder pcs) (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r := fun r =>
  (lastBy_reads _ s g env r).symm.trans <| (cutFeeds_cover_renamed (dep := .grant _) nofun
    (lastBy_wellFormed _ hwf) (lastBy_rooted _ hr) hf henv hgiv hdel r).trans (lastBy_reads _ s _ env r)

/-- **Cut G under purge conditions has monotone cover**: convergence. -/
theorem feedsUnder_monotone (hwf : ∀ d ∈ s.descendants, WellFormed d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) :
    MonotoneCover s (s.feedsUnder pcs) :=
  .of_cover fun _ _ _ hf henv hgiv hdel => feedsUnder_cover hwf hr hf henv hgiv hdel

/-- **Each feed under purge conditions reads on the replica what it reads on
the replicator's graph**: the page (`cutFeeds_local`). -/
theorem feedsUnder_local (hwf : ∀ d ∈ s.descendants, WellFormed d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    {g : Graph} {B : List Fact} {env : Env} (hf : Fresh g B) (henv : Settled B env)
    (hdel : ∀ id ∈ deliver (s.feedsUnder pcs) (g ++ B) env, Outside B id) :
    ∀ f ∈ s.feedsUnder pcs, ∀ σ, σ ∈ evalMatches g env f.matchList ↔ σ ∈ evalMatches (g ++ B) env f.matchList :=
  cutFeeds_local (dep := .grant _) nofun (lastBy_wellFormed _ hwf) (lastBy_rooted _ hr) hf henv hdel

/-- **Feeds under purge conditions are canonical** (`cutFeeds_canonical`). -/
theorem feedsUnder_canonical (hwf : ∀ d ∈ s.descendants, WellFormed d) (hg : (s.given.map (·.name)).Nodup) :
    ∀ f ∈ s.feedsUnder pcs, f.canonical = true :=
  cutFeeds_canonical (dep := .grant _) nofun (withDistinctLabels_apart (lastBy_wellFormed _ hwf) hg)

/-- **Each feed under purge conditions binds each label once** (`cutFeeds_nodup`). -/
theorem feedsUnder_nodup (hwf : ∀ d ∈ s.descendants, WellFormed d) : ∀ f ∈ s.feedsUnder pcs, (names f.matchList).Nodup :=
  cutFeeds_nodup (dep := .grant _) nofun (withDistinctLabels_descendants_wellFormed (lastBy_wellFormed _ hwf))
    (withDistinctLabels_distinct _)

/-- **With no purge conditions, nothing changes**: cut G as production builds it. -/
theorem feedsUnder_nil (s : Specification) : s.feedsUnder [] = s.feeds := by
  have hk : ∀ w : Specification, w.purgeCtx [] = w.grantCtx := fun w => by
    simp [Specification.purgeCtx, Specification.purgeTags, Condition.isPurgeOn, Specification.grantCtx]
  rw [Specification.feedsUnder, Specification.purgeForm, purgeOrdered_nil, hk]; rfl
end

/-! ## Purged facts are not in feeds -/

theorem purgeSpares_iff {t : Specification} {pg : List Name} {pcs : List PurgeCondition} {g : Graph} {env : Env}
    {r : FactId} : purgeSpares t pg pcs g env r = true ↔ ∀ φ ∈ t.permitted g env pg, g.purgeKeeps pcs r φ = true :=
  List.all_eq_true

/-- **Purged facts are not in feeds**: feeds that withhold what the form `t`
does not permit under the purge conditions `pg` names deliver nothing the
purge of `r` removes, where it spares what `t` permits, and deliver the same
from the purged graph. -/
theorem purge_withheld {t : Specification} {Fs : List Specification} {pg : List Name} (h : WithholdsP t Fs pg)
    {pcs : List PurgeCondition} {g : Graph} {env : Env} {r : FactId} (hs : purgeSpares t pg pcs g env r = true) :
    (∀ φ ∈ deliver Fs g env, g.purgeKeeps pcs r φ = true) ∧
      ∀ f ∈ Fs, ∀ φ, φ ∈ deliver [f] (g.purge pcs r) env ↔ φ ∈ deliver [f] g env :=
  ⟨fun φ hφ => purgeSpares_iff.1 hs φ ((h g env).1 φ hφ), (h g env).2 _ (purgeSpares_iff.1 hs)⟩

/-- **Cut G under purge conditions withholds purged facts**, where its check
passes (`withholdPChecks`, under the form's purge tags) and the purge spares
what the read permits. -/
theorem feedsUnder_purge {pcs : List PurgeCondition} {s : Specification}
    (h : withholdPChecks (s.purgeForm pcs) (s.feedsUnder pcs) ((s.purgeForm pcs).purgeTags pcs) = true)
    {g : Graph} {env : Env} {r : FactId} (hs : purgeSpares (s.purgeForm pcs) ((s.purgeForm pcs).purgeTags pcs) pcs g env r = true) :
    (∀ φ ∈ deliver (s.feedsUnder pcs) g env, g.purgeKeeps pcs r φ = true) ∧
      ∀ f ∈ s.feedsUnder pcs, ∀ φ, φ ∈ deliver [f] (g.purge pcs r) env ↔ φ ∈ deliver [f] g env :=
  purge_withheld (withholdsP_of_checks h) hs

/-! ## The checks of T19b decide their hypotheses -/

theorem PurgeCondition.isShaped_iff {pc : PurgeCondition} : pc.isShaped = true ↔ pc.Shaped := by
  simp [PurgeCondition.isShaped, PurgeCondition.Shaped]

theorem namesUp_iff {ms : List Match} {x : Name} : namesUp ms x = true ↔ NamesUp ms x := by
  simp only [namesUp, NamesUp, List.any_eq_true]
  refine exists_congr fun m => and_congr_right fun _ => ⟨fun ⟨c, hc, h⟩ => ?_, fun ⟨p, hp, h1, h2, h3⟩ => ⟨_, hp, ?_⟩⟩
  · cases c <;> simp at h
    exact ⟨_, hc, h.1.1, h.1.2, h.2⟩
  · simp [h1, h2, h3]

theorem toppedFrom_iff : ∀ {ms : List Match}, toppedFrom ms = true ↔
    ∀ pre m post, ms = pre ++ m :: post → post ≠ [] → NamesUp post m.unknown.name
  | [] => by simp [toppedFrom]
  | [m] => by
    simp only [toppedFrom, true_iff]
    intro pre m' post h hp
    rcases pre with _ | ⟨_, _ | _⟩ <;> simp_all
  | m :: m' :: rest => by
    rw [show toppedFrom (m :: m' :: rest) = (namesUp (m' :: rest) m.unknown.name && toppedFrom (m' :: rest)) from rfl,
      Bool.and_eq_true, namesUp_iff, toppedFrom_iff]
    constructor
    · rintro ⟨h1, h2⟩ pre x post he hp
      rcases pre with _ | ⟨y, pre⟩
      · simp only [List.nil_append, List.cons.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact h1
      · simp only [List.cons_append, List.cons.injEq] at he; exact h2 pre x post he.2 hp
    · intro h
      exact ⟨h [] m (m' :: rest) rfl (List.cons_ne_nil _ _), fun pre x post he hp => h (m :: pre) x post (by rw [he]; rfl) hp⟩

theorem PurgeCondition.isTopped_iff {pc : PurgeCondition} : pc.isTopped = true ↔ pc.Topped := by
  simp only [PurgeCondition.isTopped, PurgeCondition.Topped, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, namesUp_iff, toppedFrom_iff, and_assoc]

theorem isRootType_iff {pcs : List PurgeCondition} {t : Name} : isRootType pcs t = true ↔ RootType pcs t := by
  simp [isRootType, RootType]

theorem Match.carriesPurge_iff {pcs : List PurgeCondition} {m : Match} : m.carriesPurge pcs = true ↔ m.CarriesPurge pcs := by
  simp only [Match.carriesPurge, Match.CarriesPurge, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_false, List.any_eq_true, beq_iff_eq]
  refine forall₂_congr fun pc _ => ⟨?_, fun h => ?_⟩
  · rintro (h | h) ⟨l, hl, he⟩
    · exact absurd (h l hl) (by simp [he])
    · exact h
  · by_cases hl : ∃ l ∈ pc.given, l.type = m.unknown.type
    · exact .inr (h hl)
    · exact .inl fun l hl' he => hl ⟨l, hl', by simpa using he⟩

theorem Match.isGuardedFlat_iff {pcs : List PurgeCondition} {m : Match} : m.isGuardedFlat pcs = true ↔ m.GuardedFlat pcs := by
  simp only [Match.isGuardedFlat, Match.GuardedFlat, Condition.passesRoot, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, List.any_eq_true, isRootType_iff, not_exists, not_and,
    Match.carriesPurge_iff]

theorem holdsRoot_iff {pcs : List PurgeCondition} {ms : List Match} :
    holdsRoot pcs ms = true ↔ ∃ x ∈ deepMatches ms, RootType pcs x.unknown.type := by
  simp [holdsRoot, isRootType_iff]

mutual
theorem unitMatchesOk_iff {pcs : List PurgeCondition} : ∀ {ms : List Match}, unitMatchesOk pcs ms = true ↔ UnitMatchesOk pcs ms
  | [] => by simp [unitMatchesOk, UnitMatchesOk]
  | .mk u cs :: ms => by
    by_cases h : RootType pcs u.type
    · simp [unitMatchesOk, UnitMatchesOk, h, isRootType_iff.mpr h, Match.isGuardedFlat_iff, unitMatchesOk_iff (ms := ms)]
    · have : isRootType pcs u.type = false := by simpa [← isRootType_iff] using h
      simp [unitMatchesOk, UnitMatchesOk, h, this, unitConditionsOk_iff (cs := cs), unitMatchesOk_iff (ms := ms)]
theorem unitConditionsOk_iff {pcs : List PurgeCondition} {u : Label} :
    ∀ {cs : List Condition}, unitConditionsOk pcs u cs = true ↔ UnitConditionsOk pcs u cs
  | [] => by simp [unitConditionsOk, UnitConditionsOk]
  | .path _ :: cs => by simp [unitConditionsOk, UnitConditionsOk, unitConditionsOk_iff (cs := cs)]
  | .existential true ms :: cs => by
    simp [unitConditionsOk, UnitConditionsOk, unitConditionsOk_iff (cs := cs), unitMatchesOk_iff (ms := ms)]
  | .existential false ms :: cs => by
    simp [unitConditionsOk, UnitConditionsOk, unitConditionsOk_iff (cs := cs), unitMatchesOk_iff (ms := ms), holdsRoot_iff]
end

theorem Match.isGuardedBy_iff {pcs : List PurgeCondition} {m : Match} : m.isGuardedBy pcs = true ↔ m.GuardedBy pcs := by
  simp only [Match.isGuardedBy, Match.GuardedBy, Condition.passesRoot, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, Bool.not_eq_true', List.any_eq_false, List.any_eq_true, isRootType_iff, not_exists, not_and,
    Match.carriesPurge_iff, unitConditionsOk_iff, and_assoc]

theorem isUnchained_iff {pcs : List PurgeCondition} : isUnchained pcs = true ↔ Unchained pcs := by
  simp [isUnchained, Unchained, ← isRootType_iff]

theorem Specification.isGuardedRead_iff {pcs : List PurgeCondition} {s : Specification} :
    s.isGuardedRead pcs = true ↔ s.GuardedRead pcs := by
  simp only [Specification.isGuardedRead, Specification.GuardedRead, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true', Match.isGuardedBy_iff, ← isRootType_iff, Bool.not_eq_true]

theorem Graph.sparesTriggers_iff {g : Graph} {pcs : List PurgeCondition} : g.sparesTriggers pcs = true ↔
    ∀ r ∈ g.roots pcs, ∀ r' ∈ g.roots pcs, g.purgeKeeps pcs r' r = true →
      ∀ id ∈ g.ancestorsOf (g.triggers pcs r), g.purgeKeeps pcs r' id = true := by
  simp [Graph.sparesTriggers, Decidable.imp_iff_not_or]

end JinagaSpec
