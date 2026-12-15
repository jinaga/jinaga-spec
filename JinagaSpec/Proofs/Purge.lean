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

end JinagaSpec
