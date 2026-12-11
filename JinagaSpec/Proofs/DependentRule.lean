import JinagaSpec.Proofs.DependentFeeds
import JinagaSpec.Proofs.Joined
import JinagaSpec.Proofs.CanonWriting

/-!
# The rule that shares a read (jinaga-spec#165 T13, T15)

A read and a rule are both cut from their placed, collapsed form
(`Specification.feedForm`) at what each condition depends on; a rule keeps
the joined feeds of its cut (`Rule.feeds`). Proved here:

* `Rule.shares_read`: **the rule that shares a read establishes its feeds**:
  for a placeable rule whose share specification has the read's form, every
  joined, canonical feed of the read is shared.
* `Specification.feeds_reorders`: each joined feed of a collapsed read has a
  joined partner of the same key among the feeds of any collapsed writing of
  it in another order (`Reorders`), both well formed and the read's givens
  named once (`dependentFeeds_reorders`, `readKey_levelRel`,
  `isJoined_levelRel`).
* `Rule.shares_read_reorders`: **the rule that shares a read in another
  order establishes its feeds**: for a placeable rule whose share, placed,
  its fact, field and hash projections dropped and collapsed, is the read so
  placed, dropped and collapsed in another order, every joined feed of the
  read is shared. No writing is enumerated.
* `Policy.shares_read`: a policy with such a rule admits the read under the
  shape test, every feed of the read being joined.

Placement is part of the comparison: both sides are placed before they are
dropped and collapsed, so the hypothesis is on the placed forms. Renaming
(the givens named apart, labels chosen differently) is checked on the
vectors, not proved (`docs/tiers.md`, T15b).
-/
namespace JinagaSpec

theorem Specification.collapsed_given (s : Specification) : s.collapsed.given = s.given := by
  simp [Specification.collapsed, Specification.collapse_given, withDistinctLabels_eq]

/-- **The rule that shares a read establishes its feeds**: when a placeable
rule's share specification has the read's form, every feed of the read that
is joined and canonical is shared by the rule. -/
theorem Rule.shares_read {R : Rule} {s : Specification} (hp : R.isPlaceable = true)
    (hR : R.share.feedForm = s.feedForm) {f : Specification} (hf : f ∈ s.feedForm.feeds)
    (hj : isJoined f = true) (hc : f.canonical = true) : R.shares f = true :=
  Rule.shares_iff.2 ⟨f, List.mem_filter.2 ⟨by rw [Rule.cut_of_placeable hp, hR]; exact hf, hj⟩, by
    simp only [Specification.equivalent, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨_, correspondences_refl hc⟩⟩

/-- A specification whose descendants are well formed and whose givens are
named once has canonical feeds, collapsed. -/
theorem Specification.feeds_canonical {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) : ∀ f ∈ s.collapsed.feeds, f.canonical = true :=
  dependentFeeds_canonical_renamed (Specification.collapsed_wellFormed hwf) (s.collapsed_given ▸ hg)

/-- A specification whose descendants are well formed and whose givens are
named once is apart once collapsed, and renaming it again changes nothing. -/
theorem Specification.collapsed_apart {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) : withDistinctLabels s.collapsed = s.collapsed ∧ s.collapsed.Apart := by
  have hd := Specification.collapse_distinct (withDistinctLabels_distinct s)
  have hw := Specification.collapsed_wellFormed hwf
  exact ⟨withDistinctLabels_eq_self_of_wellFormed hw hd, hw, hd, by rwa [Specification.collapsed_given]⟩

/-- **The feeds of a writing**: each joined feed of a collapsed read has a
joined partner of the same key among the feeds of any collapsed writing of
it (`dependentFeeds_reorders`, `isJoined_levelRel`, `readKey_levelRel`). -/
theorem Specification.feeds_reorders {s t : Specification} (hs : ∀ d ∈ s.descendants, WellFormed d)
    (ht : ∀ d ∈ t.descendants, WellFormed d) (hg : (s.given.map (·.name)).Nodup)
    (h : s.collapsed.Reorders t.collapsed) :
    ∀ f ∈ s.collapsed.feeds, ∃ f' ∈ t.collapsed.feeds, isJoined f' = isJoined f ∧ f'.readKey = f.readKey := by
  have hg' : (t.given.map (·.name)).Nodup := by
    rwa [← t.collapsed_given, ← h.1, Specification.collapsed_given]
  obtain ⟨es, as⟩ := Specification.collapsed_apart hs hg
  obtain ⟨et, at'⟩ := Specification.collapsed_apart ht hg'
  simp only [Specification.feeds, es, et]
  intro f hf
  obtain ⟨F, F', rfl, hF', hr⟩ := dependentFeeds_reorders as at' h f hf
  rw [← h.1] at hF'
  exact ⟨_, hF', (isJoined_levelRel hr).symm,
    (readKey_levelRel hr (dependentFeeds_canonical as _ hf) (dependentFeeds_canonical at' _ (h.1 ▸ hF'))).symm⟩

/-- **The rule that shares a read in another order establishes its feeds**:
for a placeable rule whose share, placed, its fact, field and hash
projections dropped and collapsed, is the read so placed, dropped and
collapsed in another order (`Reorders`), both placed forms well formed and
the read's givens named once, every joined feed of the read is shared. No
writing is enumerated. -/
theorem Rule.shares_read_reorders {R : Rule} {s : Specification} (hp : R.isPlaceable = true)
    (hR : s.placeGivens.erase.collapsed.Reorders R.share.placeGivens.erase.collapsed)
    (hs : ∀ d ∈ s.placeGivens.descendants, WellFormed d) (ht : ∀ d ∈ R.share.placeGivens.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) :
    ∀ f ∈ s.feedForm.feeds, isJoined f = true → R.shares f = true := fun f hf hj => by
  have he : ∀ t : Specification, t.placeGivens.erase.collapsed.feeds = t.feedForm.feeds := fun t => by
    rw [Specification.collapsed_erase, Specification.feeds_erase, Specification.feedForm]
  rw [← he] at hf
  obtain ⟨f', hf', hj', hk⟩ := Specification.feeds_reorders (Specification.wellFormed_erase hs)
    (Specification.wellFormed_erase ht) (by simpa [Specification.erase, Specification.placeGivens_given] using hg) hR f hf
  rw [he] at hf'
  have hg' : (R.share.placeGivens.given.map (·.name)).Nodup := by
    have := hR.1
    simp only [Specification.collapsed_given, Specification.erase, Specification.placeGivens_given] at this ⊢
    rwa [← this]
  rw [R.shares_readKey hk.symm]
  exact Rule.shares_read hp rfl hf' (hj' ▸ hj) (Specification.feeds_canonical ht hg' f' hf')

/-- **A policy admits a read that a rule shares in another order**, under
the shape test, when every feed of the read is joined. -/
theorem Policy.shares_read {P : Policy} {R : Rule} (hR : R ∈ P.rules) (hp : R.isPlaceable = true) {p : Proof}
    (hs : p.spec.placeGivens.erase.collapsed.Reorders R.share.placeGivens.erase.collapsed)
    (hwf : ∀ d ∈ p.spec.placeGivens.descendants, WellFormed d)
    (ht : ∀ d ∈ R.share.placeGivens.descendants, WellFormed d) (hg : (p.spec.given.map (·.name)).Nodup)
    (hne : p.feeds ≠ []) (hj : ∀ f ∈ p.feeds, isJoined f.spec = true) : P.shares p = true := by
  simp only [Policy.shares, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    List.any_eq_true]
  refine ⟨hne, fun q hq => ⟨R, hR, ?_⟩⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
  exact Rule.shares_read_reorders hp hs hwf ht hg f hf (hj _ hq)

/-- **A bound read that a rule shares in another order is admitted** under
the shape test: `Proof.bound` checks that every feed of the read is joined
(`Specification.isBindable`), and its placed form well formed. -/
theorem Policy.shares_bound {P : Policy} {R : Rule} (hR : R ∈ P.rules) (hp : R.isPlaceable = true) {p : Proof}
    (hs : p.spec.placeGivens.erase.collapsed.Reorders R.share.placeGivens.erase.collapsed) (hb : p.bound = true)
    (ht : ∀ d ∈ R.share.placeGivens.descendants, WellFormed d) (hg : (p.spec.given.map (·.name)).Nodup)
    (hne : p.feeds ≠ []) : P.shares p = true := by
  simp only [Proof.bound, Specification.isBindable, Bool.and_eq_true, List.all_eq_true] at hb
  refine Policy.shares_read hR hp hs ((isWellFormedDeep_iff _).1 hb.2.1.1.1.2) ht hg hne fun q hq => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
  exact hb.2.2 f hf

end JinagaSpec
