import JinagaSpec.Proofs.DependentFeeds

/-!
# The rule side of the dependent cut (jinaga-spec#165 T13)

A rule's dependent feeds (`Rule.dependentFeeds`) are its share specification
collapsed, cut at what each condition depends on, each feed kept when it is
joined (`isJoined`). Proved here:

* `Rule.dependentEstablished_spec`: every dependent established feed is a
  canonical, joined dependent feed of the rule, so no product is ever
  established; every canonical dependent feed is one of them.
* `Rule.dependentShares_iff`: the shape test over the dependent established
  feeds, as `Rule.shares_iff` is over the established ones.
* `Rule.dependentShares_read`: **the rule that shares a read establishes its
  dependent feeds**: for a rule whose share specification collapses to the
  read's, every joined, canonical feed of the read cut at what each
  condition depends on is shared. `Rule.dependentShares_read_apart` discharges
  canonicity for a read whose descendants are well formed and whose givens
  are named once.
* `Policy.dependentShares_read`: a policy with such a rule admits the read
  under the candidate pair, every dependent feed of the read being joined.
* `Specification.dependentCut_reorders`: the dependent cut of two
  specifications whose collapsed forms reorder each other has the same keys:
  no writing need be enumerated (`dependentReadKeys_reorders`).
-/
namespace JinagaSpec

/-- **The dependent established set**: each is a canonical, joined dependent
feed of the rule, and each canonical dependent feed of the rule is one of
them. -/
theorem Rule.dependentEstablished_spec (R : Rule) :
    (∀ e ∈ R.dependentEstablished, e ∈ R.share.collapsed.dependentCut ∧ isJoined e = true ∧ e.canonical = true) ∧
      ∀ f ∈ R.dependentFeeds, f.canonical = true → ∃ e ∈ R.dependentEstablished, e.SameFeed f := by
  refine ⟨fun e he => ?_, (establish_spec _).2.1⟩
  obtain ⟨hf, hc⟩ := (establish_spec _).1 e he
  exact ⟨(List.mem_filter.1 hf).1, (List.mem_filter.1 hf).2, hc⟩

/-- The shape test over the dependent established feeds: some joined
dependent feed of the rule is one with `f`. -/
theorem Rule.dependentShares_iff {R : Rule} {f : Specification} :
    R.dependentShares f = true ↔ ∃ f' ∈ R.dependentFeeds, f.equivalent f' = true :=
  sharesIn_establish_iff

/-- **The rule that shares a read establishes its dependent feeds**: when the
rule's share specification collapses to the read's, every feed of the read
cut at what each condition depends on that is joined and canonical is
shared by the rule. -/
theorem Rule.dependentShares_read {R : Rule} {s : Specification} (hR : R.share.collapsed = s.collapsed)
    {f : Specification} (hf : f ∈ s.collapsed.dependentCut) (hj : isJoined f = true) (hc : f.canonical = true) :
    R.dependentShares f = true :=
  Rule.dependentShares_iff.2 ⟨f, List.mem_filter.2 ⟨hR ▸ hf, hj⟩, by
    simp only [Specification.equivalent, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨_, correspondences_refl hc⟩⟩

theorem Specification.collapsed_given (s : Specification) : s.collapsed.given = s.given := by
  simp [Specification.collapsed, Specification.collapse_given, withDistinctLabels_eq]

/-- A read whose descendants are well formed and whose givens are named once
has canonical dependent feeds, collapsed. -/
theorem Specification.dependentCut_canonical {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) : ∀ f ∈ s.collapsed.dependentCut, f.canonical = true :=
  dependentFeeds_canonical_renamed (Specification.collapsed_wellFormed hwf) (s.collapsed_given ▸ hg)

theorem Rule.dependentShares_read_apart {R : Rule} {s : Specification} (hR : R.share.collapsed = s.collapsed)
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hg : (s.given.map (·.name)).Nodup) :
    ∀ f ∈ s.collapsed.dependentCut, isJoined f = true → R.dependentShares f = true := fun f hf hj =>
  Rule.dependentShares_read hR hf hj (Specification.dependentCut_canonical hwf hg f hf)

/-- **A policy with the rule that shares a read admits it, under the
candidate pair**: the read has a dependent feed, and every one is joined. -/
theorem Policy.dependentShares_read {P : Policy} {R : Rule} (hR : R ∈ P.rules) {p : Proof}
    (hs : R.share.collapsed = p.spec.collapsed) (hwf : ∀ d ∈ p.spec.descendants, WellFormed d)
    (hg : (p.spec.given.map (·.name)).Nodup) (hne : p.dependentFeeds ≠ [])
    (hj : ∀ f ∈ p.dependentFeeds, isJoined f.spec = true) : P.dependentShares p = true := by
  simp only [Policy.dependentShares, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    List.any_eq_true]
  refine ⟨hne, fun q hq => ⟨R, hR, ?_⟩⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
  exact Rule.dependentShares_read_apart hs hwf hg f hf (hj _ hq)

/-- **The dependent cut needs no writing enumerated**: two specifications
whose descendants are well formed and whose givens are named once, collapsed
to reorderings of each other, have dependent feeds of the same keys. -/
theorem Specification.dependentCut_reorders {s t : Specification} (hs : ∀ d ∈ s.descendants, WellFormed d)
    (ht : ∀ d ∈ t.descendants, WellFormed d) (hg : (s.given.map (·.name)).Nodup)
    (h : s.collapsed.Reorders t.collapsed) (k) :
    k ∈ s.collapsed.dependentCut.map Specification.readKey ↔ k ∈ t.collapsed.dependentCut.map Specification.readKey := by
  have apart : ∀ {x : Specification}, (∀ d ∈ x.descendants, WellFormed d) → (x.given.map (·.name)).Nodup →
      withDistinctLabels x.collapsed = x.collapsed ∧ x.collapsed.Apart := fun {x} hwf hg => by
    have hd := Specification.collapse_distinct (withDistinctLabels_distinct x)
    have hw := Specification.collapsed_wellFormed hwf
    exact ⟨withDistinctLabels_eq_self_of_wellFormed hw hd, hw, hd, by rwa [Specification.collapsed_given]⟩
  have hg' : (t.given.map (·.name)).Nodup := by
    rwa [← t.collapsed_given, ← h.1, Specification.collapsed_given]
  obtain ⟨es, as⟩ := apart hs hg
  obtain ⟨et, at'⟩ := apart ht hg'
  simp only [Specification.dependentCut, es, et]
  exact dependentReadKeys_reorders as at' h k

end JinagaSpec
