import JinagaSpec.Proofs.DependentFeeds
import JinagaSpec.Proofs.Joined
import JinagaSpec.Proofs.CanonWriting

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
  condition depends on is shared.
* `Rule.dependentShares_read_reorders`: the same for a rule whose share,
  its fact, field and hash projections dropped and collapsed, is the read so
  dropped and collapsed in another order (`Reorders`), both well formed and
  the read's givens named once. No writing is enumerated: the
  rule's own dependent cut has a joined partner of each joined dependent feed
  of the read, of the same key (`Specification.dependentCut_reorders`, from
  `dependentFeeds_reorders`, `readKey_levelRel` and `isJoined_levelRel`).
* `Policy.dependentShares_read`: a policy with such a rule admits the read
  under the candidate pair, every dependent feed of the read being joined.
* `Rule.dependentFeeds_erase`: the rule's dependent feeds ignore its fact,
  field and hash projections, which today's rule side erases by normalizing.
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

/-- Whether a rule shares a feed under the candidate reads only its key. -/
theorem Rule.dependentShares_readKey (R : Rule) {f f' : Specification} (h : f.readKey = f'.readKey) :
    R.dependentShares f = R.dependentShares f' := by
  rw [Bool.eq_iff_iff, Rule.dependentShares_iff, Rule.dependentShares_iff]
  simp only [Specification.equivalent, Specification.correspondences_readKey h]

/-- A specification whose descendants are well formed and whose givens are
named once is apart once collapsed, and renaming it again changes nothing. -/
theorem Specification.collapsed_apart {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) : withDistinctLabels s.collapsed = s.collapsed ∧ s.collapsed.Apart := by
  have hd := Specification.collapse_distinct (withDistinctLabels_distinct s)
  have hw := Specification.collapsed_wellFormed hwf
  exact ⟨withDistinctLabels_eq_self_of_wellFormed hw hd, hw, hd, by rwa [Specification.collapsed_given]⟩

/-- **The dependent cut of a writing**: each joined dependent feed of a
read has a joined partner of the same key among the dependent feeds of any
writing of it (`dependentFeeds_reorders`, `isJoined_levelRel`,
`readKey_levelRel`). -/
theorem Specification.dependentCut_reorders {s t : Specification} (hs : ∀ d ∈ s.descendants, WellFormed d)
    (ht : ∀ d ∈ t.descendants, WellFormed d) (hg : (s.given.map (·.name)).Nodup)
    (h : s.collapsed.Reorders t.collapsed) :
    ∀ f ∈ s.collapsed.dependentCut, ∃ f' ∈ t.collapsed.dependentCut,
      isJoined f' = isJoined f ∧ f'.readKey = f.readKey := by
  have hg' : (t.given.map (·.name)).Nodup := by
    rwa [← t.collapsed_given, ← h.1, Specification.collapsed_given]
  obtain ⟨es, as⟩ := Specification.collapsed_apart hs hg
  obtain ⟨et, at'⟩ := Specification.collapsed_apart ht hg'
  simp only [Specification.dependentCut, es, et]
  intro f hf
  obtain ⟨F, F', rfl, hF', hr⟩ := dependentFeeds_reorders as at' h f hf
  rw [← h.1] at hF'
  exact ⟨_, hF', (isJoined_levelRel hr).symm,
    (readKey_levelRel hr (dependentFeeds_canonical as _ hf) (dependentFeeds_canonical at' _ (h.1 ▸ hF'))).symm⟩

/-- The dependent cut ignores fact, field and hash projections. -/
theorem Specification.dependentCut_erase (s : Specification) : s.erase.collapsed.dependentCut = s.collapsed.dependentCut := by
  simp only [Specification.dependentCut, Specification.collapsed_erase, withDistinctLabels_erase, buildFeedsBy_erase]

/-- **The candidate rule side ignores fact, field and hash projections**, as
today's does by normalizing: a rule whose share has them dropped has the same
dependent feeds. -/
theorem Rule.dependentFeeds_erase (R : Rule) :
    ({ R with share := R.share.erase } : Rule).dependentFeeds = R.dependentFeeds := by
  simp only [Rule.dependentFeeds, Specification.dependentCut_erase]

/-- **The rule that shares a read in another order establishes its
dependent feeds**: for a rule whose share, its fact, field and hash
projections dropped and collapsed, is the read so dropped and collapsed in
another order (`Reorders`), both well formed and the read's givens named
once, every joined dependent feed of the read is shared. No writing is
enumerated. -/
theorem Rule.dependentShares_read_reorders {R : Rule} {s : Specification}
    (hR : s.erase.collapsed.Reorders R.share.erase.collapsed)
    (hs : ∀ d ∈ s.descendants, WellFormed d) (ht : ∀ d ∈ R.share.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) :
    ∀ f ∈ s.collapsed.dependentCut, isJoined f = true → R.dependentShares f = true := fun f hf hj => by
  rw [← s.dependentCut_erase] at hf
  obtain ⟨f', hf', hj', hk⟩ :=
    Specification.dependentCut_reorders (Specification.wellFormed_erase hs) (Specification.wellFormed_erase ht) hg hR f hf
  rw [Specification.dependentCut_erase] at hf'
  have hg' : (R.share.erase.given.map (·.name)).Nodup := by
    rwa [← R.share.erase.collapsed_given, ← hR.1, Specification.collapsed_given]
  rw [R.dependentShares_readKey hk.symm]
  exact Rule.dependentShares_read rfl hf' (hj' ▸ hj) (Specification.dependentCut_canonical ht hg' f' hf')

/-- **A policy admits a read that a rule shares in another order**, under
the candidate pair, when every dependent feed of the read is joined. -/
theorem Policy.dependentShares_read {P : Policy} {R : Rule} (hR : R ∈ P.rules) {p : Proof}
    (hs : p.spec.erase.collapsed.Reorders R.share.erase.collapsed) (hwf : ∀ d ∈ p.spec.descendants, WellFormed d)
    (ht : ∀ d ∈ R.share.descendants, WellFormed d) (hg : (p.spec.given.map (·.name)).Nodup)
    (hne : p.dependentFeeds ≠ []) (hj : ∀ f ∈ p.dependentFeeds, isJoined f.spec = true) : P.dependentShares p = true := by
  simp only [Policy.dependentShares, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    List.any_eq_true]
  refine ⟨hne, fun q hq => ⟨R, hR, ?_⟩⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
  exact Rule.dependentShares_read_reorders hs hwf ht hg f hf (hj _ hq)

end JinagaSpec
