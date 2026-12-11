import JinagaSpec.Proofs.DependentFeeds
import JinagaSpec.Proofs.Joined
import JinagaSpec.Proofs.CanonWriting

/-!
# The rule that shares a read (jinaga-spec#165 T13, T15)

A read and a rule are both cut from their placed, collapsed form
(`Specification.feedForm`) at what each condition depends on; a rule keeps
the joined feeds of its cut (`Rule.feeds`). Proved here:

* `Rule.shares_read`: **the rule that shares a read establishes its feeds**:
  for a rule that can be cut (`Rule.isCuttable`) whose share specification
  has the read's form, every joined, canonical feed of the read is shared.
* `Specification.feeds_reorders`: each joined feed of a collapsed read has a
  joined partner of the same key among the feeds of any collapsed writing of
  it in another order (`Reorders`), both well formed and the read's givens
  named once (`dependentFeeds_reorders`, `readKey_levelRel`,
  `isJoined_levelRel`).
* `Rule.shares_read_reorders`: **the rule that shares a read in another
  order establishes its feeds**: for a rule that can be cut
  (`Rule.isCuttable`) whose share, placed, its fact, field and hash
  projections dropped and collapsed, is the read so
  placed, dropped and collapsed in another order, every joined feed of the
  read is shared. No writing is enumerated.
* `Policy.shares_read`: a policy with such a rule admits the read under the
  shape test, every feed of the read being joined.

Each of the first three holds of any cut but the written one: a rule's
feeds so cut (`Rule.feedsBy`, `Rule.feeds` the dependent cut's) share the
read's feeds so cut (`Rule.sharesBy_read`, `Specification.feedsBy_reorders`,
`Rule.sharesBy_read_reorders`), so the own-paths cut's rule side
(jinaga-spec#165 T17) is a corollary of each (`Rule.ownShares_read`,
`Rule.ownShares_read_reorders`).

Placement is part of the comparison: both sides are placed before they are
dropped and collapsed, so the hypothesis is on the placed forms. Renaming
(the givens named apart, labels chosen differently) is checked on the
vectors, not proved (`docs/tiers.md`, T15b).
-/
namespace JinagaSpec

theorem Specification.collapsed_given (s : Specification) : s.collapsed.given = s.given := by
  simp [Specification.collapsed, Specification.collapse_given, withDistinctLabels_eq]

/-- **A rule's feeds cut by `dep`**: each joined feed of its share's feed
form so cut, none when the share cannot be cut. `Rule.feeds` is the
dependent cut's (`Rule.feedsBy_dependent`), and the established vectors'
`ownReadAdmitted` reads the own-paths cut's (jinaga-spec#165 T16). -/
def Rule.feedsBy (dep : Cutting) (R : Rule) : List Specification :=
  (if R.isCuttable then buildFeedsBy dep (withDistinctLabels R.share.feedForm) else []).filter isJoined

theorem Rule.feedsBy_dependent (R : Rule) : R.feedsBy .dependent = R.feeds := rfl

/-- **The rule that shares a read establishes its feeds**, cut by any cut:
when a cuttable rule's share specification has the read's form, every feed
of the read that is joined and canonical is shared by the rule. -/
theorem Rule.sharesBy_read {dep : Cutting} {R : Rule} {s : Specification} (hp : R.isCuttable = true)
    (hR : R.share.feedForm = s.feedForm) {f : Specification} (hf : f ∈ buildFeedsBy dep (withDistinctLabels s.feedForm))
    (hj : isJoined f = true) (hc : f.canonical = true) : sharesIn (establish (R.feedsBy dep)) f = true :=
  sharesIn_establish_iff.2 ⟨f, List.mem_filter.2 ⟨by simp only [hp, ite_true, hR]; exact hf, hj⟩, by
    simp only [Specification.equivalent, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨_, correspondences_refl hc⟩⟩

/-- **The rule that shares a read establishes its feeds**: when a cuttable
rule's share specification has the read's form, every feed of the read that
is joined and canonical is shared by the rule. -/
theorem Rule.shares_read {R : Rule} {s : Specification} (hp : R.isCuttable = true)
    (hR : R.share.feedForm = s.feedForm) {f : Specification} (hf : f ∈ s.feedForm.feeds)
    (hj : isJoined f = true) (hc : f.canonical = true) : R.shares f = true :=
  Rule.sharesBy_read (dep := .dependent) hp hR hf hj hc

/-- **The rule cut at each condition's own paths that shares a read
establishes its own feeds** (jinaga-spec#165 T17). -/
theorem Rule.ownShares_read {R : Rule} {s : Specification} (hp : R.isCuttable = true)
    (hR : R.share.feedForm = s.feedForm) {f : Specification} (hf : f ∈ ownFeeds (withDistinctLabels s.feedForm))
    (hj : isJoined f = true) (hc : f.canonical = true) : sharesIn (establish (R.feedsBy .own)) f = true :=
  Rule.sharesBy_read hp hR hf hj hc

/-- A specification whose descendants are well formed and whose givens are
named once has canonical feeds, collapsed, cut by any cut but the written
one. -/
theorem Specification.feedsBy_canonical {dep : Cutting} (hdep : dep ≠ .written) {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hg : (s.given.map (·.name)).Nodup) :
    ∀ f ∈ buildFeedsBy dep (withDistinctLabels s.collapsed), f.canonical = true :=
  cutFeeds_canonical hdep (withDistinctLabels_apart (Specification.collapsed_wellFormed hwf) (s.collapsed_given ▸ hg))

/-- A specification whose descendants are well formed and whose givens are
named once has canonical feeds, collapsed. -/
theorem Specification.feeds_canonical {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) : ∀ f ∈ s.collapsed.feeds, f.canonical = true :=
  Specification.feedsBy_canonical (by decide) hwf hg

/-- A specification whose descendants are well formed and whose givens are
named once is apart once collapsed, and renaming it again changes nothing. -/
theorem Specification.collapsed_apart {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) : withDistinctLabels s.collapsed = s.collapsed ∧ s.collapsed.Apart := by
  have hd := Specification.collapse_distinct (withDistinctLabels_distinct s)
  have hw := Specification.collapsed_wellFormed hwf
  exact ⟨withDistinctLabels_eq_self_of_wellFormed hw hd, hw, hd, by rwa [Specification.collapsed_given]⟩

/-- **The feeds of a writing**, cut by any cut but the written one: each
joined feed of a collapsed read has a joined partner of the same key among
the feeds of any collapsed writing of it (`cutFeeds_reorders`,
`isJoined_levelRel`, `readKey_levelRel`). -/
theorem Specification.feedsBy_reorders {dep : Cutting} (hdep : dep ≠ .written) {s t : Specification}
    (hs : ∀ d ∈ s.descendants, WellFormed d) (ht : ∀ d ∈ t.descendants, WellFormed d) (hg : (s.given.map (·.name)).Nodup)
    (h : s.collapsed.Reorders t.collapsed) :
    ∀ f ∈ buildFeedsBy dep (withDistinctLabels s.collapsed), ∃ f' ∈ buildFeedsBy dep (withDistinctLabels t.collapsed),
      isJoined f' = isJoined f ∧ f'.readKey = f.readKey := by
  have hg' : (t.given.map (·.name)).Nodup := by
    rwa [← t.collapsed_given, ← h.1, Specification.collapsed_given]
  obtain ⟨es, as⟩ := Specification.collapsed_apart hs hg
  obtain ⟨et, at'⟩ := Specification.collapsed_apart ht hg'
  rw [es, et]
  intro f hf
  obtain ⟨F, F', rfl, hF', hr⟩ := cutFeeds_reorders hdep as at' h f hf
  rw [← h.1] at hF'
  exact ⟨_, hF', (isJoined_levelRel hr).symm,
    (readKey_levelRel hr (cutFeeds_canonical hdep as _ hf) (cutFeeds_canonical hdep at' _ (h.1 ▸ hF'))).symm⟩

/-- **The feeds of a writing**: each joined feed of a collapsed read has a
joined partner of the same key among the feeds of any collapsed writing of
it. -/
theorem Specification.feeds_reorders {s t : Specification} (hs : ∀ d ∈ s.descendants, WellFormed d)
    (ht : ∀ d ∈ t.descendants, WellFormed d) (hg : (s.given.map (·.name)).Nodup)
    (h : s.collapsed.Reorders t.collapsed) :
    ∀ f ∈ s.collapsed.feeds, ∃ f' ∈ t.collapsed.feeds, isJoined f' = isJoined f ∧ f'.readKey = f.readKey :=
  Specification.feedsBy_reorders (by decide) hs ht hg h

/-- **The rule that shares a read in another order establishes its feeds**,
cut by any cut but the written one: for a cuttable rule whose share, placed,
its fact, field and hash projections dropped and collapsed, is the read so
placed, dropped and collapsed in another order (`Reorders`), the read's
descendants well formed and its givens named once, every joined feed of the
read is shared. No writing is enumerated. -/
theorem Rule.sharesBy_read_reorders {dep : Cutting} (hdep : dep ≠ .written) {R : Rule} {s : Specification}
    (hp : R.isCuttable = true) (hR : s.placeGivens.erase.collapsed.Reorders R.share.placeGivens.erase.collapsed)
    (hs : ∀ d ∈ s.descendants, WellFormed d) (hg : (s.given.map (·.name)).Nodup) :
    ∀ f ∈ buildFeedsBy dep (withDistinctLabels s.feedForm), isJoined f = true →
      sharesIn (establish (R.feedsBy dep)) f = true := fun f hf hj => by
  have hs := wellFormed_placeGivens_descendants hs
  have ht := wellFormed_placeGivens_descendants ((isWellFormedDeep_iff _).1 (Bool.and_eq_true _ _ ▸ hp).1)
  have he : ∀ t : Specification, buildFeedsBy dep (withDistinctLabels t.placeGivens.erase.collapsed) =
      buildFeedsBy dep (withDistinctLabels t.feedForm) := fun t => by
    rw [Specification.collapsed_erase, withDistinctLabels_erase, buildFeedsBy_erase, Specification.feedForm]
  rw [← he] at hf
  obtain ⟨f', hf', hj', hk⟩ := Specification.feedsBy_reorders hdep (Specification.wellFormed_erase hs)
    (Specification.wellFormed_erase ht) (by simpa [Specification.erase, Specification.placeGivens_given] using hg) hR f hf
  rw [he] at hf'
  have hg' : (R.share.placeGivens.given.map (·.name)).Nodup := by
    have := hR.1
    simp only [Specification.collapsed_given, Specification.erase, Specification.placeGivens_given] at this ⊢
    rwa [← this]
  have hk' : ∀ e, f.equivalent e = f'.equivalent e := fun e => by
    simp only [Specification.equivalent, Specification.correspondences_readKey hk.symm]
  obtain ⟨e, he, hq⟩ := sharesIn_establish_iff.1
    (Rule.sharesBy_read hp rfl hf' (hj' ▸ hj) (Specification.feedsBy_canonical hdep ht hg' f' hf'))
  exact sharesIn_establish_iff.2 ⟨e, he, (hk' e).trans hq⟩

/-- **The rule that shares a read in another order establishes its feeds**:
for a cuttable rule whose share, placed, its fact, field and hash
projections dropped and collapsed, is the read so placed, dropped and
collapsed in another order (`Reorders`), the read's descendants well formed
and its givens named once, every joined feed of the read is shared. No
writing is enumerated. -/
theorem Rule.shares_read_reorders {R : Rule} {s : Specification} (hp : R.isCuttable = true)
    (hR : s.placeGivens.erase.collapsed.Reorders R.share.placeGivens.erase.collapsed)
    (hs : ∀ d ∈ s.descendants, WellFormed d) (hg : (s.given.map (·.name)).Nodup) :
    ∀ f ∈ s.feedForm.feeds, isJoined f = true → R.shares f = true :=
  Rule.sharesBy_read_reorders (by decide) hp hR hs hg

/-- **The rule cut at each condition's own paths that shares a read in
another order establishes its own feeds** (jinaga-spec#165 T17), under
`Rule.shares_read_reorders`' hypotheses. -/
theorem Rule.ownShares_read_reorders {R : Rule} {s : Specification} (hp : R.isCuttable = true)
    (hR : s.placeGivens.erase.collapsed.Reorders R.share.placeGivens.erase.collapsed)
    (hs : ∀ d ∈ s.descendants, WellFormed d) (hg : (s.given.map (·.name)).Nodup) :
    ∀ f ∈ ownFeeds (withDistinctLabels s.feedForm), isJoined f = true → sharesIn (establish (R.feedsBy .own)) f = true :=
  Rule.sharesBy_read_reorders (by decide) hp hR hs hg

/-- **A policy admits a read that a rule shares in another order**, under
the shape test, when every feed of the read is joined. -/
theorem Policy.shares_read {P : Policy} {R : Rule} (hR : R ∈ P.rules) (hp : R.isCuttable = true) {p : Proof}
    (hs : p.spec.placeGivens.erase.collapsed.Reorders R.share.placeGivens.erase.collapsed)
    (hwf : ∀ d ∈ p.spec.descendants, WellFormed d) (hg : (p.spec.given.map (·.name)).Nodup)
    (hne : p.feeds ≠ []) (hj : ∀ f ∈ p.feeds, isJoined f.spec = true) : P.shares p = true := by
  simp only [Policy.shares, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    List.any_eq_true]
  refine ⟨hne, fun q hq => ⟨R, hR, ?_⟩⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
  exact Rule.shares_read_reorders hp hs hwf hg f hf (hj _ hq)

/-- **A bound read that a rule shares in another order is admitted** under
the shape test: `Proof.bound` checks that every feed of the read is joined,
its givens named once and its descendants well formed
(`Specification.isBindable`). -/
theorem Policy.shares_bound {P : Policy} {R : Rule} (hR : R ∈ P.rules) (hp : R.isCuttable = true) {p : Proof}
    (hs : p.spec.placeGivens.erase.collapsed.Reorders R.share.placeGivens.erase.collapsed) (hb : p.bound = true)
    (hne : p.feeds ≠ []) : P.shares p = true := by
  obtain ⟨-, hwf, -, -, hj, hg⟩ := p.bound_iff.1 hb
  exact Policy.shares_read hR hp hs hwf hg hne fun q hq => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
    exact hj f hf

end JinagaSpec
