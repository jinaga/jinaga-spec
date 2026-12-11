import JinagaSpec.Proofs.DependentCover
import JinagaSpec.Proofs.ReadClass

/-!
# The dependent feeds of a read written again (jinaga-spec#156)

A read apart and any writing of it apart (`Specification.Reorders`: the
matches of every level and the conditions of every match, at every depth, in
another order; apartness keeps each match after those it names) have related dependent
feeds (`dependentFeeds_reorders`): each feed of one has a partner in the
other, of the same givens, whose matches have the same unknowns and path
conditions, and the same existential conditions, each written again. So the
two are one established feed whenever both are canonical
(`readKey_levelRel`), and the reads' dependent feeds have the same
keys (`dependentReadKeys_reorders`).
-/
namespace JinagaSpec

theorem walksSuccessor_iff (F : List Match) : walksSuccessor F = true ↔
    ∃ m ∈ F, ∃ pc, Condition.path pc ∈ m.conditions ∧ pc.rolesLeft.isEmpty = false := by
  simp only [walksSuccessor, List.any_eq_true]
  refine exists_congr fun m => and_congr_right fun _ => ⟨fun ⟨c, hc, h⟩ => ?_, fun ⟨pc, hc, h⟩ => ⟨_, hc, by simp [h]⟩⟩
  cases c with
  | path pc => exact ⟨pc, hc, by simpa using h⟩
  | existential => simp at h

/-- Feeds with related matches walk a successor edge alike. -/
theorem walksSuccessor_rel {F F' : List Match} (h : Both (PathRel id) F F') : walksSuccessor F = walksSuccessor F' := by
  have key : ∀ {F F' : List Match}, Both (PathRel id) F F' → walksSuccessor F = true → walksSuccessor F' = true :=
    fun h hw => by
      obtain ⟨m, hm, pc, hc, hpc⟩ := (walksSuccessor_iff _).1 hw
      obtain ⟨m', hm', hr⟩ := h.1 m hm
      exact (walksSuccessor_iff _).2 ⟨m', hm', pc, by simpa using hr.2.1 pc hc, hpc⟩
  have hs : Both (PathRel id) F' F := h.symm.mono fun _ _ => pathRel_symm
  cases hw : walksSuccessor F
  · cases hw' : walksSuccessor F'
    · rfl
    · exact absurd (key hs hw') (by simp [hw])
  · exact (key h hw).symm

theorem Specification.Reorders.symm {s t : Specification} (h : s.Reorders t) : t.Reorders s :=
  ⟨h.1.symm, reorders_corr.2 (reorders_corr.1 h.2.1).rmSymm, reordersProjection_symm _ _ h.2.2⟩

mutual
  theorem reordersProjection_trans : ∀ p p' p'', ReordersProjection p p' → ReordersProjection p' p'' →
      ReordersProjection p p''
    | .fact _, .fact _, .fact _, h, h' => by simp only [ReordersProjection] at h h' ⊢; exact h.trans h'
    | .composite cs, .composite cs', .composite cs'', h, h' => by
      simp only [ReordersProjection] at h h' ⊢; exact reordersComponents_trans cs cs' cs'' h h'
    | .fact _, .composite _, _, h, _ | .composite _, .fact _, _, h, _ => by simp [ReordersProjection] at h
    | .fact _, .fact _, .composite _, _, h | .composite _, .composite _, .fact _, _, h => by
      simp [ReordersProjection] at h

  theorem reordersComponents_trans : ∀ cs cs' cs'', ReordersComponents cs cs' → ReordersComponents cs' cs'' →
      ReordersComponents cs cs''
    | [], [], [], _, _ => by simp [ReordersComponents]
    | [], c :: _, _, h, _ | c :: _, [], _, h, _ => by cases c <;> simp [ReordersComponents] at h
    | _ :: _, c :: _, [], _, h => by cases c <;> simp [ReordersComponents] at h
    | c :: cs, c' :: cs', c'' :: cs'', h, h' => by
      cases c <;> cases c' <;> cases c'' <;> simp only [ReordersComponents] at h h' ⊢ <;>
        first
        | exact h.elim
        | exact h'.elim
        | exact ⟨h.1.trans h'.1, reordersComponents_trans cs cs' cs'' h.2 h'.2⟩
        | exact ⟨h.1.trans h'.1, reorders_corr.2 ((reorders_corr.1 h.2.1).trans (reorders_corr.1 h'.2.1) |>.mono
              fun _ _ ⟨y, h1, h2⟩ => rm_trans _ y _ h1 h2),
            reordersProjection_trans _ _ _ h.2.2.1 h'.2.2.1, reordersComponents_trans cs cs' cs'' h.2.2.2 h'.2.2.2⟩
end

theorem Specification.Reorders.trans {s t u : Specification} (h : s.Reorders t) (h' : t.Reorders u) : s.Reorders u :=
  ⟨h.1.trans h'.1, reorders_corr.2 ((reorders_corr.1 h.2.1).trans (reorders_corr.1 h'.2.1) |>.mono
      fun _ _ ⟨y, h1, h2⟩ => rm_trans _ y _ h1 h2), reordersProjection_trans _ _ _ h.2.2 h'.2.2⟩

theorem Specification.isReorderOf_iff {s t : Specification} : s.isReorderOf t = true ↔ s.Reorders t := by
  rw [Specification.isReorderOf, beq_iff_eq]
  refine ⟨fun h => ?_, fun h => by rw [Specification.sorted_reorders h]⟩
  exact s.reorders_sorted.trans (specKey_inj h ▸ t.reorders_sorted.symm)

theorem hygiene_paths {s : Specification} (hs : s.Apart) {x : List Match × Projection} (hx : x ∈ s.projection.paths)
    {B : List Match} (hB : B ∈ levelComp s.matchList) : Hygiene (s.given.map (·.name)) B [x.1] := by
  have hd := mem_descendants hx
  simpa using hygiene_comp (hygiene_top (hs.1 _ hd) (hs.2.1 _ hd)) hB

theorem hygiene_level {s : Specification} (hs : s.Apart) : Hygiene (s.given.map (·.name)) [] [s.matchList] := by
  have hd := mem_descendants (s := s) (mem_paths.2 (.inl rfl))
  simpa using hygiene_top (hs.1 _ hd) (hs.2.1 _ hd)

/-- **The dependent feeds do not depend on the writing** (jinaga-spec#156):
each dependent feed of a read apart has a partner among the dependent feeds
of any writing of it apart (its matches and conditions, at every depth, in
another order): a feed of the same givens whose matches have the same
unknowns and path conditions, and the same existential conditions, each
written again (`LevelRel id`). -/
theorem dependentFeeds_reorders {s t : Specification} (hs : s.Apart) (ht : t.Apart) (h : s.Reorders t) :
    ∀ f ∈ dependentFeeds s, ∃ F F', f = asFeed s.given F ∧ asFeed t.given F' ∈ dependentFeeds t ∧ LevelRel id F F' := by
  intro f hf
  simp only [dependentFeeds, buildFeedsBy, feedsOf, List.mem_filter, List.mem_map] at hf
  obtain ⟨⟨F, hF, rfl⟩, htr⟩ := hf
  obtain ⟨F', hF', hr⟩ := levelFeeds_corr (reorders_corr.1 h.2.1) (hygiene_level hs) (hygiene_level ht)
    (levelRel_of_corr .nil) (fun B hB B' hB' hrB => by
      simpa using projectionFeeds_corr _ _ B B' _ _ h.2.2 hrB (fun x hx => hygiene_paths hs hx hB)
        (fun x hx => hygiene_paths ht hx hB')) F hF
  refine ⟨F, F', rfl, List.mem_filter.2 ⟨List.mem_map_of_mem hF', ?_⟩, hr⟩
  rw [← htr]; exact (walksSuccessor_rel hr.paths).symm

theorem asFeed_usedGiven (g : List Label) (F : List Match) : (asFeed g F).usedGiven = usedGivens g F := by
  simp [Specification.usedGiven, asFeed, usedGivens, List.filter_filter]

/-- **Related feeds of the same givens are one established feed**, when both
are canonical: they have the same key. -/
theorem readKey_levelRel {g : List Label} {F F' : List Match} (h : LevelRel id F F')
    (hc : (asFeed g F).canonical = true) (hc' : (asFeed g F').canonical = true) :
    (asFeed g F).readKey = (asFeed g F').readKey := by
  let e : List Match → Specification := fun F => { given := g, matchList := F, projection := .composite [] }
  have he : ∀ F, (asFeed g F).canonical = (e F).canonical ∧ (asFeed g F).feedKey = (e F).feedKey := fun F => by
    have hu := asFeed_usedGiven g F
    simp only [asFeed, Specification.usedGiven] at hu
    simp [Specification.canonical, Specification.feedKey, Specification.form, Specification.usedGiven, e, asFeed, hu]
    rfl
  have h1 := (he F).1.symm.trans hc; have h2 := (he F').1.symm.trans hc'
  have hs := Specification.sameFeed_of_levelRel h1 h2 rfl h
  have hk := (Specification.feedKey_eq_iff h1 h2).2 hs
  have hu : usedGivens g F = usedGivens g F' := hs.2.2.1
  simp only [Specification.readKey, hc, hc', ite_true, (he F).2, (he F').2, hk]
  simp [asFeed, hu]

/-- **Every feed of a read apart, cut at what each condition depends on or at
what its own paths need, is canonical**: it binds each label once, at any
depth, none a given it uses, names only labels in scope, and the givens it
uses have distinct names. -/
theorem cutFeeds_canonical {dep : Cutting} (hdep : dep ≠ .written) {s : Specification} (hs : s.Apart) :
    ∀ f ∈ buildFeedsBy dep s, f.canonical = true := by
  intro f hf
  simp only [buildFeedsBy, feedsOf, List.mem_filter, List.mem_map] at hf
  obtain ⟨⟨F, hF, rfl⟩, -⟩ := hf
  obtain ⟨-, -, -, hsc, hD⟩ := cut_partner hdep hs.1 hs.2.1 F hF
  have hnd : (declaredMatches F).Nodup := by simpa using hD.nodup
  have ho : ∀ x ∈ declaredMatches F, x ∉ s.given.map (·.name) := fun x hx => hD.ordinary x (by simpa using hx)
  have hsub : ((usedGivens s.given F).map (·.name)).Sublist (s.given.map (·.name)) := List.filter_sublist.map _
  simp only [Specification.canonical, asFeed_usedGiven, bindsOnceDeep, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  refine ⟨hs.2.2.sublist hsub, ⟨hnd, fun x hx hu => ho x hx (hsub.subset hu)⟩, ?_⟩
  refine isScopedMatches_complete _ _ (scopedMatches_shrink F _ _ hsc fun x hx hxG => ?_)
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hxG
  refine List.mem_map_of_mem (List.mem_filter.2 ⟨hl, ?_⟩)
  simpa using used_free hx (fun hd => ho _ hd hxG) List.not_mem_nil

/-- **Every dependent feed of a read apart is canonical.** -/
theorem dependentFeeds_canonical {s : Specification} (hs : s.Apart) : ∀ f ∈ dependentFeeds s, f.canonical = true :=
  cutFeeds_canonical (by decide) hs

/-- **Every feed of a read apart cut at what each condition's own paths need
is canonical** (jinaga-spec#165 T16). -/
theorem ownFeeds_canonical {s : Specification} (hs : s.Apart) : ∀ f ∈ ownFeeds s, f.canonical = true :=
  cutFeeds_canonical (by decide) hs

/-- **A read written again has the same dependent feed keys**, as a set. -/
theorem dependentReadKeys_reorders {s t : Specification} (hs : s.Apart) (ht : t.Apart) (h : s.Reorders t) (k) :
    k ∈ (dependentFeeds s).map Specification.readKey ↔ k ∈ (dependentFeeds t).map Specification.readKey := by
  have one : ∀ {s t : Specification}, s.Apart → t.Apart → s.Reorders t →
      k ∈ (dependentFeeds s).map Specification.readKey → k ∈ (dependentFeeds t).map Specification.readKey :=
    fun hs ht h hk => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hk
      obtain ⟨F, F', rfl, hF', hr⟩ := dependentFeeds_reorders hs ht h _ hf
      refine List.mem_map.2 ⟨_, hF', ?_⟩
      rw [← h.1]
      exact (readKey_levelRel hr (dependentFeeds_canonical hs _ hf)
        (by rw [h.1]; exact dependentFeeds_canonical ht _ hF')).symm
  exact ⟨one hs ht h, one ht hs h.symm⟩

/-- **Every feed cut at what each condition depends on or at what its own
paths need binds each of its labels once**, under `buildFeeds_nodup`'s
hypotheses. -/
theorem cutFeeds_nodup {dep : Cutting} (hdep : dep ≠ .written) {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) : ∀ f ∈ buildFeedsBy dep s, (names f.matchList).Nodup := by
  intro f hf
  obtain ⟨F, hF, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hf).1
  obtain ⟨-, -, -, -, hD⟩ := cut_partner hdep hwf hd F hF
  exact nodup_within (names_within_declared F) (by simpa using hD.nodup)

/-- **Every dependent feed binds each of its labels once.** -/
theorem dependentFeeds_nodup {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) : ∀ f ∈ dependentFeeds s, (names f.matchList).Nodup :=
  cutFeeds_nodup (by decide) hwf hd

/-- **Every feed cut at what each condition's own paths need binds each of
its labels once** (jinaga-spec#165 T16). -/
theorem ownFeeds_nodup {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) : ∀ f ∈ ownFeeds s, (names f.matchList).Nodup :=
  cutFeeds_nodup (by decide) hwf hd

/-! ## The read renamed first, as a port builds its feeds -/

theorem dependentFeeds_nodup_renamed {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d) :
    ∀ f ∈ dependentFeeds (withDistinctLabels s), (names f.matchList).Nodup :=
  dependentFeeds_nodup (withDistinctLabels_descendants_wellFormed hwf) (withDistinctLabels_distinct s)

theorem dependentFeeds_canonical_renamed {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) : ∀ f ∈ dependentFeeds (withDistinctLabels s), f.canonical = true :=
  dependentFeeds_canonical (withDistinctLabels_apart hwf hg)

theorem dependentFeeds_cover_renamed {g : Graph} {B : List Fact} {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) (hf : Fresh g B)
    {env : Env} (henv : Settled B env) (hgiv : ∀ l ∈ s.given, g.has env l = true)
    (hdel : ∀ id ∈ deliver (dependentFeeds (withDistinctLabels s)) (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r := fun r => by
  rw [← withDistinctLabels_reads hwf, ← withDistinctLabels_reads hwf]
  exact dependentFeeds_cover (withDistinctLabels_descendants_wellFormed hwf) (withDistinctLabels_distinct s)
    (withDistinctLabels_rooted hr) hf henv hgiv hdel r

end JinagaSpec
