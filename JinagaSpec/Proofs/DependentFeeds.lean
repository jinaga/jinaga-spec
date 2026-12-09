import JinagaSpec.Proofs.Dependent
import JinagaSpec.Proofs.ReadClass

/-!
# The dependent feeds of a read written again (jinaga-spec#156)

A read apart and any writing of it apart (`Specification.Reorders`: the
matches of every level and the conditions of every match, at every depth, in
another order, each match still after those it names) have related dependent
feeds (`dependentFeeds_reorders`): each feed of one has a partner in the
other, of the same givens, whose matches have the same unknowns and path
conditions, and the same existential conditions, each written again. So the
two are one established feed whenever both are canonical
(`dependentFeeds_readKey`), and the reads' dependent feeds have the same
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

theorem Specification.reorders_symm {s t : Specification} (h : s.Reorders t) : t.Reorders s :=
  ⟨h.1.symm, reorders_corr.2 (reorders_corr.1 h.2.1).rmSymm, reordersProjection_symm _ _ h.2.2⟩

theorem hygiene_paths {s : Specification} (hs : s.Apart) {x : List Match × Projection} (hx : x ∈ s.projection.paths)
    {B : List Match} (hB : B ∈ levelComp s.matchList) : Hygiene (s.given.map (·.name)) B [x.1] := by
  have hd : ({ given := s.given, matchList := s.matchList ++ x.1, projection := x.2 } : Specification) ∈ s.descendants :=
    List.mem_map_of_mem hx
  simpa using hygiene_comp (hygiene_top (hs.1 _ hd) (hs.2.1 _ hd)) hB

theorem hygiene_level {s : Specification} (hs : s.Apart) : Hygiene (s.given.map (·.name)) [] [s.matchList] := by
  have hd : ({ given := s.given, matchList := s.matchList ++ [], projection := s.projection } : Specification) ∈
      s.descendants := List.mem_map_of_mem (mem_paths.2 (.inl rfl))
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

/-- **A read written again has the same dependent feed keys**, as a set, when
the dependent feeds of both are canonical. -/
theorem dependentReadKeys_reorders {s t : Specification} (hs : s.Apart) (ht : t.Apart) (h : s.Reorders t)
    (hc : ∀ f ∈ dependentFeeds s, f.canonical = true) (hc' : ∀ f ∈ dependentFeeds t, f.canonical = true) (k) :
    k ∈ (dependentFeeds s).map Specification.readKey ↔ k ∈ (dependentFeeds t).map Specification.readKey := by
  have one : ∀ {s t : Specification}, s.Apart → t.Apart → s.Reorders t → (∀ f ∈ dependentFeeds s, f.canonical = true) →
      (∀ f ∈ dependentFeeds t, f.canonical = true) →
      k ∈ (dependentFeeds s).map Specification.readKey → k ∈ (dependentFeeds t).map Specification.readKey :=
    fun hs ht h hc hc' hk => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hk
      obtain ⟨F, F', rfl, hF', hr⟩ := dependentFeeds_reorders hs ht h _ hf
      refine List.mem_map.2 ⟨_, hF', ?_⟩
      rw [← h.1]
      exact (readKey_levelRel hr (hc _ hf) (by rw [h.1]; exact hc' _ hF')).symm
  exact ⟨one hs ht h hc hc', one ht hs (Specification.reorders_symm h) hc' hc⟩

end JinagaSpec
