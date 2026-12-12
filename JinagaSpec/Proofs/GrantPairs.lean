import JinagaSpec.Content

/-!
# Cut G beside the dependent cut (jinaga-spec#165 T18b)

The walk yields as many feeds whatever the cut: a cut changes what a feed
holds, never where the walk goes. So `grantPairs` pairs each feed of cut G
with the dependent cut's feed at the same place (`grantPairs_fst`), which is
how a grant product is told from a product (`servedPair`).
-/
namespace JinagaSpec

mutual
  theorem levelFeeds_length (d1 d2 : Cutting) (k1 k2 : List Match → List (List Match))
      (hk : ∀ Q Q', (k1 Q).length = (k2 Q').length) :
      ∀ X X' P P' b b' ms, (levelFeeds d1 k1 X P b ms).length = (levelFeeds d2 k2 X' P' b' ms).length
    | _, _, P, P', _, _, [] => by simp only [levelFeeds]; exact hk P P'
    | X, X', P, P', b, b', m :: rest => by
      simp only [levelFeeds]
      exact negFeeds_length d1 d2 _ _ (fun Q Q' => levelFeeds_length d1 d2 k1 k2 hk X X' Q Q' _ _ rest) _ _ _ _ _
  termination_by _ _ _ _ _ _ ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  theorem negFeeds_length (d1 d2 : Cutting) (k1 k2 : List Match → List (List Match))
      (hk : ∀ Q Q', (k1 Q).length = (k2 Q').length) :
      ∀ c c' Q Q' negs, (negFeeds d1 k1 c Q negs).length = (negFeeds d2 k2 c' Q' negs).length
    | _, _, Q, Q', [] => by simp only [negFeeds]; exact hk Q Q'
    | c, c', Q, Q', ns :: rest => by
      simp only [negFeeds, List.length_cons, List.length_append, List.length_flatMap]
      congr 2
      · exact negFeeds_length d1 d2 k1 k2 hk _ _ _ _ rest
      · congr 1
        refine List.map_congr_left fun ⟨ns', h⟩ _ => ?_
        exact levelFeeds_length d1 d2 _ _ (fun Q1 Q1' => negFeeds_length d1 d2 k1 k2 hk _ _ Q1 Q1' rest) _ _ _ _ _ _ ns'
  termination_by _ _ _ _ negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

theorem projectionFeeds_length (d1 d2 : Cutting) : ∀ (p : Projection) (P P' : List Match),
    (projectionFeeds d1 p P).length = (projectionFeeds d2 p P').length
  | p, P, P' => by
    rw [projectionFeeds, projectionFeeds, List.length_cons, List.length_cons, List.length_flatMap, List.length_flatMap]
    congr 2
    refine List.map_congr_left fun ⟨c, h⟩ _ => ?_
    exact levelFeeds_length d1 d2 _ _ (fun Q Q' => projectionFeeds_length d1 d2 c.2 Q Q') _ _ _ _ _ _ c.1
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

theorem zip_pairs_fst {G : List Match → Specification} {p : Specification → Bool} :
    ∀ {A B : List (List Match)}, A.length = B.length →
      ((((A.zip B).map fun (F, D) => (G F, G D)).filter (p ·.1)).map (·.1)) = (A.map G).filter p
  | [], [], _ => rfl
  | a :: A, b :: B, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.filter_cons]
    split <;> simp [zip_pairs_fst (A := A) (B := B) (by simpa using h)]

/-- **The first of each pair is cut G's feed**, in order. -/
theorem grantPairs_fst (t : Specification) : (grantPairs t).map (·.1) = buildFeedsBy (.grant t.grantCtx) t :=
  zip_pairs_fst (levelFeeds_length (.grant t.grantCtx) .dependent _ (projectionFeeds .dependent t.projection)
    (fun Q Q' => projectionFeeds_length (.grant t.grantCtx) .dependent t.projection Q Q') [] [] [] [] [] [] t.matchList)

/-- Each feed of cut G of the form has its pair. -/
theorem mem_grantPairs {t f : Specification} (hf : f ∈ buildFeedsBy (.grant t.grantCtx) t) :
    ∃ d, (f, d) ∈ grantPairs t := by
  rw [← grantPairs_fst] at hf
  obtain ⟨⟨f', d⟩, h, rfl⟩ := List.mem_map.1 hf
  exact ⟨d, h⟩

/-- Each served feed is a feed. -/
theorem servedFeeds_sub {s f : Specification} (hf : f ∈ s.servedFeeds) : f ∈ s.feeds := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hf
  rw [Specification.feeds, ← grantPairs_fst]
  exact List.mem_map_of_mem (List.mem_filter.1 hq).1

/-- A joined feed is served. -/
theorem mem_servedFeeds {s f : Specification} (hf : f ∈ s.feeds) (hj : isJoined f = true) : f ∈ s.servedFeeds := by
  obtain ⟨d, hd⟩ := mem_grantPairs hf
  exact List.mem_map.2 ⟨(f, d), List.mem_filter.2 ⟨hd, by simp [servedPair, hj]⟩, rfl⟩

/-- When every pair is served, every feed is (`Specification.isBindable`). -/
theorem mem_servedFeeds_of_served {s f : Specification}
    (h : ∀ q ∈ grantPairs (withDistinctLabels s), servedPair q = true) (hf : f ∈ s.feeds) : f ∈ s.servedFeeds := by
  obtain ⟨d, hd⟩ := mem_grantPairs hf
  exact List.mem_map.2 ⟨(f, d), List.mem_filter.2 ⟨hd, h _ hd⟩, rfl⟩

end JinagaSpec
