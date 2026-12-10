import JinagaSpec.Proofs.DependentFocus

/-!
# Theorem 5: every dependent feed is a feed of a writing (jinaga-spec#156)
-/
namespace JinagaSpec

theorem hygiene_head {G0 : List Name} {Q ns : List Match} {rest : List (List Match)} (h : Hygiene G0 Q (ns :: rest)) :
    Hygiene G0 Q [ns] :=
  h.within (fun x => by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]; omega)
    fun n hn => h.inScope n (by simp at hn; simp [hn])

/-- **Each excluding feed of a level, cut at what its condition depends on, is
cut as written in some writing of the level**: one that keeps scope, written
with the condition after only what it depends on. Its feed there, after a
partial feed related to the context, is the same either way, and related to
this one. -/
theorem exclusions_written : ∀ (ms X P : List Match) (G0 : List Name), Hygiene G0 P [ms] →
    ∀ F ∈ levelFeeds true (fun _ => []) X P [] ms, ∃ ms', Corr RM ms ms' ∧ KeepsScope ms ms' ∧
      ∀ (P' : List Match) (G0' : List Name), Hygiene G0' P' [ms'] → LevelRel id X P' →
        ∃ F', F' ∈ levelFeeds true (fun _ => []) P' P' [] ms' ∧ F' ∈ levelFeeds false (fun _ => []) P' P' [] ms' ∧
          LevelRel id F F'
  | ms, X, P, G0, hy, F, hF => by
    obtain ⟨Bs, m, post, e, hu, hF⟩ := (mem_levelFeeds_dep _ _ _ _ _).1 hF
    simp only [List.nil_append] at hF
    have hm : m ∈ ms := e ▸ List.mem_append_right _ (.head _)
    have hyB := hygiene_units P Bs hu (e ▸ hy)
    have hS := head_of_hyg hyB
    have hQ : P ++ (Bs.map (·.2)).flatten ++ level [m] ≠ [] := by simp [level_ne_nil]
    obtain ⟨hist, ns, npost, en, hw, hF⟩ := (mem_negFeeds_dep _ _ _ hQ F).1 hF
    rw [negativesOf_eq, List.map_eq_append_iff] at en
    obtain ⟨T1, T2', ht, eT1, eT2⟩ := en
    obtain ⟨t, T2, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 eT2
    obtain ⟨hs1, h1, rfl⟩ := pair_up T1 hist eT1
    have enm : negativesOf [m] = (hs1.map fun q => (q.1.2, q.2)).map (·.1) ++ t.2 :: T2.map (·.2) := by
      rw [negativesOf_eq, ht, List.map_append, eT1]; rfl
    have hyT := hygiene_hist _ _ hw (enm ▸ hygiene_unit hyB)
    -- the condition's level, written so that each feed after it is cut as written
    obtain ⟨n', hcn, hkn, hT⟩ : ∃ n', Corr RM t.2 n' ∧ KeepsScope t.2 n' ∧ ∀ (Q' : List Match) (G0' : List Name) rest,
        Hygiene G0' Q' (n' :: rest) →
        LevelRel id (cutAt true (walkCut (Cut.unit X (P ++ (Bs.map (·.2)).flatten) (Bs.map (·.1)) m)
          (hs1.map fun q => (q.1.2, q.2))) (walkQ (P ++ (Bs.map (·.2)).flatten ++ level [m])
          (hs1.map fun q => (q.1.2, q.2))) ++ level t.2) (Q' ++ level n') →
        ∃ F', (F' = Q' ++ level n' ∨ ∃ N ∈ negativesOf n',
          F' ∈ levelFeeds true (fun _ => []) (Q' ++ level n') (Q' ++ level n') [] N ∧
          F' ∈ levelFeeds false (fun _ => []) (Q' ++ level n') (Q' ++ level n') [] N) ∧ LevelRel id F F' := by
      rcases hF with rfl | ⟨N, hN, hF⟩
      · exact ⟨t.2, corr_rm_refl _, KeepsScope.refl _, fun Q' _ _ _ hr => ⟨_, .inl rfl, hr⟩⟩
      have := restore_lt hm (by rw [enm]; simp) hN
      obtain ⟨N', hC, hK, hR⟩ := exclusions_written N _ _ G0 (hygiene_restore hyT hN) F hF
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 (negativesOf_eq t.2 ▸ hN)
      obtain ⟨n', hcn, hkn, H1, q, H2, eq, -, -, hq, -⟩ :=
        focusL t.2 _ (hyT.inScope _ (.head _)) (distinct_of_hyg (hygiene_head hyT)) t' ht' N' hC hK
      have hN' : N' ∈ negativesOf n' := by rw [negativesOf_eq, eq]; simp [hq]
      refine ⟨n', hcn, hkn, fun Q' G0' rest hy' hr => ?_⟩
      obtain ⟨F', h1, h2, h3⟩ := hR _ G0' (hygiene_restore hy' hN') hr
      exact ⟨F', .inr ⟨N', hN', h1, h2⟩, h3⟩
    -- the unit written with the condition first, and the level with what the unit needs first
    obtain ⟨m', hr, hkm, G1, q, G2, eG, -, hq2, hq3, htight⟩ := focusU m _ hS.1 hS.2 t (by rw [ht]; simp) n' hcn hkn
    have hs := hy.inScope _ (.head _); have hd := distinct_of_hyg hy
    rw [e] at hs hd
    obtain ⟨hC, hK, hall⟩ := neededFirst hs hd hr hkm
    refine ⟨_, e ▸ hC, e ▸ hK, fun P' G0' hy' hX => ?_⟩
    have hs' := hy'.inScope _ (.head _); have hd' := distinct_of_hyg hy'
    have hf := noForward_of_distinct hs hd; have hf' := noForward_of_distinct hs' hd'
    have hn := (names_sublist _).nodup hd.1
    have hpre : (declaredMatches (Bs.map (·.1))).Nodup := by
      have := hd.1; rw [declared_append] at this; exact (List.nodup_append.1 this).1
    -- the units before `m'`: those `m` needs, with the blocks they handed on
    have eN : (Bs.filter fun p => keep m (Bs.map (·.1)) p.1).map (·.1) = (Bs.map (·.1)).filter (keep m (Bs.map (·.1))) := by
      rw [List.filter_map]; rfl
    generalize hB'' : Bs.filter (fun p => keep m (Bs.map (·.1)) p.1) = Bs'' at eN
    rw [← eN] at hC hK hy' hs' hd' hf' hall
    have hu'' : ∀ p ∈ Bs'', p.2 ∈ unitComp p.1 := fun p hp => hu p (List.mem_filter.1 (hB'' ▸ hp)).1
    have hyB' := hygiene_units P' Bs'' hu'' hy'
    have hS' := head_of_hyg hyB'
    have hpre' : (declaredMatches (Bs''.map (·.1))).Nodup := by
      have := hd'.1; rw [declared_append] at this; exact (List.nodup_append.1 this).1
    have hneed : ∀ p ∈ Bs'', keep m' (Bs''.map (·.1)) p.1 := fun p hp =>
      (keep_iff hpre' (List.mem_map_of_mem hp)).2 (needed_corr_imp hC hr rfl rfl hf hf' hn
        (hall _ (List.mem_map_of_mem hp)) (List.mem_append_left _ (List.mem_map_of_mem hp)) (reordersMatches_refl _))
    -- the states of `m`'s conditions, carried to `m'`'s
    obtain ⟨hs', ehs', hW', hc⟩ := (trips_corr (.cons hr .nil) hS.1 hS.2 hS'.1 hS'.2).transport
      (W := fun t' st' => StateOf t'.2 st') (T := StT) (hs1 ++ (t, none) :: T2.map (·, none))
      (by simp [ht, h1, Function.comp_def])
      (fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · exact hw _ (List.mem_map_of_mem hp)
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact .inl rfl
          · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hp; exact .inl rfl)
      fun _ _ _ _ htr st hst => state_corr _ _ htr.2.2 st hst
    rw [← ehs', List.map_eq_append_iff] at eG
    obtain ⟨H1, H2', rfl, rfl, eH2⟩ := eG
    obtain ⟨qq, H2, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 eH2
    have ht' : unitTrips [m'] = H1.map (·.1) ++ qq.1 :: H2.map (·.1) := by rw [← ehs']; simp
    have en' : negativesOf [m'] = (H1.map fun q => (q.1.2, q.2)).map (·.1) ++ qq.1.2 :: (H2.map (·.1)).map (·.2) := by
      rw [negativesOf_eq, ht']; simp [Function.comp_def]
    have hw' : Walked (H1.map fun q => (q.1.2, q.2)) := fun p hp => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp; exact hW' r (List.mem_append_left _ hr)
    have hpr := trips_prec hS.2.1; have hpr' := trips_prec hS'.2.1
    rw [ht] at hpr; rw [ht'] at hpr'
    have hin : ∀ r ∈ H1, t.1.2.contains r.1.1.1 = true := fun r hr =>
      List.contains_iff_mem.2 (htight _ (List.mem_map_of_mem hr))
    -- cut where the condition depends, `m'`'s feed is cut as written
    have hQ' : P' ++ (Bs''.map (·.2)).flatten ++ level [m'] ≠ [] := by simp [level_ne_nil]
    have hcut : ∀ dep, cutAt dep (walkCut (Cut.unit P' (P' ++ (Bs''.map (·.2)).flatten) (Bs''.map (·.1)) m')
        (H1.map fun q => (q.1.2, q.2))) (walkQ (P' ++ (Bs''.map (·.2)).flatten ++ level [m']) (H1.map fun q => (q.1.2, q.2))) =
        walkQ (P' ++ (Bs''.map (·.2)).flatten ++ level [m']) (H1.map fun q => (q.1.2, q.2)) := by
      rintro (_ | _)
      · rfl
      show (walkCut _ _).feed = _
      rw [unit_feed ht' H1 rfl, List.filter_eq_self.2 fun r hr => by
        rw [List.contains_iff_mem, hq2]; exact List.contains_iff_mem.1 (hin r hr)]
      simp only [Cut.unit]
      rw [keep_eq hy' hu'', List.filter_eq_self.2 hneed]
    -- the two excluding feeds are related
    have hrel : LevelRel id ((walkCut (Cut.unit X (P ++ (Bs.map (·.2)).flatten) (Bs.map (·.1)) m)
          (hs1.map fun q => (q.1.2, q.2))).feed)
        (walkQ (P' ++ (Bs''.map (·.2)).flatten ++ level [m']) (H1.map fun q => (q.1.2, q.2))) := by
      rw [unit_feed ht hs1 h1]
      have hf1 : hs1.filter (fun r => t.1.2.contains r.1.1.1) =
          (hs1 ++ (t, none) :: T2.map (·, none)).filter (fun r => t.1.2.contains r.1.1.1) := by
        rw [List.filter_append, (List.filter_eq_nil_iff (l := (t, none) :: T2.map (·, none))).2 fun r hr => ?_,
          List.append_nil]
        rcases List.mem_cons.1 hr with rfl | hr
        · simpa [List.contains_iff_mem] using hpr.2 _ (by simp)
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
          have := List.pairwise_append.1 hpr.1
          simpa [List.contains_iff_mem] using (List.pairwise_cons.1 this.2.1).1 b hb
      have hf1' : H1 = (H1 ++ qq :: H2).filter (fun r => t.1.2.contains r.1.1.1) := by
        rw [List.filter_append, List.filter_eq_self.2 hin, (List.filter_eq_nil_iff (l := qq :: H2)).2 fun r hr => ?_,
          List.append_nil]
        rw [List.contains_iff_mem, ← hq2]
        rcases List.mem_cons.1 hr with rfl | hr
        · exact hpr'.2 _ (List.mem_append_right _ (.head _))
        · have := List.pairwise_append.1 hpr'.1
          exact (List.pairwise_cons.1 this.2.1).1 r.1 (List.mem_map_of_mem hr)
      rw [hf1, hf1']
      refine walkQ_rel (by simp [Cut.unit, level_ne_nil]) hQ' ?_
        ((hc.filter fun r r' hrr => by rw [hrr.1.1]).map (s := StRel) fun r r' hrr => ⟨hrr.1.2.2, hrr.2⟩).both
      simp only [Cut.unit]
      rw [keep_eq (e ▸ hy) hu, hB'']
      exact (hX.append (levelRel_of_corr (corr_rm_refl _))).append (levelRel_of_corr (corr_level (.cons hr .nil)))
    obtain ⟨F', hF', hrF⟩ := hT _ G0' _ (by rw [← hq3]; exact hygiene_hist _ _ hw' (en' ▸ hygiene_unit hyB'))
      (hrel.append (levelRel_of_corr (corr_level hcn)))
    have mem : ∀ dep, (F' = walkQ (P' ++ (Bs''.map (·.2)).flatten ++ level [m']) (H1.map fun q => (q.1.2, q.2)) ++ level n' ∨
        ∃ N ∈ negativesOf n', F' ∈ levelFeeds dep (fun _ => [])
          (walkQ (P' ++ (Bs''.map (·.2)).flatten ++ level [m']) (H1.map fun q => (q.1.2, q.2)) ++ level n')
          (walkQ (P' ++ (Bs''.map (·.2)).flatten ++ level [m']) (H1.map fun q => (q.1.2, q.2)) ++ level n') [] N) →
        F' ∈ levelFeeds dep (fun _ => []) P' P' [] (Bs''.map (·.1) ++ m' :: ((Bs.map (·.1)).filter
          (!keep m (Bs.map (·.1)) ·) ++ post)) := fun dep h =>
      (mem_levelFeeds_dep _ _ _ _ _).2 ⟨Bs'', m', _, rfl, hu'', by
        simpa using (mem_negFeeds_dep _ _ _ hQ' _).2 ⟨_, qq.1.2, _, en', hw', by rw [hcut dep, hq3]; exact h⟩⟩
    rw [← eN]
    exact ⟨F', mem true (hF'.imp_right fun ⟨N, hN, h, _⟩ => ⟨N, hN, h⟩),
      mem false (hF'.imp_right fun ⟨N, hN, _, h⟩ => ⟨N, hN, h⟩), hrF⟩
termination_by ms => sizeOf ms


/-! ## Child specifications -/

/-- Each path of `p'` is one of `p`'s, its matches written again, keeping scope. -/
def Writes (p p' : Projection) : Prop :=
  ∀ x' ∈ p'.paths, ∃ x ∈ p.paths, x'.2.labels = x.2.labels ∧ Corr RM x.1 x'.1 ∧ KeepsScope x.1 x'.1

theorem Writes.refl (p : Projection) : Writes p p := fun x hx => ⟨x, hx, rfl, corr_rm_refl _, KeepsScope.refl _⟩

/-- A projection with one child specification written again. -/
theorem replace_child : ∀ (cs : List Component) (c : List Match × Projection), c ∈ (Projection.composite cs).children →
    ∀ (ms' : List Match) (p' : Projection), Corr RM c.1 ms' → ReordersProjection c.2 p' →
      ∃ cs', ReordersComponents cs cs' ∧ (ms', p') ∈ (Projection.composite cs').children ∧
        (∀ d ∈ (Projection.composite cs').children, d ∈ (Projection.composite cs).children ∨ d = (ms', p')) ∧
        (Projection.composite cs').labels = (Projection.composite cs).labels
  | [], _, hc, _, _, _, _ => by simp [Projection.children] at hc
  | a :: cs, c, hc, ms', p', hC, hR => by
    have e : ∀ l, (Projection.composite (a :: l)).children = (Projection.composite [a]).children ++
        (Projection.composite l).children := fun l => by
      simp only [Projection.children]; rw [← List.filterMap_append]; rfl
    have el : ∀ l, (Projection.composite (a :: l)).labels = a.labels ++ (Projection.composite l).labels := fun l => by
      simp [Projection.labels]
    rw [e] at hc
    rcases List.mem_append.1 hc with hc | hc
    · cases a with
      | specification n ms p =>
        simp only [Projection.children, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hc
        subst hc
        refine ⟨.specification n ms' p' :: cs, ⟨rfl, reorders_corr.2 hC, hR, reordersComponents_refl cs⟩,
          by simp [Projection.children], fun d hd => ?_, by simp [Projection.labels, Component.labels]⟩
        simp only [Projection.children, List.filterMap_cons, List.mem_cons] at hd ⊢
        rcases hd with rfl | hd
        · exact .inr rfl
        · exact .inl (.inr hd)
      | _ => simp [Projection.children] at hc
    obtain ⟨cs', h1, h2, h3, h4⟩ := replace_child cs c hc ms' p' hC hR
    refine ⟨a :: cs', ?_, by rw [e]; exact List.mem_append_right _ h2, fun d hd => ?_, by rw [el, el, h4]⟩
    · cases a <;> simp only [ReordersComponents, true_and] <;>
        first | exact h1 | exact ⟨⟨_, reordersMatches_refl _, .refl _⟩, reordersProjection_refl _, h1⟩
    · rw [e] at hd ⊢
      rcases List.mem_append.1 hd with hd | hd
      · exact .inl (List.mem_append_left _ hd)
      · exact (h3 d hd).imp_left (List.mem_append_right _)

/-- **Each feed of a projection, after a partial feed, is the same either way
in some writing of it**, related to this one, after a related partial feed. -/
def ProjWritten (p : Projection) (P : List Match) : Prop :=
  ∀ F ∈ projectionFeeds true p P, ∃ p', ReordersProjection p p' ∧ Writes p p' ∧
    ∀ (P' : List Match) (G0' : List Name), LevelRel id P P' → (∀ x ∈ p'.paths, Hygiene G0' P' [x.1]) →
      ∃ F', F' ∈ projectionFeeds true p' P' ∧ F' ∈ projectionFeeds false p' P' ∧ LevelRel id F F'

/-- A level's feeds, then its projection's, each the same either way in some
writing of both. -/
theorem level_written {ms P : List Match} {p : Projection} {G0 : List Name} (hy : ∀ x ∈ p.paths, Hygiene G0 P [ms ++ x.1])
    (hk : ∀ B ∈ levelComp ms, ProjWritten p (P ++ B)) :
    ∀ F ∈ levelFeeds true (projectionFeeds true p) P P [] ms, ∃ ms' p', Corr RM ms ms' ∧ KeepsScope ms ms' ∧
      ReordersProjection p p' ∧ Writes p p' ∧ ∀ (P' : List Match) (G0' : List Name), LevelRel id P P' →
        (∀ x ∈ p'.paths, Hygiene G0' P' [ms' ++ x.1]) → ∃ F', F' ∈ levelFeeds true (projectionFeeds true p') P' P' [] ms' ∧
          F' ∈ levelFeeds false (projectionFeeds false p') P' P' [] ms' ∧ LevelRel id F F' := fun F hF => by
  have h0 : ([], p) ∈ p.paths := mem_paths.2 (.inl rfl)
  rcases (levelFeeds_mem true _ P P [] ms F).1 hF with hF | ⟨B, hB, hF⟩
  · obtain ⟨ms', hC, hK, hR⟩ := exclusions_written ms P P G0 (by simpa using hy _ h0) F hF
    refine ⟨ms', p, hC, hK, reordersProjection_refl p, Writes.refl p, fun P' G0' hX hy' => ?_⟩
    obtain ⟨F', h1, h2, h3⟩ := hR P' G0' (by simpa using hy' _ h0) hX
    exact ⟨F', (levelFeeds_mem true _ P' P' [] ms' F').2 (.inl h1), (levelFeeds_mem false _ P' P' [] ms' F').2 (.inl h2), h3⟩
  · obtain ⟨p', hRp, hW, hR⟩ := hk B hB F hF
    refine ⟨ms, p', corr_rm_refl ms, KeepsScope.refl ms, hRp, hW, fun P' G0' hX hy' => ?_⟩
    obtain ⟨F', h1, h2, h3⟩ := hR (P' ++ B) G0' (hX.append (levelRel_of_corr (corr_rm_refl B)))
      fun x hx => hygiene_comp (hy' x hx) hB
    exact ⟨F', (levelFeeds_mem true _ P' P' [] ms F').2 (.inr ⟨B, hB, h1⟩),
      (levelFeeds_mem false _ P' P' [] ms F').2 (.inr ⟨B, hB, h2⟩), h3⟩

theorem projection_written : ∀ (p : Projection) (P : List Match) (G0 : List Name), (∀ x ∈ p.paths, Hygiene G0 P [x.1]) →
    ProjWritten p P
  | p, P, G0, hy, F, hF => by
    rw [projectionFeeds] at hF
    simp only [List.mem_cons, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hF
    rcases hF with rfl | ⟨c, hc, hF⟩
    · exact ⟨p, reordersProjection_refl p, Writes.refl p, fun P' _ hX _ =>
        ⟨P', by rw [projectionFeeds]; exact .head _, by rw [projectionFeeds]; exact .head _, hX⟩⟩
    have := Projection.sizeOf_children hc
    have hyc : ∀ y ∈ c.2.paths, Hygiene G0 P [c.1 ++ y.1] := fun y hy0 => hy _ (mem_paths.2 (.inr ⟨c, hc, y, hy0, rfl⟩))
    obtain ⟨ms', p'', hC, hK, hRp, hW, hR⟩ := level_written hyc
      (fun B hB => projection_written c.2 (P ++ B) G0 fun y hy0 => hygiene_comp (hyc y hy0) hB) F hF
    obtain ⟨cs, rfl⟩ : ∃ cs, p = .composite cs := by
      cases p with
      | fact => simp [Projection.children] at hc
      | composite cs => exact ⟨cs, rfl⟩
    obtain ⟨cs', h1, h2, h3, h4⟩ := replace_child cs c hc ms' p'' hC hRp
    refine ⟨.composite cs', h1, fun x' hx' => ?_, fun P' G0' hX hy' => ?_⟩
    · rcases mem_paths.1 hx' with rfl | ⟨d, hd, y', hy', rfl⟩
      · exact ⟨([], _), mem_paths.2 (.inl rfl), h4, .nil, KeepsScope.refl _⟩
      rcases h3 d hd with hd | rfl
      · exact ⟨_, mem_paths.2 (.inr ⟨d, hd, y', hy', rfl⟩), rfl, corr_rm_refl _, KeepsScope.refl _⟩
      obtain ⟨y, hy0, hl, hCy, hKy⟩ := hW y' hy'
      exact ⟨_, mem_paths.2 (.inr ⟨c, hc, y, hy0, rfl⟩), hl, hC.append hCy, hK.append hKy (names_corr hC)⟩
    obtain ⟨F', hF1, hF2, hrF⟩ := hR P' G0' hX fun y hy0 => hy' _ (mem_paths.2 (.inr ⟨_, h2, y, hy0, rfl⟩))
    have mem : ∀ dep, F' ∈ levelFeeds dep (projectionFeeds dep p'') P' P' [] ms' →
        F' ∈ projectionFeeds dep (.composite cs') P' := fun dep h => by
      rw [projectionFeeds]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨⟨_, h2⟩, List.mem_attach _ _, h⟩)
    exact ⟨F', mem true hF1, mem false hF2, hrF⟩
termination_by p => sizeOf p


/-! ## Theorem 5 -/

/-- **A writing of a read apart, each level written again keeping scope, is apart.** -/
theorem apart_written {s : Specification} {ms' : List Match} {p' : Projection} (hs : s.Apart)
    (hC : Corr RM s.matchList ms') (hK : KeepsScope s.matchList ms') (hW : Writes s.projection p') :
    (⟨s.given, ms', p'⟩ : Specification).Apart := by
  have key : ∀ d ∈ (⟨s.given, ms', p'⟩ : Specification).descendants, WellFormed d ∧ DistinctLabels d := fun d hd => by
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hd
    obtain ⟨x, hx, hl, hCx, hKx⟩ := hW x' hx'
    have hd0 := mem_descendants hx
    have hwf := hs.1 _ hd0; have hdl : (declaredMatches (s.matchList ++ x.1)).Nodup := hs.2.1 _ hd0
    have hCL := hC.append hCx
    have hD : Distinct (s.given.map (·.name)) (s.matchList ++ x.1) :=
      ⟨hdl, fun y hy => wellNamed_declared _ _ hwf.wellNamed y hy⟩
    have hD' := hD.corr hCL
    refine ⟨⟨hwf.givensOrdinary, hK.append hKx (names_corr hC) _ hwf.inScope hD, wellNamed_of_distinct _ _ hD' fun y hy => ?_,
      fun y hy => ?_⟩, hD'.1⟩
    · exact declaredInMatches_ordinary _ _ hwf.wellNamed y
        (by rw [declaredInMatches_eq]; exact (declared_corr hCL y).2 hy)
    · rcases hwf.projected y (hl ▸ hy) with h | h
      · exact .inl h
      · exact .inr ((names_corr hCL y).1 h)
  exact ⟨fun d hd => (key d hd).1, fun d hd => (key d hd).2, hs.2.2⟩

/-- **Theorem 5: every dependent feed of a read apart is a feed some writing of
it writes** (jinaga-spec#156): some writing `w` of the read (its matches and
conditions, at every depth, in another order), itself apart, has a feed cut as
written (`Specification.writtenFeeds`, as `Rule.writingFeeds` takes each
writing's) with the dependent feed's key. So a rule that shares the read, and
writes `w`, establishes the feed. The writing puts, at the condition's level
and at each enclosing restoration's, the unit's needed matches first, then the
unit, the rest after; and inside the unit, the condition after only the
conditions it depends on (`focusL`). -/
theorem dependentFeeds_written {s : Specification} (hs : s.Apart) :
    ∀ f ∈ dependentFeeds s, ∃ w, s.Reorders w ∧ w.Apart ∧ ∃ f' ∈ w.writtenFeeds, f'.readKey = f.readKey := by
  intro f hf
  have hc := dependentFeeds_canonical hs f hf
  simp only [dependentFeeds, buildFeedsBy, feedsOf, List.mem_filter, List.mem_map] at hf
  obtain ⟨⟨F, hF, rfl⟩, htr⟩ := hf
  have hy : ∀ x ∈ s.projection.paths, Hygiene (s.given.map (·.name)) [] [s.matchList ++ x.1] := fun x hx => by
    simpa using hygiene_top (hs.1 _ (mem_descendants hx)) (hs.2.1 _ (mem_descendants hx))
  obtain ⟨ms', p', hC, hK, hRp, hW, hR⟩ :=
    level_written hy (fun B hB => projection_written _ B _ fun x hx => hygiene_paths hs hx hB) F hF
  have hw := apart_written hs hC hK hW
  obtain ⟨F', hF1, hF2, hrF⟩ := hR [] (s.given.map (·.name)) (levelRel_of_corr .nil) fun x hx => by
    simpa using hygiene_top (hw.1 _ (mem_descendants hx)) (hw.2.1 _ (mem_descendants hx))
  have htr' : traversesSuccessors (asFeed s.given F') = true := by rw [← htr]; exact (walksSuccessor_rel hrF.paths).symm
  refine ⟨⟨s.given, ms', p'⟩, ⟨rfl, reorders_corr.2 hC, hRp⟩, hw, asFeed s.given F', ?_, ?_⟩
  · rw [Specification.writtenFeeds, withDistinctLabels_eq_self_of_wellFormed hw.1 hw.2.1]
    exact List.mem_filter.2 ⟨List.mem_map_of_mem hF2, htr'⟩
  · exact (readKey_levelRel hrF hc (dependentFeeds_canonical hw _ (List.mem_filter.2 ⟨List.mem_map_of_mem hF1, htr'⟩))).symm

/-- **Theorem 5, for the read renamed first**, as a port builds its dependent
feeds: under `dependentFeeds_canonical_renamed`'s hypotheses. -/
theorem dependentFeeds_written_renamed {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) : ∀ f ∈ dependentFeeds (withDistinctLabels s),
      ∃ w, (withDistinctLabels s).Reorders w ∧ w.Apart ∧ ∃ f' ∈ w.writtenFeeds, f'.readKey = f.readKey :=
  dependentFeeds_written (withDistinctLabels_apart hwf hg)

end JinagaSpec
