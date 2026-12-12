import JinagaSpec.Proofs.DependentCover
import JinagaSpec.Proofs.ReadClass

/-!
# The feeds of a read written again (jinaga-spec#156, jinaga-spec#165 T17)

A read apart and any writing of it apart (`Specification.Reorders`: the
matches of every level and the conditions of every match, at every depth, in
another order; apartness keeps each match after those it names) have related
feeds, cut at what each condition depends on or at what its own paths need
(`cutFeeds_reorders`): each feed of one has a partner in the other, of the
same givens, whose matches have the same unknowns and path conditions, and
the same existential conditions, each written again. So the two are one
established feed whenever both are canonical (`readKey_levelRel`), and the
reads' feeds have the same keys (`cutReadKeys_reorders`). The dependent and
own-paths cuts read both (`dependentFeeds_reorders`, `ownFeeds_reorders`,
`dependentReadKeys_reorders`, `ownReadKeys_reorders`).

An excluding feed is its cut's feed at a seed (`cutAt_seedOf`). The seeds of a
unit and of its writing, at conditions written again, are written again
(`rm_seedOf`), and need the same matches before the unit
(`needed_seedOf_corr`): a seed stands in the level for its unit
(`noForward_seedOf`).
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

/-! ## The feeds of a specification written again -/

theorem seedOf_unknown (dep : Cutting) (m : Match) (ns : List (List Match)) : (dep.seedOf m ns).unknown = m.unknown := by
  cases dep <;> rfl

/-- **A unit written again has a seed written again**, its conditions too. -/
theorem rm_seedOf {dep : Cutting} {m m' : Match} {ns ns' : List (List Match)} (hm : RM m m') (hN : Corr (Corr RM) ns ns') :
    RM (dep.seedOf m ns) (dep.seedOf m' ns') := by
  cases dep with
  | own =>
    refine rm_iff.2 ⟨hm.unknown, Corr.append ((corr_level (.cons hm .nil)).flatMap fun _ _ h => h.conditions)
      (hN.map fun _ _ h => rc_existential.2 ⟨_, rfl, h⟩)⟩
  | _ => exact hm

/-- In a level whose matches name only matches before them, replacing a unit
by a seed it needs everything of keeps that order. -/
theorem noForward_seedOf {dep : Cutting} {pre post : List Match} {m : Match} {ns : List (List Match)}
    (hf : NoForward (pre ++ m :: post)) (hd : (declaredMatches (pre ++ m :: post)).Nodup)
    (hns : ∀ n ∈ ns, n ∈ negativesOf [m]) : NoForward (pre ++ dep.seedOf m ns :: post) := by
  have e : ∀ y : Match, y.needs (dep.seedOf m ns) = y.needs m := fun y => by simp [Match.needs, seedOf_unknown]
  simp only [NoForward, List.pairwise_append, List.pairwise_cons, List.mem_cons] at hf ⊢
  refine ⟨hf.1, ⟨fun z hz => ?_, hf.2.1.2⟩, fun y hy z hz => ?_⟩
  · refine Bool.eq_false_iff.2 fun hn => absurd (seedOf_needs hns (fun hzm => ?_) hn) (by simp [hf.2.1.1 z hz])
    rw [declared_append, show m :: post = [m] ++ post from rfl, declared_append] at hd
    exact (List.nodup_append.1 (List.nodup_append.1 hd).2.1).2.2 _ hzm _ (mem_declared.2 ⟨z, hz, name_declared z⟩) rfl
  · rcases hz with rfl | hz
    · rw [e]; exact hf.2.2 y hy m (.inl rfl)
    · exact hf.2.2 y hy z (.inr hz)

/-- **What a seed needs, its writing's seed needs**: the seeds of a unit and
of its writing, at conditions written again. -/
theorem needed_seedOf_corr {dep : Cutting} {ms ms' pre post pre' post' : List Match} {m m' : Match}
    {ns ns' : List (List Match)} (hL : Corr RM ms ms') (hm : RM m m') (e : ms = pre ++ m :: post)
    (e' : ms' = pre' ++ m' :: post') (hf : NoForward ms) (hf' : NoForward ms') (hd : (declaredMatches ms).Nodup)
    (hd' : (declaredMatches ms').Nodup) (hns : ∀ n ∈ ns, n ∈ negativesOf [m]) (hns' : ∀ n ∈ ns', n ∈ negativesOf [m'])
    (hN : Corr (Corr RM) ns ns') {h : Match} (hh : h ∈ needed (dep.seedOf m ns) pre) :
    ∃ h' ∈ needed (dep.seedOf m' ns') pre', RM h h' := by
  subst e e'
  have hn : (names (pre ++ dep.seedOf m ns :: post)).Nodup := by
    simpa [names, seedOf_unknown] using (names_sublist _).nodup hd
  have hmn : m.unknown.name ∉ names pre ++ names post := by
    have := (names_sublist _).nodup hd
    rw [names, List.map_append, List.map_cons] at this
    exact (List.nodup_cons.1 (List.perm_middle.nodup_iff.1 this)).1
  have hL' : ∀ y ∈ pre ++ dep.seedOf m ns :: post, ∃ y' ∈ pre' ++ dep.seedOf m' ns' :: post', RM y y' := by
    intro y hy
    simp only [List.mem_append, List.mem_cons] at hy
    obtain rfl | hy : y = dep.seedOf m ns ∨ y ∈ pre ∨ y ∈ post := by
      rcases hy with hy | hy | hy
      · exact .inr (.inl hy)
      · exact .inl hy
      · exact .inr (.inr hy)
    · exact ⟨_, by simp, rm_seedOf hm hN⟩
    have hy0 : y.unknown.name ∈ names pre ++ names post :=
      hy.elim (fun hy => List.mem_append_left _ (List.mem_map_of_mem hy)) fun hy => List.mem_append_right _ (List.mem_map_of_mem hy)
    obtain ⟨y', hy', hr⟩ := hL.both.1 y (by rcases hy with hy | hy <;> simp [hy])
    refine ⟨y', ?_, hr⟩
    simp only [List.mem_append, List.mem_cons] at hy' ⊢
    exact hy'.imp_right (·.imp (fun he => absurd (by rw [hm.unknown, ← he, ← hr.unknown]; exact hy0) hmn) id)
  have hfS := noForward_seedOf (dep := dep) hf hd hns
  obtain ⟨hpre, -⟩ := (mem_needed pre [] (by simpa using hfS) h).1 hh
  obtain ⟨h', hh', hrh⟩ := hL' h (by simp [hpre])
  exact ⟨h', needed_corr_imp hL' (rm_seedOf hm hN) rfl rfl hfS (noForward_seedOf hf' hd' hns') hn hh hh' hrh, hrh⟩

/-- **A level written again emits related excluding feeds**, cut at what each
condition depends on or at what its own paths need: each feed of one has a
partner in the other. -/
theorem exclusions_corr {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) :
    ∀ (ms ms' X X' P P' : List Match) (G0 G0' : List Name), Corr RM ms ms' →
    Hygiene G0 P [ms] → Hygiene G0' P' [ms'] → LevelRel id X X' → ∀ F ∈ levelFeeds dep (fun _ => []) X P [] ms,
      ∃ F' ∈ levelFeeds dep (fun _ => []) X' P' [] ms', LevelRel id F F'
  | ms, ms', X, X', P, P', G0, G0', h, hy, hy', hX, F, hF => by
    obtain ⟨Bs, m, post, e, hu, hF⟩ := (mem_levelFeeds_dep _ _ _ _ _).1 hF
    simp only [List.nil_append] at hF
    have hm : m ∈ ms := e ▸ List.mem_append_right _ (.head _)
    obtain ⟨m', hm', hr⟩ := h.both.1 m hm
    obtain ⟨pre', post', e'⟩ := List.append_of_mem hm'
    have hd := distinct_of_hygieneN hy (.head _); have hd' := distinct_of_hygieneN hy' (.head _)
    have hsc := hy.inScope _ (.head _); have hsc' := hy'.inScope _ (.head _)
    have hf := noForward_of_distinct hsc hd; have hf' := noForward_of_distinct hsc' hd'
    have hn := (names_sublist ms).nodup hd.1
    -- what the units before `m'` hand on: a partner for each block before `m`
    have hBn : (Bs.map fun p => p.1.unknown.name).Nodup := by
      rw [e, names, List.map_append] at hn; simpa [List.map_map, Function.comp_def] using (List.nodup_append.1 hn).1
    obtain ⟨Bs', eB', hR⟩ := choose_list (R := fun u' B' => B' ∈ unitComp u' ∧ ∀ p ∈ Bs, RM p.1 u' → LevelRel id p.2 B')
      (L := pre') fun u' _ => by
        by_cases hx : ∃ p ∈ Bs, RM p.1 u'
        · obtain ⟨p, hp, hpu⟩ := hx
          obtain ⟨B', hB', hrB⟩ := unitComp_corr _ _ hpu _ (hu p hp)
          refine ⟨B', hB', fun q hq hqu => ?_⟩
          rw [inj_of_nodup_map hBn hq hp ((hqu.unknown).trans hpu.unknown.symm ▸ rfl)]
          exact hrB
        · obtain ⟨B', hB'⟩ := unitComp_nonempty u'
          exact ⟨B', hB', fun p hp hpu => (hx ⟨p, hp, hpu⟩).elim⟩
    have e'' : ms' = Bs'.map (·.1) ++ m' :: post' := eB' ▸ e'
    have hyB := hygiene_units P Bs hu (e ▸ hy)
    have hyB' := hygiene_units P' Bs' (fun p hp => (hR p hp).1) (e'' ▸ hy')
    -- the walk of `m`'s conditions, and its partner's
    have hQ : P ++ (Bs.map (·.2)).flatten ++ level [m] ≠ [] := by simp [level_ne_nil]
    obtain ⟨hist, ns, npost, en, hw, hF⟩ := (mem_negFeeds_dep _ _ _ hQ F).1 hF
    rw [negativesOf_eq, List.map_eq_append_iff] at en
    obtain ⟨T1, T2', ht, eT1, eT2⟩ := en
    obtain ⟨t, T2, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 eT2
    obtain ⟨hs1, h1, rfl⟩ := pair_up T1 hist eT1
    have hS := head_of_hyg hyB; have hS' := head_of_hyg hyB'
    have hpre := (distinct_prefix (e ▸ hd)).1; have hpre' := (distinct_prefix (e'' ▸ hd')).1
    obtain ⟨hs', ehs', hW', hc⟩ := trips_transport hr hS hS' (h1 ▸ ht) hw
    obtain ⟨q, hq, htq, hst⟩ := hc.both.1 (t, none) (by simp)
    have hq2 : q.2 = none := by rcases hst with ⟨-, h⟩ | ⟨_, _, h, -⟩ <;> simp_all
    obtain ⟨H1, H2, rfl⟩ := List.append_of_mem hq
    have ht' : unitTrips [m'] = H1.map (·.1) ++ q.1 :: H2.map (·.1) := by rw [← ehs']; simp
    have en' : negativesOf [m'] = (H1.map fun q => (q.1.2, q.2)).map (·.1) ++ q.1.2 :: (H2.map (·.1)).map (·.2) := by
      rw [negativesOf_eq, ht']; simp [Function.comp_def]
    have hw' : Walked (H1.map fun q => (q.1.2, q.2)) := fun p hp => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp; exact hW' r (List.mem_append_left _ hr)
    -- the cuts' feeds at `t` and at its partner
    have hcut : ∀ Q Q', LevelRel id
        (cutAt dep (walkCut (Cut.unit X (P ++ (Bs.map (·.2)).flatten) (dep.hostsOf (Bs.map (·.1))) m (dep.hostOf (Bs.map (·.1)) m)) (hs1.map fun q => (q.1.2, q.2)))
          Q t.2 ++ level t.2)
        (cutAt dep (walkCut (Cut.unit X' (P' ++ (Bs'.map (·.2)).flatten) (dep.hostsOf (Bs'.map (·.1))) m' (dep.hostOf (Bs'.map (·.1)) m')) (H1.map fun q => (q.1.2, q.2)))
          Q' q.1.2 ++ level q.1.2) := by
      intro Q Q'
      refine LevelRel.append ?_ (levelRel_of_corr (corr_level htq.2.2))
      rw [hostsOf_plain hpl, hostsOf_plain hpl, hostOf_plain hpl, hostOf_plain hpl, cutAt_seedOf hdep, cutAt_seedOf hdep, (unit_kept ht hs1 h1).1, (unit_kept ht hs1 h1).2.1, unit_feedAt ht hs1 h1,
        (unit_kept ht' H1 rfl).1, (unit_kept ht' H1 rfl).2.1, unit_feedAt ht' H1 rfl]
      have eA : (hs1 ++ (t, none) :: T2.map (·, none) : List (Trip × Option (List Match))).map (·.1) = unitTrips [m] := by simp [ht, h1, Function.comp_def]
      rw [← filter_prior hS.2.1 eA, ← filter_prior hS'.2.1 ehs', List.map_map, List.map_map]
      have hcf := hc.filter (p := fun r : Trip × Option (List Match) => t.1.2.contains r.1.1.1)
        (q := fun r : Trip × Option (List Match) => q.1.1.2.contains r.1.1.1)
        fun r r' hrr => by rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, hrr.1.1, htq.2.1]
      refine walkQ_rel (by simp [Cut.unit, level_ne_nil]) (by simp [Cut.unit, level_ne_nil]) ?_
        (hcf.map (s := StRel) fun r r' hrr => ⟨hrr.1.2.2, hrr.2⟩).both
      have hns : ∀ {m : Match} {L : List (Trip × Option (List Match))} {t : Trip}, L.map (·.1) = unitTrips [m] →
          t.2 ∈ negativesOf [m] → ∀ n ∈ t.2 :: (L.filter fun r => t.1.2.contains r.1.1.1).map (·.1.2), n ∈ negativesOf [m] :=
        fun eL ht n hn => by
          rcases List.mem_cons.1 hn with rfl | hn
          · exact ht
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hn
            rw [negativesOf_eq, ← eL, List.map_map]; exact List.mem_map_of_mem (List.mem_filter.1 hr).1
      have hN := Corr.cons htq.2.2 (hcf.map fun r r' hrr => hrr.1.2.2)
      have hnsm := hns eA (by rw [negativesOf_eq, ← eA, List.map_map]; exact List.mem_map.2 ⟨(t, none), by simp, rfl⟩)
      have hnsm' := hns ehs' (by rw [negativesOf_eq, ← ehs', List.map_map]; exact List.mem_map.2 ⟨q, hq, rfl⟩)
      refine (hX.append (levelRel_blocks (fun _ => by rw [keep_eq (e ▸ hy) hu, List.mem_flatten])
        (fun _ => by rw [keep_eq (e'' ▸ hy') fun p hp => (hR p hp).1, List.mem_flatten])
        ⟨fun b hb => ?_, fun b' hb' => ?_⟩)).append (levelRel_of_corr (corr_level (.cons hr .nil)))
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
        obtain ⟨hp, hk⟩ := List.mem_filter.1 hp
        obtain ⟨u', hneed', hru⟩ := needed_seedOf_corr h hr e e'' hf hf' hd.1 hd'.1 hnsm hnsm' hN
          ((keep_iff hpre (List.mem_map_of_mem hp)).1 hk)
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 (needed_sub hneed')
        exact ⟨p'.2, List.mem_map_of_mem (List.mem_filter.2 ⟨hp', (keep_iff hpre' (List.mem_map_of_mem hp')).2 hneed'⟩),
          (hR p' hp').2 p hp hru⟩
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hb'
        obtain ⟨hp', hk'⟩ := List.mem_filter.1 hp'
        obtain ⟨u, hneed, hru⟩ := needed_seedOf_corr h.rmSymm (rm_symm _ _ hr) e'' e hf' hf hd'.1 hd.1 hnsm' hnsm
          (hN.symm.mono fun _ _ h => h.rmSymm) ((keep_iff hpre' (List.mem_map_of_mem hp')).1 hk')
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (needed_sub hneed)
        exact ⟨p.2, List.mem_map_of_mem (List.mem_filter.2 ⟨hp, (keep_iff hpre (List.mem_map_of_mem hp)).2 hneed⟩),
          (hR p' hp').2 p hp (rm_symm _ _ hru)⟩
    rcases hF with rfl | ⟨n, hn, hF⟩
    · exact ⟨_, (mem_levelFeeds_dep _ _ _ _ _).2 ⟨Bs', m', post', e'', fun p hp => (hR p hp).1,
        (mem_negFeeds_dep _ _ _ (by simp [level_ne_nil]) _).2 ⟨_, _, _, by simpa using en', hw', .inl rfl⟩⟩, hcut _ _⟩
    · obtain ⟨n', hn'', hrn⟩ := (negatives_corr htq.2.2).both.1 n hn
      have enm : negativesOf [m] = (hs1.map fun q => (q.1.2, q.2)).map (·.1) ++ t.2 :: T2.map (·.2) := by
        rw [negativesOf_eq, ht, List.map_append, eT1]; rfl
      have hyN := hygiene_restore (hygiene_hist _ _ hw (enm ▸ hygiene_unit hyB)) hn
      have hyN' := hygiene_restore (hygiene_hist _ _ hw' (en' ▸ hygiene_unit hyB')) hn''
      have := restore_lt hm (by rw [enm]; simp) hn
      obtain ⟨F', hF', hrF⟩ := exclusions_corr hdep hpl n n' _ _ _ _ G0 G0' hrn hyN hyN' (hcut _ _) F hF
      exact ⟨F', (mem_levelFeeds_dep _ _ _ _ _).2 ⟨Bs', m', post', e'', fun p hp => (hR p hp).1,
        (mem_negFeeds_dep _ _ _ (by simp [level_ne_nil]) _).2 ⟨_, _, _, by simpa using en', hw', .inr ⟨n', hn'', hF'⟩⟩⟩, hrF⟩
termination_by ms => sizeOf ms

/-- A level's feeds, and its partner's, related when the continuations are. -/
theorem levelFeeds_corr {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) {k k' : List Match → List (List Match)} {ms ms' X X' P P' : List Match} {G0 G0' : List Name}
    (h : Corr RM ms ms') (hy : Hygiene G0 P [ms]) (hy' : Hygiene G0' P' [ms']) (hX : LevelRel id X X')
    (hk : ∀ B ∈ levelComp ms, ∀ B' ∈ levelComp ms', LevelRel id B B' →
      ∀ F ∈ k (P ++ B), ∃ F' ∈ k' (P' ++ B'), LevelRel id F F') :
    ∀ F ∈ levelFeeds dep k X P [] ms, ∃ F' ∈ levelFeeds dep k' X' P' [] ms', LevelRel id F F' := fun F hF => by
  rcases (levelFeeds_mem dep k X P [] ms F).1 hF with hF | ⟨B, hB, hF⟩
  · obtain ⟨F', hF', hr⟩ := exclusions_corr hdep hpl ms ms' X X' P P' G0 G0' h hy hy' hX F hF
    exact ⟨F', (levelFeeds_mem dep k' X' P' [] ms' F').2 (.inl hF'), hr⟩
  · obtain ⟨B', hB', hrB⟩ := levelComp_corr ms ms' h B hB
    obtain ⟨F', hF', hr⟩ := hk B hB B' hB' hrB F hF
    exact ⟨F', (levelFeeds_mem dep k' X' P' [] ms' F').2 (.inr ⟨B', hB', hF'⟩), hr⟩

/-- **A projection written again has related feeds**, after related partial feeds. -/
theorem projectionFeeds_corr {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) : ∀ (p p' : Projection) (P P' : List Match) (G0 G0' : List Name), ReordersProjection p p' →
    LevelRel id P P' → (∀ x ∈ p.paths, Hygiene G0 P [x.1]) → (∀ x ∈ p'.paths, Hygiene G0' P' [x.1]) →
    ∀ F ∈ projectionFeeds dep p P, ∃ F' ∈ projectionFeeds dep p' P', LevelRel id F F'
  | p, p', P, P', G0, G0', hr, hP, hy, hy', F, hF => by
    rw [projectionFeeds] at hF
    simp only [List.mem_cons, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hF
    rcases hF with rfl | ⟨c, hc, hF⟩
    · exact ⟨P', by rw [projectionFeeds]; exact .head _, hP⟩
    obtain ⟨c', hc', hrc, hrp⟩ : ∃ c' ∈ p'.children, Corr RM c.1 c'.1 ∧ ReordersProjection c.2 c'.2 := by
      cases p <;> cases p' <;> simp only [ReordersProjection] at hr
      · simp [Projection.children] at hc
      all_goals first | exact hr.elim | exact children_rel _ _ hr c hc
    have := Projection.sizeOf_children hc
    have hyc : ∀ y ∈ c.2.paths, Hygiene G0 P [c.1 ++ y.1] := fun y hy0 =>
      hy _ (mem_paths.2 (.inr ⟨c, hc, y, hy0, rfl⟩))
    have hyc' : ∀ y ∈ c'.2.paths, Hygiene G0' P' [c'.1 ++ y.1] := fun y hy0 =>
      hy' _ (mem_paths.2 (.inr ⟨c', hc', y, hy0, rfl⟩))
    obtain ⟨F', hF', hrF⟩ := levelFeeds_corr hdep hpl (k := projectionFeeds dep c.2) (k' := projectionFeeds dep c'.2) hrc
      (by simpa using hyc _ (mem_paths.2 (.inl rfl))) (by simpa using hyc' _ (mem_paths.2 (.inl rfl))) hP
      (fun B hB B' _ hrB => projectionFeeds_corr hdep hpl c.2 c'.2 (P ++ B) (P' ++ B') G0 G0' hrp (hP.append hrB)
        (fun y hy0 => hygiene_comp (hyc y hy0) hB) (fun y hy0 => hygiene_comp (hyc' y hy0) ‹_›)) F hF
    exact ⟨F', by
      rw [projectionFeeds]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨⟨c', hc'⟩, List.mem_attach _ _, hF'⟩), hrF⟩
termination_by p => sizeOf p

theorem hygiene_paths {s : Specification} (hs : s.Apart) {x : List Match × Projection} (hx : x ∈ s.projection.paths)
    {B : List Match} (hB : B ∈ levelComp s.matchList) : Hygiene (s.given.map (·.name)) B [x.1] := by
  have hd := mem_descendants hx
  simpa using hygiene_comp (hygiene_top (hs.1 _ hd) (hs.2.1 _ hd)) hB

theorem hygiene_level {s : Specification} (hs : s.Apart) : Hygiene (s.given.map (·.name)) [] [s.matchList] := by
  have hd := mem_descendants (s := s) (mem_paths.2 (.inl rfl))
  simpa using hygiene_top (hs.1 _ hd) (hs.2.1 _ hd)

/-- **The feeds of a read apart do not depend on the writing** (jinaga-spec#156),
cut at what each condition depends on or at what its own paths need: each
feed has a partner among the feeds of any writing of it apart (its matches
and conditions, at every depth, in another order): a feed of the same givens
whose matches have the same unknowns and path conditions, and the same
existential conditions, each written again (`LevelRel id`). -/
theorem cutFeeds_reorders {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) {s t : Specification} (hs : s.Apart) (ht : t.Apart)
    (h : s.Reorders t) :
    ∀ f ∈ buildFeedsBy dep s, ∃ F F', f = asFeed s.given F ∧ asFeed t.given F' ∈ buildFeedsBy dep t ∧ LevelRel id F F' := by
  intro f hf
  simp only [buildFeedsBy, feedsOf, List.mem_filter, List.mem_map] at hf
  obtain ⟨⟨F, hF, rfl⟩, htr⟩ := hf
  obtain ⟨F', hF', hr⟩ := levelFeeds_corr hdep hpl (reorders_corr.1 h.2.1) (hygiene_level hs) (hygiene_level ht)
    (levelRel_of_corr .nil) (fun B hB B' hB' hrB => by
      simpa using projectionFeeds_corr hdep hpl _ _ B B' _ _ h.2.2 hrB (fun x hx => hygiene_paths hs hx hB)
        (fun x hx => hygiene_paths ht hx hB')) F hF
  refine ⟨F, F', rfl, List.mem_filter.2 ⟨List.mem_map_of_mem hF', ?_⟩, hr⟩
  rw [← htr]; exact (walksSuccessor_rel hr.paths).symm

/-- **The dependent feeds do not depend on the writing.** -/
theorem dependentFeeds_reorders {s t : Specification} (hs : s.Apart) (ht : t.Apart) (h : s.Reorders t) :
    ∀ f ∈ dependentFeeds s, ∃ F F', f = asFeed s.given F ∧ asFeed t.given F' ∈ dependentFeeds t ∧ LevelRel id F F' :=
  cutFeeds_reorders (by decide) (fun _ h => by cases h) hs ht h

/-- **The feeds cut at what each condition's own paths need do not depend on
the writing** (jinaga-spec#165 T17). -/
theorem ownFeeds_reorders {s t : Specification} (hs : s.Apart) (ht : t.Apart) (h : s.Reorders t) :
    ∀ f ∈ ownFeeds s, ∃ F F', f = asFeed s.given F ∧ asFeed t.given F' ∈ ownFeeds t ∧ LevelRel id F F' :=
  cutFeeds_reorders (by decide) (fun _ h => by cases h) hs ht h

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
theorem cutFeeds_canonical {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) {s : Specification} (hs : s.Apart) :
    ∀ f ∈ buildFeedsBy dep s, f.canonical = true := by
  intro f hf
  simp only [buildFeedsBy, feedsOf, List.mem_filter, List.mem_map] at hf
  obtain ⟨⟨F, hF, rfl⟩, -⟩ := hf
  obtain ⟨-, -, -, hsc, hD⟩ := cut_partner hdep hpl hs.1 hs.2.1 F hF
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
  cutFeeds_canonical (by decide) (fun _ h => by cases h) hs

/-- **Every feed of a read apart cut at what each condition's own paths need
is canonical** (jinaga-spec#165 T16). -/
theorem ownFeeds_canonical {s : Specification} (hs : s.Apart) : ∀ f ∈ ownFeeds s, f.canonical = true :=
  cutFeeds_canonical (by decide) (fun _ h => by cases h) hs

/-- **A read written again has the same feed keys**, as a set, cut at what
each condition depends on or at what its own paths need. -/
theorem cutReadKeys_reorders {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) {s t : Specification} (hs : s.Apart)
    (ht : t.Apart) (h : s.Reorders t) (k) :
    k ∈ (buildFeedsBy dep s).map Specification.readKey ↔ k ∈ (buildFeedsBy dep t).map Specification.readKey := by
  have one : ∀ {s t : Specification}, s.Apart → t.Apart → s.Reorders t →
      k ∈ (buildFeedsBy dep s).map Specification.readKey → k ∈ (buildFeedsBy dep t).map Specification.readKey :=
    fun hs ht h hk => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hk
      obtain ⟨F, F', rfl, hF', hr⟩ := cutFeeds_reorders hdep hpl hs ht h _ hf
      refine List.mem_map.2 ⟨_, hF', ?_⟩
      rw [← h.1]
      exact (readKey_levelRel hr (cutFeeds_canonical hdep hpl hs _ hf)
        (by rw [h.1]; exact cutFeeds_canonical hdep hpl ht _ hF')).symm
  exact ⟨one hs ht h, one ht hs h.symm⟩

/-- **A read written again has the same dependent feed keys**, as a set. -/
theorem dependentReadKeys_reorders {s t : Specification} (hs : s.Apart) (ht : t.Apart) (h : s.Reorders t) (k) :
    k ∈ (dependentFeeds s).map Specification.readKey ↔ k ∈ (dependentFeeds t).map Specification.readKey :=
  cutReadKeys_reorders (by decide) (fun _ h => by cases h) hs ht h k

/-- **A read written again has the same own feed keys**, as a set
(jinaga-spec#165 T17). -/
theorem ownReadKeys_reorders {s t : Specification} (hs : s.Apart) (ht : t.Apart) (h : s.Reorders t) (k) :
    k ∈ (ownFeeds s).map Specification.readKey ↔ k ∈ (ownFeeds t).map Specification.readKey :=
  cutReadKeys_reorders (by decide) (fun _ h => by cases h) hs ht h k

/-- **Every feed cut at what each condition depends on or at what its own
paths need binds each of its labels once**, under `buildFeeds_nodup`'s
hypotheses. -/
theorem cutFeeds_nodup {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) : ∀ f ∈ buildFeedsBy dep s, (names f.matchList).Nodup := by
  intro f hf
  obtain ⟨F, hF, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hf).1
  obtain ⟨-, -, -, -, hD⟩ := cut_partner hdep hpl hwf hd F hF
  exact nodup_within (names_within_declared F) (by simpa using hD.nodup)

/-- **Every dependent feed binds each of its labels once.** -/
theorem dependentFeeds_nodup {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) : ∀ f ∈ dependentFeeds s, (names f.matchList).Nodup :=
  cutFeeds_nodup (by decide) (fun _ h => by cases h) hwf hd

/-- **Every feed cut at what each condition's own paths need binds each of
its labels once** (jinaga-spec#165 T16). -/
theorem ownFeeds_nodup {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) : ∀ f ∈ ownFeeds s, (names f.matchList).Nodup :=
  cutFeeds_nodup (by decide) (fun _ h => by cases h) hwf hd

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
