import JinagaSpec.Proofs.DependentNeeded

/-!
# A unit's conditions, with what each depends on

`holdersOf` pairs each negative condition of a unit with the match it is
written on and the labels of the matches whose conditions every writing walks
before it (`priorMatches`). `unitTrips` lists them, condition by condition
(`holdersOf_eq`, `negativesOf_eq`). A unit written again has its conditions
written again, each on the same match and depending on the same labels
(`trips_corr`), and every condition a condition depends on is walked before it
(`trips_prec`).
-/
namespace JinagaSpec

mutual
  /-- Each match `flatten` joins into the level, with the labels it depends on
  inside the level (`priorMatches` with no enclosing labels). -/
  def pairsM (before : List Match) : List Match → List (Match × List Name)
    | [] => []
    | .mk u cs :: rest =>
      let p := declaredMatches (needed (.mk u cs) before)
      (.mk u (cs.filter (!·.isPositive)), p) ::
        ((pairsC cs).map (fun q => (q.1, p ++ [u.name] ++ q.2)) ++ pairsM (before ++ [.mk u cs]) rest)

  def pairsC : List Condition → List (Match × List Name)
    | [] => []
    | .path _ :: cs => pairsC cs
    | .existential false _ :: cs => pairsC cs
    | .existential true ms :: cs => pairsM [] ms ++ pairsC cs
end

/-- Prefix the labels a match depends on with the enclosing ones. -/
abbrev withOuter (outer : List Name) (q : Match × List Name) : Match × List Name := (q.1, outer ++ q.2)

mutual
  theorem zip_priorMatches : ∀ (outer : List Name) (before ms : List Match),
      (priorMatches outer before ms).length = (flatten ms).length ∧
        (flatten ms).zip (priorMatches outer before ms) = (pairsM before ms).map (withOuter outer)
    | _, _, [] => by simp [priorMatches, flatten, flattenMatches, pairsM]
    | outer, before, .mk u cs :: rest => by
      obtain ⟨hl1, hz1⟩ := zip_priorConditions (outer ++ declaredMatches (needed (.mk u cs) before) ++ [u.name]) cs
      obtain ⟨hl2, hz2⟩ := zip_priorMatches outer (before ++ [.mk u cs]) rest
      rw [flatten_cons_eq, priorMatches, pairsM]
      refine ⟨by simp only [List.length_cons, List.length_append, hl2, hl1], ?_⟩
      rw [List.zip_cons_cons, List.zip_append hl1.symm, hz1, hz2]
      simp [Function.comp_def, List.append_assoc]

  theorem zip_priorConditions : ∀ (outer : List Name) (cs : List Condition),
      (priorConditions outer cs).length = (cs.flatMap liftedOf).length ∧
        (cs.flatMap liftedOf).zip (priorConditions outer cs) = (pairsC cs).map (withOuter outer)
    | _, [] => by simp [priorConditions, pairsC]
    | outer, .path _ :: cs => by
      simpa [priorConditions, pairsC, liftedOf] using zip_priorConditions outer cs
    | outer, .existential false _ :: cs => by
      simpa [priorConditions, pairsC, liftedOf] using zip_priorConditions outer cs
    | outer, .existential true ms :: cs => by
      obtain ⟨hl1, hz1⟩ := zip_priorMatches outer [] ms
      obtain ⟨hl2, hz2⟩ := zip_priorConditions outer cs
      simp only [priorConditions, pairsC, List.flatMap_cons, liftedOf, List.length_append, hl1, hl2, true_and]
      rw [List.zip_append hl1.symm, hz1, hz2, List.map_append]
end

/-- A condition of a unit: the match it is written on, the labels it depends
on, and its level. -/
abbrev Trip := (Name × List Name) × List Match

/-- Each negative condition of a unit's level, with the match it is written on
and the labels it depends on. -/
def unitTrips (ms : List Match) : List Trip :=
  (pairsM [] ms).flatMap fun q => q.1.negatives.map fun ns => ((q.1.unknown.name, q.2), ns)

theorem holdersOf_eq (ms : List Match) : holdersOf ms = (unitTrips ms).map (·.1) := by
  rw [holdersOf, (zip_priorMatches [] [] ms).2, unitTrips, List.flatMap_map, List.map_flatMap]
  simp [Function.comp_def]

theorem negativesOf_eq (ms : List Match) : negativesOf ms = (unitTrips ms).map (·.2) := by
  have h := congrArg (List.map Prod.fst) (zip_priorMatches [] [] ms).2
  rw [List.map_fst_zip (by rw [(zip_priorMatches [] [] ms).1]; exact Nat.le_refl _), List.map_map] at h
  rw [negativesOf, h, unitTrips, List.flatMap_map, List.map_flatMap]
  simp [Function.comp_def]

/-! ## A unit written again -/

/-- What `pairsC` takes from a condition. -/
def pairOf : Condition → List (Match × List Name)
  | .existential true ms => pairsM [] ms
  | _ => []

theorem pairsC_eq : ∀ cs : List Condition, pairsC cs = cs.flatMap pairOf
  | [] => by simp [pairsC]
  | .path _ :: cs => by simp [pairsC, pairOf, pairsC_eq cs]
  | .existential e _ :: cs => by cases e <;> simp [pairsC, pairOf, pairsC_eq cs]

/-- A unit's entries, given the labels of what it needs. -/
def unitPairs (D : List Name) : Match → List (Match × List Name)
  | .mk u cs => (.mk u (cs.filter (!·.isPositive)), D) :: (pairsC cs).map (fun q => (q.1, D ++ [u.name] ++ q.2))

/-- The matches before `m` in a level whose labels are told apart. -/
abbrev before (ms : List Match) (m : Match) : List Match := ms.takeWhile (·.unknown.name != m.unknown.name)

theorem before_eq {pre post : List Match} {m : Match} (h : (names (pre ++ m :: post)).Nodup) :
    before (pre ++ m :: post) m = pre := by
  have hpre : ∀ x ∈ pre, x.unknown.name ≠ m.unknown.name := fun x hx e => by
    have := (List.nodup_append.1 (by simpa [names] using h)).2.2 _ (List.mem_map_of_mem hx)
    exact this _ (List.mem_cons_self ..) e
  rw [before, List.takeWhile_append_of_pos (by simpa using hpre), List.takeWhile_cons_of_neg (by simp)]; simp

theorem pairsM_eq : ∀ (pre ms : List Match), (names (pre ++ ms)).Nodup →
    pairsM pre ms = ms.flatMap fun m => unitPairs (declaredMatches (needed m (pre ++ before ms m))) m
  | _, [], _ => by simp [pairsM]
  | pre, .mk u cs :: rest, hnd => by
    have ih := pairsM_eq (pre ++ [.mk u cs]) rest (by simpa using hnd)
    rw [pairsM, ih, List.flatMap_cons]
    have hb : before (.mk u cs :: rest) (.mk u cs) = [] := by simp
    simp only [hb, List.append_nil, unitPairs, List.cons_append]
    congr 2
    refine flatMap_congr fun x hx => ?_
    have hne : u.name ≠ x.unknown.name := fun e => by
      have := (List.nodup_append.1 (by simpa [names] using hnd)).2.1
      simp only [List.nodup_cons] at this
      exact this.1 (e ▸ List.mem_map_of_mem hx)
    simp [before, List.takeWhile_cons, hne]

/-- Two entries: matches written again, depending on the same labels. -/
def PR (q q' : Match × List Name) : Prop := RM q.1 q'.1 ∧ ∀ x, x ∈ q.2 ↔ x ∈ q'.2

/-- **A level written again has its units' entries written again.** -/
theorem pairs_corr : ∀ (ms ms' : List Match) (S S' : List Name), Corr RM ms ms' → ScopedMatches S ms → Distinct S ms →
    ScopedMatches S' ms' → Distinct S' ms' → Corr PR (pairsM [] ms) (pairsM [] ms')
  | ms, ms', S, S', h, hsc, hd, hsc', hd' => by
    have hn := (names_sublist ms).nodup hd.1
    have hn' := (names_sublist ms').nodup hd'.1
    have hf := noForward_of_distinct hsc hd
    have hf' := noForward_of_distinct hsc' hd'
    rw [pairsM_eq [] ms (by simpa using hn), pairsM_eq [] ms' (by simpa using hn')]
    refine h.flatMap' fun m hm m' hm' hr => ?_
    obtain ⟨pre, post, e⟩ := List.append_of_mem hm
    obtain ⟨pre', post', e'⟩ := List.append_of_mem hm'
    have hD : ∀ x, x ∈ declaredMatches (needed m ([] ++ before ms m)) ↔ x ∈ declaredMatches (needed m' ([] ++ before ms' m')) := by
      rw [List.nil_append, List.nil_append, e, e', before_eq (e ▸ hn), before_eq (e' ▸ hn')]
      intro x
      exact ⟨declared_needed_imp h hr e e' hf hf' hn x,
        declared_needed_imp h.rmSymm (rm_symm _ _ hr) e' e hf' hf hn' x⟩
    obtain ⟨u, cs⟩ := m; obtain ⟨u', cs'⟩ := m'
    obtain ⟨rfl, hc⟩ := rm_iff.1 hr
    refine .cons ⟨rm_iff.2 ⟨rfl, hc.filter fun _ _ h => by rw [h.isPositive]⟩, hD⟩ ?_
    refine Corr.map (r := PR) ?_ fun q q' ⟨h1, h2⟩ => ⟨h1, fun x => by simp only [List.mem_append, hD, h2]⟩
    rw [pairsC_eq, pairsC_eq]
    refine hc.flatMap' fun c hcm c' hc'm hrc => ?_
    cases c with
    | path => rw [rc_path.1 hrc]; exact .nil
    | existential e ns =>
      obtain ⟨ns', rfl, hns⟩ := rc_existential.1 hrc
      cases e with
      | false => exact .nil
      | true =>
        have hm'c : Condition.existential true ns' ∈ (Match.mk u cs').conditions := hc'm
        exact pairs_corr ns ns' _ _ hns (scoped_cond hsc hm hcm) (distinct_cond hd hm hcm)
          (scoped_cond hsc' hm' hm'c) (distinct_cond hd' hm' hm'c)
termination_by ms => sizeOf ms
decreasing_by exact sizeOf_cond_lt hm hcm

/-- A unit written again has its conditions written again, each on the same
match and depending on the same labels. -/
def TR (t t' : (Name × List Name) × List Match) : Prop :=
  t.1.1 = t'.1.1 ∧ (∀ x, x ∈ t.1.2 ↔ x ∈ t'.1.2) ∧ Corr RM t.2 t'.2

theorem trips_corr {ms ms' : List Match} {S S' : List Name} (h : Corr RM ms ms') (hsc : ScopedMatches S ms)
    (hd : Distinct S ms) (hsc' : ScopedMatches S' ms') (hd' : Distinct S' ms') : Corr TR (unitTrips ms) (unitTrips ms') :=
  (pairs_corr ms ms' S S' h hsc hd hsc' hd').flatMap fun _ _ ⟨hr, hA⟩ =>
    hr.negatives.map fun _ _ hns => ⟨congrArg Label.name hr.unknown, hA, hns⟩

/-! ## A condition's dependencies are walked before it -/

theorem needed_sublist {m : Match} : ∀ pre : List Match, (needed m pre).Sublist pre
  | [] => by simp [needed]
  | h :: t => by
    change (if _ then h :: needed m t else needed m t).Sublist _
    split
    · exact (needed_sublist t).cons_cons h
    · exact (needed_sublist t).cons h

theorem needed_sub {m x : Match} {pre : List Match} (h : x ∈ needed m pre) : x ∈ pre := (needed_sublist pre).subset h

/-- No entry depends on the match of an entry at or after it. -/
def PrecP (L : List (Match × List Name)) : Prop :=
  L.Pairwise (fun a b => b.1.unknown.name ∉ a.2) ∧ ∀ a ∈ L, a.1.unknown.name ∉ a.2

theorem declaredConditions_existential (e : Bool) (ns : List Match) (cs : List Condition) :
    declaredConditions (.existential e ns :: cs) = declaredMatches ns ++ declaredConditions cs := by
  rw [declaredConditions]

mutual
  theorem prec_pairsM : ∀ (pre ms : List Match), (declaredMatches ms).Nodup →
      (∀ x ∈ declaredMatches ms, x ∉ declaredMatches pre) →
      PrecP (pairsM pre ms) ∧ ∀ q ∈ pairsM pre ms, q.1.unknown.name ∈ declaredMatches ms ∧
        ∀ x ∈ q.2, x ∈ declaredMatches pre ∨ x ∈ declaredMatches ms
    | _, [], _, _ => by simp [pairsM, PrecP]
    | pre, .mk u cs :: rest, hnd, hpre => by
      simp only [declaredMatches, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd
      obtain ⟨hu, hcsn, hrn, hdis⟩ := hnd
      have hpre' : ∀ x, (x = u.name ∨ x ∈ declaredConditions cs ∨ x ∈ declaredMatches rest) → x ∉ declaredMatches pre :=
        fun x hx => hpre x (by simp only [declaredMatches, List.mem_cons, List.mem_append]; exact hx)
      obtain ⟨⟨hcp, hcs⟩, hci⟩ := prec_pairsC cs hcsn
      have hD : ∀ x ∈ declaredMatches (needed (.mk u cs) pre), x ∈ declaredMatches pre := fun x hx => by
        obtain ⟨y, hy, hx⟩ := mem_declared.1 hx; exact mem_declared.2 ⟨y, needed_sub hy, hx⟩
      obtain ⟨⟨hrp, hrs⟩, hri⟩ := prec_pairsM (pre ++ [.mk u cs]) rest hrn (fun x hx h => by
        rw [declared_append, List.mem_append] at h
        rcases h with h | h
        · exact hpre' x (.inr (.inr hx)) h
        · simp only [declaredMatches, List.append_nil, List.mem_cons] at h
          rcases h with rfl | h
          · exact hu.2 hx
          · exact hdis x h x hx rfl)
      rw [pairsM]
      refine ⟨⟨List.pairwise_cons.2 ⟨fun b hb => ?_, List.pairwise_append.2 ⟨?_, hrp, ?_⟩⟩, ?_⟩, ?_⟩
      · rcases List.mem_append.1 hb with hb | hb
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
          exact fun h => hpre' _ (.inr (.inl (hci q hq).1)) (hD _ h)
        · exact fun h => hpre' _ (.inr (.inr (hri b hb).1)) (hD _ h)
      · rw [List.pairwise_map]
        refine hcp.imp_of_mem fun {a b} ha hb h hin => ?_
        simp only [List.mem_append, List.mem_singleton] at hin
        rcases hin with (hin | e) | hin
        · exact hpre' _ (.inr (.inl (hci b hb).1)) (hD _ hin)
        · exact hu.1 (e ▸ (hci b hb).1)
        · exact h hin
      · intro a ha b hb hin
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
        have hbn := (hri b hb).1
        simp only [List.mem_append, List.mem_singleton] at hin
        rcases hin with (hin | e) | hin
        · exact hpre' _ (.inr (.inr hbn)) (hD _ hin)
        · exact hu.2 (e ▸ hbn)
        · exact hdis _ ((hci q hq).2 _ hin) _ hbn rfl
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact fun h => hpre' _ (.inl rfl) (hD _ h)
        rcases List.mem_append.1 ha with ha | ha
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
          intro hin
          simp only [List.mem_append, List.mem_singleton] at hin
          rcases hin with (hin | e) | hin
          · exact hpre' _ (.inr (.inl (hci q hq).1)) (hD _ hin)
          · exact hu.1 (e ▸ (hci q hq).1)
          · exact hcs q hq hin
        · exact hrs a ha
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨by simp [declaredMatches], fun x hx => .inl (hD x hx)⟩
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
          refine ⟨by simp [declaredMatches, (hci q hq').1], fun x hx => ?_⟩
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx | rfl) | hx
          · exact .inl (hD x hx)
          · exact .inr (by simp [declaredMatches])
          · exact .inr (by simp [declaredMatches, (hci q hq').2 x hx])
        · obtain ⟨h1, h2⟩ := hri q hq
          refine ⟨by simp [declaredMatches, h1], fun x hx => ?_⟩
          rcases h2 x hx with h | h
          · rw [declared_append, List.mem_append] at h
            rcases h with h | h
            · exact .inl h
            · exact .inr (by simp [declaredMatches] at h ⊢; rcases h with h | h <;> simp [h])
          · exact .inr (by simp [declaredMatches, h])

  theorem prec_pairsC : ∀ (cs : List Condition), (declaredConditions cs).Nodup →
      PrecP (pairsC cs) ∧ ∀ q ∈ pairsC cs, q.1.unknown.name ∈ declaredConditions cs ∧ ∀ x ∈ q.2, x ∈ declaredConditions cs
    | [], _ => by simp [pairsC, PrecP]
    | .path pc :: cs, hnd => by
      have e : declaredConditions (.path pc :: cs) = declaredConditions cs := by rw [declaredConditions]
      have e' : pairsC (.path pc :: cs) = pairsC cs := by rw [pairsC]
      rw [e] at hnd ⊢; rw [e']; exact prec_pairsC cs hnd
    | .existential false ns :: cs, hnd => by
      rw [declaredConditions_existential, List.nodup_append] at hnd
      obtain ⟨h1, h2⟩ := prec_pairsC cs hnd.2.1
      have e' : pairsC (.existential false ns :: cs) = pairsC cs := by rw [pairsC]
      rw [e']
      exact ⟨h1, fun q hq => by
        rw [declaredConditions_existential]; simp only [List.mem_append]
        exact ⟨.inr (h2 q hq).1, fun x hx => .inr ((h2 q hq).2 x hx)⟩⟩
    | .existential true ns :: cs, hnd => by
      rw [declaredConditions_existential, List.nodup_append] at hnd
      obtain ⟨⟨hmp, hms⟩, hmi⟩ := prec_pairsM [] ns hnd.1 (by simp [declaredMatches])
      obtain ⟨⟨hcp, hcs⟩, hci⟩ := prec_pairsC cs hnd.2.1
      rw [pairsC, declaredConditions_existential]
      refine ⟨⟨List.pairwise_append.2 ⟨hmp, hcp, fun a ha b hb hin => ?_⟩, fun a ha => ?_⟩, fun q hq => ?_⟩
      · rcases (hmi a ha).2 _ hin with h | h
        · simp [declaredMatches] at h
        · exact hnd.2.2 _ h _ (hci b hb).1 rfl
      · rcases List.mem_append.1 ha with ha | ha
        · exact hms a ha
        · exact hcs a ha
      · simp only [List.mem_append]
        rcases List.mem_append.1 hq with hq | hq
        · refine ⟨.inl (hmi q hq).1, fun x hx => .inl ?_⟩
          rcases (hmi q hq).2 x hx with h | h
          · simp [declaredMatches] at h
          · exact h
        · exact ⟨.inr (hci q hq).1, fun x hx => .inr ((hci q hq).2 x hx)⟩
end

/-- **Every condition a unit's condition depends on comes before it.** -/
theorem trips_prec {ms : List Match} (hnd : (declaredMatches ms).Nodup) :
    (unitTrips ms).Pairwise (fun a b => b.1.1 ∉ a.1.2) ∧ ∀ a ∈ unitTrips ms, a.1.1 ∉ a.1.2 := by
  obtain ⟨⟨hp, hs⟩, -⟩ := prec_pairsM [] ms hnd (by simp [declaredMatches])
  rw [unitTrips]
  refine ⟨List.pairwise_flatMap.2 ⟨fun q hq => ?_, hp.imp fun h x hx y hy => ?_⟩, fun a ha => ?_⟩
  · rw [List.pairwise_map]; exact List.pairwise_of_forall fun _ _ => hs q hq
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact h
  · obtain ⟨q, hq, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha; exact hs q hq

/-- **Of a unit's conditions, with data attached, those `b` depends on are
before it.** -/
theorem filter_prior {σ : Type} {ms : List Match} (hnd : (declaredMatches ms).Nodup) {A C : List (Trip × σ)}
    {b : Trip × σ} (hT : (A ++ b :: C).map (·.1) = unitTrips ms) :
    (A ++ b :: C).filter (fun r => b.1.1.2.contains r.1.1.1) = A.filter (fun r => b.1.1.2.contains r.1.1.1) := by
  have hpr := trips_prec hnd
  rw [← hT, List.map_append, List.map_cons] at hpr
  rw [List.filter_append, (List.filter_eq_nil_iff (l := b :: C)).2 fun r hr => ?_, List.append_nil]
  rw [List.contains_iff_mem]
  rcases List.mem_cons.1 hr with rfl | hr
  · exact hpr.2 _ (List.mem_append_right _ (.head _))
  · exact (List.pairwise_cons.1 (List.pairwise_append.1 hpr.1).2.1).1 _ (List.mem_map_of_mem hr)

end JinagaSpec
