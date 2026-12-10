import JinagaSpec.Proofs.DependentFeeds

/-!
# A writing that cuts a condition where the dependent cut does

Theorem 5's writing (jinaga-spec#156): to make the excluding feed at a
condition cut as written what the dependent cut makes of it, write before the
condition only what it depends on. At a level, the matches the unit needs
first, then the unit, then the rest (`focus`); inside the unit, the
condition's enclosing positive conditions first, and the condition first
among its own match's negative conditions (`focus_trips`). Such a writing is
a writing of the read (`Corr RM`), stays in scope (`KeepsScope`), and puts before
the condition only conditions on matches it depends on (`Tight`).
-/
namespace JinagaSpec

/-! ## Writing a level again keeps it in scope -/

/-- Writing `ms` as `ms'` keeps it in scope, wherever its labels are told apart. -/
def KeepsScope (ms ms' : List Match) : Prop := ∀ S, ScopedMatches S ms → Distinct S ms → ScopedMatches S ms'

theorem KeepsScope.refl (ms : List Match) : KeepsScope ms ms := fun _ h _ => h

theorem distinct_prefix {S : List Name} {a b : List Match} (h : Distinct S (a ++ b)) : Distinct S a := by
  rw [Distinct, declared_append] at h
  exact ⟨(List.nodup_append.1 h.1).1, fun x hx => h.2 x (List.mem_append_left _ hx)⟩

/-- Writings of the parts of a level are a writing of the level. -/
theorem KeepsScope.append {a a' b b' : List Match} (ha : KeepsScope a a') (hb : KeepsScope b b') (hn : ∀ x, x ∈ names a ↔ x ∈ names a') :
    KeepsScope (a ++ b) (a' ++ b') := fun S hs hd => by
  rw [scopedMatches_append] at hs ⊢
  refine ⟨ha S hs.1 (distinct_prefix hd), scopedMatches_mono _ _ _ (fun x hx => ?_) (hb _ hs.2 hd.after)⟩
  rw [mem_scopeAfter] at hx ⊢; exact hx.imp_left (hn x).1

theorem corr_eq_perm {α : Type} {xs ys : List α} (h : Corr (· = ·) xs ys) : xs.Perm ys := by
  obtain ⟨zs, rfl, h2, h3⟩ := h
  rwa [List.map_congr_left fun p hp => h3 p hp]

mutual
  /-- A level written again declares the same labels. -/
  theorem declared_corr_eq : ∀ (ms ms' : List Match), Corr RM ms ms' → Corr (· = ·) (declaredMatches ms) (declaredMatches ms')
    | ms, ms', h => by
      rw [declared_flatMap ms, declared_flatMap ms']
      exact h.flatMap' fun m hm m' _ hr =>
        have : sizeOf m < sizeOf ms := List.sizeOf_lt_of_mem hm
        declared_rm_eq m m' hr
  termination_by ms => sizeOf ms

  theorem declared_rm_eq : ∀ (m m' : Match), RM m m' → Corr (· = ·) (declaredMatches [m]) (declaredMatches [m'])
    | .mk u cs, .mk u' cs', h => by
      obtain ⟨rfl, hc⟩ := rm_iff.1 h
      simp only [declaredMatches, List.append_nil]
      refine .cons rfl ?_
      rw [declaredConditions_eq_flatMap, declaredConditions_eq_flatMap]
      refine hc.flatMap' fun c hcm c' _ hrc => ?_
      cases c with
      | path => rw [rc_path.1 hrc]; simpa [declaredConditions] using (Corr.nil : Corr (· = ·) ([] : List Name) [])
      | existential e ns =>
        obtain ⟨ns', rfl, hns⟩ := rc_existential.1 hrc
        have : sizeOf ns < 1 + sizeOf u + sizeOf cs := by
          have := List.sizeOf_lt_of_mem hcm; simp at this; omega
        simpa [declaredConditions] using declared_corr_eq ns ns' hns
  termination_by m => sizeOf m
  decreasing_by all_goals simp_wf; assumption
end

theorem Distinct.corr {S : List Name} {ms ms' : List Match} (h : Corr RM ms ms') (hd : Distinct S ms) : Distinct S ms' :=
  have hp := corr_eq_perm (declared_corr_eq ms ms' h)
  ⟨hp.nodup_iff.1 hd.1, fun x hx => hd.2 x (hp.symm.subset hx)⟩

mutual
  /-- Matches that declare each label once, none in scope and none reserved,
  are well named. -/
  theorem wellNamed_of_distinct : ∀ (S : List Name) (ms : List Match), Distinct S ms →
      (∀ x ∈ declaredMatches ms, isReserved x = false) → WellNamedMatches S ms
    | _, [], _, _ => trivial
    | S, .mk u cs :: rest, hd, hr => by
      obtain ⟨hnd, hS⟩ := hd
      simp only [declaredMatches, List.nodup_cons, List.mem_append, not_or, List.mem_cons, forall_eq_or_imp] at hnd hS hr
      obtain ⟨⟨hu1, hu2⟩, hn⟩ := hnd
      refine ⟨hS.1, hr.1, wellNamedConditions_of_distinct _ cs ⟨(List.nodup_append.1 hn).1, fun x hx h => ?_⟩
        fun x hx => hr.2 x (.inl hx), wellNamed_of_distinct _ rest ⟨(List.nodup_append.1 hn).2.1, fun x hx h => ?_⟩
        fun x hx => hr.2 x (.inr hx)⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact hu1 hx
        · exact hS.2 x (.inl hx) h
      · rcases List.mem_cons.1 h with rfl | h
        · exact hu2 hx
        · exact hS.2 x (.inr hx) h

  theorem wellNamedConditions_of_distinct : ∀ (S : List Name) (cs : List Condition),
      (declaredConditions cs).Nodup ∧ (∀ x ∈ declaredConditions cs, x ∉ S) →
      (∀ x ∈ declaredConditions cs, isReserved x = false) → WellNamedConditions S cs
    | _, [], _, _ => trivial
    | S, .path _ :: cs, hd, hr => ⟨trivial, wellNamedConditions_of_distinct S cs (by simpa [declaredConditions] using hd)
        (by simpa [declaredConditions] using hr)⟩
    | S, .existential _ ms :: cs, ⟨hnd, hS⟩, hr => by
      simp only [declaredConditions, List.mem_append] at hnd hS hr
      exact ⟨wellNamed_of_distinct S ms ⟨(List.nodup_append.1 hnd).1, fun x hx => hS x (.inl hx)⟩ fun x hx => hr x (.inl hx),
        wellNamedConditions_of_distinct S cs ⟨(List.nodup_append.1 hnd).2.1, fun x hx => hS x (.inr hx)⟩
          fun x hx => hr x (.inr hx)⟩
end

/-! ## A level in an order that keeps each match after what it needs -/

/-- **A level reordered with each match after those it needs stays in scope.** -/
theorem scoped_perm : ∀ {L' L : List Match} {S : List Name}, L'.Perm L → ScopedMatches S L → Distinct S L → NoForward L' →
    ScopedMatches S L'
  | [], _, _, _, _, _, _ => trivial
  | .mk u cs :: R', L, S, hp, hs, hd, hf => by
    obtain ⟨A, B, rfl⟩ := List.append_of_mem (hp.subset (.head _))
    have hR : R'.Perm (A ++ B) := (List.perm_cons _).1 (hp.trans List.perm_middle)
    have e : declaredMatches (A ++ Match.mk u cs :: B) =
        declaredMatches A ++ (declaredMatches [Match.mk u cs] ++ declaredMatches B) := by
      rw [declared_append, ← declared_append [Match.mk u cs] B]; rfl
    have hdA := e ▸ hd.1
    have hdis := (List.nodup_append.1 hdA).2.2
    have hdis' := (List.nodup_append.1 (List.nodup_append.1 hdA).2.1).2.2
    rw [scopedMatches_append] at hs
    obtain ⟨hsA, hsy, hsB⟩ : ScopedMatches S A ∧ ScopedConditions (u.name :: scopeAfter S A) (scopeAfter S A) cs ∧
        ScopedMatches (u.name :: scopeAfter S A) B := ⟨hs.1, hs.2⟩
    have hu : u.name ∈ declaredMatches [Match.mk u cs] := by simp [declaredMatches]
    refine ⟨scopedConditions_shrink cs u.name _ S hsy fun x hx hxA => ?_, scoped_perm hR ?_ ⟨?_, fun x hx h => ?_⟩
      (List.pairwise_cons.1 hf).2⟩
    · rw [mem_scopeAfter] at hxA
      refine hxA.resolve_left fun hxn => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hxn
      have hvd : v.unknown.name ∉ declaredMatches [Match.mk u cs] := fun h =>
        hdis _ ((names_sublist A).subset (List.mem_map_of_mem hv)) _ (List.mem_append_left _ h) rfl
      have := needs_of_used (by simpa [usedInMatches] using hx) hvd
      rw [(List.pairwise_cons.1 hf).1 v (hR.symm.subset (List.mem_append_left _ hv))] at this; cases this
    · rw [scopedMatches_append]
      exact ⟨scopedMatches_mono _ _ _ (fun x hx => .tail _ hx) hsA, scopedMatches_mono _ _ _ (fun x hx => by
        rw [mem_scopeAfter]; rcases List.mem_cons.1 hx with rfl | hx
        · exact .inr (.head _)
        · rw [mem_scopeAfter] at hx; exact hx.imp_right (.tail _)) hsB⟩
    · rw [declared_append]
      exact hdA.sublist ((List.sublist_append_right _ _).append_left _)
    · rw [declared_append] at hx
      rcases List.mem_cons.1 h with rfl | h
      · rcases List.mem_append.1 hx with hx | hx
        · exact hdis _ hx _ (List.mem_append_left _ hu) rfl
        · exact hdis' _ hu _ hx rfl
      · exact hd.2 x (by rw [e]; rcases List.mem_append.1 hx with hx | hx <;> simp [hx]) h


/-! ## Writing a level again -/

theorem corr_rm_refl (ms : List Match) : Corr RM ms ms := reorders_corr.1 ⟨ms, reordersMatches_refl ms, .refl _⟩

theorem Corr.rmTrans {a b c : List Match} (h : Corr RM a b) (h' : Corr RM b c) : Corr RM a c :=
  (h.trans h').mono' fun x _ z _ ⟨y, h1, h2⟩ => rm_trans x y z h1 h2

theorem Corr.rmPerm {a a' b : List Match} (h : Corr RM a b) (hp : a.Perm a') : Corr RM a' b :=
  (h.rmSymm.perm hp).rmSymm

theorem KeepsScope.trans {a b c : List Match} (h : KeepsScope a b) (h' : KeepsScope b c) (hc : Corr RM a b) : KeepsScope a c :=
  fun S hs hd => h' S (h S hs hd) (hd.corr hc)

/-- **A match with a condition written again, and moved first, keeps scope.** -/
theorem keeps_unit {u : Label} {cs1 cs2 : List Condition} {e : Bool} {ns ns' : List Match} (hk : KeepsScope ns ns') :
    KeepsScope [.mk u (cs1 ++ .existential e ns :: cs2)] [.mk u (.existential e ns' :: (cs1 ++ cs2))] := fun S hs hd => by
  refine ⟨(scopedConditions_iff _).2 fun c hc => ?_, trivial⟩
  have hs' := (scopedConditions_iff _).1 hs.1
  rcases List.mem_cons.1 hc with rfl | hc
  · have hc0 : Condition.existential e ns ∈ (Match.mk u (cs1 ++ .existential e ns :: cs2)).conditions := by simp
    exact scopedMatches_mono _ _ _ (fun x hx => by simpa [names, or_comm] using hx)
      (hk _ (scoped_cond hs (.head _) hc0) (distinct_cond hd (.head _) hc0))
  · exact hs' c (by rcases List.mem_append.1 hc with h | h <;> simp [h])

/-! ## A unit's conditions, match by match -/

/-- A condition of a unit: the match it is written on, the labels it depends
on, and its level. -/
abbrev Trip := (Name × List Name) × List Match

/-- A condition with the labels `D` before those it depends on. -/
abbrev Trip.pre (D : List Name) (t : Trip) : Trip := ((t.1.1, D ++ t.1.2), t.2)

/-- What a condition contributes to its unit's conditions: a positive one, its level's. -/
def condTrips : Condition → List Trip
  | .existential true ns => unitTrips ns
  | _ => []

theorem flatMap_withOuter (D : List Name) (L : List (Match × List Name)) :
    (L.map (withOuter D)).flatMap (fun q => q.1.negatives.map fun ns => ((q.1.unknown.name, q.2), ns)) =
      (L.flatMap fun q => q.1.negatives.map fun ns => ((q.1.unknown.name, q.2), ns)).map (Trip.pre D) := by
  simp [List.flatMap_map, List.map_flatMap, Function.comp_def]

/-- **A unit's conditions**: its match's negative ones, then each positive
condition's level's, inside the match. -/
theorem unitTrips_unit (u : Label) (cs : List Condition) :
    unitTrips [.mk u cs] = (Match.mk u cs).negatives.map (((u.name, []), ·)) ++
      (cs.flatMap condTrips).map (Trip.pre [u.name]) := by
  have hn : (Match.mk u (cs.filter (!·.isPositive))).negatives = (Match.mk u cs).negatives := by
    simp only [Match.negatives, List.filterMap_filter]
    congr 1; funext c; rcases c with _ | ⟨_ | _, _⟩ <;> rfl
  have hc : (pairsC cs).flatMap (fun q => q.1.negatives.map fun ns => ((q.1.unknown.name, q.2), ns)) =
      cs.flatMap condTrips := by
    rw [pairsC_eq, List.flatMap_assoc]
    refine flatMap_congr fun c _ => ?_
    rcases c with _ | ⟨_ | _, _⟩ <;> rfl
  have e := flatMap_withOuter [u.name] (pairsC cs)
  simp only [unitTrips, pairsM, needed, List.foldr_nil, declaredMatches, List.nil_append, List.flatMap_cons, hn,
    List.append_nil, List.cons_append]
  rw [show (fun q : Match × List Name => (q.1, u.name :: q.2)) = withOuter [u.name] from rfl, e, hc]; rfl

theorem unitPairs_eq (D : List Name) (m : Match) : unitPairs D m = (unitPairs [] m).map (withOuter D) := by
  obtain ⟨u, cs⟩ := m; simp [unitPairs, Function.comp_def]

/-- **A level's conditions**: each unit's, after the labels of what it needs. -/
theorem unitTrips_level {ms : List Match} (hn : (names ms).Nodup) :
    unitTrips ms = ms.flatMap fun x => (unitTrips [x]).map (Trip.pre (declaredMatches (needed x (before ms x)))) := by
  have h1 : ∀ x : Match, pairsM [] [x] = unitPairs [] x := fun x => by
    rw [pairsM_eq [] [x] (by simp [names])]; simp [before, needed, declaredMatches]
  rw [unitTrips, pairsM_eq [] ms (by simpa using hn), List.flatMap_assoc]
  refine flatMap_congr fun x _ => ?_
  rw [unitTrips, h1, unitPairs_eq, List.nil_append, flatMap_withOuter]

theorem trip_holder {y : Match} (hnd : (declaredMatches [y]).Nodup) {r : Trip} (hr : r ∈ unitTrips [y]) :
    r.1.1 ∈ declaredMatches [y] := by
  obtain ⟨q, hq, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hr
  exact ((prec_pairsM [] [y] hnd (by simp [declaredMatches])).2 q hq).1

/-! ## A condition written first -/

/-- `T` has a condition on `h`, depending on the labels `A`, of level `n'`,
after only conditions on matches of `A`: cut at what it depends on, its
excluding feed is the one cut as written. -/
def Focused (T : List Trip) (h : Name) (A : List Name) (n' : List Match) : Prop :=
  ∃ H1 q H2, T = H1 ++ q :: H2 ∧ q.1.1 = h ∧ (∀ x, x ∈ q.1.2 ↔ x ∈ A) ∧ q.2 = n' ∧ ∀ r ∈ H1, r.1.1 ∈ A

theorem Focused.pre {T : List Trip} {h : Name} {A : List Name} {n' : List Match} (D : List Name)
    (hf : Focused T h A n') : Focused (T.map (Trip.pre D)) h (D ++ A) n' := by
  obtain ⟨H1, q, H2, rfl, h1, h2, h3, h4⟩ := hf
  refine ⟨H1.map (Trip.pre D), Trip.pre D q, H2.map (Trip.pre D), by simp, h1, fun x => ?_, h3, fun r hr => ?_⟩
  · simp [h2]
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr; exact List.mem_append_right _ (h4 r0 hr0)

theorem Focused.after {T : List Trip} {h : Name} {A : List Name} {n' : List Match} (B C : List Trip)
    (hB : ∀ r ∈ B, r.1.1 ∈ A) (hf : Focused T h A n') : Focused (B ++ T ++ C) h A n' := by
  obtain ⟨H1, q, H2, rfl, h1, h2, h3, h4⟩ := hf
  refine ⟨B ++ H1, q, H2 ++ C, by simp, h1, h2, h3, fun r hr => ?_⟩
  rcases List.mem_append.1 hr with hr | hr
  · exact hB r hr
  · exact h4 r hr

theorem Focused.congr {T : List Trip} {h : Name} {A A' : List Name} {n' : List Match} (hA : ∀ x, x ∈ A ↔ x ∈ A')
    (hf : Focused T h A n') : Focused T h A' n' := by
  obtain ⟨H1, q, H2, rfl, h1, h2, h3, h4⟩ := hf
  exact ⟨H1, q, H2, rfl, h1, fun x => (h2 x).trans (hA x), h3, fun r hr => (hA _).1 (h4 r hr)⟩

/-- Whether the unit `x` needs `y`, of the matches `pre` before it. -/
abbrev keep (x : Match) (pre : List Match) (y : Match) : Bool := (declaredMatches (needed x pre)).contains y.unknown.name

/-- **A level with a unit's needed matches first, then the unit written
again, then the rest** is a writing of it that keeps scope, in which the
unit needs every match before it. -/
theorem neededFirst {S : List Name} {pre post : List Match} {x x' : Match} (hs : ScopedMatches S (pre ++ x :: post))
    (hd : Distinct S (pre ++ x :: post)) (hr : RM x x') (hk : KeepsScope [x] [x']) :
    Corr RM (pre ++ x :: post) (pre.filter (keep x pre) ++ x' :: (pre.filter (!keep x pre ·) ++ post)) ∧
      KeepsScope (pre ++ x :: post) (pre.filter (keep x pre) ++ x' :: (pre.filter (!keep x pre ·) ++ post)) ∧
      ∀ y ∈ pre.filter (keep x pre), y ∈ needed x pre := by
  have hf := noForward_of_distinct hs hd
  have hpre : (declaredMatches pre).Nodup := by
    have := hd.1; rw [declared_append] at this; exact (List.nodup_append.1 this).1
  have hneed : ∀ y ∈ pre.filter (keep x pre), y ∈ needed x pre := fun y hy =>
    (keep_iff hpre (List.mem_filter.1 hy).1).1 (List.mem_filter.1 hy).2
  have hmem := mem_needed (m := x) (post := post) pre [] (by simpa using hf)
  have hO : ∀ b ∈ pre.filter (!keep x pre ·), b ∈ pre ∧ b ∉ needed x pre := fun b hb => by
    obtain ⟨hb, hk⟩ := List.mem_filter.1 hb
    exact ⟨hb, fun h => by have := (keep_iff hpre hb).2 h; simp only [keep, List.contains_iff_mem] at hk this; simp_all⟩
  have hp : (pre.filter (keep x pre) ++ x :: (pre.filter (!keep x pre ·) ++ post)).Perm (pre ++ x :: post) := by
    refine List.perm_middle.trans (List.Perm.trans ?_ List.perm_middle.symm)
    rw [← List.append_assoc]
    exact ((List.filter_append_perm _ pre).append_right post).cons x
  have hpw := List.pairwise_append.1 hf
  have hfx : ∀ b ∈ post, x.needs b = false := fun b hb => (List.pairwise_cons.1 hpw.2.1).1 b hb
  have hf' : NoForward (pre.filter (keep x pre) ++ x :: (pre.filter (!keep x pre ·) ++ post)) := by
    refine List.pairwise_append.2 ⟨hpw.1.sublist List.filter_sublist, List.pairwise_cons.2 ⟨fun b hb => ?_, ?_⟩,
      fun a ha b hb => ?_⟩
    · rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨hb, hn⟩ := hO b hb
        exact Bool.eq_false_iff.2 fun h => hn ((hmem b).2 ⟨hb, .base h⟩)
      · exact hfx b hb
    · exact hf.sublist ((List.filter_sublist).append (List.sublist_cons_self x post))
    · have ha' := List.mem_filter.1 ha
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hpw.2.2 a ha'.1 _ (.head _)
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨hb, hn⟩ := hO b hb
        exact Bool.eq_false_iff.2 fun h => hn ((hmem b).2 ⟨hb,
          .step ((hmem a).1 (hneed a ha)).2 (List.mem_append_left _ ha'.1) h⟩)
      · exact hpw.2.2 a ha'.1 b (.tail _ hb)
  refine ⟨?_, ?_, hneed⟩
  · exact ((corr_rm_refl _).append (.cons hr (corr_rm_refl _))).rmPerm hp
  · refine KeepsScope.trans (fun S' hs' hd' => scoped_perm hp hs' hd' hf') ?_ ((corr_rm_refl _).rmPerm hp)
    exact (KeepsScope.refl _).append ((hk.append (KeepsScope.refl _) (by simp [names, hr.unknown]))) (fun _ => Iff.rfl)


theorem corr_rc_refl (cs : List Condition) : Corr RC cs cs :=
  (corr_iff_reorders reordersConditions_iff).2 ⟨cs, reordersConditions_refl cs, .refl _⟩

/-- A match with a condition written again, and moved first. -/
theorem rm_first {u : Label} {cs1 cs2 : List Condition} {e : Bool} {ns ns' : List Match} (h : Corr RM ns ns') :
    RM (.mk u (cs1 ++ .existential e ns :: cs2)) (.mk u (.existential e ns' :: (cs1 ++ cs2))) :=
  rm_iff.2 ⟨rfl, ((corr_rc_refl cs1).append (.cons (rc_existential.2 ⟨ns', rfl, h⟩) (corr_rc_refl cs2))).perm
    List.perm_middle⟩

mutual
  /-- **A level can be written so that one of its conditions, written again,
  comes after only those it depends on.** -/
  theorem focusL : ∀ (ms : List Match) (S : List Name), ScopedMatches S ms → Distinct S ms → ∀ t ∈ unitTrips ms,
      ∀ n', Corr RM t.2 n' → KeepsScope t.2 n' →
        ∃ ms', Corr RM ms ms' ∧ KeepsScope ms ms' ∧ Focused (unitTrips ms') t.1.1 t.1.2 n'
    | ms, S, hs, hd, t, ht, n', hc, hk => by
      have hn := (names_sublist ms).nodup hd.1
      rw [unitTrips_level hn] at ht
      obtain ⟨x, hx, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
      have : sizeOf x < sizeOf ms := List.sizeOf_lt_of_mem hx
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
      have hsx := (scopedMatches_append.1 hs).2
      obtain ⟨x', hr, hkx, hfx⟩ := focusU x (scopeAfter S pre) ((scopedMatches_append (ms1 := [x]) (ms2 := post)).1 hsx).1
        (distinct_prefix (b := post) hd.after) t0 ht0 n' hc hk
      obtain ⟨hC, hK, hall⟩ := neededFirst hs hd hr hkx
      refine ⟨_, hC, hK, ?_⟩
      have hs' := hK S hs hd
      have hd' := hd.corr hC
      have hn' := (names_sublist _).nodup hd'.1
      have hf := noForward_of_distinct hs hd
      have hf' := noForward_of_distinct hs' hd'
      rw [unitTrips_level hn', List.flatMap_append, List.flatMap_cons, before_eq hn', ← List.append_assoc]
      refine ((hfx.pre _).congr fun z => ?_).after _ _ fun r hr => ?_
      · simp only [List.mem_append, before_eq hn]
        exact or_congr ⟨declared_needed_imp hC.rmSymm (rm_symm _ _ hr) rfl rfl hf' hf hn' z,
          declared_needed_imp hC hr rfl rfl hf hf' hn z⟩ Iff.rfl
      · obtain ⟨y, hy, hr⟩ := List.mem_flatMap.1 hr
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
        have hym : y ∈ pre ++ x :: post := List.mem_append_left _ (List.mem_filter.1 hy).1
        have hnd : (declaredMatches [y]).Nodup := List.nodup_iff_count.2 fun z =>
          Nat.le_trans (count_le_flatMap (fun m => declaredMatches [m]) z hym)
            (by rw [← declared_flatMap]; exact List.nodup_iff_count.1 hd.1 z)
        simp only [before_eq hn]
        exact List.mem_append_left _ (mem_declared.2 ⟨y, hall y hy, trip_holder hnd hr0⟩)
  termination_by ms => sizeOf ms
  decreasing_by all_goals simp_wf; assumption

  theorem focusU : ∀ (m : Match) (S : List Name), ScopedMatches S [m] → Distinct S [m] → ∀ t ∈ unitTrips [m],
      ∀ n', Corr RM t.2 n' → KeepsScope t.2 n' → ∃ m', RM m m' ∧ KeepsScope [m] [m'] ∧ Focused (unitTrips [m']) t.1.1 t.1.2 n'
    | .mk u cs, S, hs, hd, t, ht, n', hc, hk => by
      rw [unitTrips_unit] at ht
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨ns, hns, rfl⟩ := List.mem_map.1 ht
        obtain ⟨cs1, cs2, rfl⟩ := List.append_of_mem (Match.mem_negatives.1 hns)
        refine ⟨_, rm_first hc, keeps_unit hk, [], ((u.name, []), n'), (Match.mk u (cs1 ++ cs2)).negatives.map
          (((u.name, []), ·)) ++ ((cs1 ++ cs2).flatMap condTrips).map (Trip.pre [u.name]), ?_, rfl, fun _ => Iff.rfl, rfl,
          nofun⟩
        rw [unitTrips_unit]; simp [Match.negatives, condTrips]
      · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
        obtain ⟨c, hcm, htc⟩ := List.mem_flatMap.1 ht0
        rcases c with _ | ⟨_ | _, ns⟩
        · simp [condTrips] at htc
        · simp [condTrips] at htc
        have : sizeOf ns < 1 + sizeOf u + sizeOf cs := by have := List.sizeOf_lt_of_mem hcm; simp at this; omega
        obtain ⟨cs1, cs2, rfl⟩ := List.append_of_mem hcm
        have hc0 : Condition.existential true ns ∈ (Match.mk u (cs1 ++ .existential true ns :: cs2)).conditions := by
          simp
        obtain ⟨ns', hC, hK, hf⟩ := focusL ns _ (scoped_cond hs (.head _) hc0) (distinct_cond hd (.head _) hc0) t0 htc
          n' hc hk
        refine ⟨_, rm_first hC, keeps_unit hK, ?_⟩
        rw [unitTrips_unit, List.flatMap_cons, List.map_append, ← List.append_assoc]
        exact (hf.pre [u.name]).after _ _ fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr; simp
  termination_by m => sizeOf m
  decreasing_by all_goals simp_wf; assumption
end

end JinagaSpec
