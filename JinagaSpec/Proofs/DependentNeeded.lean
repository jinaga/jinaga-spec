import JinagaSpec.Proofs.DependentRel
import JinagaSpec.Proofs.Place

/-!
# What a unit needs does not depend on the writing

`needed m before` walks the matches before `m` from the last. In a scoped
level no match names one after it (`NoForward`), so what it keeps is what
`m` reaches through the level's `needs` (`mem_needed`), whichever order the
level is written in (`declared_needed_corr`).
-/
namespace JinagaSpec

/-- `m` reaches `h` through matches of `L`, each naming the next. -/
inductive ReachIn (L : List Match) (m : Match) : Match → Prop
  | base {h : Match} : m.needs h = true → ReachIn L m h
  | step {y h : Match} : ReachIn L m y → y ∈ L → y.needs h = true → ReachIn L m h

/-- No match of `L` names a match after it. -/
def NoForward (L : List Match) : Prop := L.Pairwise fun y z => y.needs z = false

theorem NoForward.after {L L1 L2 : List Match} {y : Match} (h : NoForward L) (e : L = L1 ++ y :: L2) :
    ∀ z ∈ L2, y.needs z = false := by
  subst e; exact (List.pairwise_cons.1 (List.pairwise_append.1 h).2.1).1

/-- What `m` reaches in its level is before it, or itself. -/
theorem reach_before {A B : List Match} {m : Match} (hf : NoForward (A ++ m :: B)) :
    ∀ {y : Match}, ReachIn (A ++ m :: B) m y → y ∈ A ++ m :: B → y ∈ A ∨ y = m := by
  have hm : ∀ y, m.needs y = true → y ∈ A ++ m :: B → y ∈ A ∨ y = m := fun y hy hmem => by
    rcases List.mem_append.1 hmem with h | h
    · exact .inl h
    rcases List.mem_cons.1 h with h | h
    · exact .inr h
    · rw [hf.after rfl y h] at hy; cases hy
  intro y hr
  induction hr with
  | base hy => exact hm _ hy
  | @step y0 y _ hy0 hn ih =>
    intro hmem
    rcases ih hy0 with h | rfl
    · obtain ⟨A1, A2, rfl⟩ := List.append_of_mem h
      have hnf := hf.after (L1 := A1) (y := y0) (L2 := A2 ++ m :: B) (by simp)
      rcases List.mem_append.1 hmem with h' | h'
      · rcases List.mem_append.1 h' with h' | h'
        · exact .inl (List.mem_append_left _ h')
        rcases List.mem_cons.1 h' with rfl | h'
        · exact .inl (by simp)
        · rw [hnf y (List.mem_append_left _ h')] at hn; cases hn
      · rw [hnf y (List.mem_append_right _ h')] at hn; cases hn
    · exact hm _ hn hmem

/-- **`needed` keeps what the unit reaches.** -/
theorem mem_needed {m : Match} {post : List Match} :
    ∀ (pre pre0 : List Match), NoForward (pre0 ++ pre ++ m :: post) →
      ∀ z, z ∈ needed m pre ↔ z ∈ pre ∧ ReachIn (pre0 ++ pre ++ m :: post) m z
  | [], _, _, z => by simp [needed]
  | h :: rest, pre0, hf, z => by
    have ih := mem_needed rest (pre0 ++ [h]) (by simpa using hf)
    simp only [List.append_assoc, List.singleton_append] at ih
    have hcond : (m :: needed m rest).any (·.needs h) = true ↔ ReachIn (pre0 ++ h :: rest ++ m :: post) m h := by
      simp only [List.any_cons, Bool.or_eq_true, List.any_eq_true]
      constructor
      · rintro (h1 | ⟨y, hy, h2⟩)
        · exact .base h1
        · obtain ⟨hy, hr⟩ := (ih y).1 hy
          exact .step (by simpa using hr) (by simp [hy]) h2
      · intro hr
        suffices ∀ w, ReachIn (pre0 ++ h :: rest ++ m :: post) m w → w = h → m.needs h = true ∨ ∃ y ∈ needed m rest, y.needs h = true from this h hr rfl
        intro w hw
        induction hw with
        | base h1 => rintro rfl; exact .inl h1
        | @step y w hy hyL hn ih' =>
          rintro rfl
          by_cases hyw : y = w
          · exact ih' hyw
          by_cases hym : y = m
          · subst hym; exact .inl hn
          have hb := reach_before (A := pre0 ++ w :: rest) (B := post) (by simpa using hf)
            (by simpa using hy) (by simpa using hyL)
          rcases hb.resolve_right hym |> List.mem_append.1 with h0 | h0
          · obtain ⟨P1, P2, rfl⟩ := List.append_of_mem h0
            rw [hf.after (L1 := P1) (L2 := P2 ++ w :: rest ++ m :: post) (by simp) w (by simp)] at hn; cases hn
          · rcases List.mem_cons.1 h0 with h0 | h0
            · exact absurd h0 hyw
            · exact .inr ⟨y, (ih y).2 ⟨h0, by simpa using hy⟩, hn⟩
    show z ∈ (if (m :: needed m rest).any (·.needs h) then h :: needed m rest else needed m rest) ↔ _
    split
    · rename_i hc
      rw [List.mem_cons, ih, List.mem_cons]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨.inl rfl, hcond.1 hc⟩
        · exact ⟨.inr h1, by simpa using h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact .inl rfl
        · exact .inr ⟨h1, by simpa using h2⟩
    · rename_i hc
      rw [ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.inr h1, by simpa using h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd (hcond.2 h2) hc
        · exact ⟨h1, by simpa using h2⟩

/-! ## Writing again keeps what a match names -/

theorem names_corr {ms ms' : List Match} (h : Corr RM ms ms') (x : Name) : x ∈ names ms ↔ x ∈ names ms' := by
  simp only [names, List.mem_map]
  exact ⟨fun ⟨m, hm, e⟩ => let ⟨m', hm', hr⟩ := h.both.1 m hm; ⟨m', hm', hr.unknown ▸ e⟩,
    fun ⟨m', hm', e⟩ => let ⟨m, hm, hr⟩ := h.both.2 m' hm'; ⟨m, hm, hr.unknown ▸ e⟩⟩

theorem freeIn_corr_imp : ∀ (ms ms' : List Match), Corr RM ms ms' → ∀ (I I' : List Name), (∀ x, x ∈ I ↔ x ∈ I') →
    ∀ x, x ∈ freeInMatches I ms → x ∈ freeInMatches I' ms'
  | ms, ms', h, I, I', hI, x, hx => by
    rw [mem_freeInMatches] at hx ⊢
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨m', hm', hr⟩ := h.both.1 m hm
    refine ⟨m', hm', ?_⟩
    rw [mem_freeInConditions] at hx ⊢
    rcases hx with ⟨pc, hc, rfl, hn⟩ | ⟨e, ns, hc, hf⟩
    · obtain ⟨c', hc', hr'⟩ := hr.conditions.both.1 _ hc
      rw [rc_path.1 hr'] at hc'
      exact .inl ⟨pc, hc', rfl, fun h => hn ((hI _).2 h)⟩
    · obtain ⟨c', hc', hr'⟩ := hr.conditions.both.1 _ hc
      obtain ⟨ns', rfl, hns⟩ := rc_existential.1 hr'
      exact .inr ⟨e, ns', hc', freeIn_corr_imp ns ns' hns _ _ (fun z => by
        rw [List.mem_append, List.mem_append, hI, names_corr hns]) x hf⟩
termination_by ms => sizeOf ms
decreasing_by exact sizeOf_cond_lt hm hc

theorem freeIn_corr {ms ms' : List Match} (h : Corr RM ms ms') {I I' : List Name} (hI : ∀ x, x ∈ I ↔ x ∈ I') (x : Name) :
    x ∈ freeInMatches I ms ↔ x ∈ freeInMatches I' ms' :=
  ⟨freeIn_corr_imp _ _ h _ _ hI x, freeIn_corr_imp _ _ h.rmSymm _ _ (fun z => (hI z).symm) x⟩

theorem RC.freeLabels {c c' : Condition} (h : RC c c') (x : Name) : x ∈ c.freeLabels ↔ x ∈ c'.freeLabels := by
  cases c with
  | path => rw [rc_path.1 h]
  | existential e ns =>
    obtain ⟨ns', rfl, hr⟩ := rc_existential.1 h
    exact freeIn_corr hr (names_corr hr) x

/-- A match written again names the same matches. -/
theorem RM.needs {m m' h h' : Match} (hr : RM m m') (e : h.unknown.name = h'.unknown.name) : m.needs h = m'.needs h' := by
  have key : ∀ {m m'}, RM m m' → m.needs h = true → m'.needs h' = true := fun {m m'} hr hn => by
    simp only [Match.needs, List.any_eq_true, List.contains_iff_mem] at hn ⊢
    obtain ⟨c, hc, hx⟩ := hn
    obtain ⟨c', hc', hrc⟩ := hr.conditions.both.1 c hc
    exact ⟨c', hc', e ▸ (hrc.freeLabels _).1 hx⟩
  have key' : ∀ {m m'}, RM m m' → m'.needs h' = true → m.needs h = true := fun {m m'} hr hn => by
    simp only [Match.needs, List.any_eq_true, List.contains_iff_mem] at hn ⊢
    obtain ⟨c', hc', hx⟩ := hn
    obtain ⟨c, hc, hrc⟩ := hr.conditions.both.2 c' hc'
    exact ⟨c, hc, e ▸ (hrc.freeLabels _).2 hx⟩
  cases hn : m.needs h
  · cases hn' : m'.needs h'
    · rfl
    · rw [key' hr hn'] at hn; cases hn
  · rw [key hr hn]

/-- What a unit reaches, its writing reaches in the level written again. -/
theorem ReachIn.corr {L L' : List Match} (hL : ∀ y ∈ L, ∃ y' ∈ L', RM y y') {m m' : Match} (hm : RM m m') :
    ∀ {h : Match}, ReachIn L m h → ∀ h', h.unknown.name = h'.unknown.name → ReachIn L' m' h' := by
  intro h hr
  induction hr with
  | base hn => intro h' e; exact .base (hm.needs e ▸ hn)
  | @step y h _ hy hn ih =>
    intro h' e
    obtain ⟨y', hy', hry⟩ := hL y hy
    exact .step (ih y' (congrArg Label.name hry.unknown)) hy' (hry.needs e ▸ hn)

theorem mem_declared {x : Name} : ∀ {ms : List Match}, x ∈ declaredMatches ms ↔ ∃ m ∈ ms, x ∈ declaredMatches [m]
  | [] => by simp [declaredMatches]
  | m :: ms => by
    rw [show m :: ms = [m] ++ ms from rfl, declared_append, List.mem_append, mem_declared (ms := ms)]; simp

theorem mem_declaredConditions {x : Name} : ∀ {cs : List Condition},
    x ∈ declaredConditions cs ↔ ∃ e ns, Condition.existential e ns ∈ cs ∧ x ∈ declaredMatches ns
  | [] => by simp [declaredConditions]
  | .path _ :: cs => by simp [declaredConditions, mem_declaredConditions (cs := cs)]
  | .existential e ns :: cs => by
    simp only [declaredConditions, List.mem_append, mem_declaredConditions (cs := cs), List.mem_cons]
    constructor
    · rintro (h | ⟨e', ns', h, hx⟩)
      · exact ⟨e, ns, .inl rfl, h⟩
      · exact ⟨e', ns', .inr h, hx⟩
    · rintro ⟨e', ns', h | h, hx⟩
      · cases h; exact .inl hx
      · exact .inr ⟨e', ns', h, hx⟩

theorem declared_corr_imp : ∀ (ms ms' : List Match), Corr RM ms ms' → ∀ x, x ∈ declaredMatches ms → x ∈ declaredMatches ms'
  | ms, ms', h, x, hx => by
    obtain ⟨m, hm, hx⟩ := mem_declared.1 hx
    obtain ⟨m', hm', hr⟩ := h.both.1 m hm
    refine mem_declared.2 ⟨m', hm', ?_⟩
    obtain ⟨u, cs⟩ := m; obtain ⟨u', cs'⟩ := m'
    obtain ⟨rfl, hc⟩ := rm_iff.1 hr
    simp only [declaredMatches, List.append_nil, List.mem_cons] at hx ⊢
    rcases hx with hx | hx
    · exact .inl hx
    obtain ⟨e, ns, hcm, hx⟩ := mem_declaredConditions.1 hx
    obtain ⟨c', hc', hrc⟩ := hc.both.1 _ hcm
    obtain ⟨ns', rfl, hns⟩ := rc_existential.1 hrc
    exact .inr (mem_declaredConditions.2 ⟨e, ns', hc', declared_corr_imp ns ns' hns x hx⟩)
termination_by ms => sizeOf ms
decreasing_by exact sizeOf_cond_lt hm hcm

theorem declared_corr {ms ms' : List Match} (h : Corr RM ms ms') (x : Name) :
    x ∈ declaredMatches ms ↔ x ∈ declaredMatches ms' :=
  ⟨declared_corr_imp _ _ h x, declared_corr_imp _ _ h.rmSymm x⟩

/-- A scoped level names no match after another. -/
theorem noForward_of_scoped : ∀ {S : List Name} {ms : List Match}, ScopedMatches S ms → (names ms).Nodup →
    (∀ x ∈ names ms, x ∉ S) → NoForward ms
  | _, [], _, _, _ => List.Pairwise.nil
  | S, .mk u cs :: rest, ⟨hcs, hrest⟩, hnd, hS => by
    simp only [names, List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hnd hS
    refine List.pairwise_cons.2 ⟨fun z hz => ?_, noForward_of_scoped hrest hnd.2 fun x hx => ?_⟩
    · have hz : z.unknown.name ∈ names rest := List.mem_map_of_mem hz
      have hzS : z.unknown.name ∉ u.name :: S := fun h => (List.mem_cons.1 h).elim
        (fun e => hnd.1 (e ▸ hz)) fun h => hS.2 _ hz h
      simp only [Match.needs, Match.conditions, List.any_eq_false, List.contains_iff_mem]
      intro c hc hx
      have hsc := (scopedConditions_iff cs).1 hcs c hc
      cases c with
      | path pc =>
        simp only [Condition.freeLabels, List.mem_singleton] at hx
        exact hzS (hx ▸ List.mem_cons_of_mem _ hsc)
      | existential e ns =>
        exact hzS (free_scoped hsc (fun y hy => hy) hx).1
    · exact fun h => (List.mem_cons.1 h).elim (fun e => hnd.1 (e ▸ hx)) fun h => hS.2 _ hx h

theorem noForward_of_distinct {S : List Name} {ms : List Match} (hsc : ScopedMatches S ms) (hd : Distinct S ms) :
    NoForward ms :=
  noForward_of_scoped hsc ((names_sublist ms).nodup hd.1) fun x hx => hd.2 x ((names_sublist ms).subset hx)

/-- **What a unit needs, its writing needs.** -/
theorem needed_corr_imp {ms ms' pre post pre' post' : List Match} {m m' : Match} (hL : ∀ y ∈ ms, ∃ y' ∈ ms', RM y y')
    (hm : RM m m') (e : ms = pre ++ m :: post) (e' : ms' = pre' ++ m' :: post') (hf : NoForward ms)
    (hf' : NoForward ms') (hn : (names ms).Nodup) {h h' : Match} (hh : h ∈ needed m pre) (hh' : h' ∈ ms')
    (hrh : RM h h') : h' ∈ needed m' pre' := by
  subst e e'
  obtain ⟨hpre, hr⟩ := (mem_needed pre [] (by simpa using hf) h).1 hh
  have hr' := ReachIn.corr hL hm (by simpa using hr) h' (congrArg Label.name hrh.unknown)
  have hne : h.unknown.name ≠ m.unknown.name := by
    have := (List.nodup_append.1 (by simpa [names] using hn)).2.2 _ (List.mem_map_of_mem hpre)
    exact fun e => this _ (List.mem_cons_self ..) e
  rcases reach_before hf' hr' hh' with hp | rfl
  · exact (mem_needed pre' [] (by simpa using hf') h').2 ⟨hp, by simpa using hr'⟩
  · exact absurd (congrArg Label.name (hrh.unknown.trans hm.unknown.symm)) hne

/-- **What a unit needs, as its labels, is the same in every writing.** -/
theorem declared_needed_imp {ms ms' pre post pre' post' : List Match} {m m' : Match} (hL : Corr RM ms ms')
    (hm : RM m m') (e : ms = pre ++ m :: post) (e' : ms' = pre' ++ m' :: post') (hf : NoForward ms)
    (hf' : NoForward ms') (hn : (names ms).Nodup) (x : Name) :
    x ∈ declaredMatches (needed m pre) → x ∈ declaredMatches (needed m' pre') := by
  intro hx
  obtain ⟨h, hh, hx⟩ := mem_declared.1 hx
  have hpre := (mem_needed pre [] (by simpa [e] using hf) h).1 hh |>.1
  obtain ⟨h', hh', hrh⟩ := hL.both.1 h (by simp [e, hpre])
  exact mem_declared.2 ⟨h', needed_corr_imp hL.both.1 hm e e' hf hf' hn hh hh' hrh, (declared_corr (.cons hrh .nil) x).1 hx⟩

end JinagaSpec
