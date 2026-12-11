import JinagaSpec.Place
import JinagaSpec.Proofs.Reorder
import JinagaSpec.Proofs.Derivation
import JinagaSpec.Proofs.Exact
import JinagaSpec.Proofs.Maintain
import JinagaSpec.Proofs.Children

/-!
# Placement reads what the specification reads (jinaga-spec#156, option B)

A level reads as its path conditions, filtered at each solution by its
existential conditions (`evalMatches_paths_filter`): an existential
condition's truth does not read the match it is written on (`holds_host`),
and at a solution of the whole level it reads what it read where it was
written. It stays in scope: its host is the last match of its level it names,
and every label it names is bound there (`rehost_scoped`). So `rehost` keeps
the list of solutions of a well-scoped, well-named level, in order and as
often (`evalMatches_rehost`), and `placeLevel`, which rehosts every level at
every depth, too (`evalMatches_placeLevel`). The specification placed reads
the same rows (`place_read`) and results, child specifications included
(`place_readsOf`, `place_correct`).
-/
namespace JinagaSpec

variable {G : Graph}

/-! ## Where a condition goes -/

theorem hostOf_ge {c : Condition} : ∀ {ms : List Match} {k : Nat} (hk : k < ms.length),
    c.freeLabels.contains ms[k].unknown.name = true → k ≤ hostOf ms c
  | _ :: _, 0, _, _ => Nat.zero_le _
  | _ :: ms, k + 1, hk, h => by
    have hk' : k < ms.length := Nat.lt_of_succ_lt_succ hk
    have hany : ms.any (c.freeLabels.contains ·.unknown.name) = true :=
      List.any_eq_true.mpr ⟨ms[k], List.getElem_mem _, h⟩
    simp only [hostOf, hany, ite_true]
    exact Nat.succ_le_succ (hostOf_ge hk' h)

theorem hostOf_le {c : Condition} : ∀ {ms : List Match} {j : Nat},
    (∀ k (hk : k < ms.length), c.freeLabels.contains ms[k].unknown.name = true → k ≤ j) → hostOf ms c ≤ j
  | [], _, _ => Nat.zero_le _
  | _ :: ms, j, h => by
    unfold hostOf
    split
    · rename_i hany
      obtain ⟨m, hm, hc⟩ := List.any_eq_true.mp hany
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
      have hj : k + 1 ≤ j := h (k + 1) (by simpa using hk) hc
      have := hostOf_le (ms := ms) (j := j - 1) fun k' hk' hc' => by
        have := h (k' + 1) (by simpa using hk') hc'; omega
      omega
    · exact Nat.zero_le _

theorem hostOf_lt {c : Condition} : ∀ {ms : List Match}, ms ≠ [] → hostOf ms c < ms.length
  | _ :: ms, _ => by
    unfold hostOf
    split
    · rename_i h
      have : ms ≠ [] := by rintro rfl; simp at h
      exact Nat.succ_lt_succ (hostOf_lt this)
    · exact Nat.zero_lt_succ _

/-! ## A level, match by match -/

/-- `F` of each match, in the scope after the matches before it. -/
def AllAt (F : List Name → Match → Prop) : List Name → List Match → Prop
  | _, [] => True
  | S, m :: ms => F S m ∧ AllAt F (m.unknown.name :: S) ms

theorem allAt_iff {F : List Name → Match → Prop} : ∀ {S : List Name} {ms : List Match},
    AllAt F S ms ↔ ∀ i (h : i < ms.length), F (((names ms).take i).reverse ++ S) ms[i]
  | S, [] => by simp [AllAt]
  | S, m :: ms => by
    simp only [AllAt, allAt_iff (ms := ms)]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i => simpa [names] using h i (by simpa using hi)
    · intro h
      refine ⟨h 0 (by simp), fun i hi => ?_⟩
      have := h (i + 1) (by simpa using hi)
      simp only [names, List.map_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] at this
      exact this

theorem scopedMatches_allAt : ∀ {S : List Name} {ms : List Match},
    ScopedMatches S ms ↔ AllAt (fun S m => ScopedConditions (m.unknown.name :: S) S m.conditions) S ms
  | _, [] => by simp [ScopedMatches, AllAt]
  | _, .mk _ _ :: ms => by simp [ScopedMatches, AllAt, scopedMatches_allAt (ms := ms)]

theorem wellNamedMatches_allAt : ∀ {S : List Name} {ms : List Match},
    WellNamedMatches S ms ↔ AllAt (fun S m => m.unknown.name ∉ S ∧ isReserved m.unknown.name = false ∧
      WellNamedConditions (m.unknown.name :: S) m.conditions) S ms
  | _, [] => by simp [WellNamedMatches, AllAt]
  | _, .mk _ _ :: ms => by simp [WellNamedMatches, AllAt, wellNamedMatches_allAt (ms := ms), and_assoc]

/-- What a list of matches names freely is in its scope, and not inner. -/
theorem free_scoped : ∀ {ms : List Match} {A I : List Name} {x : Name}, ScopedMatches A ms →
    (∀ y ∈ names ms, y ∈ I) → x ∈ freeInMatches I ms → x ∈ A ∧ x ∉ I
  | [], _, _, _, _, _, h => by simp [freeInMatches] at h
  | .mk u cs :: rest, A, I, x, ⟨hcs, hrest⟩, hI, h => by
    have hu : u.name ∈ I := hI _ (by simp [names])
    rw [freeInMatches, List.mem_append] at h
    rcases h with h | h
    · exact free_scopedConditions hcs hu h
    · obtain ⟨h1, h2⟩ := free_scoped hrest (fun y hy => hI y (by simp [names] at hy ⊢; exact Or.inr hy)) h
      exact ⟨(List.mem_cons.mp h1).resolve_left fun e => h2 (e ▸ hu), h2⟩
where
  free_scopedConditions : ∀ {cs : List Condition} {u : Name} {A I : List Name} {x : Name},
      ScopedConditions (u :: A) A cs → u ∈ I → x ∈ freeInConditions I cs → x ∈ A ∧ x ∉ I
    | [], _, _, _, _, _, _, h => by simp [freeInConditions] at h
    | .path pc :: cs, u, A, I, x, ⟨hpc, hcs⟩, hu, h => by
      rw [freeInConditions, List.mem_append] at h
      rcases h with h | h
      · by_cases hin : pc.labelRight ∈ I
        · simp [hin] at h
        · simp [hin] at h; subst h; exact ⟨hpc, hin⟩
      · exact free_scopedConditions hcs hu h
    | .existential e ms :: cs, u, A, I, x, ⟨hms, hcs⟩, hu, h => by
      rw [freeInConditions, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨h1, h2⟩ := free_scoped hms (fun y hy => List.mem_append_right _ (by simpa [names] using hy)) h
        have h2' : x ∉ I := fun hx => h2 (List.mem_append_left _ hx)
        exact ⟨(List.mem_cons.mp h1).resolve_left fun e => h2' (e ▸ hu), h2'⟩
      · exact free_scopedConditions hcs hu h

/-- The scope of a match's existential conditions: the matches up to it, and `S`. -/
theorem mem_inner {L : List Match} {S : List Name} {i : Nat} (hi : i < L.length) {x : Name} :
    x ∈ L[i].unknown.name :: ((names L).take i).reverse ++ S ↔
      x ∈ S ∨ ∃ k, ∃ hk : k < L.length, k ≤ i ∧ L[k].unknown.name = x := by
  constructor
  · rintro (_ | ⟨_, h⟩)
    · exact Or.inr ⟨i, hi, Nat.le_refl _, rfl⟩
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨k, hk, e⟩ := List.mem_take_iff_getElem.mp (List.mem_reverse.mp h)
        simp only [names, List.getElem_map, List.length_map] at hk e
        exact Or.inr ⟨k, by omega, by omega, e⟩
      · exact Or.inl h
  · rintro (h | ⟨k, hk, hki, rfl⟩)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ h)
    · obtain rfl | hlt := Nat.eq_or_lt_of_le hki
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr
          (List.mem_take_iff_getElem.mpr ⟨k, by simp [names]; omega, by simp [names]⟩)))

/-! ## Rehosting a level -/

/-- The existential conditions of a level. -/
abbrev movable (L : List Match) : List Condition := L.flatMap fun m => m.conditions.filter (!·.isPath)

theorem length_rehost (L : List Match) : (rehost L).length = L.length := by simp [rehost]

theorem getElem_rehost {L : List Match} {i : Nat} (h : i < (rehost L).length) :
    (rehost L)[i] = .mk (L[i]'(by simpa [length_rehost] using h)).unknown
      ((L[i]'(by simpa [length_rehost] using h)).conditions.filter (·.isPath) ++ (movable L).filter (hostOf L · == i)) := by
  simp [rehost, movable]

theorem unknowns_rehost (L : List Match) : (rehost L).map (·.unknown) = L.map (·.unknown) :=
  List.ext_getElem (by simp [length_rehost]) fun i h _ => by simp [getElem_rehost]

theorem names_rehost (L : List Match) : names (rehost L) = names L := by
  have := congrArg (List.map Label.name) (unknowns_rehost L)
  simpa [names, List.map_map, Function.comp_def] using this

/-- An existential condition's truth does not read the match it is written on. -/
theorem holds_host {c : Condition} (hc : c.isPath = false) (σ : Env) (u v : Name) :
    holds G σ u c = holds G σ v c := by
  cases c <;> simp_all [Condition.isPath, holds]

/-- A condition of a level names no match after the one it is written on. -/
theorem named_le {L : List Match} {S : List Name} (hs : ScopedMatches S L) (hw : WellNamedMatches S L)
    {j : Nat} (hj : j < L.length) {e : Bool} {b : List Match} (hc : .existential e b ∈ L[j].conditions)
    {k : Nat} (hk : k < L.length) (hn : (Condition.existential e b).freeLabels.contains L[k].unknown.name = true) :
    k ≤ j := by
  have hsj := (allAt_iff.mp (scopedMatches_allAt.mp hs)) j hj
  have hsb : ScopedMatches _ b := (scopedConditions_iff _).mp hsj _ hc
  have hin := (free_scoped (I := b.map (·.unknown.name)) hsb (fun y hy => by simpa [names] using hy)
    (List.contains_iff_mem.mp hn)).1
  rcases (mem_inner hj).mp hin with hS | ⟨k', hk', hle, e'⟩
  · exact absurd hS (wellNamed_names_notin hw _ (List.mem_map_of_mem (List.getElem_mem hk)))
  · have hnd : (names L).Nodup := hw.nodup
    have : k' = k := (List.Nodup.getElem_inj hnd (hi := by simpa [names] using hk')
      (hj := by simpa [names] using hk)).mp (by simpa [names] using e')
    omega

/-- **Rehosting keeps a level in scope and well named.** -/
theorem rehost_scoped {L : List Match} {S : List Name} (hs : ScopedMatches S L) (hw : WellNamedMatches S L) :
    ScopedMatches S (rehost L) ∧ WellNamedMatches S (rehost L) := by
  have hsi := allAt_iff.mp (scopedMatches_allAt.mp hs)
  have hwi := allAt_iff.mp (wellNamedMatches_allAt.mp hw)
  -- A moved condition: an existential one of some match, whose host is `i`.
  have moved : ∀ {c i}, c ∈ movable L → hostOf L c = i → ∃ j, ∃ hj : j < L.length, ∃ e b,
      c = .existential e b ∧ .existential e b ∈ L[j].conditions := fun {c} _ hc _ => by
    obtain ⟨m, hm, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨hc, hp⟩ := List.mem_filter.mp hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    cases c with
    | path => simp [Condition.isPath] at hp
    | existential e b => exact ⟨j, hj, e, b, rfl, hc⟩
  rw [scopedMatches_allAt, allAt_iff, wellNamedMatches_allAt, allAt_iff, names_rehost]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> rw [getElem_rehost] <;> have hi' : i < L.length := by simpa [length_rehost] using hi
  · simp only [Match.unknown_mk, Match.conditions_mk]
    refine (scopedConditions_iff _).mpr fun c hc => ?_
    rcases List.mem_append.mp hc with hc | hc
    · exact (scopedConditions_iff _).mp (hsi i hi') c (List.mem_filter.mp hc).1
    · obtain ⟨hc, hh⟩ := List.mem_filter.mp hc
      obtain ⟨j, hj, e, b, rfl, hcj⟩ := moved hc (by simpa using hh)
      have hsb : ScopedMatches _ b := (scopedConditions_iff _).mp (hsi j hj) _ hcj
      have hwb : WellNamedMatches _ b := (wellNamedConditions_iff _).mp (hwi j hj).2.2 _ hcj
      refine scopedMatches_restrict b _ _ (b.map (·.unknown.name)) hsb hwb fun x hx h => ?_
      rcases h with h | h
      · refine (mem_inner hi').mpr ?_
        rcases (mem_inner hj).mp hx with hS | ⟨k, hk, -, rfl⟩
        · exact Or.inl hS
        · exact Or.inr ⟨k, hk, (by simpa using hh : hostOf L _ = i) ▸ hostOf_ge hk (List.contains_iff_mem.mpr h), rfl⟩
      · exact absurd hx (wellNamed_names_notin hwb x h)
  · simp only [Match.unknown_mk, Match.conditions_mk]
    refine ⟨(hwi i hi').1, (hwi i hi').2.1, (wellNamedConditions_iff _).mpr fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact (wellNamedConditions_iff _).mp (hwi i hi').2.2 c (List.mem_filter.mp hc).1
    · obtain ⟨hc, hh⟩ := List.mem_filter.mp hc
      obtain ⟨j, hj, e, b, rfl, hcj⟩ := moved hc (by simpa using hh)
      have hij : i ≤ j := (by simpa using hh : hostOf L _ = i) ▸ hostOf_le fun k hk hn => named_le hs hw hj hcj hk hn
      refine wellNamedMatches_antitone b _ _ (fun x hx => ?_) ((wellNamedConditions_iff _).mp (hwi j hj).2.2 _ hcj)
      rcases (mem_inner hi').mp hx with hS | ⟨k, hk, hki, rfl⟩
      · exact (mem_inner hj).mpr (Or.inl hS)
      · exact (mem_inner hj).mpr (Or.inr ⟨k, hk, by omega, rfl⟩)

/-! ## A level is its path conditions, filtered -/

theorem all_filter_split {α : Type} (p q : α → Bool) (l : List α) :
    l.all p = ((l.filter q).all p && (l.filter (!q ·)).all p) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter]
  refine ⟨fun h => ⟨fun x hx => h x hx.1, fun x hx => h x hx.1⟩, fun ⟨h1, h2⟩ x hx => ?_⟩
  cases hq : q x
  · exact h2 x ⟨hx, by simp [hq]⟩
  · exact h1 x ⟨hx, hq⟩

theorem movable_cons (u : Label) (cs : List Condition) (L : List Match) :
    movable (.mk u cs :: L) = cs.filter (!·.isPath) ++ movable L := by simp [movable]

/-- **A level reads as its path conditions, filtered by its existential
conditions** at each solution, read at any host. -/
theorem evalMatches_paths_filter : ∀ (L : List Match) (S : List Name) (env : Env),
    ScopedMatches S L → WellNamedMatches S L →
    evalMatches G env L = (evalMatches G env (L.map Match.paths)).filter fun σ => (movable L).all (holds G σ "")
  | [], _, env, _, _ => by simp [evalMatches, movable]
  | .mk u cs :: rest, S, env, ⟨hcs, hrest⟩, ⟨_, _, _, hwr⟩ => by
    simp only [evalMatches, List.map_cons, Match.paths, List.filter_flatMap, movable_cons, List.all_append]
    refine flatMap_congr fun f _ => ?_
    let e := env.bind u.name f.id
    -- At a solution of the rest, each condition of `u` reads what it reads at `e`.
    have hconst : ∀ σ ∈ evalMatches G e (rest.map Match.paths),
        (cs.filter (!·.isPath)).all (holds G σ "") = (cs.filter (!·.isPath)).all (holds G e u.name) := by
      intro σ hσ
      have hag : Agree (u.name :: S) e σ := fun x hx => (evalMatches_frame hσ x fun h =>
        wellNamed_names_notin hwr x (by rw [← names, names_paths] at h; exact h) hx).symm
      refine all_congr_mem fun c hc => ?_
      obtain ⟨hc, hp⟩ := List.mem_filter.mp hc
      rw [holds_host (by simpa using hp) σ "" u.name,
        holds_agree G c u.name S e σ ((scopedConditions_iff _).mp hcs c hc) hag]
    rw [allHold_split' cs, evalMatches_paths_filter rest (u.name :: S) e hrest hwr]
    cases allHold G e u.name (cs.filter (·.isPath)) with
    | false => simp
    | true =>
      have hf := List.filter_congr (p := fun σ => (cs.filter (!·.isPath)).all (holds G σ "") && (movable rest).all (holds G σ ""))
        (q := fun σ => (cs.filter (!·.isPath)).all (holds G e u.name) && (movable rest).all (holds G σ ""))
        fun σ hσ => by rw [hconst σ hσ]
      simp only [Bool.true_and, ite_true]; rw [hf]
      cases (cs.filter (!·.isPath)).all (holds G e u.name) <;> simp
where
  allHold_split' {σ : Env} {u : Name} (cs : List Condition) :
      allHold G σ u cs = (allHold G σ u (cs.filter (·.isPath)) && (cs.filter (!·.isPath)).all (holds G σ u)) := by
    rw [allHold_eq_all, allHold_eq_all, all_filter_split _ Condition.isPath]

theorem all_congr_iff {α : Type} {l l' : List α} (p : α → Bool) (h : ∀ a, a ∈ l ↔ a ∈ l') : l.all p = l'.all p := by
  simp only [List.all_eq, h]

/-! ## Rehosting keeps the list of solutions -/

theorem paths_rehost (L : List Match) : (rehost L).map Match.paths = L.map Match.paths :=
  List.ext_getElem (by simp [length_rehost]) fun i h _ => by
    have h0 : ((movable L).filter (hostOf L · == i)).filter (·.isPath) = [] :=
      List.filter_eq_nil_iff.mpr fun c hc => by
        obtain ⟨m, -, hc⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
        simpa using (List.mem_filter.mp hc).2
    simp only [List.getElem_map, getElem_rehost, Match.paths,
      List.filter_append, h0, List.append_nil, List.filter_filter, Bool.and_self]
    split; rename_i h; simp [h]

theorem mem_movable_rehost {L : List Match} {c : Condition} : c ∈ movable (rehost L) ↔ c ∈ movable L := by
  constructor
  · intro h
    obtain ⟨m, hm, hc⟩ := List.mem_flatMap.mp h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨hc, hp⟩ := List.mem_filter.mp hc
    rw [getElem_rehost] at hc
    rcases List.mem_append.mp hc with hc | hc
    · simp [(List.mem_filter.mp hc).2] at hp
    · exact (List.mem_filter.mp hc).1
  · intro h
    have hl : hostOf L c < (rehost L).length := by
      rw [length_rehost]; exact hostOf_lt (by rintro rfl; simp [movable] at h)
    refine List.mem_flatMap.mpr ⟨_, List.getElem_mem hl, List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [getElem_rehost]; exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simp⟩)
    · obtain ⟨m, -, hc⟩ := List.mem_flatMap.mp h; exact (List.mem_filter.mp hc).2

/-- **Rehosting keeps the list of solutions** of a level in scope and well
named: the same solutions, in the same order, as often. -/
theorem evalMatches_rehost {L : List Match} {S : List Name} (hs : ScopedMatches S L) (hw : WellNamedMatches S L)
    (env : Env) : evalMatches G env (rehost L) = evalMatches G env L := by
  obtain ⟨hs', hw'⟩ := rehost_scoped hs hw
  rw [evalMatches_paths_filter _ S env hs' hw', evalMatches_paths_filter _ S env hs hw, paths_rehost]
  exact List.filter_congr fun σ _ => all_congr_iff _ fun _ => mem_movable_rehost

/-- **Rehosting keeps the solutions** of a level in scope and well named. -/
theorem rehost_mem {L : List Match} {S : List Name} (hs : ScopedMatches S L) (hw : WellNamedMatches S L)
    (env σ : Env) : σ ∈ evalMatches G env (rehost L) ↔ σ ∈ evalMatches G env L := by
  rw [evalMatches_rehost hs hw]

/-! ## Placing every level -/

mutual
  /-- Placing the levels inside a level keeps it in scope, well named, and
  with the same solutions. -/
  theorem placeIn_spec : ∀ (ms : List Match) (A : List Name), ScopedMatches A ms → WellNamedMatches A ms →
      ScopedMatches A (placeIn ms) ∧ WellNamedMatches A (placeIn ms) ∧
        ∀ env, evalMatches G env (placeIn ms) = evalMatches G env ms
    | [], _, _, _ => by rw [placeIn]; exact ⟨trivial, trivial, fun _ => rfl⟩
    | .mk u cs :: rest, A, ⟨hs1, hs2⟩, ⟨hw0, hw1, hw2, hw3⟩ => by
      rw [placeIn]
      obtain ⟨c1, c2, c3⟩ := placeInConditions_spec cs u.name A hs1 hw2
      obtain ⟨r1, r2, r3⟩ := placeIn_spec rest (u.name :: A) hs2 hw3
      refine ⟨⟨c1, r1⟩, ⟨hw0, hw1, c2, r2⟩, fun env => ?_⟩
      simp only [evalMatches, c3, r3]

  theorem placeInConditions_spec : ∀ (cs : List Condition) (u : Name) (A : List Name),
      ScopedConditions (u :: A) A cs → WellNamedConditions (u :: A) cs →
      ScopedConditions (u :: A) A (placeInConditions cs) ∧ WellNamedConditions (u :: A) (placeInConditions cs) ∧
        ∀ σ v, allHold G σ v (placeInConditions cs) = allHold G σ v cs
    | [], _, _, _, _ => by rw [placeInConditions]; exact ⟨trivial, trivial, fun _ _ => rfl⟩
    | .path pc :: cs, u, A, ⟨h1, h2⟩, ⟨_, h3⟩ => by
      obtain ⟨a, b, c⟩ := placeInConditions_spec cs u A h2 h3
      rw [placeInConditions]
      exact ⟨⟨h1, a⟩, ⟨trivial, b⟩, fun σ v => by simp [allHold, c]⟩
    | .existential e ms :: cs, u, A, ⟨h1, h2⟩, ⟨h3, h4⟩ => by
      obtain ⟨a, b, c⟩ := placeInConditions_spec cs u A h2 h4
      obtain ⟨p1, p2, p3⟩ := placeIn_spec ms (u :: A) h1 h3
      obtain ⟨q1, q2⟩ := rehost_scoped p1 p2
      rw [placeInConditions]
      refine ⟨⟨q1, a⟩, ⟨q2, b⟩, fun σ v => ?_⟩
      have := isEmpty_congr (l := evalMatches G σ (rehost (placeIn ms))) (l' := evalMatches G σ ms) fun τ => by rw [rehost_mem p1 p2 σ τ, p3]
      simp [allHold, holds, this, c]
end

/-- **A level placed has the list of solutions of the level** (`placeLevel`). -/
theorem evalMatches_placeLevel {ms : List Match} {A : List Name} (hs : ScopedMatches A ms) (hw : WellNamedMatches A ms)
    (env : Env) : evalMatches G env (placeLevel ms) = evalMatches G env ms := by
  obtain ⟨p1, p2, p3⟩ := placeIn_spec (G := G) ms A hs hw
  rw [placeLevel, evalMatches_rehost p1 p2, p3]

/-- **A level placed has the solutions of the level** (`placeLevel`), when it
is in scope and well named. -/
theorem placeLevel_mem {ms : List Match} {A : List Name} (hs : ScopedMatches A ms) (hw : WellNamedMatches A ms)
    (env σ : Env) : σ ∈ evalMatches G env (placeLevel ms) ↔ σ ∈ evalMatches G env ms := by
  rw [evalMatches_placeLevel hs hw]

/-! ## The specification placed -/

theorem placeComponents_children : ∀ cs : List Component,
    (placeComponents cs).filterMap (fun
      | .specification _ ms p => some (ms, p)
      | .fact .. | .field .. | .hash .. => none) =
    (cs.filterMap fun
      | .specification _ ms p => some (ms, p)
      | .fact .. | .field .. | .hash .. => none).map fun c => (placeLevel c.1, placeProjection c.2)
  | [] => by simp [placeComponents]
  | c :: cs => by cases c <;> simp [placeComponents, placeComponents_children cs]

theorem children_place (p : Projection) :
    (placeProjection p).children = p.children.map fun c => (placeLevel c.1, placeProjection c.2) := by
  cases p with
  | fact => simp [placeProjection, Projection.children]
  | composite cs => simp only [placeProjection, Projection.children]; exact placeComponents_children cs

theorem labels_place (p : Projection) : (placeProjection p).labels = p.labels := by
  cases p with
  | fact => simp [placeProjection]
  | composite cs =>
    simp only [placeProjection, Projection.labels]
    induction cs with
    | nil => simp [placeComponents]
    | cons c cs ih => cases c <;> simp [placeComponents, ih, Component.labels]

/-! ## Placing keeps the rows and well-formedness -/

theorem names_placeIn : ∀ ms : List Match, names (placeIn ms) = names ms
  | [] => by rw [placeIn]
  | .mk u cs :: rest => by
    have := names_placeIn rest
    rw [placeIn]; simp only [names, List.map_cons, Match.unknown_mk] at this ⊢; rw [this]

theorem names_placeLevel (ms : List Match) : names (placeLevel ms) = names ms := by
  rw [placeLevel, names_rehost, names_placeIn]

/-- **Placing keeps a well-formed specification well formed**, at its top level. -/
theorem wellFormed_place {s : Specification} (hwf : WellFormed s) : WellFormed s.place := by
  obtain ⟨p1, p2, -⟩ := placeIn_spec (G := []) s.matchList _ hwf.inScope hwf.wellNamed
  obtain ⟨q1, q2⟩ := rehost_scoped p1 p2
  refine ⟨hwf.givensOrdinary, q1, q2, fun x hx => ?_⟩
  simp only [Specification.place, labels_place] at hx ⊢
  have : x ∈ names (placeLevel s.matchList) ↔ x ∈ names s.matchList := by rw [names_placeLevel]
  simpa [names] using (hwf.projected x hx).imp id this.mpr

/-! ## Placing keeps every descendant well formed -/

/-- Each path of the placed projection is a path of the projection, each level placed. -/
theorem segments_place : ∀ (p : Projection) {y : List (List Match) × Projection}, y ∈ (placeProjection p).segments →
    ∃ z ∈ p.segments, y = (z.1.map placeLevel, placeProjection z.2)
  | p, y, hy => by
    rcases mem_segments.mp hy with rfl | ⟨c, hc, x, hx, rfl⟩
    · exact ⟨([], p), mem_segments.mpr (.inl rfl), rfl⟩
    · rw [children_place] at hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      obtain ⟨z, hz, rfl⟩ := segments_place c'.2 hx
      exact ⟨(c'.1 :: z.1, z.2), mem_segments.mpr (.inr ⟨c', hc', z, hz, rfl⟩), rfl⟩
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc'

theorem names_placeLevels (Ls : List (List Match)) : names (Ls.map placeLevel).flatten = names Ls.flatten := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih => simp only [List.map_cons, List.flatten_cons, names_append, names_placeLevel, ih]

/-- **Placing each of a list of levels keeps them in scope and well named**,
one after another. -/
theorem placeLevels_scoped : ∀ (Ls : List (List Match)) {A : List Name}, ScopedMatches A Ls.flatten →
    WellNamedMatches A Ls.flatten →
      ScopedMatches A (Ls.map placeLevel).flatten ∧ WellNamedMatches A (Ls.map placeLevel).flatten
  | [], _, _, _ => ⟨trivial, trivial⟩
  | L :: Ls, A, hs, hw => by
    rw [List.flatten_cons, scopedMatches_append] at hs
    rw [List.flatten_cons, wellNamedMatches_append] at hw
    obtain ⟨p1, p2, -⟩ := placeIn_spec (G := []) L A hs.1 hw.1
    obtain ⟨q1, q2⟩ := rehost_scoped p1 p2
    obtain ⟨r1, r2⟩ := placeLevels_scoped Ls hs.2 hw.2
    have he : scopeAfter A (placeLevel L) = scopeAfter A L := by rw [scopeAfter_eq, scopeAfter_eq, names_placeLevel]
    simp only [List.map_cons, List.flatten_cons, scopedMatches_append, wellNamedMatches_append, he]
    exact ⟨⟨q1, r1⟩, q2, r2⟩

/-- The descendants of the specification placed: each descendant's levels placed. -/
theorem descendants_place {s : Specification} {d : Specification} (hd : d ∈ s.place.descendants) :
    ∃ z ∈ s.projection.segments, d = ⟨s.given, ((s.matchList :: z.1).map placeLevel).flatten, placeProjection z.2⟩ := by
  rw [Specification.descendants, paths_segments, List.map_map, List.mem_map] at hd
  obtain ⟨y, hy, rfl⟩ := hd
  obtain ⟨z, hz, rfl⟩ := segments_place _ hy
  exact ⟨z, hz, rfl⟩

/-- **Placing keeps every descendant well formed.** -/
theorem wellFormed_place_descendants {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d) :
    ∀ d ∈ s.place.descendants, WellFormed d := by
  intro d hd
  obtain ⟨z, hz, rfl⟩ := descendants_place hd
  have hd := h _ (segment_descendant hz)
  obtain ⟨hs, hw⟩ := placeLevels_scoped (s.matchList :: z.1) hd.inScope hd.wellNamed
  refine ⟨hd.givensOrdinary, hs, hw, fun x hx => ?_⟩
  rw [labels_place] at hx
  have := names_placeLevels (s.matchList :: z.1)
  simp only [names] at this
  rw [this]
  exact hd.projected x hx

/-! ## Placing keeps what each level declares, and its path conditions -/

theorem flatMap_append_perm {α β : Type} (f g : α → List β) :
    ∀ L : List α, (L.flatMap fun a => f a ++ g a).Perm (L.flatMap f ++ L.flatMap g)
  | [] => .refl _
  | a :: L => by
    simp only [List.flatMap_cons, List.append_assoc]
    exact (((flatMap_append_perm f g L).append_left (g a)).trans (List.perm_append_comm_assoc _ _ _)).append_left (f a)

/-- **Sorting a list into bins keeps it**: the bins are a list of keys
without repeats, and every element's key is one of them. -/
theorem perm_flatMap_filter {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) :
    ∀ {K : List β} {L : List α}, K.Nodup → (∀ a ∈ L, f a ∈ K) → (K.flatMap fun b => L.filter (f · == b)).Perm L
  | [], L, _, h => by cases L with
    | nil => exact .refl _
    | cons a _ => exact absurd (h a List.mem_cons_self) List.not_mem_nil
  | b :: K, L, hK, h => by
    rw [List.flatMap_cons]
    have hK' := List.nodup_cons.mp hK
    have e : (K.flatMap fun b' => L.filter (f · == b')) = K.flatMap fun b' => (L.filter (!f · == b)).filter (f · == b') :=
      flatMap_congr fun b' hb' => by
        rw [List.filter_filter]
        exact List.filter_congr fun a _ => by
          by_cases h1 : f a = b' <;> simp [h1]; exact fun e => hK'.1 (e ▸ hb')
    rw [e]
    refine ((perm_flatMap_filter f hK'.2 fun a ha => ?_).append_left _).trans (List.filter_append_perm _ L)
    obtain ⟨ha, hb⟩ := List.mem_filter.mp ha
    exact (List.mem_cons.mp (h a ha)).resolve_left (by simpa using hb)

theorem declaredInConditions_filter : ∀ cs : List Condition,
    declaredInConditions (cs.filter (!·.isPath)) = declaredInConditions cs
  | [] => rfl
  | .path _ :: cs => by rw [List.filter_cons_of_neg (by simp [Condition.isPath]), declaredInConditions_filter cs]; rfl
  | .existential _ _ :: cs => by
    rw [List.filter_cons_of_pos (by simp [Condition.isPath]), declaredInConditions, declaredInConditions,
      declaredInConditions_filter cs]

/-- What a level declares: its unknowns, and what its existential conditions declare. -/
theorem declaredIn_perm : ∀ L : List Match, (declaredInMatches L).Perm (names L ++ declaredInConditions (movable L))
  | [] => .refl _
  | .mk u cs :: L => by
    rw [declaredInMatches, movable_cons, declaredInConditions_append, declaredInConditions_filter cs]
    simp only [names, List.map_cons, List.cons_append]
    exact (((declaredIn_perm L).append_left _).trans (List.perm_append_comm_assoc _ _ _)).cons _

/-- The existential conditions of a level rehosted are the level's, in another order. -/
theorem movable_rehost_perm (L : List Match) : (movable (rehost L)).Perm (movable L) := by
  have e : movable (rehost L) = (List.range' 0 L.length).flatMap fun i => (movable L).filter (hostOf L · == i) := by
    rw [movable, rehost, List.flatMap_map, ← List.zipIdx_map_snd 0 L, List.flatMap_map]
    refine flatMap_congr fun ⟨m, i⟩ _ => ?_
    show List.filter _ (List.filter _ _ ++ List.filter _ (movable L)) = _
    rw [List.filter_append, List.filter_filter, List.filter_eq_nil_iff.mpr fun c _ => by cases c.isPath <;> simp,
      List.nil_append, List.filter_eq_self.mpr fun c hc => ?_]
    obtain ⟨m', -, hc⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
    exact (List.mem_filter.mp hc).2
  rw [e]
  refine perm_flatMap_filter _ List.nodup_range' fun c hc => ?_
  simpa using hostOf_lt (c := c) (by rintro rfl; simp [movable] at hc)

theorem declared_rehost (L : List Match) : (declaredInMatches (rehost L)).Perm (declaredInMatches L) :=
  (declaredIn_perm _).trans (by
    rw [names_rehost]; exact ((declaredInConditions_perm (movable_rehost_perm L)).append_left _).trans (declaredIn_perm L).symm)

/-- Each match of a level rehosted has the path conditions of the match, and
existential conditions of the level. -/
theorem mem_rehost {L : List Match} {m : Match} (hm : m ∈ rehost L) :
    ∃ m' ∈ L, m.unknown = m'.unknown ∧ (∀ pc, .path pc ∈ m.conditions ↔ .path pc ∈ m'.conditions) ∧
      ∀ e b, .existential e b ∈ m.conditions → .existential e b ∈ movable L := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  rw [getElem_rehost]
  refine ⟨_, List.getElem_mem _, rfl, fun pc => ?_, fun e b h => ?_⟩
  · simp only [Match.conditions_mk, List.mem_append, List.mem_filter]
    exact ⟨fun h => h.elim (·.1) fun h => absurd h.1 (by simp [movable, Condition.isPath]), fun h => .inl ⟨h, rfl⟩⟩
  · rcases List.mem_append.mp h with h | h
    · simp [Condition.isPath] at h
    · exact (List.mem_filter.mp h).1

/-- A level rehosted keeps its path conditions on each match, so each match
that had one still does, and a condition rooted where it was is rooted where
it goes. -/
theorem rooted_rehost {L : List Match} (h : RootedMatches L) : RootedMatches (rehost L) := by
  rw [rootedMatches_iff] at h ⊢
  intro m hm
  obtain ⟨m', hm', -, hp, he⟩ := mem_rehost hm
  obtain ⟨⟨c, hc, hcp⟩, -⟩ := h m' hm'
  refine ⟨⟨c, ?_, hcp⟩, (rootedConditions_existentials _).2 fun e b hb => ?_⟩
  · cases c with
    | path pc => exact (hp pc).2 hc
    | existential => simp [Condition.isPath] at hcp
  · obtain ⟨m'', hm'', hb⟩ := List.mem_flatMap.mp (he e b hb)
    exact (rootedConditions_existentials _).1 (h m'' hm'').2 e b (List.mem_filter.mp hb).1

mutual
  /-- Placing the levels inside a level keeps what it declares, and keeps it rooted. -/
  theorem placeIn_keeps : ∀ ms : List Match, (declaredInMatches (placeIn ms)).Perm (declaredInMatches ms) ∧
      (RootedMatches ms → RootedMatches (placeIn ms))
    | [] => by rw [placeIn]; exact ⟨.refl _, id⟩
    | .mk u cs :: rest => by
      obtain ⟨c1, c2, c3⟩ := placeInConditions_keeps cs
      obtain ⟨r1, r2⟩ := placeIn_keeps rest
      rw [placeIn, declaredInMatches, declaredInMatches, RootedMatches, RootedMatches]
      exact ⟨(c1.append r1).cons _, fun ⟨⟨c, hc, hp⟩, h2, h3⟩ => ⟨c3 c hc hp, c2 h2, r2 h3⟩⟩

  theorem placeInConditions_keeps : ∀ cs : List Condition,
      (declaredInConditions (placeInConditions cs)).Perm (declaredInConditions cs) ∧
      (RootedConditions cs → RootedConditions (placeInConditions cs)) ∧
      ∀ c ∈ cs, c.isPath = true → ∃ c' ∈ placeInConditions cs, c'.isPath = true
    | [] => by rw [placeInConditions]; exact ⟨.refl _, id, by simp⟩
    | .path pc :: cs => by
      obtain ⟨c1, c2, -⟩ := placeInConditions_keeps cs
      rw [placeInConditions, declaredInConditions, declaredInConditions, RootedConditions, RootedConditions]
      exact ⟨c1.append_left _, c2, fun _ _ _ => ⟨_, List.mem_cons_self, rfl⟩⟩
    | .existential e ms :: cs => by
      obtain ⟨c1, c2, c3⟩ := placeInConditions_keeps cs
      obtain ⟨p1, p2⟩ := placeIn_keeps ms
      rw [placeInConditions, declaredInConditions, declaredInConditions, RootedConditions, RootedConditions]
      refine ⟨((declared_rehost _).trans p1).append c1, fun ⟨h1, h2⟩ => ⟨rooted_rehost (p2 h1), c2 h2⟩,
        fun c hc hp => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · simp [Condition.isPath] at hp
      · obtain ⟨c', hc', hp'⟩ := c3 c hc hp; exact ⟨c', List.mem_cons_of_mem _ hc', hp'⟩
end

/-- **Placing each of a list of levels keeps what they declare, and keeps
them rooted.** -/
theorem placeLevels_keeps : ∀ Ls : List (List Match),
    (declaredInMatches (Ls.map placeLevel).flatten).Perm (declaredInMatches Ls.flatten) ∧
      (RootedMatches Ls.flatten → RootedMatches (Ls.map placeLevel).flatten)
  | [] => ⟨.refl _, id⟩
  | L :: Ls => by
    obtain ⟨p1, p2⟩ := placeIn_keeps L
    obtain ⟨r1, r2⟩ := placeLevels_keeps Ls
    simp only [List.map_cons, List.flatten_cons, declaredInMatches_append, rootedMatches_append]
    exact ⟨((declared_rehost _).trans p1).append r1, fun ⟨h1, h2⟩ => ⟨rooted_rehost (p2 h1), r2 h2⟩⟩

/-- **Placing keeps every descendant rooted.** -/
theorem rooted_place_descendants {s : Specification} (h : ∀ d ∈ s.descendants, RootedMatches d.matchList) :
    ∀ d ∈ s.place.descendants, RootedMatches d.matchList := fun d hd => by
  obtain ⟨z, hz, rfl⟩ := descendants_place hd
  exact (placeLevels_keeps _).2 (h _ (segment_descendant hz))

/-- **Placing declares, in each descendant, what a descendant declared.** -/
theorem declared_place_descendants {s : Specification} :
    ∀ d ∈ s.place.descendants, ∃ d' ∈ s.descendants, (declaredInMatches d.matchList).Perm (declaredInMatches d'.matchList) :=
  fun d hd => by
    obtain ⟨z, hz, rfl⟩ := descendants_place hd
    exact ⟨_, segment_descendant hz, (placeLevels_keeps _).1⟩

/-- **Placing keeps the rows** of a well-formed specification, in order and as often. -/
theorem place_read {s : Specification} (hwf : WellFormed s) (env : Env) : s.place.read G env = s.read G env := by
  simp only [Specification.read, Specification.evaluate, Specification.place, labels_place,
    evalMatches_placeLevel hwf.inScope hwf.wellNamed]

/-- **Placing keeps the results of every child specification**, when each
path's matches are in scope and well named after the parent's. -/
theorem placeProjection_resultsAt {A : List Name} : ∀ (p : Projection) (ms : List Match),
    (∀ x ∈ p.paths, ScopedMatches A (ms ++ x.1) ∧ WellNamedMatches A (ms ++ x.1)) →
      ∀ σ, (placeProjection p).resultsAt G σ = p.resultsAt G σ
  | p, ms, h, σ => by
    rw [resultsAt_eq, resultsAt_eq, labels_place, children_place, List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    have hc' := fun y (hy : y ∈ c.2.paths) => h _ (mem_paths.mpr (.inr ⟨c, hc, y, hy, rfl⟩))
    obtain ⟨hs, hw⟩ := hc' _ (mem_paths.mpr (.inl rfl))
    simp only [List.append_nil] at hs hw
    simp only [Function.comp_apply]
    rw [evalMatches_placeLevel (scopedMatches_append.mp hs).2 (wellNamedMatches_append.mp hw).2]
    exact List.map_congr_left fun τ _ => placeProjection_resultsAt c.2 (ms ++ c.1)
      (fun y hy => by rw [List.append_assoc]; exact hc' y hy) τ
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

/-- **Placing keeps the results**, child specifications included, in order
and as often, when every descendant is well formed. -/
theorem place_readsOf {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d) (env : Env) :
    s.place.readsOf G env = s.readsOf G env := by
  have hp : ∀ x ∈ s.projection.paths, ScopedMatches (s.given.map (·.name)) (s.matchList ++ x.1) ∧
      WellNamedMatches (s.given.map (·.name)) (s.matchList ++ x.1) := fun x hx =>
    have hd := h _ (mem_descendants hx); ⟨hd.inScope, hd.wellNamed⟩
  have h0 := h _ (mem_descendants (mem_paths.mpr (.inl rfl)))
  simp only [List.append_nil] at h0
  simp only [Specification.readsOf, Specification.place, Projection.resultsOf,
    evalMatches_placeLevel h0.inScope h0.wellNamed]
  split
  · exact List.map_congr_left fun σ _ => placeProjection_resultsAt _ _ hp σ
  · rfl

/-- **The specification placed reads what it reads** (`Specification.place`),
when it and each child specification are well formed. -/
theorem place_correct {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d) (env : Env) (r : Result) :
    s.place.Reads G env r ↔ s.Reads G env r := by
  rw [reads_iff_readsOf, reads_iff_readsOf, place_readsOf h]

end JinagaSpec
