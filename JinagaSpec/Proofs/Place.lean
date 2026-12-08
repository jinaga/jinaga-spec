import JinagaSpec.Place
import JinagaSpec.Proofs.Reorder
import JinagaSpec.Proofs.Derivation
import JinagaSpec.Proofs.Exact
import JinagaSpec.Proofs.Maintain
import JinagaSpec.Proofs.Children
import JinagaSpec.Proofs.Collapse

/-!
# Placement reads what the specification reads (jinaga-spec#156, option B)

A level is a conjunction (`evalMatches_iff`), and an existential condition's
truth does not read the match it is written on, so moving one changes no
solution, as long as it stays in scope. It does: its host is the last match of
its level it names, and every label it names is bound there
(`scopedMatches_restrict`). So `rehost` keeps a well-scoped, well-named level
so, with the same solutions (`rehost_mem`), and `placeLevel`, which rehosts
every level at every depth, too (`placeLevel_mem`).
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

/-- **Rehosting keeps the solutions** of a level in scope and well named. -/
theorem rehost_mem {L : List Match} {S : List Name} (hs : ScopedMatches S L) (hw : WellNamedMatches S L)
    (env σ : Env) : σ ∈ evalMatches G env (rehost L) ↔ σ ∈ evalMatches G env L := by
  obtain ⟨hs', hw'⟩ := rehost_scoped hs hw
  rw [evalMatches_iff _ S env σ hs' hw'.nodup (wellNamed_names_notin hw'),
    evalMatches_iff _ S env σ hs hw.nodup (wellNamed_names_notin hw)]
  have ht : ∀ P : Label → Prop, (∀ m ∈ rehost L, P m.unknown) ↔ ∀ m ∈ L, P m.unknown := fun P => by
    have : (∀ y ∈ (rehost L).map (·.unknown), P y) ↔ (∀ y ∈ L.map (·.unknown), P y) := by rw [unknowns_rehost]
    simpa only [List.forall_mem_map] using this
  have hold : (∀ m ∈ rehost L, allHold G σ m.unknown.name m.conditions = true) ↔
      ∀ m ∈ L, allHold G σ m.unknown.name m.conditions = true := by
    simp only [allHold_iff]
    constructor
    · intro h m hm c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      cases hp : c.isPath
      · have hl : hostOf L c < L.length := hostOf_lt (List.ne_nil_of_mem hm)
        have := h ((rehost L)[hostOf L c]'(by simpa [length_rehost] using hl)) (List.getElem_mem _) c (by
          rw [getElem_rehost]
          exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, hm, List.mem_filter.mpr ⟨hc, by simp [hp]⟩⟩, by simp⟩))
        rwa [holds_host hp σ _ L[i].unknown.name] at this
      · have := h ((rehost L)[i]'(by simpa [length_rehost] using hi)) (List.getElem_mem _) c (by
          rw [getElem_rehost]; exact List.mem_append_left _ (List.mem_filter.mpr ⟨hc, hp⟩))
        simpa [getElem_rehost] using this
    · intro h m hm c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      rw [getElem_rehost] at hc ⊢
      rcases List.mem_append.mp hc with hc | hc
      · exact h _ (List.getElem_mem _) c (List.mem_filter.mp hc).1
      · obtain ⟨m', hm', hc'⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
        obtain ⟨hc', hp⟩ := List.mem_filter.mp hc'
        rw [holds_host (by simpa using hp) σ _ m'.unknown.name]
        exact h m' hm' c hc'
  have hn : ∀ x, x ∈ names (rehost L) ↔ x ∈ names L := by simp [names_rehost]
  exact ⟨fun h => ⟨fun x hx => h.frame x fun h' => hx ((hn x).mp h'), (ht fun u => ∃ x ∈ G, x.type = u.type ∧ σ u.name = some x.id).mp h.typed, hold.mp h.hold⟩,
    fun h => ⟨fun x hx => h.frame x fun h' => hx ((hn x).mpr h'), (ht fun u => ∃ x ∈ G, x.type = u.type ∧ σ u.name = some x.id).mpr h.typed, hold.mpr h.hold⟩⟩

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

/-- **A level placed has the solutions of the level** (`placeLevel`), when it
is in scope and well named. -/
theorem placeLevel_mem {ms : List Match} {A : List Name} (hs : ScopedMatches A ms) (hw : WellNamedMatches A ms)
    (env σ : Env) : σ ∈ evalMatches G env (placeLevel ms) ↔ σ ∈ evalMatches G env ms := by
  obtain ⟨p1, p2, p3⟩ := placeIn_spec (G := G) ms A hs hw
  rw [placeLevel, rehost_mem p1 p2, p3]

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

/-- The results read through a projection placed are those read through the
projection, when every path's matches, after `ms`, are in scope of `A` and
well named. -/
theorem readsAt_place {A : List Name} : ∀ (p : Projection) (ms : List Match) (σ : Env) (r : Result),
    (∀ x ∈ p.paths, ScopedMatches A (ms ++ x.1) ∧ WellNamedMatches A (ms ++ x.1)) →
      ((placeProjection p).ReadsAt G σ r ↔ p.ReadsAt G σ r)
  | p, ms, σ, .mk row cs, h => by
    rw [Projection.ReadsAt, Projection.ReadsAt, labels_place, children_place, List.length_map]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    let P := fun (c : List Match × Projection) (rs : List Result) =>
      (∀ r ∈ rs, ∃ τ ∈ evalMatches G σ c.1, c.2.ReadsAt G τ r) ∧ ∀ τ ∈ evalMatches G σ c.1, ∃ r ∈ rs, c.2.ReadsAt G τ r
    refine (forall_attach_zip (P := P)).trans (Iff.trans ?_ (forall_attach_zip (P := P)).symm)
    rw [List.zip_map_left, List.forall_mem_map]
    refine forall_congr' fun y => imp_congr_right fun hy => ?_
    have hc := (List.of_mem_zip hy).1
    have hcp : ∀ x ∈ y.1.2.paths, (y.1.1 ++ x.1, x.2) ∈ p.paths := fun x hx =>
      mem_paths.mpr (Or.inr ⟨y.1, hc, x, hx, rfl⟩)
    have hsw := h _ (hcp _ (mem_paths.mpr (Or.inl rfl)))
    rw [List.append_nil] at hsw
    have hs := (scopedMatches_append.mp hsw.1).2
    have hw := (wellNamedMatches_append.mp hsw.2).2
    have ih := fun τ r => readsAt_place (A := A) y.1.2 (ms ++ y.1.1) τ r fun x hx => by
      simpa [List.append_assoc] using h _ (hcp x hx)
    dsimp only at hs hw
    simp only [P, Prod.map, id, placeLevel_mem hs hw, ih]
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

/-- **The specification placed reads what it reads** (`Specification.place`),
when it and each child specification are well formed. -/
theorem place_correct {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d) (env : Env) (r : Result) :
    s.place.Reads G env r ↔ s.Reads G env r := by
  have hp : ∀ x ∈ s.projection.paths, ScopedMatches (s.given.map (·.name)) (s.matchList ++ x.1) ∧
      WellNamedMatches (s.given.map (·.name)) (s.matchList ++ x.1) := fun x hx =>
    have hd := h _ (List.mem_map_of_mem hx)
    ⟨hd.inScope, hd.wellNamed⟩
  have h0 := hp _ (mem_paths.mpr (Or.inl rfl))
  rw [List.append_nil] at h0
  simp only [Specification.Reads, Specification.place, Projection.Reads, placeLevel_mem h0.1 h0.2,
    readsAt_place _ _ _ _ hp]

/-- **No two feeds of option B have one identity**: `placedFeeds` keeps the
first of each (`Specification.placedKey`, `excluding-feed-twice`). -/
theorem placedFeeds_nodup (s : Specification) : ((placedFeeds s).map Specification.placedKey).Nodup :=
  List.pairwise_map.mpr firstOfKeys_distinct.2

end JinagaSpec
