import JinagaSpec.CanonOrder
import JinagaSpec.Proofs.Place
import JinagaSpec.Proofs.Canonical
import JinagaSpec.Proofs.NormalForm
import JinagaSpec.Proofs.DistinctLabels

/-!
# The canonical order reads what the specification reads (jinaga-spec#156)

A level is a conjunction (`evalMatches_iff`): what it reads does not depend
on the order of its matches, nor on which end a path condition is written on
(`sameConstraint_holds`), nor on which match an existential condition is
written on (`holds_host`), as long as every condition stays in scope. The
canonical order keeps it there whatever order `levelOrder` chooses: a path
condition goes on its later end, an existential condition on the last match
it names. So only two facts of the order are used: it is a permutation
(`levelOrder_perm`), and the labels are declared once (`Distinct`), so that
an existential condition moved after a match does not see its own labels
declared again.
-/
namespace JinagaSpec

variable {G : Graph}

/-! ## The order is a permutation -/

theorem pickNext_mem {joined : Nat → Nat → Bool} {toCtx : Nat → Bool} {key : Nat → List Nat}
    {placed rest : List Nat} (h : rest ≠ []) : pickNext joined toCtx key placed rest ∈ rest := by
  have hmin : ∀ c : List Nat, (∀ x ∈ c, x ∈ rest) → c ≠ [] →
      (match c with | [] => 0 | c :: cs => minByKey key c cs) ∈ rest
    | c :: cs, hc, _ => hc _ (minByKey_spec key c cs).1
  unfold pickNext
  refine hmin _ ?_ ?_ <;> split <;> (try split) <;>
    first
    | exact fun x hx => (List.mem_filter.mp hx).1
    | exact fun _ hx => hx
    | exact h
    | (intro e; simp [e] at *)

theorem greedy_perm {joined : Nat → Nat → Bool} {toCtx : Nat → Bool} {key : Nat → List Nat} :
    ∀ (n : Nat) (placed rest : List Nat), (greedy joined toCtx key n placed rest).Perm (placed ++ rest)
  | 0, _, _ => by rw [greedy]
  | _ + 1, placed, [] => by rw [greedy, List.append_nil]
  | n + 1, placed, r :: rs => by
    rw [greedy]
    refine (greedy_perm n _ _).trans ?_
    rw [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_cons_erase (pickNext_mem (List.cons_ne_nil r rs))).symm

theorem levelOrder_perm (rank : Name → Nat) (ctx : List Name) (ms : List Match) :
    (levelOrder rank ctx ms).Perm (List.range ms.length) := by
  unfold levelOrder
  exact (greedy_perm _ _ _).trans (by rw [List.nil_append])

theorem filterMap_range_getElem? {α : Type} : ∀ L : List α, (List.range L.length).filterMap (L[·]?) = L
  | [] => rfl
  | a :: L => by
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simpa [Function.comp_def] using filterMap_range_getElem? L

theorem permuteBy_perm {α : Type} {idx : List Nat} {L : List α} (h : idx.Perm (List.range L.length)) :
    (permuteBy idx L).Perm L :=
  (h.filterMap _).trans (.of_eq (filterMap_range_getElem? L))

/-! ## Where the conditions go -/

theorem mem_unitEdges {L : List Match} {a : Name} {pc : PathCondition} :
    (a, pc) ∈ unitEdges L ↔ ∃ m ∈ L, m.unknown.name = a ∧ .path pc ∈ m.conditions := by
  simp only [unitEdges, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨m, hm, c, hc, e⟩
    cases c with
    | path => simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨m, hm, rfl, hc⟩
    | existential => simp at e
  · rintro ⟨m, hm, rfl, hc⟩; exact ⟨m, hm, _, hc, rfl⟩

theorem indexIn_names {L : List Match} (hnd : (names L).Nodup) {k : Nat} (hk : k < L.length) :
    indexIn L[k].unknown.name (L.map (·.unknown.name)) = some k :=
  indexIn_of_getElem? hnd (by simp [hk])

theorem indexIn_names_iff {L : List Match} (hnd : (names L).Nodup) {x : Name} {k : Nat} :
    indexIn x (L.map (·.unknown.name)) = some k ↔ ∃ hk : k < L.length, L[k].unknown.name = x := by
  constructor
  · intro h
    have := getElem?_indexIn h
    simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff] at this
    obtain ⟨_, ⟨hk, rfl⟩, rfl⟩ := this
    exact ⟨hk, rfl⟩
  · rintro ⟨hk, rfl⟩; exact indexIn_names hnd hk

/-- A path condition of the `k`th match goes on its later end: reversed onto
the match it joins, if that is later; else it stays. -/
theorem homed_complete {L : List Match} (hnd : (names L).Nodup) {k : Nat} (hk : k < L.length)
    {pc : PathCondition} (hc : .path pc ∈ L[k].conditions) :
    (∃ ib, ∃ hb : ib < L.length, L[ib].unknown.name = pc.labelRight ∧ k < ib ∧
      ⟨pc.rolesRight, L[k].unknown.name, pc.rolesLeft⟩ ∈ homed L ib) ∨
    (pc ∈ homed L k ∧ ∀ ib (hb : ib < L.length), L[ib].unknown.name = pc.labelRight → ib ≤ k) := by
  have he : (L[k].unknown.name, pc) ∈ unitEdges L := mem_unitEdges.mpr ⟨_, List.getElem_mem hk, rfl, hc⟩
  have hk' := indexIn_names hnd hk
  unfold homed
  dsimp only
  cases hb : indexIn pc.labelRight (L.map (·.unknown.name)) with
  | none =>
    refine .inr ⟨List.mem_filterMap.mpr ⟨_, he, by simp [hk', hb]⟩, fun ib hib e => ?_⟩
    rw [← e, indexIn_names hnd hib] at hb; cases hb
  | some ib =>
    obtain ⟨hib, e⟩ := (indexIn_names_iff hnd).mp hb
    by_cases hlt : k < ib
    · exact .inl ⟨ib, hib, e, hlt, List.mem_filterMap.mpr ⟨_, he, by simp [hk', hb, hlt]⟩⟩
    · refine .inr ⟨List.mem_filterMap.mpr ⟨_, he, by simp [hk', hb, hlt]⟩, fun ib' hib' e' => ?_⟩
      rw [← e', indexIn_names hnd hib'] at hb
      cases hb; omega

/-- Every path condition homed on the `i`th match is one of the level's, as
written on it, or reversed from an earlier match it joins. -/
theorem homed_sound {L : List Match} (hnd : (names L).Nodup) {i : Nat} {pc' : PathCondition}
    (h : pc' ∈ homed L i) : ∃ k, ∃ hk : k < L.length, ∃ pc, .path pc ∈ L[k].conditions ∧
      ((k = i ∧ pc' = pc ∧ ∀ ib (hb : ib < L.length), L[ib].unknown.name = pc.labelRight → ib ≤ k) ∨
       (k < i ∧ ∃ hi : i < L.length, L[i].unknown.name = pc.labelRight ∧
         pc' = ⟨pc.rolesRight, L[k].unknown.name, pc.rolesLeft⟩)) := by
  unfold homed at h
  obtain ⟨⟨a, pc⟩, he, hf⟩ := List.mem_filterMap.mp h
  obtain ⟨m, hm, rfl, hc⟩ := mem_unitEdges.mp he
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
  refine ⟨k, hk, pc, hc, ?_⟩
  dsimp only at hf
  rw [indexIn_names hnd hk] at hf
  cases hb : indexIn pc.labelRight (L.map (·.unknown.name)) with
  | none =>
    rw [hb] at hf
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, beq_iff_eq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    refine .inl ⟨rfl, rfl, fun ib hib e => ?_⟩
    rw [← e, indexIn_names hnd hib] at hb; cases hb
  | some ib =>
    rw [hb] at hf
    obtain ⟨hib, e⟩ := (indexIn_names_iff hnd).mp hb
    dsimp only at hf
    split at hf
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq, beq_iff_eq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact .inr ⟨‹_›, hib, e, rfl⟩
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq, beq_iff_eq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      refine .inl ⟨rfl, rfl, fun ib' hib' e' => ?_⟩
      rw [← e', indexIn_names hnd hib'] at hb
      cases hb; omega

theorem length_arrange (rank : Name → Nat) (ctx : List Name) (L : List Match) :
    (arrange rank ctx L).length = L.length := by simp [arrange]

theorem arrange_getElem_unknown {rank : Name → Nat} {ctx : List Name} {L : List Match} {i : Nat}
    (h : i < (arrange rank ctx L).length) :
    (arrange rank ctx L)[i].unknown = (L[i]'(by simpa [length_arrange] using h)).unknown := by
  simp [arrange]

theorem unknowns_arrange (rank : Name → Nat) (ctx : List Name) (L : List Match) :
    (arrange rank ctx L).map (·.unknown) = L.map (·.unknown) :=
  List.ext_getElem (by simp [length_arrange]) fun i h _ => by simp [arrange_getElem_unknown]

theorem names_arrange (rank : Name → Nat) (ctx : List Name) (L : List Match) :
    names (arrange rank ctx L) = names L := by
  have := congrArg (List.map Label.name) (unknowns_arrange rank ctx L)
  simpa [names, List.map_map, Function.comp_def] using this

/-- The conditions of the `i`th match arranged: the path conditions homed on
it, and the existential conditions whose host it is. -/
theorem mem_arrange {rank : Name → Nat} {ctx : List Name} {L : List Match} {i : Nat}
    (h : i < (arrange rank ctx L).length) {c : Condition} :
    c ∈ (arrange rank ctx L)[i].conditions ↔
      (∃ pc ∈ homed L i, c = .path pc) ∨ (c ∈ existentials L ∧ hostOf L c = i) := by
  simp only [arrange, List.getElem_map, List.getElem_zipIdx, Match.conditions_mk, List.mem_append, List.mem_map,
    List.mem_mergeSort, List.mem_filter, beq_iff_eq, Nat.zero_add]
  exact or_congr (exists_congr fun _ => and_congr_right fun _ => eq_comm) Iff.rfl

/-- A path condition reversed onto its other end holds as before. -/
theorem reversed_holds {σ : Env} (u : Name) (pc : PathCondition) :
    holds G σ pc.labelRight (.path ⟨pc.rolesRight, u, pc.rolesLeft⟩) = holds G σ u (.path pc) :=
  sameConstraint_holds (a := (pc.labelRight, .path _)) (b := (u, .path pc)) (by simp [sameConstraint, Edge.reverse])

/-- **Arranged, a level's conditions hold together as before**: each path
condition is on one of its ends, each existential condition on some match. -/
theorem arrange_hold {L : List Match} (hnd : (names L).Nodup) (rank : Name → Nat) (ctx : List Name) (σ : Env) :
    (∀ m ∈ arrange rank ctx L, allHold G σ m.unknown.name m.conditions = true) ↔
      ∀ m ∈ L, allHold G σ m.unknown.name m.conditions = true := by
  simp only [allHold_iff]
  have hl := length_arrange rank ctx L
  constructor
  · intro h m hm c hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have hA : ∀ i (hi : i < L.length) c', c' ∈ ((arrange rank ctx L)[i]'(hl ▸ hi)).conditions →
        holds G σ L[i].unknown.name c' = true := fun i hi c' hc' => by
      have := h _ (List.getElem_mem _) c' hc'
      rwa [arrange_getElem_unknown] at this
    cases c with
    | path pc =>
      rcases homed_complete hnd hk hc with ⟨ib, hib, e, -, hmem⟩ | ⟨hmem, -⟩
      · have := hA ib hib _ ((mem_arrange _).mpr (.inl ⟨_, hmem, rfl⟩))
        rwa [e, reversed_holds] at this
      · exact hA k hk _ ((mem_arrange _).mpr (.inl ⟨_, hmem, rfl⟩))
    | existential e b =>
      have hmem : Condition.existential e b ∈ existentials L :=
        List.mem_flatMap.mpr ⟨_, hm, List.mem_filter.mpr ⟨hc, rfl⟩⟩
      have := hA _ (hostOf_lt (List.ne_nil_of_mem hm)) _ ((mem_arrange _).mpr (.inr ⟨hmem, rfl⟩))
      rwa [holds_host rfl σ _ L[k].unknown.name] at this
  · intro h m hm c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    rw [arrange_getElem_unknown]
    rcases (mem_arrange hi).mp hc with ⟨pc', hpc, rfl⟩ | ⟨hmem, -⟩
    · obtain ⟨k, hk, pc, hck, h'⟩ := homed_sound hnd hpc
      rcases h' with ⟨rfl, rfl, -⟩ | ⟨-, _, e, rfl⟩
      · exact h _ (List.getElem_mem hk) _ hck
      · rw [e, reversed_holds]
        exact h _ (List.getElem_mem hk) _ hck
    · obtain ⟨m', hm', hc'⟩ := List.mem_flatMap.mp hmem
      obtain ⟨hc', hp⟩ := List.mem_filter.mp hc'
      rw [holds_host (by simpa using hp) σ _ m'.unknown.name]
      exact h m' hm' c hc'

/-! ## Arranged, a level stays in scope -/

mutual
  /-- Matches that declare each label once, none in `A'`, are well named in
  `A'` if they are in some scope. -/
  theorem wellNamedMatches_rescope : ∀ (ms : List Match) (A A' : List Name), WellNamedMatches A ms →
      (declaredMatches ms).Nodup → (∀ x ∈ declaredMatches ms, x ∉ A') → WellNamedMatches A' ms
    | [], _, _, _, _, _ => trivial
    | .mk u cs :: rest, _, A', ⟨_, h2, h3, h4⟩, hnd, hA' => by
      simp only [declaredMatches, List.nodup_cons, List.mem_append, not_or] at hnd
      rw [declaredMatches] at hA'
      obtain ⟨hc, hr, -⟩ := List.nodup_append.mp hnd.2
      have hin : ∀ {L : List Name}, (∀ x ∈ L, x ∈ declaredConditions cs ++ declaredMatches rest) → ∀ x ∈ L, x ∉ u.name :: A' :=
        fun hL x hx hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · rcases List.mem_append.mp (hL _ hx) with h | h
            · exact hnd.1.1 h
            · exact hnd.1.2 h
          · exact hA' x (List.mem_cons_of_mem _ (hL x hx)) hmem
      exact ⟨hA' _ (List.mem_cons_self ..), h2,
        wellNamedConditions_rescope cs _ _ h3 hc (hin fun _ => List.mem_append_left _),
        wellNamedMatches_rescope rest _ _ h4 hr (hin fun _ => List.mem_append_right _)⟩

  theorem wellNamedConditions_rescope : ∀ (cs : List Condition) (A A' : List Name), WellNamedConditions A cs →
      (declaredConditions cs).Nodup → (∀ x ∈ declaredConditions cs, x ∉ A') → WellNamedConditions A' cs
    | [], _, _, _, _, _ => trivial
    | .path _ :: cs, A, A', ⟨_, h⟩, hnd, hA' =>
      ⟨trivial, wellNamedConditions_rescope cs A A' h (by simpa [declaredConditions] using hnd)
        (by simpa [declaredConditions] using hA')⟩
    | .existential _ ms :: cs, A, A', ⟨h1, h2⟩, hnd, hA' => by
      simp only [declaredConditions, List.mem_append] at hnd hA'
      obtain ⟨hm, hc, -⟩ := List.nodup_append.mp hnd
      exact ⟨wellNamedMatches_rescope ms A A' h1 hm fun x hx => hA' x (.inl hx),
        wellNamedConditions_rescope cs A A' h2 hc fun x hx => hA' x (.inr hx)⟩
end

/-- The scope of a match's path conditions: the matches before it, and `S`. -/
theorem mem_outer {L : List Match} {S : List Name} {i : Nat} {x : Name} :
    x ∈ ((names L).take i).reverse ++ S ↔ x ∈ S ∨ ∃ k, ∃ hk : k < L.length, k < i ∧ L[k].unknown.name = x := by
  rw [List.mem_append, List.mem_reverse, List.mem_take_iff_getElem, or_comm]
  simp only [names, List.length_map, List.getElem_map]
  exact or_congr Iff.rfl ⟨fun ⟨k, hk, e⟩ => ⟨k, by omega, by omega, e⟩, fun ⟨k, hk, hki, e⟩ => ⟨k, by omega, e⟩⟩

/-- **Arranged, a permutation of a level stays in scope and well named**, if
the level declares each label once. -/
theorem arrange_scoped {L Q : List Match} {S : List Name} (hp : Q.Perm L) (hs : ScopedMatches S L)
    (hw : WellNamedMatches S L) (hd : (declaredMatches L).Nodup) (rank : Name → Nat) (ctx : List Name) :
    ScopedMatches S (arrange rank ctx Q) ∧ WellNamedMatches S (arrange rank ctx Q) := by
  have hsi := allAt_iff.mp (scopedMatches_allAt.mp hs)
  have hwi := allAt_iff.mp (wellNamedMatches_allAt.mp hw)
  have hnQ : ∀ x, x ∈ names Q ↔ x ∈ names L := fun x => (hp.map _).mem_iff
  have hndQ : (names Q).Nodup := (hp.map _).nodup_iff.mpr hw.nodup
  -- A label of a match of `Q`, by its position.
  have hpos : ∀ x ∈ names L, ∃ k, ∃ hk : k < Q.length, Q[k].unknown.name = x := fun x hx => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ((hnQ x).mpr hx)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    exact ⟨k, hk, rfl⟩
  -- What a condition of the level names, wherever it is written.
  have hcond : ∀ m ∈ L, ∀ c ∈ m.conditions, (∀ pc, c = .path pc → pc.labelRight ≠ m.unknown.name ∧
        (pc.labelRight ∈ S ∨ pc.labelRight ∈ names L)) ∧
      (∀ e b, c = .existential e b → ∃ A, ScopedMatches A b ∧ WellNamedMatches A b ∧
        (∀ x ∈ A, x ∈ S ∨ x ∈ names L) ∧ (declaredMatches b).Nodup ∧ ∀ x ∈ declaredMatches b, x ∉ S ++ names L) := by
    intro m hm c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hsc := (scopedConditions_iff _).mp (hsi j hj) c hc
    refine ⟨fun pc e => ?_, fun e b he => ?_⟩
    · subst e
      rcases mem_outer.mp hsc with h | ⟨k, hk, hkj, e⟩
      · exact ⟨fun e => wellNamed_names_notin hw _ (List.mem_map_of_mem (List.getElem_mem hj)) (e ▸ h), .inl h⟩
      · refine ⟨fun e' => ?_, .inr (e ▸ List.mem_map_of_mem (List.getElem_mem hk))⟩
        have := (List.Nodup.getElem_inj hw.nodup (hi := by simpa [names] using hk) (hj := by simpa [names] using hj)).mp
          (by simpa [names] using e.trans e')
        omega
    · subst he
      have hwb : WellNamedMatches _ b := (wellNamedConditions_iff _).mp (hwi j hj).2.2 _ hc
      have hcount := List.nodup_iff_count.mpr fun a => Nat.le_trans (count_cond a hm hc) (List.nodup_iff_count.mp hd a)
      obtain ⟨-, hnb, hdis⟩ := List.nodup_append.mp hcount
      refine ⟨_, hsc, hwb, fun x hx => ?_, hnb, fun x hx hx' => ?_⟩
      · rcases (mem_inner hj).mp hx with h | ⟨k, hk, -, rfl⟩
        · exact .inl h
        · exact .inr (List.mem_map_of_mem (List.getElem_mem hk))
      · rcases List.mem_append.mp hx' with h | h
        · exact wellNamed_declared _ b hwb x hx ((mem_inner hj).mpr (.inl h))
        · exact hdis x h x hx rfl
  rw [scopedMatches_allAt, allAt_iff, wellNamedMatches_allAt, allAt_iff, names_arrange]
  have hl := length_arrange rank ctx Q
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> have hi' : i < Q.length := hl ▸ hi <;>
    rw [arrange_getElem_unknown hi]
  · refine (scopedConditions_iff _).mpr fun c hc => ?_
    rcases (mem_arrange hi).mp hc with ⟨pc', hpc, rfl⟩ | ⟨hmem, hh⟩
    · show pc'.labelRight ∈ _
      obtain ⟨k, hk, pc, hck, h'⟩ := homed_sound hndQ hpc
      rcases h' with ⟨rfl, rfl, hle⟩ | ⟨hki, -, -, rfl⟩
      · obtain ⟨hne, hin⟩ := (hcond _ (hp.mem_iff.mp (List.getElem_mem hk)) _ hck).1 _ rfl
        rcases hin with h | h
        · exact List.mem_append_right _ h
        · obtain ⟨ib, hib, e⟩ := hpos _ h
          have := hle ib hib e
          have : ib ≠ k := fun h' => hne (by subst h'; exact e.symm)
          exact mem_outer.mpr (.inr ⟨ib, hib, by omega, e⟩)
      · exact mem_outer.mpr (.inr ⟨k, hk, hki, rfl⟩)
    · obtain ⟨m', hm', hc'⟩ := List.mem_flatMap.mp hmem
      obtain ⟨hc', hpath⟩ := List.mem_filter.mp hc'
      cases c with
      | path => simp [Condition.isPath] at hpath
      | existential e b =>
        obtain ⟨A, hsb, hwb, hA, -, hdb⟩ := (hcond _ (hp.mem_iff.mp hm') _ hc').2 e b rfl
        refine scopedMatches_restrict b A _ (b.map (·.unknown.name)) hsb hwb fun x hx h => ?_
        rcases h with h | h
        · refine (mem_inner hi').mpr ?_
          rcases hA x hx with h' | h'
          · exact .inl h'
          · obtain ⟨k, hk, rfl⟩ := hpos _ h'
            exact .inr ⟨k, hk, hh ▸ hostOf_ge hk (List.contains_iff_mem.mpr h), rfl⟩
        · rcases hA x hx with h' | h'
          · exact absurd (List.mem_append_left _ h') (hdb x ((names_sublist b).subset h))
          · exact absurd (List.mem_append_right _ h') (hdb x ((names_sublist b).subset h))
  · refine ⟨fun h => ?_, wellNamed_ordinary hw _ (hp.mem_iff.mp (List.getElem_mem hi')),
      (wellNamedConditions_iff _).mpr fun c hc => ?_⟩
    · rcases mem_outer.mp h with h | ⟨k, hk, hki, e⟩
      · exact wellNamed_names_notin hw _ ((hnQ _).mp (List.mem_map_of_mem (List.getElem_mem hi'))) h
      · have := (List.Nodup.getElem_inj hndQ (hi := by simpa [names] using hk) (hj := by simpa [names] using hi')).mp
          (by simpa [names] using e)
        omega
    · rcases (mem_arrange hi).mp hc with ⟨pc', -, rfl⟩ | ⟨hmem, -⟩
      · trivial
      · obtain ⟨m', hm', hc'⟩ := List.mem_flatMap.mp hmem
        obtain ⟨hc', hpath⟩ := List.mem_filter.mp hc'
        cases c with
        | path => simp [Condition.isPath] at hpath
        | existential e b =>
          obtain ⟨A, -, hwb, -, hnb, hdb⟩ := (hcond _ (hp.mem_iff.mp hm') _ hc').2 e b rfl
          refine wellNamedMatches_rescope b A _ hwb hnb fun x hx hx' => hdb x hx ?_
          rcases (mem_inner hi').mp hx' with h | ⟨k, hk, -, rfl⟩
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ ((hnQ _).mp (List.mem_map_of_mem (List.getElem_mem hk)))

/-- **Arranged, a permutation of a level has the level's solutions.** -/
theorem arrange_mem {L Q : List Match} {S : List Name} (hp : Q.Perm L) (hs : ScopedMatches S L)
    (hw : WellNamedMatches S L) (hd : (declaredMatches L).Nodup) (rank : Name → Nat) (ctx : List Name)
    (env σ : Env) : σ ∈ evalMatches G env (arrange rank ctx Q) ↔ σ ∈ evalMatches G env L := by
  obtain ⟨hs', hw'⟩ := arrange_scoped hp hs hw hd rank ctx
  rw [evalMatches_iff _ S env σ hs' hw'.nodup (wellNamed_names_notin hw'),
    evalMatches_iff _ S env σ hs hw.nodup (wellNamed_names_notin hw)]
  have hn : ∀ x, x ∈ names (arrange rank ctx Q) ↔ x ∈ names L := fun x => by
    rw [names_arrange]; exact (hp.map _).mem_iff
  have ht : ∀ P : Label → Prop, (∀ m ∈ arrange rank ctx Q, P m.unknown) ↔ ∀ m ∈ L, P m.unknown := fun P => by
    have : (∀ y ∈ (arrange rank ctx Q).map (·.unknown), P y) ↔ (∀ y ∈ L.map (·.unknown), P y) := by
      rw [unknowns_arrange]; exact forall_congr' fun y => imp_congr_left (hp.map _).mem_iff
    simpa only [List.forall_mem_map] using this
  have hold : (∀ m ∈ arrange rank ctx Q, allHold G σ m.unknown.name m.conditions = true) ↔
      ∀ m ∈ L, allHold G σ m.unknown.name m.conditions = true :=
    (arrange_hold ((hp.map _).nodup_iff.mpr hw.nodup) rank ctx σ).trans (forall_congr' fun m => imp_congr_left hp.mem_iff)
  have hT := ht fun u => ∃ x ∈ G, x.type = u.type ∧ σ u.name = some x.id
  exact ⟨fun h => ⟨fun x hx => h.frame x fun h' => hx ((hn x).mp h'), hT.mp h.typed, hold.mp h.hold⟩,
    fun h => ⟨fun x hx => h.frame x fun h' => hx ((hn x).mpr h'), hT.mpr h.typed, hold.mpr h.hold⟩⟩

/-! ## Arranged, a level declares the same labels -/

theorem declaredConditions_eq_flatMap : ∀ cs : List Condition,
    declaredConditions cs = cs.flatMap fun c => declaredConditions [c]
  | [] => by simp [declaredConditions]
  | c :: cs => by rw [declaredConditions_cons, declaredConditions_eq_flatMap cs, List.flatMap_cons]

theorem declaredMatches_perm : ∀ ms : List Match,
    (declaredMatches ms).Perm (names ms ++ (ms.flatMap (·.conditions)).flatMap fun c => declaredConditions [c])
  | [] => by simp [declaredMatches, names]
  | .mk u cs :: rest => by
    rw [declaredMatches, names, List.map_cons, List.flatMap_cons, List.flatMap_append,
      ← declaredConditions_eq_flatMap, List.cons_append]
    refine List.Perm.cons _ ?_
    refine ((declaredMatches_perm rest).append_left _).trans ?_
    exact List.perm_append_comm_assoc _ _ _

theorem perm_flatMap_left {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, (f a).Perm (g a)) →
    (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .nil
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a (.head _)).append (perm_flatMap_left fun b hb => h b (.tail _ hb))

/-- The items of `l` sorted by `f` below `n`, in order of `f`, are `l`'s. -/
theorem perm_flatMap_range_filter {α : Type} (f : α → Nat) :
    ∀ (n : Nat) (l : List α), (∀ x ∈ l, f x < n) → ((List.range n).flatMap fun i => l.filter (f · == i)).Perm l
  | 0, [], _ => by simp
  | 0, x :: _, h => absurd (h x (.head _)) (Nat.not_lt_zero _)
  | n + 1, l, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hc : (List.range n).flatMap (fun i => l.filter (f · == i)) =
        (List.range n).flatMap fun i => (l.filter (f · < n)).filter (f · == i) :=
      flatMap_congr fun i hi => by
        rw [List.filter_filter]
        exact List.filter_congr fun x _ => by
          have := List.mem_range.mp hi
          by_cases e : f x = i <;> simp [e, this]
    rw [hc]
    refine ((perm_flatMap_range_filter f n _ fun x hx => by simpa using (List.mem_filter.mp hx).2).append_right _).trans ?_
    have : l.filter (f · == n) = l.filter fun x => !decide (f x < n) := List.filter_congr fun x hx => by
      have := h x hx
      rw [Bool.eq_iff_iff]; simp; omega
    rw [this]
    exact List.filter_append_perm _ l

theorem existentials_arrange (rank : Name → Nat) (ctx : List Name) (L : List Match) :
    (existentials (arrange rank ctx L)).Perm (existentials L) := by
  have h : existentials (arrange rank ctx L) =
      (L.zipIdx.map Prod.snd).flatMap fun i => ((existentials L).filter (hostOf L · == i)).mergeSort
        fun a b => condSortKey rank ctx a ≤ condSortKey rank ctx b := by
    simp only [existentials, arrange, List.flatMap_map, Match.conditions_mk, List.filter_append]
    refine flatMap_congr fun p _ => ?_
    rw [List.filter_map]
    rw [List.filter_eq_nil_iff.mpr fun _ _ => by simp [Condition.isPath], List.map_nil, List.nil_append]
    refine List.filter_eq_self.mpr fun c hc => ?_
    obtain ⟨hc, -⟩ := List.mem_filter.mp ((List.mem_mergeSort ..).mp hc)
    obtain ⟨_, -, hc⟩ := List.mem_flatMap.mp hc
    exact (List.mem_filter.mp hc).2
  rw [h, List.zipIdx_map_snd, ← List.range_eq_range']
  refine (perm_flatMap_left fun i _ => List.mergeSort_perm ..).trans ?_
  exact perm_flatMap_range_filter _ _ _ fun c hc => by
    obtain ⟨m, hm, -⟩ := List.mem_flatMap.mp hc
    exact hostOf_lt (List.ne_nil_of_mem hm)

/-- Only existential conditions declare labels. -/
theorem flatMap_declared (ms : List Match) :
    (ms.flatMap (·.conditions)).flatMap (fun c => declaredConditions [c]) =
      (existentials ms).flatMap fun c => declaredConditions [c] := by
  simp only [existentials, List.flatMap_assoc]
  refine flatMap_congr fun m _ => ?_
  induction m.conditions with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [Condition.isPath, ih, declaredConditions]

/-- A level declares its names and what its existential conditions declare. -/
theorem declaredMatches_perm' (ms : List Match) :
    (declaredMatches ms).Perm (names ms ++ (existentials ms).flatMap fun c => declaredConditions [c]) := by
  rw [← flatMap_declared]; exact declaredMatches_perm ms

theorem declared_perm {L Q : List Match} (hp : Q.Perm L) : (declaredMatches Q).Perm (declaredMatches L) :=
  (declaredMatches_perm Q).trans <| ((hp.map _).append ((hp.flatMap_right _).flatMap_right _)).trans
    (declaredMatches_perm L).symm

theorem declared_arrange (rank : Name → Nat) (ctx : List Name) (L : List Match) :
    (declaredMatches (arrange rank ctx L)).Perm (declaredMatches L) := by
  refine (declaredMatches_perm' _).trans ?_
  rw [names_arrange]
  exact (((existentials_arrange rank ctx L).flatMap_right _).append_left _).trans (declaredMatches_perm' L).symm

/-! ## Every level in canonical order -/

/-- **One level put in canonical order** stays in scope and well named,
declares the same labels, and has the same solutions. -/
theorem levelStep_spec {ms L : List Match} {S : List Name} (hlen : L.length = ms.length)
    (hs : ScopedMatches S L) (hw : WellNamedMatches S L) (hd : (declaredMatches L).Nodup)
    (rank : Name → Nat) (ctx : List Name) :
    ScopedMatches S (levelStep rank ctx ms L) ∧ WellNamedMatches S (levelStep rank ctx ms L) ∧
      (declaredMatches (levelStep rank ctx ms L)).Perm (declaredMatches L) ∧
      ∀ env σ, σ ∈ evalMatches G env (levelStep rank ctx ms L) ↔ σ ∈ evalMatches G env L := by
  have hp : (permuteBy (levelOrder rank ctx ms) L).Perm L := permuteBy_perm (hlen ▸ levelOrder_perm rank ctx ms)
  obtain ⟨h1, h2⟩ := arrange_scoped hp hs hw hd rank _
  exact ⟨h1, h2, (declared_arrange ..).trans (declared_perm hp), arrange_mem hp hs hw hd rank _⟩

mutual
  /-- Putting the levels inside a level in canonical order keeps it in scope,
  well named, declaring the same labels, and with the same solutions. -/
  theorem canonIn_spec (rank : Name → Nat) : ∀ (ctx : List Name) (ms : List Match) (A : List Name),
      ScopedMatches A ms → WellNamedMatches A ms → (declaredMatches ms).Nodup →
      ScopedMatches A (canonIn rank ctx ms) ∧ WellNamedMatches A (canonIn rank ctx ms) ∧
        (declaredMatches (canonIn rank ctx ms)).Perm (declaredMatches ms) ∧
        (canonIn rank ctx ms).length = ms.length ∧ ∀ env, evalMatches G env (canonIn rank ctx ms) = evalMatches G env ms
    | _, [], _, _, _, _ => by rw [canonIn]; exact ⟨trivial, trivial, .refl _, rfl, fun _ => rfl⟩
    | ctx, .mk u cs :: rest, A, ⟨hs1, hs2⟩, ⟨hw0, hw1, hw2, hw3⟩, hd => by
      rw [canonIn]
      rw [declaredMatches, List.nodup_cons] at hd
      obtain ⟨hdc, hdr, -⟩ := List.nodup_append.mp hd.2
      obtain ⟨c1, c2, c3, c4⟩ := canonConds_spec rank ctx cs u.name A hs1 hw2 hdc
      obtain ⟨r1, r2, r3, r4, r5⟩ := canonIn_spec rank ctx rest (u.name :: A) hs2 hw3 hdr
      refine ⟨⟨c1, r1⟩, ⟨hw0, hw1, c2, r2⟩, ?_, by simp [r4], fun env => ?_⟩
      · rw [declaredMatches, declaredMatches]; exact (c3.append r3).cons _
      · simp only [evalMatches, c4, r5]

  theorem canonConds_spec (rank : Name → Nat) : ∀ (ctx : List Name) (cs : List Condition) (u : Name) (A : List Name),
      ScopedConditions (u :: A) A cs → WellNamedConditions (u :: A) cs → (declaredConditions cs).Nodup →
      ScopedConditions (u :: A) A (canonConds rank ctx cs) ∧ WellNamedConditions (u :: A) (canonConds rank ctx cs) ∧
        (declaredConditions (canonConds rank ctx cs)).Perm (declaredConditions cs) ∧
        ∀ σ v, allHold G σ v (canonConds rank ctx cs) = allHold G σ v cs
    | _, [], _, _, _, _, _ => by rw [canonConds]; exact ⟨trivial, trivial, .refl _, fun _ _ => rfl⟩
    | ctx, .path pc :: cs, u, A, ⟨h1, h2⟩, ⟨_, h3⟩, hd => by
      obtain ⟨a, b, c, d⟩ := canonConds_spec rank ctx cs u A h2 h3 (by simpa [declaredConditions] using hd)
      rw [canonConds]
      exact ⟨⟨h1, a⟩, ⟨trivial, b⟩, by simpa [declaredConditions] using c, fun σ v => by simp [allHold, d]⟩
    | ctx, .existential e ms :: cs, u, A, ⟨h1, h2⟩, ⟨h3, h4⟩, hd => by
      rw [declaredConditions] at hd
      obtain ⟨hdm, hdc, -⟩ := List.nodup_append.mp hd
      obtain ⟨a, b, c, d⟩ := canonConds_spec rank ctx cs u A h2 h4 hdc
      obtain ⟨p1, p2, p3, p4, p5⟩ := canonIn_spec rank (ctx ++ orderedNames rank ctx ms) ms (u :: A) h1 h3 hdm
      obtain ⟨q1, q2, q3, q4⟩ := levelStep_spec (G := G) p4 p1 p2 (p3.nodup_iff.mpr hdm) rank ctx
      rw [canonConds]
      refine ⟨⟨q1, a⟩, ⟨q2, b⟩, ?_, fun σ v => ?_⟩
      · rw [declaredConditions, declaredConditions]; exact (q3.trans p3).append c
      · have := isEmpty_congr fun τ => (q4 σ τ).trans (by rw [p5])
        simp [allHold, holds, this, d]
end

/-- **A level in canonical order** (`canonLevel`) stays in scope and well
named, declares the same labels, and has the same solutions. -/
theorem canonLevel_spec {ms : List Match} {A : List Name} (hs : ScopedMatches A ms) (hw : WellNamedMatches A ms)
    (hd : (declaredMatches ms).Nodup) (rank : Name → Nat) (ctx : List Name) :
    ScopedMatches A (canonLevel rank ctx ms) ∧ WellNamedMatches A (canonLevel rank ctx ms) ∧
      (declaredMatches (canonLevel rank ctx ms)).Perm (declaredMatches ms) ∧
      ∀ env σ, σ ∈ evalMatches G env (canonLevel rank ctx ms) ↔ σ ∈ evalMatches G env ms := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := canonIn_spec (G := G) rank (ctx ++ orderedNames rank ctx ms) ms A hs hw hd
  obtain ⟨q1, q2, q3, q4⟩ := levelStep_spec (G := G) p4 p1 p2 (p3.nodup_iff.mpr hd) rank ctx
  exact ⟨q1, q2, q3.trans p3, fun env σ => (q4 env σ).trans (by rw [p5])⟩

/-! ## The specification in canonical order -/

theorem canonComponents_children (rank : Name → Nat) (ctx : List Name) : ∀ cs : List Component,
    (canonComponents rank ctx cs).filterMap (fun
      | .specification _ ms p => some (ms, p)
      | .fact .. | .field .. | .hash .. => none) =
    (cs.filterMap fun
      | .specification _ ms p => some (ms, p)
      | .fact .. | .field .. | .hash .. => none).map fun c =>
        (canonLevel rank ctx c.1, canonProjection rank (ctx ++ orderedNames rank ctx c.1) c.2)
  | [] => by simp [canonComponents]
  | c :: cs => by cases c <;> simp [canonComponents, canonComponents_children rank ctx cs]

theorem children_canon (rank : Name → Nat) (ctx : List Name) (p : Projection) :
    (canonProjection rank ctx p).children = p.children.map fun c =>
      (canonLevel rank ctx c.1, canonProjection rank (ctx ++ orderedNames rank ctx c.1) c.2) := by
  cases p with
  | fact => simp [canonProjection, Projection.children]
  | composite cs => simp only [canonProjection, Projection.children]; exact canonComponents_children rank ctx cs

theorem labels_canon (rank : Name → Nat) (ctx : List Name) (p : Projection) :
    (canonProjection rank ctx p).labels = p.labels := by
  cases p with
  | fact => simp [canonProjection]
  | composite cs =>
    simp only [canonProjection, Projection.labels]
    induction cs with
    | nil => simp [canonComponents]
    | cons c cs ih => cases c <;> simp [canonComponents, ih, Component.labels]

/-- The results read through a projection in canonical order are those read
through the projection, when every path's matches, after `ms`, are in scope
of `A`, well named, and declare each label once. -/
theorem readsAt_canon {A : List Name} (rank : Name → Nat) : ∀ (p : Projection) (ctx : List Name) (ms : List Match)
    (σ : Env) (r : Result),
    (∀ x ∈ p.paths, ScopedMatches A (ms ++ x.1) ∧ WellNamedMatches A (ms ++ x.1) ∧ (declaredMatches (ms ++ x.1)).Nodup) →
      ((canonProjection rank ctx p).ReadsAt G σ r ↔ p.ReadsAt G σ r)
  | p, ctx, ms, σ, .mk row cs, h => by
    rw [Projection.ReadsAt, Projection.ReadsAt, labels_canon, children_canon, List.length_map]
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
    have hw := (wellNamedMatches_append.mp hsw.2.1).2
    have hd := (List.nodup_append.mp (declared_append ms _ ▸ hsw.2.2)).2.1
    have ih := fun τ r => readsAt_canon (A := A) rank y.1.2 (ctx ++ orderedNames rank ctx y.1.1) (ms ++ y.1.1) τ r
      fun x hx => by simpa [List.append_assoc] using h _ (hcp x hx)
    dsimp only at hs hw hd
    simp only [P, Prod.map, id, (canonLevel_spec hs hw hd rank ctx).2.2.2, ih]
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

/-- **The specification in canonical order reads what it reads**
(`Specification.canonOrder`), when it and each child specification are well
formed and declare each label once. -/
theorem canonOrder_reads {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d ∧ DistinctLabels d)
    (env : Env) (r : Result) : s.canonOrder.Reads G env r ↔ s.Reads G env r := by
  have hp : ∀ x ∈ s.projection.paths, ScopedMatches (s.given.map (·.name)) (s.matchList ++ x.1) ∧
      WellNamedMatches (s.given.map (·.name)) (s.matchList ++ x.1) ∧ (declaredMatches (s.matchList ++ x.1)).Nodup :=
    fun x hx =>
      have hd := h _ (List.mem_map_of_mem hx)
      ⟨hd.1.inScope, hd.1.wellNamed, hd.2⟩
  have h0 := hp _ (mem_paths.mpr (Or.inl rfl))
  rw [List.append_nil] at h0
  simp only [Specification.Reads, Specification.canonOrder, Projection.Reads,
    (canonLevel_spec h0.1 h0.2.1 h0.2.2 _ _).2.2.2, readsAt_canon _ _ _ _ _ _ hp]

end JinagaSpec
