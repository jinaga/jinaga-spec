import JinagaSpec.CanonOrder
import JinagaSpec.Proofs.Place
import JinagaSpec.Proofs.Canonical
import JinagaSpec.Proofs.NormalForm
import JinagaSpec.Proofs.DistinctLabels
import JinagaSpec.Proofs.Repeated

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
declared again (`canonOrder_reads`).

Every level in canonical order is walkable when every level as written is
(`canonLevel_rooted`): the order places a match joined to one placed, or to
the context, while there is one (`greedy_joined`). Every descendant of the
canonical order is then well formed, declares each label once and is walkable
(`canonOrder_descendants`), so each feed theorem of `buildFeeds` holds of
`canonFeeds`, which orders the specification, collapses it and orders it
again: cover, convergence,
deferral in canonical order, and distinct labels (`canonFeeds_cover`,
`canonFeed_converges`, `canonFeeds_defer`, `canonFeeds_nodup`). Not proved
here: that two writings of a specification (reordered and with conditions
moved, `Specification.Rewrites`, and each `ReadStep`) have feeds of the same
keys. That no feed of a bridged specification is a product is what `Bridged`
says (fix F, `ProductFree.lean`).
-/
namespace JinagaSpec

variable {G : Graph}

/-! ## The order is a permutation -/

/-- The candidates `pickNext` picks from. -/
abbrev pickCands (J : Nat → Nat → Bool) (T : Nat → Bool) (placed rest : List Nat) : List Nat :=
  let c1 := rest.filter fun u => placed.any (J u)
  let c2 := rest.filter fun u => T u || placed.any (J u)
  if !c1.isEmpty then c1 else if !c2.isEmpty then c2 else rest

theorem pickCands_sub (J : Nat → Nat → Bool) (T : Nat → Bool) (placed rest : List Nat) :
    pickCands J T placed rest ⊆ rest := by
  dsimp only [pickCands]
  split
  · exact fun _ h => (List.mem_filter.1 h).1
  · split
    · exact fun _ h => (List.mem_filter.1 h).1
    · exact List.Subset.refl _

/-- `pickNext` picks the candidate of least key. -/
theorem pickNext_least {J : Nat → Nat → Bool} {T : Nat → Bool} {K : Nat → List Nat} {placed rest : List Nat}
    (hne : rest ≠ []) : pickNext J T K placed rest ∈ pickCands J T placed rest ∧
      ∀ y ∈ pickCands J T placed rest, K (pickNext J T K placed rest) ≤ K y := by
  have e : pickNext J T K placed rest = match pickCands J T placed rest with
    | [] => 0
    | c :: cs => minByKey K c cs := rfl
  rw [e]
  generalize hC : pickCands J T placed rest = C
  dsimp only [pickCands] at hC
  cases C with
  | nil => split at hC <;> (try split at hC) <;> simp_all
  | cons c cs => exact minByKey_spec K c cs

/-- What holds of every candidate holds of the one `pickNext` picks. -/
theorem pickNext_cands {joined : Nat → Nat → Bool} {toCtx : Nat → Bool} {key : Nat → List Nat}
    {placed rest : List Nat} (h : rest ≠ []) {P : Nat → Prop}
    (hP : ∀ x ∈ pickCands joined toCtx placed rest, P x) : P (pickNext joined toCtx key placed rest) :=
  hP _ (pickNext_least h).1

theorem pickNext_mem {joined : Nat → Nat → Bool} {toCtx : Nat → Bool} {key : Nat → List Nat}
    {placed rest : List Nat} (h : rest ≠ []) : pickNext joined toCtx key placed rest ∈ rest :=
  pickCands_sub _ _ _ _ (pickNext_least h).1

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

/-- A level whose unknowns are told apart: two positions with one name are one. -/
theorem names_getElem_inj {L : List Match} (hnd : (names L).Nodup) {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (h : L[i].unknown.name = L[j].unknown.name) : i = j :=
  (List.Nodup.getElem_inj hnd (hi := by simpa [names] using hi) (hj := by simpa [names] using hj)).mp
    (by simpa [names] using h)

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

/-- Matches that declare each label once, none in `A'`, are well named in `A'`
if they are in some scope. -/
theorem wellNamedMatches_rescope (ms : List Match) (A A' : List Name) (h : WellNamedMatches A ms)
    (hnd : (declaredMatches ms).Nodup) (hA' : ∀ x ∈ declaredMatches ms, x ∉ A') : WellNamedMatches A' ms :=
  wellNamed_of_distinct A' ms ⟨hnd, hA'⟩ fun x hx => declaredInMatches_ordinary ms A h x (by rw [declaredInMatches_eq]; exact hx)

theorem wellNamedConditions_rescope (cs : List Condition) (A A' : List Name) (h : WellNamedConditions A cs)
    (hnd : (declaredConditions cs).Nodup) (hA' : ∀ x ∈ declaredConditions cs, x ∉ A') : WellNamedConditions A' cs :=
  wellNamedConditions_of_distinct A' cs ⟨hnd, hA'⟩
    fun x hx => declaredInConditions_ordinary cs A h x (by rw [declaredInConditions_eq]; exact hx)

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
        have := names_getElem_inj hw.nodup hk hj (e.trans e')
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
      · have := names_getElem_inj hndQ hk hi' e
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
    (canonLevel_spec h0.1 h0.2.1 h0.2.2 _ _).2.2.2,
    readsAt_map (Q := fun l => ScopedMatches (s.given.map (·.name)) l ∧ WellNamedMatches (s.given.map (·.name)) l ∧
        (declaredMatches l).Nodup)
      (canonProjection (rankIn (spreadSpec s).leafOrder)) (canonLevel (rankIn (spreadSpec s).leafOrder)) (fun ctx ms => ctx ++ orderedNames (rankIn (spreadSpec s).leafOrder) ctx ms)
      (fun _ => labels_canon _ _) (fun _ => children_canon _ _)
      (fun _ ms ms' _ _ h => (canonLevel_spec (scopedMatches_append.mp h.1).2 (wellNamedMatches_append.mp h.2.1).2
        (List.nodup_append.mp (declared_append ms _ ▸ h.2.2)).2.1 _ _).2.2.2 _ _)
      _ _ _ _ _ hp]


/-! ## Each match is joined to what is placed before it -/

/-- A match joined to a placed one, or to the context, is placed next if
there is one: `pickNext` takes its candidates among them. -/
theorem pickNext_joined {joined : Nat → Nat → Bool} {toCtx : Nat → Bool} {key : Nat → List Nat}
    {placed rest : List Nat} (h : ∃ u ∈ rest, (toCtx u || placed.any (joined u)) = true) :
    (toCtx (pickNext joined toCtx key placed rest) || placed.any (joined (pickNext joined toCtx key placed rest))) = true := by
  obtain ⟨u, hu, hatt⟩ := h
  refine pickNext_cands (P := fun x => (toCtx x || placed.any (joined x)) = true) (List.ne_nil_of_mem hu) fun x hx => ?_
  dsimp only [pickCands] at hx
  split at hx
  · simp [(List.mem_filter.mp hx).2]
  · split at hx
    · exact (List.mem_filter.mp hx).2
    · rename_i h2
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, Classical.not_not] at h2
      exact (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hu, hatt⟩) h2).elim

theorem greedy_prefix {joined : Nat → Nat → Bool} {toCtx : Nat → Bool} {key : Nat → List Nat} :
    ∀ (n : Nat) (placed rest : List Nat), ∃ t, greedy joined toCtx key n placed rest = placed ++ t
  | 0, _, rest => ⟨rest, by rw [greedy]⟩
  | _ + 1, _, [] => ⟨[], by rw [greedy, List.append_nil]⟩
  | n + 1, placed, r :: rs => by
    rw [greedy]
    obtain ⟨t, ht⟩ := greedy_prefix n (placed ++ [pickNext joined toCtx key placed (r :: rs)]) _
    exact ⟨pickNext joined toCtx key placed (r :: rs) :: t, by rw [ht]; simp⟩

/-- **Each unit `greedy` places is joined to one placed before it, or to the
context**, if, whatever is placed, some unit left is. -/
theorem greedy_joined {joined : Nat → Nat → Bool} {toCtx : Nat → Bool} {key : Nat → List Nat} {T : List Nat}
    (hgood : ∀ P R : List Nat, (P ++ R).Perm T → R ≠ [] → ∃ u ∈ R, (toCtx u || P.any (joined u)) = true) :
    ∀ (n : Nat) (placed rest : List Nat), rest.length ≤ n → (placed ++ rest).Perm T →
      ∀ k (hk : k < (greedy joined toCtx key n placed rest).length), placed.length ≤ k →
        (toCtx (greedy joined toCtx key n placed rest)[k] ||
          ((greedy joined toCtx key n placed rest).take k).any (joined (greedy joined toCtx key n placed rest)[k])) = true
  | 0, placed, rest, hl, _, k, hk, hpk => by
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)] at hk
    simp only [greedy, List.append_nil] at hk
    omega
  | _ + 1, placed, [], _, _, k, hk, hpk => by simp only [greedy] at hk; omega
  | n + 1, placed, r :: rs, hl, hp, k, hk, hpk => by
    have hx := pickNext_mem (joined := joined) (toCtx := toCtx) (key := key) (placed := placed) (List.cons_ne_nil r rs)
    have hp' : (placed ++ [pickNext joined toCtx key placed (r :: rs)] ++ (r :: rs).erase (pickNext joined toCtx key placed (r :: rs))).Perm T := by
      rw [List.append_assoc]; exact ((List.perm_cons_erase hx).symm.append_left _).trans hp
    simp only [greedy] at hk ⊢
    rcases Nat.eq_or_lt_of_le hpk with rfl | hlt
    · obtain ⟨t, ht⟩ := greedy_prefix (joined := joined) (toCtx := toCtx) (key := key) n
        (placed ++ [pickNext joined toCtx key placed (r :: rs)]) ((r :: rs).erase (pickNext joined toCtx key placed (r :: rs)))
      simp only [ht, List.append_assoc, List.singleton_append, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero, List.take_left']
      exact pickNext_joined (hgood placed (r :: rs) hp (List.cons_ne_nil r rs))
    · exact greedy_joined hgood n _ _ (by rw [List.length_erase_of_mem hx]; simp at hl ⊢; omega) hp' k hk (by simp; omega)

theorem length_permuteBy {α : Type} {L : List α} : ∀ {o : List Nat}, (∀ i ∈ o, i < L.length) → (permuteBy o L).length = o.length
  | [], _ => rfl
  | i :: o, h => by
    have := length_permuteBy (o := o) fun j hj => h j (.tail _ hj)
    simp only [permuteBy] at this ⊢
    rw [List.filterMap_cons, List.getElem?_eq_getElem (h i (.head _))]
    simp [this]

theorem getElem_permuteBy {α : Type} {L : List α} : ∀ {o : List Nat} (ho : ∀ i ∈ o, i < L.length) {k : Nat}
    (hk : k < (permuteBy o L).length),
    (permuteBy o L)[k] = L[o[k]'(length_permuteBy ho ▸ hk)]'(ho _ (List.getElem_mem _))
  | i :: o, ho, k, hk => by
    have hi := ho i (.head _)
    have ho' : ∀ j ∈ o, j < L.length := fun j hj => ho j (.tail _ hj)
    simp only [permuteBy, List.filterMap_cons, List.getElem?_eq_getElem hi] at hk ⊢
    cases k with
    | zero => simp
    | succ k => simpa [permuteBy] using getElem_permuteBy ho' (k := k) (by simpa [permuteBy] using hk)

/-- A nonempty list of numbers has a least. -/
theorem exists_min {R : List Nat} (h : R ≠ []) : ∃ u ∈ R, ∀ v ∈ R, u ≤ v := by
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (mt List.min?_eq_none_iff.mp h)
  exact ⟨u, List.min?_eq_some_iff.mp hu⟩

/-- **Walkability of a level**: in canonical order, each match of a level
whose matches each have a path condition has one: the match placed is joined
to one placed before it or to the context, and that path condition is written
on its later end. -/
theorem levelStep_rooted {ms L : List Match} {S ctx : List Name} (hs : ScopedMatches S ms)
    (hw : WellNamedMatches S ms) (hr : ∀ m ∈ ms, ∃ c ∈ m.conditions, c.isPath = true)
    (hS : ∀ x ∈ S, x ∈ ctx) (hctx : ∀ x ∈ names ms, x ∉ ctx) (hlen : L.length = ms.length)
    (hL : ∀ i (h : i < ms.length), L[i].unknown = ms[i].unknown ∧
      ∀ pc, Condition.path pc ∈ L[i].conditions ↔ Condition.path pc ∈ ms[i].conditions)
    (rank : Name → Nat) : ∀ m ∈ levelStep rank ctx ms L, ∃ c ∈ m.conditions, c.isPath = true := by
  have hnd : (names ms).Nodup := hw.nodup
  have hname : ∀ i (h : i < ms.length), (ms.map (·.unknown.name)).getD i "" = ms[i].unknown.name := fun i h => by
    simp [h]
  -- An edge of the level, by the positions of its ends.
  have hedge : ∀ i (hi : i < ms.length) pc, (ms[i].unknown.name, pc) ∈ unitEdges ms → Condition.path pc ∈ ms[i].conditions :=
    fun i hi pc he => by
      obtain ⟨m, hm, e, hc⟩ := mem_unitEdges.mp he
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      exact names_getElem_inj hnd hj hi e ▸ hc
  have hsi := allAt_iff.mp (scopedMatches_allAt.mp hs)
  -- Whatever is placed, a match left is joined to it or to the context: the first left, as written.
  have ho : ∀ k (hk : k < (levelOrder rank ctx ms).length),
      ((unitEdges ms).any (fun (a, pc) => a == (ms.map (·.unknown.name)).getD (levelOrder rank ctx ms)[k] "" &&
          ctx.contains pc.labelRight) ||
        ((levelOrder rank ctx ms).take k).any fun j => joins (unitEdges ms)
          ((ms.map (·.unknown.name)).getD (levelOrder rank ctx ms)[k] "") ((ms.map (·.unknown.name)).getD j "")) = true := by
    unfold levelOrder
    dsimp only
    intro k hk
    refine greedy_joined (T := List.range ms.length) (fun P R hp hR => ?_) ms.length [] (List.range ms.length)
      (by simp) (by simp) k hk (Nat.zero_le _)
    obtain ⟨u, hu, hmin⟩ := exists_min hR
    have hun : u < ms.length := List.mem_range.mp (hp.mem_iff.mp (List.mem_append_right _ hu))
    obtain ⟨c, hc, hpc⟩ := hr _ (List.getElem_mem hun)
    cases c with
    | existential => simp [Condition.isPath] at hpc
    | path pc =>
      have he : (ms[u].unknown.name, pc) ∈ unitEdges ms := mem_unitEdges.mpr ⟨_, List.getElem_mem hun, rfl, hc⟩
      refine ⟨u, hu, ?_⟩
      rcases mem_outer.mp ((scopedConditions_iff _).mp (hsi u hun) _ hc) with h | ⟨k, hk, hku, e⟩
      · simp only [Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨_, he, by simp [List.getElem?_eq_getElem hun, hS _ h]⟩
      · have hkP : k ∈ P := by
          rcases List.mem_append.mp (hp.mem_iff.mpr (List.mem_range.mpr hk)) with h | h
          · exact h
          · exact absurd (hmin k h) (by omega)
        simp only [Bool.or_eq_true, List.any_eq_true]
        refine .inr ⟨k, hkP, List.any_eq_true.mpr ⟨_, he, ?_⟩⟩
        simp [List.getElem?_eq_getElem hun, List.getElem?_eq_getElem hk, e]
  -- The order, and the level in it.
  have hop := levelOrder_perm rank ctx ms
  have hoL : ∀ i ∈ levelOrder rank ctx ms, i < L.length := fun i hi => hlen ▸ List.mem_range.mp (hop.mem_iff.mp hi)
  have hQ := permuteBy_perm (L := L) (hlen ▸ hop)
  have hndQ : (names (permuteBy (levelOrder rank ctx ms) L)).Nodup := by
    refine (hQ.map _).nodup_iff.mpr ?_
    have : names L = names ms := List.ext_getElem (by simp [names, hlen]) fun i h1 h2 => by
      simp [names, (hL i (by simpa [names] using h2)).1]
    change (names L).Nodup
    rw [this]; exact hnd
  have hget : ∀ k (hk : k < (permuteBy (levelOrder rank ctx ms) L).length),
      ∃ hk' : k < (levelOrder rank ctx ms).length, ∃ ho' : (levelOrder rank ctx ms)[k] < ms.length,
        (permuteBy (levelOrder rank ctx ms) L)[k].unknown = ms[(levelOrder rank ctx ms)[k]].unknown ∧
        ∀ pc, Condition.path pc ∈ (permuteBy (levelOrder rank ctx ms) L)[k].conditions ↔
          Condition.path pc ∈ ms[(levelOrder rank ctx ms)[k]].conditions := fun k hk => by
    have hk' : k < (levelOrder rank ctx ms).length := length_permuteBy hoL ▸ hk
    have ho' := hlen ▸ hoL _ (List.getElem_mem hk')
    exact ⟨hk', ho', by rw [getElem_permuteBy hoL]; exact hL _ ho'⟩
  intro m hm
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
  have hkQ : k < (permuteBy (levelOrder rank ctx ms) L).length := by
    simpa [levelStep, length_arrange] using hk
  -- A path condition homed on the `k`th match.
  suffices ∃ pc, pc ∈ homed (permuteBy (levelOrder rank ctx ms) L) k by
    obtain ⟨pc, hpc⟩ := this
    exact ⟨.path pc, (mem_arrange hk).mpr (.inl ⟨pc, hpc, rfl⟩), rfl⟩
  obtain ⟨hk', ho', hu, hpk⟩ := hget k hkQ
  -- `Q`'s names are the level's at the order's positions.
  have hQname : ∀ j (hj : j < (permuteBy (levelOrder rank ctx ms) L).length),
      ∃ hj' : j < (levelOrder rank ctx ms).length, ∃ hoj : (levelOrder rank ctx ms)[j] < ms.length,
        (permuteBy (levelOrder rank ctx ms) L)[j].unknown.name = ms[(levelOrder rank ctx ms)[j]].unknown.name :=
    fun j hj => by obtain ⟨a, b, c, -⟩ := hget j hj; exact ⟨a, b, by rw [c]⟩
  rcases Bool.or_eq_true_iff.mp (ho k hk') with h | h
  · obtain ⟨⟨a, pc⟩, he, hpe⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, hname _ ho'] at hpe
    obtain ⟨rfl, hctxpc⟩ := hpe
    have hc := (hpk pc).mpr (hedge _ ho' pc he)
    rcases homed_complete hndQ hkQ hc with ⟨ib, hib, e, -, -⟩ | ⟨hmem, -⟩
    · obtain ⟨_, hoib, e'⟩ := hQname ib hib
      exact absurd hctxpc (e ▸ e' ▸ hctx _ (List.mem_map_of_mem (List.getElem_mem hoib)))
    · exact ⟨pc, hmem⟩
  · obtain ⟨p, hp, hj⟩ := List.any_eq_true.mp h
    obtain ⟨j, hjk, rfl⟩ := List.mem_take_iff_getElem.mp hp
    have hjk' : j < k := by omega
    have hjQ : j < (permuteBy (levelOrder rank ctx ms) L).length := by omega
    obtain ⟨_, hoj, -, hpj⟩ := hget j hjQ
    obtain ⟨⟨a, pc⟩, he, hpe⟩ := List.any_eq_true.mp hj
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hname _ ho', hname _ hoj] at hpe
    have hQk := (hQname k hkQ).2.2
    have hQj := (hQname j hjQ).2.2
    rcases hpe with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · have hc := (hpk pc).mpr (hedge _ ho' pc he)
      rcases homed_complete hndQ hkQ hc with ⟨ib, hib, e', hlt, -⟩ | ⟨hmem, -⟩
      · obtain ⟨_, hoib, e''⟩ := hQname ib hib
        have := names_getElem_inj hnd hoib hoj (e''.symm.trans (e'.trans e))
        have := (List.Nodup.getElem_inj ((levelOrder_perm rank ctx ms).nodup_iff.mpr List.nodup_range)).mp this
        omega
      · exact ⟨pc, hmem⟩
    · have hc := (hpj pc).mpr (hedge _ hoj pc he)
      rcases homed_complete hndQ hjQ hc with ⟨ib, hib, e', -, hmem⟩ | ⟨-, hle⟩
      · obtain ⟨_, hoib, e''⟩ := hQname ib hib
        have := names_getElem_inj hnd hoib ho' (e''.symm.trans (e'.trans e))
        have := (List.Nodup.getElem_inj ((levelOrder_perm rank ctx ms).nodup_iff.mpr List.nodup_range)).mp this
        subst this
        exact ⟨_, hmem⟩
      · have := hle k hkQ (hQk.trans e.symm)
        omega

/-! ## Every level walkable -/

theorem mem_canonConds_path (rank : Name → Nat) (ctx : List Name) (pc : PathCondition) :
    ∀ cs : List Condition, Condition.path pc ∈ canonConds rank ctx cs ↔ Condition.path pc ∈ cs
  | [] => by simp [canonConds]
  | .path _ :: cs => by simp [canonConds, mem_canonConds_path rank ctx pc cs]
  | .existential _ _ :: cs => by simp [canonConds, mem_canonConds_path rank ctx pc cs]

theorem canonIn_paths (rank : Name → Nat) (ctx : List Name) : ∀ ms : List Match,
    (canonIn rank ctx ms).length = ms.length ∧ ∀ i (h : i < ms.length) (h' : i < (canonIn rank ctx ms).length),
      (canonIn rank ctx ms)[i].unknown = ms[i].unknown ∧
      ∀ pc, Condition.path pc ∈ (canonIn rank ctx ms)[i].conditions ↔ Condition.path pc ∈ ms[i].conditions
  | [] => by simp [canonIn]
  | .mk u cs :: rest => by
    obtain ⟨h1, h2⟩ := canonIn_paths rank ctx rest
    refine ⟨by simp [canonIn, h1], fun i h h' => ?_⟩
    cases i with
    | zero => simp [canonIn, mem_canonConds_path]
    | succ i => simpa [canonIn] using h2 i (by simpa using h) (by simpa [canonIn] using h')

theorem rootedConditions_existentials : ∀ cs : List Condition,
    RootedConditions cs ↔ ∀ e b, Condition.existential e b ∈ cs → RootedMatches b
  | [] => by simp [RootedConditions]
  | .path _ :: cs => by simp [RootedConditions, rootedConditions_existentials cs]
  | .existential _ _ :: cs => by
    simp only [RootedConditions, rootedConditions_existentials cs, List.mem_cons, Condition.existential.injEq]
    constructor
    · rintro ⟨h1, h2⟩ e b (⟨rfl, rfl⟩ | h)
      · exact h1
      · exact h2 e b h
    · intro h; exact ⟨h _ _ (.inl ⟨rfl, rfl⟩), fun e b hb => h e b (.inr hb)⟩

theorem rootedMatches_iff : ∀ ms : List Match,
    RootedMatches ms ↔ ∀ m ∈ ms, (∃ c ∈ m.conditions, c.isPath = true) ∧ RootedConditions m.conditions
  | [] => by simp [RootedMatches]
  | .mk _ _ :: ms => by simp [RootedMatches, rootedMatches_iff ms, and_assoc]

theorem declaredMatches_eq_flatMap' : ∀ ms : List Match,
    declaredMatches ms = ms.flatMap fun m => m.unknown.name :: declaredConditions m.conditions
  | [] => by simp [declaredMatches]
  | .mk _ _ :: ms => by simp [declaredMatches, declaredMatches_eq_flatMap' ms]

theorem orderedNames_perm (rank : Name → Nat) (ctx : List Name) (ms : List Match) :
    (orderedNames rank ctx ms).Perm (names ms) :=
  (permuteBy_perm (levelOrder_perm rank ctx ms)).map _

/-- What a match's conditions declare is no label of its level. -/
theorem declaredConditions_not_names {ms : List Match} (hd : (declaredMatches ms).Nodup) {m : Match} (hm : m ∈ ms)
    {x : Name} (hx : x ∈ declaredConditions m.conditions) : x ∉ names ms := fun hn => by
  have hnd := (declaredMatches_perm ms).nodup_iff.mp hd
  refine (List.nodup_append.mp hnd).2.2 x hn x ?_ rfl
  rw [declaredConditions_eq_flatMap] at hx
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr ⟨c, List.mem_flatMap.mpr ⟨m, hm, hc⟩, hx⟩

/-- What a level's matches' conditions declare is not in the context of
those conditions: the level's context and its own names. -/
theorem inner_ctx {rank : Name → Nat} {ctx : List Name} {ms : List Match} (hdm : (declaredMatches ms).Nodup)
    (hctxms : ∀ x ∈ declaredMatches ms, x ∉ ctx) :
    ∀ m ∈ ms, ∀ x ∈ declaredConditions m.conditions, x ∉ ctx ++ orderedNames rank ctx ms := fun m hm x hx h => by
  rcases List.mem_append.mp h with h | h
  · exact hctxms x (by rw [declaredMatches_eq_flatMap']; exact List.mem_flatMap.mpr ⟨m, hm, .tail _ hx⟩) h
  · exact declaredConditions_not_names hdm hm hx ((orderedNames_perm rank ctx ms).mem_iff.mp h)

/-- A level in canonical order is walkable once the levels inside it are. -/
theorem canonLevel_rooted_of {rank : Name → Nat} {ctx : List Name} {ms : List Match} {A : List Name}
    (h1 : ScopedMatches A ms) (h3 : WellNamedMatches A ms)
    (hA : ∀ x ∈ A, x ∈ ctx) (hctxms : ∀ x ∈ declaredMatches ms, x ∉ ctx) (hr1 : RootedMatches ms)
    (hin : RootedMatches (canonIn rank (ctx ++ orderedNames rank ctx ms) ms)) :
    RootedMatches (canonLevel rank ctx ms) := by
  obtain ⟨p1, p2⟩ := canonIn_paths rank (ctx ++ orderedNames rank ctx ms) ms
  have hpath := levelStep_rooted (L := canonIn rank (ctx ++ orderedNames rank ctx ms) ms) h1 h3
    (fun m hm => ((rootedMatches_iff ms).mp hr1 m hm).1) hA
    (fun x hx => hctxms x ((names_sublist ms).subset hx)) p1 (fun i h => p2 i h (p1 ▸ h)) rank
  refine (rootedMatches_iff _).mpr fun m hm => ⟨hpath m hm, (rootedConditions_existentials _).mpr fun e' b hb => ?_⟩
  -- An existential condition of the level, moved from a match of the level inside.
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
  rcases (mem_arrange hk).mp hb with ⟨_, -, h⟩ | ⟨hmem, -⟩
  · cases h
  · obtain ⟨m', hm', hc'⟩ := List.mem_flatMap.mp hmem
    have hm'' := (permuteBy_perm (p1 ▸ levelOrder_perm rank ctx ms)).mem_iff.mp hm'
    exact (rootedConditions_existentials _).mp ((rootedMatches_iff _).mp hin m' hm'').2 e' b (List.mem_filter.mp hc').1

mutual
  /-- **Every level inside a level, put in canonical order, is walkable**:
  each of its matches has a path condition, if each had one. `ctx` is the
  context of the level's conditions: it holds their scope, and nothing they
  declare. -/
  theorem canonIn_rooted (rank : Name → Nat) : ∀ (ctx : List Name) (ms : List Match) (A : List Name),
      ScopedMatches A ms → WellNamedMatches A ms → (declaredMatches ms).Nodup →
      (∀ x ∈ A, x ∈ ctx) → (∀ x ∈ names ms, x ∈ ctx) →
      (∀ m ∈ ms, ∀ x ∈ declaredConditions m.conditions, x ∉ ctx) →
      RootedMatches ms → RootedMatches (canonIn rank ctx ms)
    | _, [], _, _, _, _, _, _, _, _ => by rw [canonIn]; trivial
    | ctx, .mk u cs :: rest, A, ⟨hs1, hs2⟩, ⟨_, _, hw2, hw3⟩, hd, hA, hn, hc, hr => by
      simp only [RootedMatches] at hr
      obtain ⟨hr0, hr1, hr2⟩ := hr
      rw [canonIn]
      simp only [RootedMatches]
      rw [declaredMatches, List.nodup_cons] at hd
      obtain ⟨hdc, hdr, -⟩ := List.nodup_append.mp hd.2
      have hu : u.name ∈ ctx := hn _ (by simp [names])
      refine ⟨?_, canonConds_rooted rank ctx cs u.name A hs1 hw2 hdc (fun x hx => ?_) (hc _ (.head _)) hr1,
        canonIn_rooted rank ctx rest (u.name :: A) hs2 hw3 hdr (fun x hx => ?_) (fun x hx => hn x (by simp [names] at hx ⊢; exact .inr hx))
          (fun m hm => hc m (.tail _ hm)) hr2⟩
      · obtain ⟨c, hc, hp⟩ := hr0
        cases c with
        | path pc => exact ⟨.path pc, (mem_canonConds_path rank ctx pc cs).mpr hc, rfl⟩
        | existential => simp [Condition.isPath] at hp
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hu
        · exact hA x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hu
        · exact hA x hx

  theorem canonConds_rooted (rank : Name → Nat) : ∀ (ctx : List Name) (cs : List Condition) (u : Name) (A : List Name),
      ScopedConditions (u :: A) A cs → WellNamedConditions (u :: A) cs → (declaredConditions cs).Nodup →
      (∀ x ∈ u :: A, x ∈ ctx) → (∀ x ∈ declaredConditions cs, x ∉ ctx) →
      RootedConditions cs → RootedConditions (canonConds rank ctx cs)
    | _, [], _, _, _, _, _, _, _, _ => by rw [canonConds]; trivial
    | ctx, .path pc :: cs, u, A, ⟨_, h2⟩, ⟨_, h3⟩, hd, hA, hc, hr => by
      rw [canonConds]
      simp only [RootedConditions]
      exact canonConds_rooted rank ctx cs u A h2 h3 (by simpa [declaredConditions] using hd) hA
        (by simpa [declaredConditions] using hc) (by simpa [RootedConditions] using hr)
    | ctx, .existential e ms :: cs, u, A, ⟨h1, h2⟩, ⟨h3, h4⟩, hd, hA, hc, hr => by
      simp only [RootedConditions] at hr
      obtain ⟨hr1, hr2⟩ := hr
      rw [declaredConditions] at hd hc
      obtain ⟨hdm, hdc, -⟩ := List.nodup_append.mp hd
      rw [canonConds]
      simp only [RootedConditions]
      refine ⟨?_, canonConds_rooted rank ctx cs u A h2 h4 hdc hA (fun x hx => hc x (List.mem_append_right _ hx)) hr2⟩
      have hctxms : ∀ x ∈ declaredMatches ms, x ∉ ctx := fun x hx => hc x (List.mem_append_left _ hx)
      exact canonLevel_rooted_of h1 h3 hA hctxms hr1 (canonIn_rooted rank (ctx ++ orderedNames rank ctx ms) ms (u :: A)
        h1 h3 hdm (fun x hx => List.mem_append_left _ (hA x hx))
        (fun _ hx => List.mem_append_right _ ((orderedNames_perm rank ctx ms).mem_iff.mpr hx))
        (inner_ctx hdm hctxms) hr1)
end

/-- **Walkability** (jinaga-spec#156): a level in canonical order, at every
depth, has a path condition on each match, if it had, when its context holds
its scope and nothing it declares. -/
theorem canonLevel_rooted {ms : List Match} {A : List Name} (hs : ScopedMatches A ms) (hw : WellNamedMatches A ms)
    (hd : (declaredMatches ms).Nodup) (hr : RootedMatches ms) (rank : Name → Nat) {ctx : List Name}
    (hA : ∀ x ∈ A, x ∈ ctx) (hctx : ∀ x ∈ declaredMatches ms, x ∉ ctx) : RootedMatches (canonLevel rank ctx ms) :=
  canonLevel_rooted_of hs hw hA hctx hr (canonIn_rooted rank _ ms A hs hw hd
    (fun x hx => List.mem_append_left _ (hA x hx))
    (fun _ hx => List.mem_append_right _ ((orderedNames_perm rank ctx ms).mem_iff.mpr hx)) (inner_ctx hd hctx) hr)


/-! ## Every descendant in canonical order -/

theorem map_permuteBy {α β : Type} (f : α → β) (o : List Nat) (L : List α) :
    (permuteBy o L).map f = permuteBy o (L.map f) := by
  induction o with
  | nil => rfl
  | cons i o ih => cases h : L[i]? <;> simp_all [permuteBy]

theorem names_canonLevel (rank : Name → Nat) (ctx : List Name) (ms : List Match) :
    names (canonLevel rank ctx ms) = orderedNames rank ctx ms := by
  generalize hc : ctx ++ orderedNames rank ctx ms = c
  obtain ⟨h1, h2⟩ := canonIn_paths rank c ms
  have hu : names (canonIn rank c ms) = names ms :=
    List.ext_getElem (by simp [names, h1]) fun i ha hb => by
      simp [names, (h2 i (by simpa [names] using hb) (by simpa [names] using ha)).1]
  rw [canonLevel, levelStep, hc, names_arrange, names, map_permuteBy, ← names, hu, orderedNames, map_permuteBy, names]

/-- The match list of a descendant in canonical order: each level of the
descendant's, in canonical order in the context of those before it. -/
inductive Chain (rank : Name → Nat) : List Name → List Match → List Match → Prop
  | nil (ctx : List Name) : Chain rank ctx [] []
  | cons {ctx : List Name} (ms : List Match) {a b : List Match} :
      Chain rank (ctx ++ orderedNames rank ctx ms) a b → Chain rank ctx (ms ++ a) (canonLevel rank ctx ms ++ b)

theorem paths_canon (rank : Name → Nat) : ∀ (p : Projection) (ctx : List Name) {y : List Match × Projection},
    y ∈ (canonProjection rank ctx p).paths → ∃ x ∈ p.paths, Chain rank ctx x.1 y.1 ∧ y.2.labels = x.2.labels
  | p, ctx, y, hy => by
    rcases mem_paths.mp hy with rfl | ⟨c, hc, z, hz, rfl⟩
    · exact ⟨([], p), mem_paths.mpr (.inl rfl), .nil ctx, labels_canon ..⟩
    · rw [children_canon] at hc
      obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
      have : sizeOf c.2 < sizeOf p := Projection.sizeOf_children hc'
      obtain ⟨x, hx, hch, hl⟩ := paths_canon rank c.2 _ hz
      exact ⟨(c.1 ++ x.1, x.2), mem_paths.mpr (.inr ⟨c, hc', x, hx, rfl⟩), .cons c.1 hch, hl⟩
termination_by p => sizeOf p

/-- What a descendant's matches must be for the feed theorems. -/
def Fit (A : List Name) (ms : List Match) : Prop :=
  ScopedMatches A ms ∧ WellNamedMatches A ms ∧ (declaredMatches ms).Nodup

theorem chain_fit {rank : Name → Nat} : ∀ {ctx : List Name} {a b : List Match}, Chain rank ctx a b →
    ∀ {A : List Name}, Fit A a → (∀ x ∈ A, x ∈ ctx) → (∀ x ∈ declaredMatches a, x ∉ ctx) →
      Fit A b ∧ (RootedMatches a → RootedMatches b) ∧ (names b).Perm (names a) ∧
        (declaredMatches b).Perm (declaredMatches a)
  | _, _, _, .nil _, _, h, _, _ => ⟨h, id, .refl _, .refl _⟩
  | ctx, _, _, .cons ms (a := a) (b := b) hc, A, ⟨hs, hw, hd⟩, hA, hctx => by
    rw [scopedMatches_append] at hs
    rw [wellNamedMatches_append] at hw
    rw [declared_append] at hd hctx
    have hdm := hd.sublist (List.sublist_append_left _ _)
    obtain ⟨s1, w1, p1, -⟩ := canonLevel_spec (G := []) hs.1 hw.1 hdm rank ctx
    have r1 := fun hr => canonLevel_rooted hs.1 hw.1 hdm hr rank hA fun x hx => hctx x (List.mem_append_left _ hx)
    have hon : ∀ {x}, x ∈ orderedNames rank ctx ms ↔ x ∈ names ms := (orderedNames_perm rank ctx ms).mem_iff
    obtain ⟨⟨s2, w2, -⟩, r2, n2, p2⟩ := chain_fit hc ⟨hs.2, hw.2, hd.sublist (List.sublist_append_right _ _)⟩
      (fun x hx => by
        rcases mem_scopeAfter.mp hx with h | h
        · exact List.mem_append_right _ (hon.mpr h)
        · exact List.mem_append_left _ (hA x h))
      (fun x hx h => by
        rcases List.mem_append.mp h with h | h
        · exact hctx x (List.mem_append_right _ hx) h
        · exact (List.nodup_append.mp hd).2.2 _ (names_sub_declared (hon.mp h)) _ hx rfl)
    have hn : (names (canonLevel rank ctx ms)).Perm (names ms) := names_canonLevel rank ctx ms ▸ orderedNames_perm rank ctx ms
    have hsc : ∀ {x}, x ∈ scopeAfter A (canonLevel rank ctx ms) ↔ x ∈ scopeAfter A ms := by
      intro x; simp only [mem_scopeAfter]; exact or_congr_left hn.mem_iff
    have hdp : (declaredMatches (canonLevel rank ctx ms ++ b)).Perm (declaredMatches (ms ++ a)) := by
      rw [declared_append, declared_append]; exact p1.append p2
    refine ⟨⟨scopedMatches_append.mpr ⟨s1, scopedMatches_mono b _ _ (fun x hx => hsc.mpr hx) s2⟩,
      wellNamedMatches_append.mpr ⟨w1, wellNamedMatches_antitone b _ _ (fun x hx => hsc.mp hx) w2⟩,
      hdp.nodup_iff.mpr (by rw [declared_append]; exact hd)⟩,
      fun hr => rootedMatches_append.mpr ⟨r1 (rootedMatches_append.mp hr).1, r2 (rootedMatches_append.mp hr).2⟩, ?_, hdp⟩
    rw [names_append, names_append]; exact hn.append n2

/-- Every descendant of the canonical order is well formed, declares each
label once and is walkable, when every descendant of the specification is. -/
theorem canonOrder_descendants {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d ∧ DistinctLabels d) :
    ∀ d' ∈ s.canonOrder.descendants, WellFormed d' ∧ DistinctLabels d' ∧
      ∃ d ∈ s.descendants, RootedMatches d.matchList → RootedMatches d'.matchList := by
  intro d' hd'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd'
  obtain ⟨x, hx, hc, hl⟩ := paths_canon _ s.projection _ hy
  have hdx := mem_descendants hx
  obtain ⟨hwf, hdl⟩ := h _ hdx
  obtain ⟨⟨s1, w1, d1⟩, r1, n1, -⟩ := chain_fit (.cons s.matchList hc) ⟨hwf.inScope, hwf.wellNamed, hdl⟩ (fun _ h => h)
    (wellNamed_declared _ _ hwf.wellNamed)
  refine ⟨⟨hwf.givensOrdinary, s1, w1, fun l hl' => ?_⟩, d1, _, hdx, r1⟩
  rcases hwf.projected l (hl ▸ hl') with h | h
  · exact .inl h
  · exact .inr (n1.mem_iff.mpr h)


/-! ## The feed theorems of `canonFeeds`

Each feed theorem of `buildFeeds`, for the specification in canonical order
(`Specification.inCanonOrder`): renamed apart, ordered, collapsed and ordered
again. Each step keeps every descendant well formed, declaring each label
once and walkable (`canonOrder_descendants`,
`Specification.collapse_wellFormed`, `Specification.collapse_distinct`,
`Specification.collapse_rooted`), and reads what the specification reads
(`canonOrder_reads`, `Specification.collapse_readsOf`). -/

section Feeds
variable {g : Graph} {B : List Fact}

/-- Every descendant of a specification well formed and declaring each label
once, in canonical order and collapsed, is too. -/
theorem canonOrder_collapse {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d ∧ DistinctLabels d) :
    ∀ d ∈ s.canonOrder.collapse.descendants, WellFormed d ∧ DistinctLabels d := fun d hd =>
  ⟨Specification.collapse_wellFormed (fun d hd => (canonOrder_descendants h d hd).1) d hd,
    Specification.collapse_distinct (fun d hd => (canonOrder_descendants h d hd).2.1) d hd⟩

theorem inCanonOrder_descendants {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d) :
    ∀ d ∈ s.inCanonOrder.descendants, WellFormed d ∧ DistinctLabels d := fun d hd =>
  have h := canonOrder_descendants (canonOrder_collapse (withDistinctLabels_ready hwf)) d hd
  ⟨h.1, h.2.1⟩

theorem canonFeeds_nodup {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d) :
    ∀ f ∈ canonFeeds s, (names f.matchList).Nodup :=
  buildFeeds_nodup (fun d hd => (inCanonOrder_descendants hwf d hd).1) (fun d hd => (inCanonOrder_descendants hwf d hd).2)

/-- **Deferral**, in canonical order: an excluding feed is withheld until the
negative conditions of the matches its labels follow pass. -/
theorem canonFeeds_defer {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d) (G : Graph) (env : Env) :
    ∀ f ∈ canonFeeds s, ∃ d ∈ s.inCanonOrder.descendants,
      (∀ x ∈ names f.matchList, x ∈ declaredMatches d.matchList) ∧
      ∀ a m b, d.matchList = a ++ m :: b → (∃ y ∈ names (flatten b), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns :=
  feeds_defer (fun d hd => (inCanonOrder_descendants hwf d hd).1) (fun d hd => (inCanonOrder_descendants hwf d hd).2) G env

/-- In canonical order, a specification walkable at every depth still is. -/
theorem canonOrder_rooted {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d ∧ DistinctLabels d)
    (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) :
    ∀ d ∈ s.canonOrder.descendants, RootedMatches d.matchList := fun d hd => by
  obtain ⟨d₀, hd₀, h⟩ := (canonOrder_descendants h d hd).2.2
  exact h (hr d₀ hd₀)

theorem inCanonOrder_rooted {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) :
    ∀ d ∈ s.inCanonOrder.descendants, RootedMatches d.matchList :=
  have h := withDistinctLabels_ready hwf
  canonOrder_rooted (canonOrder_collapse h)
    (Specification.collapse_rooted (canonOrder_rooted h (withDistinctLabels_rooted hr)))

/-- The specification in canonical order reads what it reads. -/
theorem inCanonOrder_reads {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d) (G : Graph)
    (env : Env) (r : Result) : s.inCanonOrder.Reads G env r ↔ s.Reads G env r := by
  have h := withDistinctLabels_ready hwf
  have hc := fun d hd => canonOrder_descendants h d hd
  rw [Specification.inCanonOrder, canonOrder_reads (canonOrder_collapse h), reads_iff_readsOf,
    Specification.collapse_readsOf (fun d hd => (hc d hd).1) (fun d hd => (hc d hd).2.1), ← reads_iff_readsOf,
    canonOrder_reads h, reads_iff_readsOf, withDistinctLabels_readsOf hwf, ← reads_iff_readsOf]

/-- **Cover**: when every descendant is well formed and walkable, a replica
whose facts `B` are fresh and settled, with the givens, that holds every
fact `canonFeeds` delivers outside `B`, reads what it would read with `B`. -/
theorem canonFeeds_cover {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) (hf : Fresh g B) {env : Env} (henv : Settled B env)
    (hgiv : ∀ l ∈ s.given, g.has env l = true)
    (hdel : ∀ id ∈ deliver (canonFeeds s) (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r := fun r => by
  rw [← inCanonOrder_reads hwf, ← inCanonOrder_reads hwf]
  exact feeds_cover (fun d hd => (inCanonOrder_descendants hwf d hd).1) (fun d hd => (inCanonOrder_descendants hwf d hd).2)
    (inCanonOrder_rooted hwf hr) hf henv hgiv hdel r

/-- **Convergence**: under the same hypotheses as cover, a replica caught up
on every feed of `canonFeeds`, holding nothing of `B`, reads what it would
read with `B`. -/
theorem canonFeed_converges {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) (hf : Fresh g B) {env : Env} (henv : Settled B env)
    (hgiv : ∀ l ∈ s.given, g.has env l = true)
    (bookmark : Specification → List Nat) (D : List FactId)
    (hcaught : ∀ f ∈ canonFeeds s, Caught (f.tuples (g ++ B) env) (bookmark f) D)
    (hsync : ∀ f ∈ canonFeeds s, IsPage (f.tuples (g ++ B) env) [] (bookmark f))
    (hheld : ∀ id ∈ D, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r := fun r => by
  rw [← inCanonOrder_reads hwf, ← inCanonOrder_reads hwf]
  exact feed_converges (fun d hd => (inCanonOrder_descendants hwf d hd).1) (fun d hd => (inCanonOrder_descendants hwf d hd).2)
    (inCanonOrder_rooted hwf hr) hf henv hgiv bookmark D hcaught hsync hheld r

end Feeds

end JinagaSpec
