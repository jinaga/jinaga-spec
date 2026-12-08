import JinagaSpec.Proofs.ContextChain
import JinagaSpec.Proofs.ChainFeeds

/-!
# The feeds of a context chain (jinaga-spec#165, T4)

Of a context chain apart (`Specification.Apart`, `Specification.ContextChain`):

* `canonBy_contextChain`: in canonical order, whatever the labelling, it is
  its path conditions sorted (`Specification.sortPaths`): each level's order
  is as written (`levelOrder_ctx`), each path condition stays on the match it
  is written on (`homed_backward`), sorted, and each existential condition is
  hosted where it is written (`CtxTail.hostOf`).
* `contextChain_canonFeeds`: so its feeds in canonical order are the feeds of
  its path conditions sorted, cut as written, the same list.
* `contextChain_bridged`: no feed is a product.
* `contextChain_tier`, `contextChain_tier_renamed`: both, from the Bool checks.
-/
namespace JinagaSpec

/-! ## A context-chain level, by index -/

/-- The `i`th match of a context-chain level: its path conditions told
apart, its existential conditions a tail; the first joins a target and
otherwise a target or an extra join, a later one the match before it and
nothing else. -/
theorem CtxMatches.get {X A ts : List Name} : ∀ {L : List Match}, CtxMatches X A ts L → ∀ i (hi : i < L.length),
    (pathsOf L[i].conditions).Nodup ∧ CtxTail X L[i].unknown.name (L[i].conditions.filter (!·.isPath)) ∧
      (i = 0 → (∃ pc ∈ pathsOf L[i].conditions, pc.labelRight ∈ ts) ∧
        ∀ pc ∈ pathsOf L[i].conditions, pc.labelRight ∈ ts ∨ pc.labelRight ∈ A) ∧
      ∀ j (hj : j + 1 = i), (∃ pc ∈ pathsOf L[i].conditions, pc.labelRight = (L[j]'(by omega)).unknown.name) ∧
        ∀ pc ∈ pathsOf L[i].conditions, pc.labelRight = (L[j]'(by omega)).unknown.name
  | _, .nil, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, .cons hany hall hnd ht _, 0, _ => ⟨hnd, ht, fun _ => ⟨hany, hall⟩, fun _ hj => absurd hj (by omega)⟩
  | _, .cons _ _ _ _ hr, i + 1, hi => by
    obtain ⟨h1, h2, h3, h4⟩ := hr.get i (by simpa using hi)
    refine ⟨by simpa using h1, by simpa using h2, fun h => absurd h (by omega), fun j hj => ?_⟩
    cases j with
    | zero =>
      obtain ⟨⟨pc, hpc, h⟩, hall⟩ := h3 (by omega)
      have e : ∀ q : PathCondition, q.labelRight ∈ [] → False := fun _ h => by simp at h
      exact ⟨⟨pc, by simpa using hpc, by simpa using h⟩, fun q hq => by
        simpa using (hall q (by simpa using hq)).resolve_right (e q)⟩
    | succ j => simpa using h4 j (by omega)

/-- A path condition of a context-chain level is written on its `i`th match;
it joins a target or an extra join if that is the first, else the match
before it. -/
theorem CtxMatches.edge {X A ts : List Name} {L : List Match} (h : CtxMatches X A ts L) {a : Name} {pc : PathCondition}
    (he : (a, pc) ∈ unitEdges L) : ∃ i, ∃ hi : i < L.length, a = L[i].unknown.name ∧ pc ∈ pathsOf L[i].conditions ∧
      (i = 0 → pc.labelRight ∈ ts ∨ pc.labelRight ∈ A) ∧
      ∀ j (hj : j + 1 = i), pc.labelRight = (L[j]'(by omega)).unknown.name := by
  obtain ⟨m, hm, rfl, hc⟩ := mem_unitEdges.1 he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  obtain ⟨-, -, h0, hs⟩ := h.get i hi
  have hp := mem_pathsOf.2 hc
  exact ⟨i, hi, rfl, hp, fun e => (h0 e).2 pc hp, fun j hj => (hs j hj).2 pc hp⟩

/-! ## The order of a context-chain level is as written -/

/-- **A context-chain level's canonical order is as written**, whatever the
labelling: in a context that holds its targets and extra joins and none of
its labels. -/
theorem levelOrder_ctx (rank : Name → Nat) {ctx X A ts : List Name} {L : List Match} (h : CtxMatches X A ts L)
    (hnd : (names L).Nodup) (hts : ∀ t ∈ ts, t ∈ ctx) (hA : ∀ t ∈ A, t ∈ ctx) (hctx : ∀ x ∈ names L, x ∉ ctx) :
    levelOrder rank ctx L = List.range L.length := by
  have hname : ∀ i (hi : i < L.length), (L.map (·.unknown.name)).getD i "" = L[i].unknown.name := fun i hi => by
    simp [hi]
  have hin : ∀ i (hi : i < L.length), L[i].unknown.name ∈ names L := fun i hi =>
    List.mem_map_of_mem (List.getElem_mem hi)
  have hout : ∀ pc : PathCondition, pc.labelRight ∈ ts ∨ pc.labelRight ∈ A → pc.labelRight ∈ ctx :=
    fun pc h => h.elim (hts _) (hA _)
  have hedge : ∀ k (hk : k < L.length) pc, pc ∈ pathsOf L[k].conditions → (L[k].unknown.name, pc) ∈ unitEdges L :=
    fun k hk pc hpc => mem_unitEdges.2 ⟨_, List.getElem_mem hk, rfl, mem_pathsOf.1 hpc⟩
  unfold levelOrder
  dsimp only
  conv => lhs; rw [List.range_eq_range']
  refine greedy_chain (fun u hu => ?_) (fun u j hj hu => ?_) L.length 0 (Nat.zero_add _)
  · simp only [hname u hu, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, Prod.exists]
    constructor
    · rintro ⟨a, pc, he, rfl, hc⟩
      obtain ⟨i, hi, e, -, -, hs⟩ := h.edge he
      obtain rfl := names_getElem_inj hnd hi hu e.symm
      cases i with
      | zero => rfl
      | succ j => exact absurd (hs j rfl ▸ hc) (hctx _ (hin j (by omega)))
    · rintro rfl
      obtain ⟨-, -, h0, -⟩ := h.get 0 hu
      obtain ⟨pc, hpc, ht⟩ := (h0 rfl).1
      exact ⟨_, pc, hedge 0 hu pc hpc, rfl, hts _ ht⟩
  · simp only [hname u hu, hname j (by omega), joins, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, Prod.exists]
    constructor
    · rintro ⟨a, pc, he, ⟨rfl, hr⟩ | ⟨rfl, hr⟩⟩ <;> obtain ⟨i, hi, e, -, h0, hs⟩ := h.edge he
      · obtain rfl := names_getElem_inj hnd hi hu e.symm
        cases i with
        | zero => exact absurd (hr ▸ hout pc (h0 rfl)) (hctx _ (hin j (by omega)))
        | succ k => rw [hs k rfl] at hr; exact congrArg (· + 1) (names_getElem_inj hnd (by omega) (by omega) hr)
      · obtain rfl := names_getElem_inj hnd hi (by omega) e.symm
        cases i with
        | zero => exact absurd (hr ▸ hout pc (h0 rfl)) (hctx _ (hin u hu))
        | succ k => have := names_getElem_inj hnd (by omega) hu ((hs k rfl).symm.trans hr); omega
    · rintro rfl
      obtain ⟨-, -, -, hs⟩ := h.get (j + 1) hu
      obtain ⟨pc, hpc, hr⟩ := (hs j rfl).1
      exact ⟨_, pc, hedge _ hu pc hpc, .inl ⟨rfl, hr⟩⟩

/-! ## A context-chain level's conditions are where `arrange` puts them -/

/-- **With no path condition reaching a later match**, `homed` keeps each
path condition on the match it is written on. -/
theorem homed_backward {L : List Match} (hnd : (names L).Nodup) {i : Nat} (hi : i < L.length)
    (hb : ∀ e ∈ unitEdges L, ∀ ia ib, indexIn e.1 (names L) = some ia → indexIn e.2.labelRight (names L) = some ib →
      ib ≤ ia) :
    homed L i = pathsOf L[i].conditions := by
  rw [← own_paths hnd (List.getElem_mem hi), homed, filterMap_eq_flatMap, filter_map_eq_flatMap]
  refine flatMap_congr fun e he => ?_
  obtain ⟨a, pc⟩ := e
  obtain ⟨m, hm, rfl, -⟩ := mem_unitEdges.1 he
  obtain ⟨ia, hia⟩ := mem_iff_indexIn.1 (List.mem_map_of_mem (f := (·.unknown.name)) hm)
  have hx : (m.unknown.name == L[i].unknown.name) = (ia == i) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun e => Option.some.inj (hia.symm.trans (e ▸ indexIn_names hnd hi)), fun e => by
      subst e; exact Option.some.inj ((getElem?_indexIn hia).symm.trans (getElem?_indexIn (indexIn_names hnd hi)))⟩
  simp only [names] at hb
  simp only [hia, hx]
  cases hb' : indexIn pc.labelRight (L.map (·.unknown.name)) with
  | none => cases h : (ia == i) <;> simp [h]
  | some ib =>
    have := hb _ he ia ib hia hb'
    simp only [show ¬ ia < ib by omega, ite_false]
    cases h : (ia == i) <;> simp [h]

/-- **An existential condition of a context chain is hosted where it is
written**: on the `k`th match, the last it names, the rest it names being the
context. -/
theorem CtxTail.hostOf {X : List Name} {L : List Match} (hd : (declaredMatches L).Nodup) (hX : ∀ x ∈ X, x ∉ names L)
    {k : Nat} (hk : k < L.length) (ht : CtxTail X L[k].unknown.name (L[k].conditions.filter (!·.isPath))) :
    ∀ c ∈ L[k].conditions.filter (!·.isPath), JinagaSpec.hostOf L c = k := by
  have hnd : (names L).Nodup := (names_sublist L).nodup hd
  have hsub : ∀ c ∈ L[k].conditions.filter (!·.isPath), c ∈ L[k].conditions := fun c hc => (List.mem_filter.1 hc).1
  generalize L[k].conditions.filter (!·.isPath) = fl at ht hsub
  cases ht with
  | nil => intro c hc; simp at hc
  | @existential _ _ e n ns hm =>
    intro c hc
    obtain rfl := List.mem_singleton.1 hc
    have hall := ctx_freeLabels (e := e) hm
    refine Nat.le_antisymm (hostOf_le fun k' hk' hc' => ?_) (hostOf_ge hk ?_)
    · rcases List.mem_append.1 (hall _ (List.contains_iff_mem.1 hc')) with hx | hx
      · exact absurd (List.mem_map_of_mem (List.getElem_mem hk')) (hX _ hx)
      · exact Nat.le_of_eq (names_getElem_inj hnd hk' hk (List.mem_singleton.1 hx))
    · -- The first match of the condition joins the host, which it does not declare.
      have hout : L[k].unknown.name ∉ names (n :: ns) := fun hx =>
        declaredConditions_not_names hd (List.getElem_mem hk) (x := L[k].unknown.name)
          (by
            rw [declaredConditions_eq_flatMap]
            exact List.mem_flatMap.2 ⟨_, hsub _ hc, by rw [declared_existential]; exact (names_sublist _).subset hx⟩)
          (List.mem_map_of_mem (List.getElem_mem hk))
      cases hm with
      | cons hany _ _ _ _ =>
        obtain ⟨pc, hpc, hh⟩ := hany
        refine List.contains_iff_mem.2 (mem_freeInMatches.2 ⟨_, List.mem_cons_self .., mem_freeInConditions.2
          (.inl ⟨pc, mem_pathsOf.1 hpc, (List.mem_singleton.1 hh).symm, ?_⟩)⟩)
        simpa [names] using hout

/-! ## The sort, as a map of conditions -/

/-- An existential condition's level sorted (`sortIn`), in the context `C`. -/
def sortCond (C : List Name) : Condition → Condition
  | .path pc => .path pc
  | .existential e ns => .existential e (sortIn (C ++ ns.map (·.unknown.name)) ns)

theorem keeps_sortCond (C : List Name) : KeepsPaths (sortCond C) := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem sortExistentials_eq (C : List Name) :
    ∀ cs, sortExistentials C cs = (cs.filter (!·.isPath)).map (sortCond C)
  | [] => by simp [sortExistentials]
  | .path _ :: cs => by simp [sortExistentials, Condition.isPath, sortExistentials_eq C cs]
  | .existential .. :: cs => by simp [sortExistentials, Condition.isPath, sortCond, sortExistentials_eq C cs]

theorem sortIn_eq (C : List Name) : ∀ ms : List Match,
    sortIn C ms = ms.map fun m => .mk m.unknown (sortedPaths C m.conditions ++ sortExistentials C m.conditions)
  | [] => by simp [sortIn]
  | .mk u cs :: rest => by simp [sortIn, sortIn_eq C rest]

theorem names_sortIn (C : List Name) (ms : List Match) : names (sortIn C ms) = names ms := by
  simp [sortIn_eq, names, Function.comp_def]

theorem pathsOf_sortedPaths (C : List Name) (cs : List Condition) :
    pathsOf (sortedPaths C cs) = (pathsOf cs).mergeSort fun a b => pathSortKey C a ≤ pathSortKey C b := by
  simpa [sortedPaths] using pathsOf_map_path id ((pathsOf cs).mergeSort fun a b => pathSortKey C a ≤ pathSortKey C b)

theorem pathsOf_sortExistentials (C : List Name) (cs : List Condition) : pathsOf (sortExistentials C cs) = [] := by
  rw [sortExistentials_eq]
  exact pathsOf_nil_of fun d hd => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
    rw [(keeps_sortCond C).isPath]; simpa using (List.mem_filter.1 hc).2

/-- **Sorting names what the level names.** -/
theorem freeIn_sortIn (C : List Name) {x : Name} : ∀ (inner : List Name) (ms : List Match),
    x ∈ freeInMatches inner (sortIn C ms) ↔ x ∈ freeInMatches inner ms
  | _, [] => by simp [sortIn]
  | inner, .mk u cs :: rest => by
    simp only [sortIn, freeInMatches, List.mem_append, freeIn_sortIn C inner rest]
    refine or_congr_left ?_
    rw [mem_freeInConditions, mem_freeInConditions]
    refine or_congr (exists_congr fun pc => and_congr_left fun _ => ?_) ⟨?_, ?_⟩
    · rw [List.mem_append, ← mem_pathsOf, ← mem_pathsOf, ← mem_pathsOf, pathsOf_sortedPaths,
        pathsOf_sortExistentials, List.mem_mergeSort]
      simp
    · rintro ⟨e, ns', hc, hx⟩
      rcases List.mem_append.1 hc with hc | hc
      · simp [sortedPaths] at hc
      rw [sortExistentials_eq] at hc
      obtain ⟨c, hc, he⟩ := List.mem_map.1 hc
      match c, hc, he with
      | .existential _ ns, hcf, he =>
        obtain ⟨rfl, rfl⟩ := Condition.existential.inj he
        have hc := (List.mem_filter.1 hcf).1
        refine ⟨_, ns, hc, ?_⟩
        rwa [names_sortIn, freeIn_sortIn _ _ ns] at hx
    · rintro ⟨e, ns, hc, hx⟩
      refine ⟨e, sortIn (C ++ ns.map (·.unknown.name)) ns, List.mem_append_right _ ?_, ?_⟩
      · rw [sortExistentials_eq]
        exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hc, rfl⟩, rfl⟩
      · rwa [names_sortIn, freeIn_sortIn _ _ ns]
termination_by _ ms => sizeOf ms
decreasing_by
  all_goals first
    | simp_wf; omega
    | exact sizeOf_existential (ms := _ :: _) (mem_existentials.2 ⟨_, List.mem_cons_self .., ‹_›, rfl⟩)

theorem freeLabels_sortCond (C : List Name) (c : Condition) (x : Name) :
    (sortCond C c).freeLabels.contains x = c.freeLabels.contains x := by
  cases c with
  | path => rfl
  | existential e ns =>
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    simp only [sortCond, Condition.freeLabels]
    rw [show (sortIn (C ++ ns.map (·.unknown.name)) ns).map (·.unknown.name) = ns.map (·.unknown.name) from
      names_sortIn _ ns, freeIn_sortIn]

theorem hostOf_congr {c c' : Condition} (h : ∀ x, c.freeLabels.contains x = c'.freeLabels.contains x) :
    ∀ L : List Match, JinagaSpec.hostOf L c = JinagaSpec.hostOf L c'
  | [] => rfl
  | _ :: L => by simp only [hostOf, h, hostOf_congr h L]

end JinagaSpec
