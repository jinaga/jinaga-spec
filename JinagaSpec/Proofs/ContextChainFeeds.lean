import JinagaSpec.Proofs.ContextChain
import JinagaSpec.Proofs.BridgedWriting
import JinagaSpec.Proofs.PositivesLast

/-!
# The feeds of a context chain (jinaga-spec#165, T4), and so of every chain

The one canonical-order argument and the one hooked walk of the chain tiers.
A context chain relaxes a chain twice: a level's first match may join its
context as well as its targets (T4), and a match may carry an existential
condition of each polarity (T2's clause 3'). `Proofs/ChainFeeds.lean` takes
the first and second tiers from here: a chain or polar chain is a context
chain (`Specification.ChainBy.contextChain`) whose path conditions, sorted,
are as written, its positive conditions moved last
(`Specification.ChainBy.sortPaths`).

Of a context chain apart (`Specification.Apart`, `Specification.ContextChain`):

* `canonBy_contextChain`: in canonical order, whatever the labelling, it is
  its path conditions sorted and each match's positive condition moved after
  its negative one (`Specification.sortPaths`): each level's order is as
  written (`levelOrder_ctx`), each path condition stays on the match it is
  written on (`homed_backward`), sorted, and each existential condition is
  hosted where it is written (`CtxTail.hostOf`), negative first.
* `Specification.collapse_sortPaths`: sorted, nothing collapses (a positive
  and a negative condition never share a repeat key, `repeatKey_flag`).
* `contextChain_canonFeeds`: so its feeds in canonical order are the feeds of
  it sorted, cut as written, the same list.
* `contextChain_hookedFeeds`, `contextChain_bridged`: every match of a feed
  but the first joins a match before it (`Hangs`), so no feed is a product.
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

/-- `greedy` places `0, 1, …, n - 1` when only `0` is joined to the context
and each unit is joined to an earlier one exactly when it is the next. -/
theorem greedy_chain {J : Nat → Nat → Bool} {T : Nat → Bool} {K : Nat → List Nat} {n : Nat}
    (hT : ∀ u, u < n → (T u = true ↔ u = 0)) (hJ : ∀ u j, j < u → u < n → (J u j = true ↔ u = j + 1)) :
    ∀ m k, k + m = n → greedy J T K m (List.range k) (List.range' k m) = List.range n
  | 0, k, h => by subst h; simp [greedy]
  | m + 1, k, h => by
    have hR : ∀ u ∈ List.range' (k + 1) m, ((List.range k).any (J u) || T u) = false := fun u hu => by
      obtain ⟨hu1, hu2⟩ := List.mem_range'_1.1 hu
      simp only [Bool.or_eq_false_iff, List.any_eq_false, List.mem_range, Bool.not_eq_true]
      exact ⟨fun j hj => Bool.eq_false_iff.2 fun e => by have := (hJ u j (by omega) (by omega)).1 e; omega,
        Bool.eq_false_iff.2 fun e => by have := (hT u (by omega)).1 e; omega⟩
    have hRJ : (List.range' (k + 1) m).filter (fun u => (List.range k).any (J u)) = [] :=
      List.filter_eq_nil_iff.2 fun u hu => by simp_all [Bool.or_eq_false_iff]
    have hp : pickNext J T K (List.range k) (k :: List.range' (k + 1) m) = k := by
      unfold pickNext
      cases k with
      | zero =>
        have hRT : (List.range' 1 m).filter (fun u => T u) = [] :=
          List.filter_eq_nil_iff.2 fun u hu => by simpa using hR u hu
        simp [hRT, (hT 0 (by omega)).2 rfl, minByKey]
      | succ k =>
        have hk : (List.range (k + 1)).any (J (k + 1)) = true :=
          List.any_eq_true.2 ⟨k, List.mem_range.2 (by omega), (hJ (k + 1) k (by omega) (by omega)).2 rfl⟩
        simp only [List.filter_cons, hRJ, hk]
        simp [minByKey]
    rw [List.range'_succ, greedy, hp, List.erase_cons_head, ← List.range_succ]
    exact greedy_chain hT hJ m (k + 1) (by omega)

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

theorem mergeSort_pair {α : Type} (le : α → α → Bool) (a b : α) :
    [a, b].mergeSort le = if le a b then [a, b] else [b, a] := by
  simp [List.mergeSort, List.merge]

/-- Of a level whose unknowns are told apart, what is kept only at `m`'s name
is `m`'s own. -/
theorem flatMap_at {β : Type} (f : Match → List β) : ∀ {L : List Match}, (names L).Nodup → ∀ {m : Match}, m ∈ L →
    L.flatMap (fun m' => if m'.unknown.name = m.unknown.name then f m' else []) = f m
  | [], _, _, h => absurd h List.not_mem_nil
  | m0 :: rest, hnd, m, hm => by
    rw [names, List.map_cons, List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 hm with rfl | hm
    · refine (congrArg _ (List.flatMap_eq_nil_iff.2 fun m' hm' => ?_)).trans (by simp)
      have : m'.unknown.name ≠ m.unknown.name := fun e => hnd.1 (e ▸ List.mem_map_of_mem (f := (·.unknown.name)) hm')
      simp [this]
    · have : m0.unknown.name ≠ m.unknown.name := fun e => hnd.1 (e ▸ List.mem_map_of_mem (f := (·.unknown.name)) hm)
      simp [this, flatMap_at f hnd.2 hm]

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
    cases (ia == i) <;> simp

/-- **An existential condition of a context chain is hosted where it is
written**: on the `k`th match, the last it names, the rest it names being the
context. -/
theorem CtxTail.hostOf {X : List Name} {L : List Match} (hd : (declaredMatches L).Nodup) (hX : ∀ x ∈ X, x ∉ names L)
    {k : Nat} (hk : k < L.length) (ht : CtxTail X L[k].unknown.name (L[k].conditions.filter (!·.isPath))) :
    ∀ c ∈ L[k].conditions.filter (!·.isPath), JinagaSpec.hostOf L c = k := by
  have hnd : (names L).Nodup := (names_sublist L).nodup hd
  intro c hc
  obtain ⟨e, n, ns, rfl, hm⟩ := ht.mem c hc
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
          exact List.mem_flatMap.2 ⟨_, (List.mem_filter.1 hc).1, by
            rw [declared_existential]; exact (names_sublist _).subset hx⟩)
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

theorem isPositive_sortCond (C : List Name) (c : Condition) : (sortCond C c).isPositive = c.isPositive := by
  cases c <;> rfl

theorem positivesLast_perm (cs : List Condition) : (positivesLast cs).Perm cs :=
  List.perm_append_comm.trans (List.filter_append_perm _ _)

theorem positivesLast_map {f : Condition → Condition} (hf : ∀ c, (f c).isPositive = c.isPositive)
    (cs : List Condition) : (positivesLast cs).map f = positivesLast (cs.map f) := by
  simp [positivesLast, List.filter_map, Function.comp_def, hf]

theorem sortExistentials_eq (C : List Name) :
    ∀ cs, sortExistentials C cs = (cs.filter (!·.isPath)).map (sortCond C)
  | [] => by simp [sortExistentials]
  | .path _ :: cs => by simp [sortExistentials, Condition.isPath, sortExistentials_eq C cs]
  | .existential .. :: cs => by simp [sortExistentials, Condition.isPath, sortCond, sortExistentials_eq C cs]

theorem sortIn_eq (C : List Name) : ∀ ms : List Match,
    sortIn C ms = ms.map fun m => .mk m.unknown (sortedPaths C m.conditions ++ positivesLast (sortExistentials C m.conditions))
  | [] => by simp [sortIn]
  | .mk u cs :: rest => by simp [sortIn, sortIn_eq C rest]

theorem names_sortIn (C : List Name) (ms : List Match) : names (sortIn C ms) = names ms := by
  simp [sortIn_eq, names, Function.comp_def]

theorem pathsOf_sortedPaths (C : List Name) (cs : List Condition) :
    pathsOf (sortedPaths C cs) = (pathsOf cs).mergeSort fun a b => pathSortKey C a ≤ pathSortKey C b := by
  simpa [sortedPaths] using pathsOf_map_path id ((pathsOf cs).mergeSort fun a b => pathSortKey C a ≤ pathSortKey C b)

theorem pathsOf_sortExistentials (C : List Name) (cs : List Condition) :
    pathsOf (positivesLast (sortExistentials C cs)) = [] := by
  rw [sortExistentials_eq]
  exact pathsOf_nil_of fun d hd => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ((positivesLast_perm _).mem_iff.1 hd)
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
      rw [(positivesLast_perm _).mem_iff, sortExistentials_eq] at hc
      obtain ⟨c, hc, he⟩ := List.mem_map.1 hc
      match c, hc, he with
      | .existential _ ns, hcf, he =>
        obtain ⟨rfl, rfl⟩ := Condition.existential.inj he
        have hc := (List.mem_filter.1 hcf).1
        refine ⟨_, ns, hc, ?_⟩
        rwa [names_sortIn, freeIn_sortIn _ _ ns] at hx
    · rintro ⟨e, ns, hc, hx⟩
      refine ⟨e, sortIn (C ++ ns.map (·.unknown.name)) ns, List.mem_append_right _ ?_, ?_⟩
      · rw [(positivesLast_perm _).mem_iff, sortExistentials_eq]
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

theorem homed_mapConds {g : Condition → Condition} (hg : KeepsPaths g) (L : List Match) (i : Nat) :
    homed (mapConds g L) i = homed L i := by
  simp only [homed, unitEdges_mapConds hg, names_mapConds]; rfl

/-- **`arrange` sorts a context-chain level's path conditions and keeps the
rest**, its existential conditions' levels sorted already: each path
condition stays on the match it is written on, sorted, and each existential
condition is hosted where it is written. -/
theorem arrange_ctx (rank : Name → Nat) (C : List Name) {X A ts : List Name} {L : List Match}
    (h : CtxMatches X A ts L) (hd : (declaredMatches L).Nodup) (hX : ∀ x ∈ X, x ∉ names L)
    (hout : ∀ t, t ∈ ts ∨ t ∈ A → t ∉ names L) :
    arrange rank C (mapConds (sortCond C) L) = sortIn C L := by
  have hnd : (names L).Nodup := (names_sublist L).nodup hd
  have hg := keeps_sortCond C
  rw [sortIn_eq]
  refine List.ext_getElem (by simp [length_arrange]) fun i h1 h2 => ?_
  have hi : i < L.length := by simpa using h2
  obtain ⟨-, ht, -, -⟩ := h.get i hi
  have hhomed : homed L i = pathsOf L[i].conditions := by
    refine homed_backward hnd hi fun ⟨a, pc⟩ he ia ib hia hib => ?_
    obtain ⟨k, hk, rfl, -, h0, hs⟩ := h.edge he
    obtain rfl := Option.some.inj ((indexIn_names hnd hk).symm.trans hia)
    cases k with
    | zero => exact absurd (mem_iff_indexIn.2 ⟨ib, hib⟩) (hout _ (h0 rfl))
    | succ j =>
      have := (indexIn_names hnd (show j < L.length by omega)).symm.trans (hs j rfl ▸ hib)
      simp at this; omega
  have hhost : (existentials L).filter (JinagaSpec.hostOf L · == i) = L[i].conditions.filter (!·.isPath) := by
    rw [existentials, List.filter_flatMap]
    rw [flatMap_congr (h := fun m' => if m'.unknown.name = L[i].unknown.name then m'.conditions.filter (!·.isPath) else [])
      fun m hm => ?_, flatMap_at _ hnd (List.getElem_mem hi)]
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have hh := (h.get k hk).2.1.hostOf hd hX hk
    by_cases hki : k = i
    · subst hki; rw [ite_eq_left rfl]
      exact List.filter_eq_self.2 fun c hc => by simp [hh c hc]
    · rw [ite_eq_right fun en => hki (names_getElem_inj hnd hk hi en)]
      exact List.filter_eq_nil_iff.2 fun c hc => by simp [hh c hc, hki]
  have hhost' : (existentials (mapConds (sortCond C) L)).filter (JinagaSpec.hostOf (mapConds (sortCond C) L) · == i) =
      (L[i].conditions.filter (!·.isPath)).map (sortCond C) := by
    rw [existentials_mapConds hg, List.filter_map, ← hhost]
    congr 1
    exact List.filter_congr fun c _ => by
      simp only [Function.comp, hostOf_names (names_mapConds _ L), hostOf_congr (freeLabels_sortCond C c)]
  have hsort : ∀ {l : List Condition}, CtxTail X L[i].unknown.name l →
      (l.map (sortCond C)).mergeSort (fun a b => condSortKey rank C a ≤ condSortKey rank C b) =
        positivesLast (l.map (sortCond C)) := fun ht => by
    cases ht with
    | nil => simp [positivesLast]
    | @existential _ _ e => cases e <;> simp [positivesLast, List.filter_cons, sortCond]
    | @pair _ _ e => cases e <;> simp [mergeSort_pair, condSortKey, positivesLast, List.filter_cons, sortCond,
      List.cons_le_cons_iff]
  simp only [arrange, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, homed_mapConds hg, hhomed, hhost',
    hsort ht, sortedPaths, sortExistentials_eq, Match.unknown_mk]

/-! ## A context chain in canonical order is its path conditions sorted -/

/-- **A context-chain level in canonical order is its path conditions
sorted**, at every depth, whatever the labelling: in a context that holds its
targets, extra joins and context, and none of its labels. -/
theorem canonLevel_ctx (rank : Name → Nat) : ∀ {ctx X A ts : List Name} {ms : List Match}, CtxMatches X A ts ms →
    (∀ t, t ∈ ts ∨ t ∈ A → t ∈ ctx) → (∀ x ∈ X, x ∈ ctx) → (declaredMatches ms).Nodup →
    (∀ x ∈ declaredMatches ms, x ∉ ctx) → canonLevel rank ctx ms = sortIn (ctx ++ names ms) ms
  | ctx, X, A, ts, ms, h, hin, hX, hd, hdc => by
    have hnd := (names_sublist ms).nodup hd
    have hctx : ∀ x ∈ names ms, x ∉ ctx := fun x hx => hdc x ((names_sublist ms).subset hx)
    have hord := levelOrder_ctx rank h hnd (fun t ht => hin t (.inl ht)) (fun t ht => hin t (.inr ht)) hctx
    have hO : orderedNames rank ctx ms = names ms := by
      rw [orderedNames, hord, permuteBy, filterMap_range_getElem?]; rfl
    have hinner : canonIn rank (ctx ++ orderedNames rank ctx ms) ms = mapConds (sortCond (ctx ++ names ms)) ms := by
      rw [canonIn_eq, hO]
      refine List.map_congr_left fun m hm => congrArg _ (List.map_congr_left fun c hc => ?_)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
      obtain ⟨-, ht, -, -⟩ := (h.get k hk)
      cases c with
      | path => rfl
      | existential e ns =>
        have hf : Condition.existential e ns ∈ ms[k].conditions.filter (!·.isPath) := List.mem_filter.2 ⟨hc, rfl⟩
        have hmem : Condition.existential e ns ∈ existentials ms := mem_existentials.2 ⟨_, hm, hc, rfl⟩
        obtain ⟨_, n, ns', he, hm'⟩ := ht.mem _ hf
        obtain ⟨-, rfl⟩ := Condition.existential.inj he
        have hdn := declared_existential ▸ nodup_flatMap_of_mem (declared_existentials_nodup hd) hmem
        have hcn : ∀ x ∈ declaredMatches _, x ∉ ctx ++ names ms := fun x hx => hO ▸ inner_ctx hd hdc _ hm x (by
          rw [declaredConditions_eq_flatMap]
          exact List.mem_flatMap.2 ⟨_, hc, by rwa [declared_existential]⟩)
        have hkn : ms[k].unknown.name ∈ ctx ++ names ms :=
          List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem hk))
        have hXk : ∀ x ∈ X ++ [ms[k].unknown.name], x ∈ ctx ++ names ms := fun x hx =>
          (List.mem_append.1 hx).elim (fun hx => List.mem_append_left _ (hX x hx)) fun hx => List.mem_singleton.1 hx ▸ hkn
        have := canonLevel_ctx rank hm' (fun t ht => ht.elim (fun ht => List.mem_singleton.1 ht ▸ hkn) (hXk t))
          hXk hdn hcn
        simp only [canonCond, sortCond]
        exact congrArg _ this
    unfold canonLevel levelStep
    rw [hinner, hord, hO, show ms.length = (mapConds (sortCond (ctx ++ names ms)) ms).length by simp, permuteBy,
      filterMap_range_getElem?]
    exact arrange_ctx rank _ h hd (fun x hx hn => hctx x hn (hX x hx)) fun t ht hn => hctx t hn (hin t ht)
termination_by _ _ _ _ ms => sizeOf ms
decreasing_by exact sizeOf_existential hmem

/-- What the canonical order needs of a level's labels: each declared once,
none in the context. -/
abbrev ApartFrom (ctx : List Name) (ms : List Match) : Prop :=
  (declaredMatches ms).Nodup ∧ ∀ x ∈ declaredMatches ms, x ∉ ctx

theorem ApartFrom.append {ctx : List Name} {a b : List Match} (h : ApartFrom ctx (a ++ b)) :
    ApartFrom ctx a ∧ ApartFrom (ctx ++ names a) b := by
  rw [ApartFrom, declared_append] at h
  have hd := List.nodup_append.1 h.1
  refine ⟨⟨hd.1, fun x hx => h.2 x (List.mem_append_left _ hx)⟩, hd.2.1, fun x hx hc => ?_⟩
  rcases List.mem_append.1 hc with hc | hc
  · exact h.2 x (List.mem_append_right _ hx) hc
  · exact hd.2.2 x ((names_sublist a).subset hc) x hx rfl

/-- What the canonical order needs of a specification's labels: each level
on the way to a child specification declares each label once, none a given. -/
def Specification.ApartLevels (s : Specification) : Prop :=
  ∀ x ∈ s.projection.paths, ApartFrom (s.given.map (·.name)) (s.matchList ++ x.1)

theorem Specification.Apart.levels {s : Specification} (hs : s.Apart) : s.ApartLevels := fun x hx => by
  have hd : ({ given := s.given, matchList := s.matchList ++ x.1, projection := x.2 } : Specification) ∈ s.descendants :=
    List.mem_map_of_mem hx
  exact ⟨hs.2.1 _ hd, wellNamed_declared _ _ (hs.1 _ hd).wellNamed⟩

theorem orderedNames_ctx (rank : Name → Nat) {ctx X A ts : List Name} {L : List Match} (h : CtxMatches X A ts L)
    (hnd : (names L).Nodup) (hin : ∀ t, t ∈ ts ∨ t ∈ A → t ∈ ctx) (hctx : ∀ x ∈ names L, x ∉ ctx) :
    orderedNames rank ctx L = names L := by
  rw [orderedNames, levelOrder_ctx rank h hnd (fun t ht => hin t (.inl ht)) (fun t ht => hin t (.inr ht)) hctx,
    permuteBy, filterMap_range_getElem?]; rfl

theorem Projection.mem_children_tail {c : Component} {cs : List Component} {d : List Match × Projection}
    (hd : d ∈ (Projection.composite cs).children) : d ∈ (Projection.composite (c :: cs)).children := by
  cases c <;> simp_all [Projection.children]

theorem CtxProjection.tail {gs enc : List Name} {c : Component} {cs : List Component}
    (h : CtxProjection gs enc (.composite (c :: cs))) : CtxProjection gs enc (.composite cs) := by
  let .mk h1 h2 := h
  exact .mk (fun d hd => h1 d (Projection.mem_children_tail hd)) (fun d hd => h2 d (Projection.mem_children_tail hd))

mutual
  /-- **A context chain's child specifications in canonical order are their
  path conditions sorted**, in a context that holds the givens and the
  enclosing unknowns, and none of their labels. -/
  theorem canonProjection_ctx (rank : Name → Nat) (gs : List Name) :
      ∀ (p : Projection) {ctx enc : List Name}, CtxProjection gs enc p → (∀ t ∈ gs, t ∈ ctx) → (∀ t ∈ enc, t ∈ ctx) →
        (∀ c ∈ p.children, ∀ y ∈ c.2.paths, ApartFrom ctx (c.1 ++ y.1)) →
        canonProjection rank ctx p = sortProjection ctx p
    | .fact _, _, _, _, _, _, _ => rfl
    | .composite cs, _, _, h, hg, he, hf => congrArg _ (canonComponents_ctx rank gs cs h hg he hf)

  theorem canonComponents_ctx (rank : Name → Nat) (gs : List Name) :
      ∀ (cs : List Component) {ctx enc : List Name}, CtxProjection gs enc (.composite cs) → (∀ t ∈ gs, t ∈ ctx) →
        (∀ t ∈ enc, t ∈ ctx) → (∀ c ∈ (Projection.composite cs).children, ∀ y ∈ c.2.paths, ApartFrom ctx (c.1 ++ y.1)) →
        canonComponents rank ctx cs = sortComponents ctx cs
    | [], _, _, _, _, _, _ => rfl
    | .specification n ms q :: cs, ctx, enc, h, hg, he, hf => by
      have hc : (ms, q) ∈ (Projection.composite (.specification n ms q :: cs)).children := by
        simp [Projection.children]
      have hrest : ∀ c ∈ (Projection.composite cs).children, c ∈ (Projection.composite (.specification n ms q :: cs)).children :=
        fun c hc => by simp_all [Projection.children]
      let .mk h1 h2 := h
      have hms : ApartFrom ctx ms := by simpa using hf _ hc _ (mem_paths.2 (.inl rfl))
      have hge : ∀ t ∈ gs ++ enc, t ∈ ctx := fun t ht => (List.mem_append.1 ht).elim (hg t) (he t)
      have hin : ∀ t, t ∈ childTargets gs enc ∨ t ∈ gs ++ enc → t ∈ ctx := fun t ht => by
        refine ht.elim (fun ht => ?_) (hge t)
        unfold childTargets at ht; split at ht
        · exact hg t ht
        · exact he t ht
      have hlev := canonLevel_ctx rank (h1 _ hc) hin hge hms.1 hms.2
      have hO := orderedNames_ctx rank (h1 _ hc) ((names_sublist ms).nodup hms.1) hin
        fun x hx => hms.2 x ((names_sublist ms).subset hx)
      simp only [canonComponents, sortComponents, hlev, hO]
      rw [canonProjection_ctx rank gs q (h2 _ hc) (fun t ht => List.mem_append_left _ (hg t ht))
          (fun t ht => by
            rcases List.mem_append.1 ht with ht | ht
            · exact List.mem_append_left _ (he t ht)
            · exact List.mem_append_right _ ht)
          fun d hd y hy => (show ApartFrom ctx (ms ++ (d.1 ++ y.1)) from
            hf _ hc _ (mem_paths.2 (.inr ⟨d, hd, y, hy, rfl⟩))).append.2,
        canonComponents_ctx rank gs cs h.tail hg he fun c hc y hy => hf c (hrest c hc) y hy]
      rfl
    | .fact n l :: cs, _, _, h, hg, he, hf | .field n l f :: cs, _, _, h, hg, he, hf
    | .hash n l :: cs, _, _, h, hg, he, hf => by
      simp only [canonComponents, sortComponents]
      exact congrArg _ (canonComponents_ctx rank gs cs h.tail hg he fun c hc y hy => hf c (by
        simpa [Projection.children] using hc) y hy)
end

/-- **A context chain apart in canonical order is its path conditions
sorted** (`Specification.sortPaths`), whatever the labelling. -/
theorem canonBy_contextChain (rank : Name → Nat) {s : Specification} (hf : s.ApartLevels) (hc : s.ContextChain) :
    canonBy rank s = s.sortPaths := by
  have h0 : ApartFrom (s.given.map (·.name)) s.matchList := by simpa using hf _ (mem_paths.2 (.inl rfl))
  have hin : ∀ t, t ∈ s.given.map (·.name) ∨ t ∈ s.given.map (·.name) → t ∈ s.given.map (·.name) := fun t ht => ht.elim id id
  have hO := orderedNames_ctx rank hc.1 ((names_sublist _).nodup h0.1) hin fun x hx => h0.2 x ((names_sublist _).subset hx)
  have hp : canonProjection rank (s.given.map (·.name) ++ names s.matchList) s.projection =
      sortProjection (s.given.map (·.name) ++ names s.matchList) s.projection :=
    canonProjection_ctx rank _ s.projection hc.2 (fun t ht => List.mem_append_left _ ht)
      (fun t ht => List.mem_append_right _ ht) fun c hc y hy =>
        (hf _ (mem_paths.2 (.inr ⟨c, hc, y, hy, rfl⟩))).append.2
  rw [canonBy, canonLevel_ctx rank hc.1 hin (fun t ht => ht) h0.1 h0.2, hO, hp]
  rfl

/-! ## Sorted, a context chain stays one, and sorting again changes nothing -/

theorem filter_sorted (C : List Name) (cs : List Condition) :
    (sortedPaths C cs ++ positivesLast (sortExistentials C cs)).filter (!·.isPath) =
      positivesLast ((cs.filter (!·.isPath)).map (sortCond C)) := by
  rw [List.filter_append, List.filter_eq_nil_iff.2 (fun c hc => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; simp [Condition.isPath]),
    List.filter_eq_self.2 (fun d hd => by
      rw [(positivesLast_perm _).mem_iff, sortExistentials_eq] at hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
      simpa [(keeps_sortCond C).isPath] using (List.mem_filter.1 hc).2), sortExistentials_eq, List.nil_append]

theorem pathsOf_sorted_perm (C : List Name) (cs : List Condition) :
    (pathsOf (sortedPaths C cs ++ positivesLast (sortExistentials C cs))).Perm (pathsOf cs) := by
  rw [pathsOf_append, pathsOf_sortedPaths, pathsOf_sortExistentials, List.append_nil]
  exact List.mergeSort_perm _ _

/-- Moving a tail's positive condition last keeps it a tail. -/
theorem CtxTail.posLast {X : List Name} {h : Name} {fl : List Condition} (ht : CtxTail X h fl) :
    CtxTail X h (positivesLast fl) := by
  cases ht with
  | nil => exact .nil
  | @existential _ _ e _ _ hm => cases e <;> exact .existential hm
  | @pair _ _ e _ _ _ _ hm hm' =>
    cases e
    · exact .pair hm hm'
    · exact .pair (e := false) hm' hm

theorem sortIn_cons (C : List Name) (n : Match) (ns : List Match) : ∃ n' ns', sortIn C (n :: ns) = n' :: ns' := by
  cases n; exact ⟨_, _, by rw [JinagaSpec.sortIn]⟩

mutual
  /-- **Sorted, a context-chain level is one still.** -/
  theorem CtxMatches.sortIn {X A ts : List Name} : ∀ {ms : List Match}, CtxMatches X A ts ms →
      ∀ C, CtxMatches X A ts (JinagaSpec.sortIn C ms)
    | _, .nil, _ => by rw [JinagaSpec.sortIn]; exact .nil
    | _, .cons (cs := cs) hany hall hnd ht hr, C => by
      have hp := pathsOf_sorted_perm C cs
      rw [JinagaSpec.sortIn]
      refine .cons ?_ (fun pc h => hall pc (hp.mem_iff.1 h)) (hp.nodup_iff.2 hnd) ?_ (hr.sortIn C)
      · obtain ⟨pc, h1, h2⟩ := hany; exact ⟨pc, hp.mem_iff.2 h1, h2⟩
      · rw [filter_sorted]; exact (ht.sortIn C).posLast

  theorem CtxTail.sortIn {X : List Name} {h : Name} : ∀ {fl : List Condition}, CtxTail X h fl →
      ∀ C, CtxTail X h (fl.map (sortCond C))
    | _, .nil, _ => .nil
    | _, .existential (e := b) (n := n) (ns := ns) hm, C => by
      obtain ⟨n', ns', e⟩ := sortIn_cons (C ++ (n :: ns).map (·.unknown.name)) n ns
      have := hm.sortIn (C ++ (n :: ns).map (·.unknown.name))
      rw [e] at this
      show CtxTail X h [Condition.existential b (JinagaSpec.sortIn (C ++ (n :: ns).map (·.unknown.name)) (n :: ns))]
      rw [e]; exact .existential this
    | _, .pair (e := b) (n := n) (ns := ns) (n' := n') (ns' := ns') hm hm', C => by
      obtain ⟨m1, ms1, e1⟩ := sortIn_cons (C ++ (n :: ns).map (·.unknown.name)) n ns
      obtain ⟨m2, ms2, e2⟩ := sortIn_cons (C ++ (n' :: ns').map (·.unknown.name)) n' ns'
      have h1 := hm.sortIn (C ++ (n :: ns).map (·.unknown.name))
      have h2 := hm'.sortIn (C ++ (n' :: ns').map (·.unknown.name))
      rw [e1] at h1; rw [e2] at h2
      show CtxTail X h [Condition.existential b (JinagaSpec.sortIn (C ++ (n :: ns).map (·.unknown.name)) (n :: ns)),
        .existential (!b) (JinagaSpec.sortIn (C ++ (n' :: ns').map (·.unknown.name)) (n' :: ns'))]
      rw [e1, e2]; exact .pair h1 h2
end

theorem mergeSort_pathSortKey_idem (C : List Name) (l : List PathCondition) :
    (l.mergeSort fun a b => pathSortKey C a ≤ pathSortKey C b).mergeSort (fun a b => pathSortKey C a ≤ pathSortKey C b) =
      l.mergeSort fun a b => pathSortKey C a ≤ pathSortKey C b :=
  List.mergeSort_of_pairwise ((mergeSort_key_sorted (pathSortKey C) l).imp decide_eq_true)

/-- **Sorting twice is sorting once.** -/
theorem sortIn_idem (C : List Name) : ∀ ms : List Match, JinagaSpec.sortIn C (JinagaSpec.sortIn C ms) = JinagaSpec.sortIn C ms
  | [] => by simp [sortIn]
  | .mk u cs :: rest => by
    have hrest := sortIn_idem C rest
    simp only [JinagaSpec.sortIn, hrest, Match.mk.injEq, List.cons.injEq, and_true, true_and]
    have hp : sortedPaths C (sortedPaths C cs ++ positivesLast (sortExistentials C cs)) = sortedPaths C cs := by
      rw [sortedPaths, pathsOf_append, pathsOf_sortedPaths, pathsOf_sortExistentials, List.append_nil,
        mergeSort_pathSortKey_idem]; rfl
    rw [hp, sortExistentials_eq, filter_sorted, positivesLast_map (isPositive_sortCond C), positivesLast_positivesLast,
      List.map_map, sortExistentials_eq]
    refine congrArg _ (congrArg _ (List.map_congr_left fun c hc => ?_))
    cases c with
    | path => rfl
    | existential e ns =>
      have hc' := (List.mem_filter.1 hc).1
      simp only [Function.comp, sortCond, Condition.existential.injEq, true_and]
      rw [show (JinagaSpec.sortIn (C ++ ns.map (·.unknown.name)) ns).map (·.unknown.name) = ns.map (·.unknown.name)
        from names_sortIn _ ns]
      exact sortIn_idem _ ns
termination_by ms => sizeOf ms
decreasing_by
  all_goals first
    | simp_wf; omega
    | exact sizeOf_existential (ms := _ :: _) (mem_existentials.2 ⟨_, List.mem_cons_self .., ‹_›, rfl⟩)

theorem mem_children_sortProjection {ctx : List Name} {p : Projection} {c : List Match × Projection}
    (h : c ∈ (sortProjection ctx p).children) : ∃ c0 ∈ p.children,
      c = (JinagaSpec.sortIn (ctx ++ names c0.1) c0.1, sortProjection (ctx ++ names c0.1) c0.2) := by
  cases p with
  | fact => simp [sortProjection, Projection.children] at h
  | composite cs =>
    simp only [sortProjection] at h
    induction cs with
    | nil => simp [sortComponents, Projection.children] at h
    | cons d cs ih =>
      cases d with
      | specification n ms q =>
        simp only [sortComponents, Projection.children, List.filterMap_cons, List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨(ms, q), by simp [Projection.children], rfl⟩
        · obtain ⟨c0, hc0, e⟩ := ih h
          exact ⟨c0, by simp_all [Projection.children], e⟩
      | _ =>
        simp only [sortComponents, Projection.children, List.filterMap_cons] at h
        obtain ⟨c0, hc0, e⟩ := ih h
        exact ⟨c0, by simp_all [Projection.children], e⟩

/-- Sorted, a context chain's child specifications are context chains still. -/
theorem CtxProjection.sort {gs : List Name} :
    ∀ {p : Projection} {enc : List Name}, CtxProjection gs enc p → ∀ ctx, CtxProjection gs enc (sortProjection ctx p)
  | p, enc, .mk h1 h2, ctx => .mk (fun c hc => by
      obtain ⟨c0, hc0, rfl⟩ := mem_children_sortProjection hc
      exact (h1 c0 hc0).sortIn _)
    (fun c hc => by
      obtain ⟨c0, hc0, rfl⟩ := mem_children_sortProjection hc
      have := Projection.sizeOf_children hc0
      rw [show (JinagaSpec.sortIn (ctx ++ names c0.1) c0.1).map (·.unknown.name) = c0.1.map (·.unknown.name) from
        names_sortIn _ _]
      exact (h2 c0 hc0).sort _)
termination_by p => sizeOf p

mutual
  theorem sortProjection_idem : ∀ (ctx : List Name) (p : Projection), sortProjection ctx (sortProjection ctx p) = sortProjection ctx p
    | _, .fact _ => rfl
    | ctx, .composite cs => by simp only [sortProjection, sortComponents_idem ctx cs]

  theorem sortComponents_idem : ∀ (ctx : List Name) (cs : List Component), sortComponents ctx (sortComponents ctx cs) = sortComponents ctx cs
    | _, [] => rfl
    | ctx, .specification n ms p :: cs => by
      simp only [sortComponents]
      rw [show (JinagaSpec.sortIn (ctx ++ ms.map (·.unknown.name)) ms).map (·.unknown.name) = ms.map (·.unknown.name) from
        names_sortIn _ _, sortIn_idem, sortProjection_idem, sortComponents_idem]
    | ctx, .fact .. :: cs | ctx, .field .. :: cs | ctx, .hash .. :: cs => by
      simp only [sortComponents, sortComponents_idem ctx cs]
end

theorem Specification.sortPaths_idem (s : Specification) : s.sortPaths.sortPaths = s.sortPaths := by
  simp only [Specification.sortPaths]
  rw [show (JinagaSpec.sortIn (s.given.map (·.name) ++ s.matchList.map (·.unknown.name)) s.matchList).map (·.unknown.name) =
    s.matchList.map (·.unknown.name) from names_sortIn _ _, sortIn_idem, sortProjection_idem]

theorem Specification.ContextChain.sortPaths {s : Specification} (hc : s.ContextChain) : s.sortPaths.ContextChain := by
  refine ⟨hc.1.sortIn _, ?_⟩
  simp only [Specification.sortPaths]
  rw [show (JinagaSpec.sortIn (s.given.map (·.name) ++ s.matchList.map (·.unknown.name)) s.matchList).map (·.unknown.name) =
    s.matchList.map (·.unknown.name) from names_sortIn _ _]
  exact hc.2.sort _

/-! ## A context chain, sorted, has no condition to collapse -/

/-- **A form's canonical key reads its flag**: two forms of one key are both
positive or both negative. -/
theorem canon_flag {e e' : Bool} {ns ns' ts ts' : List Label} {es es' : List Edge} {cs cs' : List Form}
    {O O' : List Name} {col col' : Name → List Nat}
    (h : ((Form.mk e ns ts es cs).canon O col).2 = ((Form.mk e' ns' ts' es' cs').canon O' col').2) : e = e' := by
  have hl := canon_leafKey h
  simp only [Form.leafKey] at hl
  refine (levelKey_split (r := []) (r' := []) (fun a ha b hb r r' hab => ?_) (by simpa using hl)).1
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨c', -, rfl⟩ := List.mem_map.1 hb
  obtain rfl := canonKey_split c c' _ _ _ _ r r' hab
  exact ⟨List.append_cancel_right hab, rfl⟩

/-- A positive and a negative condition never repeat each other. -/
theorem repeatKey_flag (L : List Label) (e : Bool) (A B : List Match) :
    repeatKey L (.existential e A) ≠ repeatKey L (.existential (!e) B) := fun h => by
  simp only [repeatKey, Prod.mk.injEq, true_and] at h
  rw [levelForm, levelForm] at h
  have := canon_flag h
  cases e <;> simp at this

mutual
  /-- A sorted context-chain level repeats no condition on a match: its path
  conditions are told apart, and it has at most one existential condition. -/
  theorem CtxMatches.collapse {X A ts : List Name} : ∀ {ms : List Match}, CtxMatches X A ts ms →
      ∀ C L, collapseMatches L (JinagaSpec.sortIn C ms) = JinagaSpec.sortIn C ms
    | _, .nil, _, _ => by rw [JinagaSpec.sortIn, collapseMatches]
    | _, .cons (u := u) (cs := cs) _ _ hnd ht hr, C, L => by
      rw [JinagaSpec.sortIn, collapseMatches_cons, hr.collapse]
      have hSE : sortExistentials C cs = (cs.filter (!·.isPath)).map (sortCond C) := sortExistentials_eq C cs
      have hmap : (sortedPaths C cs ++ positivesLast (sortExistentials C cs)).map (collapseCondition (u :: L)) =
          sortedPaths C cs ++ positivesLast (sortExistentials C cs) := by
        rw [List.map_append]
        congr 1
        · rw [sortedPaths, List.map_map]; rfl
        · refine (List.map_congr_left fun c hc => ?_).trans (List.map_id _)
          rw [(positivesLast_perm _).mem_iff, hSE] at hc
          obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
          exact ht.collapse C (u :: L) c0 hc0
      rw [hmap, firstOfKeys_of_distinct _ (by simp)]
      rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [sortedPaths, List.pairwise_map]
        exact ((List.mergeSort_perm _ _).nodup_iff.2 hnd).imp fun hne e => hne (by simpa [repeatKey] using e)
      · rw [hSE]
        generalize cs.filter (!·.isPath) = fl at ht
        cases ht with
        | nil => simp [positivesLast]
        | @existential _ _ e => cases e <;> simp [positivesLast, List.filter_cons, sortCond]
        | @pair _ _ e => cases e <;> simp [positivesLast, List.filter_cons, sortCond] <;> exact repeatKey_flag _ false _ _
      · intro a ha b hb e
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
        rw [(positivesLast_perm _).mem_iff, hSE] at hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        cases c with
        | path => simp [Condition.isPath] at hc
        | existential => simp [repeatKey, sortCond] at e

  theorem CtxTail.collapse {X : List Name} {h : Name} : ∀ {fl : List Condition}, CtxTail X h fl →
      ∀ C L, ∀ c ∈ fl, collapseCondition L (sortCond C c) = sortCond C c
    | _, .nil, _, _, _, hc => absurd hc List.not_mem_nil
    | _, .existential hm, C, L, _, hc => by
      rw [List.mem_singleton.1 hc]; simp only [sortCond, collapseCondition, hm.collapse]
    | _, .pair hm hm', C, L, _, hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · simp only [sortCond, collapseCondition, hm.collapse]
      · rw [List.mem_singleton.1 hc]; simp only [sortCond, collapseCondition, hm'.collapse]
end

mutual
  theorem collapseProjection_ctx (gs : List Name) :
      ∀ (p : Projection) (L : List Label) {enc : List Name}, CtxProjection gs enc p → ∀ ctx,
        collapseProjection L (sortProjection ctx p) = sortProjection ctx p
    | .fact _, _, _, _, _ => rfl
    | .composite cs, L, _, h, ctx => congrArg _ (collapseComponents_ctx gs cs L h ctx)

  theorem collapseComponents_ctx (gs : List Name) :
      ∀ (cs : List Component) (L : List Label) {enc : List Name}, CtxProjection gs enc (.composite cs) → ∀ ctx,
        collapseComponents L (sortComponents ctx cs) = sortComponents ctx cs
    | [], _, _, _, _ => rfl
    | .specification n ms q :: cs, L, enc, h, ctx => by
      have hc : (ms, q) ∈ (Projection.composite (.specification n ms q :: cs)).children := by
        simp [Projection.children]
      let .mk h1 h2 := h
      rw [sortComponents, collapseComponents, (h1 _ hc).collapse, collapseProjection_ctx gs q _ (h2 _ hc),
        collapseComponents_ctx gs cs L h.tail]
    | .fact .. :: cs, L, _, h, ctx | .field .. :: cs, L, _, h, ctx | .hash .. :: cs, L, _, h, ctx => by
      simp [sortComponents, collapseComponents, collapseComponents_ctx gs cs L h.tail]
end

theorem Specification.collapse_sortPaths {s : Specification} (hc : s.ContextChain) : s.sortPaths.collapse = s.sortPaths := by
  simp only [Specification.collapse, Specification.sortPaths, hc.1.collapse, collapseProjection_ctx _ _ _ hc.2]

/-! ## The feeds of a context chain -/

theorem Specification.inCanonOrder_contextChain {s : Specification} (hs : s.Apart) (hc : s.ContextChain) :
    s.inCanonOrder = s.sortPaths := by
  have h1 : s.canonOrder = s.sortPaths := by rw [canonOrder_eq, canonBy_contextChain _ hs.levels hc]
  have ha : s.sortPaths.Apart := h1 ▸ hs.canonOrder
  rw [Specification.inCanonOrder, withDistinctLabels_eq_self_of_wellFormed hs.1 hs.2.1, h1,
    Specification.collapse_sortPaths hc, canonOrder_eq, canonBy_contextChain _ ha.levels hc.sortPaths,
    Specification.sortPaths_idem]

theorem contextChain_canonFeeds {s : Specification} (hs : s.Apart) (hc : s.ContextChain) :
    canonFeeds s = buildFeeds s.sortPaths := by
  rw [canonFeeds, Specification.inCanonOrder_contextChain hs hc]

theorem contextChain_readKeys {s : Specification} (hs : s.Apart) (hc : s.ContextChain) :
    (buildFeeds s.sortPaths).map Specification.readKey = (canonFeeds s).map Specification.readKey := by
  rw [contextChain_canonFeeds hs hc]


/-! ## No feed of a context chain is a product -/

/-- **Each match is hooked to one before it**: of the matches `B` after the
labels `A`, each has a path condition joining a label of `A` or a match
before it in `B`; the first is free when `A` is empty. -/
def Hooked : List Name → List Match → Prop
  | _, [] => True
  | A, m :: B => (A = [] ∨ ∃ pc, .path pc ∈ m.conditions ∧ pc.labelRight ∈ A) ∧ Hooked (A ++ [m.unknown.name]) B

theorem hooked_append : ∀ (A : List Name) (B C : List Match), Hooked A (B ++ C) ↔ Hooked A B ∧ Hooked (A ++ names B) C
  | A, [], C => by simp [Hooked, names]
  | A, m :: B, C => by
    simp only [List.cons_append, Hooked, hooked_append _ B C, names, List.map_cons, List.append_assoc,
      List.nil_append, and_assoc]

/-- **A hooked feed is joined** (`Linked`): every unknown is joined, through
the ones before it, to the first. -/
theorem Hooked.linked {W : List Match} (h : Hooked [] W) : Linked W := by
  intro Z hZ
  -- Each unknown of `L`, hooked after labels `A` of `W` all on one side of `Z`, is on that side.
  have side : ∀ (L : List Match) (A : List Name) (v : Prop), Hooked A L → (∀ m ∈ L, m ∈ W) →
      (∀ a ∈ A, a ∈ names W) → A ≠ [] → (∀ a ∈ A, Z a ↔ v) → ∀ x ∈ names L, Z x ↔ v := by
    intro L
    induction L with
    | nil => intro _ _ _ _ _ _ _ x hx; simp [names] at hx
    | cons m L ih =>
      rintro A v ⟨hj, hL⟩ hW hA hne hv x hx
      have hm : Z m.unknown.name ↔ v := by
        obtain ⟨pc, hpc, ha⟩ := hj.resolve_left hne
        refine (hZ (m.unknown.name, pc.labelRight) ?_).trans (hv _ ha)
        exact List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨m, hW m (.head _), List.mem_filterMap.2 ⟨_, hpc, rfl⟩⟩,
          List.contains_iff_mem.2 (hA _ ha)⟩
      have hv' : ∀ a ∈ A ++ [m.unknown.name], Z a ↔ v := fun a ha => by
        rcases List.mem_append.1 ha with ha | ha
        · exact hv a ha
        · rw [List.mem_singleton.1 ha]; exact hm
      rcases (by simpa [names] using hx : x = m.unknown.name ∨ x ∈ names L) with rfl | hx
      · exact hm
      · exact ih _ v hL (fun m' hm' => hW m' (.tail _ hm')) (fun a ha => by
          rcases List.mem_append.1 ha with ha | ha
          · exact hA a ha
          · rw [List.mem_singleton.1 ha]; exact List.mem_map_of_mem (hW m (.head _)))
          (by simp) hv' x hx
  cases W with
  | nil => intro x hx; simp at hx
  | cons m0 L =>
    have hall : ∀ x ∈ names (m0 :: L), Z x ↔ Z m0.unknown.name := fun x hx => by
      rcases (by simpa [names] using hx : x = m0.unknown.name ∨ x ∈ names L) with rfl | hx
      · exact .rfl
      · exact side L [m0.unknown.name] _ h.2 (fun m hm => .tail _ hm) (by simp [names]) (by simp)
          (by simp) x hx
    exact fun x hx hzx y hy => (hall y hy).2 ((hall x hx).1 hzx)

theorem hooked_paths : ∀ (A : List Name) (L : List Match), Hooked A (L.map Match.paths) ↔ Hooked A L
  | A, [] => .rfl
  | A, .mk u cs :: L => by
    simp only [List.map_cons, Hooked, Match.paths, Match.conditions_mk, Match.unknown_mk, hooked_paths _ L,
      List.mem_filter, Condition.isPath, and_true]

theorem hooked_addLast {A : List Name} {c : Condition} (hc : c.isPath = false) :
    ∀ {Q : List Match}, Hooked A (addLast c Q) ↔ Hooked A Q
  | [] => .rfl
  | [.mk u cs] => by
    simp only [addLast, Match.addCondition, Hooked, Match.conditions_mk, List.mem_append,
      List.mem_singleton]
    refine and_congr_left fun _ => or_congr_right (exists_congr fun pc => and_congr_left fun _ => ?_)
    exact or_iff_left fun e => by rw [← e] at hc; simp [Condition.isPath] at hc
  | m :: m' :: Q => by
    simp only [addLast, Hooked]
    exact and_congr_right fun _ => hooked_addLast hc

/-- A level whose matches have no positive condition flattens to itself. -/
theorem flatten_shape : ∀ {F : List Match}, FeedShape F → flatten F = F
  | [], _ => by simp [flatten, flattenMatches]
  | .mk u cs :: F, h => by
    have hc : FeedConditions cs := h _ (.head _)
    have keep : ∀ cs : List Condition, FeedConditions cs → flattenConditions (fun _ => true) cs = (cs, []) := by
      intro cs
      induction cs with
      | nil => intro _; simp [flattenConditions]
      | cons c cs ih =>
        intro hcs
        rw [flattenConditions, ih fun c hc => hcs c (.tail _ hc)]
        rcases hcs c (.head _) with hp | ⟨ns, rfl, -⟩
        · cases c with
          | path => rfl
          | existential => simp [Condition.isPath] at hp
        · rfl
    rw [flatten, flattenMatches_cons, keep cs hc]
    simp only [List.nil_append]
    rw [show flattenMatches (fun _ => true) F = flatten F from rfl, flatten_shape fun m hm => h m (.tail _ hm)]

mutual
  /-- **Each match hangs from one before it**: a level whose next match has
  path conditions `ps`, written first, one of them joining one of `ts`, then
  no existential condition, or one, or one of each polarity in either order,
  each with a level that hangs from the match; each later match hangs from
  the match before it. A sorted context chain is one (`CtxMatches.hangs`). -/
  inductive Hangs : List Name → List Match → Prop
    | nil {ts} : Hangs ts []
    | cons {ts u tl ms} {ps : List PathCondition} : (∃ pc ∈ ps, pc.labelRight ∈ ts) → HangsTail u.name tl → Hangs [u.name] ms →
        Hangs ts (.mk u (ps.map .path ++ tl) :: ms)

  inductive HangsTail : Name → List Condition → Prop
    | nil {h} : HangsTail h []
    | existential {h e n ns} : Hangs [h] (n :: ns) → HangsTail h [.existential e (n :: ns)]
    | pair {h e n ns n' ns'} : Hangs [h] (n :: ns) → Hangs [h] (n' :: ns') →
        HangsTail h [.existential e (n :: ns), .existential (!e) (n' :: ns')]
end

theorem flattenConditions_paths (ps : List PathCondition) (tl : List Condition) :
    flattenConditions (fun _ => true) (ps.map .path ++ tl) =
      (ps.map .path ++ (flattenConditions (fun _ => true) tl).1, (flattenConditions (fun _ => true) tl).2) := by
  induction ps with
  | nil => rfl
  | cons pc ps ih => rw [List.map_cons, List.cons_append, flattenConditions_cons, ih]; rfl

theorem filter_paths (ps : List PathCondition) : (ps.map Condition.path).filter (·.isPath) = ps.map .path :=
  List.filter_eq_self.2 fun c hc => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; rfl

theorem Hangs.split {ts : List Name} {m : Match} {rest : List Match} (h : Hangs ts (m :: rest)) :
    Hangs ts [m] ∧ Hangs [m.unknown.name] rest := by
  cases h with
  | cons hpc ht hr => exact ⟨.cons hpc ht .nil, hr⟩

mutual
  theorem Hangs.hooked {ts : List Name} : ∀ {ms : List Match}, Hangs ts ms → ∀ {A : List Name},
      (A = [] ∨ ∀ t ∈ ts, t ∈ A) → Hooked A (level ms) ∧ ∀ x ∈ names ms, x ∈ names (level ms)
    | _, .nil, _, _ => by simp [level, flatten, flattenMatches, Hooked, names]
    | _, .cons (u := u) (ps := ps) (tl := tl) (ms := rest) hpc ht hr, A, hA => by
      rw [show Match.mk u (ps.map .path ++ tl) :: rest = [Match.mk u (ps.map .path ++ tl)] ++ rest from rfl, level_append]
      have h1 := ht.hooked (A := A ++ [u.name]) (u := u) (ps := ps) rfl (List.mem_append_right _ (List.mem_singleton_self _))
      have hm : Hooked A (level [Match.mk u (ps.map .path ++ tl)]) ∧ u.name ∈ names (level [Match.mk u (ps.map .path ++ tl)]) := by
        rw [h1.2]
        obtain ⟨pc, hpc, ht⟩ := hpc
        refine ⟨⟨hA.imp_right fun h => ⟨pc, List.mem_map_of_mem hpc, h _ ht⟩, h1.1⟩, by simp [names]⟩
      have h2 := hr.hooked (A := A ++ names (level [Match.mk u (ps.map .path ++ tl)])) (.inr fun t ht => by
        rw [List.mem_singleton.1 ht]; exact List.mem_append_right _ hm.2)
      refine ⟨(hooked_append _ _ _).2 ⟨hm.1, h2.1⟩, fun x hx => ?_⟩
      rw [names_append] at hx ⊢
      rcases List.mem_append.1 hx with hx | hx
      · rw [show x = u.name by simpa [names] using hx]; exact List.mem_append_left _ hm.2
      · exact List.mem_append_right _ (h2.2 x hx)

  theorem HangsTail.hooked {h : Name} : ∀ {tl : List Condition}, HangsTail h tl → ∀ {A : List Name} {u : Label}
      {ps : List PathCondition}, u.name = h → h ∈ A →
      Hooked A ((flattenConditions (fun _ => true) tl).2.map Match.paths) ∧
        level [Match.mk u (ps.map .path ++ tl)] = Match.mk u (ps.map .path) :: (flattenConditions (fun _ => true) tl).2.map Match.paths
    | _, .nil, _, _, _, _, _ => by
      rw [level, flatten, flattenMatches_cons, flattenConditions_paths]
      simp [flattenConditions, flattenMatches, Match.paths, filter_paths, Hooked]
    | _, .existential (e := e) hm, A, u, ps, hu, hA => by
      rw [level, flatten, flattenMatches_cons, flattenConditions_paths]
      cases e
      · simp [flattenConditions, flattenMatches, Match.paths, Condition.isPath, Hooked]
      · have := (hm.hooked (A := A) (.inr fun t ht => List.mem_singleton.1 ht ▸ hA)).1
        simp only [level] at this
        simp [flattenConditions, flattenMatches, Match.paths, Condition.isPath, this]
    | _, .pair (e := e) hm hm', A, u, ps, hu, hA => by
      have h1 := (hm.hooked (A := A) (.inr fun t ht => List.mem_singleton.1 ht ▸ hA)).1
      have h2 := (hm'.hooked (A := A) (.inr fun t ht => List.mem_singleton.1 ht ▸ hA)).1
      simp only [level] at h1 h2
      rw [level, flatten, flattenMatches_cons, flattenConditions_paths]
      cases e <;> simp [flattenConditions, flattenMatches, Match.paths, Condition.isPath, h1, h2]
end

mutual
  theorem Hangs.negatives {ts : List Name} : ∀ {ms : List Match}, Hangs ts ms →
      ∀ ns ∈ negativesOf ms, ∃ h ∈ names (flatten ms), Hangs [h] ns
    | _, .nil, ns, hns => by simp [negativesOf, flatten, flattenMatches] at hns
    | _, .cons (u := u) (ps := ps) (tl := tl) (ms := rest) _ ht hr, ns, hns => by
      rw [show Match.mk u (ps.map .path ++ tl) :: rest = [Match.mk u (ps.map .path ++ tl)] ++ rest from rfl] at hns ⊢
      rw [negativesOf_append] at hns
      rw [flatten_append, names_append]
      rcases List.mem_append.1 hns with hns | hns
      · obtain ⟨h, hh, hc⟩ := ht.negatives (u := u) (ps := ps) rfl ns hns
        exact ⟨h, List.mem_append_left _ hh, hc⟩
      · obtain ⟨h, hh, hc⟩ := hr.negatives ns hns
        exact ⟨h, List.mem_append_right _ hh, hc⟩

  theorem HangsTail.negatives {h : Name} : ∀ {tl : List Condition}, HangsTail h tl → ∀ {u : Label}
      {ps : List PathCondition}, u.name = h → ∀ ns ∈ negativesOf [Match.mk u (ps.map .path ++ tl)],
        ∃ x ∈ names (flatten [Match.mk u (ps.map .path ++ tl)]), Hangs [x] ns
    | _, .nil, u, ps, _, ns, hns => by
      rw [negativesOf, flatten, flattenMatches_cons, flattenConditions_paths] at hns
      simp [flattenConditions, flattenMatches, Match.negatives] at hns
    | _, .existential (e := e) (ns := ms') (n := n) hm, u, ps, hu, ns, hns => by
      rw [negativesOf, flatten, flattenMatches_cons, flattenConditions_paths] at hns
      rw [flatten, flattenMatches_cons, flattenConditions_paths]
      cases e
      · simp [flattenConditions, flattenMatches, Match.negatives] at hns
        subst hns
        exact ⟨u.name, by simp [names], hu ▸ hm⟩
      · simp only [flattenConditions, flattenMatches, List.append_nil, ite_true] at hns ⊢
        obtain ⟨x, hx, hc⟩ := hm.negatives ns (by simpa [negativesOf, Match.negatives] using hns)
        exact ⟨x, by simp [names] at hx ⊢; exact .inr hx, hc⟩
    | _, .pair (e := e) hm hm', u, ps, hu, ns, hns => by
      -- Either order flattens to the negative condition on `u`, then the positive one's level.
      have key : ∀ F N P, Hangs [u.name] N →
          (∀ ns ∈ negativesOf P, ∃ x ∈ names (flatten P), Hangs [x] ns) →
          flatten F = .mk u (ps.map .path ++ [.existential false N]) :: flatten P →
          ∀ ns ∈ negativesOf F, ∃ x ∈ names (flatten F), Hangs [x] ns := by
        intro F N P hN hP hF ns hns
        rw [negativesOf, hF] at hns
        rw [hF]
        simp only [List.flatMap_cons, Match.negatives, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          List.mem_append, List.mem_singleton] at hns
        rcases hns with (hns | rfl) | hns
        · simp [List.filterMap_map] at hns
        · exact ⟨u.name, by simp [names], hN⟩
        · obtain ⟨x, hx, hc⟩ := hP ns hns
          exact ⟨x, by simp only [names, List.map_cons, List.mem_cons]; exact .inr hx, hc⟩
      have hf : ∀ (a : Bool) N P, flatten [Match.mk u (ps.map .path ++ [.existential a N, .existential (!a) P])] =
          .mk u (ps.map .path ++ [.existential false (if a then P else N)]) :: flatten (if a then N else P) := by
        intro a N P
        rw [flatten, flattenMatches_cons, flattenConditions_paths]
        cases a <;> simp [flattenConditions, flattenMatches]
      cases e
      · exact key _ _ _ (hu ▸ hm) hm'.negatives (hf false _ _) ns hns
      · exact key _ _ _ (hu ▸ hm') hm.negatives (hf true _ _) ns hns
end

/-- Moving a positive condition last keeps a tail hanging. -/
theorem HangsTail.posLast {h : Name} {fl : List Condition} (ht : HangsTail h fl) : HangsTail h (positivesLast fl) := by
  cases ht with
  | nil => exact .nil
  | @existential _ e _ _ hm => cases e <;> exact .existential hm
  | @pair _ e _ _ _ _ hm hm' =>
    cases e
    · exact .pair hm hm'
    · exact .pair (e := false) hm' hm

/-- Each child specification hangs from what it may join, and so do its own. -/
inductive HangsProjection (givens : List Name) : List Name → Projection → Prop
  | mk {enc p} : (∀ c ∈ p.children, Hangs (childTargets givens enc) c.1) →
      (∀ c ∈ p.children, HangsProjection givens (enc ++ names c.1) c.2) → HangsProjection givens enc p

/-! ### A sorted context chain hangs -/

mutual
  theorem CtxMatches.hangs {X A ts : List Name} : ∀ {ms : List Match}, CtxMatches X A ts ms →
      ∀ C, Hangs ts (JinagaSpec.sortIn C ms)
    | _, .nil, _ => by rw [JinagaSpec.sortIn]; exact .nil
    | _, .cons (cs := cs) hany _ _ ht hr, C => by
      rw [JinagaSpec.sortIn, sortExistentials_eq]
      obtain ⟨pc, h1, h2⟩ := hany
      exact .cons ⟨pc, (List.mergeSort_perm _ _).mem_iff.2 h1, h2⟩ (ht.hangs C).posLast (hr.hangs C)

  theorem CtxTail.hangs {X : List Name} {h : Name} : ∀ {fl : List Condition}, CtxTail X h fl →
      ∀ C, HangsTail h (fl.map (sortCond C))
    | _, .nil, _ => .nil
    | _, .existential (e := b) (n := n) (ns := ns) hm, C => by
      obtain ⟨n', ns', e⟩ := sortIn_cons (C ++ (n :: ns).map (·.unknown.name)) n ns
      have := hm.hangs (C ++ (n :: ns).map (·.unknown.name))
      rw [e] at this
      show HangsTail h [Condition.existential b (JinagaSpec.sortIn (C ++ (n :: ns).map (·.unknown.name)) (n :: ns))]
      rw [e]; exact .existential this
    | _, .pair (e := b) (n := n) (ns := ns) (n' := n') (ns' := ns') hm hm', C => by
      obtain ⟨m1, ms1, e1⟩ := sortIn_cons (C ++ (n :: ns).map (·.unknown.name)) n ns
      obtain ⟨m2, ms2, e2⟩ := sortIn_cons (C ++ (n' :: ns').map (·.unknown.name)) n' ns'
      have h1 := hm.hangs (C ++ (n :: ns).map (·.unknown.name))
      have h2 := hm'.hangs (C ++ (n' :: ns').map (·.unknown.name))
      rw [e1] at h1; rw [e2] at h2
      show HangsTail h [Condition.existential b (JinagaSpec.sortIn (C ++ (n :: ns).map (·.unknown.name)) (n :: ns)),
        .existential (!b) (JinagaSpec.sortIn (C ++ (n' :: ns').map (·.unknown.name)) (n' :: ns'))]
      rw [e1, e2]; exact .pair h1 h2
end

theorem CtxProjection.hangs {gs : List Name} :
    ∀ {p : Projection} {enc : List Name}, CtxProjection gs enc p → ∀ ctx, HangsProjection gs enc (sortProjection ctx p)
  | p, enc, .mk h1 h2, ctx => .mk (fun c hc => by
      obtain ⟨c0, hc0, rfl⟩ := mem_children_sortProjection hc
      exact (h1 c0 hc0).hangs _)
    (fun c hc => by
      obtain ⟨c0, hc0, rfl⟩ := mem_children_sortProjection hc
      have := Projection.sizeOf_children hc0
      rw [names_sortIn]
      exact (h2 c0 hc0).hangs _)
termination_by p => sizeOf p

/-! ### The walk keeps every feed hooked -/

mutual
  theorem levelFeeds_hangs (R : List Name) (k : List Match → List (List Match))
      (hk : ∀ Q, Hooked [] Q → (∀ r ∈ R, r ∈ names Q) → ∀ F ∈ k Q, Hooked [] F) :
      ∀ (X P before ms : List Match) (ts : List Name), Hangs ts ms → Hooked [] P →
        (P = [] ∨ ∀ t ∈ ts, t ∈ names P) → (∀ r ∈ R, r ∈ names P ∨ r ∈ names ms) →
        ∀ F ∈ levelFeeds false k X P before ms, Hooked [] F
    | X, P, before, [], _, _, hP, _, hR, F, hF => by
      rw [levelFeeds] at hF
      exact hk P hP (fun r hr => (hR r hr).resolve_right (by simp [names])) F hF
    | X, P, before, m :: rest, ts, hc, hP, hts, hR, F, hF => by
      rw [levelFeeds] at hF
      obtain ⟨h1, h2⟩ := hc.split
      have hl := h1.hooked (A := names P) (hts.imp (fun e => by simp [e, names]) id)
      have hm : m.unknown.name ∈ names (P ++ level [m]) := by
        rw [names_append]; exact List.mem_append_right _ (hl.2 _ (by simp [names]))
      refine negFeeds_hangs (names (P ++ level [m])) _ (fun Q hQ hR' F hF => levelFeeds_hangs R k hk X Q _ rest
          [m.unknown.name] h2 hQ (.inr fun t ht => List.mem_singleton.1 ht ▸ hR' _ hm) (fun r hr => ?_) F hF)
        _ _ _ ((hooked_append _ _ _).2 ⟨hP, by simpa using hl.1⟩) (fun _ hr => hr) (fun ns hns => ?_) F hF
      · rcases hR r hr with hr | hr
        · exact .inl (hR' r (by rw [names_append]; exact List.mem_append_left _ hr))
        · rcases (by simpa [names] using hr : r = m.unknown.name ∨ r ∈ names rest) with rfl | hr
          · exact .inl (hR' _ hm)
          · exact .inr hr
      · obtain ⟨h, hh, hns⟩ := h1.negatives ns hns
        exact ⟨h, by rw [names_append, names_level]; exact List.mem_append_right _ hh, hns⟩
  termination_by _ _ _ ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  theorem negFeeds_hangs (R : List Name) (k : List Match → List (List Match))
      (hk : ∀ Q, Hooked [] Q → (∀ r ∈ R, r ∈ names Q) → ∀ F ∈ k Q, Hooked [] F) :
      ∀ (c : Cut) (Q : List Match) (negs : List (List Match)), Hooked [] Q → (∀ r ∈ R, r ∈ names Q) →
        (∀ ns ∈ negs, ∃ h ∈ names Q, Hangs [h] ns) → ∀ F ∈ negFeeds false k c Q negs, Hooked [] F
    | c, Q, [], hQ, hR, _, F, hF => by rw [negFeeds] at hF; exact hk Q hQ hR F hF
    | c, Q, ns :: rest, hQ, hR, hn, F, hF => by
      rw [negFeeds] at hF
      simp only [Bool.false_eq_true, ↓reduceIte] at hF
      obtain ⟨h, hh, hns⟩ := hn ns (List.mem_cons_self ..)
      have hE : Hooked [] (Q ++ level ns) :=
        (hooked_append _ _ _).2 ⟨hQ, by simpa using (hns.hooked (.inr fun t ht => List.mem_singleton.1 ht ▸ hh)).1⟩
      have hsub : ∀ x ∈ names Q, x ∈ names (Q ++ level ns) := fun x hx => by
        rw [names_append]; exact List.mem_append_left _ hx
      rcases List.mem_cons.mp hF with rfl | hF
      · exact hE
      rcases List.mem_append.mp hF with hF | hF
      · exact negFeeds_hangs R k hk _ _ rest ((hooked_addLast rfl).2 hQ) (by rw [names_addLast]; exact hR)
          (fun ns' h' => by rw [names_addLast]; exact hn ns' (.tail _ h')) F hF
      · obtain ⟨⟨ns', hns'⟩, -, hF⟩ := List.mem_flatMap.mp hF
        obtain ⟨h', hh', hc'⟩ := hns.negatives ns' hns'
        exact levelFeeds_hangs (R ++ names Q) _ (fun Q' hQ' hR' F hF => negFeeds_hangs R k hk _ Q' rest hQ'
            (fun r hr => hR' r (List.mem_append_left _ hr))
            (fun ns'' h'' => let ⟨x, hx, hc⟩ := hn ns'' (.tail _ h''); ⟨x, hR' x (List.mem_append_right _ hx), hc⟩) F hF)
          _ _ [] ns' [h'] hc' hE
          (.inr fun t ht => by
            rw [List.mem_singleton.1 ht, names_append, names_level]; exact List.mem_append_right _ hh')
          (fun r hr => .inl (by
            rcases List.mem_append.1 hr with hr | hr
            · exact hsub r (hR r hr)
            · exact hsub r hr)) F hF
  termination_by _ _ negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

theorem projectionFeeds_hangs (gs : List Name) :
    ∀ (p : Projection) (enc : List Name) (P : List Match), HangsProjection gs enc p → Hooked [] P →
      (∀ e ∈ enc, e ∈ names P) → (enc = [] → P = []) → ∀ F ∈ projectionFeeds false p P, Hooked [] F
  | p, enc, P, hp, hP, he, h0, F, hF => by
    rw [projectionFeeds] at hF
    simp only [List.mem_cons, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hF
    rcases hF with rfl | ⟨c, hc, hF⟩
    · exact hP
    let .mk h1 h2 := hp
    by_cases hc1 : c.1 = []
    · rw [hc1, levelFeeds] at hF
      have h2 := h2 c hc
      rw [hc1, show names [] = [] from rfl, List.append_nil] at h2
      exact projectionFeeds_hangs gs c.2 enc P h2 hP he h0 F hF
    · refine levelFeeds_hangs (enc ++ names c.1) _ (fun Q hQ hR F hF => projectionFeeds_hangs gs c.2 _ Q
          (h2 c hc) hQ hR (fun h => absurd (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).2) hc1) F hF)
        P P [] c.1 _ (h1 c hc) hP ?_ (fun r hr => (List.mem_append.1 hr).imp_left (he r)) F hF
      unfold childTargets
      split
      · exact .inl (h0 (List.isEmpty_iff.1 ‹_›))
      · exact .inr he
termination_by p => sizeOf p
decreasing_by all_goals exact Projection.sizeOf_children ‹_ ∈ _›

/-- **Every feed of a context chain, sorted and cut as written, is hooked.** -/
theorem contextChain_hooked {s : Specification} (hc : s.ContextChain) :
    ∀ F ∈ levelFeeds false (projectionFeeds false s.sortPaths.projection) [] [] [] s.sortPaths.matchList,
      Hooked [] F := fun F hF =>
  projectionFeeds_hangs _ (.composite [.specification "" s.sortPaths.matchList s.sortPaths.projection]) [] []
    (.mk (fun c hc' => by simp [Projection.children] at hc'; subst hc'; exact hc.1.hangs _)
      (fun c hc' => by
        simp [Projection.children] at hc'; subst hc'
        simp only [Specification.sortPaths, List.nil_append, names_sortIn]
        exact hc.2.hangs _))
    trivial (by simp) (fun _ => rfl) F (by rw [projectionFeeds]; simp [Projection.children, hF])

/-- **Each feed of a context chain hangs each match from an earlier one**:
every match of a feed in canonical order but the first has a path condition
joining a match before it. -/
theorem contextChain_hookedFeeds {s : Specification} (hs : s.Apart) (hc : s.ContextChain) :
    ∀ f ∈ canonFeeds s, Hooked [] f.matchList := by
  intro f hf
  rw [contextChain_canonFeeds hs hc] at hf
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hf).1
  exact contextChain_hooked hc F hF

/-- **No feed of a context chain is a product** (jinaga-spec#165, T4). -/
theorem contextChain_bridged {s : Specification} (hs : s.Apart) (hc : s.ContextChain) : Bridged s := fun f hf => by
  have hshape := buildFeedsBy_feedShape false s.sortPaths f ((contextChain_canonFeeds hs hc).subst (motive := (f ∈ ·)) hf)
  refine Hooked.linked ?_
  rw [level, flatten_shape hshape, hooked_paths]
  exact contextChain_hookedFeeds hs hc f hf

/-- **Renaming apart makes a read apart**, if its descendants are well formed
and its givens named once: `withDistinctLabels` keeps the givens, and every
descendant of what it makes is well formed and declares each label once. -/
theorem withDistinctLabels_apart {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) : (withDistinctLabels s).Apart :=
  ⟨fun d hd => (withDistinctLabels_ready hwf d hd).1, withDistinctLabels_distinct s, hg⟩

/-- **The fourth tier** (jinaga-spec#165, T4): an apart context chain's feeds
are joined, and, its path conditions sorted and cut as written, they are, key
for key, the replicator's. -/
theorem contextChain_tier {s : Specification} (ha : s.isApart = true) (hc : isContextChain s = true) :
    Bridged s ∧ (buildFeeds s.sortPaths).map Specification.readKey = (canonFeeds s).map Specification.readKey :=
  have hs := (Specification.isApart_iff s).1 ha
  have hc := (isContextChain_iff s).1 hc
  ⟨contextChain_bridged hs hc, contextChain_readKeys hs hc⟩

/-- **The fourth tier, as a client checks it**: reduce the givens'
conditions, rename apart, check `isContextChain`, sort the path conditions
(`Specification.sortPaths`) and cut the feeds as written. -/
theorem contextChain_tier_renamed {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) (hc : isContextChain (withDistinctLabels s) = true) :
    Bridged s ∧ (buildFeeds (withDistinctLabels s).sortPaths).map Specification.readKey =
      (canonFeeds s).map Specification.readKey := by
  have ha := withDistinctLabels_apart hwf hg
  have hc := (isContextChain_iff _).1 hc
  have he : canonFeeds (withDistinctLabels s) = canonFeeds s := by
    simp only [canonFeeds, Specification.inCanonOrder, withDistinctLabels_eq_self_of_wellFormed ha.1 ha.2.1]
  exact ⟨fun f hf => contextChain_bridged ha hc f (he ▸ hf), he ▸ contextChain_readKeys ha hc⟩

end JinagaSpec
