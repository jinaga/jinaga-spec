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
  hosted where it is written (`ctx_hostOf`), negative first.
* `Specification.collapse_sortPaths`: sorted, nothing collapses (a positive
  and a negative condition never share a repeat key, `repeatKey_flag`).
* `contextChain_canonFeeds`: so its feeds in canonical order are the feeds of
  it sorted, cut as written, the same list.
* `contextChainBy_hooked`, `contextChainBy_linked`: of either tier, in every
  writing, every match of a feed cut as written but the first joins a match
  before it (`Hangs`), so no feed is a product; `contextChain_hookedFeeds`
  and `contextChain_bridged` are the fourth tier's, sorted.
* `contextChain_tier`, `contextChain_tier_renamed`: both, from the Bool checks.
-/
namespace JinagaSpec

/-! ## A context-chain level, by index -/

/-- The `i`th match of a context-chain level: its path conditions told
apart, clause 3 if checked, and each existential condition's level one from
it; the first joins a target and
otherwise a target or an extra join, a later one the match before it and
nothing else. -/
theorem CtxLevel.get {several : Bool} {X A ts : List Name} : ∀ {L : List Match}, CtxLevel several X A ts L →
    ∀ i (hi : i < L.length), (pathsOf L[i].conditions).Nodup ∧
      ((several = true ∨ oneExistential true L[i].conditions = true) ∧ ∀ e ns, .existential e ns ∈ L[i].conditions →
        ns ≠ [] ∧ CtxLevel several (X ++ [L[i].unknown.name]) (X ++ [L[i].unknown.name]) [L[i].unknown.name] ns) ∧
      (i = 0 → (∃ pc ∈ pathsOf L[i].conditions, pc.labelRight ∈ ts) ∧
        ∀ pc ∈ pathsOf L[i].conditions, pc.labelRight ∈ ts ∨ pc.labelRight ∈ A) ∧
      ∀ j (hj : j + 1 = i), (∃ pc ∈ pathsOf L[i].conditions, pc.labelRight = (L[j]'(by omega)).unknown.name) ∧
        ∀ pc ∈ pathsOf L[i].conditions, pc.labelRight = (L[j]'(by omega)).unknown.name
  | _, .nil, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, .cons hany hall hnd hc hne hl _, 0, _ =>
    ⟨hnd, ⟨hc, fun e ns h => ⟨hne e ns h, hl e ns h⟩⟩, fun _ => ⟨hany, hall⟩, fun _ hj => absurd hj (by omega)⟩
  | _, .cons _ _ _ _ _ _ hr, i + 1, hi => by
    obtain ⟨h1, h2, h3, h4⟩ := CtxLevel.get hr i (by simpa using hi)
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
theorem CtxLevel.edge {several : Bool} {X A ts : List Name} {L : List Match} (h : CtxLevel several X A ts L) {a : Name} {pc : PathCondition}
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
theorem levelOrder_ctx (rank : Name → Nat) {several : Bool} {ctx X A ts : List Name} {L : List Match}
    (h : CtxLevel several X A ts L)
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
theorem ctx_hostOf {several : Bool} {X : List Name} {L : List Match} (hd : (declaredMatches L).Nodup)
    (hX : ∀ x ∈ X, x ∉ names L) {k : Nat} (hk : k < L.length)
    (ht : ∀ e ns, .existential e ns ∈ L[k].conditions →
      ns ≠ [] ∧ CtxLevel several (X ++ [L[k].unknown.name]) (X ++ [L[k].unknown.name]) [L[k].unknown.name] ns) :
    ∀ c ∈ L[k].conditions.filter (!·.isPath), JinagaSpec.hostOf L c = k := by
  have hnd : (names L).Nodup := (names_sublist L).nodup hd
  intro c hc
  obtain ⟨e, ns, rfl⟩ : ∃ e ns, c = .existential e ns := by
    cases c with
    | path => simp [Condition.isPath] at hc
    | existential e ns => exact ⟨e, ns, rfl⟩
  obtain ⟨hne, hm⟩ := ht e ns (List.mem_filter.1 hc).1
  obtain ⟨n, ns', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hall := ctx_freeLabels (e := e) hm fun _ => id
  refine Nat.le_antisymm (hostOf_le fun k' hk' hc' => ?_) (hostOf_ge hk ?_)
  · rcases List.mem_append.1 (hall _ (List.contains_iff_mem.1 hc')) with hx | hx
    · exact absurd (List.mem_map_of_mem (List.getElem_mem hk')) (hX _ hx)
    · exact Nat.le_of_eq (names_getElem_inj hnd hk' hk (List.mem_singleton.1 hx))
  · -- The first match of the condition joins the host, which it does not declare.
    have hout : L[k].unknown.name ∉ names (n :: ns') := fun hx =>
      declaredConditions_not_names hd (List.getElem_mem hk) (x := L[k].unknown.name)
        (by
          rw [declaredConditions_eq_flatMap]
          exact List.mem_flatMap.2 ⟨_, (List.mem_filter.1 hc).1, by
            rw [declared_existential]; exact (names_sublist _).subset hx⟩)
        (List.mem_map_of_mem (List.getElem_mem hk))
    cases hm with
    | cons hany _ _ _ _ _ _ =>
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
    (h : CtxLevel false X A ts L) (hd : (declaredMatches L).Nodup) (hX : ∀ x ∈ X, x ∉ names L)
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
    have hh := ctx_hostOf hd hX hk (h.get k hk).2.1.2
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
  have hsort : ((L[i].conditions.filter (!·.isPath)).map (sortCond C)).mergeSort
      (fun a b => condSortKey rank C a ≤ condSortKey rank C b) = positivesLast ((L[i].conditions.filter (!·.isPath)).map (sortCond C)) := by
    rcases tail_shape ht.1 with h | ⟨e, _, h⟩ | ⟨e, _, _, h⟩ <;>
      rw [h]
    · simp [positivesLast]
    · cases e <;> simp [positivesLast, List.filter_cons, sortCond]
    · cases e <;> simp [mergeSort_pair, condSortKey, positivesLast, List.filter_cons, sortCond, List.cons_le_cons_iff]
  simp only [arrange, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, homed_mapConds hg, hhomed, hhost',
    hsort, sortedPaths, sortExistentials_eq, Match.unknown_mk]

/-! ## A context chain in canonical order is its path conditions sorted -/

/-- **A context-chain level in canonical order is its path conditions
sorted**, at every depth, whatever the labelling: in a context that holds its
targets, extra joins and context, and none of its labels. -/
theorem canonLevel_ctx (rank : Name → Nat) : ∀ {ctx X A ts : List Name} {ms : List Match}, CtxLevel false X A ts ms →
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
      obtain ⟨-, ⟨-, ht⟩, -, -⟩ := (h.get k hk)
      cases c with
      | path => rfl
      | existential e ns =>
        have hmem : Condition.existential e ns ∈ existentials ms := mem_existentials.2 ⟨_, hm, hc, rfl⟩
        have hm' := (ht e ns hc).2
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

theorem orderedNames_ctx (rank : Name → Nat) {several : Bool} {ctx X A ts : List Name} {L : List Match}
    (h : CtxLevel several X A ts L)
    (hnd : (names L).Nodup) (hin : ∀ t, t ∈ ts ∨ t ∈ A → t ∈ ctx) (hctx : ∀ x ∈ names L, x ∉ ctx) :
    orderedNames rank ctx L = names L := by
  rw [orderedNames, levelOrder_ctx rank h hnd (fun t ht => hin t (.inl ht)) (fun t ht => hin t (.inr ht)) hctx,
    permuteBy, filterMap_range_getElem?]; rfl

theorem Projection.mem_children_tail {c : Component} {cs : List Component} {d : List Match × Projection}
    (hd : d ∈ (Projection.composite cs).children) : d ∈ (Projection.composite (c :: cs)).children := by
  cases c <;> simp_all [Projection.children]

theorem EachChild.tail {P : List Name → List Match → Prop} {enc : List Name} {c : Component} {cs : List Component}
    (h : EachChild P enc (.composite (c :: cs))) : EachChild P enc (.composite cs) := by
  let .mk h1 h2 := h
  exact .mk (fun d hd => h1 d (Projection.mem_children_tail hd)) (fun d hd => h2 d (Projection.mem_children_tail hd))

mutual
  /-- **A context chain's child specifications in canonical order are their
  path conditions sorted**, in a context that holds the givens and the
  enclosing unknowns, and none of their labels. -/
  theorem canonProjection_ctx (rank : Name → Nat) (gs : List Name) :
      ∀ (p : Projection) {ctx enc : List Name}, EachChild (fun enc ms => CtxLevel false (gs ++ enc) (gs ++ enc) (childTargets gs enc) ms) enc p → (∀ t ∈ gs, t ∈ ctx) → (∀ t ∈ enc, t ∈ ctx) →
        (∀ c ∈ p.children, ∀ y ∈ c.2.paths, ApartFrom ctx (c.1 ++ y.1)) →
        canonProjection rank ctx p = sortProjection ctx p
    | .fact _, _, _, _, _, _, _ => rfl
    | .composite cs, _, _, h, hg, he, hf => congrArg _ (canonComponents_ctx rank gs cs h hg he hf)

  theorem canonComponents_ctx (rank : Name → Nat) (gs : List Name) :
      ∀ (cs : List Component) {ctx enc : List Name}, EachChild (fun enc ms => CtxLevel false (gs ++ enc) (gs ++ enc) (childTargets gs enc) ms) enc (.composite cs) → (∀ t ∈ gs, t ∈ ctx) →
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

/-- Sorting a match's conditions keeps how many existential conditions of
each polarity it has. -/
theorem polarCount_sorted (C : List Name) (cs : List Condition) (e : Bool) :
    polarCount e (sortedPaths C cs ++ positivesLast (sortExistentials C cs)) = polarCount e cs := by
  have h0 : (sortedPaths C cs).filter (fun c => !c.isPath && c.isPositive == e) = [] :=
    List.filter_eq_nil_iff.2 fun c hc => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; simp [Condition.isPath]
  rw [polarCount, polarCount, List.filter_append, List.length_append, h0, ((positivesLast_perm _).filter _).length_eq,
    sortExistentials_eq, List.filter_map, List.length_map, List.filter_filter, List.length_nil, Nat.zero_add]
  congr 1
  exact List.filter_congr fun c _ => by cases c <;> simp [sortCond, Condition.isPath, Condition.isPositive]

/-- An existential condition of a match sorted is one of the match's, its
level sorted. -/
theorem mem_sorted_existential {C : List Name} {cs : List Condition} {e : Bool} {ns : List Match}
    (h : .existential e ns ∈ sortedPaths C cs ++ positivesLast (sortExistentials C cs)) :
    ∃ ns₀, .existential e ns₀ ∈ cs ∧ ns = sortIn (C ++ ns₀.map (·.unknown.name)) ns₀ := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨_, -, h⟩ := List.mem_map.1 h; cases h
  · rw [(positivesLast_perm _).mem_iff, sortExistentials_eq] at h
    obtain ⟨c, hc, he⟩ := List.mem_map.1 h
    cases c with
    | path => simp [Condition.isPath] at hc
    | existential e' ns₀ =>
      simp only [sortCond, Condition.existential.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨ns₀, (List.mem_filter.1 hc).1, rfl⟩

/-- **Sorted, a context-chain level is one still**, of either tier. -/
theorem CtxLevel.sortIn {several : Bool} {X A ts : List Name} {ms : List Match} (h : CtxLevel several X A ts ms) :
    ∀ C, CtxLevel several X A ts (JinagaSpec.sortIn C ms) := by
  induction h with
  | nil => intro C; rw [JinagaSpec.sortIn]; exact .nil
  | @cons _ _ _ _ cs _ hany hall hnd hc hne _ _ ihe ihr =>
    intro C
    have hp := pathsOf_sorted_perm C cs
    rw [JinagaSpec.sortIn]
    refine .cons ?_ (fun pc h => hall pc (hp.mem_iff.1 h)) (hp.nodup_iff.2 hnd)
      (by simpa only [oneExistential, ite_true, polarCount_sorted] using hc) (fun e ns h => ?_) (fun e ns h => ?_) (ihr C)
    · obtain ⟨pc, h1, h2⟩ := hany; exact ⟨pc, hp.mem_iff.2 h1, h2⟩
    · obtain ⟨ns₀, h0, rfl⟩ := mem_sorted_existential h
      intro h'
      have := names_sortIn (C ++ ns₀.map (·.unknown.name)) ns₀
      rw [h'] at this
      exact hne e ns₀ h0 (List.map_eq_nil_iff.1 this.symm)
    · obtain ⟨ns₀, h0, rfl⟩ := mem_sorted_existential h
      exact ihe e ns₀ h0 _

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
theorem EachChild.sort {several : Bool} {gs : List Name} : ∀ {p : Projection} {enc : List Name},
    EachChild (fun enc ms => CtxLevel several (gs ++ enc) (gs ++ enc) (childTargets gs enc) ms) enc p → ∀ ctx, EachChild (fun enc ms => CtxLevel several (gs ++ enc) (gs ++ enc) (childTargets gs enc) ms) enc (sortProjection ctx p)
  | p, enc, .mk h1 h2, ctx => .mk (fun c hc => by
      obtain ⟨c0, hc0, rfl⟩ := mem_children_sortProjection hc
      exact CtxLevel.sortIn (h1 c0 hc0) _)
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
  refine ⟨CtxLevel.sortIn hc.1 _, ?_⟩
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

/-- A sorted context-chain level repeats no condition on a match: its path
conditions are told apart, and it has at most one existential condition of
each polarity. -/
theorem CtxLevel.collapse {X A ts : List Name} {ms : List Match} (h : CtxLevel false X A ts ms) :
    ∀ C L, collapseMatches L (JinagaSpec.sortIn C ms) = JinagaSpec.sortIn C ms := by
  induction h with
  | nil => intro C L; rw [JinagaSpec.sortIn, collapseMatches]
  | @cons _ _ _ u cs _ _ _ hnd hc _ _ _ ihe ihr =>
    intro C L
    rw [JinagaSpec.sortIn, collapseMatches_cons, ihr]
    have hSE : sortExistentials C cs = (cs.filter (!·.isPath)).map (sortCond C) := sortExistentials_eq C cs
    have hmap : (sortedPaths C cs ++ positivesLast (sortExistentials C cs)).map (collapseCondition (u :: L)) =
        sortedPaths C cs ++ positivesLast (sortExistentials C cs) := by
      rw [List.map_append]
      congr 1
      · rw [sortedPaths, List.map_map]; rfl
      · refine (List.map_congr_left fun c hc => ?_).trans (List.map_id _)
        rw [(positivesLast_perm _).mem_iff, hSE] at hc
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
        cases c0 with
        | path => simp [Condition.isPath] at hc0
        | existential e ns => simp only [sortCond, collapseCondition, ihe e ns (List.mem_filter.1 hc0).1, id]
    rw [hmap, firstOfKeys_of_distinct _ (by simp)]
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [sortedPaths, List.pairwise_map]
      exact ((List.mergeSort_perm _ _).nodup_iff.2 hnd).imp fun hne e => hne (by simpa [repeatKey] using e)
    · rw [hSE]
      rcases tail_shape hc with h | ⟨e, _, h⟩ | ⟨e, _, _, h⟩ <;>
        rw [h]
      · simp [positivesLast]
      · cases e <;> simp [positivesLast, List.filter_cons, sortCond]
      · cases e <;> simp [positivesLast, List.filter_cons, sortCond] <;> exact repeatKey_flag _ false _ _
    · intro a ha b hb e
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
      rw [(positivesLast_perm _).mem_iff, hSE] at hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      cases c with
      | path => simp [Condition.isPath] at hc
      | existential => simp [repeatKey, sortCond] at e

mutual
  theorem collapseProjection_ctx (gs : List Name) :
      ∀ (p : Projection) (L : List Label) {enc : List Name}, EachChild (fun enc ms => CtxLevel false (gs ++ enc) (gs ++ enc) (childTargets gs enc) ms) enc p → ∀ ctx,
        collapseProjection L (sortProjection ctx p) = sortProjection ctx p
    | .fact _, _, _, _, _ => rfl
    | .composite cs, L, _, h, ctx => congrArg _ (collapseComponents_ctx gs cs L h ctx)

  theorem collapseComponents_ctx (gs : List Name) :
      ∀ (cs : List Component) (L : List Label) {enc : List Name}, EachChild (fun enc ms => CtxLevel false (gs ++ enc) (gs ++ enc) (childTargets gs enc) ms) enc (.composite cs) → ∀ ctx,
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
  simp only [Specification.collapse, Specification.sortPaths, CtxLevel.collapse hc.1, collapseProjection_ctx _ _ _ hc.2]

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

/-- **Each match hangs from one before it**: as `Hooked`, each match of a
level has a path condition joining one of `ts` or a match before it in the
level, the first free when `ts` is empty; and any number of existential
conditions, of either polarity, written anywhere among its conditions, each
with a level that hangs from the match. Every level of a tier is one
(`LevelBy.hangs`), however its conditions are written. -/
inductive Hangs : List Name → List Match → Prop
  | nil {ts} : Hangs ts []
  | cons {ts u cs ms} : (ts = [] ∨ ∃ pc, .path pc ∈ cs ∧ pc.labelRight ∈ ts) →
      (∀ e ns, .existential e ns ∈ cs → Hangs (ts ++ [u.name]) ns) → Hangs (ts ++ [u.name]) ms →
      Hangs ts (.mk u cs :: ms)

theorem Hangs.split {ts : List Name} {m : Match} {rest : List Match} (h : Hangs ts (m :: rest)) :
    Hangs ts [m] ∧ Hangs (ts ++ [m.unknown.name]) rest := by
  cases h with
  | cons hpc ht hr => exact ⟨.cons hpc ht .nil, hr⟩

/-- Flattening keeps a match's conditions but its positive ones. -/
theorem mem_flattenConditions_keep {c : Condition} {cs : List Condition} :
    c ∈ (flattenConditions (fun _ => true) cs).1 ↔ c ∈ cs ∧ c.isPositive = false := by
  simp [flattenConditions_eq]

/-- What a match's positive conditions lift into its level, each condition's
level hung from the match: hooked after any labels holding the match. -/
theorem lifted_hooked {S : List Name} : ∀ {cs : List Condition},
    (∀ e ns, .existential e ns ∈ cs → ∀ A : List Name, (∀ t ∈ S, t ∈ A) → Hooked A (level ns)) →
    ∀ A : List Name, (∀ t ∈ S, t ∈ A) → Hooked A ((flattenConditions (fun _ => true) cs).2.map Match.paths)
  | [], _, _, _ => by simp [flattenConditions, Hooked]
  | c :: cs, ih, A, hA => by
    rw [flattenConditions_cons]
    have ih' := lifted_hooked (cs := cs) fun e ns hm => ih e ns (.tail _ hm)
    cases c with
    | path => exact ih' A hA
    | existential e ms =>
      cases e
      · exact ih' A hA
      · rw [List.map_append, hooked_append]
        exact ⟨ih _ _ (.head _) A hA, ih' _ fun t ht => List.mem_append_left _ (hA t ht)⟩

/-- The negative conditions in what a match's positive conditions lift into its
level are those of their levels, each hung from one of their matches. -/
theorem lifted_negatives {S : List Name} : ∀ {cs : List Condition},
    (∀ e ns, .existential e ns ∈ cs → ∀ ns' ∈ negativesOf ns,
      ∃ T, T ≠ [] ∧ (∀ t ∈ T, t ∈ S ∨ t ∈ names (flatten ns)) ∧ Hangs T ns') →
    ∀ ns' ∈ (flattenConditions (fun _ => true) cs).2.flatMap Match.negatives,
      ∃ T, T ≠ [] ∧ (∀ t ∈ T, t ∈ S ∨ t ∈ names (flattenConditions (fun _ => true) cs).2) ∧ Hangs T ns'
  | [], _ => by simp [flattenConditions]
  | c :: cs, ih => by
    rw [flattenConditions_cons]
    have ih' := lifted_negatives (cs := cs) fun e ns hm => ih e ns (.tail _ hm)
    cases c with
    | path => exact ih'
    | existential e ms =>
      cases e
      · exact ih'
      · intro ns' hns
        rw [List.flatMap_append] at hns
        rw [names_append]
        rcases List.mem_append.1 hns with hns | hns
        · obtain ⟨T, hT, hS, hc⟩ := ih _ _ (.head _) ns' hns
          exact ⟨T, hT, fun t ht => (hS t ht).imp_right (List.mem_append_left _), hc⟩
        · obtain ⟨T, hT, hS, hc⟩ := ih' ns' hns
          exact ⟨T, hT, fun t ht => (hS t ht).imp_right (List.mem_append_right _), hc⟩

theorem level_single (u : Label) (cs : List Condition) : level [.mk u cs] =
    .mk u ((flattenConditions (fun _ => true) cs).1.filter (·.isPath)) ::
      (flattenConditions (fun _ => true) cs).2.map Match.paths := by
  simp [level, flatten, flattenMatches_cons, flattenMatches, Match.paths]

/-- **A level that hangs is hooked** after any labels holding its targets,
none if it has none. -/
theorem Hangs.hooked {ts : List Name} {ms : List Match} (h : Hangs ts ms) :
    ∀ {A : List Name}, (ts = [] → A = []) → (∀ t ∈ ts, t ∈ A) → Hooked A (level ms) := by
  induction h with
  | nil => intro _ _ _; simp [level, flatten, flattenMatches, Hooked]
  | @cons ts u cs rest hpc _ _ ihe ihr =>
    intro A h0 hA
    rw [show Match.mk u cs :: rest = [Match.mk u cs] ++ rest from rfl, level_append, level_single,
      List.cons_append, Hooked]
    have hts : ∀ t ∈ ts ++ [u.name], t ∈ A ++ [u.name] := fun t ht =>
      (List.mem_append.1 ht).elim (fun ht => List.mem_append_left _ (hA t ht)) (List.mem_append_right _)
    exact ⟨hpc.imp h0 fun ⟨pc, hpc, ht⟩ => ⟨pc, List.mem_filter.2 ⟨mem_flattenConditions_keep.2 ⟨hpc, rfl⟩, rfl⟩, hA _ ht⟩,
      (hooked_append _ _ _).2 ⟨lifted_hooked (fun e ns hm A hA => ihe e ns hm (by simp) hA) _ hts,
        ihr (by simp) fun t ht => List.mem_append_left _ (hts t ht)⟩⟩

/-- **Each negative condition of a level that hangs hangs from one of its
matches.** -/
theorem Hangs.negatives {ts : List Name} {ms : List Match} (h : Hangs ts ms) :
    ∀ ns ∈ negativesOf ms, ∃ T, T ≠ [] ∧ (∀ t ∈ T, t ∈ ts ∨ t ∈ names (flatten ms)) ∧ Hangs T ns := by
  induction h with
  | nil => simp [negativesOf, flatten, flattenMatches]
  | @cons ts u cs rest _ he _ ihe ihr =>
    intro ns hns
    rw [show Match.mk u cs :: rest = [Match.mk u cs] ++ rest from rfl, flatten_append, names_append]
    rw [show Match.mk u cs :: rest = [Match.mk u cs] ++ rest from rfl, negativesOf_append, negativesOf] at hns
    simp only [flatten, flattenMatches_cons, flattenMatches, List.append_nil] at hns ⊢
    have key : ∀ t, t ∈ ts ++ [u.name] ∨ t ∈ names (flattenConditions (fun _ => true) cs).2 ∨
        t ∈ names (flattenMatches (fun _ => true) rest) → t ∈ ts ∨
          t ∈ names (Match.mk u (flattenConditions (fun _ => true) cs).1 :: (flattenConditions (fun _ => true) cs).2) ++
            names (flattenMatches (fun _ => true) rest) := fun t h => by
      simp only [names, List.map_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with (h | h) | h | h <;> simp [h]
    rcases List.mem_append.1 hns with hns | hns
    · rw [List.flatMap_cons, List.mem_append] at hns
      rcases hns with hns | hns
      · obtain ⟨c, hc, hns⟩ := List.mem_filterMap.1 hns
        obtain ⟨hc, -⟩ := mem_flattenConditions_keep.1 hc
        refine ⟨ts ++ [u.name], by simp, fun t ht => key t (.inl ht), ?_⟩
        rcases c with _ | ⟨_ | _, ns'⟩ <;> simp at hns
        exact hns ▸ he _ _ hc
      · obtain ⟨T, hT, hS, hc⟩ := lifted_negatives ihe ns hns
        exact ⟨T, hT, fun t ht => key t ((hS t ht).imp_right .inl), hc⟩
    · obtain ⟨T, hT, hS, hc⟩ := ihr ns hns
      exact ⟨T, hT, fun t ht => key t ((hS t ht).imp_right .inr), hc⟩

/-- **A level of a tier hangs** from `T`, however its conditions are written,
if `T` holds its targets, or is empty, and the earlier matches its extra
joins hold past its context. -/
theorem LevelBy.hangs {several forks : Bool} {X A ts : List Name} {ms : List Match} (h : LevelBy several forks X A ts ms) :
    ∀ {T : List Name}, (T = [] ∨ ∀ t ∈ ts, t ∈ T) → (∀ x ∈ A.drop X.length, x ∈ T) → Hangs T ms := by
  induction h with
  | nil => exact fun _ _ => .nil
  | @cons X A ts u cs ms hany _ _ _ _ _ _ ihe ihr =>
    intro T hT hA
    obtain ⟨pc, hpc, ht⟩ := hany
    have hd : ∀ x ∈ (A ++ [u.name]).drop X.length, x ∈ T ++ [u.name] := fun x hx => by
      rw [List.drop_append, List.mem_append] at hx
      exact List.mem_append.2 (hx.imp (hA x) List.mem_of_mem_drop)
    refine .cons (hT.imp_right fun hT => ⟨pc, mem_pathsOf.1 hpc, hT _ ht⟩)
      (fun e ns hm => ihe e ns hm (.inr fun _ => List.mem_append_right _) ?_) (ihr (.inr ?_) ?_) <;> cases forks
    · simp
    · exact hd
    · exact fun t ht => List.mem_append_right _ ht
    · exact hd
    · simp
    · exact hd

/-! ### The walk keeps every feed hooked -/

mutual
  theorem levelFeeds_hangs (R : List Name) (k : List Match → List (List Match))
      (hk : ∀ Q, Hooked [] Q → (∀ r ∈ R, r ∈ names Q) → ∀ F ∈ k Q, Hooked [] F) :
      ∀ (X P before ms : List Match) (ts : List Name), Hangs ts ms → Hooked [] P →
        (ts = [] → P = []) → (∀ t ∈ ts, t ∈ names P) → (∀ r ∈ R, r ∈ names P ∨ r ∈ names ms) →
        ∀ F ∈ levelFeeds false k X P before ms, Hooked [] F
    | X, P, before, [], _, _, hP, _, _, hR, F, hF => by
      rw [levelFeeds] at hF
      exact hk P hP (fun r hr => (hR r hr).resolve_right (by simp [names])) F hF
    | X, P, before, m :: rest, ts, hc, hP, h0, hts, hR, F, hF => by
      rw [levelFeeds] at hF
      obtain ⟨h1, h2⟩ := hc.split
      have hl := h1.hooked (A := names P) (fun e => by simp [h0 e, names]) hts
      have hm : m.unknown.name ∈ names (P ++ level [m]) := by
        rw [names_append, names_level]; exact List.mem_append_right _ (mem_names_flatten (by simp [names]))
      refine negFeeds_hangs (names (P ++ level [m])) _ (fun Q hQ hR' F hF => levelFeeds_hangs R k hk X Q _ rest
          _ h2 hQ (by simp) (fun t ht => ?_) (fun r hr => ?_) F hF)
        _ _ _ ((hooked_append _ _ _).2 ⟨hP, by simpa using hl⟩) (fun _ hr => hr) (fun ns hns => ?_) F hF
      · rcases List.mem_append.1 ht with ht | ht
        · exact hR' t (by rw [names_append]; exact List.mem_append_left _ (hts t ht))
        · exact List.mem_singleton.1 ht ▸ hR' _ hm
      · rcases hR r hr with hr | hr
        · exact .inl (hR' r (by rw [names_append]; exact List.mem_append_left _ hr))
        · rcases (by simpa [names] using hr : r = m.unknown.name ∨ r ∈ names rest) with rfl | hr
          · exact .inl (hR' _ hm)
          · exact .inr hr
      · obtain ⟨T, hT, hTm, hns⟩ := h1.negatives ns hns
        refine ⟨T, hT, fun t ht => ?_, hns⟩
        rw [names_append, names_level]
        exact (hTm t ht).elim (fun h => List.mem_append_left _ (hts t h)) (List.mem_append_right _)
  termination_by _ _ _ ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  theorem negFeeds_hangs (R : List Name) (k : List Match → List (List Match))
      (hk : ∀ Q, Hooked [] Q → (∀ r ∈ R, r ∈ names Q) → ∀ F ∈ k Q, Hooked [] F) :
      ∀ (c : Cut) (Q : List Match) (negs : List (List Match)), Hooked [] Q → (∀ r ∈ R, r ∈ names Q) →
        (∀ ns ∈ negs, ∃ T, T ≠ [] ∧ (∀ t ∈ T, t ∈ names Q) ∧ Hangs T ns) →
        ∀ F ∈ negFeeds false k c Q negs, Hooked [] F
    | c, Q, [], hQ, hR, _, F, hF => by rw [negFeeds] at hF; exact hk Q hQ hR F hF
    | c, Q, ns :: rest, hQ, hR, hn, F, hF => by
      rw [negFeeds] at hF
      simp only [Bool.false_eq_true, ↓reduceIte] at hF
      obtain ⟨T, hT, hTQ, hns⟩ := hn ns (List.mem_cons_self ..)
      have hE : Hooked [] (Q ++ level ns) :=
        (hooked_append _ _ _).2 ⟨hQ, by simpa using hns.hooked (fun e => absurd e hT) hTQ⟩
      have hsub : ∀ x ∈ names Q, x ∈ names (Q ++ level ns) := fun x hx => by
        rw [names_append]; exact List.mem_append_left _ hx
      rcases List.mem_cons.mp hF with rfl | hF
      · exact hE
      rcases List.mem_append.mp hF with hF | hF
      · exact negFeeds_hangs R k hk _ _ rest ((hooked_addLast rfl).2 hQ) (by rw [names_addLast]; exact hR)
          (fun ns' h' => by rw [names_addLast]; exact hn ns' (.tail _ h')) F hF
      · obtain ⟨⟨ns', hns'⟩, -, hF⟩ := List.mem_flatMap.mp hF
        obtain ⟨T', hT', hT'm, hc'⟩ := hns.negatives ns' hns'
        exact levelFeeds_hangs (R ++ names Q) _ (fun Q' hQ' hR' F hF => negFeeds_hangs R k hk _ Q' rest hQ'
            (fun r hr => hR' r (List.mem_append_left _ hr))
            (fun ns'' h'' => let ⟨T, hT, hTQ, hc⟩ := hn ns'' (.tail _ h'')
              ⟨T, hT, fun t ht => hR' t (List.mem_append_right _ (hTQ t ht)), hc⟩) F hF)
          _ _ [] ns' T' hc' hE (fun e => absurd e hT') (fun t ht => by
            rw [names_append, names_level]
            exact (hT'm t ht).elim (fun h => List.mem_append_left _ (hTQ t h)) (List.mem_append_right _))
          (fun r hr => .inl (by
            rcases List.mem_append.1 hr with hr | hr
            · exact hsub r (hR r hr)
            · exact hsub r hr)) F hF
  termination_by _ _ negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

theorem projectionFeeds_hangs :
    ∀ (p : Projection) (enc : List Name) (P : List Match), EachChild Hangs enc p → Hooked [] P →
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
      rw [hc1, List.map_nil, List.append_nil] at h2
      exact projectionFeeds_hangs c.2 enc P h2 hP he h0 F hF
    · refine levelFeeds_hangs (enc ++ names c.1) _ (fun Q hQ hR F hF => projectionFeeds_hangs c.2 _ Q
          (h2 c hc) hQ hR (fun h => absurd (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).2) hc1) F hF)
        P P [] c.1 _ (h1 c hc) hP h0 he (fun r hr => (List.mem_append.1 hr).imp_left (he r)) F hF
termination_by p => sizeOf p
decreasing_by all_goals exact Projection.sizeOf_children ‹_ ∈ _›

/-- **Every level of a tier hangs**: its matches from nothing (the first is
free), and each child specification from the unknowns enclosing it. -/
theorem Specification.TierBy.hangs {several forks : Bool} {s : Specification} (hc : s.TierBy several forks) :
    Hangs [] s.matchList ∧ EachChild Hangs (s.matchList.map (·.unknown.name)) s.projection :=
  ⟨hc.1.hangs (.inl rfl) (by simp [List.drop_eq_nil_of_le]), hc.2.imp fun enc _ h => h.hangs (by
    unfold childTargets; split
    · exact .inl (List.isEmpty_iff.1 ‹_›)
    · exact .inr fun _ => id) (by cases forks <;> simp [List.drop_eq_nil_of_le])⟩

/-- **Every feed of a tier, cut as written, hangs each match from an earlier
one**, however its conditions are written: every match but the first has a
path condition joining a match before it. -/
theorem tierBy_walk_hooked {several forks : Bool} {s : Specification} (hc : s.TierBy several forks) :
    ∀ F ∈ levelFeeds false (projectionFeeds false s.projection) [] [] [] s.matchList, Hooked [] F := fun F hF =>
  projectionFeeds_hangs (.composite [.specification "" s.matchList s.projection]) [] []
    (.mk (fun c hc' => by simp [Projection.children] at hc'; subst hc'; exact hc.hangs.1)
      (fun c hc' => by simp [Projection.children] at hc'; subst hc'; exact hc.hangs.2))
    trivial (by simp) (fun _ => rfl) F (by rw [projectionFeeds]; simp [Projection.children, hF])

theorem tierBy_hooked {several forks : Bool} {s : Specification} (hc : s.TierBy several forks) :
    ∀ f ∈ buildFeeds s, Hooked [] f.matchList := fun f hf => by
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hf).1
  exact tierBy_walk_hooked hc F hF

/-- **No feed of a tier, cut as written, is a product** (jinaga-spec#165, T5
and T6): with any number of existential conditions on a match, written in any
order, and forks. -/
theorem tierBy_linked {several forks : Bool} {s : Specification} (hc : s.TierBy several forks) :
    ∀ f ∈ buildFeeds s, Linked (level f.matchList) := fun f hf => by
  refine Hooked.linked ?_
  rw [level, flatten_shape (buildFeedsBy_feedShape false s f hf), hooked_paths]
  exact tierBy_hooked hc f hf

/-- **Every feed of a context chain, cut as written, hangs each match from an
earlier one**, of either tier, however its conditions are written. -/
theorem contextChainBy_hooked {several : Bool} {s : Specification} (hc : s.ContextChainBy several) :
    ∀ f ∈ buildFeeds s, Hooked [] f.matchList := tierBy_hooked hc

/-- **No feed of a context chain, cut as written, is a product** (jinaga-spec#165,
T5): of either tier, with any number of existential conditions on a match,
written in any order. -/
theorem contextChainBy_linked {several : Bool} {s : Specification} (hc : s.ContextChainBy several) :
    ∀ f ∈ buildFeeds s, Linked (level f.matchList) := tierBy_linked hc

/-- **Each feed of a context chain hangs each match from an earlier one**:
every match of a feed in canonical order but the first has a path condition
joining a match before it. -/
theorem contextChain_hookedFeeds {s : Specification} (hs : s.Apart) (hc : s.ContextChain) :
    ∀ f ∈ canonFeeds s, Hooked [] f.matchList := by
  rw [contextChain_canonFeeds hs hc]; exact contextChainBy_hooked hc.sortPaths.several

/-- **No feed of a context chain is a product** (jinaga-spec#165, T4). -/
theorem contextChain_bridged {s : Specification} (hs : s.Apart) (hc : s.ContextChain) : Bridged s := by
  intro f hf
  rw [contextChain_canonFeeds hs hc] at hf
  exact contextChainBy_linked hc.sortPaths.several f hf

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
