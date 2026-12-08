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
  have hsort : ∀ {l : List Condition}, CtxTail X L[i].unknown.name l → ∀ {r : Condition → Condition → Bool},
      (l.map (sortCond C)).mergeSort r = l.map (sortCond C) := fun ht => by cases ht <;> simp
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
        generalize ms[k].conditions.filter (!·.isPath) = fl at ht hf
        cases ht with
        | nil => simp at hf
        | existential hm' =>
          obtain ⟨rfl, rfl⟩ := Condition.existential.inj (List.mem_singleton.1 hf)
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

theorem orderedNames_ctx (rank : Name → Nat) {ctx X A ts : List Name} {L : List Match} (h : CtxMatches X A ts L)
    (hnd : (names L).Nodup) (hin : ∀ t, t ∈ ts ∨ t ∈ A → t ∈ ctx) (hctx : ∀ x ∈ names L, x ∉ ctx) :
    orderedNames rank ctx L = names L := by
  rw [orderedNames, levelOrder_ctx rank h hnd (fun t ht => hin t (.inl ht)) (fun t ht => hin t (.inr ht)) hctx,
    permuteBy, filterMap_range_getElem?]; rfl

theorem CtxProjection.tail {gs enc : List Name} {c : Component} {cs : List Component}
    (h : CtxProjection gs enc (.composite (c :: cs))) : CtxProjection gs enc (.composite cs) := by
  have hsub : ∀ d ∈ (Projection.composite cs).children, d ∈ (Projection.composite (c :: cs)).children := fun d hd => by
    cases c <;> simp_all [Projection.children]
  let .mk h1 h2 := h
  exact .mk (fun d hd => h1 d (hsub d hd)) (fun d hd => h2 d (hsub d hd))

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
theorem canonBy_contextChain (rank : Name → Nat) {s : Specification} (hs : s.Apart) (hc : s.ContextChain) :
    canonBy rank s = s.sortPaths := by
  have hf : ∀ x ∈ s.projection.paths, ApartFrom (s.given.map (·.name)) (s.matchList ++ x.1) := fun x hx => by
    have hd : ({ given := s.given, matchList := s.matchList ++ x.1, projection := x.2 } : Specification) ∈ s.descendants :=
      List.mem_map_of_mem hx
    exact ⟨hs.2.1 _ hd, wellNamed_declared _ _ (hs.1 _ hd).wellNamed⟩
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
    (sortedPaths C cs ++ sortExistentials C cs).filter (!·.isPath) = (cs.filter (!·.isPath)).map (sortCond C) := by
  rw [List.filter_append, List.filter_eq_nil_iff.2 (fun c hc => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; simp [Condition.isPath]),
    List.filter_eq_self.2 (fun d hd => by
      rw [sortExistentials_eq] at hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
      simpa [(keeps_sortCond C).isPath] using (List.mem_filter.1 hc).2), sortExistentials_eq, List.nil_append]

theorem pathsOf_sorted_perm (C : List Name) (cs : List Condition) :
    (pathsOf (sortedPaths C cs ++ sortExistentials C cs)).Perm (pathsOf cs) := by
  rw [pathsOf_append, pathsOf_sortedPaths, pathsOf_sortExistentials, List.append_nil]
  exact List.mergeSort_perm _ _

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
      · rw [filter_sorted]; exact ht.sortIn C

  theorem CtxTail.sortIn {X : List Name} {h : Name} : ∀ {fl : List Condition}, CtxTail X h fl →
      ∀ C, CtxTail X h (fl.map (sortCond C))
    | _, .nil, _ => .nil
    | _, .existential (e := b) (n := n) (ns := ns) hm, C => by
      obtain ⟨n', ns', e⟩ := sortIn_cons (C ++ (n :: ns).map (·.unknown.name)) n ns
      have := hm.sortIn (C ++ (n :: ns).map (·.unknown.name))
      rw [e] at this
      show CtxTail X h [Condition.existential b (JinagaSpec.sortIn (C ++ (n :: ns).map (·.unknown.name)) (n :: ns))]
      rw [e]; exact .existential this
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
    have hp : sortedPaths C (sortedPaths C cs ++ sortExistentials C cs) = sortedPaths C cs := by
      rw [sortedPaths, pathsOf_append, pathsOf_sortedPaths, pathsOf_sortExistentials, List.append_nil,
        mergeSort_pathSortKey_idem]; rfl
    rw [hp, sortExistentials_eq, filter_sorted, List.map_map, sortExistentials_eq]
    refine congrArg _ (List.map_congr_left fun c hc => ?_)
    cases c with
    | path => rfl
    | existential e ns =>
      have hc' := (List.mem_filter.1 hc).1
      simp only [Function.comp, sortCond, names_sortIn, Condition.existential.injEq, true_and]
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

mutual
  /-- A sorted context-chain level repeats no condition on a match: its path
  conditions are told apart, and it has at most one existential condition. -/
  theorem CtxMatches.collapse {X A ts : List Name} : ∀ {ms : List Match}, CtxMatches X A ts ms →
      ∀ C L, collapseMatches L (JinagaSpec.sortIn C ms) = JinagaSpec.sortIn C ms
    | _, .nil, _, _ => by rw [JinagaSpec.sortIn, collapseMatches]
    | _, .cons (u := u) (cs := cs) _ _ hnd ht hr, C, L => by
      rw [JinagaSpec.sortIn, collapseMatches_cons, hr.collapse]
      have hSE : sortExistentials C cs = (cs.filter (!·.isPath)).map (sortCond C) := sortExistentials_eq C cs
      have hmap : (sortedPaths C cs ++ sortExistentials C cs).map (collapseCondition (u :: L)) =
          sortedPaths C cs ++ sortExistentials C cs := by
        rw [List.map_append, hSE, ht.collapse C (u :: L)]
        congr 1
        rw [sortedPaths, List.map_map]; rfl
      rw [hmap, firstOfKeys_of_distinct _ (by simp)]
      rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [sortedPaths, List.pairwise_map]
        exact ((List.mergeSort_perm _ _).nodup_iff.2 hnd).imp fun hne e => hne (by simpa [repeatKey] using e)
      · rw [hSE, List.pairwise_map]
        generalize cs.filter (!·.isPath) = fl at ht
        cases ht <;> simp
      · intro a ha b hb e
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
        rw [hSE] at hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        cases c with
        | path => simp [Condition.isPath] at hc
        | existential => simp [repeatKey, sortCond] at e

  theorem CtxTail.collapse {X : List Name} {h : Name} : ∀ {fl : List Condition}, CtxTail X h fl →
      ∀ C L, (fl.map (sortCond C)).map (collapseCondition L) = fl.map (sortCond C)
    | _, .nil, _, _ => rfl
    | _, .existential hm, C, L => by
      simp only [List.map_cons, List.map_nil, sortCond, collapseCondition, hm.collapse]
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

end JinagaSpec
