import JinagaSpec.Proofs.Chain
import JinagaSpec.Proofs.BridgedWriting
import JinagaSpec.Proofs.PositivesLast

/-!
# The feeds of a chain (jinaga-spec#165, T1 and T2)

Of a chain or polar chain apart (`Specification.Apart`,
`Specification.ChainBy`):

* `Specification.inCanonOrder_chain`: a chain of the first tier is in
  canonical order; `Specification.inCanonOrder_chainBy`: in canonical order it is as written
  with each match's positive condition moved after its negative one
  (`Specification.positivesLast`), whatever the labelling: each level's
  order is forced (`levelOrder_chain`), each condition is where `arrange`
  puts it (`arrange_chain`), and nothing collapses
  (`Specification.collapse_chain`, since a positive and a negative condition
  never share a repeat key: `repeatKey_flag`).
* `chain_canonFeeds`: so its feeds cut as written are its feeds in canonical
  order, the same list.
* `chain_hookedFeeds`, `chain_bridged`: every match of a feed but the first
  joins a match before it, so no feed is a product.
* `polarChain_tier`, `chain_tier`: both, from the Bool checks.
-/
namespace JinagaSpec

/-! ## A chain level, by index -/

/-- The `i`th match of a chain level: its path condition first, then a chain
tail; it joins one of the targets if it is the first, else the match before it. -/
theorem ChainMatches.get {polar : Bool} {ts : List Name} : ∀ {L : List Match}, ChainMatches polar ts L → ∀ i (hi : i < L.length),
    ∃ pc tl, L[i].conditions = .path pc :: tl ∧ ChainTail polar L[i].unknown.name tl ∧
      (i = 0 → pc.labelRight ∈ ts) ∧ ∀ j (hj : j + 1 = i), pc.labelRight = (L[j]'(by omega)).unknown.name
  | _, .nil, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, .cons (pc := pc) (rest := tl) hpc ht _, 0, _ => ⟨pc, tl, rfl, ht, fun _ => hpc, fun _ hj => absurd hj (by omega)⟩
  | _, .cons hpc ht hr, i + 1, hi => by
    obtain ⟨pc', tl', h1, h2, h3, h4⟩ := hr.get i (by simpa using hi)
    refine ⟨pc', tl', by simpa using h1, by simpa using h2, fun h => absurd h (by omega), fun j hj => ?_⟩
    cases j with
    | zero => simpa using h3 (by omega)
    | succ j => simpa using h4 j (by omega)

/-- A path condition of a chain level is the one of its `i`th match. -/
theorem ChainMatches.edge {polar : Bool} {ts : List Name} {L : List Match} (h : ChainMatches polar ts L) {a : Name} {pc : PathCondition}
    (he : (a, pc) ∈ unitEdges L) : ∃ i, ∃ hi : i < L.length, a = L[i].unknown.name ∧ (i = 0 → pc.labelRight ∈ ts) ∧
      ∀ j (hj : j + 1 = i), pc.labelRight = (L[j]'(by omega)).unknown.name := by
  obtain ⟨m, hm, rfl, hc⟩ := mem_unitEdges.1 he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  obtain ⟨pc', tl, e, ht, h0, hs⟩ := h.get i hi
  rw [e] at hc
  obtain rfl : pc = pc' := by
    rcases List.mem_cons.1 hc with hc | hc
    · exact Condition.path.inj hc
    · cases ht <;> simp_all
  exact ⟨i, hi, rfl, h0, hs⟩

/-! ## The order of a chain level is as written -/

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

/-- **A chain level's canonical order is as written**, whatever the labelling. -/
theorem levelOrder_chain (rank : Name → Nat) {polar : Bool} {ctx ts : List Name} {L : List Match} (h : ChainMatches polar ts L)
    (hnd : (names L).Nodup) (hts : ∀ t ∈ ts, t ∈ ctx) (hctx : ∀ x ∈ names L, x ∉ ctx) :
    levelOrder rank ctx L = List.range L.length := by
  have hname : ∀ i (hi : i < L.length), (L.map (·.unknown.name)).getD i "" = L[i].unknown.name := fun i hi => by
    simp [hi]
  have hin : ∀ i (hi : i < L.length), L[i].unknown.name ∈ names L := fun i hi =>
    List.mem_map_of_mem (List.getElem_mem hi)
  unfold levelOrder
  dsimp only
  conv => lhs; rw [List.range_eq_range']
  refine greedy_chain (fun u hu => ?_) (fun u j hj hu => ?_) L.length 0 (Nat.zero_add _)
  · simp only [hname u hu, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, Prod.exists]
    constructor
    · rintro ⟨a, pc, he, rfl, hc⟩
      obtain ⟨i, hi, e, -, hs⟩ := h.edge he
      obtain rfl := names_getElem_inj hnd hi hu e.symm
      cases i with
      | zero => rfl
      | succ j => exact absurd (hs j rfl ▸ hc) (hctx _ (hin j (by omega)))
    · rintro rfl
      obtain ⟨pc, tl, e, -, h0, -⟩ := h.get 0 hu
      exact ⟨_, pc, mem_unitEdges.2 ⟨_, List.getElem_mem hu, rfl, by rw [e]; exact List.mem_cons_self ..⟩, rfl,
        hts _ (h0 rfl)⟩
  · simp only [hname u hu, hname j (by omega), joins, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, Prod.exists]
    constructor
    · rintro ⟨a, pc, he, ⟨rfl, hr⟩ | ⟨rfl, hr⟩⟩ <;> obtain ⟨i, hi, e, h0, hs⟩ := h.edge he
      · obtain rfl := names_getElem_inj hnd hi hu e.symm
        cases i with
        | zero => omega
        | succ k => rw [hs k rfl] at hr; exact congrArg (· + 1) (names_getElem_inj hnd (by omega) (by omega) hr)
      · obtain rfl := names_getElem_inj hnd hi (by omega) e.symm
        cases i with
        | zero => exact absurd (hr ▸ hts _ (h0 rfl)) (hctx _ (hin u hu))
        | succ k => have := names_getElem_inj hnd (by omega) hu ((hs k rfl).symm.trans hr); omega
    · rintro rfl
      obtain ⟨pc, tl, e, -, -, hs⟩ := h.get (j + 1) hu
      exact ⟨_, pc, mem_unitEdges.2 ⟨_, List.getElem_mem hu, rfl, by rw [e]; exact List.mem_cons_self ..⟩,
        .inl ⟨rfl, hs j rfl⟩⟩

/-! ## A chain level's conditions are where `arrange` puts them -/

theorem mergeSort_pair {α : Type} (le : α → α → Bool) (a b : α) :
    [a, b].mergeSort le = if le a b then [a, b] else [b, a] := by
  simp [List.mergeSort, List.merge]

/-- A chain tail sorted as `arrange` sorts a match's existential conditions:
negative first. -/
theorem ChainTail.mergeSort {polar : Bool} {h : Name} {tl : List Condition} (ht : ChainTail polar h tl)
    (rank : Name → Nat) (C : List Name) :
    tl.mergeSort (fun a b => condSortKey rank C a ≤ condSortKey rank C b) = positivesLast tl := by
  cases ht with
  | nil => simp [positivesLast]
  | @existential _ e => cases e <;> simp [positivesLast, List.filter_cons]
  | @pair _ e => cases e <;> simp [mergeSort_pair, condSortKey, positivesLast, List.filter_cons, List.cons_le_cons_iff]

theorem Match.eta (m : Match) : Match.mk m.unknown m.conditions = m := by cases m; rfl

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

/-- **An existential condition of a chain is hosted where it is written**: on
the `k`th match, the last it names. -/
theorem existential_hostOf {polar : Bool} {L : List Match} (hd : (declaredMatches L).Nodup) {k : Nat} (hk : k < L.length)
    {e : Bool} {n : Match} {ns : List Match} (hm : ChainMatches polar [L[k].unknown.name] (n :: ns))
    (hmem : Condition.existential e (n :: ns) ∈ L[k].conditions) :
    JinagaSpec.hostOf L (.existential e (n :: ns)) = k := by
  have hnd : (names L).Nodup := (names_sublist L).nodup hd
  have hall := chain_freeLabels (e := e) hm
  refine Nat.le_antisymm (hostOf_le fun k' hk' hc' => ?_) (hostOf_ge hk ?_)
  · exact Nat.le_of_eq (names_getElem_inj hnd hk' hk (hall _ (List.contains_iff_mem.1 hc')))
  · -- The first match of the condition joins the host, which it does not declare.
    have hout : L[k].unknown.name ∉ names (n :: ns) := fun hx =>
      declaredConditions_not_names hd (List.getElem_mem hk) (x := L[k].unknown.name)
        (by
          rw [declaredConditions_eq_flatMap]
          exact List.mem_flatMap.2 ⟨_, hmem, by rw [declared_existential]; exact (names_sublist _).subset hx⟩)
        (List.mem_map_of_mem (List.getElem_mem hk))
    cases hm with
    | cons hpc _ _ =>
      simp only [Condition.freeLabels, freeInMatches, freeInConditions, List.mem_singleton.1 hpc,
        List.contains_iff_mem, List.mem_append]
      refine .inl (.inl ?_)
      rw [ite_eq_right (by simpa [names, List.contains_iff_mem] using hout)]
      exact List.mem_singleton_self _

/-- Each existential condition of a chain tail is hosted where it is written. -/
theorem ChainTail.hostOf {polar : Bool} {L : List Match} (hd : (declaredMatches L).Nodup) {k : Nat} (hk : k < L.length)
    {tl : List Condition} (ht : ChainTail polar L[k].unknown.name tl) (hsub : ∀ c ∈ tl, c ∈ L[k].conditions) :
    ∀ c ∈ tl, JinagaSpec.hostOf L c = k := by
  cases ht with
  | nil => intro c hc; simp at hc
  | existential hm =>
    intro c hc
    obtain rfl := List.mem_singleton.1 hc
    exact existential_hostOf hd hk hm (hsub _ hc)
  | pair _ hm hm' =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact existential_hostOf hd hk hm (hsub _ hc)
    · obtain rfl := List.mem_singleton.1 hc'
      exact existential_hostOf hd hk hm' (hsub _ hc)

/-- **`arrange` keeps a chain level as it is, but that each match's negative
condition comes before its positive one**: each match's path condition is
homed on it, its existential conditions hosted on it, and sorted negative
first. -/
theorem arrange_chain (rank : Name → Nat) (C : List Name) {polar : Bool} {ts : List Name} {L : List Match}
    (h : ChainMatches polar ts L) (hd : (declaredMatches L).Nodup) (hts : ∀ t ∈ ts, t ∉ names L) :
    arrange rank C L = L.map Match.positivesLast := by
  have hnd : (names L).Nodup := (names_sublist L).nodup hd
  have hin : ∀ i (hi : i < L.length), L[i].unknown.name ∈ names L := fun i hi =>
    List.mem_map_of_mem (List.getElem_mem hi)
  -- The path condition of the `i`th match is placed after no match it is not written on.
  have hnot : ∀ i (hi : i < L.length) (q : PathCondition), (i = 0 → q.labelRight ∈ ts) →
      (∀ j (hj : j + 1 = i), q.labelRight = (L[j]'(by omega)).unknown.name) → laterIn L i q = false := fun i hi q h0 hs => by
    cases i with
    | zero =>
      cases hx : indexIn q.labelRight (names L) with
      | none => show (indexIn q.labelRight (names L)).any _ = false; rw [hx]; rfl
      | some j => exact absurd (mem_iff_indexIn.2 ⟨j, hx⟩) (hts _ (h0 rfl))
    | succ j =>
      have := indexIn_names hnd (show j < L.length by omega)
      simp [laterIn, names, hs j rfl, this]
  refine List.ext_getElem ((length_arrange ..).trans (List.length_map ..).symm) fun i h1 hi' => ?_
  have hi : i < L.length := by simpa using hi'
  obtain ⟨pc, tl, e, ht, h0, hs⟩ := h.get i hi
  have hhomed : homed L i = [pc] := by
    have hself : ∀ e ∈ unitEdges L, e.2.labelRight ≠ e.1 := fun ⟨a, q⟩ he heq => by
      obtain ⟨k, hk, rfl, h0', hs'⟩ := h.edge he
      cases k with
      | zero => exact hts _ (h0' rfl) (heq ▸ hin 0 hk)
      | succ j => have := names_getElem_inj hnd (by omega) hk ((hs' j rfl).symm.trans heq); omega
    refine List.perm_singleton.1 ((homed_perm hnd hself hi).trans (.of_eq ?_))
    rw [pathsAt, own_paths hnd (List.getElem_mem hi), e, List.filter_append]
    simp only [pathsOf, List.filterMap_cons]
    rw [show List.filterMap _ tl = pathsOf tl from rfl, ht.paths.1, List.filter_cons, List.filter_nil, hnot i hi pc h0 hs]
    refine (congrArg ([pc] ++ ·) (List.filter_eq_nil_iff.2 ?_)).trans (List.append_nil _)
    simp only [List.mem_map, List.mem_filter, beq_iff_eq]
    rintro _ ⟨⟨a, q⟩, ⟨he, hq⟩, rfl⟩
    obtain ⟨k, hk, rfl, h0', hs'⟩ := h.edge he
    cases k with
    | zero => exact absurd (hq ▸ hin i hi) (hts _ (h0' rfl))
    | succ j =>
      obtain rfl := names_getElem_inj hnd (by omega) hi ((hs' j rfl).symm.trans hq)
      have := indexIn_names hnd hk
      simp [Edge.reverse, laterIn, names, this]
  have hhost : (existentials L).filter (hostOf L · == i) = tl := by
    have hk : ∀ {k} {q : PathCondition} {tl' : List Condition}, ChainTail polar k tl' →
        (Condition.path q :: tl').filter (!·.isPath) = tl' := fun ht' => by
      cases ht' <;> simp [Condition.isPath]
    rw [existentials, List.filter_flatMap]
    rw [flatMap_congr (h := fun m' => if m'.unknown.name = L[i].unknown.name then m'.conditions.filter (!·.isPath) else [])
      fun m hm => ?_, flatMap_at _ hnd (List.getElem_mem hi), e, hk ht]
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hm
    obtain ⟨q, tl', e', ht', -, -⟩ := h.get k hk'
    have hh := ht'.hostOf hd hk' fun c hc => by rw [e']; exact .tail _ hc
    rw [e', hk ht']
    by_cases hki : k = i
    · subst hki; rw [ite_eq_left rfl]
      exact List.filter_eq_self.2 fun c hc => by simp [hh c hc]
    · rw [ite_eq_right fun en => hki (names_getElem_inj hnd hk' hi en)]
      exact List.filter_eq_nil_iff.2 fun c hc => by simp [hh c hc, hki]
  have hsort := ht.mergeSort rank C
  simp only [arrange, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hhomed, hhost, hsort,
    Match.positivesLast, e]
  simp [positivesLast]

/-! ## Moving positive conditions last keeps a chain -/

theorem positivesLast_path_cons (pc : PathCondition) (cs : List Condition) :
    positivesLast (.path pc :: cs) = .path pc :: positivesLast cs := by
  simp [positivesLast]

theorem positivesLast_perm (cs : List Condition) : (positivesLast cs).Perm cs :=
  List.perm_append_comm.trans (List.filter_append_perm _ _)

/-- Each condition of a chain tail is existential, with a level that has a
match and is a chain from the host. -/
theorem ChainTail.mem {polar : Bool} {h : Name} {tl : List Condition} (ht : ChainTail polar h tl) :
    ∀ c ∈ tl, ∃ e n ns, c = .existential e (n :: ns) ∧ ChainMatches polar [h] (n :: ns) := by
  intro c hc
  cases ht with
  | nil => simp at hc
  | existential hm => obtain rfl := List.mem_singleton.1 hc; exact ⟨_, _, _, rfl, hm⟩
  | pair _ hm hm' =>
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨_, _, _, rfl, hm⟩
    · obtain rfl := List.mem_singleton.1 hc; exact ⟨_, _, _, rfl, hm'⟩

mutual
  /-- **A chain level, its positive conditions moved last** at every depth, or
  only inside its conditions' levels, is a chain. -/
  theorem ChainMatches.posLast {polar : Bool} {ts : List Name} : ∀ {ms : List Match}, ChainMatches polar ts ms →
      ChainMatches polar ts (posLastIn ms) ∧ ChainMatches polar ts (mapConds posLastCond ms)
    | _, .nil => ⟨by rw [posLastIn]; exact .nil, .nil⟩
    | _, .cons (u := u) (pc := pc) (rest := tl) (ms := ms) hpc ht hr => by
      have h1 := ht.posLast
      have h2 := hr.posLast
      rw [posLastIn, posLastEach_eq_map, List.map_cons]
      simp only [posLastCond]
      rw [positivesLast_path_cons]
      exact ⟨.cons hpc h1.2 h2.1, .cons hpc h1.1 h2.2⟩

  theorem ChainTail.posLast {polar : Bool} {h : Name} : ∀ {tl : List Condition}, ChainTail polar h tl →
      ChainTail polar h (tl.map posLastCond) ∧ ChainTail polar h (positivesLast (tl.map posLastCond))
    | _, .nil => ⟨.nil, by simp [positivesLast]; exact .nil⟩
    | _, .existential (e := e) hm => by
      have h1 := hm.posLast.1
      rw [posLastIn_cons] at h1
      simp only [List.map_cons, List.map_nil, posLastCond, posLastIn_cons]
      refine ⟨.existential h1, ?_⟩
      cases e <;> simpa [positivesLast, List.filter_cons] using ChainTail.existential h1
    | _, .pair (e := e) hp hm hm' => by
      have h1 := hm.posLast.1
      have h1' := hm'.posLast.1
      rw [posLastIn_cons] at h1 h1'
      simp only [List.map_cons, List.map_nil, posLastCond, posLastIn_cons]
      refine ⟨.pair hp h1 h1', ?_⟩
      cases e
      · simp only [positivesLast, List.filter_cons]; simp; exact ChainTail.pair hp h1 h1'
      · simpa [positivesLast, List.filter_cons] using ChainTail.pair (e := false) hp h1' h1
end

theorem declared_positivesLast (cs : List Condition) :
    (declaredConditions (positivesLast cs)).Perm (declaredConditions cs) := by
  rw [declaredConditions_eq_flatMap, declaredConditions_eq_flatMap cs]
  exact (positivesLast_perm cs).flatMap_right _

mutual
  theorem declared_posLastIn : ∀ ms : List Match, (declaredMatches (posLastIn ms)).Perm (declaredMatches ms)
    | [] => by simp [posLastIn, declaredMatches]
    | .mk u cs :: rest => by
      simp only [posLastIn, declaredMatches]
      exact .cons _ (.append ((declared_positivesLast _).trans (declared_posLastEach cs)) (declared_posLastIn rest))

  theorem declared_posLastEach : ∀ cs : List Condition, (declaredConditions (posLastEach cs)).Perm (declaredConditions cs)
    | [] => by simp [posLastEach, declaredConditions]
    | .path _ :: cs => by simp only [posLastEach, declaredConditions]; exact declared_posLastEach cs
    | .existential _ ms :: cs => by
      simp only [posLastEach, declaredConditions]; exact .append (declared_posLastIn ms) (declared_posLastEach cs)
end

theorem declared_mapConds_posLast (ms : List Match) :
    (declaredMatches (mapConds posLastCond ms)).Perm (declaredMatches ms) := by
  rw [declaredMatches_eq_flatMap', declaredMatches_eq_flatMap', List.flatMap_map]
  exact perm_flatMap_left fun m _ => .cons _ (by rw [← posLastEach_eq_map]; exact declared_posLastEach _)

theorem names_posLastIn (ms : List Match) : names (posLastIn ms) = names ms := by
  simp [names, posLastIn_eq_map, Match.positivesLast]

/-! ## A chain is in canonical order -/

theorem orderedNames_chain (rank : Name → Nat) {polar : Bool} {ctx ts : List Name} {L : List Match}
    (h : ChainMatches polar ts L) (hnd : (names L).Nodup) (hts : ∀ t ∈ ts, t ∈ ctx) (hctx : ∀ x ∈ names L, x ∉ ctx) :
    orderedNames rank ctx L = names L := by
  rw [orderedNames, levelOrder_chain rank h hnd hts hctx, permuteBy, filterMap_range_getElem?]; rfl

/-- **A chain level is in canonical order but that each match's negative
condition comes before its positive one**, at every depth, whatever the
labelling: in a context that holds its targets and none of its labels. -/
theorem canonLevel_chain (rank : Name → Nat) {polar : Bool} : ∀ {ctx ts : List Name} {ms : List Match},
    ChainMatches polar ts ms → (∀ t ∈ ts, t ∈ ctx) → (declaredMatches ms).Nodup → (∀ x ∈ declaredMatches ms, x ∉ ctx) →
    canonLevel rank ctx ms = posLastIn ms
  | ctx, ts, ms, h, hts, hd, hc => by
    have hnd := (names_sublist ms).nodup hd
    have hctx : ∀ x ∈ names ms, x ∉ ctx := fun x hx => hc x ((names_sublist ms).subset hx)
    have hord := levelOrder_chain rank h hnd hts hctx
    have hO : orderedNames rank ctx ms = names ms := orderedNames_chain rank h hnd hts hctx
    have hinner : canonIn rank (ctx ++ orderedNames rank ctx ms) ms = mapConds posLastCond ms := by
      rw [canonIn_eq]
      refine List.map_congr_left fun m hm => ?_
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
      obtain ⟨pc, tl, e, ht, -, -⟩ := h.get k hk
      rw [e]
      refine congrArg _ (List.map_congr_left fun c hc' => ?_)
      rcases List.mem_cons.1 hc' with rfl | hct
      · rfl
      obtain ⟨b, n, ns, rfl, hm'⟩ := ht.mem _ hct
      have hmem : Condition.existential b (n :: ns) ∈ existentials ms :=
        mem_existentials.2 ⟨_, hm, by rw [e]; exact List.mem_cons_of_mem _ hct, rfl⟩
      have hdn : (declaredMatches (n :: ns)).Nodup :=
        declared_existential ▸ nodup_flatMap_of_mem (declared_existentials_nodup hd) hmem
      have hcn : ∀ x ∈ declaredMatches (n :: ns), x ∉ ctx ++ orderedNames rank ctx ms := fun x hx =>
        inner_ctx hd hc _ hm x (by
          rw [declaredConditions_eq_flatMap, e]
          exact List.mem_flatMap.2 ⟨_, List.mem_cons_of_mem _ hct, by rwa [declared_existential]⟩)
      have := canonLevel_chain rank hm' (fun t ht => by
        rw [List.mem_singleton.1 ht, hO]; exact List.mem_append_right _ (List.mem_map_of_mem hm)) hdn hcn
      simp only [canonCond, posLastCond, this]
    unfold canonLevel levelStep
    have hlen : (mapConds posLastCond ms).length = ms.length := List.length_map ..
    rw [hinner, hord, permuteBy, ← hlen, filterMap_range_getElem?,
      arrange_chain rank _ h.posLast.2 ((declared_mapConds_posLast ms).nodup_iff.2 hd)
        (fun t ht hn => hctx t (by rwa [names, names_mapConds] at hn) (hts t ht)),
      posLastIn_eq_map, List.map_map]
    rfl
termination_by _ _ ms => sizeOf ms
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

theorem ApartFrom.posLast {ctx : List Name} {ms : List Match} (h : ApartFrom ctx ms) : ApartFrom ctx (posLastIn ms) :=
  ⟨(declared_posLastIn ms).nodup_iff.2 h.1, fun x hx => h.2 x ((declared_posLastIn ms).subset hx)⟩

theorem ChainProjection.tail {polar : Bool} {gs enc : List Name} {c : Component} {cs : List Component}
    (h : ChainProjection polar gs enc (.composite (c :: cs))) : ChainProjection polar gs enc (.composite cs) := by
  have hsub : ∀ d ∈ (Projection.composite cs).children, d ∈ (Projection.composite (c :: cs)).children := fun d hd => by
    cases c <;> simp_all [Projection.children]
  let .mk h1 h2 := h
  exact .mk (fun d hd => h1 d (hsub d hd)) (fun d hd => h2 d (hsub d hd))

mutual
  /-- **A chain's child specifications are in canonical order**, but that
  each match's negative condition comes before its positive one, in a
  context that holds the givens and the enclosing unknowns, and none of their
  labels. -/
  theorem canonProjection_chain (rank : Name → Nat) {polar : Bool} (gs : List Name) :
      ∀ (p : Projection) {ctx enc : List Name}, ChainProjection polar gs enc p → (∀ t ∈ gs, t ∈ ctx) →
        (∀ t ∈ enc, t ∈ ctx) → (∀ c ∈ p.children, ∀ y ∈ c.2.paths, ApartFrom ctx (c.1 ++ y.1)) →
        canonProjection rank ctx p = posLastProjection p
    | .fact _, _, _, _, _, _, _ => by rw [posLastProjection]; rfl
    | .composite cs, _, _, h, hg, he, hf => by
      rw [posLastProjection]; exact congrArg _ (canonComponents_chain rank gs cs h hg he hf)

  theorem canonComponents_chain (rank : Name → Nat) {polar : Bool} (gs : List Name) :
      ∀ (cs : List Component) {ctx enc : List Name}, ChainProjection polar gs enc (.composite cs) → (∀ t ∈ gs, t ∈ ctx) →
        (∀ t ∈ enc, t ∈ ctx) → (∀ c ∈ (Projection.composite cs).children, ∀ y ∈ c.2.paths, ApartFrom ctx (c.1 ++ y.1)) →
        canonComponents rank ctx cs = posLastComponents cs
    | [], _, _, _, _, _, _ => by rw [posLastComponents]; rfl
    | .specification n ms q :: cs, ctx, enc, h, hg, he, hf => by
      have hc : (ms, q) ∈ (Projection.composite (.specification n ms q :: cs)).children := by
        simp [Projection.children]
      have hrest : ∀ c ∈ (Projection.composite cs).children, c ∈ (Projection.composite (.specification n ms q :: cs)).children :=
        fun c hc => by simp_all [Projection.children]
      let .mk h1 h2 := h
      have hms : ApartFrom ctx ms := by simpa using hf _ hc _ (mem_paths.2 (.inl rfl))
      have hts : ∀ t ∈ childTargets gs enc, t ∈ ctx := fun t ht => by
        unfold childTargets at ht; split at ht
        · exact hg t ht
        · exact he t ht
      have hlev := canonLevel_chain rank (h1 _ hc) hts hms.1 hms.2
      have hO := orderedNames_chain rank (h1 _ hc) ((names_sublist ms).nodup hms.1) hts
        fun x hx => hms.2 x ((names_sublist ms).subset hx)
      simp only [canonComponents, hlev, hO, posLastComponents]
      rw [canonProjection_chain rank gs q (h2 _ hc) (fun t ht => List.mem_append_left _ (hg t ht))
          (fun t ht => by
            rcases List.mem_append.1 ht with ht | ht
            · exact List.mem_append_left _ (he t ht)
            · exact List.mem_append_right _ ht)
          fun d hd y hy => (show ApartFrom ctx (ms ++ (d.1 ++ y.1)) from
            hf _ hc _ (mem_paths.2 (.inr ⟨d, hd, y, hy, rfl⟩))).append.2,
        canonComponents_chain rank gs cs h.tail hg he fun c hc y hy => hf c (hrest c hc) y hy]
    | .fact n l :: cs, _, _, h, hg, he, hf | .field n l f :: cs, _, _, h, hg, he, hf
    | .hash n l :: cs, _, _, h, hg, he, hf => by
      simp only [canonComponents, posLastComponents]
      exact congrArg _ (canonComponents_chain rank gs cs h.tail hg he fun c hc y hy => hf c (by
        simpa [Projection.children] using hc) y hy)
end

/-- What the canonical order needs of a specification's labels: each level
on the way to a child specification declares each label once, none a given. -/
def Specification.ApartLevels (s : Specification) : Prop :=
  ∀ x ∈ s.projection.paths, ApartFrom (s.given.map (·.name)) (s.matchList ++ x.1)

theorem Specification.Apart.levels {s : Specification} (hs : s.Apart) : s.ApartLevels := fun x hx => by
  have hd : ({ given := s.given, matchList := s.matchList ++ x.1, projection := x.2 } : Specification) ∈ s.descendants :=
    List.mem_map_of_mem hx
  exact ⟨hs.2.1 _ hd, wellNamed_declared _ _ (hs.1 _ hd).wellNamed⟩

theorem posLastProjection_paths : ∀ (p : Projection) {x' : List Match × Projection}, x' ∈ (posLastProjection p).paths →
    ∃ x ∈ p.paths, x' = (posLastIn x.1, posLastProjection x.2)
  | p, _, hx' => by
    rcases mem_paths.mp hx' with rfl | ⟨c', hc', y', hy', rfl⟩
    · exact ⟨([], p), mem_paths.mpr (.inl rfl), by simp [posLastIn]⟩
    · rw [posLastProjection_children] at hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨y, hy, rfl⟩ := posLastProjection_paths c.2 hy'
      exact ⟨(c.1 ++ y.1, y.2), mem_paths.mpr (.inr ⟨c, hc, y, hy, rfl⟩), by simp [posLastIn_append]⟩
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

theorem Specification.ApartLevels.positivesLast {s : Specification} (hs : s.ApartLevels) : s.positivesLast.ApartLevels :=
  fun x' hx' => by
    obtain ⟨x, hx, rfl⟩ := posLastProjection_paths s.projection hx'
    simpa [Specification.positivesLast, posLastIn_append] using (hs x hx).posLast

theorem ChainProjection.posLast {polar : Bool} {gs : List Name} :
    ∀ (p : Projection) {enc : List Name}, ChainProjection polar gs enc p → ChainProjection polar gs enc (posLastProjection p)
  | p, enc, .mk h1 h2 => by
    refine .mk (fun c hc => ?_) (fun c hc => ?_) <;> rw [posLastProjection_children] at hc <;>
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    · exact (h1 d hd).posLast.1
    · rw [show (posLastIn d.1).map (·.unknown.name) = d.1.map (·.unknown.name) from names_posLastIn d.1]
      exact ChainProjection.posLast d.2 (h2 d hd)
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

theorem Specification.ChainBy.positivesLast {polar : Bool} {s : Specification} (h : s.ChainBy polar) :
    s.positivesLast.ChainBy polar := by
  refine ⟨h.1.posLast.1, ?_⟩
  simp only [Specification.positivesLast]
  rw [show (posLastIn s.matchList).map (·.unknown.name) = s.matchList.map (·.unknown.name) from names_posLastIn _]
  exact ChainProjection.posLast _ h.2

/-- **A chain specification apart is in canonical order** but that each
match's negative condition comes before its positive one, whatever the
labelling. -/
theorem canonBy_chain (rank : Name → Nat) {polar : Bool} {s : Specification} (hs : s.ApartLevels)
    (hc : s.ChainBy polar) : canonBy rank s = s.positivesLast := by
  have h0 : ApartFrom (s.given.map (·.name)) s.matchList := by simpa using hs _ (mem_paths.2 (.inl rfl))
  have hO := orderedNames_chain rank hc.1 ((names_sublist _).nodup h0.1) (fun t ht => ht)
    fun x hx => h0.2 x ((names_sublist _).subset hx)
  have hp : canonProjection rank (s.given.map (·.name) ++ names s.matchList) s.projection = posLastProjection s.projection :=
    canonProjection_chain rank _ s.projection hc.2 (fun t ht => List.mem_append_left _ ht)
      (fun t ht => List.mem_append_right _ ht) fun c hc y hy =>
        (hs _ (mem_paths.2 (.inr ⟨c, hc, y, hy, rfl⟩))).append.2
  rw [canonBy, canonLevel_chain rank hc.1 (fun t ht => ht) h0.1 h0.2, hO, hp]; rfl

/-! ## A chain has no condition to collapse -/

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
  /-- A chain level repeats no condition on a match: it has one path
  condition and at most one existential condition of each polarity. -/
  theorem ChainMatches.collapse {polar : Bool} {ts : List Name} : ∀ {ms : List Match}, ChainMatches polar ts ms →
      ∀ L, collapseMatches L ms = ms
    | _, .nil, _ => by rw [collapseMatches]
    | _, .cons (u := u) (pc := pc) _ ht hr, L => by
      rw [collapseMatches, collapseEach, hr.collapse, ht.collapse (u :: L) pc]

  theorem ChainTail.collapse {polar : Bool} {h : Name} : ∀ {tl : List Condition}, ChainTail polar h tl →
      ∀ L pc, firstOfKeys (repeatKey L) [] (.path pc :: collapseEach L tl) = .path pc :: tl
    | _, .nil, _, _ => by simp [collapseEach, firstOfKeys]
    | _, .existential hm, L, _ => by simp [collapseEach, hm.collapse, firstOfKeys, repeatKey]
    | _, .pair (e := e) (ns := A) (n := n) (ns' := B) (n' := n') _ hm hm', L, pc => by
      have hne := repeatKey_flag L e (n :: A) (n' :: B)
      have hp : ∀ e' c, repeatKey L (.existential e' c) ≠ repeatKey L (.path pc) := fun _ _ => by simp [repeatKey]
      simp [collapseEach, hm.collapse, hm'.collapse, firstOfKeys, hp, Ne.symm hne]
end

mutual
  theorem collapseProjection_chain {polar : Bool} (gs : List Name) :
      ∀ (p : Projection) (L : List Label) {enc : List Name}, ChainProjection polar gs enc p → collapseProjection L p = p
    | .fact _, _, _, _ => rfl
    | .composite cs, L, _, h => congrArg _ (collapseComponents_chain gs cs L h)

  theorem collapseComponents_chain {polar : Bool} (gs : List Name) :
      ∀ (cs : List Component) (L : List Label) {enc : List Name}, ChainProjection polar gs enc (.composite cs) →
        collapseComponents L cs = cs
    | [], _, _, _ => rfl
    | .specification n ms q :: cs, L, enc, h => by
      have hc : (ms, q) ∈ (Projection.composite (.specification n ms q :: cs)).children := by
        simp [Projection.children]
      let .mk h1 h2 := h
      rw [collapseComponents, (h1 _ hc).collapse, collapseProjection_chain gs q _ (h2 _ hc),
        collapseComponents_chain gs cs L h.tail]
    | .fact .. :: cs, L, _, h | .field .. :: cs, L, _, h | .hash .. :: cs, L, _, h => by
      simp [collapseComponents, collapseComponents_chain gs cs L h.tail]
end

theorem Specification.collapse_chain {polar : Bool} {s : Specification} (hc : s.ChainBy polar) : s.collapse = s := by
  rw [Specification.collapse, hc.1.collapse, collapseProjection_chain _ _ _ hc.2]

/-! ## The feeds of a chain -/

/-- **A chain apart is in canonical order** (`Specification.inCanonOrder`),
but that each match's negative condition comes before its positive one:
renamed apart, ordered, collapsed and ordered again, it is as written with
its positive conditions moved last. A chain of the first tier is as written
(`Specification.inCanonOrder_chain`). -/
theorem Specification.inCanonOrder_chainBy {polar : Bool} {s : Specification} (hs : s.Apart) (hc : s.ChainBy polar) :
    s.inCanonOrder = s.positivesLast := by
  rw [Specification.inCanonOrder, withDistinctLabels_eq_self_of_wellFormed hs.1 hs.2.1, canonOrder_eq s,
    canonBy_chain _ hs.levels hc, Specification.collapse_chain hc.positivesLast, canonOrder_eq,
    canonBy_chain _ hs.levels.positivesLast hc.positivesLast, Specification.positivesLast_positivesLast]

/-! ### A chain of the first tier is as written -/

mutual
  theorem ChainMatches.posLast_eq {ts : List Name} : ∀ {ms : List Match}, ChainMatches false ts ms → posLastIn ms = ms
    | _, .nil => by rw [posLastIn]
    | _, .cons (pc := pc) _ ht hr => by
      rw [posLastIn, posLastEach, ht.posLast_eq, hr.posLast_eq]
  theorem ChainTail.posLast_eq {h : Name} : ∀ {tl : List Condition}, ChainTail false h tl →
      positivesLast (.path pc :: posLastEach tl) = .path pc :: tl
    | _, .nil => by simp [posLastEach, positivesLast]
    | _, .existential (e := e) hm => by
      rw [posLastEach, posLastEach, hm.posLast_eq]; cases e <;> simp [positivesLast]
end

mutual
  theorem ChainProjection.posLast_eq {gs : List Name} : ∀ (p : Projection) {enc : List Name},
      ChainProjection false gs enc p → posLastProjection p = p
    | .fact _, _, _ => by rw [posLastProjection]
    | .composite cs, _, h => by rw [posLastProjection, posLastComponents_chain cs h]

  theorem posLastComponents_chain {gs : List Name} : ∀ (cs : List Component) {enc : List Name},
      ChainProjection false gs enc (.composite cs) → posLastComponents cs = cs
    | [], _, _ => by rw [posLastComponents]
    | .specification n ms q :: cs, _, h => by
      let .mk h1 h2 := h
      have hc : (ms, q) ∈ (Projection.composite (.specification n ms q :: cs)).children := by simp [Projection.children]
      rw [posLastComponents, (h1 _ hc).posLast_eq, ChainProjection.posLast_eq q (h2 _ hc), posLastComponents_chain cs h.tail]
    | .fact .. :: cs, _, h | .field .. :: cs, _, h | .hash .. :: cs, _, h => by
      simp only [posLastComponents]; rw [posLastComponents_chain cs h.tail]
end

/-- A chain of the first tier has its positive conditions last already. -/
theorem Specification.Chain.positivesLast_eq {s : Specification} (hc : s.Chain) : s.positivesLast = s := by
  rw [Specification.positivesLast, hc.1.posLast_eq, ChainProjection.posLast_eq _ hc.2]

/-- **A chain of the first tier apart is in canonical order**, whatever the
labelling: with at most one existential condition on a match, moving
positive conditions last leaves it as written. -/
theorem Specification.inCanonOrder_chain {s : Specification} (hs : s.Apart) (hc : s.Chain) : s.inCanonOrder = s := by
  rw [Specification.inCanonOrder_chainBy hs hc, hc.positivesLast_eq]
/-- **The feeds of a chain cut as written are its feeds in canonical order**
(jinaga-spec#165, T1 and T2): `buildFeeds`, which jinaga.js and Jinaga.NET
implement, and `canonFeeds`, which the replicator defines, are the same
list, with no normalization. The canonical order moves a match's positive
condition after its negative one, and the written cut reads positive
conditions only in their own order (`buildFeeds_positivesLast`). -/
theorem chain_canonFeeds {polar : Bool} {s : Specification} (hs : s.Apart) (hc : s.ChainBy polar) :
    canonFeeds s = buildFeeds s := by
  rw [canonFeeds, Specification.inCanonOrder_chainBy hs hc]
  exact buildFeeds_positivesLast s

/-- So their keys (`Specification.readKey`) are the same, feed for feed. -/
theorem chain_readKeys {polar : Bool} {s : Specification} (hs : s.Apart) (hc : s.ChainBy polar) :
    (buildFeeds s).map Specification.readKey = (canonFeeds s).map Specification.readKey := by
  rw [chain_canonFeeds hs hc]

/-! ## No feed of a chain is a product -/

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

/-! ### What a chain level adds to a feed -/

theorem ChainMatches.split {polar : Bool} {ts : List Name} {m : Match} {rest : List Match}
    (h : ChainMatches polar ts (m :: rest)) : ChainMatches polar ts [m] ∧ ChainMatches polar [m.unknown.name] rest := by
  cases h with
  | cons hpc ht hr => exact ⟨.cons hpc ht .nil, hr⟩

mutual
  /-- **A chain level's matches, positive conditions joined, are hooked** to
  the labels before them, if those hold its targets, and hold its unknowns. -/
  theorem ChainMatches.hooked {polar : Bool} {ts : List Name} : ∀ {ms : List Match}, ChainMatches polar ts ms → ∀ {A : List Name},
      (A = [] ∨ ∀ t ∈ ts, t ∈ A) → Hooked A (level ms) ∧ ∀ x ∈ names ms, x ∈ names (level ms)
    | _, .nil, _, _ => by simp [level, flatten, flattenMatches, Hooked, names]
    | _, .cons (u := u) (pc := pc) (rest := tl) (ms := rest) hpc ht hr, A, hA => by
      rw [show Match.mk u (.path pc :: tl) :: rest = [Match.mk u (.path pc :: tl)] ++ rest from rfl, level_append]
      have h1 := ht.hooked (A := A ++ [u.name]) (u := u) (pc := pc) rfl (List.mem_append_right _ (List.mem_singleton_self _))
      have hm : Hooked A (level [Match.mk u (.path pc :: tl)]) ∧ u.name ∈ names (level [Match.mk u (.path pc :: tl)]) := by
        rw [h1.2]
        refine ⟨⟨hA.imp_right fun h => ⟨pc, by simp, h _ hpc⟩, h1.1⟩, by simp [names]⟩
      have h2 := hr.hooked (A := A ++ names (level [Match.mk u (.path pc :: tl)])) (.inr fun t ht => by
        rw [List.mem_singleton.1 ht]; exact List.mem_append_right _ hm.2)
      refine ⟨(hooked_append _ _ _).2 ⟨hm.1, h2.1⟩, fun x hx => ?_⟩
      rw [names_append] at hx ⊢
      rcases List.mem_append.1 hx with hx | hx
      · rw [show x = u.name by simpa [names] using hx]; exact List.mem_append_left _ hm.2
      · exact List.mem_append_right _ (h2.2 x hx)

  /-- A chain tail, positive condition joined, hooked after its host: the
  match `u`, with its path condition `pc`, then what it lifts. -/
  theorem ChainTail.hooked {polar : Bool} {h : Name} : ∀ {tl : List Condition}, ChainTail polar h tl → ∀ {A : List Name} {u : Label}
      {pc : PathCondition}, u.name = h → h ∈ A →
      Hooked A ((flattenConditions (fun _ => true) tl).2.map Match.paths) ∧
        level [Match.mk u (.path pc :: tl)] = Match.mk u [.path pc] :: (flattenConditions (fun _ => true) tl).2.map Match.paths
    | _, .nil, _, _, _, _, _ => by simp [level, flatten, flattenMatches, flattenConditions, Match.paths, Condition.isPath, Hooked]
    | _, .existential (e := e) hm, A, u, pc, hu, hA => by
      cases e
      · simp [level, flatten, flattenMatches, flattenConditions, Match.paths, Condition.isPath, Hooked]
      · have := (hm.hooked (A := A) (.inr fun t ht => List.mem_singleton.1 ht ▸ hA)).1
        simp only [level] at this
        simp [level, flatten, flattenMatches, flattenConditions, Match.paths, Condition.isPath, this]
    | _, .pair (e := e) _ hm hm', A, u, pc, hu, hA => by
      have h1 := (hm.hooked (A := A) (.inr fun t ht => List.mem_singleton.1 ht ▸ hA)).1
      have h2 := (hm'.hooked (A := A) (.inr fun t ht => List.mem_singleton.1 ht ▸ hA)).1
      simp only [level] at h1 h2
      cases e <;> simp [level, flatten, flattenMatches, flattenConditions, Match.paths, Condition.isPath, h1, h2]
end

mutual
  /-- **A chain level's negative conditions are chains** from one of its unknowns. -/
  theorem ChainMatches.negatives {polar : Bool} {ts : List Name} : ∀ {ms : List Match}, ChainMatches polar ts ms →
      ∀ ns ∈ negativesOf ms, ∃ h ∈ names (flatten ms), ChainMatches polar [h] ns
    | _, .nil, ns, hns => by simp [negativesOf, flatten, flattenMatches] at hns
    | _, .cons (u := u) (pc := pc) (rest := tl) (ms := rest) _ ht hr, ns, hns => by
      rw [show Match.mk u (.path pc :: tl) :: rest = [Match.mk u (.path pc :: tl)] ++ rest from rfl] at hns ⊢
      rw [negativesOf_append] at hns
      rw [flatten_append, names_append]
      rcases List.mem_append.1 hns with hns | hns
      · obtain ⟨h, hh, hc⟩ := ht.negatives (u := u) (pc := pc) rfl ns hns
        exact ⟨h, List.mem_append_left _ hh, hc⟩
      · obtain ⟨h, hh, hc⟩ := hr.negatives ns hns
        exact ⟨h, List.mem_append_right _ hh, hc⟩

  theorem ChainTail.negatives {polar : Bool} {h : Name} : ∀ {tl : List Condition}, ChainTail polar h tl → ∀ {u : Label}
      {pc : PathCondition}, u.name = h → ∀ ns ∈ negativesOf [Match.mk u (.path pc :: tl)],
        ∃ x ∈ names (flatten [Match.mk u (.path pc :: tl)]), ChainMatches polar [x] ns
    | _, .nil, _, _, _, ns, hns => by
      simp [negativesOf, flatten, flattenMatches, flattenConditions, Match.negatives] at hns
    | _, .existential (e := e) (ns := ms') (n := n) hm, u, pc, hu, ns, hns => by
      cases e
      · simp [negativesOf, flatten, flattenMatches, flattenConditions, Match.negatives] at hns
        subst hns
        exact ⟨u.name, by simp [flatten, flattenMatches, flattenConditions, names], hu ▸ hm⟩
      · have e : flatten [Match.mk u [.path pc, .existential true (n :: ms')]] = .mk u [.path pc] :: flatten (n :: ms') := by
          rw [flatten, flattenMatches_cons]; simp [flattenConditions, flattenMatches]
        rw [negativesOf, e] at hns
        rw [e]
        obtain ⟨x, hx, hc⟩ := hm.negatives ns (by simpa [negativesOf, Match.negatives] using hns)
        exact ⟨x, List.mem_cons_of_mem _ hx, hc⟩
    | _, .pair (e := e) _ hm hm', u, pc, hu, ns, hns => by
      -- Either order flattens to the negative condition on `u`, then the positive one's level.
      have key : ∀ F N P, ChainMatches polar [u.name] N →
          (∀ ns ∈ negativesOf P, ∃ x ∈ names (flatten P), ChainMatches polar [x] ns) →
          flatten F = .mk u [.path pc, .existential false N] :: flatten P →
          ∀ ns ∈ negativesOf F, ∃ x ∈ names (flatten F), ChainMatches polar [x] ns := by
        intro F N P hN hP hF ns hns
        rw [negativesOf, hF] at hns
        rw [hF]
        simp only [List.flatMap_cons, Match.negatives, List.filterMap_cons, List.filterMap_nil, List.mem_append,
          List.mem_singleton] at hns
        rcases hns with rfl | hns
        · exact ⟨u.name, by simp [names], hN⟩
        · obtain ⟨x, hx, hc⟩ := hP ns hns
          exact ⟨x, by simp only [names, List.map_cons, List.mem_cons]; exact .inr hx, hc⟩
      cases e
      · exact key _ _ _ (hu ▸ hm) hm'.negatives (by rw [flatten, flattenMatches_cons]; simp [flattenConditions, flattenMatches]) ns hns
      · exact key _ _ _ (hu ▸ hm') hm.negatives (by rw [flatten, flattenMatches_cons]; simp [flattenConditions, flattenMatches]) ns hns
end

/-! ### The walk keeps every feed hooked -/

mutual
  /-- Walking a chain level from a hooked feed `P` that holds its targets, each
  feed is hooked, if the continuation's are on a hooked feed holding `R`. -/
  theorem levelFeeds_hooked {polar : Bool} (R : List Name) (k : List Match → List (List Match))
      (hk : ∀ Q, Hooked [] Q → (∀ r ∈ R, r ∈ names Q) → ∀ F ∈ k Q, Hooked [] F) :
      ∀ (X P before ms : List Match) (ts : List Name), ChainMatches polar ts ms → Hooked [] P →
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
      refine negFeeds_hooked (polar := polar) (names (P ++ level [m])) _ (fun Q hQ hR' F hF => levelFeeds_hooked R k hk X Q _ rest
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

  /-- Walking negative conditions, each a chain from an unknown of the hooked
  feed `Q`, each feed is hooked. -/
  theorem negFeeds_hooked {polar : Bool} (R : List Name) (k : List Match → List (List Match))
      (hk : ∀ Q, Hooked [] Q → (∀ r ∈ R, r ∈ names Q) → ∀ F ∈ k Q, Hooked [] F) :
      ∀ (c : Cut) (Q : List Match) (negs : List (List Match)), Hooked [] Q → (∀ r ∈ R, r ∈ names Q) →
        (∀ ns ∈ negs, ∃ h ∈ names Q, ChainMatches polar [h] ns) → ∀ F ∈ negFeeds false k c Q negs, Hooked [] F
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
      · exact negFeeds_hooked R k hk _ _ rest ((hooked_addLast rfl).2 hQ) (by rw [names_addLast]; exact hR)
          (fun ns' h' => by rw [names_addLast]; exact hn ns' (.tail _ h')) F hF
      · obtain ⟨⟨ns', hns'⟩, -, hF⟩ := List.mem_flatMap.mp hF
        obtain ⟨h', hh', hc'⟩ := hns.negatives ns' hns'
        exact levelFeeds_hooked (R ++ names Q) _ (fun Q' hQ' hR' F hF => negFeeds_hooked R k hk _ Q' rest hQ'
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

/-- Walking a projection whose child specifications are chains from what
they may join, from a hooked feed holding the enclosing unknowns `enc`, empty
if they are, each feed is hooked. -/
theorem projectionFeeds_hooked {polar : Bool} (gs : List Name) :
    ∀ (p : Projection) (enc : List Name) (P : List Match), ChainProjection polar gs enc p → Hooked [] P →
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
      exact projectionFeeds_hooked gs c.2 enc P h2 hP he h0 F hF
    · refine levelFeeds_hooked (enc ++ names c.1) _ (fun Q hQ hR F hF => projectionFeeds_hooked gs c.2 _ Q
          (h2 c hc) hQ hR (fun h => absurd (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).2) hc1) F hF)
        P P [] c.1 _ (h1 c hc) hP ?_ (fun r hr => (List.mem_append.1 hr).imp_left (he r)) F hF
      unfold childTargets
      split
      · exact .inl (h0 (List.isEmpty_iff.1 ‹_›))
      · exact .inr he
termination_by p => sizeOf p
decreasing_by all_goals exact Projection.sizeOf_children ‹_ ∈ _›

/-- **Every feed of a chain cut as written is hooked**: its matches are the
one child specification of a projection with no feed before it. -/
theorem chain_hooked {s : Specification} {polar : Bool} (hc : s.ChainBy polar) :
    ∀ F ∈ levelFeeds false (projectionFeeds false s.projection) [] [] [] s.matchList, Hooked [] F := fun F hF =>
  projectionFeeds_hooked _ (.composite [.specification "" s.matchList s.projection]) [] []
    (.mk (fun c hc' => by simp [Projection.children] at hc'; subst hc'; exact hc.1)
      (fun c hc' => by simp [Projection.children] at hc'; subst hc'; simpa using hc.2))
    trivial (by simp) (fun _ => rfl) F (by rw [projectionFeeds]; simp [Projection.children, hF])

/-- **Each feed of a chain hangs each match from an earlier one** (the cost
of a chain's feed, jinaga-spec#165, T1): every match of a feed in canonical
order but the first has a path condition joining a match before it. So the
matches with those joins are a tree, and a feed's tuples on a graph are at
most the product, over its matches, of the most facts one fact joins along
that path condition (argued in `docs/findings.md`, not proved). -/
theorem chain_hookedFeeds {s : Specification} {polar : Bool} (hs : s.Apart) (hc : s.ChainBy polar) :
    ∀ f ∈ canonFeeds s, Hooked [] f.matchList := by
  intro f hf
  rw [chain_canonFeeds hs hc] at hf
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hf).1
  exact chain_hooked hc F hF

/-- **No feed of a chain is a product** (jinaga-spec#165, T1): every feed
of an apart chain, in canonical order, is joined (`Bridged`). -/
theorem chain_bridged {s : Specification} {polar : Bool} (hs : s.Apart) (hc : s.ChainBy polar) : Bridged s := fun f hf => by
  have hshape := buildFeedsBy_feedShape false s f ((chain_canonFeeds hs hc).subst (motive := (f ∈ ·)) hf)
  refine Hooked.linked ?_
  rw [level, flatten_shape hshape, hooked_paths]
  exact chain_hookedFeeds hs hc f hf

/-- **The second tier** (jinaga-spec#165, T2): an apart polar chain, whose
matches may each carry one positive existential condition beside one
negative, has joined feeds, and cut as written they are, key for key, the
replicator's. No normalization is needed: the canonical order moves each
positive condition after the negative beside it (`inCanonOrder_chainBy`),
and the written cut reads a positive condition only through `flatten`, which
lifts it into its host's level wherever it stands (`buildFeeds_positivesLast`). -/
theorem polarChain_tier {s : Specification} (ha : s.isApart = true) (hc : isPolarChain s = true) :
    Bridged s ∧ (buildFeeds s).map Specification.readKey = (canonFeeds s).map Specification.readKey :=
  have hs := (Specification.isApart_iff s).1 ha
  have hc := (isPolarChain_iff s).1 hc
  ⟨chain_bridged hs hc, chain_readKeys hs hc⟩

/-- **A chain is a polar chain**, decided: the first tier is inside the second. -/
theorem isChain_polar {s : Specification} (hc : isChain s = true) : isPolarChain s = true :=
  (isPolarChain_iff s).2 ((isChain_iff s).1 hc).polar

/-- **The first tier** (jinaga-spec#165, T1): an apart chain's feeds are
joined, and cut as written they are, key for key, the replicator's. -/
theorem chain_tier {s : Specification} (ha : s.isApart = true) (hc : isChain s = true) :
    Bridged s ∧ (buildFeeds s).map Specification.readKey = (canonFeeds s).map Specification.readKey :=
  polarChain_tier ha (isChain_polar hc)

/-- **Renaming apart makes a read apart**, if its descendants are well formed
and its givens named once: `withDistinctLabels` keeps the givens, and every
descendant of what it makes is well formed and declares each label once. -/
theorem withDistinctLabels_apart {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) : (withDistinctLabels s).Apart :=
  ⟨fun d hd => (withDistinctLabels_ready hwf d hd).1, withDistinctLabels_distinct s, hg⟩

/-- **The second tier, as a client checks it**: reduce the givens'
conditions, rename apart (`withDistinctLabels`), then check `isPolarChain`.
As for the first tier, the renamed read's feeds cut as written are, key for
key, the read's feeds in canonical order, and they are joined. -/
theorem polarChain_tier_renamed {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) (hc : isPolarChain (withDistinctLabels s) = true) :
    Bridged s ∧ (buildFeeds (withDistinctLabels s)).map Specification.readKey = (canonFeeds s).map Specification.readKey := by
  have ha := withDistinctLabels_apart hwf hg
  have hc := (isPolarChain_iff _).1 hc
  have he : canonFeeds (withDistinctLabels s) = canonFeeds s := by
    simp only [canonFeeds, Specification.inCanonOrder, withDistinctLabels_eq_self_of_wellFormed ha.1 ha.2.1]
  exact ⟨fun f hf => chain_bridged ha hc f (he ▸ hf), he ▸ chain_readKeys ha hc⟩

/-- **The first tier, as a client checks it**: reduce the givens' conditions,
rename apart (`withDistinctLabels`, as jinaga.js does before it builds
feeds), then check `isChain`. A read whose descendants are well formed, whose
givens are named once, and which renamed apart is a chain, has joined feeds
(`Bridged`), and the renamed read's feeds cut as written are, key for key,
the read's feeds in canonical order. Renaming is needed: a chain whose
sibling conditions reuse a label is not apart, and its feeds cut as written
can differ from the canonical ones (`reused-label`, `ChainCases.lean`). -/
theorem chain_tier_renamed {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) (hc : isChain (withDistinctLabels s) = true) :
    Bridged s ∧ (buildFeeds (withDistinctLabels s)).map Specification.readKey = (canonFeeds s).map Specification.readKey :=
  polarChain_tier_renamed hwf hg (isChain_polar hc)

end JinagaSpec
