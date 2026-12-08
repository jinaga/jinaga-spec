import JinagaSpec.Proofs.Chain
import JinagaSpec.Proofs.BridgedWriting

/-!
# The feeds of a chain (jinaga-spec#165, T1)

Of a chain apart (`Specification.Apart`, `Specification.Chain`):

* `Specification.inCanonOrder_chain`: it is in canonical order, whatever the
  labelling: each level's order is forced (`levelOrder_chain`), each
  condition is where `arrange` puts it (`arrange_chain`), and nothing
  collapses (`Specification.collapse_chain`).
* `chain_canonFeeds`: so its feeds cut as written are its feeds in canonical
  order, the same list.
* `chain_hookedFeeds`, `chain_bridged`: every match of a feed but the first
  joins a match before it, so no feed is a product.
* `chain_tier`: both, from the Bool checks.
-/
namespace JinagaSpec

/-! ## A chain level, by index -/

/-- The `i`th match of a chain level: its path condition first, then a chain
tail; it joins one of the targets if it is the first, else the match before it. -/
theorem ChainMatches.get {ts : List Name} : ∀ {L : List Match}, ChainMatches ts L → ∀ i (hi : i < L.length),
    ∃ pc tl, L[i].conditions = .path pc :: tl ∧ ChainTail L[i].unknown.name tl ∧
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
theorem ChainMatches.edge {ts : List Name} {L : List Match} (h : ChainMatches ts L) {a : Name} {pc : PathCondition}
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
theorem levelOrder_chain (rank : Name → Nat) {ctx ts : List Name} {L : List Match} (h : ChainMatches ts L)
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
theorem ChainTail.hostOf {L : List Match} (hd : (declaredMatches L).Nodup) {k : Nat} (hk : k < L.length)
    {tl : List Condition} (ht : ChainTail L[k].unknown.name tl) (hsub : ∀ c ∈ tl, c ∈ L[k].conditions) :
    ∀ c ∈ tl, JinagaSpec.hostOf L c = k := by
  have hnd : (names L).Nodup := (names_sublist L).nodup hd
  cases ht with
  | nil => intro c hc; simp at hc
  | @existential _ e n ns hm =>
    intro c hc
    obtain rfl := List.mem_singleton.1 hc
    have hall := chain_freeLabels (e := e) hm
    refine Nat.le_antisymm (hostOf_le fun k' hk' hc' => ?_) (hostOf_ge hk ?_)
    · exact Nat.le_of_eq (names_getElem_inj hnd hk' hk (hall _ (List.contains_iff_mem.1 hc')))
    · -- The first match of the condition joins the host, which it does not declare.
      have hout : L[k].unknown.name ∉ names (n :: ns) := fun hx =>
        declaredConditions_not_names hd (List.getElem_mem hk) (x := L[k].unknown.name)
          (by
            rw [declaredConditions_eq_flatMap]
            exact List.mem_flatMap.2 ⟨_, hsub _ hc, by rw [declared_existential]; exact (names_sublist _).subset hx⟩)
          (List.mem_map_of_mem (List.getElem_mem hk))
      cases hm with
      | cons hpc _ _ =>
        simp only [Condition.freeLabels, freeInMatches, freeInConditions, List.mem_singleton.1 hpc,
          List.contains_iff_mem, List.mem_append]
        refine .inl (.inl ?_)
        rw [ite_eq_right (by simpa [names, List.contains_iff_mem] using hout)]
        exact List.mem_singleton_self _

/-- **`arrange` keeps a chain level as it is**: each match's path condition
is homed on it, and its existential condition hosted on it. -/
theorem arrange_chain (rank : Name → Nat) (C : List Name) {ts : List Name} {L : List Match} (h : ChainMatches ts L)
    (hd : (declaredMatches L).Nodup) (hts : ∀ t ∈ ts, t ∉ names L) : arrange rank C L = L := by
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
  refine List.ext_getElem (length_arrange ..) fun i h1 hi => ?_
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
    have hk : ∀ {k} {q : PathCondition} {tl' : List Condition}, ChainTail k tl' →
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
  have hsort : tl.mergeSort (fun a b => condSortKey rank C a ≤ condSortKey rank C b) = tl := by cases ht <;> simp
  simp only [arrange, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hhomed, hhost, hsort,
    List.mergeSort_singleton, List.map_cons, List.map_nil, List.singleton_append, ← e]
  exact Match.eta _

/-! ## A chain is in canonical order -/

theorem orderedNames_chain (rank : Name → Nat) {ctx ts : List Name} {L : List Match} (h : ChainMatches ts L)
    (hnd : (names L).Nodup) (hts : ∀ t ∈ ts, t ∈ ctx) (hctx : ∀ x ∈ names L, x ∉ ctx) :
    orderedNames rank ctx L = names L := by
  rw [orderedNames, levelOrder_chain rank h hnd hts hctx, permuteBy, filterMap_range_getElem?]; rfl

/-- **A chain level is in canonical order**, at every depth, whatever the
labelling: in a context that holds its targets and none of its labels. -/
theorem canonLevel_chain (rank : Name → Nat) : ∀ {ctx ts : List Name} {ms : List Match}, ChainMatches ts ms →
    (∀ t ∈ ts, t ∈ ctx) → (declaredMatches ms).Nodup → (∀ x ∈ declaredMatches ms, x ∉ ctx) →
    canonLevel rank ctx ms = ms
  | ctx, ts, ms, h, hts, hd, hc => by
    have hnd := (names_sublist ms).nodup hd
    have hctx : ∀ x ∈ names ms, x ∉ ctx := fun x hx => hc x ((names_sublist ms).subset hx)
    have hord := levelOrder_chain rank h hnd hts hctx
    have hO : orderedNames rank ctx ms = names ms := orderedNames_chain rank h hnd hts hctx
    have hinner : canonIn rank (ctx ++ orderedNames rank ctx ms) ms = ms := by
      rw [canonIn_eq]
      refine (List.map_congr_left fun m hm => ?_).trans (List.map_id _)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
      obtain ⟨pc, tl, e, ht, -, -⟩ := h.get k hk
      cases ht with
      | nil => simp only [e, List.map_cons, List.map_nil, canonCond]; rw [← e, Match.eta]; rfl
      | @existential _ b n ns hm' =>
        have hmem : Condition.existential b (n :: ns) ∈ existentials ms :=
          mem_existentials.2 ⟨_, hm, by rw [e]; simp, rfl⟩
        have hdn : (declaredMatches (n :: ns)).Nodup :=
          declared_existential ▸ nodup_flatMap_of_mem (declared_existentials_nodup hd) hmem
        have hcn : ∀ x ∈ declaredMatches (n :: ns), x ∉ ctx ++ orderedNames rank ctx ms := fun x hx =>
          inner_ctx hd hc _ hm x (by
            rw [declaredConditions_eq_flatMap, e]
            exact List.mem_flatMap.2 ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by rwa [declared_existential]⟩)
        have := canonLevel_chain rank hm' (fun t ht => by
          rw [List.mem_singleton.1 ht, hO]; exact List.mem_append_right _ (List.mem_map_of_mem hm)) hdn hcn
        simp only [e, List.map_cons, List.map_nil, canonCond, this]; rw [← e, Match.eta]; rfl
    unfold canonLevel levelStep
    rw [hinner, hord, permuteBy, filterMap_range_getElem?]
    exact arrange_chain rank _ h hd fun t ht hn => hctx t hn (hts t ht)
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

theorem ChainProjection.tail {gs enc : List Name} {c : Component} {cs : List Component}
    (h : ChainProjection gs enc (.composite (c :: cs))) : ChainProjection gs enc (.composite cs) := by
  have hsub : ∀ d ∈ (Projection.composite cs).children, d ∈ (Projection.composite (c :: cs)).children := fun d hd => by
    cases c <;> simp_all [Projection.children]
  let .mk h1 h2 := h
  exact .mk (fun d hd => h1 d (hsub d hd)) (fun d hd => h2 d (hsub d hd))

mutual
  /-- **A chain's child specifications are in canonical order**, in a context
  that holds the givens and the enclosing unknowns, and none of their labels. -/
  theorem canonProjection_chain (rank : Name → Nat) (gs : List Name) :
      ∀ (p : Projection) {ctx enc : List Name}, ChainProjection gs enc p → (∀ t ∈ gs, t ∈ ctx) → (∀ t ∈ enc, t ∈ ctx) →
        (∀ c ∈ p.children, ∀ y ∈ c.2.paths, ApartFrom ctx (c.1 ++ y.1)) → canonProjection rank ctx p = p
    | .fact _, _, _, _, _, _, _ => rfl
    | .composite cs, _, _, h, hg, he, hf => congrArg _ (canonComponents_chain rank gs cs h hg he hf)

  theorem canonComponents_chain (rank : Name → Nat) (gs : List Name) :
      ∀ (cs : List Component) {ctx enc : List Name}, ChainProjection gs enc (.composite cs) → (∀ t ∈ gs, t ∈ ctx) →
        (∀ t ∈ enc, t ∈ ctx) → (∀ c ∈ (Projection.composite cs).children, ∀ y ∈ c.2.paths, ApartFrom ctx (c.1 ++ y.1)) →
        canonComponents rank ctx cs = cs
    | [], _, _, _, _, _, _ => rfl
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
      simp only [canonComponents, hlev, hO]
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
      simp only [canonComponents]
      exact congrArg _ (canonComponents_chain rank gs cs h.tail hg he fun c hc y hy => hf c (by
        simpa [Projection.children] using hc) y hy)
end

/-- **A chain specification apart is in canonical order**, whatever the labelling. -/
theorem canonBy_chain (rank : Name → Nat) {s : Specification} (hs : s.Apart) (hc : s.Chain) : canonBy rank s = s := by
  have hf : ∀ x ∈ s.projection.paths, ApartFrom (s.given.map (·.name)) (s.matchList ++ x.1) := fun x hx => by
    have hd : ({ given := s.given, matchList := s.matchList ++ x.1, projection := x.2 } : Specification) ∈ s.descendants :=
      List.mem_map_of_mem hx
    exact ⟨hs.2.1 _ hd, wellNamed_declared _ _ (hs.1 _ hd).wellNamed⟩
  have h0 : ApartFrom (s.given.map (·.name)) s.matchList := by simpa using hf _ (mem_paths.2 (.inl rfl))
  have hO := orderedNames_chain rank hc.1 ((names_sublist _).nodup h0.1) (fun t ht => ht)
    fun x hx => h0.2 x ((names_sublist _).subset hx)
  have hp : canonProjection rank (s.given.map (·.name) ++ names s.matchList) s.projection = s.projection :=
    canonProjection_chain rank _ s.projection hc.2 (fun t ht => List.mem_append_left _ ht)
      (fun t ht => List.mem_append_right _ ht) fun c hc y hy =>
        (hf _ (mem_paths.2 (.inr ⟨c, hc, y, hy, rfl⟩))).append.2
  rw [canonBy, canonLevel_chain rank hc.1 (fun t ht => ht) h0.1 h0.2, hO, hp]

/-! ## A chain has no condition to collapse -/

mutual
  /-- A chain level repeats no condition on a match: it has one path
  condition and at most one existential condition. -/
  theorem ChainMatches.collapse {ts : List Name} : ∀ {ms : List Match}, ChainMatches ts ms →
      ∀ L, collapseMatches L ms = ms
    | _, .nil, _ => by rw [collapseMatches]
    | _, .cons (u := u) (pc := pc) _ ht hr, L => by
      rw [collapseMatches, collapseEach, hr.collapse, ht.collapse (u :: L) pc]

  theorem ChainTail.collapse {h : Name} : ∀ {tl : List Condition}, ChainTail h tl →
      ∀ L pc, firstOfKeys (repeatKey L) [] (.path pc :: collapseEach L tl) = .path pc :: tl
    | _, .nil, _, _ => by simp [collapseEach, firstOfKeys]
    | _, .existential hm, L, _ => by simp [collapseEach, hm.collapse, firstOfKeys, repeatKey]
end

mutual
  theorem collapseProjection_chain (gs : List Name) :
      ∀ (p : Projection) (L : List Label) {enc : List Name}, ChainProjection gs enc p → collapseProjection L p = p
    | .fact _, _, _, _ => rfl
    | .composite cs, L, _, h => congrArg _ (collapseComponents_chain gs cs L h)

  theorem collapseComponents_chain (gs : List Name) :
      ∀ (cs : List Component) (L : List Label) {enc : List Name}, ChainProjection gs enc (.composite cs) →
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

theorem Specification.collapse_chain {s : Specification} (hc : s.Chain) : s.collapse = s := by
  rw [Specification.collapse, hc.1.collapse, collapseProjection_chain _ _ _ hc.2]

/-! ## The feeds of a chain -/

/-- **A chain apart is in canonical order** (`Specification.inCanonOrder`):
renamed apart, ordered, collapsed and ordered again, it is as written. -/
theorem Specification.inCanonOrder_chain {s : Specification} (hs : s.Apart) (hc : s.Chain) : s.inCanonOrder = s := by
  rw [Specification.inCanonOrder, withDistinctLabels_eq_self_of_wellFormed hs.1 hs.2.1, canonOrder_eq s,
    canonBy_chain _ hs hc, Specification.collapse_chain hc, canonOrder_eq s, canonBy_chain _ hs hc]

/-- **The feeds of a chain cut as written are its feeds in canonical order**
(jinaga-spec#165, T1): `buildFeeds`, which jinaga.js and Jinaga.NET
implement, and `canonFeeds`, which the replicator defines, are the same
list, with no normalization. -/
theorem chain_canonFeeds {s : Specification} (hs : s.Apart) (hc : s.Chain) : canonFeeds s = buildFeeds s := by
  rw [canonFeeds, Specification.inCanonOrder_chain hs hc]

/-- So their keys (`Specification.readKey`) are the same, feed for feed. -/
theorem chain_readKeys {s : Specification} (hs : s.Apart) (hc : s.Chain) :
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

theorem ChainMatches.split {ts : List Name} {m : Match} {rest : List Match} (h : ChainMatches ts (m :: rest)) :
    ChainMatches ts [m] ∧ ChainMatches [m.unknown.name] rest := by
  cases h with
  | cons hpc ht hr => exact ⟨.cons hpc ht .nil, hr⟩

mutual
  /-- **A chain level's matches, positive conditions joined, are hooked** to
  the labels before them, if those hold its targets, and hold its unknowns. -/
  theorem ChainMatches.hooked {ts : List Name} : ∀ {ms : List Match}, ChainMatches ts ms → ∀ {A : List Name},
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
  theorem ChainTail.hooked {h : Name} : ∀ {tl : List Condition}, ChainTail h tl → ∀ {A : List Name} {u : Label}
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
end

mutual
  /-- **A chain level's negative conditions are chains** from one of its unknowns. -/
  theorem ChainMatches.negatives {ts : List Name} : ∀ {ms : List Match}, ChainMatches ts ms →
      ∀ ns ∈ negativesOf ms, ∃ h ∈ names (flatten ms), ChainMatches [h] ns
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

  theorem ChainTail.negatives {h : Name} : ∀ {tl : List Condition}, ChainTail h tl → ∀ {u : Label}
      {pc : PathCondition}, u.name = h → ∀ ns ∈ negativesOf [Match.mk u (.path pc :: tl)],
        ∃ x ∈ names (flatten [Match.mk u (.path pc :: tl)]), ChainMatches [x] ns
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
end

/-! ### The walk keeps every feed hooked -/

mutual
  /-- Walking a chain level from a hooked feed `P` that holds its targets, each
  feed is hooked, if the continuation's are on a hooked feed holding `R`. -/
  theorem levelFeeds_hooked (R : List Name) (k : List Match → List (List Match))
      (hk : ∀ Q, Hooked [] Q → (∀ r ∈ R, r ∈ names Q) → ∀ F ∈ k Q, Hooked [] F) :
      ∀ (X P before ms : List Match) (ts : List Name), ChainMatches ts ms → Hooked [] P →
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
      refine negFeeds_hooked (names (P ++ level [m])) _ (fun Q hQ hR' F hF => levelFeeds_hooked R k hk X Q _ rest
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
  theorem negFeeds_hooked (R : List Name) (k : List Match → List (List Match))
      (hk : ∀ Q, Hooked [] Q → (∀ r ∈ R, r ∈ names Q) → ∀ F ∈ k Q, Hooked [] F) :
      ∀ (c : Cut) (Q : List Match) (negs : List (List Match)), Hooked [] Q → (∀ r ∈ R, r ∈ names Q) →
        (∀ ns ∈ negs, ∃ h ∈ names Q, ChainMatches [h] ns) → ∀ F ∈ negFeeds false k c Q negs, Hooked [] F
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
theorem projectionFeeds_hooked (gs : List Name) :
    ∀ (p : Projection) (enc : List Name) (P : List Match), ChainProjection gs enc p → Hooked [] P →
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
theorem chain_hooked {s : Specification} (hc : s.Chain) :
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
theorem chain_hookedFeeds {s : Specification} (hs : s.Apart) (hc : s.Chain) :
    ∀ f ∈ canonFeeds s, Hooked [] f.matchList := by
  intro f hf
  rw [chain_canonFeeds hs hc] at hf
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hf).1
  exact chain_hooked hc F hF

/-- **No feed of a chain is a product** (jinaga-spec#165, T1): every feed
of an apart chain, in canonical order, is joined (`Bridged`). -/
theorem chain_bridged {s : Specification} (hs : s.Apart) (hc : s.Chain) : Bridged s := fun f hf => by
  have hshape := buildFeedsBy_feedShape false s f ((chain_canonFeeds hs hc).subst (motive := (f ∈ ·)) hf)
  refine Hooked.linked ?_
  rw [level, flatten_shape hshape, hooked_paths]
  exact chain_hookedFeeds hs hc f hf

/-- **The first tier** (jinaga-spec#165, T1): an apart chain's feeds are
joined, and cut as written they are, key for key, the replicator's. -/
theorem chain_tier {s : Specification} (ha : s.isApart = true) (hc : isChain s = true) :
    Bridged s ∧ (buildFeeds s).map Specification.readKey = (canonFeeds s).map Specification.readKey :=
  have hs := (Specification.isApart_iff s).1 ha
  have hc := (isChain_iff s).1 hc
  ⟨chain_bridged hs hc, chain_readKeys hs hc⟩

/-- **Renaming apart makes a read apart**, if its descendants are well formed
and its givens named once: `withDistinctLabels` keeps the givens, and every
descendant of what it makes is well formed and declares each label once. -/
theorem withDistinctLabels_apart {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) : (withDistinctLabels s).Apart :=
  ⟨fun d hd => (withDistinctLabels_ready hwf d hd).1, withDistinctLabels_distinct s, hg⟩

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
    Bridged s ∧ (buildFeeds (withDistinctLabels s)).map Specification.readKey = (canonFeeds s).map Specification.readKey := by
  have ha := withDistinctLabels_apart hwf hg
  have hc := (isChain_iff _).1 hc
  have he : canonFeeds (withDistinctLabels s) = canonFeeds s := by
    simp only [canonFeeds, Specification.inCanonOrder, withDistinctLabels_eq_self_of_wellFormed ha.1 ha.2.1]
  refine ⟨fun f hf => chain_bridged ha hc f (he ▸ hf), he ▸ chain_readKeys ha hc⟩

end JinagaSpec
