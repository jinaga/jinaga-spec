import JinagaSpec.Proofs.SearchWritings

/-!
# SearchPlans (jinaga-spec#116, S4)

What a plan with a cut writes: the level cut at a match
(`writeLevel_cut`) and the match cut at a negative condition
(`writeConditions_cut`). See
`Proofs/Membership.lean` for the whole proof.
-/
namespace JinagaSpec

/-! ## What a plan with a cut writes -/

/-- **A plan's order with a cut**: the items before it, in some order, then
the cut, then the rest. -/
theorem planOrder_cut {needs : Nat → Nat → Bool} {cuts : Nat → Bool} {n c : Nat} {before : Nat → Bool}
    {o : List Nat} (hc : c < n) (hcut : cuts c = true) (h : planOrder needs cuts n (some c) before = some o) :
    ∃ a b, o = a ++ c :: b ∧ a.Perm ((List.range n).filter fun i => i != c && before i) := by
  simp only [planOrder, hc, hcut, decide_true, Bool.and_self, ↓reduceIte, Option.getD_some] at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨a, b, rfl, firstOrder_perm ha⟩

/-- Each match as the plan writes it: its unknown, and its conditions as
`writeConditions` writes them. -/
theorem writeMatches_spec {p : Plan} : ∀ {ms ws : List Match}, writeMatches p ms = some ws →
    Pointwise (fun w m => w.unknown = m.unknown ∧ writeConditions p m.unknown.name m.conditions = some w.conditions) ws ms
  | [], ws, h => by simp [writeMatches] at h; subst h; exact .nil
  | .mk u cs :: rest, ws, h => by
    rw [writeMatches] at h
    obtain ⟨cs', hcs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ws', hws, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .cons ⟨rfl, hcs⟩ (writeMatches_spec hws)

theorem filterMap_getElem?_cons {α : Type} {l : List α} {c : Nat} (hc : c < l.length) (a b : List Nat) :
    (a ++ c :: b).filterMap (l[·]?) = a.filterMap (l[·]?) ++ l[c] :: b.filterMap (l[·]?) := by
  simp [List.filterMap_append, List.getElem?_eq_getElem hc]

theorem mem_filterMap_getElem?_filter {α : Type} {l : List α} {p : Nat → Bool} {a : List Nat}
    (ha : a.Perm ((List.range l.length).filter p)) {y : α} :
    y ∈ a.filterMap (l[·]?) ↔ ∃ i, ∃ h : i < l.length, p i = true ∧ l[i] = y := by
  simp only [List.mem_filterMap, ha.mem_iff, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨i, ⟨hi, hp⟩, hy⟩
    rw [List.getElem?_eq_getElem hi] at hy
    exact ⟨i, hi, hp, Option.some.inj hy⟩
  · rintro ⟨i, hi, hp, rfl⟩
    exact ⟨i, ⟨hi, hp⟩, List.getElem?_eq_getElem hi⟩

theorem writeExistentials_paths {p : Plan} : ∀ {cs : List Condition}, (∀ c ∈ cs, c.isPath = true) →
    writeExistentials p cs = some []
  | [], _ => by simp [writeExistentials]
  | .path _ :: cs, h => by
    rw [writeExistentials]; exact writeExistentials_paths fun c hc => h c (List.mem_cons_of_mem _ hc)
  | .existential .. :: _, h => by simpa [Condition.isPath] using h _ (List.mem_cons_self ..)

theorem writeConditions_paths {p : Plan} {owner : Name} {cs : List Condition} (h : ∀ c ∈ cs, c.isPath = true) :
    writeConditions p owner cs = some cs := by
  rw [writeConditions, writeExistentials_paths h]
  simp [planOrder, firstOrder, List.filter_eq_self.2 h]

theorem writeLevel_single {p : Plan} {x : Match} (h : ∀ c ∈ x.conditions, c.isPath = true) :
    writeLevel p [x] = some [x] := by
  obtain ⟨u, cs⟩ := x
  have h' : ∀ c ∈ cs, c.isPath = true := by simpa using h
  have hn : (Match.mk u cs).cuts = false := by
    simp only [Match.cuts, negativesOf_single (PathNegative.noPositive h), Bool.not_eq_eq_eq_not, Bool.not_false,
      List.isEmpty_iff, Match.negatives, List.filterMap_eq_nil_iff]
    intro c hc; have := h' c hc; cases c <;> simp_all [Condition.isPath]
  rw [writeLevel, writeMatches, writeConditions_paths h', writeMatches]
  simp only [Option.bind_some, Option.map_some]
  unfold planOrder
  split <;> (try split) <;> simp_all [firstOrder, picks]

theorem writeExistentials_flat {p : Plan} : ∀ {cs : List Condition}, (∀ c ∈ cs, FlatCondition c) →
    writeExistentials p cs = some ((cs.filter (!·.isPath)).map fun c => (c, c))
  | [], _ => by simp [writeExistentials]
  | .path _ :: cs, h => by
    rw [writeExistentials, writeExistentials_flat fun c hc => h c (List.mem_cons_of_mem _ hc)]
    simp [Condition.isPath]
  | .existential e ms :: cs, h => by
    rw [writeExistentials]
    rcases h _ (List.mem_cons_self ..) with h0 | ⟨x, h0, hx⟩
    · simp [Condition.isPath] at h0
    · simp only [Condition.existential.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      rw [writeLevel_single hx, writeExistentials_flat fun c hc => h c (List.mem_cons_of_mem _ hc)]
      simp [Condition.isPath]

/-- **The conditions of the match a plan cuts at a negative condition**: its
path conditions, then the negative conditions the plan writes before the cut,
then the cut, then the rest. -/
theorem writeConditions_cut {p : Plan} {owner : Name} {cs cs' : List Condition} {N : Condition} {k : Name}
    (hcs : ∀ c ∈ cs, FlatCondition c) (hN : N ∈ cs) (hNp : N.isPath = false) (hk : N.key = some k)
    (hkeys : ((cs.filter (!·.isPath)).map (·.key)).Nodup) (hl : p.condCuts.lookup owner = some k)
    (h : writeConditions p owner cs = some cs') :
    ∃ a b, cs' = cs.filter (·.isPath) ++ (a ++ N :: b) ∧
      ∀ c, c ∈ a ↔ c ∈ cs ∧ c.isPath = false ∧ c ≠ N ∧ c.key.any p.condsBefore.contains = true := by
  rw [writeConditions, writeExistentials_flat hcs] at h
  simp only [Option.bind_some, List.partition_eq_filter_filter] at h
  have hplain : ((cs.filter (!·.isPath)).map fun c => (c, c)).filter (·.1.isPlain) = [] := by
    simp only [List.filter_map, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_filter, Function.comp_def]
    intro c hc
    rcases hcs c hc.1 with h0 | ⟨x, rfl, -⟩
    · simp [h0] at hc
    · simp [Condition.isPlain]
  have hoth : ((cs.filter (!·.isPath)).map fun c => (c, c)).filter (not ∘ fun x => x.1.isPlain) =
      (cs.filter (!·.isPath)).map fun c => (c, c) := by
    rw [List.filter_eq_self]
    intro q hq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
    rcases hcs c (List.mem_filter.1 hc).1 with h0 | ⟨x, rfl, -⟩
    · simp [h0] at hc
    · simp [Condition.isPlain]
  rw [hplain, hoth, hl] at h
  generalize hO : (cs.filter (!·.isPath)).map (fun c => (c, c)) = others at h
  have hkeys' : (others.map (·.1.key)).Nodup := by rw [← hO, List.map_map]; exact hkeys
  have hNo : (N, N) ∈ others := by rw [← hO]; exact List.mem_map.2 ⟨N, List.mem_filter.2 ⟨hN, by simp [hNp]⟩, rfl⟩
  obtain ⟨j, hj, hjN⟩ := List.getElem_of_mem hNo
  have hinj : ∀ {i i' : Nat} (hi : i < others.length) (hi' : i' < others.length),
      others[i].1.key = others[i'].1.key → i = i' := fun hi hi' he =>
    (List.Nodup.getElem_inj hkeys' (hi := by simpa using hi) (hj := by simpa using hi')).1 (by simpa using he)
  have hidx : (others.map (·.1.key)).idxOf? (some k) = some j := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨by simpa using hj, by simp [hjN, hk], fun j' hj' he => ?_⟩
    have := hinj (Nat.lt_trans hj' hj) hj (by simpa [hjN, hk] using he)
    omega
  simp only [Option.bind_some, hidx] at h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨a, b, rfl, ha⟩ := planOrder_cut hj rfl ho
  refine ⟨(a.filterMap (others[·]?)).map (·.2), (b.filterMap (others[·]?)).map (·.2), ?_, fun c => ?_⟩
  · rw [filterMap_getElem?_cons hj, hjN]; simp
  · have hm : ∀ q ∈ others, q.2 = q.1 ∧ q.1 ∈ cs ∧ q.1.isPath = false := by
      rw [← hO]; intro q hq
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hq
      simpa using hd
    have hpair : ∀ i (hi : i < others.length), others[i].2 = others[i].1 ∧ others[i].1 ∈ cs ∧
        others[i].1.isPath = false := fun i hi => hm _ (List.getElem_mem hi)
    simp only [List.mem_map, mem_filterMap_getElem?_filter ha]
    constructor
    · rintro ⟨q, ⟨i, hi, hp, rfl⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hpair i hi
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.getElem?_eq_getElem hi, Option.any_some] at hp
      refine ⟨h1 ▸ h2, h1 ▸ h3, fun he => hp.1 (hinj hi hj (by rw [hjN, ← h1, he])), h1 ▸ hp.2⟩
    · rintro ⟨hc, hcp, hcN, hb⟩
      have hco : (c, c) ∈ others := by rw [← hO]; exact List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simp [hcp]⟩, rfl⟩
      obtain ⟨i, hi, hic⟩ := List.getElem_of_mem hco
      refine ⟨(c, c), ⟨i, hi, ?_, hic⟩, rfl⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.getElem?_eq_getElem hi, Option.any_some, hic]
      exact ⟨fun hij => hcN (by subst hij; rw [hjN] at hic; exact (Prod.mk.inj hic).1.symm), hb⟩

/-- **The level a plan cuts at a match**: the matches the plan writes
before it, in some order, then the match, then the rest. -/
theorem writeLevel_cut {p : Plan} {ms W : List Match} (hnd : (ms.map (·.unknown.name)).Nodup) {c : Nat}
    (hc : c < ms.length) (hcut : ms[c].cuts = true)
    (hl : ((levelName ms).bind fun k => p.levelCuts.lookup k) = some ms[c].unknown.name)
    (h : writeLevel p ms = some W) :
    ∃ A w B, W = A ++ w :: B ∧ w.unknown = ms[c].unknown ∧
      writeConditions p ms[c].unknown.name ms[c].conditions = some w.conditions ∧
      ∀ y, y ∈ A.map (·.unknown) ↔ ∃ m ∈ ms, y = m.unknown ∧ m.unknown.name ≠ ms[c].unknown.name ∧
        p.matchesBefore.contains m.unknown.name = true := by
  rw [writeLevel] at h
  obtain ⟨ws, hws, h⟩ := Option.bind_eq_some_iff.1 h
  have hpw := writeMatches_spec hws
  have hlen := hpw.length_eq
  have hidx : ((levelName ms).bind fun k => (p.levelCuts.lookup k).bind fun c' =>
      (ms.map (·.unknown.name)).idxOf? c') = some c := by
    obtain ⟨k, hk, hk'⟩ := Option.bind_eq_some_iff.1 hl
    rw [hk, Option.bind_some, hk', Option.bind_some, List.idxOf?_eq_some_iff]
    refine ⟨by simpa using hc, by simp, fun j hj he => ?_⟩
    have := (List.Nodup.getElem_inj hnd (hi := by simpa using Nat.lt_trans hj hc) (hj := by simpa using hc)).1
      (by simpa using he)
    omega
  rw [hidx] at h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨a, b, rfl, ha⟩ := planOrder_cut hc (by simp [List.getElem?_eq_getElem hc, hcut]) ho
  have hcw : c < ws.length := hlen ▸ hc
  have hR : ∀ i (m : Match), ms[i]? = some m → ∃ w : Match, ws[i]? = some w ∧ w.unknown = m.unknown ∧
      writeConditions p m.unknown.name m.conditions = some w.conditions := fun i m hm => by
    rcases hpw.getElem? i with ⟨-, h2⟩ | ⟨w, m', h1, h2, hr⟩
    · rw [h2] at hm; cases hm
    · rw [hm] at h2; cases h2; exact ⟨w, h1, hr⟩
  have hL : ∀ i (w : Match), ws[i]? = some w → ∃ m : Match, ms[i]? = some m ∧ w.unknown = m.unknown := fun i w hw => by
    rcases hpw.getElem? i with ⟨h1, -⟩ | ⟨w', m, h1, h2, hr⟩
    · rw [h1] at hw; cases hw
    · rw [hw] at h1; cases h1; exact ⟨m, h2, hr.1⟩
  obtain ⟨wc, hwc, hwu, hwcs⟩ := hR c ms[c] (List.getElem?_eq_getElem hc)
  have hwc' : ws[c] = wc := by rw [List.getElem?_eq_getElem hcw] at hwc; exact Option.some.inj hwc
  refine ⟨a.filterMap (ws[·]?), wc, b.filterMap (ws[·]?), hwc' ▸ filterMap_getElem?_cons hcw a b, hwu, hwcs,
    fun y => ?_⟩
  have hname : ∀ i (hi : i < ms.length), ms[i].unknown.name = ms[c].unknown.name → i = c := fun i hi he =>
    (List.Nodup.getElem_inj hnd (hi := by simpa using hi) (hj := by simpa using hc)).1 (by simpa using he)
  simp only [List.mem_map, List.mem_filterMap, ha.mem_iff, List.mem_filter, List.mem_range, Bool.and_eq_true,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨w, ⟨i, ⟨hi, hic, hb⟩, hw⟩, rfl⟩
    obtain ⟨m, hm, hu⟩ := hL i w hw
    rw [List.getElem?_eq_getElem hi] at hm; cases hm
    rw [List.getElem?_eq_getElem hi, Option.any_some] at hb
    exact ⟨ms[i], List.getElem_mem hi, hu, fun he => hic (hname i hi he), hb⟩
  · rintro ⟨m, hm, rfl, hmc, hb⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨w, hw, hu, -⟩ := hR i ms[i] (List.getElem?_eq_getElem hi)
    refine ⟨w, ⟨i, ⟨hi, fun hic => hmc (by subst hic; rfl), ?_⟩, hw⟩, hu⟩
    rw [List.getElem?_eq_getElem hi, Option.any_some]; exact hb

end JinagaSpec
