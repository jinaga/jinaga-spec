import JinagaSpec.Proofs.FlatB

namespace JinagaSpec

/-! ## Orders are permutations -/

theorem picks_perm {α : Type} : ∀ {xs : List α} {x : α} {rest : List α}, (x, rest) ∈ picks xs → xs.Perm (x :: rest)
  | [], _, _, h => by simp [picks] at h
  | y :: ys, x, rest, h => by
    simp only [picks, List.mem_cons, List.mem_map] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨z, zs⟩, hz, h⟩
    · exact .refl _
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ((picks_perm hz).cons y).trans (.swap _ _ _)

theorem firstOrder_perm {α : Type} {needs : α → α → Bool} : ∀ {k : Nat} {xs l : List α},
    firstOrder needs k xs = some l → l.Perm xs
  | _, [], l, h => by simp [firstOrder] at h; subst h; exact .refl _
  | 0, _ :: _, _, h => by simp [firstOrder] at h
  | k + 1, x :: xs, l, h => by
    simp only [firstOrder, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨y, rest⟩, hy, l', hl', rfl⟩ := h
    exact ((firstOrder_perm hl').cons y).trans (picks_perm (List.mem_of_find?_eq_some hy)).symm

theorem splits_perm {α : Type} : ∀ {xs s r : List α}, (s, r) ∈ splits xs → xs.Perm (s ++ r)
  | [], s, r, h => by simp [splits] at h; obtain ⟨rfl, rfl⟩ := h; exact .refl _
  | x :: xs, s, r, h => by
    simp only [splits, List.mem_flatMap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨⟨s', r'⟩, hp, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h
    · exact ((splits_perm hp).cons x).trans List.perm_middle.symm
    · exact (splits_perm hp).cons x

/-- **Every order `cutOrders` lists is a permutation.** -/
theorem cutOrders_perm {needs : Nat → Nat → Bool} {cuts : Nat → Bool} {k : Nat} {o : List Nat}
    (h : o ∈ cutOrders needs cuts k) : o.Perm (List.range k) := by
  unfold cutOrders at h
  split at h
  · obtain ⟨l, hl, rfl⟩ : ∃ l, firstOrder needs (List.range k).length (List.range k) = some l ∧ l = o := by
      simpa [Option.mem_toList] using h
    exact firstOrder_perm hl
  · simp only [List.mem_eraseDups, List.mem_append, Option.mem_toList, List.mem_flatMap, List.mem_filterMap] at h
    rcases h with h | ⟨⟨s, r⟩, hsr, ⟨c, rest⟩, hc, h⟩
    · exact firstOrder_perm h
    · split at h
      · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
        exact (((firstOrder_perm ha).append ((firstOrder_perm hb).cons c)).trans
          ((picks_perm hc).symm.append_left s)).trans (splits_perm hsr).symm
      · simp at h

theorem filterMap_range_getElem? {α : Type} : ∀ l : List α, (List.range l.length).filterMap (l[·]?) = l
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [List.getElem?_cons_zero, Function.comp_def, List.getElem?_cons_succ]
    rw [filterMap_range_getElem? l]

theorem filterMap_getElem?_perm {α : Type} {l : List α} {o : List Nat} (h : o.Perm (List.range l.length)) :
    (o.filterMap (l[·]?)).Perm l := by
  have := h.filterMap (l[·]?); rwa [filterMap_range_getElem?] at this

/-! ## The writings of a flat specification -/

theorem pointwise_of_mem_choices {α : Type} : ∀ {L : List (List α)} {l : List α}, l ∈ choices L →
    Pointwise (· ∈ ·) l L
  | [], l, h => by simp [choices] at h; subst h; exact .nil
  | xs :: L, l, h => by
    simp only [choices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, hx, l', hl', rfl⟩ := h
    exact .cons hx (pointwise_of_mem_choices hl')

theorem existentialWritings_paths : ∀ {cs : List Condition}, (∀ c ∈ cs, c.isPath = true) → existentialWritings cs = []
  | [], _ => by simp [existentialWritings]
  | .path _ :: cs, h => by
    rw [existentialWritings]; exact existentialWritings_paths fun c hc => h c (List.mem_cons_of_mem _ hc)
  | .existential .. :: _, h => by simpa [Condition.isPath] using h _ (List.mem_cons_self ..)

theorem conditionWritings_paths {cs : List Condition} (h : ∀ c ∈ cs, c.isPath = true) : conditionWritings cs = [cs] := by
  rw [conditionWritings, existentialWritings_paths h]
  simp [cutOrders, firstOrder, choices, List.filter_eq_self.2 h]

/-- A match of path conditions alone is written one way. -/
theorem levelWritings_single {x : Match} (h : ∀ c ∈ x.conditions, c.isPath = true) : levelWritings [x] = [[x]] := by
  obtain ⟨u, cs⟩ := x
  have hn : (Match.mk u cs).cuts = false := by
    simp only [Match.cuts, negativesOf_single (PathNegative.noPositive h), Bool.not_eq_eq_eq_not, Bool.not_false,
      List.isEmpty_iff, Match.negatives, List.filterMap_eq_nil_iff]
    intro c hc; have := h c hc; cases c <;> simp_all [Condition.isPath]
  have h' : ∀ c ∈ cs, c.isPath = true := by simpa using h
  rw [levelWritings, matchWritings, matchWritings, conditionWritings_paths h']
  simp [cutOrders, firstOrder, picks, choices, hn]

theorem choices_singletons {α : Type} : ∀ xs : List α, choices (xs.map fun x => [x]) = [xs]
  | [] => rfl
  | x :: xs => by simp [choices, choices_singletons xs]

/-- A condition of a flat match: a path condition, or a negative condition on
one match of path conditions alone. -/
def FlatCondition (c : Condition) : Prop :=
  c.isPath = true ∨ ∃ x, c = .existential false [x] ∧ ∀ d ∈ x.conditions, d.isPath = true

theorem existentialWritings_flat : ∀ {cs : List Condition}, (∀ c ∈ cs, FlatCondition c) →
    existentialWritings cs = (cs.filter (!·.isPath)).map fun c => (c, [c])
  | [], _ => by simp [existentialWritings]
  | .path _ :: cs, h => by
    rw [existentialWritings, existentialWritings_flat fun c hc => h c (List.mem_cons_of_mem _ hc)]
    simp [Condition.isPath]
  | .existential e ms :: cs, h => by
    rw [existentialWritings, existentialWritings_flat fun c hc => h c (List.mem_cons_of_mem _ hc)]
    rcases h _ (List.mem_cons_self ..) with h0 | ⟨x, h0, hx⟩
    · simp [Condition.isPath] at h0
    · simp only [Condition.existential.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      simp [Condition.isPath, levelWritings_single hx]

/-- **A flat match is written with its conditions in another order**: its
path conditions, then its negative conditions in some order, each as it is. -/
theorem perm_of_mem_conditionWritings {cs cs' : List Condition} (h : ∀ c ∈ cs, FlatCondition c)
    (h' : cs' ∈ conditionWritings cs) : cs'.Perm cs := by
  rw [conditionWritings, existentialWritings_flat h, List.partition_eq_filter_filter] at h'
  have hplain : ((cs.filter (!·.isPath)).map fun c => (c, [c])).filter (·.1.isPlain) = [] := by
    simp only [List.filter_map, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_filter, Function.comp_def]
    intro c hc
    rcases h c hc.1 with h0 | ⟨x, rfl, -⟩
    · simp [h0] at hc
    · simp [Condition.isPlain]
  rw [hplain] at h'
  simp only [List.nil_append, List.mem_flatMap, List.mem_map] at h'
  obtain ⟨o, ho, l, hl, rfl⟩ := h'
  have hoth : ((cs.filter (!·.isPath)).map fun c => (c, [c])).filter (not ∘ fun x => x.1.isPlain) =
      (cs.filter (!·.isPath)).map fun c => (c, [c]) := by
    rw [List.filter_eq_self]
    intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    rcases h c (List.mem_filter.1 hc).1 with h0 | ⟨x, rfl, -⟩
    · simp [h0] at hc
    · simp [Condition.isPlain]
  rw [hoth] at ho hl
  generalize hO : (cs.filter (!·.isPath)).map (fun c => (c, [c])) = others at ho hl
  have hall : (o.filterMap (others[·]?)).map (·.2) = ((o.filterMap (others[·]?)).map (·.1)).map fun c => [c] := by
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hp
    have := List.mem_of_getElem? hi
    rw [← hO] at this
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 this
    rfl
  rw [hall, choices_singletons, List.mem_singleton] at hl
  subst hl hO
  have hperm := filterMap_getElem?_perm (cutOrders_perm ho)
  have := (hperm.map (·.1)).append_left (cs.filter (·.isPath))
  rw [List.map_map] at this
  simp only [Function.comp_def, List.map_id'] at this
  exact this.trans (List.filter_append_perm _ _)

theorem Pointwise.map_right {α β γ : Type} {R : α → γ → Prop} {g : β → γ} :
    ∀ {l : List α} {l' : List β}, Pointwise R l (l'.map g) → Pointwise (fun a b => R a (g b)) l l'
  | [], [], _ => .nil
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: _, _ :: _, .cons h t => .cons h (Pointwise.map_right t)

theorem Pointwise.mono_mem {α β : Type} {R R' : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, Pointwise R l l' → (∀ a b, b ∈ l' → R a b → R' a b) → Pointwise R' l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, f => .cons (f _ _ (List.mem_cons_self ..) h)
      (t.mono_mem fun a b hb => f a b (List.mem_cons_of_mem _ hb))

/-- A writing of a level: its matches in some order, each written some way. -/
theorem mem_levelWritings_inv {ms ws : List Match} (h : ws ∈ levelWritings ms) :
    ∃ msP : List Match, msP.Perm ms ∧
      Pointwise (fun w m => w ∈ (conditionWritings m.conditions).map (.mk m.unknown ·)) ws msP := by
  rw [levelWritings, List.mem_flatMap] at h
  obtain ⟨o, ho, hc⟩ := h
  simp only [matchWritings_eq, List.length_map, List.getElem?_map, Option.map_map] at ho hc
  refine ⟨o.filterMap (ms[·]?), filterMap_getElem?_perm (cutOrders_perm ho), ?_⟩
  have hp := pointwise_of_mem_choices hc
  rw [show o.filterMap (fun i => Option.map ((fun x => x.2) ∘ fun m : Match =>
      (m, (conditionWritings m.conditions).map (Match.mk m.unknown ·))) ms[i]?) =
      (o.filterMap (ms[·]?)).map (fun m => (conditionWritings m.conditions).map (Match.mk m.unknown ·)) from
    (List.map_filterMap ..).symm] at hp
  exact hp.map_right

/-- The matches of a flat level: each condition flat (`FlatCondition`). -/
def FlatMatches (ms : List Match) : Prop := ∀ m ∈ ms, ∀ c ∈ m.conditions, FlatCondition c

/-- **A writing of a flat specification**: its givens, a writing of its
projection, well formed, and its matches those of the specification in some
order, each with its conditions in some order. -/
theorem writing_flat {n W : Specification} (hn : FlatMatches n.matchList) (hW : W ∈ writingsOf n) :
    W.given = n.given ∧ W.projection ∈ projectionWritings n.projection ∧ isWellFormedDeep W = true ∧
      ∃ msP : List Match, msP.Perm n.matchList ∧
        Pointwise (fun w m => w.unknown = m.unknown ∧ w.conditions.Perm m.conditions) W.matchList msP := by
  simp only [writingsOf, List.mem_filter, List.mem_flatMap, List.mem_map] at hW
  obtain ⟨⟨ms, hms, p, hp, rfl⟩, hwf⟩ := hW
  obtain ⟨msP, hperm, hpw⟩ := mem_levelWritings_inv hms
  refine ⟨rfl, hp, hwf, msP, hperm, hpw.mono_mem fun w m hm hw => ?_⟩
  obtain ⟨cs', hcs', rfl⟩ := List.mem_map.1 hw
  exact ⟨rfl, perm_of_mem_conditionWritings (hn m (hperm.subset hm)) hcs'⟩

end JinagaSpec
