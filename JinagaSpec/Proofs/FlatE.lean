import JinagaSpec.Proofs.FlatD

namespace JinagaSpec

/-! ## The embedding reaches every correspondence -/

theorem foldl_pick_mem {α : Type} {g : α → α → Bool} : ∀ (b : α) (xs : List α),
    xs.foldl (fun b c => if g c b then c else b) b = b ∨ xs.foldl (fun b c => if g c b then c else b) b ∈ xs
  | _, [] => .inl rfl
  | b, c :: xs => by
    rw [List.foldl_cons]
    split
    · rcases foldl_pick_mem c xs with h | h
      · rw [h]; exact .inr (List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases foldl_pick_mem b xs with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

/-- The order the search takes the nodes in is an order of them. -/
theorem nodeOrder_perm {edges : List Edge} : ∀ (fuel : Nat) (placed : List Name) (xs : List Label),
    (nodeOrder edges fuel placed xs).Perm xs
  | _, _, [] => by simp [nodeOrder]
  | 0, _, _ :: _ => by simp [nodeOrder]
  | fuel + 1, placed, x :: xs => by
    rw [nodeOrder]
    have hb : xs.foldl (fun b c => if edgeCount edges placed c.name > edgeCount edges placed b.name then c else b) x ∈
        x :: xs := by
      rcases foldl_pick_mem (g := fun c b => decide (edgeCount edges placed c.name > edgeCount edges placed b.name)) x xs
        with h | h
      · simp only [decide_eq_true_eq] at h; rw [h]; exact List.mem_cons_self ..
      · simp only [decide_eq_true_eq] at h; exact List.mem_cons_of_mem _ h
    exact ((nodeOrder_perm fuel _ _).cons _).trans (List.perm_cons_erase hb).symm

theorem lookup_eq_some {lam : List (Name × Name)} (h : (lam.map (·.1)).Nodup) {a b : Name} (hab : (a, b) ∈ lam) :
    lam.lookup a = some b := by
  induction lam with
  | nil => cases hab
  | cons q lam ih =>
    obtain ⟨c, d⟩ := q
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.1 hab with he | he
    · cases he; simp [List.lookup]
    · have hca : a ≠ c := fun hc => h.1 ⟨(a, b), he, hc⟩
      simp only [List.lookup, ih h.2 he]
      rw [show (a == c) = false from beq_false_of_ne hca]

theorem lookup_none {lam : List (Name × Name)} {a : Name} (h : a ∉ lam.map (·.1)) : lam.lookup a = none := by
  induction lam with
  | nil => rfl
  | cons q lam ih =>
    obtain ⟨c, d⟩ := q
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup, ih h.2]
    rw [show (a == c) = false from beq_false_of_ne h.1]

theorem mem_of_lookup {lam : List (Name × Name)} {a b : Name} (h : lam.lookup a = some b) : (a, b) ∈ lam := by
  induction lam with
  | nil => cases h
  | cons q lam ih =>
    obtain ⟨c, d⟩ := q
    simp only [List.lookup] at h
    split at h
    · rename_i hc; cases h; rw [beq_iff_eq.1 hc]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/-- A map with distinct keys, read back key by key. -/
theorem map_lookup_self : ∀ {lam : List (Name × Name)}, (lam.map (·.1)).Nodup →
    (lam.map (·.1)).map (fun a => (a, (lam.lookup a).getD a)) = lam
  | [], _ => rfl
  | (a, b) :: lam, h => by
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    simp only [List.lookup, beq_self_eq_true, Option.getD_some, List.cons.injEq, true_and]
    conv => rhs; rw [← map_lookup_self h.2]
    refine List.map_congr_left fun c hc => ?_
    rw [show (c == a) = false from beq_false_of_ne fun he => h.1 (he ▸ hc)]

theorem findSome?_ne_none {α β : Type} {l : List α} {g : α → Option β} {a : α} (ha : a ∈ l) (h : g a ≠ none) :
    l.findSome? g ≠ none := fun hn => h (List.findSome?_eq_none_iff.1 hn a ha)

/-- **The embedding reaches every map `σ` the edges fit**: if each node has
a site of its type at its image under `σ`, distinct nodes distinct images,
none an image `φ` already takes, and every edge of the feed between labels
`σ` maps is one of the rule's there, then `embedNodes` reaches some `φ'`
that reads as `σ`; so it finds something if `k` does there. -/
theorem embedNodes_complete {α : Type} {sites : List Match} {ruleEdges feedEdges : List Edge}
    {k : List (Name × Name) → Option α} {σ : Name → Option Name}
    (hedge : ∀ a pc, (a, pc) ∈ feedEdges → ∀ a' b', σ a = some a' → σ pc.labelRight = some b' →
      edgeIn ruleEdges a' { pc with labelRight := b' } = true)
    (hk : ∀ φ : List (Name × Name), (∀ y, φ.lookup y = σ y) → k φ ≠ none) :
    ∀ (xs : List Label) (φ : List (Name × Name)), (xs.map (·.name)).Nodup →
      (∀ y, φ.lookup y = if y ∈ xs.map (·.name) then none else σ y) →
      (∀ x ∈ xs, ∃ m ∈ sites, m.unknown.type = x.type ∧ σ x.name = some m.unknown.name ∧ ∀ p ∈ φ, p.2 ≠ m.unknown.name) →
      (∀ x ∈ xs, ∀ x' ∈ xs, σ x.name = σ x'.name → x.name = x'.name) →
      embedNodes sites ruleEdges feedEdges k xs φ ≠ none
  | [], φ, _, hφ, _, _ => by
    rw [embedNodes]; exact hk φ fun y => by simpa using hφ y
  | x :: xs, φ, hnd, hφ, hsite, hinj => by
    rw [embedNodes]
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨m, hm, ht, hσ, hfree⟩ := hsite x (List.mem_cons_self ..)
    refine findSome?_ne_none (a := m) (List.mem_filter.2 ⟨hm, ?_⟩) ?_
    · simp only [ht, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        List.any_eq_false, beq_iff_eq]
      refine ⟨fun p hp => hfree p hp, ?_⟩
      simp only [fits, List.all_eq_true]
      intro e he
      obtain ⟨a, pc⟩ := e
      have himg : ∀ y v, (if (y == x.name) = true then some m.unknown.name else φ.lookup y) = some v → σ y = some v := by
        intro y v hv
        split at hv
        · rename_i hy; rw [beq_iff_eq.1 hy, hσ, hv]
        · rw [hφ y] at hv; split at hv
          · cases hv
          · exact hv
      simp only
      split
      · split
        · rename_i _ a' b' ha hb
          exact hedge a pc he a' b' (himg a a' ha) (himg _ b' hb)
        · rfl
      · rfl
    · refine embedNodes_complete hedge hk xs _ hnd.2 (fun y => ?_) (fun x' hx' => ?_) (fun x₁ h₁ x₂ h₂ =>
        hinj x₁ (List.mem_cons_of_mem _ h₁) x₂ (List.mem_cons_of_mem _ h₂))
      · simp only [List.lookup]
        by_cases hy : y = x.name
        · subst hy
          simp only [beq_self_eq_true, hσ]
          simp only [hnd.1, ↓reduceIte]
        · rw [show (y == x.name) = false from beq_false_of_ne hy, hφ y]
          simp only [List.map_cons, List.mem_cons, hy, false_or]
      · obtain ⟨m', hm', ht', hσ', hfree'⟩ := hsite x' (List.mem_cons_of_mem _ hx')
        refine ⟨m', hm', ht', hσ', fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · intro he
          have := hinj x (List.mem_cons_self ..) x' (List.mem_cons_of_mem _ hx') (by rw [hσ, hσ']; exact congrArg some he)
          exact hnd.1 (this ▸ List.mem_map_of_mem hx')
        · exact hfree' p hp

end JinagaSpec
