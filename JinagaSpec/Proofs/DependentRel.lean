import JinagaSpec.Proofs.DependentWalk
import JinagaSpec.Proofs.FormRewrites
import JinagaSpec.Proofs.PositivesLast

/-!
# Writings, related element by element and reordered

Two writings of a specification (`Specification.Reorders`) have the same
matches and conditions at every depth, each list in its own order. `Corr r xs
ys` says that of two lists: `ys` is `xs` with each element replaced by one
`r`-related to it, reordered. A level and its writing are `Corr RM` related
(`matchesRel_iff`), and so are the levels, the flattened levels and the
negative conditions the walk reads of them (`corr_flatten`, `corr_level`).
-/
namespace JinagaSpec

/-- `ys` is `xs`, each element replaced by one related to it, in some order. -/
def Corr {α β : Type} (r : α → β → Prop) (xs : List α) (ys : List β) : Prop :=
  ∃ zs : List (α × β), zs.map (·.1) = xs ∧ (zs.map (·.2)).Perm ys ∧ ∀ p ∈ zs, r p.1 p.2

/-- A permutation of the images is the image of a permutation. -/
theorem perm_lift {α β : Type} (f : α → β) {l1 l2 : List β} (h : l1.Perm l2) :
    ∀ zs : List α, zs.map f = l1 → ∃ ws : List α, ws.Perm zs ∧ ws.map f = l2 := by
  induction h with
  | nil => intro zs h; exact ⟨[], by simp_all⟩
  | cons a _ ih =>
    rintro (_ | ⟨z, zs⟩) h
    · simp at h
    · simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨ws, hp, hw⟩ := ih zs h.2
      exact ⟨z :: ws, hp.cons z, by simp [hw, ← h.1]⟩
  | swap a b l =>
    rintro (_ | ⟨z1, _ | ⟨z2, zs⟩⟩) h <;> simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq] at h
    · simp at h
    · exact ⟨z2 :: z1 :: zs, .swap .., by simp [← h.1, ← h.2.1, ← h.2.2]⟩
  | trans _ _ ih1 ih2 =>
    intro zs h
    obtain ⟨ws, hp, hw⟩ := ih1 zs h
    obtain ⟨vs, hp', hv⟩ := ih2 ws hw
    exact ⟨vs, hp'.trans hp, hv⟩

theorem perm_flatMap {α β : Type} (g : α → List β) {l1 l2 : List α} (h : l1.Perm l2) :
    (l1.flatMap g).Perm (l2.flatMap g) := by
  induction h with
  | nil => exact .refl _
  | cons a _ ih => simpa using ih.append_left (g a)
  | swap a b l => simpa using List.perm_append_comm_assoc (g b) (g a) (l.flatMap g)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem filter_eq_flatMap {α : Type} (p : α → Bool) (l : List α) : l.filter p = l.flatMap fun x => if p x then [x] else [] := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x <;> simp [h, ih]

namespace Corr
variable {α β γ δ : Type} {r : α → β → Prop}

theorem nil : Corr r [] [] := ⟨[], rfl, .refl _, nofun⟩

theorem cons {x : α} {y : β} {xs : List α} {ys : List β} (h : r x y) (h' : Corr r xs ys) : Corr r (x :: xs) (y :: ys) :=
  let ⟨zs, h1, h2, h3⟩ := h'
  ⟨(x, y) :: zs, by simp [h1], by simpa using h2, by
    intro p hp; rcases List.mem_cons.1 hp with rfl | hp
    · exact h
    · exact h3 p hp⟩

theorem append {xs xs' : List α} {ys ys' : List β} (h : Corr r xs ys) (h' : Corr r xs' ys') : Corr r (xs ++ xs') (ys ++ ys') :=
  let ⟨zs, h1, h2, h3⟩ := h
  let ⟨zs', h1', h2', h3'⟩ := h'
  ⟨zs ++ zs', by simp [h1, h1'], by simpa using h2.append h2', by
    intro p hp; rcases List.mem_append.1 hp with hp | hp
    · exact h3 p hp
    · exact h3' p hp⟩

theorem perm {xs : List α} {ys ys' : List β} (h : Corr r xs ys) (hp : ys.Perm ys') : Corr r xs ys' :=
  let ⟨zs, h1, h2, h3⟩ := h; ⟨zs, h1, h2.trans hp, h3⟩

theorem symm {xs : List α} {ys : List β} (h : Corr r xs ys) : Corr (fun y x => r x y) ys xs := by
  obtain ⟨zs, h1, h2, h3⟩ := h
  obtain ⟨ws, hp, hw⟩ := perm_lift (·.2) h2 zs rfl
  refine ⟨ws.map fun p => (p.2, p.1), by simp [hw, Function.comp_def], ?_, ?_⟩
  · have := hp.map (·.1); simp only [List.map_map, Function.comp_def] at this ⊢; rw [← h1]; exact this
  · intro p hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
    exact h3 q (hp.subset hq)

theorem perm_left {xs xs' : List α} {ys : List β} (h : Corr r xs ys) (hp : xs.Perm xs') : Corr r xs' ys :=
  (h.symm.perm hp).symm

theorem mono {s : α → β → Prop} {xs : List α} {ys : List β} (h : Corr r xs ys) (hrs : ∀ x y, r x y → s x y) :
    Corr s xs ys :=
  let ⟨zs, h1, h2, h3⟩ := h; ⟨zs, h1, h2, fun p hp => hrs _ _ (h3 p hp)⟩

theorem both {xs : List α} {ys : List β} (h : Corr r xs ys) : Both r xs ys := by
  obtain ⟨zs, rfl, h2, h3⟩ := h
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact ⟨p.2, h2.subset (List.mem_map_of_mem hp), h3 p hp⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (h2.symm.subset hy)
    exact ⟨p.1, List.mem_map_of_mem hp, h3 p hp⟩

theorem flatMap {s : γ → δ → Prop} {f : α → List γ} {g : β → List δ} {xs : List α} {ys : List β}
    (h : Corr r xs ys) (hfg : ∀ x y, r x y → Corr s (f x) (g y)) : Corr s (xs.flatMap f) (ys.flatMap g) := by
  obtain ⟨zs, rfl, h2, h3⟩ := h
  refine Corr.perm ?_ (perm_flatMap g h2)
  clear h2
  induction zs with
  | nil => exact .nil
  | cons p zs ih =>
    simpa using (hfg p.1 p.2 (h3 p (.head _))).append (ih fun q hq => h3 q (.tail _ hq))

theorem map {s : γ → δ → Prop} {f : α → γ} {g : β → δ} {xs : List α} {ys : List β}
    (h : Corr r xs ys) (hfg : ∀ x y, r x y → s (f x) (g y)) : Corr s (xs.map f) (ys.map g) := by
  have := h.flatMap (f := fun x => [f x]) (g := fun y => [g y]) fun x y hr => Corr.cons (hfg x y hr) .nil
  have e : ∀ {ε ζ : Type} (k : ε → ζ) (l : List ε), l.flatMap (fun x => [k x]) = l.map k := fun k l => by
    induction l <;> simp_all
  rwa [e, e] at this

theorem filter {p : α → Bool} {q : β → Bool} {xs : List α} {ys : List β} (h : Corr r xs ys)
    (hpq : ∀ x y, r x y → p x = q y) : Corr r (xs.filter p) (ys.filter q) := by
  have := h.flatMap (f := fun x => if p x then [x] else []) (g := fun y => if q y then [y] else []) fun x y hr => by
    rw [hpq x y hr]; split
    · exact .cons hr .nil
    · exact .nil
  simpa [filter_eq_flatMap] using this

end Corr

/-! ## Matches and conditions written again -/

/-- A match written again: the same unknown, its conditions written again in
some order. -/
abbrev RM (m m' : Match) : Prop := ReordersMatches [m] [m']

/-- A condition written again: the same path condition, or the same
existential condition with its matches written again in some order. -/
abbrev RC (c c' : Condition) : Prop := ReordersConditions [c] [c']

mutual
  theorem reordersMatches_iff : ∀ (ms ms' : List Match),
      ReordersMatches ms ms' ↔ ∃ zs : List (Match × Match), zs.map (·.1) = ms ∧ zs.map (·.2) = ms' ∧ ∀ p ∈ zs, RM p.1 p.2
    | [], [] => by simp [ReordersMatches]
    | [], _ :: _ | .mk .. :: _, [] => by
      simp only [ReordersMatches, false_iff]; rintro ⟨_ | _, h1, h2, -⟩ <;> simp_all
    | .mk u cs :: ms, .mk u' cs' :: ms' => by
      rw [ReordersMatches, reordersMatches_iff ms ms']
      constructor
      · rintro ⟨hu, hc, zs, h1, h2, h3⟩
        refine ⟨(.mk u cs, .mk u' cs') :: zs, by simp [h1], by simp [h2], ?_⟩
        intro p hp; rcases List.mem_cons.1 hp with rfl | hp
        · simp only [RM, ReordersMatches]; exact ⟨hu, hc, trivial⟩
        · exact h3 p hp
      · rintro ⟨_ | ⟨z, zs⟩, h1, h2, h3⟩
        · simp at h1
        simp only [List.map_cons, List.cons.injEq] at h1 h2
        have hz := h3 z (.head _)
        rw [h1.1, h2.1] at hz
        simp only [RM, ReordersMatches] at hz
        exact ⟨hz.1, hz.2.1, zs, h1.2, h2.2, fun p hp => h3 p (.tail _ hp)⟩
end

theorem reordersConditions_iff : ∀ (cs cs' : List Condition),
    ReordersConditions cs cs' ↔ ∃ zs : List (Condition × Condition), zs.map (·.1) = cs ∧ zs.map (·.2) = cs' ∧ ∀ p ∈ zs, RC p.1 p.2
  | [], [] => by simp [ReordersConditions]
  | [], c :: _ | c :: _, [] => by
    have h0 : ∀ cs, ¬ ReordersConditions [] (c :: cs) ∧ ¬ ReordersConditions (c :: cs) [] := by
      intro cs; cases c <;> simp [ReordersConditions]
    first | simp only [(h0 _).1, false_iff] | simp only [(h0 _).2, false_iff]
    rintro ⟨_ | _, h1, h2, -⟩ <;> simp_all
  | c :: cs, c' :: cs' => by
    have key : ReordersConditions (c :: cs) (c' :: cs') ↔ RC c c' ∧ ReordersConditions cs cs' := by
      cases c <;> cases c' <;> simp [ReordersConditions, and_assoc]
    rw [key, reordersConditions_iff cs cs']
    constructor
    · rintro ⟨hc, zs, h1, h2, h3⟩
      refine ⟨(c, c') :: zs, by simp [h1], by simp [h2], ?_⟩
      intro p hp; rcases List.mem_cons.1 hp with rfl | hp
      · exact hc
      · exact h3 p hp
    · rintro ⟨_ | ⟨z, zs⟩, h1, h2, h3⟩
      · simp at h1
      simp only [List.map_cons, List.cons.injEq] at h1 h2
      have hz := h3 z (.head _)
      rw [h1.1, h2.1] at hz
      exact ⟨hz, zs, h1.2, h2.2, fun p hp => h3 p (.tail _ hp)⟩

theorem corr_of_pw {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β}
    (h : ∃ zs : List (α × β), zs.map (·.1) = xs ∧ zs.map (·.2) = ys ∧ ∀ p ∈ zs, r p.1 p.2) : Corr r xs ys :=
  let ⟨zs, h1, h2, h3⟩ := h; ⟨zs, h1, h2 ▸ .refl _, h3⟩

theorem corr_iff_reorders {α β : Type} {r : α → β → Prop} {R : List α → List β → Prop}
    (hR : ∀ xs ys, R xs ys ↔ ∃ zs : List (α × β), zs.map (·.1) = xs ∧ zs.map (·.2) = ys ∧ ∀ p ∈ zs, r p.1 p.2)
    {xs : List α} {ys : List β} : Corr r xs ys ↔ ∃ l, R xs l ∧ l.Perm ys := by
  constructor
  · rintro ⟨zs, h1, h2, h3⟩; exact ⟨zs.map (·.2), (hR _ _).2 ⟨zs, h1, rfl, h3⟩, h2⟩
  · rintro ⟨l, hl, hp⟩; exact (corr_of_pw ((hR _ _).1 hl)).perm hp

/-- A level and its writing (`MatchesRel id`). -/
theorem matchesRel_iff {ms ms' : List Match} : MatchesRel id ms ms' ↔ Corr RM ms ms' := by
  rw [MatchesRel, relabelMatches_id, corr_iff_reorders reordersMatches_iff]

theorem rm_iff {u u' : Label} {cs cs' : List Condition} : RM (.mk u cs) (.mk u' cs') ↔ u = u' ∧ Corr RC cs cs' := by
  simp only [RM, ReordersMatches, and_true, corr_iff_reorders reordersConditions_iff]

theorem rc_path {pc : PathCondition} {c' : Condition} : RC (.path pc) c' ↔ c' = .path pc := by
  cases c' <;> simp [RC, ReordersConditions, eq_comm]

theorem rc_existential {e : Bool} {ms : List Match} {c' : Condition} :
    RC (.existential e ms) c' ↔ ∃ ms', c' = .existential e ms' ∧ Corr RM ms ms' := by
  cases c' with
  | path => simp [RC, ReordersConditions]
  | existential e' ms' =>
    simp only [RC, ReordersConditions, and_true, Condition.existential.injEq, ← matchesRel_iff, MatchesRel,
      relabelMatches_id]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨ms', ⟨rfl, rfl⟩, h⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, h⟩; exact ⟨rfl, h⟩

theorem RM.unknown {m m' : Match} (h : RM m m') : m.unknown = m'.unknown := by
  obtain ⟨u, cs⟩ := m; obtain ⟨u', cs'⟩ := m'; exact (rm_iff.1 h).1

theorem RM.conditions {m m' : Match} (h : RM m m') : Corr RC m.conditions m'.conditions := by
  obtain ⟨u, cs⟩ := m; obtain ⟨u', cs'⟩ := m'; exact (rm_iff.1 h).2

theorem RC.isPath {c c' : Condition} (h : RC c c') : c.isPath = c'.isPath := by
  cases c with
  | path => rw [rc_path.1 h]
  | existential => obtain ⟨_, rfl, -⟩ := rc_existential.1 h; rfl

theorem Corr.mono' {α β : Type} {r s : α → β → Prop} {xs : List α} {ys : List β} (h : Corr r xs ys)
    (hrs : ∀ x ∈ xs, ∀ y ∈ ys, r x y → s x y) : Corr s xs ys := by
  obtain ⟨zs, rfl, h2, h3⟩ := h
  exact ⟨zs, rfl, h2, fun p hp => hrs _ (List.mem_map_of_mem hp) _ (h2.subset (List.mem_map_of_mem hp)) (h3 p hp)⟩

theorem Corr.withMem {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β} (h : Corr r xs ys) :
    Corr (fun x y => r x y ∧ x ∈ xs ∧ y ∈ ys) xs ys :=
  h.mono' fun _ hx _ hy hr => ⟨hr, hx, hy⟩

theorem Corr.flatMap' {α β γ δ : Type} {r : α → β → Prop} {s : γ → δ → Prop} {f : α → List γ} {g : β → List δ}
    {xs : List α} {ys : List β} (h : Corr r xs ys) (hfg : ∀ x ∈ xs, ∀ y ∈ ys, r x y → Corr s (f x) (g y)) :
    Corr s (xs.flatMap f) (ys.flatMap g) :=
  h.withMem.flatMap fun _ _ ⟨hr, hx, hy⟩ => hfg _ hx _ hy hr

mutual
  /-- Writing again is symmetric. -/
  theorem rm_symm : ∀ (m m' : Match), RM m m' → RM m' m
    | .mk u cs, .mk u' cs', h =>
      have hm := rm_iff.1 h
      rm_iff.2 ⟨hm.1.symm, hm.2.symm.mono' fun c' _ c _hc h => rc_symm c c' h⟩
  termination_by m => sizeOf m
  decreasing_by have := List.sizeOf_lt_of_mem _hc; simp; omega

  theorem rc_symm : ∀ (c c' : Condition), RC c c' → RC c' c
    | .path pc, c', h => by rw [rc_path.1 h]; exact rc_path.2 rfl
    | .existential e ms, c', h =>
      have hc := rc_existential.1 h
      have : RC (.existential e hc.choose) (.existential e ms) := rc_existential.2
        ⟨ms, rfl, hc.choose_spec.2.symm.mono' fun x' _ x hx h => rm_symm x x' h⟩
      hc.choose_spec.1 ▸ this
  termination_by c => sizeOf c
  decreasing_by have := List.sizeOf_lt_of_mem hx; simp; omega
end

/-- Pair two lists whose middle components agree. -/
theorem compose_pairs {α β γ : Type} : ∀ (p1 : List (α × β)) (ws : List (β × γ)), ws.map (·.1) = p1.map (·.2) →
    ∃ zs : List (α × γ), zs.map (·.1) = p1.map (·.1) ∧ zs.map (·.2) = ws.map (·.2) ∧
      ∀ q ∈ zs, ∃ a ∈ p1, ∃ b ∈ ws, q = (a.1, b.2) ∧ a.2 = b.1
  | [], [], _ => ⟨[], rfl, rfl, nofun⟩
  | a :: p1, b :: ws, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨zs, h1, h2, h3⟩ := compose_pairs p1 ws e.2
    refine ⟨(a.1, b.2) :: zs, by simp [h1], by simp [h2], fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨a, .head _, b, .head _, rfl, e.1.symm⟩
    · obtain ⟨a', ha', b', hb', h⟩ := h3 q hq; exact ⟨a', .tail _ ha', b', .tail _ hb', h⟩
  | [], _ :: _, e | _ :: _, [], e => by simp at e

theorem Corr.trans {α β γ : Type} {r : α → β → Prop} {s : β → γ → Prop} {xs : List α} {ys : List β} {zs : List γ}
    (h : Corr r xs ys) (h' : Corr s ys zs) : Corr (fun x z => ∃ y, r x y ∧ s y z) xs zs := by
  obtain ⟨p1, rfl, hp1, hr1⟩ := h
  obtain ⟨p2, e2, hp2, hr2⟩ := h'
  obtain ⟨ws, hw, ew⟩ := perm_lift (·.1) hp1.symm p2 e2
  obtain ⟨q, h1, h2, h3⟩ := compose_pairs p1 ws ew
  refine ⟨q, h1, h2 ▸ (hw.map _).trans hp2, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, rfl, e⟩ := h3 x hx
  exact ⟨a.2, hr1 a ha, e ▸ hr2 b (hw.subset hb)⟩

mutual
  /-- Writing again is transitive. -/
  theorem rm_trans : ∀ (m m' m'' : Match), RM m m' → RM m' m'' → RM m m''
    | .mk u cs, .mk u' cs', .mk u'' cs'', h, h' =>
      have hm := rm_iff.1 h; have hm' := rm_iff.1 h'
      rm_iff.2 ⟨hm.1.trans hm'.1, (hm.2.trans hm'.2).mono' fun c _hc c'' _ ⟨c', h1, h2⟩ => rc_trans c c' c'' h1 h2⟩
  termination_by m => sizeOf m
  decreasing_by have := List.sizeOf_lt_of_mem _hc; simp; omega

  theorem rc_trans : ∀ (c c' c'' : Condition), RC c c' → RC c' c'' → RC c c''
    | .path pc, c', c'', h, h' => by rw [rc_path.1 h] at h'; exact h'
    | .existential e ms, c', c'', h, h' => by
      obtain ⟨ms', rfl, hc⟩ := rc_existential.1 h
      obtain ⟨ms'', rfl, hc'⟩ := rc_existential.1 h'
      exact rc_existential.2 ⟨ms'', rfl, (hc.trans hc').mono' fun x hx z _ ⟨y, h1, h2⟩ => rm_trans x y z h1 h2⟩
  termination_by c => sizeOf c
  decreasing_by have := List.sizeOf_lt_of_mem hx; simp; omega
end

theorem Corr.rmSymm {ms ms' : List Match} (h : Corr RM ms ms') : Corr RM ms' ms := h.symm.mono fun _ _ => rm_symm _ _

/-! ## What the walk reads of a level written again -/

/-- A negative condition, as a list of its level. -/
def negOf : Condition → List (List Match)
  | .existential false ms => [ms]
  | _ => []

theorem flatten_cons_eq (u : Label) (cs : List Condition) (rest : List Match) :
    flatten (.mk u cs :: rest) = .mk u (cs.filter (!·.isPositive)) :: (cs.flatMap liftedOf ++ flatten rest) := by
  rw [flatten, flattenMatches_cons, flattenConditions_eq]

theorem flatten_eq_flatMap : ∀ ms : List Match, flatten ms = ms.flatMap fun m => flatten [m]
  | [] => by simp [flatten, flattenMatches]
  | .mk u cs :: rest => by
    rw [List.flatMap_cons, flatten_cons_eq, flatten_eq_flatMap rest, flatten_cons_eq u cs []]
    simp [flatten, flattenMatches]

theorem negatives_eq : ∀ m : Match, m.negatives = m.conditions.flatMap negOf
  | .mk _ [] => rfl
  | .mk u (c :: cs) => by
    rw [negatives_mk, negatives_eq (.mk u cs)]; cases c with
    | path => rfl
    | existential e ms => cases e <;> rfl

theorem RC.isPositive {c c' : Condition} (h : RC c c') : c.isPositive = c'.isPositive := by
  cases c with
  | path => rw [rc_path.1 h]
  | existential e => obtain ⟨_, rfl, -⟩ := rc_existential.1 h; cases e <;> rfl

/-- A unit written again flattens to its flattened level written again. -/
theorem corr_flatten_one : ∀ (m m' : Match), RM m m' → Corr RM (flatten [m]) (flatten [m'])
  | .mk u cs, .mk u' cs', h => by
    obtain ⟨rfl, hc⟩ := rm_iff.1 h
    rw [flatten_cons_eq, flatten_cons_eq]
    refine .cons (rm_iff.2 ⟨rfl, hc.filter fun _ _ h => by rw [h.isPositive]⟩) ?_
    simp only [flatten, flattenMatches, List.append_nil]
    refine hc.flatMap' fun c hcm c' _ h => ?_
    cases c with
    | path => rw [rc_path.1 h]; exact .nil
    | existential e ms =>
      obtain ⟨ms', rfl, hr⟩ := rc_existential.1 h
      cases e with
      | false => exact .nil
      | true =>
        simp only [liftedOf]
        rw [flatten_eq_flatMap ms, flatten_eq_flatMap ms']
        exact hr.flatMap' fun x hx x' _ hxx => corr_flatten_one x x' hxx
termination_by m => sizeOf m
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hcm
  have h2 := List.sizeOf_lt_of_mem hx
  simp at h1 h2 ⊢; omega

theorem corr_flatten {ms ms' : List Match} (h : Corr RM ms ms') : Corr RM (flatten ms) (flatten ms') := by
  rw [flatten_eq_flatMap ms, flatten_eq_flatMap ms']
  exact h.flatMap corr_flatten_one

theorem RM.paths {m m' : Match} (h : RM m m') : RM m.paths m'.paths := by
  obtain ⟨u, cs⟩ := m; obtain ⟨u', cs'⟩ := m'
  obtain ⟨rfl, hc⟩ := rm_iff.1 h
  exact rm_iff.2 ⟨rfl, hc.filter fun _ _ h => h.isPath⟩

/-- A level written again has its level written again. -/
theorem corr_level {ms ms' : List Match} (h : Corr RM ms ms') : Corr RM (level ms) (level ms') :=
  (corr_flatten h).map fun _ _ h => h.paths

theorem RM.negatives {m m' : Match} (h : RM m m') : Corr (Corr RM) m.negatives m'.negatives := by
  rw [negatives_eq, negatives_eq]
  refine h.conditions.flatMap fun c c' h => ?_
  cases c with
  | path => rw [rc_path.1 h]; exact .nil
  | existential e ms =>
    obtain ⟨ms', rfl, hr⟩ := rc_existential.1 h
    cases e with
    | false => exact .cons hr .nil
    | true => exact .nil

/-! ## Feeds related as a form reads them -/

theorem Both.append {α β : Type} {r : α → β → Prop} {xs xs' : List α} {ys ys' : List β} (h : Both r xs ys)
    (h' : Both r xs' ys') : Both r (xs ++ xs') (ys ++ ys') :=
  ⟨fun x hx => (List.mem_append.1 hx).elim (fun hx => let ⟨y, hy, hr⟩ := h.1 x hx; ⟨y, List.mem_append_left _ hy, hr⟩)
      fun hx => let ⟨y, hy, hr⟩ := h'.1 x hx; ⟨y, List.mem_append_right _ hy, hr⟩,
    fun y hy => (List.mem_append.1 hy).elim (fun hy => let ⟨x, hx, hr⟩ := h.2 y hy; ⟨x, List.mem_append_left _ hx, hr⟩)
      fun hy => let ⟨x, hx, hr⟩ := h'.2 y hy; ⟨x, List.mem_append_right _ hx, hr⟩⟩

theorem Both.flatMap {α β γ δ : Type} {r : α → β → Prop} {s : γ → δ → Prop} {f : α → List γ} {g : β → List δ}
    {xs : List α} {ys : List β} (h : Both r xs ys) (hfg : ∀ x y, r x y → Both s (f x) (g y)) :
    Both s (xs.flatMap f) (ys.flatMap g) := by
  refine ⟨fun z hz => ?_, fun w hw => ?_⟩
  · obtain ⟨x, hx, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨y, hy, hr⟩ := h.1 x hx
    obtain ⟨w, hw, hs⟩ := (hfg x y hr).1 z hz
    exact ⟨w, List.mem_flatMap.2 ⟨y, hy, hw⟩, hs⟩
  · obtain ⟨y, hy, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨x, hx, hr⟩ := h.2 y hy
    obtain ⟨z, hz, hs⟩ := (hfg x y hr).2 w hw
    exact ⟨z, List.mem_flatMap.2 ⟨x, hx, hz⟩, hs⟩

theorem Both.congr {α β : Type} {r : α → β → Prop} {xs xs' : List α} {ys ys' : List β} (h : Both r xs ys)
    (hx : ∀ x, x ∈ xs' ↔ x ∈ xs) (hy : ∀ y, y ∈ ys' ↔ y ∈ ys) : Both r xs' ys' :=
  ⟨fun x h' => let ⟨y, hy', hr⟩ := h.1 x ((hx x).1 h'); ⟨y, (hy y).2 hy', hr⟩,
    fun y h' => let ⟨x, hx', hr⟩ := h.2 y ((hy y).1 h'); ⟨x, (hx x).2 hx', hr⟩⟩

theorem Both.symm {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β} (h : Both r xs ys) :
    Both (fun y x => r x y) ys xs := ⟨h.2, h.1⟩

theorem Both.mono {α β : Type} {r s : α → β → Prop} {xs : List α} {ys : List β} (h : Both r xs ys)
    (hrs : ∀ x y, r x y → s x y) : Both s xs ys :=
  ⟨fun x hx => let ⟨y, hy, hr⟩ := h.1 x hx; ⟨y, hy, hrs _ _ hr⟩, fun y hy => let ⟨x, hx, hr⟩ := h.2 y hy; ⟨x, hx, hrs _ _ hr⟩⟩

/-- The existential conditions of a feed, on whichever of its matches. -/
def ncs (F : List Match) : List Condition := F.flatMap fun m => m.conditions.filter (!·.isPath)

theorem ncs_append (A B : List Match) : ncs (A ++ B) = ncs A ++ ncs B := by simp [ncs]

theorem pathRel_paths {m m' : Match} : PathRel id m m' ↔ PathRel id m.paths m'.paths := by
  obtain ⟨u, cs⟩ := m; obtain ⟨u', cs'⟩ := m'
  simp [PathRel, Match.paths, Match.unknown, Match.conditions, List.mem_filter, Condition.isPath]

theorem both_paths {F F' : List Match} :
    Both (PathRel id) F F' ↔ Both (PathRel id) (F.map Match.paths) (F'.map Match.paths) := by
  simp only [Both, List.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun _ ⟨m, hm, e⟩ => let ⟨m', hm', hr⟩ := h1 m hm; ⟨_, ⟨m', hm', rfl⟩, e ▸ pathRel_paths.1 hr⟩,
      fun _ ⟨m', hm', e⟩ => let ⟨m, hm, hr⟩ := h2 m' hm'; ⟨_, ⟨m, hm, rfl⟩, e ▸ pathRel_paths.1 hr⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun m hm => let ⟨_, ⟨m', hm', e⟩, hr⟩ := h1 _ ⟨m, hm, rfl⟩; ⟨m', hm', pathRel_paths.2 (e ▸ hr)⟩,
      fun m' hm' => let ⟨_, ⟨m, hm, e⟩, hr⟩ := h2 _ ⟨m', hm', rfl⟩; ⟨m, hm, pathRel_paths.2 (e ▸ hr)⟩⟩

theorem condRel_isPath {c c' : Condition} (h : CondRel id c c') : c'.isPath = c.isPath := by
  cases c with
  | path => cases h; rfl
  | existential => obtain ⟨_, rfl, -⟩ := h; rfl

/-- Two feeds are related as a form reads them exactly when their matches'
unknowns and path conditions are, and their existential conditions. -/
theorem levelRel_iff {F F' : List Match} :
    LevelRel id F F' ↔ Both (PathRel id) (F.map Match.paths) (F'.map Match.paths) ∧ Both (CondRel id) (ncs F) (ncs F') := by
  rw [← both_paths]
  constructor
  · intro h
    refine ⟨h.paths, fun c hc => ?_, fun c' hc' => ?_⟩
    · obtain ⟨m, hm, hc⟩ := List.mem_flatMap.1 hc
      rw [List.mem_filter] at hc
      obtain ⟨m', hm', c', hc', hr⟩ := h.conds m hm c hc.1 (by simpa using hc.2)
      exact ⟨c', List.mem_flatMap.2 ⟨m', hm', List.mem_filter.2 ⟨hc', by simp [condRel_isPath hr]; simpa using hc.2⟩⟩, hr⟩
    · obtain ⟨m', hm', hc'⟩ := List.mem_flatMap.1 hc'
      rw [List.mem_filter] at hc'
      obtain ⟨m, hm, c, hc, hr⟩ := h.conds' m' hm' c' hc'.1 (by simpa using hc'.2)
      exact ⟨c, List.mem_flatMap.2 ⟨m, hm, List.mem_filter.2 ⟨hc, by rw [← condRel_isPath hr]; exact hc'.2⟩⟩, hr⟩
  · rintro ⟨hp, hc⟩
    refine ⟨hp, fun m hm c hcm hpc => ?_, fun m' hm' c' hcm' hpc => ?_⟩
    · obtain ⟨c', hc', hr⟩ := hc.1 c (List.mem_flatMap.2 ⟨m, hm, List.mem_filter.2 ⟨hcm, by simp [hpc]⟩⟩)
      obtain ⟨m', hm', hc'⟩ := List.mem_flatMap.1 hc'
      exact ⟨m', hm', c', (List.mem_filter.1 hc').1, hr⟩
    · obtain ⟨c, hc', hr⟩ := hc.2 c' (List.mem_flatMap.2 ⟨m', hm', List.mem_filter.2 ⟨hcm', by simp [hpc]⟩⟩)
      obtain ⟨m, hm, hc'⟩ := List.mem_flatMap.1 hc'
      exact ⟨m, hm, c, (List.mem_filter.1 hc').1, hr⟩

theorem LevelRel.append {A A' B B' : List Match} (h : LevelRel id A A') (h' : LevelRel id B B') :
    LevelRel id (A ++ B) (A' ++ B') := by
  rw [levelRel_iff] at *
  simp only [List.map_append, ncs_append]
  exact ⟨h.1.append h'.1, h.2.append h'.2⟩

theorem levelRel_of_corr {A A' : List Match} (h : Corr RM A A') : LevelRel id A A' :=
  (matchesRel_iff.2 h).level

theorem pathRel_symm {m m' : Match} (h : PathRel id m m') : PathRel id m' m := by
  obtain ⟨u, cs⟩ := m; obtain ⟨u', cs'⟩ := m'
  simp only [PathRel, Match.unknown, Match.conditions, id] at h ⊢
  obtain ⟨rfl, h1, h2⟩ := h
  exact ⟨rfl, fun pc hc => by obtain ⟨_, h, rfl⟩ := h2 pc hc; exact h, fun pc hc => ⟨pc, h1 pc hc, rfl⟩⟩

theorem condRel_symm {c c' : Condition} (h : CondRel id c c') : CondRel id c' c := by
  cases c with
  | path => cases h; rfl
  | existential e ns =>
    obtain ⟨ns', rfl, h⟩ := h
    exact ⟨ns, rfl, matchesRel_iff.2 (matchesRel_iff.1 h).rmSymm⟩

theorem LevelRel.symm {A A' : List Match} (h : LevelRel id A A') : LevelRel id A' A := by
  rw [levelRel_iff] at *
  exact ⟨h.1.symm.mono fun _ _ => pathRel_symm, h.2.symm.mono fun _ _ => condRel_symm⟩

/-! ## The states a walk adds -/

/-- What a state adds to the feed's matches. -/
def fragOf : List Match × Option (List Match) → List Match
  | (_, none) => []
  | (_, some f) => f

/-- What a state adds to the feed's existential conditions. -/
def filtOf : List Match × Option (List Match) → List Condition
  | (ns, none) => [.existential false (level ns)]
  | (_, some f) => ncs f

theorem mem_ncs_addLast {c : Condition} (hc : c.isPath = false) :
    ∀ {Q : List Match}, Q ≠ [] → ∀ c', c' ∈ ncs (addLast c Q) ↔ c' ∈ ncs Q ∨ c' = c
  | [.mk u cs], _, c' => by
    simp [addLast, Match.addCondition, ncs, Match.conditions, hc]
  | m :: m' :: Q, _, c' => by
    rw [show addLast c (m :: m' :: Q) = m :: addLast c (m' :: Q) from rfl,
      show ncs (m :: addLast c (m' :: Q)) = ncs [m] ++ ncs (addLast c (m' :: Q)) from ncs_append [m] _,
      show ncs (m :: m' :: Q) = ncs [m] ++ ncs (m' :: Q) from ncs_append [m] _, List.mem_append, List.mem_append,
      mem_ncs_addLast hc (List.cons_ne_nil _ _), or_assoc]

theorem paths_walkQ : ∀ (Q : List Match) (S : List (List Match × Option (List Match))),
    (walkQ Q S).map Match.paths = Q.map Match.paths ++ (S.flatMap fragOf).map Match.paths
  | Q, [] => by simp [walkQ]
  | Q, (ns, none) :: S => by
    have := paths_walkQ (addLast (.existential false (level ns)) Q) S
    simp only [walkQ, List.foldl_cons, Cut.applyState] at this ⊢
    rw [this, paths_addLast rfl]; simp [fragOf]
  | Q, (ns, some f) :: S => by
    have := paths_walkQ (Q ++ f) S
    simp only [walkQ, List.foldl_cons, Cut.applyState] at this ⊢
    rw [this]; simp [fragOf]

theorem mem_ncs_walkQ : ∀ {Q : List Match} (S : List (List Match × Option (List Match))), Q ≠ [] →
    ∀ c, c ∈ ncs (walkQ Q S) ↔ c ∈ ncs Q ∨ c ∈ S.flatMap filtOf
  | Q, [], _, c => by simp [walkQ]
  | Q, (ns, none) :: S, hQ, c => by
    have := mem_ncs_walkQ (Q := addLast (.existential false (level ns)) Q) S (addLast_ne_nil _ hQ) c
    simp only [walkQ, List.foldl_cons, Cut.applyState] at this ⊢
    rw [this, mem_ncs_addLast rfl hQ]; simp [filtOf, or_assoc]
  | Q, (ns, some f) :: S, hQ, c => by
    have := mem_ncs_walkQ (Q := Q ++ f) S (by simp [hQ]) c
    simp only [walkQ, List.foldl_cons, Cut.applyState] at this ⊢
    rw [this, ncs_append]; simp [filtOf, or_assoc]

/-- Two states: both filtered, or both restored by related feeds. -/
def StT (st st' : Option (List Match)) : Prop :=
  st = none ∧ st' = none ∨ ∃ f f', st = some f ∧ st' = some f' ∧ LevelRel id f f'

/-- Two conditions written again, in related states. -/
def StRel (p p' : List Match × Option (List Match)) : Prop := Corr RM p.1 p'.1 ∧ StT p.2 p'.2

/-- **States related, feeds related.** -/
theorem walkQ_rel {Q Q' : List Match} {S S' : List (List Match × Option (List Match))} (hQ : Q ≠ []) (hQ' : Q' ≠ [])
    (h : LevelRel id Q Q') (hS : Both StRel S S') : LevelRel id (walkQ Q S) (walkQ Q' S') := by
  rw [levelRel_iff] at *
  rw [paths_walkQ, paths_walkQ]
  refine ⟨h.1.append ?_, (h.2.append ?_).congr (fun c => by rw [mem_ncs_walkQ _ hQ, List.mem_append])
    (fun c => by rw [mem_ncs_walkQ _ hQ', List.mem_append])⟩
  · rw [List.map_flatMap, List.map_flatMap]
    refine hS.flatMap fun p p' ⟨_, hst⟩ => ?_
    rcases p with ⟨ns, st⟩; rcases p' with ⟨ns', st'⟩
    rcases hst with ⟨rfl, rfl⟩ | ⟨f, f', rfl, rfl, hf⟩
    · exact Both.nil
    · exact (levelRel_iff.1 hf).1
  · refine hS.flatMap fun p p' ⟨hn, hst⟩ => ?_
    rcases p with ⟨ns, st⟩; rcases p' with ⟨ns', st'⟩
    rcases hst with ⟨rfl, rfl⟩ | ⟨f, f', rfl, rfl, hf⟩
    · exact Both.cons ⟨_, rfl, matchesRel_iff.2 (corr_level hn)⟩ Both.nil
    · exact (levelRel_iff.1 hf).2

end JinagaSpec
