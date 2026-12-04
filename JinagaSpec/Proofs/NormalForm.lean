import JinagaSpec.NormalForm

/-!
# The normal form is the same for every writing (jinaga-spec#104)

`Specification.normalize_rewrites`: a specification written again, its
unknowns renamed legally (`Specification.LegalRenaming`) and the matches of
every level and the conditions of every match in any order
(`Specification.Reorders`), has the same normal form. Its parts:

* **Sorting forgets order** (`Specification.sorted_reorders`): sorting is by
  keys no two different items share (`matchKey_prefixFree`,
  `conditionKey_prefixFree`, `mergeSort_key_perm`).
* **The search reads no unknown's name.** `Chosen` is what `orderings`
  finds (`mem_orderings`); a choice for one specification is a choice for
  another under a correspondence `ρ` of their unknowns, when each numbering
  scores alike under `ρ` (`Chosen.map`, `Chosen.unmap`). So the two find the
  same named specifications, and the least is the same, since no two
  specifications share a key (`specKey_inj`, `minByKey_congr`):
  `leastNamed_eq_of`.
* **Renaming and reordering are such correspondences**:
  `Specification.leastNamed_relabel` (a renamed specification under the
  renamed numbering is the specification under the numbering: naming twice is
  naming once, `Specification.relabel_relabel`, and a renaming keeps the
  givens and tells the unknowns apart), `Specification.leastNamed_reorders`
  (the identity: a reordering has the same labels, and sorts alike under every
  naming, `Specification.relabel_reorders`).
-/
namespace JinagaSpec

/-! ## Keys

Sorting is by keys (`matchKey`, `conditionKey`) that no two different
matches or conditions share: each is prefix free, so a key followed by
anything determines the item and what follows. Sorting by such a key gives
one list for every order of the same items, so every reordering sorts alike
(`Specification.sorted_reorders`). -/

/-- No key is the start of another: two keys followed by anything agree only
for the same item, followed by the same. -/
abbrev PrefixFree {α : Type} (key : α → List Nat) : Prop :=
  ∀ a b r r', key a ++ r = key b ++ r' → a = b ∧ r = r'

theorem listKey_prefixFree {α : Type} {key : α → List Nat} (h : PrefixFree key) : PrefixFree (listKey key)
  | [], [], _, _, hr => ⟨rfl, by simpa [listKey] using hr⟩
  | [], _ :: _, _, _, hr | _ :: _, [], _, _, hr => by simp [listKey] at hr
  | a :: as, b :: bs, r, r', hr => by
    simp only [listKey, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at hr
    have ⟨h1, h2⟩ := h _ _ _ _ hr
    have ⟨h3, h4⟩ := listKey_prefixFree h _ _ _ _ h2
    exact ⟨by rw [h1, h3], h4⟩

theorem nameKey_prefixFree : PrefixFree nameKey := fun a b r r' h => by
  have ⟨e, h'⟩ := listKey_prefixFree (fun a b r r' h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact ⟨by rw [← Char.ofNat_toNat a, h.1, Char.ofNat_toNat], h.2⟩) _ _ _ _ h
  exact ⟨String.ext e, h'⟩

theorem append_prefixFree {α β γ : Type} {f : γ → α} {g : γ → β} {k₁ : α → List Nat} {k₂ : β → List Nat}
    (h₁ : PrefixFree k₁) (h₂ : PrefixFree k₂) (hfg : ∀ a b, f a = f b → g a = g b → a = b) :
    PrefixFree fun c => k₁ (f c) ++ k₂ (g c) := fun a b r r' h => by
  simp only [List.append_assoc] at h
  obtain ⟨h1, h'⟩ := h₁ _ _ _ _ h
  obtain ⟨h2, rfl⟩ := h₂ _ _ _ _ h'
  exact ⟨hfg a b h1 h2, rfl⟩

theorem labelKey_prefixFree : PrefixFree labelKey :=
  append_prefixFree nameKey_prefixFree nameKey_prefixFree fun a b h1 h2 => by cases a; cases b; cases h1; cases h2; rfl

theorem roleKey_prefixFree : PrefixFree roleKey :=
  append_prefixFree nameKey_prefixFree nameKey_prefixFree fun a b h1 h2 => by cases a; cases b; cases h1; cases h2; rfl

theorem pathKey_prefixFree : PrefixFree pathKey := fun ⟨l, n, r⟩ ⟨l', n', r'⟩ (x x' : List Nat) h => by
  simp only [pathKey, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := listKey_prefixFree roleKey_prefixFree _ _ _ _ h
  obtain ⟨rfl, h2⟩ := nameKey_prefixFree _ _ _ _ h1
  obtain ⟨rfl, rfl⟩ := listKey_prefixFree roleKey_prefixFree _ _ _ _ h2
  exact ⟨rfl, rfl⟩

mutual
  theorem conditionKey_prefixFree : PrefixFree conditionKey
    | .path p, .path q, r, r', h => by
      simp only [conditionKey, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := pathKey_prefixFree _ _ _ _ h
      exact ⟨rfl, rfl⟩
    | .path _, .existential .., _, _, h | .existential .., .path _, _, _, h => by simp [conditionKey] at h
    | .existential e ms, .existential e' ms', r, r', h => by
      simp only [conditionKey, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨he, h⟩ := h
      obtain ⟨rfl, rfl⟩ := matchesKey_prefixFree _ _ _ _ h
      cases e <;> cases e' <;> simp_all

  theorem matchKey_prefixFree : PrefixFree matchKey
    | .mk u cs, .mk u' cs', r, r', h => by
      simp only [matchKey, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := labelKey_prefixFree _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := conditionsKey_prefixFree _ _ _ _ h'
      exact ⟨rfl, rfl⟩

  theorem matchesKey_prefixFree : PrefixFree matchesKey
    | [], [], _, _, h => ⟨rfl, by simpa [matchesKey] using h⟩
    | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [matchesKey] at h
    | m :: ms, m' :: ms', r, r', h => by
      simp only [matchesKey, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := matchKey_prefixFree _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := matchesKey_prefixFree _ _ _ _ h'
      exact ⟨rfl, rfl⟩

  theorem conditionsKey_prefixFree : PrefixFree conditionsKey
    | [], [], _, _, h => ⟨rfl, by simpa [conditionsKey] using h⟩
    | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [conditionsKey] at h
    | c :: cs, c' :: cs', r, r', h => by
      simp only [conditionsKey, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := conditionKey_prefixFree _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := conditionsKey_prefixFree _ _ _ _ h'
      exact ⟨rfl, rfl⟩
end

/-- Sorting by a key two items share only if equal gives one list for every
order of the same items. -/
theorem mergeSort_key_perm {α : Type} {key : α → List Nat} (hk : PrefixFree key) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) :
    l₁.mergeSort (fun a b => key a ≤ key b) = l₂.mergeSort (fun a b => key a ≤ key b) := by
  have sorted := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
    (fun _ _ _ h1 h2 => decide_eq_true (List.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by rcases List.le_total (key a) (key b) with h | h <;> simp [h])
  exact List.Perm.eq_of_pairwise
    (fun a b _ _ h1 h2 => (hk a b [] [] (by simpa using List.le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2))).1)
    (sorted _) (sorted _) ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm))

theorem sortMatches_perm {l l' : List Match} (h : l.Perm l') : sortMatches l = sortMatches l' :=
  mergeSort_key_perm matchKey_prefixFree h

theorem sortConditions_perm {l l' : List Condition} (h : l.Perm l') : sortConditions l = sortConditions l' :=
  mergeSort_key_perm conditionKey_prefixFree h

theorem normalizeEach_perm {l l' : List Match} (h : l.Perm l') : (normalizeEach l).Perm (normalizeEach l') := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => cases x; simp only [normalizeEach]; exact .cons _ ih
  | swap x y _ => cases x; cases y; simp only [normalizeEach]; exact .swap ..
  | trans _ _ ih ih' => exact ih.trans ih'

theorem normalizeConditions_perm {l l' : List Condition} (h : l.Perm l') :
    (normalizeConditions l).Perm (normalizeConditions l') := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => cases x <;> simp only [normalizeConditions] <;> exact .cons _ ih
  | swap x y _ => cases x <;> cases y <;> simp only [normalizeConditions] <;> exact .swap ..
  | trans _ _ ih ih' => exact ih.trans ih'

mutual
  theorem normalizeEach_reorders : ∀ ms l, ReordersMatches ms l → normalizeEach ms = normalizeEach l
    | [], [], _ => rfl
    | .mk u cs :: ms, .mk _ cs' :: ms', h => by
      rw [ReordersMatches] at h
      obtain ⟨rfl, ⟨l, hl, hp⟩, h'⟩ := h
      rw [normalizeEach, normalizeEach, normalizeConditions_reorders cs l hl,
        sortConditions_perm (normalizeConditions_perm hp), normalizeEach_reorders ms ms' h']
    | [], _ :: _, h | _ :: _, [], h => by simp [ReordersMatches] at h

  theorem normalizeConditions_reorders : ∀ cs l, ReordersConditions cs l → normalizeConditions cs = normalizeConditions l
    | [], [], _ => rfl
    | .path _ :: cs, .path _ :: cs', h => by
      rw [ReordersConditions] at h
      obtain ⟨rfl, h'⟩ := h
      rw [normalizeConditions, normalizeConditions, normalizeConditions_reorders cs cs' h']
    | .existential _ ms :: cs, .existential _ ms' :: cs', h => by
      rw [ReordersConditions] at h
      obtain ⟨rfl, ⟨l, hl, hp⟩, h'⟩ := h
      rw [normalizeConditions, normalizeConditions, normalizeEach_reorders ms l hl,
        sortMatches_perm (normalizeEach_perm hp), normalizeConditions_reorders cs cs' h']
    | [], _ :: _, h | _ :: _, [], h | .path _ :: _, .existential .. :: _, h
    | .existential .. :: _, .path _ :: _, h => by simp [ReordersConditions] at h
end

mutual
  theorem normalizeProjection_reorders : ∀ p p', ReordersProjection p p' → normalizeProjection p = normalizeProjection p'
    | .fact _, .fact _, rfl => rfl
    | .composite cs, .composite cs', h => by
      rw [normalizeProjection, normalizeProjection, normalizeComponents_reorders cs cs' h]
    | .fact _, .composite _, h | .composite _, .fact _, h => by simp [ReordersProjection] at h

  theorem normalizeComponents_reorders : ∀ cs cs', ReordersComponents cs cs' → normalizeComponents cs = normalizeComponents cs'
    | [], [], _ => rfl
    | .specification _ ms p :: cs, .specification _ ms' p' :: cs', ⟨rfl, ⟨l, hl, hp⟩, hpp, h⟩ => by
      rw [normalizeComponents, normalizeComponents, normalizeEach_reorders ms l hl, sortMatches_perm (normalizeEach_perm hp),
        normalizeProjection_reorders p p' hpp, normalizeComponents_reorders cs cs' h]
    | [], _ :: _, h | _ :: _, [], h => by simp [ReordersComponents] at h
    | .specification .. :: _, .fact .. :: _, h | .specification .. :: _, .field .. :: _, h
    | .specification .. :: _, .hash .. :: _, h => by simp [ReordersComponents] at h
    | .fact .. :: cs, c' :: cs', h | .field .. :: cs, c' :: cs', h | .hash .. :: cs, c' :: cs', h => by
      cases c' <;> simp only [ReordersComponents, reduceCtorEq, false_and] at h <;>
        simp only [normalizeComponents, h.1, normalizeComponents_reorders cs cs' h.2]
end

/-- **Sorting gives the same for every reordering**: of the matches of any
level and the conditions of any match. -/
theorem Specification.sorted_reorders {s t : Specification} (h : s.Reorders t) : s.sorted = t.sorted := by
  obtain ⟨hg, ⟨l, hl, hp⟩, hproj⟩ := h
  simp only [Specification.sorted, hg, normalizeEach_reorders _ _ hl, sortMatches_perm (normalizeEach_perm hp),
    normalizeProjection_reorders _ _ hproj]


mutual
  theorem projectionKey_prefixFree : PrefixFree projectionKey
    | .fact a, .fact b, r, r', h => by
      simp only [projectionKey, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := nameKey_prefixFree _ _ _ _ h
      exact ⟨rfl, rfl⟩
    | .fact _, .composite _, _, _, h | .composite _, .fact _, _, _, h => by simp [projectionKey] at h
    | .composite cs, .composite cs', r, r', h => by
      simp only [projectionKey, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := componentsKey_prefixFree _ _ _ _ h
      exact ⟨rfl, rfl⟩

  theorem componentKey_prefixFree : PrefixFree componentKey
    | .fact n l, .fact n' l', r, r', h | .hash n l, .hash n' l', r, r', h => by
      simp only [componentKey, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := nameKey_prefixFree _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := nameKey_prefixFree _ _ _ _ h1
      exact ⟨rfl, rfl⟩
    | .field n l f, .field n' l' f', r, r', h => by
      simp only [componentKey, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := nameKey_prefixFree _ _ _ _ h
      obtain ⟨rfl, h2⟩ := nameKey_prefixFree _ _ _ _ h1
      obtain ⟨rfl, rfl⟩ := nameKey_prefixFree _ _ _ _ h2
      exact ⟨rfl, rfl⟩
    | .specification n ms p, .specification n' ms' p', r, r', h => by
      simp only [componentKey, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := nameKey_prefixFree _ _ _ _ h
      obtain ⟨rfl, h2⟩ := matchesKey_prefixFree _ _ _ _ h1
      obtain ⟨rfl, rfl⟩ := projectionKey_prefixFree _ _ _ _ h2
      exact ⟨rfl, rfl⟩
    | .fact .., .field .., _, _, h | .fact .., .hash .., _, _, h | .fact .., .specification .., _, _, h
    | .field .., .fact .., _, _, h | .field .., .hash .., _, _, h | .field .., .specification .., _, _, h
    | .hash .., .fact .., _, _, h | .hash .., .field .., _, _, h | .hash .., .specification .., _, _, h
    | .specification .., .fact .., _, _, h | .specification .., .field .., _, _, h
    | .specification .., .hash .., _, _, h => by simp [componentKey] at h

  theorem componentsKey_prefixFree : PrefixFree componentsKey
    | [], [], _, _, h => ⟨rfl, by simpa [componentsKey] using h⟩
    | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [componentsKey] at h
    | c :: cs, c' :: cs', r, r', h => by
      simp only [componentsKey, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := componentKey_prefixFree _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := componentsKey_prefixFree _ _ _ _ h'
      exact ⟨rfl, rfl⟩
end

/-- Two specifications with one key are one. -/
theorem specKey_inj {s t : Specification} (h : specKey s = specKey t) : s = t := by
  obtain ⟨g, ms, p⟩ := s
  obtain ⟨g', ms', p'⟩ := t
  simp only [specKey, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := listKey_prefixFree labelKey_prefixFree _ _ _ _ h
  obtain ⟨rfl, h2⟩ := matchesKey_prefixFree _ _ _ _ h1
  obtain ⟨rfl, -⟩ := projectionKey_prefixFree _ _ [] [] (by simpa using h2)
  rfl

/-! ## Labels under renaming and reordering -/

mutual
  theorem labelsInMatches_relabel (f : Name → Name) :
      ∀ ms, labelsInMatches (relabelMatches f ms) = (labelsInMatches ms).map f
    | [] => by simp [relabelMatches, labelsInMatches]
    | .mk u cs :: ms => by
      simp only [relabelMatches, labelsInMatches, labelsInConditions_relabel f cs, labelsInMatches_relabel f ms,
        List.map_cons, List.map_append]

  theorem labelsInConditions_relabel (f : Name → Name) :
      ∀ cs, labelsInConditions (relabelConditions f cs) = (labelsInConditions cs).map f
    | [] => by simp [relabelConditions, labelsInConditions]
    | .path _ :: cs => by simp only [relabelConditions, labelsInConditions, labelsInConditions_relabel f cs, List.map_cons]
    | .existential _ ms :: cs => by
      simp only [relabelConditions, labelsInConditions, labelsInMatches_relabel f ms, labelsInConditions_relabel f cs,
        List.map_append]
end

mutual
  theorem labelsInProjection_relabel (f : Name → Name) :
      ∀ p, labelsInProjection (relabelProjection f p) = (labelsInProjection p).map f
    | .fact _ => by simp [relabelProjection, labelsInProjection]
    | .composite cs => by simp only [relabelProjection, labelsInProjection, labelsInComponents_relabel f cs]

  theorem labelsInComponents_relabel (f : Name → Name) :
      ∀ cs, labelsInComponents (relabelComponents f cs) = (labelsInComponents cs).map f
    | [] => by simp [relabelComponents, labelsInComponents]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
      simp only [relabelComponents, labelsInComponents, labelsInComponents_relabel f cs, List.map_cons]
    | .specification _ ms p :: cs => by
      simp only [relabelComponents, labelsInComponents, labelsInMatches_relabel f ms, labelsInProjection_relabel f p,
        labelsInComponents_relabel f cs, List.map_append]
end

theorem Specification.labelsIn_relabel (f : Name → Name) (s : Specification) :
    (s.relabel f).labelsIn = s.labelsIn.map f := by
  simp only [Specification.labelsIn, Specification.relabel, labelsInMatches_relabel, labelsInProjection_relabel,
    List.map_append]

mutual
  /-- Renaming twice is renaming once, by the composite on the labels there are. -/
  theorem relabelMatches_relabel {f g h : Name → Name} :
      ∀ ms, (∀ x ∈ labelsInMatches ms, g (f x) = h x) → relabelMatches g (relabelMatches f ms) = relabelMatches h ms
    | [], _ => by simp [relabelMatches]
    | .mk u cs :: ms, hx => by
      simp only [labelsInMatches, List.mem_cons, List.mem_append] at hx
      simp only [relabelMatches, hx u.name (.inl (.inl rfl)),
        relabelConditions_relabel cs fun x h => hx x (.inl (.inr h)),
        relabelMatches_relabel ms fun x h => hx x (.inr h)]

  theorem relabelConditions_relabel {f g h : Name → Name} :
      ∀ cs, (∀ x ∈ labelsInConditions cs, g (f x) = h x) →
        relabelConditions g (relabelConditions f cs) = relabelConditions h cs
    | [], _ => by simp [relabelConditions]
    | .path pc :: cs, hx => by
      simp only [labelsInConditions, List.mem_cons] at hx
      simp only [relabelConditions, hx pc.labelRight (.inl rfl), relabelConditions_relabel cs fun x h => hx x (.inr h)]
    | .existential _ ms :: cs, hx => by
      simp only [labelsInConditions, List.mem_append] at hx
      simp only [relabelConditions, relabelMatches_relabel ms fun x h => hx x (.inl h),
        relabelConditions_relabel cs fun x h => hx x (.inr h)]
end

mutual
  theorem relabelProjection_relabel {f g h : Name → Name} :
      ∀ p, (∀ x ∈ labelsInProjection p, g (f x) = h x) → relabelProjection g (relabelProjection f p) = relabelProjection h p
    | .fact l, hx => by simp only [relabelProjection, hx l (.head _)]
    | .composite cs, hx => by simp only [relabelProjection, relabelComponents_relabel cs hx]

  theorem relabelComponents_relabel {f g h : Name → Name} :
      ∀ cs, (∀ x ∈ labelsInComponents cs, g (f x) = h x) →
        relabelComponents g (relabelComponents f cs) = relabelComponents h cs
    | [], _ => by simp [relabelComponents]
    | .fact _ l :: cs, hx | .field _ l _ :: cs, hx | .hash _ l :: cs, hx => by
      simp only [labelsInComponents, List.mem_cons] at hx
      simp only [relabelComponents, hx l (.inl rfl), relabelComponents_relabel cs fun x h => hx x (.inr h)]
    | .specification _ ms p :: cs, hx => by
      simp only [labelsInComponents, List.mem_append] at hx
      simp only [relabelComponents, relabelMatches_relabel ms fun x h => hx x (.inl (.inl h)),
        relabelProjection_relabel p fun x h => hx x (.inl (.inr h)), relabelComponents_relabel cs fun x h => hx x (.inr h)]
end

theorem Specification.relabel_relabel {f g h : Name → Name} {s : Specification}
    (hx : ∀ x ∈ s.labelsIn, g (f x) = h x) : (s.relabel f).relabel g = s.relabel h := by
  simp only [Specification.labelsIn, List.mem_append] at hx
  simp only [Specification.relabel, relabelMatches_relabel _ fun x h => hx x (.inl h),
    relabelProjection_relabel _ fun x h => hx x (.inr h)]

theorem relabelMatches_perm (f : Name → Name) {l l' : List Match} (h : l.Perm l') :
    (relabelMatches f l).Perm (relabelMatches f l') := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => cases x; simp only [relabelMatches]; exact .cons _ ih
  | swap x y _ => cases x; cases y; simp only [relabelMatches]; exact .swap ..
  | trans _ _ ih ih' => exact ih.trans ih'

theorem relabelConditions_perm (f : Name → Name) {l l' : List Condition} (h : l.Perm l') :
    (relabelConditions f l).Perm (relabelConditions f l') := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => cases x <;> simp only [relabelConditions] <;> exact .cons _ ih
  | swap x y _ => cases x <;> cases y <;> simp only [relabelConditions] <;> exact .swap ..
  | trans _ _ ih ih' => exact ih.trans ih'

mutual
  theorem relabelMatches_reorders (f : Name → Name) :
      ∀ ms l, ReordersMatches ms l → ReordersMatches (relabelMatches f ms) (relabelMatches f l)
    | [], [], _ => by simp [relabelMatches, ReordersMatches]
    | .mk u cs :: ms, .mk _ cs' :: ms', h => by
      rw [ReordersMatches] at h
      obtain ⟨rfl, ⟨l, hl, hp⟩, h'⟩ := h
      rw [relabelMatches, relabelMatches, ReordersMatches]
      exact ⟨rfl, ⟨_, relabelConditions_reorders f cs l hl, relabelConditions_perm f hp⟩,
        relabelMatches_reorders f ms ms' h'⟩
    | [], _ :: _, h | _ :: _, [], h => by simp [ReordersMatches] at h

  theorem relabelConditions_reorders (f : Name → Name) :
      ∀ cs l, ReordersConditions cs l → ReordersConditions (relabelConditions f cs) (relabelConditions f l)
    | [], [], _ => by simp [relabelConditions, ReordersConditions]
    | .path _ :: cs, .path _ :: cs', h => by
      rw [ReordersConditions] at h
      obtain ⟨rfl, h'⟩ := h
      rw [relabelConditions, relabelConditions, ReordersConditions]
      exact ⟨rfl, relabelConditions_reorders f cs cs' h'⟩
    | .existential _ ms :: cs, .existential _ ms' :: cs', h => by
      rw [ReordersConditions] at h
      obtain ⟨rfl, ⟨l, hl, hp⟩, h'⟩ := h
      rw [relabelConditions, relabelConditions, ReordersConditions]
      exact ⟨rfl, ⟨_, relabelMatches_reorders f ms l hl, relabelMatches_perm f hp⟩,
        relabelConditions_reorders f cs cs' h'⟩
    | [], _ :: _, h | _ :: _, [], h | .path _ :: _, .existential .. :: _, h
    | .existential .. :: _, .path _ :: _, h => by simp [ReordersConditions] at h
end

mutual
  theorem relabelProjection_reorders (f : Name → Name) :
      ∀ p p', ReordersProjection p p' → ReordersProjection (relabelProjection f p) (relabelProjection f p')
    | .fact _, .fact _, rfl => rfl
    | .composite cs, .composite cs', h => by
      rw [relabelProjection, relabelProjection, ReordersProjection]
      exact relabelComponents_reorders f cs cs' h
    | .fact _, .composite _, h | .composite _, .fact _, h => by simp [ReordersProjection] at h

  theorem relabelComponents_reorders (f : Name → Name) :
      ∀ cs cs', ReordersComponents cs cs' → ReordersComponents (relabelComponents f cs) (relabelComponents f cs')
    | [], [], _ => by simp [relabelComponents, ReordersComponents]
    | .specification _ ms p :: cs, .specification _ ms' p' :: cs', ⟨rfl, ⟨l, hl, hp⟩, hpp, h⟩ =>
      ⟨rfl, ⟨_, relabelMatches_reorders f ms l hl, relabelMatches_perm f hp⟩, relabelProjection_reorders f p p' hpp,
        relabelComponents_reorders f cs cs' h⟩
    | [], _ :: _, h | _ :: _, [], h => by simp [ReordersComponents] at h
    | .specification .. :: _, .fact .. :: _, h | .specification .. :: _, .field .. :: _, h
    | .specification .. :: _, .hash .. :: _, h => by simp [ReordersComponents] at h
    | .fact .. :: cs, c' :: cs', h | .field .. :: cs, c' :: cs', h | .hash .. :: cs, c' :: cs', h => by
      cases c' <;> simp only [ReordersComponents, reduceCtorEq, false_and] at h <;>
        obtain ⟨he, h⟩ := h <;> cases he <;> exact ⟨rfl, relabelComponents_reorders f cs cs' h⟩
end

theorem Specification.relabel_reorders (f : Name → Name) {s t : Specification} (h : s.Reorders t) :
    (s.relabel f).Reorders (t.relabel f) := by
  obtain ⟨hg, ⟨l, hl, hp⟩, hproj⟩ := h
  exact ⟨hg, ⟨_, relabelMatches_reorders f _ l hl, relabelMatches_perm f hp⟩,
    relabelProjection_reorders f _ _ hproj⟩

theorem mem_labelsInMatches {x : Name} : ∀ {ms : List Match}, x ∈ labelsInMatches ms ↔ ∃ m ∈ ms, x ∈ labelsInMatches [m]
  | [] => by simp [labelsInMatches]
  | .mk _ _ :: ms => by simp [labelsInMatches, mem_labelsInMatches (ms := ms), or_assoc]

theorem mem_labelsInConditions {x : Name} :
    ∀ {cs : List Condition}, x ∈ labelsInConditions cs ↔ ∃ c ∈ cs, x ∈ labelsInConditions [c]
  | [] => by simp [labelsInConditions]
  | .path _ :: cs | .existential .. :: cs => by simp [labelsInConditions, mem_labelsInConditions (cs := cs)]

mutual
  theorem labelsInMatches_reorders :
      ∀ ms l, ReordersMatches ms l → ∀ x, x ∈ labelsInMatches ms ↔ x ∈ labelsInMatches l
    | [], [], _, _ => .rfl
    | .mk u cs :: ms, .mk _ cs' :: ms', h, x => by
      rw [ReordersMatches] at h
      obtain ⟨rfl, ⟨l, hl, hp⟩, h'⟩ := h
      simp only [labelsInMatches, List.mem_cons, List.mem_append, labelsInConditions_reorders cs l hl x,
        labelsInMatches_reorders ms ms' h' x, mem_labelsInConditions (cs := l), mem_labelsInConditions (cs := cs'),
        hp.mem_iff]
    | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [ReordersMatches] at h

  theorem labelsInConditions_reorders :
      ∀ cs l, ReordersConditions cs l → ∀ x, x ∈ labelsInConditions cs ↔ x ∈ labelsInConditions l
    | [], [], _, _ => .rfl
    | .path _ :: cs, .path _ :: cs', h, x => by
      rw [ReordersConditions] at h
      obtain ⟨rfl, h'⟩ := h
      simp only [labelsInConditions, List.mem_cons, labelsInConditions_reorders cs cs' h' x]
    | .existential _ ms :: cs, .existential _ ms' :: cs', h, x => by
      rw [ReordersConditions] at h
      obtain ⟨rfl, ⟨l, hl, hp⟩, h'⟩ := h
      simp only [labelsInConditions, List.mem_append, labelsInMatches_reorders ms l hl x,
        labelsInConditions_reorders cs cs' h' x, mem_labelsInMatches (ms := l), mem_labelsInMatches (ms := ms'),
        hp.mem_iff]
    | [], _ :: _, h, _ | _ :: _, [], h, _ | .path _ :: _, .existential .. :: _, h, _
    | .existential .. :: _, .path _ :: _, h, _ => by simp [ReordersConditions] at h
end

mutual
  theorem labelsInProjection_reorders :
      ∀ p p', ReordersProjection p p' → ∀ x, x ∈ labelsInProjection p ↔ x ∈ labelsInProjection p'
    | .fact _, .fact _, rfl, _ => .rfl
    | .composite cs, .composite cs', h, x => labelsInComponents_reorders cs cs' h x
    | .fact _, .composite _, h, _ | .composite _, .fact _, h, _ => by simp [ReordersProjection] at h

  theorem labelsInComponents_reorders :
      ∀ cs cs', ReordersComponents cs cs' → ∀ x, x ∈ labelsInComponents cs ↔ x ∈ labelsInComponents cs'
    | [], [], _, _ => .rfl
    | .specification _ ms p :: cs, .specification _ ms' p' :: cs', ⟨_, ⟨l, hl, hp⟩, hpp, h⟩, x => by
      simp only [labelsInComponents, List.mem_append, labelsInMatches_reorders ms l hl x,
        labelsInProjection_reorders p p' hpp x, labelsInComponents_reorders cs cs' h x,
        mem_labelsInMatches (ms := l), mem_labelsInMatches (ms := ms'), hp.mem_iff]
    | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [ReordersComponents] at h
    | .specification .. :: _, .fact .. :: _, h, _ | .specification .. :: _, .field .. :: _, h, _
    | .specification .. :: _, .hash .. :: _, h, _ => by simp [ReordersComponents] at h
    | .fact .. :: cs, c' :: cs', h, x | .field .. :: cs, c' :: cs', h, x | .hash .. :: cs, c' :: cs', h, x => by
      cases c' <;> simp only [ReordersComponents, reduceCtorEq, false_and] at h <;>
        obtain ⟨he, h⟩ := h <;> cases he <;> simp only [labelsInComponents, List.mem_cons, labelsInComponents_reorders cs cs' h x]
end

theorem Specification.labelsIn_reorders {s t : Specification} (h : s.Reorders t) (x : Name) :
    x ∈ s.labelsIn ↔ x ∈ t.labelsIn := by
  obtain ⟨-, ⟨l, hl, hp⟩, hproj⟩ := h
  simp only [Specification.labelsIn, List.mem_append, labelsInMatches_reorders _ l hl x,
    labelsInProjection_reorders _ _ hproj x, mem_labelsInMatches (ms := l), mem_labelsInMatches (ms := t.matchList),
    hp.mem_iff]

/-! ## Dropping the projections -/

mutual
  theorem Projection.erase_reorders : ∀ p p', ReordersProjection p p' → ReordersProjection p.erase p'.erase
    | .fact _, .fact _, _ => by simp [Projection.erase, ReordersProjection, ReordersComponents]
    | .composite cs, .composite cs', h => by
      rw [Projection.erase, Projection.erase, ReordersProjection]
      exact Component.eraseList_reorders cs cs' h
    | .fact _, .composite _, h | .composite _, .fact _, h => by simp [ReordersProjection] at h

  theorem Component.eraseList_reorders : ∀ cs cs', ReordersComponents cs cs' →
      ReordersComponents (Component.eraseList cs) (Component.eraseList cs')
    | [], [], _ => by simp [Component.eraseList, ReordersComponents]
    | .specification _ ms p :: cs, .specification _ ms' p' :: cs', ⟨rfl, hl, hpp, h⟩ =>
      ⟨rfl, hl, Projection.erase_reorders p p' hpp, Component.eraseList_reorders cs cs' h⟩
    | [], _ :: _, h | _ :: _, [], h => by simp [ReordersComponents] at h
    | .specification .. :: _, .fact .. :: _, h | .specification .. :: _, .field .. :: _, h
    | .specification .. :: _, .hash .. :: _, h => by simp [ReordersComponents] at h
    | .fact .. :: cs, c' :: cs', h | .field .. :: cs, c' :: cs', h | .hash .. :: cs, c' :: cs', h => by
      cases c' <;> simp only [ReordersComponents, reduceCtorEq, false_and] at h <;>
        obtain ⟨he, h⟩ := h <;> cases he <;> exact Component.eraseList_reorders cs cs' h
end

mutual
  theorem relabelProjection_erase (f : Name → Name) :
      ∀ p, relabelProjection f p.erase = (relabelProjection f p).erase
    | .fact _ => by simp [relabelProjection, Projection.erase, relabelComponents]
    | .composite cs => by simp only [Projection.erase, relabelProjection, relabelComponents_erase f cs]

  theorem relabelComponents_erase (f : Name → Name) :
      ∀ cs, relabelComponents f (Component.eraseList cs) = Component.eraseList (relabelComponents f cs)
    | [] => by simp [relabelComponents, Component.eraseList]
    | .specification _ _ p :: cs => by
      simp only [Component.eraseList, relabelComponents, relabelProjection_erase f p, relabelComponents_erase f cs]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
      simp only [Component.eraseList, relabelComponents, relabelComponents_erase f cs]
end

mutual
  theorem labelsInProjection_erase : ∀ p : Projection, ∀ x ∈ labelsInProjection p.erase, x ∈ labelsInProjection p
    | .fact _, _, h => by simp [Projection.erase, labelsInProjection, labelsInComponents] at h
    | .composite cs, x, h => labelsInComponents_erase cs x h

  theorem labelsInComponents_erase :
      ∀ cs : List Component, ∀ x ∈ labelsInComponents (Component.eraseList cs), x ∈ labelsInComponents cs
    | [], _, h => h
    | .specification _ ms p :: cs, x, h => by
      simp only [Component.eraseList, labelsInComponents, List.mem_append] at h ⊢
      exact h.imp (Or.imp_right (labelsInProjection_erase p x)) (labelsInComponents_erase cs x)
    | .fact .. :: cs, x, h | .field .. :: cs, x, h | .hash .. :: cs, x, h =>
      .tail _ (labelsInComponents_erase cs x h)
end

/-! ## The search -/

/-- What `orderings` finds: an order of `r` after `p` that takes, each time,
an item of those left whose `score` is least. -/
inductive Chosen (score : List Name → Name → List Nat) : List Name → List Name → List Name → Prop
  | done (p : List Name) : Chosen score p [] p
  | next {p r o : List Name} {u : Name} : u ∈ r → (∀ v ∈ r, score p u ≤ score p v) →
      Chosen score (p ++ [u]) (r.filter (· != u)) o → Chosen score p r o

theorem chosen_cons {score : List Name → Name → List Nat} {p r o : List Name} (hr : r ≠ []) :
    Chosen score p r o ↔ ∃ u ∈ r, (∀ v ∈ r, score p u ≤ score p v) ∧ Chosen score (p ++ [u]) (r.filter (· != u)) o :=
  ⟨fun h => by cases h with | done => exact absurd rfl hr | next hu hmin h => exact ⟨_, hu, hmin, h⟩,
    fun ⟨_, hu, hmin, h⟩ => .next hu hmin h⟩

theorem length_filter_ne {r : List Name} {u : Name} {n : Nat} (hu : u ∈ r) (h : r.length ≤ n + 1) :
    (r.filter (· != u)).length ≤ n := by
  have := (List.length_filter_lt_length_iff_exists (p := (· != u))).2 ⟨u, hu, by simp⟩
  omega

theorem mem_orderings {score : List Name → Name → List Nat} :
    ∀ (n : Nat) {p r o : List Name}, r.length ≤ n → (o ∈ orderings score n p r ↔ Chosen score p r o)
  | n, p, [], o, _ => by
    rw [show orderings score n p [] = [p] by cases n <;> rfl, List.mem_singleton]
    exact ⟨fun h => by subst h; exact .done _, fun h => by cases h with | done => rfl | next hu => cases hu⟩
  | 0, _, _ :: _, _, h => by simp at h
  | n + 1, p, a :: rest, o, h => by
    rw [chosen_cons (List.cons_ne_nil a rest), orderings]
    simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.all_map, List.all_eq_true, Function.comp_def,
      decide_eq_true_eq, Prod.exists]
    constructor
    · rintro ⟨_, _, ⟨⟨u, hu, he⟩, hmin⟩, ho⟩
      obtain ⟨hx, hk⟩ := Prod.mk.inj he
      subst hx hk
      exact ⟨u, hu, hmin, (mem_orderings n (length_filter_ne hu h)).1 ho⟩
    · rintro ⟨u, hu, hmin, ho⟩
      exact ⟨u, score p u, ⟨⟨u, hu, rfl⟩, hmin⟩,
        (mem_orderings n (length_filter_ne hu h)).2 ho⟩

/-- The item `minByKey` finds is one of them, and its key is the least. -/
theorem minByKey_spec {α : Type} (key : α → List Nat) :
    ∀ (x : α) (l : List α), minByKey key x l ∈ x :: l ∧ ∀ y ∈ x :: l, key (minByKey key x l) ≤ key y
  | x, [] => ⟨.head _, fun y hy => by rw [List.mem_singleton.1 hy]; exact List.le_refl _⟩
  | x, y :: ys => by
    obtain ⟨hm, hle⟩ := minByKey_spec key (if key x ≤ key y then x else y) ys
    rw [minByKey]
    have hxy : key (if key x ≤ key y then x else y) ≤ key x ∧ key (if key x ≤ key y then x else y) ≤ key y := by
      split
      · exact ⟨List.le_refl _, ‹_›⟩
      · exact ⟨List.le_of_lt (List.not_le.1 ‹_›), List.le_refl _⟩
    refine ⟨?_, fun z hz => ?_⟩
    · rcases List.mem_cons.1 hm with h | h
      · rw [h]; split <;> simp
      · exact .tail _ (.tail _ h)
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact List.le_trans (hle _ (.head _)) hxy.1
      rcases List.mem_cons.1 hz with rfl | hz
      · exact List.le_trans (hle _ (.head _)) hxy.2
      · exact hle z (.tail _ hz)

/-- Two lists of the same items have the same item of least key, if no two
items share a key. -/
theorem minByKey_congr {α : Type} {key : α → List Nat} (hk : ∀ a b, key a = key b → a = b) {x y : α}
    {l l' : List α} (h : ∀ z, z ∈ x :: l ↔ z ∈ y :: l') : minByKey key x l = minByKey key y l' := by
  obtain ⟨ha, hla⟩ := minByKey_spec key x l
  obtain ⟨hb, hlb⟩ := minByKey_spec key y l'
  exact hk _ _ (List.le_antisymm (hla _ ((h _).2 hb)) (hlb _ ((h _).1 ha)))

theorem Chosen.subset {score : List Name → Name → List Nat} {p r o : List Name} (h : Chosen score p r o) :
    ∀ x ∈ o, x ∈ p ∨ x ∈ r := by
  induction h with
  | done => exact fun x hx => .inl hx
  | next hu _ _ ih =>
    intro x hx
    rcases ih x hx with h | h
    · rcases List.mem_append.1 h with h | h
      · exact .inl h
      · exact .inr (List.mem_singleton.1 h ▸ hu)
    · exact .inr (List.mem_filter.1 h).1

theorem Chosen.exists {score : List Name → Name → List Nat} :
    ∀ (n : Nat) (p r : List Name), r.length ≤ n → ∃ o, Chosen score p r o
  | _, p, [], _ => ⟨p, .done p⟩
  | 0, _, _ :: _, h => by simp at h
  | n + 1, p, a :: rest, h => by
    obtain ⟨hm, hle⟩ := minByKey_spec (score p) a rest
    obtain ⟨o, ho⟩ := Chosen.exists n (p ++ [minByKey (score p) a rest])
      ((a :: rest).filter fun x => x != minByKey (score p) a rest)
      (length_filter_ne hm h)
    exact ⟨o, .next hm hle ho⟩

section Transfer

variable {score score' : List Name → Name → List Nat} {ρ : Name → Name} {D : List Name}
  (hinj : ∀ a ∈ D, ∀ b ∈ D, ρ a = ρ b → a = b)
  (hs : ∀ p u, (∀ x ∈ p, x ∈ D) → u ∈ D → score' (p.map ρ) (ρ u) = score p u)
include hinj hs

omit hs in
theorem mem_filter_image {r : List Name} {r' : List Name} (hr : ∀ x ∈ r, x ∈ D)
    (hr' : ∀ x, x ∈ r' ↔ ∃ y ∈ r, ρ y = x) {u : Name} (hu : u ∈ D) :
    ∀ x, x ∈ r'.filter (· != ρ u) ↔ ∃ y ∈ r.filter (· != u), ρ y = x := by
  intro x
  simp only [List.mem_filter, hr', bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hne⟩
    exact ⟨y, ⟨hy, fun h => hne (h ▸ rfl)⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, fun h => hne (hinj _ (hr y hy) _ hu h)⟩

/-- A choice of `score` is a choice of `score'` under `ρ`. -/
theorem Chosen.map {p r o : List Name} (h : Chosen score p r o) (hp : ∀ x ∈ p, x ∈ D) (hr : ∀ x ∈ r, x ∈ D)
    {r' : List Name} (hr' : ∀ x, x ∈ r' ↔ ∃ y ∈ r, ρ y = x) : Chosen score' (p.map ρ) r' (o.map ρ) := by
  induction h generalizing r' with
  | done p =>
    obtain rfl : r' = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using (hr' x).1 hx
    exact .done _
  | @next p r o u hu hmin _ ih =>
    have hu' : ρ u ∈ r' := (hr' _).2 ⟨u, hu, rfl⟩
    refine .next hu' (fun v' hv' => ?_) ?_
    · obtain ⟨v, hv, rfl⟩ := (hr' v').1 hv'
      rw [hs p u hp (hr u hu), hs p v hp (hr v hv)]
      exact hmin v hv
    · have := ih (fun x hx => (List.mem_append.1 hx).elim (hp x) fun h => List.mem_singleton.1 h ▸ hr u hu)
        (fun x hx => hr x (List.mem_filter.1 hx).1) (mem_filter_image hinj hr hr' (hr u hu))
      simpa using this

/-- A choice of `score'` under `ρ` is one of `score`. -/
theorem Chosen.unmap {p' r' o' : List Name} (h : Chosen score' p' r' o') :
    ∀ {p r : List Name}, p' = p.map ρ → (∀ x ∈ p, x ∈ D) → (∀ x ∈ r, x ∈ D) →
      (∀ x, x ∈ r' ↔ ∃ y ∈ r, ρ y = x) → ∃ o, o' = o.map ρ ∧ Chosen score p r o := by
  induction h with
  | done p' =>
    intro p r hp _ _ hr'
    obtain rfl : r = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy => by simpa using (hr' _).2 ⟨y, hy, rfl⟩
    exact ⟨p, hp, .done p⟩
  | @next p' r' o' u' hu' hmin' _ ih =>
    intro p r hp hpD hr hr'
    obtain ⟨u, hu, rfl⟩ := (hr' u').1 hu'
    obtain ⟨o, rfl, ho⟩ := ih (p := p ++ [u]) (by simp [hp])
      (fun x hx => (List.mem_append.1 hx).elim (hpD x) fun h => List.mem_singleton.1 h ▸ hr u hu)
      (fun x hx => hr x (List.mem_filter.1 hx).1) (mem_filter_image hinj hr hr' (hr u hu))
    refine ⟨o, rfl, .next hu (fun v hv => ?_) ho⟩
    have := hmin' (ρ v) ((hr' _).2 ⟨v, hv, rfl⟩)
    rwa [hp, hs p u hpD (hr u hu), hs p v hpD (hr v hv)] at this

end Transfer

/-! ## The least named specification -/

theorem mem_unknowns {s : Specification} {x : Name} :
    x ∈ s.unknowns ↔ x ∈ s.labelsIn ∧ ∀ l ∈ s.given, l.name ≠ x := by
  simp [Specification.unknowns, List.mem_eraseDups]

theorem mem_namings {s : Specification} {o : List Name} :
    o ∈ s.namings ↔ Chosen (fun p u => specKey (s.named (p ++ [u]))) [] s.unknowns o :=
  mem_orderings _ (Nat.le_refl _)

/-- Two specifications whose unknowns correspond under `ρ`, and that are named
alike under numberings that correspond under `ρ`, have one least named
specification. -/
theorem leastNamed_eq_of {s t : Specification} {ρ : Name → Name}
    (hinj : ∀ a ∈ s.unknowns, ∀ b ∈ s.unknowns, ρ a = ρ b → a = b)
    (hU : ∀ x, x ∈ t.unknowns ↔ ∃ y ∈ s.unknowns, ρ y = x)
    (hn : ∀ o, (∀ x ∈ o, x ∈ s.unknowns) → t.named (o.map ρ) = s.named o) :
    t.leastNamed = s.leastNamed := by
  have hs : ∀ p u, (∀ x ∈ p, x ∈ s.unknowns) → u ∈ s.unknowns →
      specKey (t.named (p.map ρ ++ [ρ u])) = specKey (s.named (p ++ [u])) := fun p u hp hu => by
    rw [← List.map_singleton (f := ρ), ← List.map_append,
      hn _ fun x hx => (List.mem_append.1 hx).elim (hp x) fun h => List.mem_singleton.1 h ▸ hu]
  have hmem : ∀ z, z ∈ t.namings.map t.named ↔ z ∈ s.namings.map s.named := fun z => by
    simp only [List.mem_map, mem_namings]
    constructor
    · rintro ⟨o', ho', rfl⟩
      obtain ⟨o, rfl, ho⟩ := ho'.unmap hinj hs (p := []) rfl (by simp) (fun _ => id) hU
      exact ⟨o, ho, (hn o fun x hx => (ho.subset x hx).resolve_left (by simp)).symm⟩
    · rintro ⟨o, ho, rfl⟩
      exact ⟨_, ho.map hinj hs (by simp) (fun _ => id) hU,
        hn o fun x hx => (ho.subset x hx).resolve_left (by simp)⟩
  have hne : ∀ u : Specification, u.namings.map u.named ≠ [] := fun u => by
    obtain ⟨o, ho⟩ := Chosen.exists (score := fun p v => specKey (u.named (p ++ [v]))) _ [] u.unknowns (Nat.le_refl _)
    exact List.ne_nil_of_mem (List.mem_map_of_mem (mem_namings.2 ho))
  unfold Specification.leastNamed
  split
  · exact absurd ‹_› (hne t)
  · split
    · exact absurd ‹_› (hne s)
    · exact minByKey_congr (fun _ _ => specKey_inj) fun z => by simp only [← ‹t.namings.map t.named = _›,
        ← ‹s.namings.map s.named = _›, hmem]

theorem canonicalName_congr {base : Name} {U U' : List Name} (h : ∀ x, x ∈ U ↔ x ∈ U') (o : List Name) :
    canonicalName base U o = canonicalName base U' o := by
  funext x
  simp only [canonicalName, List.contains_iff_mem, h]

theorem Specification.leastNamed_reorders {s t : Specification} (h : s.Reorders t) : t.leastNamed = s.leastNamed := by
  have hU : ∀ x, x ∈ t.unknowns ↔ x ∈ s.unknowns := fun x => by
    simp only [mem_unknowns, h.1, Specification.labelsIn_reorders h x]
  refine leastNamed_eq_of (ρ := id) (fun _ _ _ _ => id) (by simpa using hU) fun o _ => ?_
  simp only [List.map_id_fun, id_eq, Specification.named, h.1, canonicalName_congr hU]
  exact (Specification.sorted_reorders (Specification.relabel_reorders _ h)).symm

theorem indexIn_map {ρ : Name → Name} {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, ρ a = ρ b → a = b) {x : Name}
    (hx : x ∈ D) : ∀ {o : List Name}, (∀ y ∈ o, y ∈ D) → indexIn (ρ x) (o.map ρ) = indexIn x o
  | [], _ => rfl
  | y :: ys, ho => by
    have hyx : (ρ y == ρ x) = (y == x) := by
      by_cases e : y = x
      · subst e; simp
      · rw [beq_false_of_ne e, beq_false_of_ne fun h => e (hinj _ (ho y (.head _)) _ hx h)]
    simp only [List.map_cons, indexIn, hyx, indexIn_map hinj hx fun z hz => ho z (.tail _ hz)]

theorem Specification.leastNamed_relabel {s : Specification} {ρ : Name → Name} (hρ : s.LegalRenaming ρ) :
    (s.relabel ρ).leastNamed = s.leastNamed := by
  obtain ⟨hfix, hinj⟩ := hρ
  have hD : ∀ x ∈ s.labelsIn, x ∈ s.labelsIn ++ s.given.map (·.name) := fun x hx => List.mem_append_left _ hx
  -- A label of `s` is named as a given by `ρ` only if it is that given.
  have hgiven : ∀ x ∈ s.labelsIn, ∀ l ∈ s.given, ρ x = l.name → x = l.name := fun x hx l hl e =>
    hinj _ (hD x hx) _ (List.mem_append_right _ (List.mem_map_of_mem hl)) (e.trans (hfix l hl).symm)
  have hU : ∀ x, x ∈ (s.relabel ρ).unknowns ↔ ∃ y ∈ s.unknowns, ρ y = x := fun x => by
    simp only [mem_unknowns, Specification.labelsIn_relabel, List.mem_map]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hne⟩
      exact ⟨y, ⟨hy, fun l hl e => hne l hl (by rw [← e, hfix l hl])⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, fun l hl e => hne l hl (hgiven y hy l hl e.symm).symm⟩
  have hsub : ∀ x ∈ s.unknowns, x ∈ s.labelsIn := fun x hx => (mem_unknowns.1 hx).1
  refine leastNamed_eq_of (fun a ha b hb => hinj a (hD a (hsub a ha)) b (hD b (hsub b hb))) hU fun o ho => ?_
  simp only [Specification.named]
  rw [show (s.relabel ρ).given = s.given from rfl, Specification.relabel_relabel fun x hx => ?_]
  simp only [canonicalName, indexIn_map hinj (hD x hx) fun y hy => hD y (hsub y (ho y hy))]
  split
  · rfl
  · have hc : (s.relabel ρ).unknowns.contains (ρ x) = s.unknowns.contains x := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, hU]
      exact ⟨fun ⟨y, hy, e⟩ => hinj y (hD y (hsub y hy)) x (hD x hx) e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
    rw [hc]
    split
    · rfl
    · obtain ⟨l, hl, rfl⟩ : ∃ l ∈ s.given, l.name = x := Classical.byContradiction fun hn =>
        ‹¬_› (List.contains_iff_mem.2 (mem_unknowns.2 ⟨hx, fun l hl e => hn ⟨l, hl, e⟩⟩))
      exact hfix l hl

/-! ## The normal form -/

theorem Specification.erase_reorders {s t : Specification} (h : s.Reorders t) : s.erase.Reorders t.erase :=
  ⟨h.1, h.2.1, Projection.erase_reorders _ _ h.2.2⟩

/-- **The normal form is the same for every reordering**: of the matches of
any level and the conditions of any match. -/
theorem Specification.normalize_reorders {s t : Specification} (h : s.Reorders t) : s.normalize = t.normalize :=
  (Specification.leastNamed_reorders (Specification.erase_reorders h)).symm

/-- **The normal form is the same under every legal renaming** of the
unknowns. -/
theorem Specification.normalize_relabel {s : Specification} {ρ : Name → Name} (hρ : s.LegalRenaming ρ) :
    (s.relabel ρ).normalize = s.normalize := by
  have he : (s.relabel ρ).erase = s.erase.relabel ρ := by
    simp only [Specification.erase, Specification.relabel, relabelProjection_erase]
  have hsub : ∀ x ∈ s.erase.labelsIn, x ∈ s.labelsIn := fun x hx => by
    simp only [Specification.labelsIn, Specification.erase, List.mem_append] at hx ⊢
    exact hx.imp_right (labelsInProjection_erase _ x)
  have hD : ∀ x ∈ s.erase.labelsIn ++ s.given.map (·.name), x ∈ s.labelsIn ++ s.given.map (·.name) := fun x hx =>
    (List.mem_append.1 hx).elim (fun h => List.mem_append_left _ (hsub x h)) (List.mem_append_right _)
  simp only [Specification.normalize, he]
  exact Specification.leastNamed_relabel ⟨hρ.1, fun x hx y hy => hρ.2 x (hD x hx) y (hD y hy)⟩

/-- **The normal form is the same for every writing**: the unknowns renamed
legally, and the matches of every level and the conditions of every match in
any order. -/
theorem Specification.normalize_rewrites {s t : Specification} (h : s.Rewrites t) : s.normalize = t.normalize := by
  obtain ⟨ρ, hρ, hr⟩ := h
  rw [← Specification.normalize_relabel hρ, Specification.normalize_reorders hr]

theorem Specification.normalize_given (s : Specification) : s.normalize.given = s.given := by
  unfold Specification.normalize Specification.leastNamed
  split
  · rfl
  · rename_i n ns hl
    obtain ⟨o, -, h⟩ := List.mem_map.1 (hl ▸ (minByKey_spec specKey n ns).1)
    rw [← h]
    rfl

end JinagaSpec
