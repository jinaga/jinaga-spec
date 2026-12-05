import JinagaSpec.NormalForm
import Std.Data.String.ToNat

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
  theorem reorders_normalizeEach : ∀ ms, ReordersMatches ms (normalizeEach ms)
    | [] => by simp [normalizeEach, ReordersMatches]
    | .mk u cs :: ms => by
      rw [normalizeEach, ReordersMatches]
      exact ⟨rfl, ⟨_, reorders_normalizeConditions cs, (List.mergeSort_perm _ _).symm⟩, reorders_normalizeEach ms⟩

  theorem reorders_normalizeConditions : ∀ cs, ReordersConditions cs (normalizeConditions cs)
    | [] => by simp [normalizeConditions, ReordersConditions]
    | .path _ :: cs => by
      rw [normalizeConditions, ReordersConditions]
      exact ⟨rfl, reorders_normalizeConditions cs⟩
    | .existential _ ms :: cs => by
      rw [normalizeConditions, ReordersConditions]
      exact ⟨rfl, ⟨_, reorders_normalizeEach ms, (List.mergeSort_perm _ _).symm⟩, reorders_normalizeConditions cs⟩
end

mutual
  theorem reorders_normalizeProjection : ∀ p, ReordersProjection p (normalizeProjection p)
    | .fact _ => by simp [normalizeProjection, ReordersProjection]
    | .composite cs => by
      rw [normalizeProjection, ReordersProjection]
      exact reorders_normalizeComponents cs

  theorem reorders_normalizeComponents : ∀ cs, ReordersComponents cs (normalizeComponents cs)
    | [] => by simp [normalizeComponents, ReordersComponents]
    | .specification _ ms p :: cs => by
      rw [normalizeComponents, ReordersComponents]
      exact ⟨rfl, ⟨_, reorders_normalizeEach ms, (List.mergeSort_perm _ _).symm⟩, reorders_normalizeProjection p,
        reorders_normalizeComponents cs⟩
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
      simp only [normalizeComponents, ReordersComponents]
      exact ⟨trivial, reorders_normalizeComponents cs⟩
end

/-- A specification sorted is a reordering of it. -/
theorem Specification.reorders_sorted (s : Specification) : s.Reorders s.sorted :=
  ⟨rfl, ⟨_, reorders_normalizeEach _, (List.mergeSort_perm _ _).symm⟩, reorders_normalizeProjection _⟩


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
  theorem declaredInMatches_relabel (f : Name → Name) :
      ∀ ms, declaredInMatches (relabelMatches f ms) = (declaredInMatches ms).map f
    | [] => by simp [relabelMatches, declaredInMatches]
    | .mk _ cs :: ms => by
      simp only [relabelMatches, declaredInMatches, declaredInConditions_relabel f cs, declaredInMatches_relabel f ms,
        List.map_cons, List.map_append]

  theorem declaredInConditions_relabel (f : Name → Name) :
      ∀ cs, declaredInConditions (relabelConditions f cs) = (declaredInConditions cs).map f
    | [] => by simp [relabelConditions, declaredInConditions]
    | .path _ :: cs => by
      simp only [relabelConditions, declaredInConditions, declaredInCondition, declaredInConditions_relabel f cs,
        List.nil_append]
    | .existential _ ms :: cs => by
      simp only [relabelConditions, declaredInConditions, declaredInCondition, declaredInMatches_relabel f ms,
        declaredInConditions_relabel f cs, List.map_append]
end

mutual
  theorem usedInMatches_relabel (f : Name → Name) :
      ∀ ms, usedInMatches (relabelMatches f ms) = (usedInMatches ms).map f
    | [] => by simp [relabelMatches, usedInMatches]
    | .mk _ cs :: ms => by
      simp only [relabelMatches, usedInMatches, usedInConditions_relabel f cs, usedInMatches_relabel f ms,
        List.map_append]

  theorem usedInConditions_relabel (f : Name → Name) :
      ∀ cs, usedInConditions (relabelConditions f cs) = (usedInConditions cs).map f
    | [] => by simp [relabelConditions, usedInConditions]
    | .path _ :: cs => by
      simp only [relabelConditions, usedInConditions, usedInCondition, usedInConditions_relabel f cs,
        List.map_cons, List.singleton_append]
    | .existential _ ms :: cs => by
      simp only [relabelConditions, usedInConditions, usedInCondition, usedInMatches_relabel f ms,
        usedInConditions_relabel f cs, List.map_append]
end

mutual
  theorem allLabels_relabel (f : Name → Name) : ∀ p, (relabelProjection f p).allLabels = p.allLabels.map f
    | .fact _ => rfl
    | .composite cs => by simp only [relabelProjection, Projection.allLabels, allLabelsList_relabel f cs]

  theorem allLabelsList_relabel (f : Name → Name) :
      ∀ cs, Component.allLabelsList (relabelComponents f cs) = (Component.allLabelsList cs).map f
    | [] => by simp [relabelComponents, Component.allLabelsList]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
      simp only [relabelComponents, Component.allLabelsList, Component.allLabels, allLabelsList_relabel f cs,
        List.map_cons, List.singleton_append]
    | .specification _ ms p :: cs => by
      simp only [relabelComponents, Component.allLabelsList, Component.allLabels, declaredInMatches_relabel f ms,
        usedInMatches_relabel f ms, allLabels_relabel f p, allLabelsList_relabel f cs, List.map_append]
end

theorem Specification.labelsIn_relabel (f : Name → Name) (s : Specification) :
    (s.relabel f).labelsIn = s.labelsIn.map f := by
  simp only [Specification.labelsIn, Specification.relabel, declaredInMatches_relabel, usedInMatches_relabel,
    allLabels_relabel, List.map_append]

mutual
  /-- Renaming twice is renaming once, by the composite on the labels there are. -/
  theorem relabelMatches_relabel {f g h : Name → Name} :
      ∀ ms, (∀ x ∈ declaredInMatches ms ++ usedInMatches ms, g (f x) = h x) →
        relabelMatches g (relabelMatches f ms) = relabelMatches h ms
    | [], _ => by simp [relabelMatches]
    | .mk u cs :: ms, hx => by
      simp only [declaredInMatches, usedInMatches, List.mem_append, List.mem_cons] at hx
      simp only [relabelMatches, hx u.name (by simp),
        relabelConditions_relabel cs fun x h => hx x (by rcases List.mem_append.1 h with h | h <;> simp [h]),
        relabelMatches_relabel ms fun x h => hx x (by rcases List.mem_append.1 h with h | h <;> simp [h])]

  theorem relabelConditions_relabel {f g h : Name → Name} :
      ∀ cs, (∀ x ∈ declaredInConditions cs ++ usedInConditions cs, g (f x) = h x) →
        relabelConditions g (relabelConditions f cs) = relabelConditions h cs
    | [], _ => by simp [relabelConditions]
    | .path pc :: cs, hx => by
      simp only [declaredInConditions, usedInConditions, declaredInCondition, usedInCondition, List.mem_append,
        List.mem_cons] at hx
      simp only [relabelConditions, hx pc.labelRight (by simp),
        relabelConditions_relabel cs fun x h => hx x (by rcases List.mem_append.1 h with h | h <;> simp [h])]
    | .existential _ ms :: cs, hx => by
      simp only [declaredInConditions, usedInConditions, declaredInCondition, usedInCondition, List.mem_append] at hx
      simp only [relabelConditions,
        relabelMatches_relabel ms fun x h => hx x (by rcases List.mem_append.1 h with h | h <;> simp [h]),
        relabelConditions_relabel cs fun x h => hx x (by rcases List.mem_append.1 h with h | h <;> simp [h])]
end

mutual
  theorem relabelProjection_relabel {f g h : Name → Name} :
      ∀ p, (∀ x ∈ p.allLabels, g (f x) = h x) → relabelProjection g (relabelProjection f p) = relabelProjection h p
    | .fact l, hx => by simp only [relabelProjection, hx l (.head _)]
    | .composite cs, hx => by simp only [relabelProjection, relabelComponents_relabel cs hx]

  theorem relabelComponents_relabel {f g h : Name → Name} :
      ∀ cs, (∀ x ∈ Component.allLabelsList cs, g (f x) = h x) →
        relabelComponents g (relabelComponents f cs) = relabelComponents h cs
    | [], _ => by simp [relabelComponents]
    | .fact _ l :: cs, hx | .field _ l _ :: cs, hx | .hash _ l :: cs, hx => by
      simp only [Component.allLabelsList, Component.allLabels, List.singleton_append, List.mem_cons] at hx
      simp only [relabelComponents, hx l (.inl rfl), relabelComponents_relabel cs fun x h => hx x (.inr h)]
    | .specification _ ms p :: cs, hx => by
      simp only [Component.allLabelsList, Component.allLabels, List.mem_append] at hx
      simp only [relabelComponents, relabelMatches_relabel ms fun x h => hx x (.inl (.inl (List.mem_append.1 h))),
        relabelProjection_relabel p fun x h => hx x (.inl (.inr h)), relabelComponents_relabel cs fun x h => hx x (.inr h)]
end

theorem Specification.relabel_relabel {f g h : Name → Name} {s : Specification}
    (hx : ∀ x ∈ s.labelsIn, g (f x) = h x) : (s.relabel f).relabel g = s.relabel h := by
  simp only [Specification.labelsIn, List.mem_append] at hx
  simp only [Specification.relabel, relabelMatches_relabel _ fun x h => hx x (.inl (List.mem_append.1 h)),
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

theorem mem_labels_cons_match {x : Name} {u : Label} {cs : List Condition} {ms : List Match} :
    x ∈ declaredInMatches (.mk u cs :: ms) ++ usedInMatches (.mk u cs :: ms) ↔
      x = u.name ∨ x ∈ declaredInConditions cs ++ usedInConditions cs ∨ x ∈ declaredInMatches ms ++ usedInMatches ms := by
  simp only [declaredInMatches, usedInMatches, List.mem_append, List.mem_cons]
  constructor
  · rintro (((h | h) | h) | h | h) <;> simp [h]
  · rintro (h | (h | h) | h | h) <;> simp [h]

theorem mem_labels_cons_condition {x : Name} {c : Condition} {cs : List Condition} :
    x ∈ declaredInConditions (c :: cs) ++ usedInConditions (c :: cs) ↔
      x ∈ declaredInCondition c ++ usedInCondition c ∨ x ∈ declaredInConditions cs ++ usedInConditions cs := by
  simp only [declaredInConditions, usedInConditions, List.mem_append]
  constructor
  · rintro ((h | h) | h | h) <;> simp [h]
  · rintro ((h | h) | h | h) <;> simp [h]

theorem mem_labelsMatches {x : Name} : ∀ {ms : List Match},
    x ∈ declaredInMatches ms ++ usedInMatches ms ↔ ∃ m ∈ ms, x ∈ declaredInMatches [m] ++ usedInMatches [m]
  | [] => by simp [declaredInMatches, usedInMatches]
  | .mk _ _ :: ms => by
    simp only [mem_labels_cons_match, mem_labelsMatches (ms := ms), List.mem_cons, exists_eq_or_imp]
    simp [declaredInMatches, usedInMatches, or_assoc]

theorem mem_labelsConditions {x : Name} : ∀ {cs : List Condition},
    x ∈ declaredInConditions cs ++ usedInConditions cs ↔ ∃ c ∈ cs, x ∈ declaredInCondition c ++ usedInCondition c
  | [] => by simp [declaredInConditions, usedInConditions]
  | _ :: cs => by simp only [mem_labels_cons_condition, mem_labelsConditions (cs := cs), List.mem_cons, exists_eq_or_imp]

theorem labelsMatches_perm {l l' : List Match} (hp : l.Perm l') (x : Name) :
    x ∈ declaredInMatches l ++ usedInMatches l ↔ x ∈ declaredInMatches l' ++ usedInMatches l' := by
  simp only [mem_labelsMatches (ms := l), mem_labelsMatches (ms := l'), hp.mem_iff]

mutual
  theorem labelsMatches_reorders : ∀ ms l, ReordersMatches ms l → ∀ x,
      x ∈ declaredInMatches ms ++ usedInMatches ms ↔ x ∈ declaredInMatches l ++ usedInMatches l
    | [], [], _, _ => .rfl
    | .mk u cs :: ms, .mk _ cs' :: ms', h, x => by
      rw [ReordersMatches] at h
      obtain ⟨rfl, ⟨l, hl, hp⟩, h'⟩ := h
      simp only [mem_labels_cons_match, labelsConditions_reorders cs l hl x, labelsMatches_reorders ms ms' h' x,
        mem_labelsConditions (cs := l), mem_labelsConditions (cs := cs'), hp.mem_iff]
    | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [ReordersMatches] at h

  theorem labelsConditions_reorders : ∀ cs l, ReordersConditions cs l → ∀ x,
      x ∈ declaredInConditions cs ++ usedInConditions cs ↔ x ∈ declaredInConditions l ++ usedInConditions l
    | [], [], _, _ => .rfl
    | .path _ :: cs, .path _ :: cs', h, x => by
      rw [ReordersConditions] at h
      obtain ⟨rfl, h'⟩ := h
      simp only [mem_labels_cons_condition, labelsConditions_reorders cs cs' h' x]
    | .existential _ ms :: cs, .existential _ ms' :: cs', h, x => by
      rw [ReordersConditions] at h
      obtain ⟨rfl, ⟨l, hl, hp⟩, h'⟩ := h
      simp only [mem_labels_cons_condition, declaredInCondition, usedInCondition,
        (labelsMatches_reorders ms l hl x).trans (labelsMatches_perm hp x), labelsConditions_reorders cs cs' h' x]
    | [], _ :: _, h, _ | _ :: _, [], h, _ | .path _ :: _, .existential .. :: _, h, _
    | .existential .. :: _, .path _ :: _, h, _ => by simp [ReordersConditions] at h
end

mutual
  theorem allLabels_reorders : ∀ p p', ReordersProjection p p' → ∀ x, x ∈ p.allLabels ↔ x ∈ p'.allLabels
    | .fact _, .fact _, rfl, _ => .rfl
    | .composite cs, .composite cs', h, x => allLabelsList_reorders cs cs' h x
    | .fact _, .composite _, h, _ | .composite _, .fact _, h, _ => by simp [ReordersProjection] at h

  theorem allLabelsList_reorders : ∀ cs cs', ReordersComponents cs cs' → ∀ x,
      x ∈ Component.allLabelsList cs ↔ x ∈ Component.allLabelsList cs'
    | [], [], _, _ => .rfl
    | .specification _ ms p :: cs, .specification _ ms' p' :: cs', ⟨_, ⟨l, hl, hp⟩, hpp, h⟩, x => by
      have := (labelsMatches_reorders ms l hl x).trans (labelsMatches_perm hp x)
      simp only [Component.allLabelsList, Component.allLabels, List.mem_append] at this ⊢
      rw [this, allLabels_reorders p p' hpp x, allLabelsList_reorders cs cs' h x]
    | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [ReordersComponents] at h
    | .specification .. :: _, .fact .. :: _, h, _ | .specification .. :: _, .field .. :: _, h, _
    | .specification .. :: _, .hash .. :: _, h, _ => by simp [ReordersComponents] at h
    | .fact .. :: cs, c' :: cs', h, x | .field .. :: cs, c' :: cs', h, x | .hash .. :: cs, c' :: cs', h, x => by
      cases c' <;> simp only [ReordersComponents, reduceCtorEq, false_and] at h <;>
        obtain ⟨he, h⟩ := h <;> cases he <;>
        simp only [Component.allLabelsList, Component.allLabels, List.mem_append, allLabelsList_reorders cs cs' h x]
end

theorem Specification.labelsIn_reorders {s t : Specification} (h : s.Reorders t) (x : Name) :
    x ∈ s.labelsIn ↔ x ∈ t.labelsIn := by
  obtain ⟨-, ⟨l, hl, hp⟩, hproj⟩ := h
  have := (labelsMatches_reorders _ l hl x).trans (labelsMatches_perm hp x)
  simp only [Specification.labelsIn, List.mem_append] at this ⊢
  rw [this, allLabels_reorders _ _ hproj x]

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
  theorem allLabels_erase : ∀ p : Projection, ∀ x ∈ p.erase.allLabels, x ∈ p.allLabels
    | .fact _, _, h => by simp [Projection.erase, Projection.allLabels, Component.allLabelsList] at h
    | .composite cs, x, h => allLabelsList_erase cs x h

  theorem allLabelsList_erase :
      ∀ cs : List Component, ∀ x ∈ Component.allLabelsList (Component.eraseList cs), x ∈ Component.allLabelsList cs
    | [], _, h => h
    | .specification _ ms p :: cs, x, h => by
      simp only [Component.eraseList, Component.allLabelsList, Component.allLabels, List.mem_append] at h ⊢
      exact h.imp (Or.imp_right (allLabels_erase p x)) (allLabelsList_erase cs x)
    | .fact .. :: cs, x, h | .field .. :: cs, x, h | .hash .. :: cs, x, h => by
      simp only [Component.allLabelsList, Component.allLabels, List.mem_append] at h ⊢
      exact .inr (allLabelsList_erase cs x h)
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

/-- The items that tie for the least `score` after `p`. -/
theorem mem_tied {score : List Name → Name → List Nat} {p r : List Name} {u : Name} :
    u ∈ ((r.map fun u => (u, score p u)).filter fun (_, k) => (r.map fun u => (u, score p u)).all fun (_, k') => k ≤ k').map
      (·.1) ↔ u ∈ r ∧ ∀ v ∈ r, score p u ≤ score p v := by
  simp only [List.mem_map, List.mem_filter, List.all_map, List.all_eq_true, Function.comp_def, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hmin⟩, rfl⟩
    exact ⟨hw, hmin⟩
  · rintro ⟨hu, hmin⟩
    exact ⟨_, ⟨⟨u, hu, rfl⟩, hmin⟩, rfl⟩

theorem pruneTied_foldl (same : Name → Name → Bool) : ∀ (tied acc : List Name),
    (∀ x ∈ acc, x ∈ tied.foldl (fun kept u => if kept.any (same · u) then kept else kept ++ [u]) acc) ∧
    (∀ x ∈ tied.foldl (fun kept u => if kept.any (same · u) then kept else kept ++ [u]) acc, x ∈ acc ∨ x ∈ tied) ∧
    ∀ u ∈ tied, u ∈ tied.foldl (fun kept u => if kept.any (same · u) then kept else kept ++ [u]) acc ∨
      ∃ v ∈ tied.foldl (fun kept u => if kept.any (same · u) then kept else kept ++ [u]) acc, same v u = true
  | [], _ => ⟨fun _ h => h, fun _ h => .inl h, fun _ h => nomatch h⟩
  | u :: us, acc => by
    obtain ⟨h1, h2, h3⟩ := pruneTied_foldl same us (if acc.any (same · u) then acc else acc ++ [u])
    have hacc : ∀ x ∈ acc, x ∈ (if acc.any (same · u) then acc else acc ++ [u]) := fun x hx => by
      split
      · exact hx
      · exact List.mem_append_left _ hx
    refine ⟨fun x hx => h1 x (hacc x hx), fun x hx => ?_, fun w hw => ?_⟩
    · rcases h2 x hx with h | h
      · split at h
        · exact .inl h
        · rcases List.mem_append.1 h with h | h
          · exact .inl h
          · exact .inr (List.mem_singleton.1 h ▸ .head _)
      · exact .inr (.tail _ h)
    · rcases List.mem_cons.1 hw with rfl | hw
      · by_cases hc : acc.any (same · w) = true
        · obtain ⟨v, hv, hs⟩ := List.any_eq_true.1 hc
          exact .inr ⟨v, h1 v (hacc v hv), hs⟩
        · exact .inl (h1 w (by simp [hc]))
      · exact h3 w hw

/-- What `pruneTied` keeps is tied. -/
theorem pruneTied_sub {same : Name → Name → Bool} {tied : List Name} {u : Name} (h : u ∈ pruneTied same tied) :
    u ∈ tied :=
  ((pruneTied_foldl same tied []).2.1 u h).resolve_left (List.not_mem_nil)

/-- What `pruneTied` drops, a kept one stands for. -/
theorem pruneTied_cover {same : Name → Name → Bool} {tied : List Name} {u : Name} (h : u ∈ tied) :
    u ∈ pruneTied same tied ∨ ∃ v ∈ pruneTied same tied, same v u = true :=
  (pruneTied_foldl same tied []).2.2 u h

/-- What the search finds is chosen. -/
theorem orderings_chosen {score : List Name → Name → List Nat} {same : List Name → Name → Name → Bool} :
    ∀ (n : Nat) {p r o : List Name}, o ∈ orderings score same n p r → Chosen score p r o
  | n, p, [], o, h => by
    rw [show orderings score same n p [] = [p] by cases n <;> rfl, List.mem_singleton] at h
    subst h
    exact .done _
  | 0, _, _ :: _, _, h => by simp [orderings] at h
  | n + 1, p, a :: rest, o, h => by
    simp only [orderings, List.mem_flatMap] at h
    obtain ⟨u, hu, ho⟩ := h
    obtain ⟨hu, hmin⟩ := mem_tied.1 (pruneTied_sub hu)
    exact .next hu hmin (orderings_chosen n ho)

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

/-! ## Pruning by symmetry

The search drops an item that ties with a kept one when `same` says a
symmetry takes the kept one to it: a renaming `σ` that keeps what is
numbered, maps the domain `U` to itself undoing itself, and under which the
scores and what is read of each numbering (`F`) are the same. Every
numbering the full search finds then has one the pruned search finds that
reads alike. -/

section Prune

variable {α : Type} {score : List Name → Name → List Nat} {same : List Name → Name → Name → Bool}
  {F : List Name → α} {U : List Name}
  (hsame : ∀ p v u, (∀ x ∈ p, x ∈ U) → v ∈ U → u ∈ U → same p v u = true →
    ∃ σ : Name → Name, σ v = u ∧ (∀ x ∈ p, σ x = x) ∧ (∀ x ∈ U, σ x ∈ U ∧ σ (σ x) = x) ∧
      (∀ q, (∀ x ∈ q, x ∈ U) → F (q.map σ) = F q) ∧
      ∀ q w, (∀ x ∈ q, x ∈ U) → w ∈ U → score (q.map σ) (σ w) = score q w)
include hsame

/-- **Pruning loses nothing**: for each order chosen, the pruned search finds
one that `F` reads alike. -/
theorem orderings_complete : ∀ (n : Nat) {p r o : List Name}, r.length ≤ n → (∀ x ∈ p, x ∈ U) →
    (∀ x ∈ r, x ∈ U) → (∀ x ∈ U, x ∈ r ↔ x ∉ p) → Chosen score p r o →
      ∃ o' ∈ orderings score same n p r, F o' = F o
  | n, p, [], o, _, _, _, _, h => by
    cases h with
    | done => exact ⟨p, by cases n <;> simp [orderings], rfl⟩
    | next hu => cases hu
  | 0, _, _ :: _, _, h, _, _, _, _ => by simp at h
  | n + 1, p, a :: rest, o, hn, hp, hr, hpr, h => by
    obtain ⟨u, hu, hmin, hc⟩ := (chosen_cons (List.cons_ne_nil a rest)).1 h
    have hrest : ∀ w, ∀ x ∈ U, x ∈ (a :: rest).filter (· != w) ↔ x ∉ p ∧ x ≠ w := fun w x hx => by
      simp only [List.mem_filter, bne_iff_ne, ne_eq, hpr x hx]
    have hp' : ∀ w ∈ a :: rest, ∀ x ∈ p ++ [w], x ∈ U := fun w hw x hx =>
      (List.mem_append.1 hx).elim (hp x) fun h => List.mem_singleton.1 h ▸ hr w hw
    have hr' : ∀ w, ∀ x ∈ (a :: rest).filter (· != w), x ∈ U := fun w x hx => hr x (List.mem_filter.1 hx).1
    have hpr' : ∀ w, ∀ x ∈ U, x ∈ (a :: rest).filter (· != w) ↔ x ∉ p ++ [w] := fun w x hx => by
      rw [hrest w x hx]
      simp
    have hut := mem_tied.2 ⟨hu, hmin⟩
    simp only [orderings, List.mem_flatMap]
    rcases pruneTied_cover hut with hk | ⟨v, hk, hs⟩
    · obtain ⟨o', ho', he⟩ := orderings_complete n (length_filter_ne hu hn) (hp' u hu) (hr' u) (hpr' u) hc
      exact ⟨o', ⟨u, hk, ho'⟩, he⟩
    · have hv := (mem_tied.1 (pruneTied_sub hk)).1
      obtain ⟨σ, hσv, hσp, hσU, hF, hsc⟩ := hsame p v u hp (hr v hv) (hr u hu) hs
      have hinj : ∀ x ∈ U, ∀ y ∈ U, σ x = σ y → x = y := fun x hx y hy e => by
        rw [← (hσU x hx).2, ← (hσU y hy).2, e]
      have hpσ : p.map σ = p := (List.map_congr_left hσp).trans (List.map_id p)
      have himg : ∀ x, x ∈ (a :: rest).filter (· != u) ↔ ∃ y ∈ (a :: rest).filter (· != v), σ y = x := by
        intro x
        constructor
        · intro hx
          have hxU := hr' u x hx
          obtain ⟨hxp, hxu⟩ := (hrest u x hxU).1 hx
          refine ⟨σ x, (hrest v _ (hσU x hxU).1).2 ⟨fun h => hxp ?_, fun h => hxu ?_⟩, (hσU x hxU).2⟩
          · rw [← (hσU x hxU).2, hσp _ h]; exact h
          · rw [← (hσU x hxU).2, h, hσv]
        · rintro ⟨y, hy, rfl⟩
          have hyU := hr' v y hy
          obtain ⟨hyp, hyv⟩ := (hrest v y hyU).1 hy
          refine (hrest u _ (hσU y hyU).1).2 ⟨fun h => hyp ?_, fun h => hyv (hinj y hyU v (hr v hv) (h.trans hσv.symm))⟩
          rw [← (hσU y hyU).2, hσp _ h]; exact h
      obtain ⟨o₁, rfl, hc₁⟩ := hc.unmap hinj hsc (p := p ++ [v]) (by rw [List.map_append, hpσ]; simp [hσv])
        (hp' v hv) (hr' v) himg
      obtain ⟨o', ho', he⟩ := orderings_complete n (length_filter_ne hv hn) (hp' v hv) (hr' v) (hpr' v) hc₁
      refine ⟨o', ⟨v, hk, ho'⟩, he.trans (hF o₁ fun x hx => ?_).symm⟩
      exact (hc₁.subset x hx).elim (hp' v hv x) (hr' v x)

end Prune

/-! ## The least named specification -/

theorem mem_unknowns {s : Specification} {x : Name} :
    x ∈ s.unknowns ↔ x ∈ s.labelsIn ∧ ∀ l ∈ s.given, l.name ≠ x := by
  simp [Specification.unknowns, List.mem_eraseDups]

theorem canonicalName_congr {base : Name} {U U' : List Name} (h : ∀ x, x ∈ U ↔ x ∈ U') (o : List Name) :
    canonicalName base U o = canonicalName base U' o := by
  funext x
  simp only [canonicalName, List.contains_iff_mem, h]

theorem indexIn_map {ρ : Name → Name} {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, ρ a = ρ b → a = b) {x : Name}
    (hx : x ∈ D) : ∀ {o : List Name}, (∀ y ∈ o, y ∈ D) → indexIn (ρ x) (o.map ρ) = indexIn x o
  | [], _ => rfl
  | y :: ys, ho => by
    have hyx : (ρ y == ρ x) = (y == x) := by
      by_cases e : y = x
      · subst e; simp
      · rw [beq_false_of_ne e, beq_false_of_ne fun h => e (hinj _ (ho y (.head _)) _ hx h)]
    simp only [List.map_cons, indexIn, hyx, indexIn_map hinj hx fun z hz => ho z (.tail _ hz)]

/-- Under a legal renaming, the unknowns are the renamed unknowns. -/
theorem Specification.unknowns_relabel {s : Specification} {ρ : Name → Name} (hρ : s.LegalRenaming ρ) (x : Name) :
    x ∈ (s.relabel ρ).unknowns ↔ ∃ y ∈ s.unknowns, ρ y = x := by
  obtain ⟨hfix, hinj⟩ := hρ
  simp only [mem_unknowns, Specification.labelsIn_relabel, List.mem_map]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hne⟩
    exact ⟨y, ⟨hy, fun l hl e => hne l hl (by rw [← e, hfix l hl])⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, fun l hl e => hne l hl ?_⟩
    exact (hinj _ (List.mem_append_left _ hy) _ (List.mem_append_right _ (List.mem_map_of_mem hl))
      (e.symm.trans (hfix l hl).symm)).symm

/-- A renamed specification under the renamed numbering is the specification
under the numbering. -/
theorem Specification.named_relabel {s : Specification} {ρ : Name → Name} (hρ : s.LegalRenaming ρ) {o : List Name}
    (ho : ∀ x ∈ o, x ∈ s.unknowns) : (s.relabel ρ).named (o.map ρ) = s.named o := by
  have hD : ∀ x ∈ s.labelsIn, x ∈ s.labelsIn ++ s.given.map (·.name) := fun x hx => List.mem_append_left _ hx
  have hsub : ∀ x ∈ s.unknowns, x ∈ s.labelsIn := fun x hx => (mem_unknowns.1 hx).1
  simp only [Specification.named]
  rw [show (s.relabel ρ).given = s.given from rfl, Specification.relabel_relabel fun x hx => ?_]
  simp only [canonicalName, indexIn_map hρ.2 (hD x hx) fun y hy => hD y (hsub y (ho y hy))]
  split
  · rfl
  · have hc : (s.relabel ρ).unknowns.contains (ρ x) = s.unknowns.contains x := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, Specification.unknowns_relabel hρ]
      exact ⟨fun ⟨y, hy, e⟩ => hρ.2 y (hD y (hsub y hy)) x (hD x hx) e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
    rw [hc]
    split
    · rfl
    · obtain ⟨l, hl, rfl⟩ : ∃ l ∈ s.given, l.name = x := Classical.byContradiction fun hn =>
        ‹¬_› (List.contains_iff_mem.2 (mem_unknowns.2 ⟨hx, fun l hl e => hn ⟨l, hl, e⟩⟩))
      exact hρ.1 l hl

/-- Two specifications that sort alike sort alike renamed. -/
theorem Specification.sorted_relabel_congr {a b : Specification} (h : a.sorted = b.sorted) (c : Name → Name) :
    (a.relabel c).sorted = (b.relabel c).sorted := by
  rw [Specification.sorted_reorders (Specification.relabel_reorders c a.reorders_sorted),
    Specification.sorted_reorders (Specification.relabel_reorders c b.reorders_sorted), h]

/-- What `isSymmetry` checks. -/
theorem Specification.isSymmetry_spec {s : Specification} {p : List Name} {σ : Name → Name}
    (h : s.isSymmetry p σ = true) :
    (∀ x ∈ s.unknowns, σ x ∈ s.unknowns ∧ σ (σ x) = x) ∧ (∀ l ∈ s.given, σ l.name = l.name) ∧
      (∀ x ∈ p, σ x = x) ∧ (s.relabel σ).sorted = s.sorted := by
  simp only [Specification.isSymmetry, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, specKey_inj h.2⟩

/-- A symmetry is a legal renaming, under which each numbering of the unknowns
names the specification as the numbering it renames does. -/
theorem Specification.named_symmetry {s : Specification} {p : List Name} {σ : Name → Name}
    (h : s.isSymmetry p σ = true) {q : List Name} (hq : ∀ x ∈ q, x ∈ s.unknowns) :
    s.named (q.map σ) = s.named q := by
  obtain ⟨hU, hfix, -, hsort⟩ := Specification.isSymmetry_spec h
  -- Each label is an unknown or a given's name, which `σ` keeps and is no unknown.
  have hcase : ∀ x ∈ s.labelsIn ++ s.given.map (·.name), x ∈ s.unknowns ∨ (σ x = x ∧ x ∉ s.unknowns) := by
    intro x hx
    by_cases hu : x ∈ s.unknowns
    · exact .inl hu
    · obtain ⟨l, hl, rfl⟩ : ∃ l ∈ s.given, l.name = x := by
        rcases List.mem_append.1 hx with hx | hx
        · exact Classical.byContradiction fun hn => hu (mem_unknowns.2 ⟨hx, fun l hl e => hn ⟨l, hl, e⟩⟩)
        · simpa using hx
      exact .inr ⟨hfix l hl, hu⟩
  have hlegal : s.LegalRenaming σ := ⟨hfix, fun x hx y hy e => by
    rcases hcase x hx with hx | ⟨hx, hxu⟩ <;> rcases hcase y hy with hy | ⟨hy, hyu⟩
    · rw [← (hU x hx).2, ← (hU y hy).2, e]
    · exact absurd (hy ▸ e ▸ (hU x hx).1) hyu
    · exact absurd (hx ▸ e.symm ▸ (hU y hy).1) hxu
    · rw [← hx, ← hy, e]⟩
  have hsame : ∀ x, x ∈ (s.relabel σ).unknowns ↔ x ∈ s.unknowns := fun x => by
    rw [Specification.unknowns_relabel hlegal]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ (hU y hy).1, fun hx => ⟨σ x, (hU x hx).1, (hU x hx).2⟩⟩
  rw [← Specification.named_relabel hlegal hq]
  simp only [Specification.named, canonicalName_congr hsame, show (s.relabel σ).given = s.given from rfl]
  exact (Specification.sorted_relabel_congr hsort _).symm

/-- What `symmetric` says, a symmetry of `s` that keeps `p` does. -/
theorem Specification.symmetric_sound {s : Specification} {p : List Name} {v u : Name}
    (h : s.symmetric p v u = true) : ∃ σ : Name → Name, σ v = u ∧ s.isSymmetry p σ = true := by
  simp only [Specification.symmetric, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with (h | ⟨_, -, h⟩) | ⟨_, -, h⟩ <;> exact ⟨_, h⟩

/-- The pruned search for `s` finds, for every numbering chosen, one that
names `s` alike. -/
theorem Specification.mem_named_namings {s : Specification} {z : Specification} :
    z ∈ s.namings.map s.named ↔ ∃ o, Chosen s.score [] s.unknowns o ∧ s.named o = z := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨o, ho, rfl⟩
    exact ⟨o, orderings_chosen _ ho, rfl⟩
  · rintro ⟨o, ho, rfl⟩
    refine (orderings_complete (F := s.named) (fun p v u hp _ _ hs => ?_) _ (Nat.le_refl _) (by simp) (fun _ => id)
      (by simp) ho).imp fun o' ⟨h, e⟩ => ⟨h, e⟩
    obtain ⟨σ, hσv, hσ⟩ := Specification.symmetric_sound hs
    obtain ⟨hU, -, hσp, -⟩ := Specification.isSymmetry_spec hσ
    refine ⟨σ, hσv, hσp, hU, fun q hq => Specification.named_symmetry hσ hq, fun q w hq hw => ?_⟩
    simp only [Specification.score, ← List.map_singleton (f := σ), ← List.map_append]
    rw [Specification.named_symmetry hσ fun x hx => (List.mem_append.1 hx).elim (hq x) fun h =>
      List.mem_singleton.1 h ▸ hw]

/-- Two specifications whose unknowns correspond under `ρ`, and that are named
alike under numberings that correspond under `ρ`, have one least named
specification. -/
theorem leastNamed_eq_of {s t : Specification} {ρ : Name → Name}
    (hinj : ∀ a ∈ s.unknowns, ∀ b ∈ s.unknowns, ρ a = ρ b → a = b)
    (hU : ∀ x, x ∈ t.unknowns ↔ ∃ y ∈ s.unknowns, ρ y = x)
    (hn : ∀ o, (∀ x ∈ o, x ∈ s.unknowns) → t.named (o.map ρ) = s.named o) :
    t.leastNamed = s.leastNamed := by
  have hs : ∀ p u, (∀ x ∈ p, x ∈ s.unknowns) → u ∈ s.unknowns → t.score (p.map ρ) (ρ u) = s.score p u :=
    fun p u hp hu => by
      simp only [Specification.score]
      rw [← List.map_singleton (f := ρ), ← List.map_append,
        hn _ fun x hx => (List.mem_append.1 hx).elim (hp x) fun h => List.mem_singleton.1 h ▸ hu]
  have hmem : ∀ z, z ∈ t.namings.map t.named ↔ z ∈ s.namings.map s.named := fun z => by
    simp only [Specification.mem_named_namings]
    constructor
    · rintro ⟨o', ho', rfl⟩
      obtain ⟨o, rfl, ho⟩ := ho'.unmap hinj hs (p := []) rfl (by simp) (fun _ => id) hU
      exact ⟨o, ho, (hn o fun x hx => (ho.subset x hx).resolve_left (by simp)).symm⟩
    · rintro ⟨o, ho, rfl⟩
      exact ⟨_, ho.map hinj hs (by simp) (fun _ => id) hU,
        hn o fun x hx => (ho.subset x hx).resolve_left (by simp)⟩
  have hne : ∀ u : Specification, u.namings.map u.named ≠ [] := fun u => by
    obtain ⟨o, ho⟩ := Chosen.exists (score := u.score) _ [] u.unknowns (Nat.le_refl _)
    exact List.ne_nil_of_mem (Specification.mem_named_namings.2 ⟨o, ho, rfl⟩)
  unfold Specification.leastNamed Specification.leastOf
  split
  · exact absurd ‹_› (hne t)
  · split
    · exact absurd ‹_› (hne s)
    · exact minByKey_congr (fun _ _ => specKey_inj) fun z => by simp only [← ‹t.namings.map t.named = _›,
        ← ‹s.namings.map s.named = _›, hmem]

theorem Specification.leastNamed_reorders {s t : Specification} (h : s.Reorders t) : t.leastNamed = s.leastNamed := by
  have hU : ∀ x, x ∈ t.unknowns ↔ x ∈ s.unknowns := fun x => by
    simp only [mem_unknowns, h.1, Specification.labelsIn_reorders h x]
  refine leastNamed_eq_of (ρ := id) (fun _ _ _ _ => id) (by simpa using hU) fun o _ => ?_
  simp only [List.map_id_fun, id_eq, Specification.named, h.1, canonicalName_congr hU]
  exact (Specification.sorted_reorders (Specification.relabel_reorders _ h)).symm

theorem Specification.leastNamed_relabel {s : Specification} {ρ : Name → Name} (hρ : s.LegalRenaming ρ) :
    (s.relabel ρ).leastNamed = s.leastNamed :=
  leastNamed_eq_of (fun a ha b hb => hρ.2 a (List.mem_append_left _ (mem_unknowns.1 ha).1)
    b (List.mem_append_left _ (mem_unknowns.1 hb).1)) (Specification.unknowns_relabel hρ)
    fun _ ho => Specification.named_relabel hρ ho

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
    exact hx.imp_right (allLabels_erase _ x)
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

/-! ## The normal form is a writing of the specification -/

theorem le_foldl_max (f : Label → Nat) : ∀ (ls : List Label) (n : Nat),
    n ≤ ls.foldl (fun m l => max m (f l)) n ∧ ∀ l ∈ ls, f l ≤ ls.foldl (fun m l => max m (f l)) n
  | [], _ => ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | l :: ls, n => by
    obtain ⟨h1, h2⟩ := le_foldl_max f ls (max n (f l))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun l' hl' => ?_⟩
    rcases List.mem_cons.1 hl' with rfl | hl'
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 l' hl'

/-- No given's name begins with the prefix of the canonical names. -/
theorem unknownPrefix_not_prefix {given : List Label} {l : Label} (hl : l ∈ given) :
    ¬(unknownPrefix given).toList <+: l.name.toList := by
  unfold unknownPrefix
  cases hk : (List.range (given.foldl (fun n l => max n l.name.length) 0)).find? fun k =>
      !given.any fun l => ("u" ++ "".pushn '_' k).toList.isPrefixOf l.name.toList with
  | some k =>
    have := List.find?_some hk
    simp only [Bool.not_eq_true', List.any_eq_false, List.isPrefixOf_iff_prefix] at this
    simp only [hk, Option.getD_some]
    simpa using this l hl
  | none =>
    intro h
    have hlen := h.length_le
    have hl' := (le_foldl_max (fun l => l.name.length) given 0).2 l hl
    simp only [hk, Option.getD_none, String.length_toList, String.length_append, String.length_pushn] at hlen
    have : ("u" : String).length = 1 := rfl
    have : ("" : String).length = 0 := rfl
    omega

theorem mem_iff_indexIn {x : Name} : ∀ {o : List Name}, x ∈ o ↔ ∃ i, indexIn x o = some i
  | [] => by simp [indexIn]
  | y :: ys => by
    simp only [List.mem_cons, indexIn, mem_iff_indexIn (o := ys)]
    by_cases e : y = x
    · subst e; simp
    · simp only [beq_false_of_ne e, Ne.symm e, false_or, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff]
      exact ⟨fun ⟨i, h⟩ => ⟨i + 1, i, h, rfl⟩, fun ⟨_, i, h, _⟩ => ⟨i, h⟩⟩

theorem getElem?_indexIn {x : Name} : ∀ {o : List Name} {i : Nat}, indexIn x o = some i → o[i]? = some x
  | [], _, h => by simp [indexIn] at h
  | y :: ys, i, h => by
    simp only [indexIn] at h
    split at h
    · cases h; simpa using (beq_iff_eq.1 ‹_›)
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
      simpa using getElem?_indexIn hj

/-- Numbering every unknown, in an order of them, is a legal renaming. -/
theorem Specification.canonicalName_legal {s : Specification} {o : List Name} (hU : ∀ x ∈ s.unknowns, x ∈ o)
    (ho : ∀ x ∈ o, x ∈ s.unknowns) :
    s.LegalRenaming (canonicalName (unknownPrefix s.given) s.unknowns o) := by
  -- A label that is no unknown is a given's name, which the numbering keeps.
  have hkeep : ∀ x, x ∉ s.unknowns → canonicalName (unknownPrefix s.given) s.unknowns o x = x := fun x hx => by
    have : indexIn x o = none := Option.eq_none_iff_forall_ne_some.2 fun i hi =>
      hx (ho x (mem_iff_indexIn.2 ⟨i, hi⟩))
    simp [canonicalName, this, hx]
  have hnum : ∀ x ∈ s.unknowns, ∃ i, indexIn x o = some i ∧
      canonicalName (unknownPrefix s.given) s.unknowns o x = unknownPrefix s.given ++ toString i := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iff_indexIn.1 (hU x hx)
    exact ⟨i, hi, by simp [canonicalName, hi]⟩
  have hgiven : ∀ l ∈ s.given, l.name ∉ s.unknowns := fun l hl h => (mem_unknowns.1 h).2 l hl rfl
  have hD : ∀ x ∈ s.labelsIn ++ s.given.map (·.name), x ∈ s.unknowns ∨ ∃ l ∈ s.given, l.name = x := by
    intro x hx
    by_cases hu : x ∈ s.unknowns
    · exact .inl hu
    · refine .inr ?_
      rcases List.mem_append.1 hx with hx | hx
      · exact Classical.byContradiction fun hn => hu (mem_unknowns.2 ⟨hx, fun l hl e => hn ⟨l, hl, e⟩⟩)
      · simpa using hx
  -- A number is no given's name.
  have hne : ∀ l ∈ s.given, ∀ i : Nat, unknownPrefix s.given ++ toString i ≠ l.name := fun l hl i e =>
    unknownPrefix_not_prefix hl (e ▸ by simp [String.toList_append])
  refine ⟨fun l hl => hkeep _ (hgiven l hl), fun x hx y hy e => ?_⟩
  rcases hD x hx with hx | ⟨l, hl, rfl⟩ <;> rcases hD y hy with hy | ⟨l', hl', rfl⟩
  · obtain ⟨i, hi, ex⟩ := hnum x hx
    obtain ⟨j, hj, ey⟩ := hnum y hy
    rw [ex, ey, String.append_right_inj] at e
    have := getElem?_indexIn hi
    rw [Nat.repr_injective e, getElem?_indexIn hj] at this
    exact (Option.some.inj this).symm
  · obtain ⟨i, -, ex⟩ := hnum x hx
    rw [ex, hkeep _ (hgiven l' hl')] at e
    exact absurd e (hne l' hl' i)
  · obtain ⟨j, -, ey⟩ := hnum y hy
    rw [ey, hkeep _ (hgiven l hl)] at e
    exact absurd e.symm (hne l hl j)
  · rwa [hkeep _ (hgiven l hl), hkeep _ (hgiven l' hl')] at e

/-- Chosen orders hold everything they were chosen from. -/
theorem Chosen.supset {score : List Name → Name → List Nat} {p r o : List Name} (h : Chosen score p r o) :
    ∀ x, x ∈ p ∨ x ∈ r → x ∈ o := by
  induction h with
  | done => exact fun x hx => hx.elim id fun h => nomatch h
  | @next p r o u _ _ _ ih =>
    intro x hx
    apply ih
    by_cases e : x = u
    · exact .inl (List.mem_append_right _ (List.mem_singleton.2 e))
    · exact hx.imp (List.mem_append_left _) fun h => List.mem_filter.2 ⟨h, by simpa using e⟩

/-- The normal form is the specification, its projections dropped, renamed
legally and reordered (`Specification.Rewrites`). `Reorders` allows orders
the scope does not, so the normal form need not be well formed: it is a
representative, not a writing. -/
theorem Specification.rewrites_normalize (s : Specification) : s.erase.Rewrites s.normalize := by
  obtain ⟨o, hc, ho⟩ : ∃ o, Chosen s.erase.score [] s.erase.unknowns o ∧ s.normalize = s.erase.named o := by
    unfold Specification.normalize Specification.leastNamed Specification.leastOf
    split
    · rename_i h
      obtain ⟨o, hc⟩ := Chosen.exists (score := s.erase.score) _ [] s.erase.unknowns (Nat.le_refl _)
      exact absurd h (List.ne_nil_of_mem (Specification.mem_named_namings.2 ⟨o, hc, rfl⟩))
    · rename_i n ns h
      obtain ⟨o, hc, e⟩ := Specification.mem_named_namings.1 (h ▸ (minByKey_spec specKey n ns).1)
      exact ⟨o, hc, e.symm⟩
  rw [ho]
  exact ⟨_, Specification.canonicalName_legal (fun x hx => hc.supset x (.inr hx))
    (fun x hx => (hc.subset x hx).resolve_left (by simp)), Specification.reorders_sorted _⟩

/-- The fuelled search finds what the search finds. -/
theorem orderingsWithin_orderings {score : List Name → Name → List Nat} {same : List Name → Name → Name → Bool} :
    ∀ (n fuel : Nat) (p r : List Name) {f : Nat} {os : List (List Name)},
      orderingsWithin score same fuel n p r = some (f, os) → os = orderings score same n p r
  | _, _, _, [], _, _, h => by simp only [orderingsWithin, Option.some.injEq, Prod.mk.injEq] at h; simp [orderings, h.2]
  | 0, _, _, _ :: _, _, _, h => by simp only [orderingsWithin, Option.some.injEq, Prod.mk.injEq] at h; simp [orderings, h.2]
  | n + 1, fuel, p, v :: vs, f, os, h => by
    unfold orderingsWithin at h
    split at h
    · exact nomatch h
    simp only [orderings]
    simp only at h
    generalize pruneTied _ _ = L at h ⊢
    suffices ∀ (L : List Name) (g : Nat) (acc : List (List Name)), L.foldlM (fun (x : Nat × List (List Name)) u =>
        match x with
        | (f, os) => (orderingsWithin score same f n (p ++ [u]) ((v :: vs).filter (· != u))).map fun x =>
          match x with
          | (f', os') => (f', os ++ os')) (g, acc) = some (f, os) →
        os = acc ++ L.flatMap fun u => orderings score same n (p ++ [u]) ((v :: vs).filter (· != u)) from
      this L _ [] h
    intro L
    induction L with
    | nil => intro g acc h; simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; simp [h.2]
    | cons u L ih =>
      intro g acc h
      simp only [List.foldlM_cons, Option.bind_eq_bind] at h
      cases hw : orderingsWithin score same g n (p ++ [u]) ((v :: vs).filter (· != u)) with
      | none => simp [hw] at h
      | some b =>
        simp only [hw, Option.map_some, Option.bind_some] at h
        rw [ih _ _ h, orderingsWithin_orderings n g _ _ hw]
        simp

/-- **The fuelled normal form is the normal form.** -/
theorem Specification.normalizeWithin_normalize {fuel f : Nat} {s n : Specification}
    (h : s.normalizeWithin fuel = some (n, f)) : n = s.normalize := by
  obtain ⟨⟨_, os⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  rw [orderingsWithin_orderings _ _ _ _ h1]
  rfl

/-- A specification that sorts as another has its normal form, so
`firstOfSorted` drops no normal form. -/
theorem Specification.normalize_sorted (s : Specification) : s.sorted.normalize = s.normalize :=
  (Specification.normalize_reorders s.reorders_sorted).symm

theorem Specification.normalize_given (s : Specification) : s.normalize.given = s.given := by
  unfold Specification.normalize Specification.leastNamed Specification.leastOf
  split
  · rfl
  · rename_i n ns hl
    obtain ⟨o, -, h⟩ := List.mem_map.1 (hl ▸ (minByKey_spec specKey n ns).1)
    rw [← h]
    rfl

end JinagaSpec
