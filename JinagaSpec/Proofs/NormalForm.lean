import JinagaSpec.NormalForm
import JinagaSpec.Proofs.Label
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
* **The search reads no unknown's name.** The graph of a renamed
  specification is the graph renamed (`Specification.graph_renamed`), and
  refinement and the target cell commute with a renaming
  (`CGraph.Renamed.colours`, `targetCell_map`), so the cells correspond
  (`Specification.cell_corr`) and so do the leaves (`Chosen.map`,
  `Chosen.unmap`) and their named specifications
  (`Specification.named_corr`).
* **Pruning changes nothing**: two leaves with one key give an automorphism
  (`Specification.symmetry_of_named`), so `Specification.autPrunes` holds and
  `canonicalLeaf_least` applies; the least leaf, by trace and then key
  (`fullKey`), is the least of every chosen leaf
  (`Specification.leastNamed_spec`). Corresponding specifications have
  corresponding traces (`Specification.fullKey_corr`, from
  `CGraph.Renamed.invariant`), so the same leaf for both
  (`Specification.leastNamed_corr`).
* **Renaming and reordering are such correspondences**:
  `Specification.normalize_relabel` (a legal renaming,
  `Specification.isLegalRenaming_iff`), `Specification.normalize_reorders`
  (the identity: a reordering sorts alike and has the same edges,
  `Specification.edges_reorders`); together `normalize_rewrites`, and with
  `rewrites_normalize` its converse, `normalize_eq_iff`.
-/
namespace JinagaSpec

/-! ## Keys

Sorting is by keys (`matchKey`, `conditionKey`) that no two different
matches or conditions share: each is prefix free, so a key followed by
anything determines the item and what follows. Sorting by such a key gives
one list for every order of the same items, so every reordering sorts alike
(`Specification.sorted_reorders`). -/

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
    l₁.mergeSort (fun a b => key a ≤ key b) = l₂.mergeSort (fun a b => key a ≤ key b) :=
  mergeSort_inj_perm (fun a b e => (hk a b [] [] (by simpa using e)).1) h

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

theorem declaredInMatches_flatMap : ∀ ms : List Match,
    declaredInMatches ms = ms.flatMap fun m => m.unknown.name :: declaredInConditions m.conditions
  | [] => rfl
  | .mk _ _ :: ms => by simp [declaredInMatches, declaredInMatches_flatMap ms]

theorem declaredInConditions_flatMap : ∀ cs : List Condition, declaredInConditions cs = cs.flatMap declaredInCondition
  | [] => rfl
  | _ :: cs => by simp [declaredInConditions, declaredInConditions_flatMap cs]

theorem declaredInMatches_perm {l l' : List Match} (hp : l.Perm l') :
    (declaredInMatches l).Perm (declaredInMatches l') := by
  rw [declaredInMatches_flatMap, declaredInMatches_flatMap]; exact hp.flatMap_right _

theorem declaredInConditions_perm {l l' : List Condition} (hp : l.Perm l') :
    (declaredInConditions l).Perm (declaredInConditions l') := by
  rw [declaredInConditions_flatMap, declaredInConditions_flatMap]; exact hp.flatMap_right _

mutual
  /-- A reordering declares the same labels, as many times each. -/
  theorem declaredInMatches_reorders : ∀ ms l, ReordersMatches ms l →
      (declaredInMatches ms).Perm (declaredInMatches l)
    | [], [], _ => .refl _
    | .mk u cs :: ms, .mk _ cs' :: ms', h => by
      rw [ReordersMatches] at h
      obtain ⟨rfl, ⟨l, hl, hp⟩, h'⟩ := h
      exact ((declaredInConditions_reorders cs l hl).trans (declaredInConditions_perm hp)).append (declaredInMatches_reorders ms ms' h') |>.cons _
    | [], _ :: _, h | _ :: _, [], h => by simp [ReordersMatches] at h

  theorem declaredInConditions_reorders : ∀ cs l, ReordersConditions cs l →
      (declaredInConditions cs).Perm (declaredInConditions l)
    | [], [], _ => .refl _
    | .path _ :: cs, .path _ :: cs', h => by
      rw [ReordersConditions] at h
      exact (declaredInConditions_reorders cs cs' h.2).append_left _
    | .existential _ ms :: cs, .existential _ ms' :: cs', h => by
      rw [ReordersConditions] at h
      obtain ⟨-, ⟨l, hl, hp⟩, h'⟩ := h
      exact ((declaredInMatches_reorders ms l hl).trans (declaredInMatches_perm hp)).append (declaredInConditions_reorders cs cs' h')
    | [], _ :: _, h | _ :: _, [], h | .path _ :: _, .existential .. :: _, h
    | .existential .. :: _, .path _ :: _, h => by simp [ReordersConditions] at h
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

/-! ## The graph under renaming and reordering -/

/-- An edge with its ends renamed by `f`. -/
abbrev renameEdge (f : Name → Name) (e : Name × List Nat × Name) : Name × List Nat × Name := (f e.1, e.2.1, f e.2.2)

theorem scopeEdges_relabel (f : Name → Name) (x : Name) (b : Bool) :
    ∀ ms, scopeEdges (f x) b (relabelMatches f ms) = (scopeEdges x b ms).map (renameEdge f)
  | [] => by simp [relabelMatches, scopeEdges]
  | .mk _ _ :: ms => by
    have := scopeEdges_relabel f x b ms
    simp only [scopeEdges, relabelMatches, List.flatMap_cons, List.map_append] at this ⊢
    rw [this]
    rfl

mutual
  theorem edgesMatches_relabel (f : Name → Name) (ctx : List (List Nat)) :
      ∀ ms, edgesMatches ctx (relabelMatches f ms) = (edgesMatches ctx ms).map (renameEdge f)
    | [] => by simp [relabelMatches, edgesMatches]
    | .mk u cs :: ms => by
      simp only [relabelMatches, edgesMatches, edgesConditions_relabel f ctx u.name cs, edgesMatches_relabel f ctx ms,
        List.map_cons, List.map_append]

  theorem edgesConditions_relabel (f : Name → Name) (ctx : List (List Nat)) (x : Name) :
      ∀ cs, edgesConditions ctx (f x) (relabelConditions f cs) = (edgesConditions ctx x cs).map (renameEdge f)
    | [] => by simp [relabelConditions, edgesConditions]
    | .path _ :: cs => by
      simp only [relabelConditions, edgesConditions, edgesConditions_relabel f ctx x cs, List.map_cons]
    | .existential _ ms :: cs => by
      simp only [relabelConditions, edgesConditions, scopeEdges_relabel, edgesMatches_relabel f _ ms,
        edgesConditions_relabel f ctx x cs, List.map_append]
end

mutual
  theorem edgesProjection_relabel (f : Name → Name) (ctx : List (List Nat)) :
      ∀ p, edgesProjection ctx (relabelProjection f p) = (edgesProjection ctx p).map (renameEdge f)
    | .fact _ => by simp [relabelProjection, edgesProjection]
    | .composite cs => by simp only [relabelProjection, edgesProjection, edgesComponents_relabel f ctx cs]

  theorem edgesComponents_relabel (f : Name → Name) (ctx : List (List Nat)) :
      ∀ cs, edgesComponents ctx (relabelComponents f cs) = (edgesComponents ctx cs).map (renameEdge f)
    | [] => by simp [relabelComponents, edgesComponents]
    | .specification _ ms p :: cs => by
      simp only [relabelComponents, edgesComponents, edgesMatches_relabel, edgesProjection_relabel f _ p,
        edgesComponents_relabel f ctx cs, List.map_append]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
      simp only [relabelComponents, edgesComponents, edgesComponents_relabel f ctx cs]
end

/-- A renamed specification has the renamed edges. -/
theorem Specification.edges_relabel (f : Name → Name) (s : Specification) :
    (s.relabel f).edges = s.edges.map (renameEdge f) := by
  simp only [Specification.edges, Specification.relabel, edgesMatches_relabel, edgesProjection_relabel, List.map_append]

theorem mem_edgesMatches {ctx : List (List Nat)} {e : Name × List Nat × Name} : ∀ {ms : List Match},
    e ∈ edgesMatches ctx ms ↔ ∃ m ∈ ms, e ∈ edgesMatches ctx [m]
  | [] => by simp [edgesMatches]
  | .mk _ _ :: ms => by
    simp only [edgesMatches, mem_edgesMatches (ms := ms), List.mem_cons, List.mem_append, exists_eq_or_imp]
    simp

theorem mem_edgesConditions {ctx : List (List Nat)} {x : Name} {e : Name × List Nat × Name} : ∀ {cs : List Condition},
    e ∈ edgesConditions ctx x cs ↔ ∃ c ∈ cs, e ∈ edgesConditions ctx x [c]
  | [] => by simp [edgesConditions]
  | .path _ :: cs => by
    simp only [edgesConditions, mem_edgesConditions (cs := cs), List.mem_cons, exists_eq_or_imp]
    simp [or_assoc]
  | .existential _ _ :: cs => by
    simp only [edgesConditions, mem_edgesConditions (cs := cs), List.mem_cons, List.mem_append, exists_eq_or_imp]
    simp [or_assoc]

theorem edgesMatches_perm {ctx : List (List Nat)} {l l' : List Match} (hp : l.Perm l') (e : Name × List Nat × Name) :
    e ∈ edgesMatches ctx l ↔ e ∈ edgesMatches ctx l' := by
  simp only [mem_edgesMatches (ms := l), mem_edgesMatches (ms := l'), hp.mem_iff]

theorem scopeEdges_perm {x : Name} {b : Bool} {l l' : List Match} (hp : l.Perm l') (e : Name × List Nat × Name) :
    e ∈ scopeEdges x b l ↔ e ∈ scopeEdges x b l' := by
  simp only [scopeEdges, List.mem_flatMap, hp.mem_iff]

theorem scopeEdges_reorders {x : Name} {b : Bool} : ∀ ms l, ReordersMatches ms l → scopeEdges x b ms = scopeEdges x b l
  | [], [], _ => rfl
  | .mk _ _ :: ms, .mk _ _ :: l, h => by
    rw [ReordersMatches] at h
    obtain ⟨rfl, -, h⟩ := h
    have := scopeEdges_reorders (x := x) (b := b) ms l h
    simp only [scopeEdges, List.flatMap_cons] at this ⊢
    rw [this]
    rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [ReordersMatches] at h

mutual
  theorem edgesMatches_reorders {ctx : List (List Nat)} : ∀ ms l, ReordersMatches ms l → ∀ e,
      e ∈ edgesMatches ctx ms ↔ e ∈ edgesMatches ctx l
    | [], [], _, _ => .rfl
    | .mk u cs :: ms, .mk _ cs' :: ms', h, e => by
      rw [ReordersMatches] at h
      obtain ⟨rfl, ⟨l, hl, hp⟩, h'⟩ := h
      simp only [edgesMatches, List.mem_cons, List.mem_append, edgesConditions_reorders cs l hl e,
        edgesMatches_reorders ms ms' h' e, mem_edgesConditions (cs := l), mem_edgesConditions (cs := cs'), hp.mem_iff]
    | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [ReordersMatches] at h

  theorem edgesConditions_reorders {ctx : List (List Nat)} {x : Name} : ∀ cs l, ReordersConditions cs l → ∀ e,
      e ∈ edgesConditions ctx x cs ↔ e ∈ edgesConditions ctx x l
    | [], [], _, _ => .rfl
    | .path _ :: cs, .path _ :: cs', h, e => by
      rw [ReordersConditions] at h
      obtain ⟨rfl, h'⟩ := h
      simp only [edgesConditions, List.mem_cons, edgesConditions_reorders cs cs' h' e]
    | .existential _ ms :: cs, .existential _ ms' :: cs', h, e => by
      rw [ReordersConditions] at h
      obtain ⟨rfl, ⟨l, hl, hp⟩, h'⟩ := h
      simp only [edgesConditions, List.mem_append, scopeEdges_reorders ms l hl, scopeEdges_perm hp e,
        (edgesMatches_reorders ms l hl e).trans (edgesMatches_perm hp e), edgesConditions_reorders cs cs' h' e]
    | [], _ :: _, h, _ | _ :: _, [], h, _ | .path _ :: _, .existential .. :: _, h, _
    | .existential .. :: _, .path _ :: _, h, _ => by simp [ReordersConditions] at h
end

mutual
  theorem edgesProjection_reorders {ctx : List (List Nat)} : ∀ p p', ReordersProjection p p' → ∀ e,
      e ∈ edgesProjection ctx p ↔ e ∈ edgesProjection ctx p'
    | .fact _, .fact _, _, _ => by simp [edgesProjection]
    | .composite cs, .composite cs', h, e => edgesComponents_reorders cs cs' h e
    | .fact _, .composite _, h, _ | .composite _, .fact _, h, _ => by simp [ReordersProjection] at h

  theorem edgesComponents_reorders {ctx : List (List Nat)} : ∀ cs cs', ReordersComponents cs cs' → ∀ e,
      e ∈ edgesComponents ctx cs ↔ e ∈ edgesComponents ctx cs'
    | [], [], _, _ => .rfl
    | .specification _ ms p :: cs, .specification _ ms' p' :: cs', h, e => by
      rw [ReordersComponents] at h
      obtain ⟨rfl, ⟨l, hl, hp⟩, hpp, h⟩ := h
      simp only [edgesComponents, List.mem_append, (edgesMatches_reorders ms l hl e).trans (edgesMatches_perm hp e),
        edgesProjection_reorders p p' hpp e, edgesComponents_reorders cs cs' h e]
    | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [ReordersComponents] at h
    | .specification .. :: _, .fact .. :: _, h, _ | .specification .. :: _, .field .. :: _, h, _
    | .specification .. :: _, .hash .. :: _, h, _ => by simp [ReordersComponents] at h
    | .fact .. :: cs, c' :: cs', h, e | .field .. :: cs, c' :: cs', h, e | .hash .. :: cs, c' :: cs', h, e => by
      cases c' <;> simp only [ReordersComponents, reduceCtorEq, false_and] at h <;>
        obtain ⟨he, h⟩ := h <;> cases he <;> simp only [edgesComponents, edgesComponents_reorders cs cs' h e]
end

/-- A reordered specification has the same edges. -/
theorem Specification.edges_reorders {s t : Specification} (h : s.Reorders t) (e : Name × List Nat × Name) :
    e ∈ s.edges ↔ e ∈ t.edges := by
  obtain ⟨-, ⟨l, hl, hp⟩, hproj⟩ := h
  simp only [Specification.edges, List.mem_append, (edgesMatches_reorders _ l hl e).trans (edgesMatches_perm hp e),
    edgesProjection_reorders _ _ hproj e]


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

theorem indexIn_append_of_mem {x : Name} {l : List Name} : ∀ {p : List Name}, x ∈ p → indexIn x (p ++ l) = indexIn x p
  | y :: ys, h => by
    simp only [List.cons_append, indexIn]
    split
    · rfl
    · rw [indexIn_append_of_mem ((List.mem_cons.1 h).resolve_left fun e => ‹¬_› (by simp [e]))]

theorem indexIn_append_cons {x : Name} {l : List Name} : ∀ {p : List Name}, x ∉ p → indexIn x (p ++ x :: l) = some p.length
  | [], _ => by simp [indexIn]
  | y :: ys, h => by
    simp only [List.cons_append, indexIn, beq_false_of_ne fun e : y = x => h (e ▸ .head _), Bool.false_eq_true,
      ↓reduceIte, indexIn_append_cons fun h' => h (.tail _ h'), Option.map_some, List.length_cons]

theorem indexIn_of_getElem? {x : Name} {o : List Name} {i : Nat} (hnd : o.Nodup) (h : o[i]? = some x) :
    indexIn x o = some i := by
  obtain ⟨j, hj⟩ := mem_iff_indexIn.1 (List.mem_of_getElem? h)
  rw [hj, (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h).1 hnd).1 (h.trans (getElem?_indexIn hj).symm)]

mutual
  theorem relabelMatches_id : ∀ ms, relabelMatches id ms = ms
    | [] => by simp [relabelMatches]
    | .mk _ cs :: ms => by simp only [relabelMatches, id, relabelConditions_id cs, relabelMatches_id ms]

  theorem relabelConditions_id : ∀ cs, relabelConditions id cs = cs
    | [] => by simp [relabelConditions]
    | .path _ :: cs => by simp only [relabelConditions, id, relabelConditions_id cs]
    | .existential _ ms :: cs => by simp only [relabelConditions, relabelMatches_id ms, relabelConditions_id cs]
end

mutual
  theorem relabelProjection_id : ∀ p, relabelProjection id p = p
    | .fact _ => by simp [relabelProjection]
    | .composite cs => by simp only [relabelProjection, relabelComponents_id cs]

  theorem relabelComponents_id : ∀ cs, relabelComponents id cs = cs
    | [] => by simp [relabelComponents]
    | .specification _ ms p :: cs => by
      simp only [relabelComponents, relabelMatches_id ms, relabelProjection_id p, relabelComponents_id cs]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by simp only [relabelComponents, id, relabelComponents_id cs]
end

/-- Renaming each label to itself changes nothing. -/
theorem Specification.relabel_of_id {f : Name → Name} {s : Specification} (hf : ∀ x ∈ s.labelsIn, f x = x) :
    s.relabel f = s := by
  have hid : s.relabel id = s := by
    simp only [Specification.relabel, relabelMatches_id, relabelProjection_id]
  calc s.relabel f = (s.relabel id).relabel f := by rw [hid]
    _ = s := (Specification.relabel_relabel hf).trans hid

/-- A list a map leaves as it is has each item fixed by the map. -/
theorem eq_of_map_eq_self {α : Type} {f : α → α} : ∀ {l : List α}, l.map f = l → ∀ x ∈ l, f x = x
  | [], _, _, hx => nomatch hx
  | _ :: _, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact eq_of_map_eq_self h.2 x hx

/-- Every edge is between labels of the specification: renaming every other
name changes no edge (`Specification.relabel_of_id`, `edges_relabel`). -/
theorem Specification.edges_ends (s : Specification) : ∀ e ∈ s.edges, e.1 ∈ s.labelsIn ∧ e.2.2 ∈ s.labelsIn := by
  let f (x : Name) : Name := if x ∈ s.labelsIn then x else x ++ "'"
  have hf (x : Name) (h : f x = x) : x ∈ s.labelsIn := Classical.byContradiction fun hx => by
    have := congrArg String.length h
    simp [f, hx] at this
  have hmap := (s.edges_relabel f).symm.trans (congrArg Specification.edges (Specification.relabel_of_id fun x hx => by simp [f, hx]))
  exact fun e he => have h := eq_of_map_eq_self hmap e he; ⟨hf _ (congrArg (·.1) h), hf _ (congrArg (·.2.2) h)⟩

/-! ## Sorting alike -/

/-- Two specifications that sort alike have the same givens, labels, edges and
unknowns, and name alike under every numbering. -/
theorem Specification.same_of_sorted {a b : Specification} (h : a.sorted = b.sorted) :
    a.given = b.given ∧ (∀ x, x ∈ a.labelsIn ↔ x ∈ b.labelsIn) ∧ (∀ e, e ∈ a.edges ↔ e ∈ b.edges) := by
  refine ⟨(congrArg Specification.given h :), fun x => ?_, fun e => ?_⟩
  · rw [Specification.labelsIn_reorders a.reorders_sorted, h, ← Specification.labelsIn_reorders b.reorders_sorted]
  · rw [Specification.edges_reorders a.reorders_sorted, h, ← Specification.edges_reorders b.reorders_sorted]

theorem Specification.unknowns_of_sorted {a b : Specification} (h : a.sorted = b.sorted) (x : Name) :
    x ∈ a.unknowns ↔ x ∈ b.unknowns := by
  obtain ⟨hg, hl, -⟩ := Specification.same_of_sorted h
  simp only [mem_unknowns, hg, hl]

theorem Specification.named_of_sorted {a b : Specification} (h : a.sorted = b.sorted) (o : List Name) :
    a.named o = b.named o := by
  simp only [Specification.named, canonicalName_congr (Specification.unknowns_of_sorted h),
    (Specification.same_of_sorted h).1]
  exact Specification.sorted_relabel_congr h _

/-! ## The search reads no unknown's name

A specification `t` that sorts as `s` renamed legally by `ρ` (a writing of
`s`, or `s` itself under an automorphism) has the graph of `s` renamed
(`Specification.graph_renamed`), so the renamed target cells
(`Specification.cell_corr`) and the same leaf keys under the renamed
numberings (`Specification.named_corr`). -/

/-- The labels of `s` and its givens' names: where its renamings are told
apart. -/
abbrev Specification.domain (s : Specification) : List Name := s.labelsIn ++ s.given.map (·.name)

section Corresponds

variable {s t : Specification} {ρ : Name → Name} (hρ : s.LegalRenaming ρ) (h : (s.relabel ρ).sorted = t.sorted)

include hρ h

theorem Specification.unknowns_corr (x : Name) : x ∈ t.unknowns ↔ ∃ y ∈ s.unknowns, ρ y = x := by
  rw [← Specification.unknowns_of_sorted h, Specification.unknowns_relabel hρ]

theorem Specification.named_corr {o : List Name} (ho : ∀ x ∈ o, x ∈ s.unknowns) : t.named (o.map ρ) = s.named o := by
  rw [← Specification.named_of_sorted h, Specification.named_relabel hρ ho]

theorem Specification.graph_renamed {p : List Name} (hp : ∀ x ∈ p, x ∈ s.domain) :
    (s.graph p).Renamed (t.graph (p.map ρ)) ρ s.domain := by
  obtain ⟨hg, hl, he⟩ := Specification.same_of_sorted h
  have hg' : t.given = s.given := hg.symm
  have hgiven : (s.given.map (·.name)).map ρ = s.given.map (·.name) := by
    rw [List.map_map]
    exact List.map_congr_left fun l hl => hρ.1 l hl
  refine ⟨hρ.2, fun x hx => ?_, List.nodup_eraseDups' _, List.nodup_eraseDups' _, fun y => ?_, fun x hx => ?_,
    fun e he => ?_, fun e => ?_⟩
  · simp only [Specification.graph, List.mem_eraseDups, List.mem_append] at hx ⊢
    exact hx.symm
  · simp only [Specification.graph, List.mem_eraseDups, List.mem_append, hg', ← hl, Specification.labelsIn_relabel,
      List.mem_map]
    constructor
    · rintro (⟨l, hl, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨l.name, .inl ⟨l, hl, rfl⟩, hρ.1 l hl⟩
      · exact ⟨x, .inr hx, rfl⟩
    · rintro ⟨x, ⟨l, hl, rfl⟩ | hx, rfl⟩
      · exact .inl ⟨l, hl, (hρ.1 l hl).symm⟩
      · exact .inr ⟨x, hx, rfl⟩
  · have hxD : x ∈ s.domain := by
      simp only [Specification.graph, List.mem_eraseDups, List.mem_append] at hx
      exact (List.mem_append.2 hx.symm)
    have hgi : indexIn (ρ x) (s.given.map (·.name)) = indexIn x (s.given.map (·.name)) := by
      have := indexIn_map (o := s.given.map (·.name)) hρ.2 hxD fun y hy => List.mem_append_right _ hy
      rwa [hgiven] at this
    simp only [Specification.graph, hg', indexIn_map hρ.2 hxD hp, hgi]
  · exact ⟨List.mem_append_left _ (s.edges_ends e he).1, List.mem_append_left _ (s.edges_ends e he).2⟩
  · simp only [Specification.graph, ← he, Specification.edges_relabel, List.mem_map]

theorem Specification.cell_corr : ∀ p r r', (∀ x ∈ p, x ∈ s.domain) → (∀ x ∈ r, x ∈ s.domain) → r.Nodup →
    r'.Nodup → (∀ y, y ∈ r' ↔ ∃ x ∈ r, ρ x = y) → ∀ u ∈ s.domain, (ρ u ∈ t.cell (p.map ρ) r' ↔ u ∈ s.cell p r) :=
  fun _ _ _ hp hr hnd hnd' hr' _ hu =>
    targetCell_map hρ.2 (fun _ hx => (Specification.graph_renamed hρ h hp).colours hx) hr hnd hnd' hr' hu

/-- A leaf of `s`, renamed, has the key of the leaf in `t`: its trace and its
named specification. -/
theorem Specification.fullKey_corr {o : List Name} (ho : ∀ x ∈ o, x ∈ s.unknowns) :
    fullKey t.inv t.leafKey (o.map ρ) = fullKey s.inv s.leafKey o := by
  have hD : ∀ i, ∀ x ∈ o.take i, x ∈ s.domain := fun i x hx =>
    List.mem_append_left _ (mem_unknowns.1 (ho x (List.mem_of_mem_take hx))).1
  simp only [fullKey, Specification.leafKey, Specification.named_corr hρ h ho,
    tracePre_map (inv := s.inv) (inv' := t.inv) fun i => (Specification.graph_renamed hρ h (hD i)).invariant]

end Corresponds

/-! ## Automorphisms prune -/

theorem Specification.cell_sub (s : Specification) : ∀ p r u, u ∈ s.cell p r → u ∈ r :=
  fun _ _ _ h => (mem_targetCell.1 h).1

theorem Specification.cell_ne (s : Specification) : ∀ p r, r ≠ [] → s.cell p r ≠ [] :=
  fun _ _ h => targetCell_ne_nil h

theorem Specification.unknowns_nodup (s : Specification) : s.unknowns.Nodup := List.nodup_eraseDups' _

theorem Specification.unknowns_domain {s : Specification} {x : Name} (hx : x ∈ s.unknowns) : x ∈ s.domain :=
  List.mem_append_left _ (mem_unknowns.1 hx).1

/-- What the search keeps as it goes: what is individualized and what is left
are the unknowns, in some order. -/
theorem inv_step {U p r : List Name} {u : Name} (hI : (p ++ r).Perm U) (hnd : U.Nodup) (hu : u ∈ r) :
    (p ++ [u] ++ r.filter (· != u)).Perm U := by
  rw [List.append_assoc, List.singleton_append]
  exact ((perm_cons_filter (List.nodup_append.1 (hI.nodup_iff.2 hnd)).2.1 hu).append_left p).trans hI

theorem Chosen.perm {cell : List Name → List Name → List Name} (hsub : ∀ p r u, u ∈ cell p r → u ∈ r)
    {U p r o : List Name} (h : Chosen cell p r o) (hI : (p ++ r).Perm U) (hnd : U.Nodup) : o.Perm U := by
  obtain ⟨q, rfl, hq⟩ := h.shape hsub (List.nodup_append.1 (hI.nodup_iff.2 hnd)).2.1
  exact (hq.append_left p).trans hI

/-- Two orders of the unknowns that name `s` alike differ by an automorphism
of `s`: a legal renaming `σ` under which `s` sorts as itself, which takes the
names of the second to those of the first. -/
theorem Specification.symmetry_of_named {s : Specification} {o₁ o₂ : List Name} (h₁ : o₁.Perm s.unknowns)
    (h₂ : o₂.Perm s.unknowns) (he : s.named o₁ = s.named o₂) :
    s.LegalRenaming (alignWith o₁ o₂) ∧ (s.relabel (alignWith o₁ o₂)).sorted = s.sorted ∧
      (∀ x, canonicalName (unknownPrefix s.given) s.unknowns o₁ (alignWith o₁ o₂ x) =
        canonicalName (unknownPrefix s.given) s.unknowns o₂ x) ∧
      (∀ x ∈ s.domain, alignWith o₁ o₂ x ∈ s.domain) ∧ (∀ x ∈ s.unknowns, alignWith o₁ o₂ x ∈ s.unknowns) ∧
      ∀ x ∈ s.unknowns, ∃ y ∈ s.unknowns, alignWith o₁ o₂ y = x := by
  have hnd₁ := h₁.nodup_iff.2 s.unknowns_nodup
  have hnd₂ := h₂.nodup_iff.2 s.unknowns_nodup
  have hlen := h₁.length_eq.trans h₂.length_eq.symm
  -- The `i`th of `o₂` goes to the `i`th of `o₁`.
  have hat : ∀ i x, o₂[i]? = some x → ∃ y, o₁[i]? = some y ∧ alignWith o₁ o₂ x = y := fun i x hx => by
    have hi : i < o₁.length := hlen ▸ (List.getElem?_eq_some_iff.1 hx).1
    exact ⟨o₁[i], List.getElem?_eq_getElem hi, by simp [alignWith, indexIn_of_getElem? hnd₂ hx, List.getElem?_eq_getElem hi]⟩
  have hnone : ∀ {x : Name} {o : List Name}, o.Perm s.unknowns → x ∉ s.unknowns → indexIn x o = none :=
    fun ho hx => Option.eq_none_iff_forall_ne_some.2 fun i hi => hx (ho.mem_iff.1 (mem_iff_indexIn.2 ⟨i, hi⟩))
  have hc : ∀ x, canonicalName (unknownPrefix s.given) s.unknowns o₁ (alignWith o₁ o₂ x) =
      canonicalName (unknownPrefix s.given) s.unknowns o₂ x := fun x => by
    by_cases hx : x ∈ s.unknowns
    · obtain ⟨i, hi⟩ := mem_iff_indexIn.1 (h₂.mem_iff.2 hx)
      obtain ⟨y, hy, rfl⟩ := hat i x (getElem?_indexIn hi)
      simp only [canonicalName, indexIn_of_getElem? hnd₁ hy, hi]
    · have : alignWith o₁ o₂ x = x := by simp [alignWith, hnone h₂ hx]
      simp only [this, canonicalName, hnone h₁ hx, hnone h₂ hx]
  have hl₁ := s.canonicalName_legal (fun x hx => h₁.mem_iff.2 hx) fun x hx => h₁.mem_iff.1 hx
  have hl₂ := s.canonicalName_legal (fun x hx => h₂.mem_iff.2 hx) fun x hx => h₂.mem_iff.1 hx
  -- The renaming keeps the domain.
  have hD : ∀ x ∈ s.domain, alignWith o₁ o₂ x ∈ s.domain := fun x hx => by
    by_cases hu : x ∈ s.unknowns
    · obtain ⟨i, hi⟩ := mem_iff_indexIn.1 (h₂.mem_iff.2 hu)
      obtain ⟨y, hy, rfl⟩ := hat i x (getElem?_indexIn hi)
      exact Specification.unknowns_domain (h₁.mem_iff.1 (List.mem_of_getElem? hy))
    · simpa [alignWith, hnone h₂ hu] using hx
  have hlegal : s.LegalRenaming (alignWith o₁ o₂) :=
    ⟨fun l hl => by simp [alignWith, hnone h₂ fun h => (mem_unknowns.1 h).2 l hl rfl],
      fun x hx y hy e => hl₂.2 x hx y hy (by rw [← hc, ← hc, e])⟩
  refine ⟨hlegal, ?_, hc, hD, fun x hx => ?_, fun x hx => ?_⟩
  · -- `s` renamed by `σ` and then numbered by `o₁` is `s` numbered by `o₂`, which sorts as `s` numbered by
    -- `o₁`; undoing the numbering by `o₁` leaves `s` renamed by `σ`, and `s`.
    let ι (y : Name) : Name := ((s.domain.find? fun x => canonicalName (unknownPrefix s.given) s.unknowns o₁ x == y)).getD y
    have hι : ∀ x ∈ s.domain, ι (canonicalName (unknownPrefix s.given) s.unknowns o₁ x) = x := fun x hx => by
      cases hf : s.domain.find? fun z => canonicalName (unknownPrefix s.given) s.unknowns o₁ z ==
          canonicalName (unknownPrefix s.given) s.unknowns o₁ x with
      | none => exact absurd (List.find?_eq_none.1 hf x hx) (by simp)
      | some z =>
        simp only [ι, hf, Option.getD_some]
        exact hl₁.2 z (List.mem_of_find?_eq_some hf) x hx (by simpa using List.find?_some hf)
    have hsort : ((s.relabel (alignWith o₁ o₂)).relabel (canonicalName (unknownPrefix s.given) s.unknowns o₁)).sorted =
        (s.relabel (canonicalName (unknownPrefix s.given) s.unknowns o₁)).sorted := by
      rw [Specification.relabel_relabel fun x _ => hc x]
      exact he.symm
    have := Specification.sorted_relabel_congr hsort ι
    rwa [Specification.relabel_relabel (h := id) fun x hx => by
        rw [Specification.labelsIn_relabel] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact hι _ (hD y (List.mem_append_left _ hy)),
      Specification.relabel_relabel (h := id) fun x hx => hι x (List.mem_append_left _ hx),
      Specification.relabel_of_id (f := id) fun _ _ => rfl, Specification.relabel_of_id (f := id) fun _ _ => rfl] at this
  · obtain ⟨i, hi⟩ := mem_iff_indexIn.1 (h₂.mem_iff.2 hx)
    obtain ⟨y, hy, rfl⟩ := hat i x (getElem?_indexIn hi)
    exact h₁.mem_iff.1 (List.mem_of_getElem? hy)
  · obtain ⟨i, hi⟩ := mem_iff_indexIn.1 (h₁.mem_iff.2 hx)
    have hi' : i < o₂.length := hlen ▸ (List.getElem?_eq_some_iff.1 (getElem?_indexIn hi)).1
    obtain ⟨y, hy, e⟩ := hat i o₂[i] (List.getElem?_eq_getElem hi')
    exact ⟨o₂[i], h₂.mem_iff.1 (List.getElem_mem hi'), e.trans (Option.some.inj (hy.symm.trans (getElem?_indexIn hi)))⟩

/-- **Automorphisms prune**: two leaves of equal key below two names of a
target cell differ by an automorphism that keeps what is individualized, so
every key below the second is one below the first. -/
theorem Specification.autPrunes (s : Specification) :
    AutPrunes s.cell (fullKey s.inv s.leafKey) s.leafKey fun p r => (p ++ r).Perm s.unknowns := by
  intro p r u w o₁ o₂ hI hu hw h₁ h₂ hk o ho
  have hU := s.unknowns_nodup
  have hpr := hI.nodup_iff.2 hU
  have hur := s.cell_sub _ _ _ hu
  have hwr := s.cell_sub _ _ _ hw
  have hmem : ∀ x, x ∈ r ↔ x ∈ s.unknowns ∧ x ∉ p := fun x => by
    rw [← hI.mem_iff, List.mem_append]
    exact ⟨fun h => ⟨.inr h, fun h' => (List.nodup_append.1 hpr).2.2 x h' x h rfl⟩, fun ⟨h, h'⟩ => h.resolve_left h'⟩
  have hp₁ := h₁.perm s.cell_sub (inv_step hI hU hwr) hU
  have hp₂ := h₂.perm s.cell_sub (inv_step hI hU hur) hU
  obtain ⟨hσ, hsort, hc, hD, hU', hsurj⟩ := Specification.symmetry_of_named hp₁ hp₂ (specKey_inj hk)
  have hl₁ := s.canonicalName_legal (fun x hx => hp₁.mem_iff.2 hx) fun x hx => hp₁.mem_iff.1 hx
  generalize alignWith o₁ o₂ = σ at hσ hsort hc hD hU' hsurj
  obtain ⟨q₁, rfl, -⟩ := h₁.shape s.cell_sub ((List.nodup_append.1 hpr).2.1.filter _)
  obtain ⟨q₂, rfl, -⟩ := h₂.shape s.cell_sub ((List.nodup_append.1 hpr).2.1.filter _)
  have hpD : ∀ x ∈ p, x ∈ s.domain := fun x hx =>
    Specification.unknowns_domain (hI.mem_iff.1 (List.mem_append_left _ hx))
  have hrD : ∀ x ∈ r, x ∈ s.domain := fun x hx => Specification.unknowns_domain ((hmem x).1 hx).1
  -- `σ` keeps what is individualized, and takes `u` to `w`.
  have hfix : ∀ x ∈ p, σ x = x := fun x hx => hl₁.2 _ (hD x (hpD x hx)) _ (hpD x hx) (by
    rw [hc x]
    simp only [canonicalName, List.append_assoc, indexIn_append_of_mem hx])
  have hσu : σ u = w := hl₁.2 _ (hD u (hrD u hur)) _ (hrD w hwr) (by
    rw [hc u]
    simp only [canonicalName, List.append_assoc, List.singleton_append, indexIn_append_cons ((hmem u).1 hur).2,
      indexIn_append_cons ((hmem w).1 hwr).2])
  have hmap : (p ++ [u]).map σ = p ++ [w] := by
    rw [List.map_append, List.map_congr_left hfix]
    simp [hσu]
  have himg : ∀ y, y ∈ r.filter (· != w) ↔ ∃ x ∈ r.filter (· != u), σ x = y := by
    intro y
    simp only [List.mem_filter, bne_iff_ne, ne_eq, hmem]
    constructor
    · rintro ⟨⟨hy, hyp⟩, hyw⟩
      obtain ⟨x, hx, rfl⟩ := hsurj y hy
      exact ⟨x, ⟨⟨hx, fun hxp => hyp (by rw [hfix x hxp]; exact hxp)⟩, fun e => hyw (e ▸ hσu)⟩, rfl⟩
    · rintro ⟨x, ⟨⟨hx, hxp⟩, hxu⟩, rfl⟩
      refine ⟨⟨hU' x hx, fun hp' => hxp ?_⟩, fun e => hxu (hσ.2 x (Specification.unknowns_domain hx) u
        (hrD u hur) (e.trans hσu.symm))⟩
      rw [hσ.2 x (Specification.unknowns_domain hx) (σ x) (hpD _ hp') (hfix _ hp').symm]
      exact hp'
  have hmapped := ho.map hσ.2 (Specification.cell_corr hσ hsort) s.cell_sub
    (fun x hx => (List.mem_append.1 hx).elim (hpD x) fun h => List.mem_singleton.1 h ▸ hrD u hur)
    (fun x hx => hrD x (List.mem_filter.1 hx).1) ((List.nodup_append.1 hpr).2.1.filter _) ((List.nodup_append.1 hpr).2.1.filter _) himg
  rw [hmap] at hmapped
  exact ⟨o.map σ, hmapped,
    Specification.fullKey_corr hσ hsort fun x hx => (ho.perm s.cell_sub (inv_step hI hU hur) hU).mem_iff.1 hx⟩

/-! ## The least named specification -/

/-- `s` named by the canonical leaf, which has the least key of every leaf
the search without pruning reaches. -/
theorem Specification.leastNamed_spec (s : Specification) :
    ∃ o, s.leastNamed = s.named o ∧ Chosen s.cell [] s.unknowns o ∧
      ∀ o', Chosen s.cell [] s.unknowns o' → fullKey s.inv s.leafKey o ≤ fullKey s.inv s.leafKey o' := by
  obtain ⟨o, h, hc, hle⟩ := canonicalLeaf_least s.cell_sub s.cell_ne
    (fun _ _ _ hI hu => inv_step hI s.unknowns_nodup (s.cell_sub _ _ _ hu)) s.autPrunes (U := s.unknowns) (List.Perm.refl _)
  exact ⟨o, by rw [Specification.leastNamed, h], hc, hle⟩

/-- **The least named specification reads no name**: a specification that
sorts as `s` renamed legally has the least named specification of `s`. -/
theorem Specification.leastNamed_corr {s t : Specification} {ρ : Name → Name} (hρ : s.LegalRenaming ρ)
    (h : (s.relabel ρ).sorted = t.sorted) : t.leastNamed = s.leastNamed := by
  obtain ⟨os, hs, hcs, hles⟩ := s.leastNamed_spec
  obtain ⟨ot, ht, hct, hlet⟩ := t.leastNamed_spec
  have hU := Specification.unknowns_corr hρ h
  have hUD : ∀ x ∈ s.unknowns, x ∈ s.domain := fun _ => Specification.unknowns_domain
  have sub : ∀ {o}, Chosen s.cell [] s.unknowns o → ∀ x ∈ o, x ∈ s.unknowns := fun hc _ hx =>
    (hc.perm s.cell_sub (List.Perm.refl _) s.unknowns_nodup).mem_iff.1 hx
  rw [hs, ht]
  obtain ⟨o, rfl, hc⟩ := hct.unmap hρ.2 (Specification.cell_corr hρ h) t.cell_sub (p := []) rfl
    (fun _ h => nomatch h) hUD s.unknowns_nodup t.unknowns_nodup hU
  have h1 := hles o hc
  have h2 := hlet _ (hcs.map hρ.2 (Specification.cell_corr hρ h) s.cell_sub (fun _ h => nomatch h) hUD
    s.unknowns_nodup t.unknowns_nodup hU)
  rw [Specification.fullKey_corr hρ h (sub hc), Specification.fullKey_corr hρ h (sub hcs)] at h2
  rw [Specification.named_corr hρ h (sub hc)]
  exact specKey_inj (fullKey_key (fun a b => CGraph.invariant_delim (s.graph a) (s.graph b)) (List.le_antisymm h2 h1))

/-! ## The normal form -/

theorem Specification.erase_reorders {s t : Specification} (h : s.Reorders t) : s.erase.Reorders t.erase :=
  ⟨h.1, h.2.1, Projection.erase_reorders _ _ h.2.2⟩

theorem Specification.relabel_erase (ρ : Name → Name) (s : Specification) : (s.relabel ρ).erase = s.erase.relabel ρ := by
  simp only [Specification.erase, Specification.relabel, relabelProjection_erase]

/-- A renaming legal for `s` is legal for a specification with its givens
and fewer labels. -/
theorem Specification.LegalRenaming.mono {s t : Specification} {ρ : Name → Name} (hρ : s.LegalRenaming ρ)
    (hg : t.given = s.given) (hl : ∀ x ∈ t.labelsIn, x ∈ s.labelsIn) : t.LegalRenaming ρ := by
  have hD : ∀ x ∈ t.labelsIn ++ t.given.map (·.name), x ∈ s.labelsIn ++ s.given.map (·.name) := fun x hx => by
    rw [hg] at hx
    exact (List.mem_append.1 hx).elim (fun h => List.mem_append_left _ (hl x h)) (List.mem_append_right _)
  exact ⟨hg ▸ hρ.1, fun x hx y hy => hρ.2 x (hD x hx) y (hD y hy)⟩

theorem Specification.legal_erase {s : Specification} {ρ : Name → Name} (hρ : s.LegalRenaming ρ) :
    s.erase.LegalRenaming ρ :=
  hρ.mono rfl fun x hx => by
    simp only [Specification.labelsIn, Specification.erase, List.mem_append] at hx ⊢
    exact hx.imp_right (allLabels_erase _ x)

/-- **The normal form is the same for every reordering**: of the matches of
any level and the conditions of any match. -/
theorem Specification.normalize_reorders {s t : Specification} (h : s.Reorders t) : s.normalize = t.normalize :=
  (Specification.leastNamed_corr (ρ := id) ⟨fun _ _ => rfl, fun _ _ _ _ => id⟩ (by
    rw [Specification.relabel_of_id (f := id) fun _ _ => rfl]
    exact Specification.sorted_reorders (Specification.erase_reorders h))).symm

/-- **The normal form is the same under every legal renaming** of the
unknowns. -/
theorem Specification.normalize_relabel {s : Specification} {ρ : Name → Name} (hρ : s.LegalRenaming ρ) :
    (s.relabel ρ).normalize = s.normalize :=
  Specification.leastNamed_corr (Specification.legal_erase hρ) (by rw [Specification.relabel_erase])

/-- **The normal form is the same for every writing**: the unknowns renamed
legally, and the matches of every level and the conditions of every match in
any order. -/
theorem Specification.normalize_rewrites {s t : Specification} (h : s.Rewrites t) : s.normalize = t.normalize := by
  obtain ⟨ρ, hρ, hr⟩ := h
  rw [← Specification.normalize_relabel hρ, Specification.normalize_reorders hr]

/-- The normal form is the specification, its projections dropped, renamed
legally and reordered (`Specification.Rewrites`). `Reorders` allows orders
the scope does not, so the normal form need not be well formed: it is a
representative, not a writing. -/
theorem Specification.rewrites_normalize (s : Specification) : s.erase.Rewrites s.normalize := by
  obtain ⟨o, ho, hc, -⟩ := s.erase.leastNamed_spec
  have hp := hc.perm s.erase.cell_sub (List.Perm.refl _) s.erase.unknowns_nodup
  rw [Specification.normalize, ho]
  exact ⟨_, Specification.canonicalName_legal (fun x hx => hp.mem_iff.2 hx) (fun x hx => hp.mem_iff.1 hx),
    Specification.reorders_sorted _⟩

mutual
  theorem Projection.erase_erase : ∀ p : Projection, p.erase.erase = p.erase
    | .fact _ => rfl
    | .composite cs => by simp only [Projection.erase, Component.eraseList_erase cs]
  theorem Component.eraseList_erase : ∀ cs : List Component, Component.eraseList (Component.eraseList cs) = Component.eraseList cs
    | [] => rfl
    | .specification n ms p :: cs => by
      simp only [Component.eraseList, Projection.erase_erase p, Component.eraseList_erase cs]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by simp only [Component.eraseList, Component.eraseList_erase cs]
end

theorem Specification.isLegalRenaming_iff {s : Specification} {ρ : Name → Name} :
    s.isLegalRenaming ρ = true ↔ s.LegalRenaming ρ := by
  simp only [Specification.isLegalRenaming, Specification.LegalRenaming, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun x hx y hy h => (h2 x hx y hy).resolve_left (absurd h)⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun x hx y hy => (Classical.em (ρ x = ρ y)).elim (fun h => .inr (h2 x hx y hy h)) .inl⟩⟩

/-- **One normal form, one specification**: two specifications have the same
normal form exactly when, their projections dropped, both are writings of
one specification (`Specification.Rewrites`). -/
theorem Specification.normalize_eq_iff {s t : Specification} :
    s.normalize = t.normalize ↔ ∃ n, s.erase.Rewrites n ∧ t.erase.Rewrites n := by
  refine ⟨fun h => ⟨_, s.rewrites_normalize, h ▸ t.rewrites_normalize⟩, fun ⟨n, hs, ht⟩ => ?_⟩
  have h := (Specification.normalize_rewrites hs).trans (Specification.normalize_rewrites ht).symm
  simpa only [Specification.normalize, Specification.erase, Projection.erase_erase] using h

/-- A specification that sorts as another has its normal form, so
`firstOfSorted` drops no normal form. -/
theorem Specification.normalize_sorted (s : Specification) : s.sorted.normalize = s.normalize :=
  (Specification.normalize_reorders s.reorders_sorted).symm

theorem Specification.normalize_given (s : Specification) : s.normalize.given = s.given := by
  obtain ⟨o, ho, -⟩ := s.erase.leastNamed_spec
  rw [Specification.normalize, ho]
  rfl


end JinagaSpec
