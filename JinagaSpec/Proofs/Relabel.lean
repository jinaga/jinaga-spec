import JinagaSpec.Proofs.FormRewrites
import JinagaSpec.Proofs.Repeated

namespace JinagaSpec

/-! ## Renaming, one match at a time -/

/-- One match with each label renamed by `f`. -/
def relabelMatch (f : Name → Name) : Match → Match
  | .mk u cs => .mk { u with name := f u.name } (relabelConditions f cs)

/-- One condition with each label renamed by `f`. -/
def relabelCondition (f : Name → Name) : Condition → Condition
  | .path pc => .path { pc with labelRight := f pc.labelRight }
  | .existential e ms => .existential e (relabelMatches f ms)

theorem relabelMatches_eq (f : Name → Name) : ∀ ms, relabelMatches f ms = ms.map (relabelMatch f)
  | [] => by simp [relabelMatches]
  | .mk _ _ :: ms => by simp [relabelMatches, relabelMatch, relabelMatches_eq f ms]

theorem relabelConditions_eq (f : Name → Name) : ∀ cs, relabelConditions f cs = cs.map (relabelCondition f)
  | [] => by simp [relabelConditions]
  | .path _ :: cs => by simp [relabelConditions, relabelCondition, relabelConditions_eq f cs]
  | .existential .. :: cs => by simp [relabelConditions, relabelCondition, relabelConditions_eq f cs]

variable (f : Name → Name)

theorem relabelMatch_conditions (m : Match) : (relabelMatch f m).conditions = m.conditions.map (relabelCondition f) := by
  cases m; simp [relabelMatch, Match.conditions, relabelConditions_eq]

theorem isPath_relabel (c : Condition) : (relabelCondition f c).isPath = c.isPath := by
  cases c <;> rfl

/-! ## The feeds of a renamed specification are the feeds renamed -/

mutual
  theorem flattenMatches_relabel : ∀ ms, flatten (ms.map (relabelMatch f)) = (flatten ms).map (relabelMatch f)
    | [] => by simp [flattenMatches]
    | .mk u cs :: rest => by
      have h := flattenConditions_relabel cs
      simp only [flatten] at flattenMatches_relabel ⊢
      rw [List.map_cons, relabelMatch, flattenMatches_cons, flattenMatches_cons, relabelConditions_eq, h.1, h.2,
        flattenMatches_relabel rest]
      simp [relabelMatch, relabelConditions_eq]

  theorem flattenConditions_relabel : ∀ cs,
      (flattenConditions (fun _ => true) (cs.map (relabelCondition f))).1 =
          (flattenConditions (fun _ => true) cs).1.map (relabelCondition f) ∧
        (flattenConditions (fun _ => true) (cs.map (relabelCondition f))).2 =
          (flattenConditions (fun _ => true) cs).2.map (relabelMatch f)
    | [] => by simp [flattenConditions]
    | c :: cs => by
      have ih := flattenConditions_relabel cs
      cases c with
      | path pc => simp [flattenConditions, relabelCondition, ih.1, ih.2]
      | existential e ms =>
        cases e
        · simp [flattenConditions, relabelCondition, ih.1, ih.2]
        · simp [flattenConditions, relabelCondition, ih.1, ih.2, relabelMatches_eq, flattenMatches_relabel ms]
end

theorem level_relabel (ns : List Match) : level (ns.map (relabelMatch f)) = (level ns).map (relabelMatch f) := by
  rw [level, level, flattenMatches_relabel, List.map_map, List.map_map]
  refine List.map_congr_left fun m _ => ?_
  cases m; simp [Match.paths, relabelMatch, relabelConditions_eq, List.filter_map, Function.comp_def, isPath_relabel]

theorem negativesOf_relabel (ms : List Match) :
    negativesOf (ms.map (relabelMatch f)) = (negativesOf ms).map (List.map (relabelMatch f)) := by
  rw [negativesOf, negativesOf, flattenMatches_relabel, List.flatMap_map, List.map_flatMap]
  refine flatMap_congr fun m _ => ?_
  obtain ⟨u, cs⟩ := m
  simp only [Match.negatives, relabelMatch, relabelConditions_eq, List.filterMap_map, List.map_filterMap]
  congr 1; funext c
  cases c with
  | path => rfl
  | existential e ms => cases e <;> simp [relabelCondition, relabelMatches_eq]

theorem addLast_relabel (c : Condition) :
    ∀ Q, addLast (relabelCondition f c) (Q.map (relabelMatch f)) = (addLast c Q).map (relabelMatch f)
  | [] => rfl
  | [.mk u cs] => by simp [addLast, Match.addCondition, relabelMatch, relabelConditions_eq]
  | m :: m' :: rest => by
    have ih := addLast_relabel c (m' :: rest)
    simp only [List.map_cons] at ih ⊢
    rw [show addLast (relabelCondition f c) (relabelMatch f m :: relabelMatch f m' :: List.map (relabelMatch f) rest) =
      relabelMatch f m :: addLast (relabelCondition f c) (relabelMatch f m' :: List.map (relabelMatch f) rest) from rfl, ih]
    rfl

theorem flatMap_attach {α β : Type} (l : List α) (F : α → List β) : (l.attach.flatMap fun x => F x.1) = l.flatMap F := by
  simp [List.flatMap_def]

mutual
  /-- **A level's feeds, renamed**, given that the continuation renames. -/
  theorem levelFeeds_relabel (k k' : List Match → List (List Match))
      (hk : ∀ Q, k' (Q.map (relabelMatch f)) = (k Q).map (List.map (relabelMatch f))) :
      ∀ P ms, levelFeeds k' (P.map (relabelMatch f)) (ms.map (relabelMatch f)) =
        (levelFeeds k P ms).map (List.map (relabelMatch f))
    | P, [] => by simp [levelFeeds, hk]
    | P, m :: rest => by
      have ih := fun Q => levelFeeds_relabel k k' hk Q rest
      rw [List.map_cons, levelFeeds, levelFeeds, ← List.map_singleton, level_relabel, ← List.map_append,
        negativesOf_relabel]
      exact negFeeds_relabel _ _ ih _ _
  termination_by _ ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  theorem negFeeds_relabel (k k' : List Match → List (List Match))
      (hk : ∀ Q, k' (Q.map (relabelMatch f)) = (k Q).map (List.map (relabelMatch f))) :
      ∀ Q negs, negFeeds k' (Q.map (relabelMatch f)) (negs.map (List.map (relabelMatch f))) =
        (negFeeds k Q negs).map (List.map (relabelMatch f))
    | Q, [] => by simp [negFeeds, hk]
    | Q, ns :: rest => by
      have ihr := fun Q => negFeeds_relabel k k' hk Q rest
      have ihl := fun ns' (_ : ns' ∈ negativesOf ns) =>
        levelFeeds_relabel (fun Q' => negFeeds k Q' rest) (fun Q' => negFeeds k' Q' (rest.map (List.map (relabelMatch f))))
          ihr (Q ++ level ns) ns'
      rw [List.map_cons, negFeeds, negFeeds, level_relabel, ← List.map_append,
        show Condition.existential false ((level ns).map (relabelMatch f)) =
          relabelCondition f (.existential false (level ns)) by simp [relabelCondition, relabelMatches_eq],
        addLast_relabel, ihr, flatMap_attach (F := fun ns' => levelFeeds _ _ ns'),
        flatMap_attach (F := fun ns' => levelFeeds _ _ ns'), negativesOf_relabel, List.flatMap_map, List.map_cons,
        List.map_append (l₁ := negFeeds _ _ _), List.map_flatMap]
      exact congrArg (_ :: _ ++ ·) (flatMap_congr ihl)
  termination_by _ negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

theorem relabelProjection_children : ∀ p : Projection,
    (relabelProjection f p).children = p.children.map fun c => (c.1.map (relabelMatch f), relabelProjection f c.2)
  | .fact _ => rfl
  | .composite cs => by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [relabelProjection, Projection.children] at ih ⊢
      cases c <;> simp [relabelComponents, ih, relabelMatches_eq]

theorem projectionFeeds_eq (p : Projection) (P : List Match) :
    projectionFeeds p P = P :: p.children.flatMap fun c => levelFeeds (projectionFeeds c.2) P c.1 := by
  rw [projectionFeeds]; exact congrArg _ (flatMap_attach _ fun (c : List Match × Projection) => levelFeeds (projectionFeeds c.2) P c.1)

theorem projectionFeeds_relabel : ∀ (p : Projection) (P : List Match),
    projectionFeeds (relabelProjection f p) (P.map (relabelMatch f)) = (projectionFeeds p P).map (List.map (relabelMatch f))
  | p, P => by
    rw [projectionFeeds_eq, projectionFeeds_eq, relabelProjection_children, List.flatMap_map,
      List.map_cons, List.map_flatMap]
    exact congrArg (_ :: ·) (flatMap_congr fun c hc =>
      levelFeeds_relabel f _ _ (projectionFeeds_relabel c.2) P c.1)
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- The partial feeds `buildFeeds` builds of a specification, before it keeps
those that walk a successor edge. -/
def partialFeeds (s : Specification) : List (List Match) := levelFeeds (projectionFeeds s.projection) [] s.matchList

/-- **The partial feeds of a renamed specification are its partial feeds
renamed**, under any renaming. -/
theorem partialFeeds_relabel (s : Specification) :
    partialFeeds (s.relabel f) = (partialFeeds s).map (List.map (relabelMatch f)) := by
  simpa [partialFeeds, Specification.relabel, relabelMatches_eq] using
    levelFeeds_relabel f _ _ (projectionFeeds_relabel f s.projection) [] s.matchList

theorem walksSuccessor_relabel (ms : List Match) : walksSuccessor (ms.map (relabelMatch f)) = walksSuccessor ms := by
  simp only [walksSuccessor, List.any_map]
  congr 1; funext m
  rw [Function.comp_apply, relabelMatch_conditions, List.any_map]
  congr 1; funext c
  cases c <;> rfl

/-- **The feeds of a renamed specification are its feeds renamed**, when
the renaming keeps which givens each partial feed uses. -/
theorem buildFeeds_relabel (s : Specification)
    (hu : ∀ F ∈ partialFeeds s, usedGivens s.given (F.map (relabelMatch f)) = usedGivens s.given F) :
    buildFeeds (s.relabel f) = (buildFeeds s).map (Specification.relabel f) := by
  have h : ∀ F ∈ partialFeeds s, asFeed s.given (F.map (relabelMatch f)) = (asFeed s.given F).relabel f := fun F hF => by
    simp [asFeed, hu F hF, Specification.relabel, relabelMatches_eq, relabelProjection, relabelComponents]
  rw [buildFeeds, buildFeeds, ← partialFeeds, ← partialFeeds, partialFeeds_relabel, feedsOf, feedsOf, List.map_map,
    List.filter_map, List.filter_map, List.map_map]
  have hf : traversesSuccessors ∘ asFeed s.given ∘ List.map (relabelMatch f) = traversesSuccessors ∘ asFeed s.given :=
    funext (walksSuccessor_relabel f)
  rw [show (s.relabel f).given = s.given from rfl, hf]
  exact List.map_congr_left fun F hF => h F (List.mem_filter.1 hF).1

/-! ## A legal renaming keeps which givens a feed uses -/

/-- The labels the matches declare or name, at every depth. -/
def labelsOf (ms : List Match) : List Name := declaredInMatches ms ++ usedInMatches ms

theorem labelsOf_relabel (ms : List Match) : labelsOf (ms.map (relabelMatch f)) = (labelsOf ms).map f := by
  rw [labelsOf, labelsOf, ← relabelMatches_eq, declaredInMatches_relabel, usedInMatches_relabel, List.map_append]

/-- **A partial feed names only the specification's labels.** -/
theorem partialFeeds_labels {s : Specification} {F : List Match} (hF : F ∈ partialFeeds s) {x : Name}
    (hx : x ∈ labelsOf F) : x ∈ s.labelsIn := by
  let φ : Name → Name := fun y => if y ∈ s.labelsIn then y else x ++ "_"
  have hs : s.relabel φ = s := Specification.relabel_of_id fun y hy => by simp [φ, hy]
  have hF' := eq_of_map_eq_self ((partialFeeds_relabel φ s).symm.trans (congrArg partialFeeds hs)) F hF
  rw [← hF', labelsOf_relabel] at hx
  obtain ⟨y, -, e⟩ := List.mem_map.1 hx
  by_cases hy : y ∈ s.labelsIn
  · rwa [← e, show φ y = y by simp [φ, hy]]
  · have := congrArg String.length (e.symm.trans (show φ y = x ++ "_" by simp [φ, hy]))
    simp at this

mutual
  theorem freeInMatches_used {inner : List Name} {x : Name} :
      ∀ {ms : List Match}, x ∈ freeInMatches inner ms → x ∈ usedInMatches ms
    | [], h => by simp [freeInMatches] at h
    | .mk _ cs :: rest, h => by
      simp only [freeInMatches, usedInMatches, List.mem_append] at h ⊢
      exact h.imp freeInConditions_used freeInMatches_used

  theorem freeInConditions_used {inner : List Name} {x : Name} :
      ∀ {cs : List Condition}, x ∈ freeInConditions inner cs → x ∈ usedInConditions cs
    | [], h => by simp [freeInConditions] at h
    | .path pc :: cs, h => by
      simp only [freeInConditions, usedInConditions, usedInCondition, List.mem_append] at h ⊢
      refine h.imp (fun h => ?_) freeInConditions_used
      split at h <;> simp_all
    | .existential _ ms :: cs, h => by
      simp only [freeInConditions, usedInConditions, usedInCondition, List.mem_append] at h ⊢
      exact h.imp freeInMatches_used freeInConditions_used
end

section
variable {f} {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, f a = f b → a = b)
include hinj

mutual
  /-- **The free labels of renamed matches are their free labels renamed**,
  when the renaming tells apart every label in sight. -/
  theorem freeInMatches_relabel : ∀ (inner : List Name) (ms : List Match), (∀ x ∈ inner ++ labelsOf ms, x ∈ D) →
      freeInMatches (inner.map f) (ms.map (relabelMatch f)) = (freeInMatches inner ms).map f
    | _, [], _ => by simp [freeInMatches]
    | inner, .mk u cs :: rest, hD => by
      simp only [labelsOf, declaredInMatches, usedInMatches, List.mem_append, List.mem_cons] at hD
      simp only [List.map_cons, relabelMatch, freeInMatches, List.map_append, relabelConditions_eq]
      rw [freeInConditions_relabel inner cs fun x hx => ?_, freeInMatches_relabel inner rest fun x hx => ?_]
      · simp only [labelsOf, List.mem_append] at hx; grind
      · simp only [labelsOf, List.mem_append] at hx; grind

  theorem freeInConditions_relabel : ∀ (inner : List Name) (cs : List Condition),
      (∀ x ∈ inner ++ declaredInConditions cs ++ usedInConditions cs, x ∈ D) →
      freeInConditions (inner.map f) (cs.map (relabelCondition f)) = (freeInConditions inner cs).map f
    | _, [], _ => by simp [freeInConditions]
    | inner, .path pc :: cs, hD => by
      simp only [declaredInConditions, usedInConditions, declaredInCondition, usedInCondition, List.mem_append,
        List.mem_cons] at hD
      simp only [List.map_cons, relabelCondition, freeInConditions, List.map_append]
      rw [freeInConditions_relabel inner cs fun x hx => by simp only [List.mem_append] at hx; grind]
      have : (inner.map f).contains (f pc.labelRight) = inner.contains pc.labelRight := by
        rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
        exact ⟨fun ⟨y, hy, e⟩ => hinj y (hD y (by simp [hy])) _ (hD _ (by simp)) e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
      rw [this]; split <;> rfl
    | inner, .existential e ms :: cs, hD => by
      simp only [declaredInConditions, usedInConditions, declaredInCondition, usedInCondition, List.mem_append] at hD
      simp only [List.map_cons, relabelCondition, freeInConditions, List.map_append, relabelMatches_eq]
      have hn : (ms.map (relabelMatch f)).map (·.unknown.name) = (ms.map (·.unknown.name)).map f := by
        simp only [List.map_map]; congr 1; funext m; cases m; rfl
      rw [hn, ← List.map_append, freeInMatches_relabel (inner ++ ms.map (·.unknown.name)) ms fun x hx => ?_,
        freeInConditions_relabel inner cs fun x hx => by simp only [List.mem_append] at hx; grind]
      simp only [labelsOf, List.mem_append] at hx
      rcases hx with (hx | hx) | hx | hx
      · exact hD x (by simp [hx])
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
        exact hD _ (.inl (.inr (.inl (by rw [declaredInMatches_eq]; exact (names_sublist ms).subset (List.mem_map_of_mem hm)))))
      · exact hD x (by simp [hx])
      · exact hD x (by simp [hx])
end

/-- A renaming that fixes the givens and tells apart every label in sight
keeps which givens the matches use. -/
theorem usedGivens_relabel {G : List Label} {ms : List Match} (hG : ∀ l ∈ G, f l.name = l.name ∧ l.name ∈ D)
    (hD : ∀ x ∈ labelsOf ms, x ∈ D) : usedGivens G (ms.map (relabelMatch f)) = usedGivens G ms := by
  have h := freeInMatches_relabel hinj [] ms (by simpa using hD)
  simp only [List.map_nil] at h
  refine List.filter_congr fun l hl => ?_
  rw [h, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  refine ⟨fun ⟨y, hy, e⟩ => ?_, fun h => ⟨_, h, (hG l hl).1⟩⟩
  have hyD : y ∈ D := hD y (List.mem_append_right _ (freeInMatches_used hy))
  rwa [hinj y hyD l.name (hG l hl).2 (e.trans (hG l hl).1.symm)] at hy

end

variable {f}

/-- The labels a legal renaming tells apart. -/
theorem Specification.LegalRenaming.inj {s : Specification} (h : s.LegalRenaming f) :
    ∀ a ∈ s.labelsIn ++ s.given.map (·.name), ∀ b ∈ s.labelsIn ++ s.given.map (·.name), f a = f b → a = b := h.2

theorem Specification.LegalRenaming.givens {s : Specification} (h : s.LegalRenaming f) :
    ∀ l ∈ s.given, f l.name = l.name ∧ l.name ∈ s.labelsIn ++ s.given.map (·.name) :=
  fun l hl => ⟨h.1 l hl, List.mem_append_right _ (List.mem_map_of_mem hl)⟩

/-- **The feeds of a legally renamed specification are its feeds renamed.** -/
theorem buildFeeds_legal {s : Specification} (h : s.LegalRenaming f) :
    buildFeeds (s.relabel f) = (buildFeeds s).map (Specification.relabel f) :=
  buildFeeds_relabel f s fun _ hF =>
    usedGivens_relabel h.inj h.givens fun _ hx => List.mem_append_left _ (partialFeeds_labels hF hx)

/-- Each feed of a specification is renamed legally by a legal renaming of it. -/
theorem legal_of_mem_buildFeeds {s e : Specification} (h : s.LegalRenaming f) (he : e ∈ buildFeeds s) :
    e.LegalRenaming f := by
  obtain ⟨F, hF, rfl⟩ := List.mem_map.1 (List.mem_filter.1 he).1
  have hl : ∀ x ∈ (asFeed s.given F).labelsIn ++ (asFeed s.given F).given.map (·.name),
      x ∈ s.labelsIn ++ s.given.map (·.name) := fun x hx => by
    simp only [asFeed, Specification.labelsIn, Projection.allLabels, Component.allLabelsList, List.append_nil,
      List.mem_append, List.mem_map, usedGivens, List.mem_filter] at hx
    rcases hx with hx | ⟨l, ⟨hl, -⟩, rfl⟩
    · exact List.mem_append_left _ (partialFeeds_labels hF (List.mem_append.2 hx))
    · exact List.mem_append_right _ (List.mem_map_of_mem hl)
  exact ⟨fun l hl => h.1 l (List.mem_filter.1 hl).1, fun a ha b hb => h.2 a (hl a ha) b (hl b hb)⟩

/-! ## A legal renaming keeps a feed's key -/

mutual
  theorem isScopedMatches_relabel : ∀ (S : List Name) (ms : List Match), isScopedMatches S ms = true →
      isScopedMatches (S.map f) (ms.map (relabelMatch f)) = true
    | _, [], _ => rfl
    | S, .mk u cs :: rest, h => by
      simp only [isScopedMatches, Bool.and_eq_true] at h
      have h1 := isScopedConditions_relabel _ _ cs h.1
      have h2 := isScopedMatches_relabel _ rest h.2
      simp only [List.map_cons] at h1 h2
      simp only [List.map_cons, relabelMatch, isScopedMatches, relabelConditions_eq, h1, h2, Bool.and_self]

  theorem isScopedConditions_relabel : ∀ (inner outer : List Name) (cs : List Condition),
      isScopedConditions inner outer cs = true →
        isScopedConditions (inner.map f) (outer.map f) (cs.map (relabelCondition f)) = true
    | _, _, [], _ => rfl
    | inner, outer, .path pc :: cs, h => by
      simp only [isScopedConditions, isScopedCondition, Bool.and_eq_true, List.contains_iff_mem] at h
      simp only [List.map_cons, relabelCondition, isScopedConditions, isScopedCondition, Bool.and_eq_true,
        List.contains_iff_mem, isScopedConditions_relabel inner outer cs h.2, and_true]
      exact List.mem_map_of_mem h.1
    | inner, outer, .existential e ms :: cs, h => by
      simp only [isScopedConditions, isScopedCondition, Bool.and_eq_true] at h
      simp only [List.map_cons, relabelCondition, isScopedConditions, isScopedCondition, relabelMatches_eq,
        isScopedMatches_relabel inner ms h.1, isScopedConditions_relabel inner outer cs h.2, Bool.and_self]
end

mutual
  theorem reordersMatches_refl : ∀ ms, ReordersMatches ms ms
    | [] => by simp [ReordersMatches]
    | .mk _ cs :: ms => by
      rw [ReordersMatches]; exact ⟨rfl, ⟨cs, reordersConditions_refl cs, .refl _⟩, reordersMatches_refl ms⟩
  theorem reordersConditions_refl : ∀ cs, ReordersConditions cs cs
    | [] => by simp [ReordersConditions]
    | .path _ :: cs => by rw [ReordersConditions]; exact ⟨rfl, reordersConditions_refl cs⟩
    | .existential _ ms :: cs => by
      rw [ReordersConditions]; exact ⟨rfl, ⟨ms, reordersMatches_refl ms, .refl _⟩, reordersConditions_refl cs⟩
end

mutual
  theorem reordersProjection_refl : ∀ p, ReordersProjection p p
    | .fact _ => by simp [ReordersProjection]
    | .composite cs => by rw [ReordersProjection]; exact reordersComponents_refl cs
  theorem reordersComponents_refl : ∀ cs, ReordersComponents cs cs
    | [] => by simp [ReordersComponents]
    | .specification _ ms p :: cs => by
      rw [ReordersComponents]
      exact ⟨rfl, ⟨ms, reordersMatches_refl ms, .refl _⟩, reordersProjection_refl p, reordersComponents_refl cs⟩
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
      simp [ReordersComponents, reordersComponents_refl cs]
end

/-- **A legal renaming is a writing.** -/
theorem Specification.LegalRenaming.rewrites {s : Specification} (h : s.LegalRenaming f) : s.Rewrites (s.relabel f) :=
  ⟨f, h, rfl, ⟨_, reordersMatches_refl _, .refl _⟩, reordersProjection_refl _⟩

/-- **A legal renaming is undone by a legal renaming.** -/
theorem Specification.LegalRenaming.inverse {s : Specification} (h : s.LegalRenaming f) :
    ∃ g, (s.relabel f).LegalRenaming g ∧ (s.relabel f).relabel g = s := by
  let D := s.labelsIn ++ s.given.map (·.name)
  let g : Name → Name := fun y => ((D.find? (f · == y)).getD y)
  have hg : ∀ x ∈ D, g (f x) = x := fun x hx => by
    obtain ⟨y, hy, e⟩ : ∃ y, D.find? (f · == f x) = some y ∧ f y = f x := by
      cases hf : D.find? (f · == f x) with
      | none => rw [List.find?_eq_none] at hf; simpa using hf x hx
      | some y => exact ⟨y, rfl, by simpa using List.find?_some hf⟩
    simp only [g, hy, Option.getD_some]
    exact h.2 y (List.mem_of_find?_eq_some hy) x hx e
  have hD : ∀ y ∈ (s.relabel f).labelsIn ++ (s.relabel f).given.map (·.name), ∃ x ∈ D, y = f x := fun y hy => by
    rw [Specification.labelsIn_relabel, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact ⟨x, List.mem_append_left _ hx, rfl⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
      exact ⟨l.name, List.mem_append_right _ (List.mem_map_of_mem hl), (h.1 l hl).symm⟩
  refine ⟨g, ⟨fun l hl => ?_, fun a ha b hb e => ?_⟩, ?_⟩
  · have := hg l.name (List.mem_append_right _ (List.mem_map_of_mem hl)); rwa [h.1 l hl] at this
  · obtain ⟨x, hx, rfl⟩ := hD a ha
    obtain ⟨y, hy, rfl⟩ := hD b hb
    rw [hg x hx, hg y hy] at e; rw [e]
  · rw [Specification.relabel_relabel (h := id) fun x hx => hg x (List.mem_append_left _ hx)]
    exact Specification.relabel_of_id fun _ _ => rfl

/-- A legal renaming of a canonical specification is canonical. -/
theorem Specification.LegalRenaming.canonical {s : Specification} (h : s.LegalRenaming f) (hc : s.canonical = true) :
    (s.relabel f).canonical = true := by
  have hu := s.usedGiven_rewrites hc h.rewrites
  obtain ⟨hnd, hd⟩ := s.distinct_rewrites hc h.rewrites
  have hS : (s.usedGiven.map (·.name)).map f = s.usedGiven.map (·.name) := by
    rw [List.map_map]; exact List.map_congr_left fun l hl => h.1 l (List.mem_filter.1 hl).1
  have hsc := isScopedMatches_relabel (f := f) _ _ (by
    simp only [Specification.canonical, bindsOnceDeep, Bool.and_eq_true] at hc; exact hc.2.2)
  rw [hS, ← relabelMatches_eq] at hsc
  simp only [Specification.canonical, bindsOnceDeep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, hu]
  refine ⟨(canonical_spec hc).1, ⟨hnd, fun x hx => ?_⟩, hsc⟩
  simpa using hd x hx

end JinagaSpec
