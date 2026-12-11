import JinagaSpec.Proofs.FormRewrites
import JinagaSpec.Proofs.Repeated

/-!
# A legal renaming renames a read's feeds (jinaga-spec#149)

* `buildFeeds_legal`: the feeds of a legally renamed specification are its
  feeds renamed, each legally (`legal_of_mem_buildFeeds`), so each keeps its
  key (`Specification.LegalRenaming.readKey`, `Proofs/ReadClass.lean`).
* `Specification.collapse_relabel`: **collapsing commutes with a legal
  renaming** of a specification whose descendants are well formed and
  declare each label once, and whose givens are named once: two conditions
  have one key (`repeatKey`) after the renaming exactly when they had one
  before (`repeatKey_relabel`, from `levelForm_rewrites` and
  `Form.key_complete`), so the same conditions are dropped.
* `mem_labels_of_natural`: what every legal renaming fixing a specification
  fixes names only its labels, by which a partial feed, a descendant's
  matches and the collapse name only the specification's labels.
-/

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

mutual
  /-- **A level's feeds, renamed**, given that the continuation renames. Cut
  as written, neither the context, nor the matches before the level, nor the
  cut, is read (`levelFeeds_written`), so each side has its own. -/
  theorem levelFeeds_relabel (k k' : List Match → List (List Match))
      (hk : ∀ Q, k' (Q.map (relabelMatch f)) = (k Q).map (List.map (relabelMatch f))) :
      ∀ X X' P before before' ms, levelFeeds .written k' X' (P.map (relabelMatch f)) before' (ms.map (relabelMatch f)) =
        (levelFeeds .written k X P before ms).map (List.map (relabelMatch f))
    | X, X', P, before, before', [] => by simp [levelFeeds, hk]
    | X, X', P, before, before', m :: rest => by
      have ih := fun Q => levelFeeds_relabel k k' hk X X' Q (before ++ [m]) (before' ++ [relabelMatch f m]) rest
      rw [List.map_cons, levelFeeds, levelFeeds, ← List.map_singleton, level_relabel, ← List.map_append,
        negativesOf_relabel]
      exact negFeeds_relabel _ _ ih _ _ _ _
  termination_by _ _ _ _ _ ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  theorem negFeeds_relabel (k k' : List Match → List (List Match))
      (hk : ∀ Q, k' (Q.map (relabelMatch f)) = (k Q).map (List.map (relabelMatch f))) :
      ∀ c c' Q negs, negFeeds .written k' c' (Q.map (relabelMatch f)) (negs.map (List.map (relabelMatch f))) =
        (negFeeds .written k c Q negs).map (List.map (relabelMatch f))
    | c, c', Q, [] => by simp [negFeeds, hk]
    | c, c', Q, ns :: rest => by
      have ihr := fun c c' Q => negFeeds_relabel k k' hk c c' Q rest
      have ihl := fun ns' (_ : ns' ∈ negativesOf ns) =>
        levelFeeds_relabel (fun Q' => negFeeds .written k (c.next ns (some (Q'.drop Q.length))) Q' rest)
          (fun Q' => negFeeds .written k' (c'.next (ns.map (relabelMatch f)) (some (Q'.drop (Q.map (relabelMatch f)).length)))
            Q' (rest.map (List.map (relabelMatch f))))
          (fun Q' => ihr _ _ Q') (Q ++ level ns) ((Q ++ level ns).map (relabelMatch f)) (Q ++ level ns) [] [] ns'
      rw [List.map_cons, negFeeds_false, negFeeds_false, level_relabel, ← List.map_append,
        show Condition.existential false ((level ns).map (relabelMatch f)) =
          relabelCondition f (.existential false (level ns)) by simp [relabelCondition, relabelMatches_eq],
        addLast_relabel, ihr, flatMap_attach_val (F := fun ns' => levelFeeds .written _ _ _ _ ns'),
        flatMap_attach_val (F := fun ns' => levelFeeds .written _ _ _ _ ns'), negativesOf_relabel, List.flatMap_map,
        List.map_cons, List.map_append (l₁ := negFeeds _ _ _ _ _), List.map_flatMap]
      exact congrArg (_ :: _ ++ ·) (flatMap_congr fun ns' h => by rw [← ihl ns' h, List.map_append])
  termination_by _ _ _ negs => (maxSize negs, negs.length)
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

theorem projectionFeeds_eq (dep : Cutting) (p : Projection) (P : List Match) :
    projectionFeeds dep p P = P :: p.children.flatMap fun c => levelFeeds dep (projectionFeeds dep c.2) P P [] c.1 := by
  rw [projectionFeeds]
  exact congrArg _ (flatMap_attach_val fun (c : List Match × Projection) => levelFeeds dep (projectionFeeds dep c.2) P P [] c.1)

theorem projectionFeeds_relabel : ∀ (p : Projection) (P : List Match),
    projectionFeeds .written (relabelProjection f p) (P.map (relabelMatch f)) =
      (projectionFeeds .written p P).map (List.map (relabelMatch f))
  | p, P => by
    rw [projectionFeeds_eq, projectionFeeds_eq, relabelProjection_children, List.flatMap_map,
      List.map_cons, List.map_flatMap]
    exact congrArg (_ :: ·) (flatMap_congr fun c hc =>
      levelFeeds_relabel f _ _ (projectionFeeds_relabel c.2) P _ P [] [] c.1)
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- The partial feeds `buildFeeds` builds of a specification, before it keeps
those that walk a successor edge. -/
def partialFeeds (s : Specification) : List (List Match) :=
  levelFeeds .written (projectionFeeds .written s.projection) [] [] [] s.matchList

/-- **The partial feeds of a renamed specification are its partial feeds
renamed**, under any renaming. -/
theorem partialFeeds_relabel (s : Specification) :
    partialFeeds (s.relabel f) = (partialFeeds s).map (List.map (relabelMatch f)) := by
  simpa [partialFeeds, Specification.relabel, relabelMatches_eq] using
    levelFeeds_relabel f _ _ (projectionFeeds_relabel f s.projection) [] [] [] [] [] s.matchList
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
  rw [buildFeeds, buildFeedsBy, buildFeedsBy, ← partialFeeds, ← partialFeeds, partialFeeds_relabel, feedsOf, feedsOf, List.map_map,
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

/-- **What every renaming that fixes `E` fixes holds only `E`'s names.** -/
theorem mem_of_fixed {E L : List Name} (h : ∀ φ : Name → Name, (∀ y ∈ E, φ y = y) → L.map φ = L) :
    ∀ x ∈ L, x ∈ E := fun x hx => by
  let φ : Name → Name := fun y => if y ∈ E then y else y ++ "_"
  have hfix := eq_of_map_eq_self (h φ fun y hy => by simp only [φ, hy, ite_true]) x hx
  refine Classical.byContradiction fun hn => ?_
  have := congrArg String.length (hfix.symm.trans (show φ x = x ++ "_" by simp only [φ, hn, ite_false]))
  simp at this

/-- **What every renaming of a specification renames with it names only its
labels**: a list of labels that each legal renaming fixing the specification
fixes holds only its labels and its givens' names. -/
theorem mem_labels_of_natural {s : Specification} {l : List Name}
    (h : ∀ φ, s.LegalRenaming φ → s.relabel φ = s → l.map φ = l) {x : Name} (hx : x ∈ l) :
    x ∈ s.labelsIn ++ s.given.map (·.name) :=
  mem_of_fixed (fun φ hφ => h φ ⟨fun l hl => hφ _ (List.mem_append_right _ (List.mem_map_of_mem hl)),
    fun a ha b hb e => by rwa [hφ a ha, hφ b hb] at e⟩
    (Specification.relabel_of_id fun y hy => hφ y (List.mem_append_left _ hy))) x hx

/-- **A partial feed names only the specification's labels.** -/
theorem partialFeeds_labels {s : Specification} {F : List Match} (hF : F ∈ partialFeeds s) {x : Name}
    (hx : x ∈ labelsOf F) : x ∈ s.labelsIn ++ s.given.map (·.name) :=
  mem_labels_of_natural (fun φ _ hs => by
    rw [← labelsOf_relabel, eq_of_map_eq_self ((partialFeeds_relabel φ s).symm.trans (congrArg partialFeeds hs)) F hF])
    hx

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

variable {f}

mutual
  /-- **The free labels of renamed matches are their free labels renamed**,
  when the renaming tells apart every label in sight. -/
  theorem freeInMatches_relabel {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, f a = f b → a = b) : ∀ (inner : List Name) (ms : List Match), (∀ x ∈ inner ++ labelsOf ms, x ∈ D) →
      freeInMatches (inner.map f) (ms.map (relabelMatch f)) = (freeInMatches inner ms).map f
    | _, [], _ => by simp [freeInMatches]
    | inner, .mk u cs :: rest, hD => by
      simp only [labelsOf, declaredInMatches, usedInMatches, List.mem_append, List.mem_cons] at hD
      simp only [List.map_cons, relabelMatch, freeInMatches, List.map_append, relabelConditions_eq]
      rw [freeInConditions_relabel hinj inner cs fun x hx => ?_, freeInMatches_relabel hinj inner rest fun x hx => ?_]
      · simp only [labelsOf, List.mem_append] at hx; grind
      · simp only [List.mem_append] at hx; grind

  theorem freeInConditions_relabel {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, f a = f b → a = b) : ∀ (inner : List Name) (cs : List Condition),
      (∀ x ∈ inner ++ declaredInConditions cs ++ usedInConditions cs, x ∈ D) →
      freeInConditions (inner.map f) (cs.map (relabelCondition f)) = (freeInConditions inner cs).map f
    | _, [], _ => by simp [freeInConditions]
    | inner, .path pc :: cs, hD => by
      simp only [declaredInConditions, usedInConditions, declaredInCondition, usedInCondition, List.mem_append,
        List.mem_cons] at hD
      simp only [List.map_cons, relabelCondition, freeInConditions, List.map_append]
      rw [freeInConditions_relabel hinj inner cs fun x hx => by simp only [List.mem_append] at hx; grind]
      have : (inner.map f).contains (f pc.labelRight) = inner.contains pc.labelRight := by
        rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
        exact ⟨fun ⟨y, hy, e⟩ => hinj y (hD y (by simp [hy])) _ (hD _ (by simp)) e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
      rw [this]; split <;> rfl
    | inner, .existential e ms :: cs, hD => by
      simp only [declaredInConditions, usedInConditions, declaredInCondition, usedInCondition, List.mem_append] at hD
      simp only [List.map_cons, relabelCondition, freeInConditions, List.map_append, relabelMatches_eq]
      have hn : (ms.map (relabelMatch f)).map (·.unknown.name) = (ms.map (·.unknown.name)).map f := by
        simp only [List.map_map]; congr 1; funext m; cases m; rfl
      rw [hn, ← List.map_append, freeInMatches_relabel hinj (inner ++ ms.map (·.unknown.name)) ms fun x hx => ?_,
        freeInConditions_relabel hinj inner cs fun x hx => by simp only [List.mem_append] at hx; grind]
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
theorem usedGivens_relabel {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, f a = f b → a = b) {G : List Label} {ms : List Match} (hG : ∀ l ∈ G, f l.name = l.name ∧ l.name ∈ D)
    (hD : ∀ x ∈ labelsOf ms, x ∈ D) : usedGivens G (ms.map (relabelMatch f)) = usedGivens G ms := by
  have h := freeInMatches_relabel hinj [] ms (by simpa using hD)
  simp only [List.map_nil] at h
  refine List.filter_congr fun l hl => ?_
  rw [h, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  refine ⟨fun ⟨y, hy, e⟩ => ?_, fun h => ⟨_, h, (hG l hl).1⟩⟩
  have hyD : y ∈ D := hD y (List.mem_append_right _ (freeInMatches_used hy))
  rwa [hinj y hyD l.name (hG l hl).2 (e.trans (hG l hl).1.symm)] at hy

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
    usedGivens_relabel h.inj h.givens fun _ hx => partialFeeds_labels hF hx

/-- Each feed of a specification is renamed legally by a legal renaming of it. -/
theorem legal_of_mem_buildFeeds {s e : Specification} (h : s.LegalRenaming f) (he : e ∈ buildFeeds s) :
    e.LegalRenaming f := by
  obtain ⟨F, hF, rfl⟩ := List.mem_map.1 (List.mem_filter.1 he).1
  have hl : ∀ x ∈ (asFeed s.given F).labelsIn ++ (asFeed s.given F).given.map (·.name),
      x ∈ s.labelsIn ++ s.given.map (·.name) := fun x hx => by
    simp only [asFeed, Specification.labelsIn, Projection.allLabels, Component.allLabelsList, List.append_nil,
      List.mem_append, List.mem_map, usedGivens, List.mem_filter] at hx
    rcases hx with hx | ⟨l, ⟨hl, -⟩, rfl⟩
    · exact partialFeeds_labels hF (List.mem_append.2 hx)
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

/-! ## Collapsing commutes with a legal renaming -/

/-- A label renamed by `f`. -/
def relabelLabel (f : Name → Name) (l : Label) : Label := { l with name := f l.name }

theorem names_relabelLabel (f : Name → Name) (L : List Label) :
    (L.map (relabelLabel f)).map (·.name) = (L.map (·.name)).map f := by
  simp [List.map_map, Function.comp_def, relabelLabel]

theorem names_relabel {σ : Name → Name} (ms : List Match) : names (ms.map (relabelMatch σ)) = (names ms).map σ := by
  simp only [names, List.map_map]; congr 1; funext m; cases m; rfl

theorem declaredMatches_relabel (f : Name → Name) (ms : List Match) :
    declaredMatches (ms.map (relabelMatch f)) = (declaredMatches ms).map f := by
  rw [← declaredInMatches_eq, ← declaredInMatches_eq, ← relabelMatches_eq, declaredInMatches_relabel]

/-- The first of each key, of items renamed, is the first of each key
renamed, when the renaming keeps which keys are equal. -/
theorem firstOfKeys_map {α α' β β' : Type} [BEq β] [LawfulBEq β] [BEq β'] [LawfulBEq β'] {key : α → β}
    {key' : α' → β'} {φ : α → α'} :
    ∀ (S l : List α), (∀ a ∈ l, ∀ b ∈ S ++ l, key' (φ a) = key' (φ b) ↔ key a = key b) →
      firstOfKeys key' (S.map (key' ∘ φ)) (l.map φ) = (firstOfKeys key (S.map key) l).map φ
  | _, [], _ => rfl
  | S, a :: l, h => by
    have hc : (S.map (key' ∘ φ)).contains (key' (φ a)) = (S.map key).contains (key a) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map, List.mem_map]
      exact exists_congr fun b => and_congr_right fun hb =>
        ⟨fun e => ((h a (.head _) b (by simp [hb])).1 e.symm).symm,
          fun e => ((h a (.head _) b (by simp [hb])).2 e.symm).symm⟩
    simp only [List.map_cons, firstOfKeys, hc]
    split
    · exact firstOfKeys_map S l fun x hx y hy => h x (.tail _ hx) y (by simp at hy ⊢; grind)
    · have := firstOfKeys_map (a :: S) l fun x hx y hy => h x (.tail _ hx) y (by simp at hy ⊢; grind)
      simp only [List.map_cons, Function.comp_apply] at this
      rw [this]; rfl

mutual
  theorem isScopedMatches_complete : ∀ (scope : List Name) (ms : List Match),
      ScopedMatches scope ms → isScopedMatches scope ms = true
    | _, [], _ => rfl
    | scope, .mk u cs :: rest, h => by
      rw [ScopedMatches] at h
      simp only [isScopedMatches, Bool.and_eq_true]
      exact ⟨isScopedConditions_complete _ _ cs h.1, isScopedMatches_complete _ rest h.2⟩

  theorem isScopedConditions_complete : ∀ (inner outer : List Name) (cs : List Condition),
      ScopedConditions inner outer cs → isScopedConditions inner outer cs = true
    | _, _, [], _ => rfl
    | inner, outer, c :: cs, h => by
      rw [ScopedConditions] at h
      simp only [isScopedConditions, Bool.and_eq_true]
      exact ⟨isScopedCondition_complete _ _ c h.1, isScopedConditions_complete _ _ cs h.2⟩

  theorem isScopedCondition_complete : ∀ (inner outer : List Name) (c : Condition),
      ScopedCondition inner outer c → isScopedCondition inner outer c = true
    | _, _, .path _, h => by simpa [isScopedCondition, ScopedCondition] using h
    | inner, _, .existential _ ms, h => isScopedMatches_complete inner ms h
end

theorem scopedMatches_relabel {S : List Name} {ms : List Match} (h : ScopedMatches S ms) :
    ScopedMatches (S.map f) (relabelMatches f ms) := by
  rw [relabelMatches_eq]
  exact isScopedMatches_spec _ _ (isScopedMatches_relabel _ _ (isScopedMatches_complete _ _ h))

theorem Distinct.relabel {S D : List Name} {ms : List Match} (hinj : ∀ a ∈ D, ∀ b ∈ D, f a = f b → a = b)
    (hD : ∀ x ∈ S ++ declaredMatches ms, x ∈ D) (h : Distinct S ms) : Distinct (S.map f) (relabelMatches f ms) := by
  rw [relabelMatches_eq, Distinct, declaredMatches_relabel]
  refine ⟨nodup_map_of_inj h.1 fun a ha b hb => hinj a (hD a (by simp [ha])) b (hD b (by simp [hb])), fun x hx hS => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨z, hz, e⟩ := List.mem_map.1 hS
  exact h.2 y hy (hinj z (hD z (by simp [hz])) y (hD y (by simp [hy])) e ▸ hz)

theorem zip_map_self (f : Name → Name) : ∀ l : List Name, l.zip (l.map f) = l.map fun x => (x, f x)
  | [] => rfl
  | a :: l => by simp [zip_map_self f l]

/-- What collapsing the matches `ms` inside the labels `L` asks of a renaming
to commute with it: the labels in scope are named once, the matches declare
labels new to them, once each, and name only labels in scope, and the
renaming tells apart all of these (`D`). -/
def RelabelOk (D : List Name) (L : List Label) (ms : List Match) : Prop :=
  (L.map (·.name)).Nodup ∧ Distinct (L.map (·.name)) ms ∧ ScopedMatches (L.map (·.name)) ms ∧
    ∀ x ∈ L.map (·.name) ++ declaredMatches ms, x ∈ D

theorem RelabelOk.after {D : List Name} {L : List Label} {a b : List Match} (h : RelabelOk D L (a ++ b)) :
    RelabelOk D (scopeLabels L a) b := by
  obtain ⟨hnd, hd, hsc, hD⟩ := h
  rw [RelabelOk, scopeLabels_names]
  have hnd' := nodup_scope hnd hd
  simp only [names, List.map_append, ← List.append_assoc] at hnd'
  refine ⟨?_, hd.after, (scopedMatches_append.1 hsc).2, fun x hx => hD x ?_⟩
  · rw [scopeAfter_eq]
    exact (List.perm_append_comm.trans (List.Perm.append_right _ (List.reverse_perm _).symm)).nodup_iff.1
      (List.nodup_append.1 hnd').1
  · rw [scopeAfter_eq, List.mem_append, List.mem_append, List.mem_reverse] at hx
    rw [declared_append, ← List.append_assoc, List.mem_append, List.mem_append]
    exact hx.elim (·.elim (fun h => .inl (.inr ((names_sublist a).subset h))) (.inl ∘ .inl)) .inr

/-- What it asks of an existential condition of the first match, inside the
labels after it. -/
theorem RelabelOk.cond {D : List Name} {L : List Label} {u : Label} {cs : List Condition} {rest : List Match}
    (h : RelabelOk D L (.mk u cs :: rest)) {e : Bool} {ns : List Match} (hc : Condition.existential e ns ∈ cs) :
    RelabelOk D (u :: L) ns := by
  obtain ⟨hnd, hd, hsc, hD⟩ := h
  rw [ScopedMatches] at hsc
  obtain ⟨hd', hsc'⟩ := condOk_cons hd hsc.1 _ hc
  refine ⟨List.nodup_cons.2 ⟨hd.2 _ (by simp [declaredMatches]), hnd⟩, hd', hsc', fun x hx => ?_⟩
  simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | hx
  · exact hD _ (List.mem_append_right _ (by simp [declaredMatches]))
  · exact hD x (List.mem_append_left _ hx)
  · exact hD x (List.mem_append_right _ (declared_cond_sub List.mem_cons_self hc hx))

/-- And of the matches collapsed. -/
theorem RelabelOk.collapse {D : List Name} {L L' : List Label} {ms : List Match} (h : RelabelOk D L ms) :
    RelabelOk D L (collapseMatches L' ms) := by
  obtain ⟨hnd, hd, hsc, hD⟩ := h
  have hs := (collapseMatches_declared L' ms).subset
  refine ⟨hnd, ⟨(collapseMatches_declared _ _).nodup hd.1, fun x hx => hd.2 x (hs hx)⟩,
    collapseMatches_scoped _ _ _ hsc, fun x hx => hD x ?_⟩
  simp only [List.mem_append] at hx ⊢
  exact hx.imp_right (hs ·)

/-- **A renaming keeps an existential condition's key**, when it tells apart
the labels in scope and those the condition declares. -/
theorem repeatKey_relabel {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, f a = f b → a = b) {L : List Label} {e : Bool}
    {ms : List Match} (h : RelabelOk D L ms) :
    repeatKey (L.map (relabelLabel f)) (.existential e (relabelMatches f ms)) = repeatKey L (.existential e ms) := by
  obtain ⟨hnd, hd, hsc, hD⟩ := h
  have hLD : ∀ x ∈ L.map (·.name), x ∈ D := fun x hx => hD x (List.mem_append_left _ hx)
  have hnd' := nodup_map_of_inj hnd fun a ha b hb => hinj a (hLD a ha) b (hLD b hb)
  have hd' := hd.relabel hinj hD
  have hsc' := scopedMatches_relabel (f := f) hsc
  rw [← names_relabelLabel] at hnd' hd' hsc'
  have hπ : (L.map (·.name)).zip ((L.map (relabelLabel f)).map (·.name)) = (L.map (·.name)).map fun x => (x, f x) := by
    rw [names_relabelLabel, zip_map_self]
  obtain ⟨lam, hb, hf, he⟩ := levelForm_rewrites hinj ms (relabelMatches f ms) e id id L (L.map (relabelLabel f))
    ((L.map (·.name)).map fun x => (x, f x)) (MatchesRel.level ⟨_, reordersMatches_refl _, .refl _⟩) hd hd' hsc hnd hnd'
    (fun a' => by simp [relabelLabel, eq_comm]) hD (fun z hz => List.mem_map_of_mem hz)
    (by simpa [List.map_map, Function.comp_def] using hnd)
    (by simpa [List.map_map, Function.comp_def, relabelLabel] using hnd')
    (fun p hp => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
      exact ⟨fun h => hd.2 _ h hz, fun h => hd'.2 _ h (by rw [names_relabelLabel]; exact List.mem_map_of_mem hz)⟩)
  rw [← hπ] at hf he
  simp only [repeatKey, Prod.mk.injEq, true_and]
  exact (Form.key_complete hnd hnd' (by simp) (levelForm_wf hd hsc) (levelForm_wf hd' hsc')
    ((mem_bijections hb).1 ▸ .refl _) hf he fun _ _ => rfl).symm

/-- **Collapsing commutes with a renaming** that tells apart the labels in
scope and those the matches declare. -/
theorem collapseMatches_relabel {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, f a = f b → a = b) :
    ∀ (L : List Label) (ms : List Match), RelabelOk D L ms →
      collapseMatches (L.map (relabelLabel f)) (relabelMatches f ms) = relabelMatches f (collapseMatches L ms)
  | _, [], _ => by simp [collapseMatches, relabelMatches]
  | L, .mk u cs :: rest, h => by
    have hL : (u :: L).map (relabelLabel f) = { u with name := f u.name } :: L.map (relabelLabel f) := rfl
    have hstep : ∀ c ∈ cs, collapseCondition ((u :: L).map (relabelLabel f)) (relabelCondition f c) =
        relabelCondition f (collapseCondition (u :: L) c)
      | .path _, _ => rfl
      | .existential e ns, hc => by
        simp only [relabelCondition, collapseCondition]
        rw [collapseMatches_relabel hinj (u :: L) ns (h.cond hc)]
    have hkey : ∀ a ∈ cs.map (collapseCondition (u :: L)), ∀ b ∈ [] ++ cs.map (collapseCondition (u :: L)),
        repeatKey ((u :: L).map (relabelLabel f)) (relabelCondition f a) =
          repeatKey ((u :: L).map (relabelLabel f)) (relabelCondition f b) ↔
        repeatKey (u :: L) a = repeatKey (u :: L) b := by
      intro a ha b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 (by simpa using hb)
      have hlab : ∀ {pc}, Condition.path pc ∈ cs → pc.labelRight ∈ D := fun hc => by
        obtain ⟨-, -, hsc, hD⟩ := h
        rw [ScopedMatches] at hsc
        exact hD _ (List.mem_append_left _ (scopedConditions_mem hsc.1 hc))
      cases c with
      | path pc => cases c' with
        | path pc' =>
          simp only [collapseCondition, relabelCondition, repeatKey, Prod.mk.injEq, Option.some.injEq, and_true]
          refine ⟨fun h => ?_, fun h => by rw [h]⟩
          cases pc; cases pc'
          simp only [PathCondition.mk.injEq] at h ⊢
          exact ⟨h.1, hinj _ (hlab hc) _ (hlab hc') h.2.1, h.2.2⟩
        | existential => simp [collapseCondition, relabelCondition, repeatKey]
      | existential e ns => cases c' with
        | path => simp [collapseCondition, relabelCondition, repeatKey]
        | existential e' ns' =>
          simp only [collapseCondition, relabelCondition]
          rw [repeatKey_relabel hinj (h.cond hc).collapse, repeatKey_relabel hinj (h.cond hc').collapse]
    have hf := firstOfKeys_map [] _ hkey
    simp only [List.map_nil] at hf
    simp only [relabelMatches, collapseMatches_cons, ← hL, relabelConditions_eq, List.map_map]
    rw [List.map_congr_left (f := collapseCondition _ ∘ relabelCondition f) (g := relabelCondition f ∘ collapseCondition _)
      hstep, ← List.map_map, hf, collapseMatches_relabel hinj (u :: L) rest (RelabelOk.after (a := [.mk u cs]) h)]
termination_by _ ms => sizeOf ms
decreasing_by all_goals (try have := List.sizeOf_lt_of_mem hc); simp_all; omega

theorem scopeLabels_relabel : ∀ (L : List Label) (ms : List Match),
    scopeLabels (L.map (relabelLabel f)) (relabelMatches f ms) = (scopeLabels L ms).map (relabelLabel f)
  | _, [] => by simp [scopeLabels, relabelMatches]
  | L, .mk u _ :: ms => by
    simp only [relabelMatches, scopeLabels]
    exact scopeLabels_relabel (u :: L) ms

theorem mem_children {n : String} {ms : List Match} {q : Projection} {cs : List Component}
    (h : Component.specification n ms q ∈ cs) : (ms, q) ∈ (Projection.composite cs).children := by
  simp only [Projection.children, List.mem_filterMap]
  exact ⟨_, h, rfl⟩

mutual
  /-- **Collapsing a projection commutes with a renaming** that tells apart
  the labels of each of its paths. -/
  theorem collapseProjection_relabel {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, f a = f b → a = b) : ∀ (L : List Label) (p : Projection), (∀ x ∈ p.paths, RelabelOk D L x.1) →
      collapseProjection (L.map (relabelLabel f)) (relabelProjection f p) = relabelProjection f (collapseProjection L p)
    | _, .fact _, _ => rfl
    | L, .composite cs, h => by
      simp only [collapseProjection, relabelProjection]
      rw [collapseComponents_relabel hinj L cs fun _ _ _ hc y hy =>
        h _ (mem_paths.2 (.inr ⟨_, mem_children hc, y, hy, rfl⟩))]

  theorem collapseComponents_relabel {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, f a = f b → a = b) : ∀ (L : List Label) (cs : List Component),
      (∀ n ms q, Component.specification n ms q ∈ cs → ∀ y ∈ q.paths, RelabelOk D L (ms ++ y.1)) →
      collapseComponents (L.map (relabelLabel f)) (relabelComponents f cs) =
        relabelComponents f (collapseComponents L cs)
    | _, [], _ => rfl
    | L, .specification n ms q :: cs, h => by
      have h0 := h n ms q (.head _) _ (mem_paths.2 (.inl rfl))
      rw [List.append_nil] at h0
      simp only [relabelComponents, collapseComponents]
      rw [collapseMatches_relabel hinj L ms h0, scopeLabels_relabel,
        collapseProjection_relabel hinj _ q fun y hy => (h n ms q (.head _) y hy).after,
        collapseComponents_relabel hinj L cs fun n ms q hc => h n ms q (.tail _ hc)]
    | L, .fact .. :: cs, h | L, .field .. :: cs, h | L, .hash .. :: cs, h => by
      simp only [relabelComponents, collapseComponents]
      rw [collapseComponents_relabel hinj L cs fun n ms q hc => h n ms q (.tail _ hc)]
end

theorem paths_eq (p : Projection) :
    p.paths = ([], p) :: p.children.flatMap fun c => c.2.paths.map fun x => (c.1 ++ x.1, x.2) := by
  rw [Projection.paths]
  exact congrArg _ (flatMap_attach_val fun (c : List Match × Projection) => c.2.paths.map fun x => (c.1 ++ x.1, x.2))

theorem paths_relabel : ∀ p : Projection,
    (relabelProjection f p).paths = p.paths.map fun x => (x.1.map (relabelMatch f), relabelProjection f x.2)
  | p => by
    rw [paths_eq, paths_eq, relabelProjection_children, List.flatMap_map, List.map_cons, List.map_flatMap]
    exact congrArg (_ :: ·) (flatMap_congr fun c hc => by
      rw [paths_relabel c.2, List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => by simp)
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

theorem Specification.descendants_relabel (s : Specification) :
    (s.relabel f).descendants = s.descendants.map (Specification.relabel f) := by
  simp only [Specification.descendants, Specification.relabel, paths_relabel, List.map_map]
  exact List.map_congr_left fun x _ => by simp [Specification.relabel, relabelMatches_eq]

/-- **A descendant's matches declare and name only the specification's labels.** -/
theorem labels_descendant {s d : Specification} (hd : d ∈ s.descendants) {x : Name}
    (hx : x ∈ labelsOf d.matchList) : x ∈ s.labelsIn ++ s.given.map (·.name) :=
  mem_labels_of_natural (fun φ _ hs => by
    have := eq_of_map_eq_self ((s.descendants_relabel (f := φ)).symm.trans (congrArg _ hs)) d hd
    rw [← labelsOf_relabel, ← relabelMatches_eq]
    exact congrArg (fun t => labelsOf t.matchList) this) hx

/-- What collapsing a specification asks of a renaming to commute with it:
it is legal, and the specification is apart (`Specification.Apart`). -/
theorem Specification.collapse_relabel {s : Specification} (h : s.LegalRenaming f)
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d)
    (hg : (s.given.map (·.name)).Nodup) : (s.relabel f).collapse = s.collapse.relabel f := by
  have hG : s.given.map (relabelLabel f) = s.given :=
    (List.map_congr_left (g := id) fun l hl => by simp [relabelLabel, h.1 l hl]).trans (List.map_id _)
  have hok : ∀ x ∈ s.projection.paths, RelabelOk (s.labelsIn ++ s.given.map (·.name)) s.given (s.matchList ++ x.1) :=
    fun x hx => by
      have hm := mem_descendants hx
      refine ⟨hg, ⟨hd _ hm, wellNamed_declared _ _ (hwf _ hm).wellNamed⟩, (hwf _ hm).inScope, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_right _ hy
      · exact labels_descendant hm (List.mem_append_left _ (by rw [declaredInMatches_eq]; exact hy))
  have h0 := hok _ (mem_paths.2 (.inl rfl))
  rw [List.append_nil] at h0
  have hm := collapseMatches_relabel h.2 s.given s.matchList h0
  have hp := collapseProjection_relabel h.2 _ s.projection fun x hx => (hok x hx).after
  have hsl := scopeLabels_relabel (f := f) s.given s.matchList
  rw [hG] at hm hsl
  rw [← hsl] at hp
  simp only [Specification.collapse, Specification.relabel, hm, hp]

/-- A legal renaming of a specification renames its collapse legally. -/
theorem Specification.LegalRenaming.collapse {s : Specification} (h : s.LegalRenaming f)
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d)
    (hg : (s.given.map (·.name)).Nodup) : s.collapse.LegalRenaming f := by
  have hl : ∀ x ∈ s.collapse.labelsIn ++ s.given.map (·.name), x ∈ s.labelsIn ++ s.given.map (·.name) :=
    fun _ => mem_labels_of_natural fun φ hφ hs => by
      have e := Specification.collapse_relabel hφ hwf hd hg
      rw [hs] at e
      rw [List.map_append, ← Specification.labelsIn_relabel, ← e, List.map_map]
      exact congrArg _ (List.map_congr_left fun l hl => hφ.1 l hl)
  exact ⟨h.1, fun a ha b hb => h.2 a (hl a ha) b (hl b hb)⟩

end JinagaSpec
