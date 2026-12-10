import JinagaSpec.Proofs.CanonInvariance
import JinagaSpec.Proofs.Projections
import JinagaSpec.Proofs.ReadClass

/-!
# Every writing of a read has feeds of the same keys (jinaga-spec#156)

**`canonFeeds_writing`**: for two reads whose every descendant is well
formed and whose givens are each named once (`Specification.givensNamedOnce`),
one a writing of the other (`Specification.WritingOf`, which compares them
renamed apart, so each is apart, `Specification.Apart`), the feeds in
canonical order (`canonFeeds`) have the same keys
(`Specification.readKey`), feed for feed. The steps:

* The labelling fits a renaming (`Specification.ranked_writing`): of the
  legal renamings under which the spread specifications sort alike, one
  ranks each label as the other labelling ranks its original.
* The canonical order reads no name: renamed, under a labelling that ranks
  each label as the first ranks its original, a level, its child
  specifications and the specification in canonical order are those in
  canonical order renamed (`canonLevel_relabel`, `canonProjection_relabel`,
  `canonBy_relabel`). So is the spread (`spreadSpec_relabel`), which keeps
  every label (`Specification.labels_sub_spread`).
* Two specifications of one view (spread and sorted alike) that the
  canonical order reads (`LevelOk` of every descendant) have one canonical
  order, their fact, field and hash projections aside (`canonBy_congr`,
  from `canonLevel_congr` and `canonProjection_congr`).
* So a writing has the canonical order renamed legally
  (`Specification.canonOrder_writing`); collapsing keeps it
  (`Specification.Apart.collapse_writing`), and the collapse renamed is a
  writing (`Specification.writingOf_relabel`), so the second order is the
  first's renamed too. A legal renaming keeps each feed's key
  (`buildFeeds_readKeys_legal`), and the feeds read no fact, field or hash
  projection (`buildFeeds_erase`).

Two mutants of `canonFeeds` keep every writing's keys too: the order once,
not collapsed (`canonOrder_feeds_writing`), and collapsed, not ordered again
(`canonOrder_collapse_feeds_writing`).
-/

namespace JinagaSpec

/-! ## A renaming that fits the labelling -/

/-- **A writing has a renaming that fits the labelling**: of two
specifications that sort alike under a legal renaming, some legal renaming
takes the `i`th label of the first's canonical leaf to the `i`th of the
second's, so that the two labellings rank each label and its image alike. -/
theorem Specification.ranked_writing {a b : Specification} {ρ : Name → Name} (hρ : a.LegalRenaming ρ)
    (h : (a.relabel ρ).sorted = b.sorted) :
    ∃ σ, a.LegalRenaming σ ∧ (a.relabel σ).sorted = b.sorted ∧
      ∀ x ∈ a.domain, rankIn b.leafOrder (σ x) = rankIn a.leafOrder x := by
  obtain ⟨o, ho, hc⟩ := b.leafOrder_spec.1.unmap hρ.2 (Specification.cell_corr hρ h) b.cell_sub (p := []) rfl
    (fun _ h => nomatch h) (fun _ => Specification.unknowns_domain) a.unknowns_nodup b.unknowns_nodup
    (Specification.unknowns_corr hρ h)
  have hpo : o.Perm a.unknowns := hc.perm a.cell_sub (List.Perm.refl _) a.unknowns_nodup
  have hn : a.named o = a.named a.leafOrder := by
    rw [← Specification.named_corr hρ h fun x hx => hpo.mem_iff.1 hx, ← ho]
    exact Specification.leastNamed_corr hρ h
  obtain ⟨hβ, hsort, -, hD, -, -⟩ := Specification.symmetry_of_named hpo a.leafOrder_perm hn
  refine ⟨fun x => ρ (alignWith o a.leafOrder x), ⟨fun l hl => by show ρ _ = _; rw [hβ.1 l hl, hρ.1 l hl],
    fun x hx y hy e => hβ.2 x hx y hy (hρ.2 _ (hD x hx) _ (hD y hy) e)⟩, ?_, fun x hx => ?_⟩
  · rw [← Specification.relabel_relabel (f := alignWith o a.leafOrder) (g := ρ) fun _ _ => rfl,
      Specification.sorted_relabel_congr hsort, h]
  · have hndb := b.leafOrder_perm.nodup_iff.2 b.unknowns_nodup
    by_cases hu : x ∉ a.unknowns
    · -- A given: kept, and in neither leaf.
      obtain ⟨l, hl, rfl⟩ : ∃ l ∈ a.given, l.name = x := by
        rcases List.mem_append.1 hx with hx | hx
        · exact Classical.byContradiction fun h => hu (mem_unknowns.2 ⟨hx, fun l hl e => h ⟨l, hl, e⟩⟩)
        · exact List.mem_map.1 hx
      have hgb : l ∈ b.given := (Specification.same_of_sorted h).1 ▸ hl
      have hnone : ∀ {c : Specification} {y : Name}, (∃ l ∈ c.given, l.name = y) → indexIn y c.leafOrder = none :=
        fun ⟨l, hl, e⟩ => Option.eq_none_iff_forall_ne_some.2 fun i hi =>
          (mem_unknowns.1 (Specification.leafOrder_perm _ |>.mem_iff.1 (mem_iff_indexIn.2 ⟨i, hi⟩))).2 l hl e
      simp only [rankIn, alignWith, hnone ⟨l, hl, rfl⟩, Option.bind_none, Option.getD_none, hρ.1 l hl,
        hnone ⟨l, hgb, rfl⟩]
      rw [ho, List.length_map, hpo.length_eq, a.leafOrder_perm.length_eq]
    rw [Classical.not_not] at hu
    obtain ⟨i, hi⟩ := mem_iff_indexIn.1 (a.leafOrder_perm.mem_iff.2 hu)
    have hlen : i < o.length := by
      rw [hpo.length_eq, ← a.leafOrder_perm.length_eq]; exact (List.getElem?_eq_some_iff.1 (getElem?_indexIn hi)).1
    have hb : b.leafOrder[i]? = some (ρ o[i]) := by rw [ho, List.getElem?_map, List.getElem?_eq_getElem hlen]; rfl
    simp only [rankIn, alignWith, hi, Option.bind_some, List.getElem?_eq_getElem hlen, Option.getD_some,
      indexIn_of_getElem? hndb hb]

/-! ## The greedy order reads its keys only at the units -/

theorem minByKey_congr {α : Type} {key key' : α → List Nat} :
    ∀ (x : α) (l : List α), (∀ a ∈ x :: l, key a = key' a) → minByKey key x l = minByKey key' x l
  | _, [], _ => rfl
  | x, y :: ys, h => by
    simp only [minByKey]
    rw [h x (by simp), h y (by simp)]
    exact minByKey_congr _ ys fun a ha => h a (by
      rcases List.mem_cons.1 ha with rfl | ha
      · split <;> simp
      · simp [ha])

theorem pickNext_ext {J J' : Nat → Nat → Bool} {T T' : Nat → Bool} {K K' : Nat → List Nat} {placed rest : List Nat}
    (hJ : ∀ i ∈ rest, ∀ j ∈ placed, J i j = J' i j) (hT : ∀ i ∈ rest, T i = T' i) (hK : ∀ i ∈ rest, K i = K' i) :
    pickNext J T K placed rest = pickNext J' T' K' placed rest := by
  have hany : ∀ i ∈ rest, placed.any (J i) = placed.any (J' i) := fun i hi => by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact ⟨fun ⟨j, hj, e⟩ => ⟨j, hj, hJ i hi j hj ▸ e⟩, fun ⟨j, hj, e⟩ => ⟨j, hj, (hJ i hi j hj).symm ▸ e⟩⟩
  have hc : pickCands J T placed rest = pickCands J' T' placed rest := by
    simp only [pickCands, List.filter_congr (l := rest) fun i hi => hany i hi,
      List.filter_congr (l := rest) (p := fun u => T u || placed.any (J u)) fun i hi => by rw [hT i hi, hany i hi]]
  have hsub := pickCands_sub J T placed rest
  show (match pickCands J T placed rest with | [] => 0 | c :: cs => minByKey K c cs) =
    (match pickCands J' T' placed rest with | [] => 0 | c :: cs => minByKey K' c cs)
  rw [← hc]
  split
  · rfl
  · rename_i c cs h
    exact minByKey_congr _ _ fun a ha => hK a (hsub (h ▸ ha))

/-- **The greedy order reads its keys only at the units**: two systems of keys
that agree on the units order them alike. -/
theorem greedy_ext {J J' : Nat → Nat → Bool} {T T' : Nat → Bool} {K K' : Nat → List Nat} :
    ∀ (n : Nat) (placed rest : List Nat), (∀ i ∈ rest, ∀ j ∈ placed ++ rest, J i j = J' i j) →
      (∀ i ∈ rest, T i = T' i) → (∀ i ∈ rest, K i = K' i) → greedy J T K n placed rest = greedy J' T' K' n placed rest
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, [], _, _, _ => rfl
  | n + 1, placed, r :: rs, hJ, hT, hK => by
    have hp := pickNext_ext (placed := placed) (rest := r :: rs) (fun i hi j hj => hJ i hi j (List.mem_append_left _ hj)) hT hK
    have hm := pickNext_mem (joined := J) (toCtx := T) (key := K) (placed := placed) (List.cons_ne_nil r rs)
    simp only [greedy, ← hp]
    refine greedy_ext n _ _ (fun i hi j hj => hJ i (List.erase_subset hi) j ?_) (fun i hi => hT i (List.erase_subset hi))
      fun i hi => hK i (List.erase_subset hi)
    rcases List.mem_append.1 hj with hj | hj
    · rcases List.mem_append.1 hj with hj | hj
      · exact List.mem_append_left _ hj
      · exact List.mem_append_right _ (List.mem_singleton.1 hj ▸ hm)
    · exact List.mem_append_right _ (List.erase_subset hj)

/-! ## A level renamed

`σ` renames a level's labels, telling apart those in `D`. -/

/-- A path condition with its other end renamed. -/
abbrev relabelPC (σ : Name → Name) (pc : PathCondition) : PathCondition := { pc with labelRight := σ pc.labelRight }

/-- An edge with both ends renamed. -/
abbrev relabelEdge (σ : Name → Name) (e : Edge) : Edge := (σ e.1, relabelPC σ e.2)

/-- The labels a condition declares or names, at every depth. -/
abbrev condLabels (c : Condition) : List Name := declaredInCondition c ++ usedInCondition c


theorem usedInConditions_flatMap : ∀ cs : List Condition, usedInConditions cs = cs.flatMap usedInCondition
  | [] => rfl
  | _ :: cs => by simp [usedInConditions, usedInConditions_flatMap cs]

/-- A level's labels hold its matches' names and their conditions' labels. -/
theorem labelsOf_of_mem {m : Match} : ∀ {ms : List Match}, m ∈ ms →
    m.unknown.name ∈ labelsOf ms ∧ ∀ c ∈ m.conditions, ∀ x ∈ condLabels c, x ∈ labelsOf ms
  | .mk u cs :: rest, hm => by
    simp only [labelsOf, declaredInMatches, usedInMatches, declaredInConditions_flatMap, usedInConditions_flatMap,
      List.mem_append, List.mem_cons, List.mem_flatMap] at hm ⊢
    rcases hm with rfl | hm
    · exact ⟨.inl (.inl (.inl rfl)), fun c hc x hx => hx.elim
        (fun h => .inl (.inl (.inr ⟨c, hc, h⟩))) fun h => .inr (.inl ⟨c, hc, h⟩)⟩
    · obtain ⟨h1, h2⟩ := labelsOf_of_mem hm
      simp only [labelsOf, List.mem_append] at h1 h2
      exact ⟨h1.elim (fun h => .inl (.inr h)) (fun h => .inr (.inr h)),
        fun c hc x hx => (h2 c hc x hx).elim (fun h => .inl (.inr h)) (fun h => .inr (.inr h))⟩

theorem edge_labels {ms : List Match} {e : Edge} (he : e ∈ unitEdges ms) : e.1 ∈ labelsOf ms ∧ e.2.labelRight ∈ labelsOf ms := by
  obtain ⟨a, pc⟩ := e
  obtain ⟨m, hm, rfl, hc⟩ := mem_unitEdges.1 he
  exact ⟨(labelsOf_of_mem hm).1, (labelsOf_of_mem hm).2 _ hc _ (by simp [usedInCondition, declaredInCondition])⟩

theorem existential_labels {ms : List Match} {c : Condition} (hc : c ∈ existentials ms) :
    ∀ x ∈ condLabels c, x ∈ labelsOf ms := by
  obtain ⟨m, hm, hcm, -⟩ := mem_existentials.1 hc
  exact (labelsOf_of_mem hm).2 c hcm

theorem find?_congr_mem {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a (List.mem_cons_self ..), find?_congr_mem fun b hb => h b (List.mem_cons_of_mem _ hb)]

section Relabel

variable {σ : Name → Name} {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, σ a = σ b → a = b)
include hinj

theorem beq_relabel {x y : Name} (hx : x ∈ D) (hy : y ∈ D) : (σ x == σ y) = (x == y) := by
  by_cases e : x = y
  · subst e; simp
  · rw [beq_false_of_ne e, beq_false_of_ne fun h => e (hinj _ hx _ hy h)]

theorem mem_map_relabel {l : List Name} {x : Name} (hl : ∀ y ∈ l, y ∈ D) (hx : x ∈ D) : σ x ∈ l.map σ ↔ x ∈ l :=
  ⟨fun h => by obtain ⟨y, hy, e⟩ := List.mem_map.1 h; exact hinj _ (hl y hy) _ hx e ▸ hy, List.mem_map_of_mem⟩

theorem contains_relabel {l : List Name} {x : Name} (hl : ∀ y ∈ l, y ∈ D) (hx : x ∈ D) :
    (l.map σ).contains (σ x) = l.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact mem_map_relabel hinj hl hx

omit hinj in
theorem pathsOf_relabel (cs : List Condition) : pathsOf (cs.map (relabelCondition σ)) = (pathsOf cs).map (relabelPC σ) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp_all [pathsOf, relabelCondition]

omit hinj in
theorem unitEdges_relabel (ms : List Match) : unitEdges (ms.map (relabelMatch σ)) = (unitEdges ms).map (relabelEdge σ) := by
  simp only [unitEdges_eq, List.flatMap_map, List.map_flatMap, relabelMatch_conditions, pathsOf_relabel, List.map_map]
  refine flatMap_congr fun m _ => ?_
  cases m; rfl

omit hinj in
theorem existentials_relabel (ms : List Match) :
    existentials (ms.map (relabelMatch σ)) = (existentials ms).map (relabelCondition σ) := by
  simp only [existentials, List.flatMap_map, List.map_flatMap, relabelMatch_conditions, List.filter_map]
  refine flatMap_congr fun m _ => ?_
  congr 1
  exact List.filter_congr fun c _ => by simp [isPath_relabel]

omit hinj in
theorem names_relabel (ms : List Match) : names (ms.map (relabelMatch σ)) = (names ms).map σ := by
  simp only [names, List.map_map]; congr 1; funext m; cases m; rfl

/-- A condition's free labels, renamed. -/
theorem freeLabels_relabel {c : Condition} (hc : ∀ x ∈ condLabels c, x ∈ D) :
    (relabelCondition σ c).freeLabels = c.freeLabels.map σ := by
  cases c with
  | path pc => rfl
  | existential e ns =>
    have hn := names_relabel (σ := σ) ns
    simp only [names] at hn
    simp only [relabelCondition, Condition.freeLabels, relabelMatches_eq, hn]
    exact freeInMatches_relabel hinj _ ns fun x hx => (List.mem_append.1 hx).elim
      (fun h => hc x (List.mem_append_left _ (by
        rw [declaredInCondition, declaredInMatches_eq]; exact (names_sublist ns).subset h))) (hc x)

omit hinj in
theorem freeLabels_sub {c : Condition} : ∀ x ∈ c.freeLabels, x ∈ condLabels c := by
  cases c with
  | path pc => simp [Condition.freeLabels, usedInCondition]
  | existential e ns => exact fun x hx => List.mem_append_right _ (freeInMatches_used hx)

/-! ### The cheapest joins, renamed -/

omit hinj in
theorem pathsAt_ends {es : List Edge} {x : Name} {pc : PathCondition} (h : pc ∈ pathsAt es x) :
    ∃ e ∈ es, pc.labelRight = e.2.labelRight ∨ pc.labelRight = e.1 := by
  simp only [pathsAt, List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with ⟨e, ⟨he, -⟩, rfl⟩ | ⟨⟨a, pc'⟩, ⟨he, -⟩, rfl⟩
  · exact ⟨e, he, .inl rfl⟩
  · exact ⟨_, he, .inr rfl⟩

theorem pathsAt_relabel {es : List Edge} (hes : ∀ e ∈ es, e.1 ∈ D ∧ e.2.labelRight ∈ D) {x : Name} (hx : x ∈ D) :
    pathsAt (es.map (relabelEdge σ)) (σ x) = (pathsAt es x).map (relabelPC σ) := by
  simp only [pathsAt, List.filter_map, List.map_map, List.map_append]
  congr 1
  · rw [List.filter_congr (p := (fun e : Edge => e.1 == σ x) ∘ relabelEdge σ) (q := fun e => e.1 == x)
      fun e he => beq_relabel hinj (hes e he).1 hx]; rfl
  · rw [List.filter_congr (p := (fun e : Edge => e.2.labelRight == σ x) ∘ relabelEdge σ) (q := fun e => e.2.labelRight == x)
      fun e he => beq_relabel hinj (hes e he).2 hx]
    exact List.map_congr_left fun ⟨_, _⟩ _ => rfl

theorem costIter_relabel {ctx U : List Name} {es : List Edge} (hc : ∀ y ∈ ctx ++ U, y ∈ D)
    (hes : ∀ e ∈ es, e.1 ∈ D ∧ e.2.labelRight ∈ D) :
    ∀ k, ∀ x ∈ D, costIter (ctx.map σ) (U.map σ) (es.map (relabelEdge σ)) k (σ x) = costIter ctx U es k x
  | 0, x, hx => by
    simp only [costIter, ← List.map_append, mem_map_relabel hinj hc hx,
      contains_relabel hinj (fun y hy => hc y (List.mem_append_left _ hy)) hx]
  | k + 1, x, hx => by
    simp only [costIter, ← List.map_append, mem_map_relabel hinj hc hx]
    split
    · rw [relaxCost_eq, relaxCost_eq, pathsAt_relabel hinj hes hx, List.map_map, costIter_relabel hc hes k x hx]
      congr 1
      refine List.map_congr_left fun pc hpc => ?_
      obtain ⟨e, he, h | h⟩ := pathsAt_ends hpc
      all_goals
        simp only [Function.comp, stepCost]
        rw [costIter_relabel hc hes k _ (h ▸ (by first | exact (hes e he).2 | exact (hes e he).1))]
    · rfl

/-! ### A level's keys, renamed -/

omit hinj in
/-- What a level renamed reads: its context, its matches' names, the ends of
its path conditions and its existential conditions' labels are all in `D`. -/
theorem level_dom {ctx : List Name} {ms : List Match} (hD : ∀ x ∈ ctx ++ labelsOf ms, x ∈ D) :
    (∀ y ∈ ctx, y ∈ D) ∧ (∀ m ∈ ms, m.unknown.name ∈ D) ∧ (∀ e ∈ unitEdges ms, e.1 ∈ D ∧ e.2.labelRight ∈ D) ∧
      ∀ c ∈ existentials ms, ∀ y ∈ condLabels c, y ∈ D :=
  have hl : ∀ y ∈ labelsOf ms, y ∈ D := fun y hy => hD y (List.mem_append_right _ hy)
  ⟨fun y hy => hD y (List.mem_append_left _ hy), fun _ hm => hl _ (labelsOf_of_mem hm).1,
    fun _ he => ⟨hl _ (edge_labels he).1, hl _ (edge_labels he).2⟩, fun _ hc y hy => hl y (existential_labels hc y hy)⟩

theorem joins_relabel {es : List Edge} (hes : ∀ e ∈ es, e.1 ∈ D ∧ e.2.labelRight ∈ D) {x y : Name} (hx : x ∈ D)
    (hy : y ∈ D) : joins (es.map (relabelEdge σ)) (σ x) (σ y) = joins es x y := by
  simp only [joins, List.any_map]
  exact any_congr_mem fun ⟨a, pc⟩ he => by
    simp only [Function.comp, beq_relabel hinj (hes _ he).1 hx, beq_relabel hinj (hes _ he).2 hy,
      beq_relabel hinj (hes _ he).1 hy, beq_relabel hinj (hes _ he).2 hx]

theorem naming_relabel {cs : List Condition} (hcs : ∀ c ∈ cs, ∀ y ∈ condLabels c, y ∈ D) {x : Name} (hx : x ∈ D)
    (e : Bool) : naming (cs.map (relabelCondition σ)) e (σ x) = naming cs e x := by
  simp only [naming, List.countP_map]
  refine List.countP_congr fun c hc => ?_
  cases c with
  | path => simp [relabelCondition]
  | existential e' ns =>
    have h := freeLabels_relabel hinj (hcs _ hc)
    simp only [relabelCondition] at h
    simp only [Function.comp, relabelCondition, h, contains_relabel hinj (fun y hy => hcs _ hc y (freeLabels_sub y hy)) hx]

theorem typeIn_relabel {ms : List Match} (hn : ∀ m ∈ ms, m.unknown.name ∈ D) {x : Name} (hx : x ∈ D) :
    typeIn (ms.map (relabelMatch σ)) (σ x) = typeIn ms x := by
  simp only [typeIn, List.find?_map, Option.map_map]
  rw [find?_congr_mem (p := (fun m : Match => m.unknown.name == σ x) ∘ relabelMatch σ) (q := (·.unknown.name == x))
      fun m hm => by cases m; exact beq_relabel hinj (hn _ hm) hx,
    show ((fun m : Match => m.unknown.type) ∘ relabelMatch σ) = (·.unknown.type) from funext fun m => by cases m; rfl]

theorem endKey_relabel {ctx : List Name} {ms : List Match} (hc : ∀ y ∈ ctx, y ∈ D) (hn : ∀ m ∈ ms, m.unknown.name ∈ D)
    {x : Name} (hx : x ∈ D) : endKey (ctx.map σ) (ms.map (relabelMatch σ)) (σ x) = endKey ctx ms x := by
  have h := typeIn_relabel hinj hn hx
  simp only [typeIn] at h
  simp only [endKey, indexIn_map hinj hx hc, h]

theorem edgeKeys_relabel {ctx : List Name} {ms : List Match} (hD : ∀ x ∈ ctx ++ labelsOf ms, x ∈ D) {x : Name}
    (hx : x ∈ D) : edgeKeys (ctx.map σ) (ms.map (relabelMatch σ)) (σ x) = edgeKeys ctx ms x := by
  obtain ⟨hc, hn, hes, -⟩ := level_dom hD
  simp only [edgeKeys, unitEdges_relabel, List.flatMap_map]
  refine flatMap_congr fun ⟨a, pc⟩ he => ?_
  simp only [beq_relabel hinj (hes _ he).1 hx, beq_relabel hinj (hes _ he).2 hx,
    endKey_relabel hinj hc hn (hes _ he).1, endKey_relabel hinj hc hn (hes _ he).2]

theorem structKey_relabel {ctx : List Name} {ms : List Match} (hD : ∀ x ∈ ctx ++ labelsOf ms, x ∈ D) {m : Match}
    (hm : m.unknown.name ∈ D) : structKey (ctx.map σ) (ms.map (relabelMatch σ)) (relabelMatch σ m) = structKey ctx ms m := by
  cases m with
  | mk u cs =>
    simp only [Match.unknown] at hm
    simp only [structKey, relabelMatch, Match.unknown, edgeKeys_relabel hinj hD hm]

theorem unitKey_relabel {rank rank' : Name → Nat} {ctx : List Name} {ms : List Match} {d d' : Name → Option Cost}
    (hD : ∀ x ∈ ctx ++ labelsOf ms, x ∈ D) {m : Match} (hm : m.unknown.name ∈ D)
    (hr : rank' (σ m.unknown.name) = rank m.unknown.name) (hd : d' (σ m.unknown.name) = d m.unknown.name) :
    unitKey rank' (ctx.map σ) (ms.map (relabelMatch σ)) d' (relabelMatch σ m) = unitKey rank ctx ms d m := by
  have hcs := (level_dom hD).2.2.2
  have hk := structKey_relabel hinj hD hm
  cases m with
  | mk u cs =>
    simp only [Match.unknown] at hm hr hd hk
    simp only [unitKey, relabelMatch, Match.unknown, existentials_relabel, List.length_map, hr, hd,
      naming_relabel hinj hcs hm] at hk ⊢
    rw [← hk]

/-- **A level's order reads no name**: a level renamed, in its context
renamed, under a labelling that ranks each label as the first ranks its
original, has the same order. -/
theorem levelOrder_relabel {rank rank' : Name → Nat} {ctx : List Name} {ms : List Match}
    (hD : ∀ x ∈ ctx ++ labelsOf ms, x ∈ D) (hr : ∀ m ∈ ms, rank' (σ m.unknown.name) = rank m.unknown.name) :
    levelOrder rank' (ctx.map σ) (ms.map (relabelMatch σ)) = levelOrder rank ctx ms := by
  obtain ⟨hc, hn, hes, -⟩ := level_dom hD
  have hU : (ms.map (relabelMatch σ)).map (·.unknown.name) = (ms.map (·.unknown.name)).map σ := names_relabel ms
  have hcU : ∀ y ∈ ctx ++ ms.map (·.unknown.name), y ∈ D := fun y hy => (List.mem_append.1 hy).elim (hc y)
    fun h => by obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h; exact hn m hm
  have hd : ∀ x ∈ D, costOf (ctx.map σ ++ (ms.map (·.unknown.name)).map σ)
      (dists (ctx.map σ) ((ms.map (·.unknown.name)).map σ) ((unitEdges ms).map (relabelEdge σ))) (σ x) =
      costOf (ctx ++ ms.map (·.unknown.name)) (dists ctx (ms.map (·.unknown.name)) (unitEdges ms)) x := fun x hx => by
    rw [costOf_dists, costOf_dists, List.length_map]; exact costIter_relabel hinj hcU hes _ x hx
  have hname : ∀ i ∈ List.range ms.length, ((ms.map (·.unknown.name)).map σ).getD i "" =
      σ ((ms.map (·.unknown.name)).getD i "") := fun i hi => by
    have hi := List.mem_range.1 hi
    simp [List.getD_eq_getElem?_getD, hi]
  have hmem : ∀ i ∈ List.range ms.length, (ms.map (·.unknown.name)).getD i "" ∈ D := fun i hi => by
    have hi := List.mem_range.1 hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    exact hn _ (List.getElem_mem hi)
  unfold levelOrder
  simp only [List.length_map, hU, unitEdges_relabel]
  refine greedy_ext _ _ _ (fun i hi j hj => ?_) (fun i hi => ?_) (fun i hi => ?_)
  · rw [List.nil_append] at hj
    rw [hname i hi, hname j hj, joins_relabel hinj hes (hmem i hi) (hmem j hj)]
  · rw [hname i hi, List.any_map]
    exact any_congr_mem fun ⟨a, pc⟩ he => by
      simp only [Function.comp, beq_relabel hinj (hes _ he).1 (hmem i hi),
        contains_relabel hinj hc (hes _ he).2]
  · have hi' := List.mem_range.1 hi
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some]
    exact unitKey_relabel hinj hD (hn _ (List.getElem_mem hi')) (hr _ (List.getElem_mem hi'))
      (hd _ (hn _ (List.getElem_mem hi')))

/-! ### Where the conditions go, renamed -/

theorem homed_relabel {L : List Match} (hn : ∀ m ∈ L, m.unknown.name ∈ D)
    (hes : ∀ e ∈ unitEdges L, e.1 ∈ D ∧ e.2.labelRight ∈ D) (i : Nat) :
    homed (L.map (relabelMatch σ)) i = (homed L i).map (relabelPC σ) := by
  have hU : ∀ y ∈ L.map (·.unknown.name), y ∈ D := fun y hy => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy; exact hn m hm
  have hu : (L.map (relabelMatch σ)).map (·.unknown.name) = (L.map (·.unknown.name)).map σ := names_relabel L
  simp only [homed, hu, unitEdges_relabel, filterMap_eq_flatMap, List.flatMap_map, List.map_flatMap]
  refine flatMap_congr fun ⟨a, pc⟩ he => ?_
  simp only [indexIn_map hinj (hes _ he).1 hU, indexIn_map hinj (hes _ he).2 hU]
  split <;> (try split) <;> (try split) <;> rfl

theorem pathSortKey_relabel {C : List Name} (hC : ∀ y ∈ C, y ∈ D) {pc : PathCondition} (h : pc.labelRight ∈ D) :
    pathSortKey (C.map σ) (relabelPC σ pc) = pathSortKey C pc := by
  simp only [pathSortKey, indexIn_map hinj h hC, List.length_map]

theorem hostOf_relabel {c : Condition} (hc : ∀ y ∈ condLabels c, y ∈ D) :
    ∀ {L : List Match}, (∀ m ∈ L, m.unknown.name ∈ D) → hostOf (L.map (relabelMatch σ)) (relabelCondition σ c) = hostOf L c
  | [], _ => rfl
  | m :: L, hn => by
    have ih := hostOf_relabel hc (L := L) fun m hm => hn m (List.mem_cons_of_mem _ hm)
    have hany : (L.map (relabelMatch σ)).any (fun x => (relabelCondition σ c).freeLabels.contains x.unknown.name) =
        L.any fun x => c.freeLabels.contains x.unknown.name := by
      rw [List.any_map]
      exact any_congr_mem fun m' hm' => by
        cases m'
        simp only [Function.comp, relabelMatch, freeLabels_relabel hinj hc]
        exact contains_relabel hinj (fun y hy => hc y (freeLabels_sub y hy)) (hn _ (List.mem_cons_of_mem _ hm'))
    simp only [List.map_cons, hostOf, hany, ih]

theorem condSortKey_relabel {rank rank' : Name → Nat} {C : List Name} (hC : ∀ y ∈ C, y ∈ D) {c : Condition}
    (hc : ∀ y ∈ condLabels c, y ∈ D)
    (hr : ∀ e ns, c = .existential e ns → ∀ n ∈ ns, rank' (σ n.unknown.name) = rank n.unknown.name) :
    condSortKey rank' (C.map σ) (relabelCondition σ c) = condSortKey rank C c := by
  cases c with
  | path => rfl
  | existential e ns =>
    have hD : ∀ x ∈ C ++ labelsOf ns, x ∈ D := fun x hx => (List.mem_append.1 hx).elim (hC x) (hc x)
    have hnD := (level_dom hD).2.1
    simp only [relabelCondition, condSortKey, relabelMatches_eq, List.map_map]
    congr 2
    · congr 1
      exact List.map_congr_left fun n hn => structKey_relabel hinj hD (hnD n hn)
    · cases ns with
      | nil => rfl
      | cons n _ =>
        simp only [List.map_cons, List.head?_cons, Option.map_some, Option.getD_some]
        have := hr e _ rfl n (List.mem_cons_self ..)
        cases n; exact this

/-- **Placing the conditions reads no name.** -/
theorem arrange_relabel {rank rank' : Name → Nat} {C : List Name} {L : List Match} (hC : ∀ y ∈ C, y ∈ D)
    (hn : ∀ m ∈ L, m.unknown.name ∈ D) (hes : ∀ e ∈ unitEdges L, e.1 ∈ D ∧ e.2.labelRight ∈ D)
    (hcs : ∀ c ∈ existentials L, ∀ y ∈ condLabels c, y ∈ D)
    (hr : ∀ c ∈ existentials L, ∀ e ns, c = .existential e ns → ∀ n ∈ ns, rank' (σ n.unknown.name) = rank n.unknown.name) :
    arrange rank' (C.map σ) (L.map (relabelMatch σ)) = (arrange rank C L).map (relabelMatch σ) := by
  simp only [arrange, existentials_relabel, List.zipIdx_map, List.map_map]
  refine List.map_congr_left fun ⟨m, i⟩ _ => ?_
  have hpaths : ((homed L i).mergeSort fun a b => pathSortKey C a ≤ pathSortKey C b).map (relabelPC σ) =
      ((homed L i).map (relabelPC σ)).mergeSort fun a b => pathSortKey (C.map σ) a ≤ pathSortKey (C.map σ) b := by
    have hend : ∀ a ∈ homed L i, a.labelRight ∈ D := fun a ha => by
      obtain ⟨⟨x, pc⟩, he, h⟩ := List.mem_filterMap.1 ha
      simp only at h
      split at h
      · split at h
        · split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; exact h ▸ (hes _ he).1
        · split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; exact h ▸ (hes _ he).2
      · split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; exact h ▸ (hes _ he).2
      · simp at h
    refine List.map_mergeSort fun a ha b hb => ?_
    rw [pathSortKey_relabel hinj hC (hend a ha), pathSortKey_relabel hinj hC (hend b hb)]
  have hconds : ((existentials L).filter (hostOf L · == i)).map (relabelCondition σ) =
      ((existentials L).map (relabelCondition σ)).filter (hostOf (L.map (relabelMatch σ)) · == i) := by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun c hc => by simp only [Function.comp, hostOf_relabel hinj (hcs c hc) hn]
  have hsort : (((existentials L).filter (hostOf L · == i)).mergeSort fun a b =>
      condSortKey rank C a ≤ condSortKey rank C b).map (relabelCondition σ) =
      (((existentials L).filter (hostOf L · == i)).map (relabelCondition σ)).mergeSort fun a b =>
        condSortKey rank' (C.map σ) a ≤ condSortKey rank' (C.map σ) b :=
    List.map_mergeSort fun a ha b hb => by
      have ha := (List.mem_filter.1 ha).1
      have hb := (List.mem_filter.1 hb).1
      rw [condSortKey_relabel hinj hC (hcs a ha) (hr a ha), condSortKey_relabel hinj hC (hcs b hb) (hr b hb)]
  cases m
  simp only [Function.comp, Prod.map, id, relabelMatch, Match.unknown, relabelConditions_eq, List.map_append,
    homed_relabel hinj hn hes]
  rw [← hpaths, ← hconds, ← hsort, List.map_map, List.map_map]
  rfl

theorem orderedNames_relabel {rank rank' : Name → Nat} {ctx : List Name} {ms : List Match}
    (hD : ∀ x ∈ ctx ++ labelsOf ms, x ∈ D) (hr : ∀ m ∈ ms, rank' (σ m.unknown.name) = rank m.unknown.name) :
    orderedNames rank' (ctx.map σ) (ms.map (relabelMatch σ)) = (orderedNames rank ctx ms).map σ := by
  rw [orderedNames, orderedNames, levelOrder_relabel hinj hD hr, ← map_permuteBy, List.map_map, List.map_map]
  exact List.map_congr_left fun m _ => by cases m; rfl

end Relabel

theorem relabelMatches_fix {f : Name → Name} {ms : List Match} (h : ∀ x ∈ labelsOf ms, f x = x) :
    ms.map (relabelMatch f) = ms := by
  rw [← relabelMatches_eq]
  calc relabelMatches f ms = relabelMatches f (relabelMatches id ms) := by rw [relabelMatches_id]
    _ = relabelMatches id ms := relabelMatches_relabel ms fun x hx => h x hx
    _ = ms := relabelMatches_id ms

/-- **A level in canonical order reads no name**, at every depth: renamed,
in its context renamed, under a labelling that ranks each label as the first
ranks its original, it is the level in canonical order renamed. The labels
of an inner level in canonical order are its own and its context's, by the
same induction: renamed by a renaming that fixes exactly those, it is itself. -/
theorem canonLevel_relabel_lt : ∀ (n : Nat) {σ : Name → Name} {D : List Name} {rank rank' : Name → Nat}
    {ctx : List Name} {ms : List Match}, sizeOf ms < n → (∀ a ∈ D, ∀ b ∈ D, σ a = σ b → a = b) →
    (∀ x ∈ ctx ++ labelsOf ms, x ∈ D) → (∀ x ∈ declaredMatches ms, rank' (σ x) = rank x) →
    canonLevel rank' (ctx.map σ) (ms.map (relabelMatch σ)) = (canonLevel rank ctx ms).map (relabelMatch σ)
  | 0, _, _, _, _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, σ, D, rank, rank', ctx, ms, hsz, hinj, hD, hr => by
    obtain ⟨hc, hn, hes, hcs⟩ := level_dom hD
    have hrn : ∀ m ∈ ms, rank' (σ m.unknown.name) = rank m.unknown.name := fun m hm =>
      hr _ ((names_sublist ms).subset (List.mem_map_of_mem hm))
    have hsize : ∀ {e ns}, Condition.existential e ns ∈ existentials ms → sizeOf ns < n := fun h =>
      Nat.lt_of_lt_of_le (sizeOf_existential h) (Nat.le_of_lt_succ hsz)
    have hlabels : ∀ {e ns} (C : List Name), Condition.existential e ns ∈ existentials ms →
        ∀ x ∈ labelsOf (canonLevel rank C ns), x ∈ C ++ labelsOf ns := by
      intro e ns C hcn
      refine mem_of_fixed fun φ hφ => ?_
      have h := canonLevel_relabel_lt n (σ := φ) (D := C ++ labelsOf ns) (rank' := rank) (hsize hcn)
        (fun a ha b hb e => by rwa [hφ a ha, hφ b hb] at e) (fun _ h => h) fun y hy => by
          rw [hφ y (List.mem_append_right _ (List.mem_append_left _ (by rwa [declaredInMatches_eq])))]
      rw [List.map_congr_left (fun y hy => hφ y (List.mem_append_left _ hy)), List.map_id',
        relabelMatches_fix fun y hy => hφ y (List.mem_append_right _ hy)] at h
      rw [← labelsOf_relabel, ← h]
    have hCD : ∀ y ∈ ctx ++ orderedNames rank ctx ms, y ∈ D := fun y hy => (List.mem_append.1 hy).elim (hc y) fun hy => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ((orderedNames_perm rank ctx ms).subset hy); exact hn m hm
    have hinner : ∀ {e ns}, Condition.existential e ns ∈ existentials ms →
        canonLevel rank' ((ctx ++ orderedNames rank ctx ms).map σ) (ns.map (relabelMatch σ)) =
          (canonLevel rank (ctx ++ orderedNames rank ctx ms) ns).map (relabelMatch σ) := fun hcn =>
      canonLevel_relabel_lt n (hsize hcn) hinj (fun x hx => (List.mem_append.1 hx).elim (hCD x) (hcs _ hcn x))
        fun x hx => hr x (declared_of_existential hcn (declared_existential ▸ hx))
    unfold canonLevel levelStep
    rw [orderedNames_relabel hinj hD hrn, ← List.map_append, levelOrder_relabel hinj hD hrn, canonIn_eq, canonIn_eq]
    generalize hC : ctx ++ orderedNames rank ctx ms = C at hCD hinner hlabels ⊢
    have hmc : mapConds (canonCond rank' (C.map σ)) (ms.map (relabelMatch σ)) =
        (mapConds (canonCond rank C) ms).map (relabelMatch σ) := by
      simp only [mapConds, List.map_map]
      refine List.map_congr_left fun m hm => ?_
      cases m with
      | mk u cs =>
      simp only [Function.comp, relabelMatch, Match.unknown, Match.conditions, relabelConditions_eq, List.map_map]
      congr 1
      refine List.map_congr_left fun c hc => ?_
      cases c with
      | path => rfl
      | existential e ns =>
        simp only [Function.comp, relabelCondition, canonCond, relabelMatches_eq]
        rw [hinner (mem_existentials.2 ⟨_, hm, hc, rfl⟩)]
    rw [hmc, ← map_permuteBy]
    have hL := permuteBy_perm (L := mapConds (canonCond rank C) ms) (by simpa using levelOrder_perm rank ctx ms)
    have hE : ∀ c ∈ existentials (permuteBy (levelOrder rank ctx ms) (mapConds (canonCond rank C) ms)),
        ∃ e ns, Condition.existential e ns ∈ existentials ms ∧ c = .existential e (canonLevel rank C ns) := fun c hc => by
      rw [(existentials_perm hL).mem_iff, existentials_mapConds (keeps_canonCond rank C)] at hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
      cases c0 with
      | path => exact absurd (existentials_isPath _ hc0) (by simp [Condition.isPath])
      | existential e ns => exact ⟨e, ns, hc0, rfl⟩
    refine arrange_relabel hinj hCD (fun m hm => ?_) (fun e he => ?_) (fun c hc => ?_) (fun c hc => ?_)
    · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.1 (hL.subset hm)
      exact hn m0 hm0
    · rw [(unitEdges_perm hL).mem_iff, unitEdges_mapConds (keeps_canonCond rank C)] at he
      exact hes e he
    · obtain ⟨e, ns, hcn, rfl⟩ := hE c hc
      exact fun y hy => (List.mem_append.1 (hlabels C hcn y hy)).elim (hCD y) (hcs _ hcn y)
    · obtain ⟨e, ns, hcn, rfl⟩ := hE c hc
      rintro e' ns' heq m hm
      obtain ⟨-, rfl⟩ := Condition.existential.inj heq
      have : m.unknown.name ∈ names (canonLevel rank C ns) := List.mem_map_of_mem hm
      rw [names_canonLevel] at this
      exact hr _ (declared_of_existential hcn (declared_existential ▸
        (names_sublist ns).subset ((orderedNames_perm rank C ns).subset this)))

theorem canonLevel_relabel {σ : Name → Name} {D : List Name} {rank rank' : Name → Nat} {ctx : List Name}
    {ms : List Match} (hinj : ∀ a ∈ D, ∀ b ∈ D, σ a = σ b → a = b) (hD : ∀ x ∈ ctx ++ labelsOf ms, x ∈ D)
    (hr : ∀ x ∈ declaredMatches ms, rank' (σ x) = rank x) :
    canonLevel rank' (ctx.map σ) (ms.map (relabelMatch σ)) = (canonLevel rank ctx ms).map (relabelMatch σ) :=
  canonLevel_relabel_lt _ (Nat.lt_succ_self _) hinj hD hr

/-! ## Child specifications -/

mutual
  /-- **Each child specification in canonical order reads no name.** -/
  theorem canonProjection_relabel {σ : Name → Name} {D : List Name} {rank rank' : Name → Nat}
      (hinj : ∀ a ∈ D, ∀ b ∈ D, σ a = σ b → a = b) (hr : ∀ x ∈ D, rank' (σ x) = rank x) : ∀ (ctx : List Name) (p : Projection), (∀ x ∈ ctx ++ p.allLabels, x ∈ D) →
      canonProjection rank' (ctx.map σ) (relabelProjection σ p) = relabelProjection σ (canonProjection rank ctx p)
    | _, .fact _, _ => rfl
    | ctx, .composite cs, hD => by
      simp only [canonProjection, relabelProjection, Projection.allLabels] at hD ⊢
      rw [canonComponents_relabel hinj hr ctx cs hD]

  theorem canonComponents_relabel {σ : Name → Name} {D : List Name} {rank rank' : Name → Nat}
      (hinj : ∀ a ∈ D, ∀ b ∈ D, σ a = σ b → a = b) (hr : ∀ x ∈ D, rank' (σ x) = rank x) : ∀ (ctx : List Name) (cs : List Component), (∀ x ∈ ctx ++ Component.allLabelsList cs, x ∈ D) →
      canonComponents rank' (ctx.map σ) (relabelComponents σ cs) = relabelComponents σ (canonComponents rank ctx cs)
    | _, [], _ => rfl
    | ctx, .specification n ms p :: cs, hD => by
      simp only [Component.allLabelsList, Component.allLabels, List.mem_append] at hD
      have hms : ∀ x ∈ ctx ++ labelsOf ms, x ∈ D := fun x hx => by
        simp only [labelsOf, List.mem_append] at hx
        rcases hx with h | h | h
        · exact hD x (.inl h)
        · exact hD x (.inr (.inl (.inl (.inl h))))
        · exact hD x (.inr (.inl (.inl (.inr h))))
      have hrn : ∀ m ∈ ms, rank' (σ m.unknown.name) = rank m.unknown.name := fun m hm =>
        hr _ ((level_dom hms).2.1 m hm)
      have hon : ∀ x ∈ ctx ++ orderedNames rank ctx ms ++ p.allLabels, x ∈ D := fun x hx => by
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact hD x (.inl hx)
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ((orderedNames_perm rank ctx ms).subset hx)
          exact (level_dom hms).2.1 m hm
        · exact hD x (.inr (.inl (.inr hx)))
      simp only [relabelComponents, canonComponents, relabelMatches_eq]
      rw [canonLevel_relabel hinj hms fun x hx => hr x (hms x (List.mem_append_right _ (by
          rw [labelsOf, declaredInMatches_eq]; exact List.mem_append_left _ hx))),
        orderedNames_relabel hinj hms hrn, ← List.map_append, canonProjection_relabel hinj hr _ p hon,
        canonComponents_relabel hinj hr ctx cs fun x hx => (List.mem_append.1 hx).elim (fun h => hD x (.inl h))
          fun h => hD x (.inr (.inr h))]
    | ctx, .fact n l :: cs, hD | ctx, .field n l _ :: cs, hD | ctx, .hash n l :: cs, hD => by
      simp only [Component.allLabelsList, List.mem_append] at hD
      simp only [relabelComponents, canonComponents,
        canonComponents_relabel hinj hr ctx cs fun x hx => (List.mem_append.1 hx).elim (fun h => hD x (.inl h))
          fun h => hD x (.inr (.inr h))]
end


/-! ## The spread, renamed -/

section Spread

variable {σ : Name → Name} {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, σ a = σ b → a = b)
include hinj

theorem spreadStep_relabel {L : List Match} (hD : ∀ x ∈ labelsOf L, x ∈ D) :
    spreadStep (L.map (relabelMatch σ)) = (spreadStep L).map (relabelMatch σ) := by
  obtain ⟨-, hn, hes, hcs⟩ := level_dom (ctx := []) fun x hx => hD x (by simpa using hx)
  have hu := names_relabel (σ := σ) L
  simp only [names] at hu
  simp only [spreadStep, List.map_map, unitEdges_relabel, existentials_relabel, hu]
  refine List.map_congr_left fun m hm => ?_
  cases m with
  | mk u cs =>
  have hx := hn _ hm
  simp only [Function.comp, relabelMatch, Match.unknown, Match.conditions, relabelConditions_eq, List.map_append,
    List.filter_map, List.map_map] at hx ⊢
  congr 1
  congr 1
  · congr 1
    · exact congrArg _ (List.filter_congr fun c _ => by simp [isPath_relabel])
    · rw [List.filter_congr (p := (fun e : Edge => e.2.labelRight == σ u.name) ∘ relabelEdge σ)
        (q := fun e => e.2.labelRight == u.name) fun e he =>
          beq_relabel hinj (hes e he).2 hx]
      exact List.map_congr_left fun ⟨_, _⟩ _ => rfl
  · refine congrArg _ (List.filter_congr fun c hc => ?_)
    have hcD := hcs c hc
    have hfD : ∀ y ∈ c.freeLabels, y ∈ D := fun y hy => hcD y (freeLabels_sub y hy)
    simp only [Function.comp, freeLabels_relabel hinj hcD, contains_relabel hinj hfD hx, List.any_map]
    congr 2
    exact any_congr_mem fun m' hm' => contains_relabel hinj hfD (hn m' hm')

end Spread

/-- **What every renaming that tells a level's labels apart commutes with
names only the level's labels.** -/
theorem labels_of_natural {F : List Match → List Match} {ms : List Match}
    (h : ∀ φ : Name → Name, (∀ a ∈ labelsOf ms, ∀ b ∈ labelsOf ms, φ a = φ b → a = b) →
      F (ms.map (relabelMatch φ)) = (F ms).map (relabelMatch φ)) :
    ∀ x ∈ labelsOf (F ms), x ∈ labelsOf ms := mem_of_fixed fun φ hφ => by
  have e := h φ fun a ha b hb e => by rwa [hφ a ha, hφ b hb] at e
  rw [relabelMatches_fix hφ] at e
  rw [← labelsOf_relabel, ← e]

mutual
  theorem spreadIn_relabel {σ : Name → Name} {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, σ a = σ b → a = b) :
      ∀ (ms : List Match), (∀ x ∈ labelsOf ms, x ∈ D) → spreadIn (ms.map (relabelMatch σ)) = (spreadIn ms).map (relabelMatch σ)
    | [], _ => by simp [spreadIn]
    | .mk u cs :: rest, hD => by
      have hm := labelsOf_of_mem (List.mem_cons_self (a := Match.mk u cs) (l := rest))
      simp only [List.map_cons, relabelMatch, spreadIn, relabelConditions_eq]
      rw [spreadConds_relabel hinj cs fun c hc x hx => hD x (hm.2 c hc x hx),
        spreadIn_relabel hinj rest fun x hx => hD x (by
          simp only [labelsOf, declaredInMatches, usedInMatches, List.mem_append] at hx ⊢
          rcases hx with h | h
          · exact .inl (.inr h)
          · exact .inr (.inr h))]
  theorem spreadConds_relabel {σ : Name → Name} {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, σ a = σ b → a = b) :
      ∀ (cs : List Condition), (∀ c ∈ cs, ∀ x ∈ condLabels c, x ∈ D) →
        spreadConds (cs.map (relabelCondition σ)) = (spreadConds cs).map (relabelCondition σ)
    | [], _ => by simp [spreadConds]
    | .path pc :: cs, hD => by
      simp only [List.map_cons, relabelCondition, spreadConds,
        spreadConds_relabel hinj cs fun c hc => hD c (List.mem_cons_of_mem _ hc)]
    | .existential e ns :: cs, hD => by
      have hns : ∀ x ∈ labelsOf ns, x ∈ D := hD _ (List.mem_cons_self ..)
      have hsub := labels_of_natural fun φ hφ => spreadIn_relabel hφ ns fun _ h => h
      simp only [List.map_cons, relabelCondition, spreadConds, relabelMatches_eq,
        spreadConds_relabel hinj cs fun c hc => hD c (List.mem_cons_of_mem _ hc), spreadIn_relabel hinj ns hns,
        spreadStep_relabel hinj fun x hx => hns x (hsub x hx)]
end

/-- **Spreading reads no name**, a level renamed: the spread renamed. -/
theorem spread_relabel {σ : Name → Name} {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, σ a = σ b → a = b)
    {ms : List Match} (hD : ∀ x ∈ labelsOf ms, x ∈ D) :
    spreadStep (spreadIn (ms.map (relabelMatch σ))) = (spreadStep (spreadIn ms)).map (relabelMatch σ) := by
  rw [spreadIn_relabel hinj ms hD]
  exact spreadStep_relabel hinj fun x hx =>
    hD x (labels_of_natural (fun φ hφ => spreadIn_relabel hφ ms fun _ h => h) x hx)

mutual
  theorem spreadProjection_relabel {σ : Name → Name} {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, σ a = σ b → a = b) :
      ∀ (p : Projection), (∀ x ∈ p.allLabels, x ∈ D) →
        spreadProjection (relabelProjection σ p) = relabelProjection σ (spreadProjection p)
    | .fact _, _ => rfl
    | .composite cs, hD => by
      simp only [spreadProjection, relabelProjection, spreadComponents_relabel hinj cs hD]
  theorem spreadComponents_relabel {σ : Name → Name} {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, σ a = σ b → a = b) :
      ∀ (cs : List Component), (∀ x ∈ Component.allLabelsList cs, x ∈ D) →
        spreadComponents (relabelComponents σ cs) = relabelComponents σ (spreadComponents cs)
    | [], _ => rfl
    | .specification n ms p :: cs, hD => by
      simp only [Component.allLabelsList, Component.allLabels, List.mem_append] at hD
      simp only [relabelComponents, spreadComponents, relabelMatches_eq,
        spread_relabel hinj (ms := ms) fun x hx => hD x (.inl (.inl (by simpa [labelsOf] using hx))),
        spreadProjection_relabel hinj p fun x hx => hD x (.inl (.inr hx)),
        spreadComponents_relabel hinj cs fun x hx => hD x (.inr hx)]
    | .fact n l :: cs, hD | .field n l _ :: cs, hD | .hash n l :: cs, hD => by
      simp only [Component.allLabelsList, List.mem_append] at hD
      simp only [relabelComponents, spreadComponents, spreadComponents_relabel hinj cs fun x hx => hD x (.inr hx)]
end

/-- **The spread of a specification renamed is its spread renamed**, by a
renaming that tells its labels apart. -/
theorem spreadSpec_relabel {σ : Name → Name} {s : Specification} (h : s.LegalRenaming σ) :
    spreadSpec (s.relabel σ) = (spreadSpec s).relabel σ := by
  have hm : ∀ x ∈ labelsOf s.matchList, x ∈ s.labelsIn ++ s.given.map (·.name) := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ hx)
  have hp : ∀ x ∈ s.projection.allLabels, x ∈ s.labelsIn ++ s.given.map (·.name) := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  simp only [spreadSpec, Specification.relabel, Specification.erase, relabelMatches_eq, spread_relabel h.inj hm,
    ← relabelProjection_erase, spreadProjection_relabel h.inj _ fun x hx => hp x (allLabels_erase _ x hx)]

/-! ## What the canonical order reads of the projection: its child specifications -/

theorem Specification.erase_idem (s : Specification) : s.erase.erase = s.erase := by
  simp only [Specification.erase, Projection.erase_erase]

theorem spreadSpec_of_erase (s : Specification) : spreadSpec s.erase = spreadSpec s := by
  simp only [spreadSpec, Specification.erase, Projection.erase_erase]

/-- `Specification.WritingOf` of two specifications already renamed apart:
spread, `s` renamed legally sorts as `t`. -/
abbrev SpreadWriting (s t : Specification) : Prop :=
  ∃ ρ, (spreadSpec s).LegalRenaming ρ ∧ ((spreadSpec s).relabel ρ).sorted = (spreadSpec t).sorted

/-- **A specification renamed legally, its fact, field and hash projections
aside, is a writing of it.** -/
theorem spreadWriting_relabel {s t : Specification} {σ : Name → Name} (h : s.erase.LegalRenaming σ)
    (he : s.erase.relabel σ = t.erase) : SpreadWriting s t := by
  rw [SpreadWriting, ← spreadSpec_of_erase s, ← spreadSpec_of_erase t, ← he]
  refine ⟨σ, ⟨h.1, fun x hx y hy => h.2 x (?_) y (?_)⟩, by rw [spreadSpec_relabel h]⟩
  all_goals
    refine mem_labels_of_natural (fun φ hφ hs => ?_) ‹_›
    rw [List.map_append, ← Specification.labelsIn_relabel, ← spreadSpec_relabel hφ, hs, List.map_map]
    exact congrArg _ (List.map_congr_left fun l hl => hφ.1 l hl)

mutual
  theorem canonProjection_erase (rank : Name → Nat) : ∀ (ctx : List Name) (p : Projection),
      canonProjection rank ctx p.erase = (canonProjection rank ctx p).erase
    | _, .fact _ => rfl
    | ctx, .composite cs => by
      simp only [Projection.erase, canonProjection, canonComponents_erase rank ctx cs]
  theorem canonComponents_erase (rank : Name → Nat) : ∀ (ctx : List Name) (cs : List Component),
      canonComponents rank ctx (Component.eraseList cs) = Component.eraseList (canonComponents rank ctx cs)
    | _, [] => rfl
    | ctx, .specification n ms p :: cs => by
      simp only [Component.eraseList, canonComponents, canonProjection_erase rank _ p, canonComponents_erase rank ctx cs]
    | ctx, .fact .. :: cs | ctx, .field .. :: cs | ctx, .hash .. :: cs => by
      simp only [Component.eraseList, canonComponents, canonComponents_erase rank ctx cs]
end

theorem Specification.canonOrder_erase (s : Specification) : s.erase.canonOrder = s.canonOrder.erase := by
  unfold Specification.canonOrder
  rw [spreadSpec_of_erase]
  simp only [Specification.erase, canonProjection_erase]

/-- Feeds, either cut, ignore fact, field and hash projections. -/
theorem buildFeedsBy_erase (dep : Bool) (s : Specification) : buildFeedsBy dep s.erase = buildFeedsBy dep s := by
  have h := funext (Projection.projectionFeeds_erase dep s.projection)
  simp only [buildFeedsBy, Specification.erase, h]; rfl

theorem buildFeeds_erase (s : Specification) : buildFeeds s.erase = buildFeeds s := buildFeedsBy_erase false s

theorem Projection.labels_erase : ∀ p : Projection, p.erase.labels = []
  | .fact _ => rfl
  | .composite cs => by
    rw [Projection.erase]
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      cases c <;> simp_all [Component.eraseList, Projection.labels, Component.labels]

theorem Projection.labels_erase_paths : ∀ (p : Projection), ∀ y ∈ p.erase.paths, y.2.labels = []
  | p, y, hy => by
    rcases mem_paths.1 hy with rfl | ⟨c, hc, z, hz, rfl⟩
    · exact Projection.labels_erase p
    · rw [Projection.children_erase] at hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
      exact Projection.labels_erase_paths c0.2 z hz
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc0

/-- Each descendant of `s` with its projections erased is one of `s`'s, its
given and matches unchanged and its projection naming no label. -/
theorem Specification.descendants_erase_shape (s : Specification) :
    ∀ d ∈ s.erase.descendants, ∃ d0 ∈ s.descendants, d.given = d0.given ∧ d.matchList = d0.matchList ∧
      d.projection.labels = [] := fun d hd => by
  obtain ⟨d0, hd0, e⟩ := List.mem_map.1 (s.descendants_erase ▸ List.mem_map_of_mem (f := fun d : Specification => (d.given, d.matchList)) hd)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd
  exact ⟨d0, hd0, (Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm, Projection.labels_erase_paths _ y hy⟩

/-- Erasing projections keeps every descendant well formed. -/
theorem Specification.wellFormed_erase {s : Specification} (hs : ∀ d ∈ s.descendants, WellFormed d) :
    ∀ d ∈ s.erase.descendants, WellFormed d := fun d hd' => by
  obtain ⟨d0, hd0, hg, hm, hl⟩ := s.descendants_erase_shape d hd'
  have w := hs d0 hd0
  exact ⟨hg ▸ w.givensOrdinary, hg ▸ hm ▸ w.inScope, hg ▸ hm ▸ w.wellNamed, fun x hx => by simp [hl] at hx⟩

theorem Specification.Apart.erase {s : Specification} (hs : s.Apart) : s.erase.Apart := by
  refine ⟨Specification.wellFormed_erase hs.1, fun d hd' => ?_, hs.2.2⟩
  obtain ⟨d0, hd0, -, hm, -⟩ := s.descendants_erase_shape d hd'
  show (declaredMatches d.matchList).Nodup
  rw [hm]; exact hs.2.1 d0 hd0

/-! ## The spread keeps every label -/

theorem mem_labelsOf {x : Name} : ∀ {ms : List Match}, x ∈ labelsOf ms →
    ∃ m ∈ ms, x = m.unknown.name ∨ ∃ c ∈ m.conditions, x ∈ condLabels c
  | .mk u cs :: rest, hx => by
    simp only [labelsOf, declaredInMatches, usedInMatches, declaredInConditions_flatMap, usedInConditions_flatMap,
      List.mem_append, List.mem_cons, List.mem_flatMap] at hx
    have hr : x ∈ labelsOf rest → ∃ m ∈ Match.mk u cs :: rest, x = m.unknown.name ∨ ∃ c ∈ m.conditions, x ∈ condLabels c :=
      fun h => (mem_labelsOf h).elim fun m ⟨hm, h⟩ => ⟨m, List.mem_cons_of_mem _ hm, h⟩
    rcases hx with ((rfl | ⟨c, hc, h⟩) | h) | ⟨c, hc, h⟩ | h
    · exact ⟨_, List.mem_cons_self .., .inl rfl⟩
    · exact ⟨_, List.mem_cons_self .., .inr ⟨c, hc, List.mem_append_left _ h⟩⟩
    · exact hr (List.mem_append_left _ h)
    · exact ⟨_, List.mem_cons_self .., .inr ⟨c, hc, List.mem_append_right _ h⟩⟩
    · exact hr (List.mem_append_right _ h)

/-- Each existential condition of a level is on some match of its spread. -/
theorem existential_spreadStep {L : List Match} {c : Condition} (hc : c ∈ existentials L) :
    ∃ m' ∈ spreadStep L, c ∈ m'.conditions := by
  obtain ⟨m, hm, -, -⟩ := mem_existentials.1 hc
  have hon : ∀ y ∈ L, (c.freeLabels.contains y.unknown.name || !(L.map (·.unknown.name)).any c.freeLabels.contains) →
      ∃ m' ∈ spreadStep L, c ∈ m'.conditions := fun y hy h =>
    ⟨_, mem_spreadStep.2 ⟨y, hy, rfl⟩, by simp only [Match.conditions, List.mem_append, List.mem_filter]; exact .inr ⟨hc, h⟩⟩
  by_cases hy : ∃ y ∈ L, c.freeLabels.contains y.unknown.name = true
  · obtain ⟨y, hy, hn⟩ := hy
    exact hon y hy (by rw [hn, Bool.true_or])
  · refine hon m hm ?_
    simp only [List.any_map, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false]
    exact .inr fun y hyL h => hy ⟨y, hyL, h⟩

/-- **The spread names every label the level names.** -/
theorem labels_sub_spread : ∀ (ms : List Match), ∀ x ∈ labelsOf ms, x ∈ labelsOf (spreadStep (spreadIn ms))
  | ms, x, hx => by
    obtain ⟨m, hm, h⟩ := mem_labelsOf hx
    have hm1 : Match.mk m.unknown (m.conditions.map spreadCond) ∈ spreadIn ms := by
      rw [spreadIn_eq]; exact List.mem_map_of_mem hm
    have hM := mem_spreadStep.2 ⟨_, hm1, rfl⟩
    rcases h with rfl | ⟨c, hc, hx⟩
    · exact (labelsOf_of_mem hM).1
    · cases c with
      | path pc =>
        refine (labelsOf_of_mem hM).2 (.path pc) ?_ x hx
        simp only [Match.conditions, List.mem_append, List.mem_filter, List.mem_map]
        exact .inl (.inl ⟨⟨_, hc, rfl⟩, rfl⟩)
      | existential e ns =>
        have hex : spreadCond (.existential e ns) ∈ existentials (spreadIn ms) :=
          mem_existentials.2 ⟨_, hm1, List.mem_map_of_mem hc, rfl⟩
        have := sizeOf_existential (mem_existentials.2 ⟨m, hm, hc, rfl⟩)
        obtain ⟨m', hm', hcm⟩ := existential_spreadStep hex
        exact (labelsOf_of_mem hm').2 _ hcm x (labels_sub_spread ns x hx)
termination_by ms => sizeOf ms

mutual
  theorem labels_sub_spreadProjection : ∀ (p : Projection), ∀ x ∈ p.allLabels, x ∈ (spreadProjection p).allLabels
    | .fact _, _, hx => hx
    | .composite cs, x, hx => labels_sub_spreadComponents cs x hx
  theorem labels_sub_spreadComponents : ∀ (cs : List Component), ∀ x ∈ Component.allLabelsList cs,
      x ∈ Component.allLabelsList (spreadComponents cs)
    | [], _, hx => hx
    | .specification n ms p :: cs, x, hx => by
      simp only [Component.allLabelsList, Component.allLabels, spreadComponents, List.mem_append] at hx ⊢
      rcases hx with (h | h) | h
      · exact .inl (.inl (List.mem_append.1 (labels_sub_spread ms x (List.mem_append.2 h))))
      · exact .inl (.inr (labels_sub_spreadProjection p x h))
      · exact .inr (labels_sub_spreadComponents cs x h)
    | .fact n l :: cs, x, hx | .field n l _ :: cs, x, hx | .hash n l :: cs, x, hx => by
      simp only [Component.allLabelsList, spreadComponents, List.mem_append] at hx ⊢
      exact hx.imp_right (labels_sub_spreadComponents cs x)
end

/-- **The spread names every label of the specification**, its fact, field
and hash projections aside. -/
theorem Specification.labels_sub_spread (s : Specification) : ∀ x ∈ s.erase.labelsIn, x ∈ (spreadSpec s).labelsIn :=
  fun x hx => by
    simp only [Specification.labelsIn, Specification.erase, spreadSpec, List.mem_append] at hx ⊢
    rcases hx with (h | h) | h
    · exact .inl (List.mem_append.1 (JinagaSpec.labels_sub_spread s.matchList x (List.mem_append_left _ h)))
    · exact .inl (List.mem_append.1 (JinagaSpec.labels_sub_spread s.matchList x (List.mem_append_right _ h)))
    · exact .inr (labels_sub_spreadProjection _ x h)

/-! ## Child specifications of one view -/

/-- A level followed by another is read in its context, the second in the
context after the first. -/
theorem LevelOk.append {rank : Name → Nat} {ctx : List Name} {ms a : List Match} (h : LevelOk rank ctx (ms ++ a)) :
    LevelOk rank ctx ms ∧ LevelOk rank (ctx ++ orderedNames rank ctx ms) a := by
  obtain ⟨hs, hd, hc, hr⟩ := h
  rw [declared_append] at hd hc hr
  obtain ⟨hs1, hs2⟩ := scopedMatches_append.1 hs
  have hd' := List.nodup_append.1 hd
  refine ⟨⟨hs1, hd'.1, fun x hx => hc x (List.mem_append_left _ hx),
    fun x hx y hy => hr x (List.mem_append_left _ hx) y (List.mem_append_left _ hy)⟩,
    ⟨scopedMatches_mono a _ _ (fun x hx => ?_) hs2, hd'.2.1, fun x hx h => ?_,
    fun x hx y hy => hr x (List.mem_append_right _ hx) y (List.mem_append_right _ hy)⟩⟩
  · rw [scopeAfter_eq, List.mem_append, List.mem_reverse] at hx
    rcases hx with hx | hx
    · exact List.mem_append_right _ ((orderedNames_perm rank ctx ms).mem_iff.2 hx)
    · exact List.mem_append_left _ hx
  · rcases List.mem_append.1 h with h | h
    · exact hc x (List.mem_append_right _ hx) h
    · exact hd'.2.2 _ ((names_sublist ms).subset ((orderedNames_perm rank ctx ms).subset h)) _ hx rfl

/-- Each level a projection's child specifications go on to, from the
context, as the canonical order reads it. -/
abbrev ChildrenOk (rank : Name → Nat) (ctx : List Name) (p : Projection) : Prop :=
  ∀ c ∈ p.children, ∀ y ∈ c.2.paths, LevelOk rank ctx (c.1 ++ y.1)

theorem ChildrenOk.child {rank : Name → Nat} {ctx : List Name} {p : Projection} (h : ChildrenOk rank ctx p)
    {c : List Match × Projection} (hc : c ∈ p.children) :
    LevelOk rank ctx c.1 ∧ ChildrenOk rank (ctx ++ orderedNames rank ctx c.1) c.2 := by
  refine ⟨by simpa using h c hc _ (mem_paths.2 (.inl rfl)), fun d hd y hy => ?_⟩
  exact (h c hc _ (mem_paths.2 (.inr ⟨d, hd, y, hy, rfl⟩))).append.2

theorem ChildrenOk.tail {rank : Name → Nat} {ctx : List Name} {c : Component} {cs : List Component}
    (h : ChildrenOk rank ctx (.composite (c :: cs))) : ChildrenOk rank ctx (.composite cs) :=
  fun d hd => h d (by cases c <;> simp_all [Projection.children])

/-- The child specifications of a projection as `WritingOf` reads them. -/
abbrev componentsView (cs : List Component) : List Component := normalizeComponents (spreadComponents (Component.eraseList cs))

/-- **The child specifications in canonical order are the same for two
lists of one view**, as the canonical order reads them, their fact, field
and hash projections aside. -/
theorem canonComponents_congr {rank : Name → Nat} : ∀ (ctx : List Name) (cs cs' : List Component),
    componentsView cs = componentsView cs' → ChildrenOk rank ctx (.composite cs) → ChildrenOk rank ctx (.composite cs') →
      canonComponents rank ctx (Component.eraseList cs) = canonComponents rank ctx (Component.eraseList cs')
  | _, [], [], _, _, _ => rfl
  | ctx, .fact .. :: cs, cs', hv, h, h' | ctx, .field .. :: cs, cs', hv, h, h' | ctx, .hash .. :: cs, cs', hv, h, h' => by
    exact canonComponents_congr ctx cs cs' hv h.tail h'
  | ctx, .specification n ms q :: cs, .fact .. :: cs', hv, h, h'
  | ctx, .specification n ms q :: cs, .field .. :: cs', hv, h, h'
  | ctx, .specification n ms q :: cs, .hash .. :: cs', hv, h, h'
  | ctx, [], .fact .. :: cs', hv, h, h' | ctx, [], .field .. :: cs', hv, h, h' | ctx, [], .hash .. :: cs', hv, h, h' => by
    exact canonComponents_congr ctx _ cs' hv h h'.tail
  | _, [], .specification .. :: _, hv, _, _ | _, .specification .. :: _, [], hv, _, _ => by
    simp [componentsView, Component.eraseList, spreadComponents, normalizeComponents] at hv
  | ctx, .specification n ms q :: cs, .specification n' ms' q' :: cs', hv, h, h' => by
    simp only [componentsView, Component.eraseList, spreadComponents, normalizeComponents, Component.specification.injEq,
      List.cons.injEq] at hv
    obtain ⟨⟨rfl, hl, hq⟩, hv⟩ := hv
    have hc := h.child (c := (ms, q)) (by simp [Projection.children])
    have hc' := h'.child (c := (ms', q')) (by simp [Projection.children])
    have hlev := canonLevel_congr hc.1 hc'.1 hl
    have hO : orderedNames rank ctx ms = orderedNames rank ctx ms' := by
      rw [← names_canonLevel, ← names_canonLevel, hlev]
    simp only [Component.eraseList, canonComponents, hlev, hO, canonComponents_congr ctx cs cs' hv h.tail h'.tail]
    congr 1
    rw [hO] at hc
    have hn : ChildrenOk rank (ctx ++ orderedNames rank ctx ms') (.composite []) := fun c hc => by
      simp [Projection.children] at hc
    rcases e : q with l | qs <;> rcases e' : q' with l' | qs' <;> rw [e] at hq hc <;> rw [e'] at hq hc'
    case fact.fact => rfl
    case fact.composite =>
      exact congrArg _ (congrArg Projection.composite (canonComponents_congr _ [] qs' (Projection.composite.inj hq) hn hc'.2))
    case composite.fact =>
      exact congrArg _ (congrArg Projection.composite (canonComponents_congr _ qs [] (Projection.composite.inj hq) hc.2 hn))
    case composite.composite =>
      exact congrArg _ (congrArg Projection.composite (canonComponents_congr _ qs qs' (Projection.composite.inj hq) hc.2 hc'.2))
termination_by _ cs cs' => sizeOf cs + sizeOf cs'
decreasing_by all_goals (simp_wf; (try subst_vars); (try simp only [Projection.composite.sizeOf_spec]); omega)

/-- A projection's components: none for a fact projection. -/
def Projection.comps : Projection → List Component
  | .fact _ => []
  | .composite cs => cs

theorem Projection.erase_comps : ∀ p : Projection, p.erase = .composite (Component.eraseList p.comps)
  | .fact _ | .composite _ => rfl

theorem ChildrenOk.comps {rank : Name → Nat} {ctx : List Name} : ∀ {p : Projection}, ChildrenOk rank ctx p →
    ChildrenOk rank ctx (.composite p.comps)
  | .fact _, _ => fun c hc => by simp [Projection.children, Projection.comps] at hc
  | .composite _, h => h

/-- **Child specifications of one view have one canonical order**, their
fact, field and hash projections aside. -/
theorem canonProjection_congr {rank : Name → Nat} {ctx : List Name} {p p' : Projection}
    (hv : normalizeProjection (spreadProjection p.erase) = normalizeProjection (spreadProjection p'.erase))
    (h : ChildrenOk rank ctx p) (h' : ChildrenOk rank ctx p') :
    (canonProjection rank ctx p).erase = (canonProjection rank ctx p').erase := by
  rw [← canonProjection_erase, ← canonProjection_erase, Projection.erase_comps, Projection.erase_comps]
  rw [Projection.erase_comps, Projection.erase_comps] at hv
  exact congrArg Projection.composite (canonComponents_congr ctx _ _ (Projection.composite.inj hv) h.comps h'.comps)

/-! ## The labelling's ranks -/

theorem rankIn_inj {o : List Name} {x y : Name} (hx : x ∈ o) (hy : y ∈ o) (h : rankIn o x = rankIn o y) : x = y := by
  obtain ⟨i, hi⟩ := mem_iff_indexIn.1 hx
  obtain ⟨j, hj⟩ := mem_iff_indexIn.1 hy
  simp only [rankIn, hi, hj, Option.getD_some] at h
  subst h
  exact Option.some.inj ((getElem?_indexIn hi).symm.trans (getElem?_indexIn hj))

/-- Each descendant of a specification apart is read by the canonical order,
under a labelling that holds its unknowns. -/
theorem Specification.Apart.levelOk {s : Specification} (hs : s.Apart) {o : List Name}
    (ho : ∀ x ∈ s.labelsIn, x ∉ s.given.map (·.name) → x ∈ o) :
    ∀ d ∈ s.descendants, LevelOk (rankIn o) (s.given.map (·.name)) d.matchList := fun d hd => by
  have w := hs.1 d hd
  have hg : d.given = s.given := by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hd; rfl
  have hn := wellNamed_declared _ _ (hg ▸ w.wellNamed)
  have hmem : ∀ x ∈ declaredMatches d.matchList, x ∈ o := fun x hx => by
    have := labels_descendant hd (x := x) (List.mem_append_left _ (by rwa [declaredInMatches_eq]))
    exact ho x ((List.mem_append.1 this).resolve_right (hn x hx)) (hn x hx)
  exact ⟨hg ▸ w.inScope, hs.2.1 d hd, hn, fun x hx y hy => rankIn_inj (hmem x hx) (hmem y hy)⟩

theorem LevelOk.relabel {σ : Name → Name} {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, σ a = σ b → a = b)
    {rank rank' : Name → Nat} {ctx : List Name} {ms : List Match} (hD : ∀ x ∈ ctx ++ labelsOf ms, x ∈ D)
    (hr : ∀ x ∈ declaredMatches ms, rank' (σ x) = rank x) (h : LevelOk rank ctx ms) :
    LevelOk rank' (ctx.map σ) (ms.map (relabelMatch σ)) := by
  obtain ⟨hs, hd, hc, hk⟩ := h
  have hdD : ∀ x ∈ declaredMatches ms, x ∈ D := fun x hx =>
    hD x (List.mem_append_right _ (List.mem_append_left _ (by rwa [declaredInMatches_eq])))
  unfold LevelOk
  rw [declaredMatches_relabel]
  refine ⟨relabelMatches_eq σ ms ▸ scopedMatches_relabel hs,
    nodup_map_of_inj hd fun a ha b hb => hinj a (hdD a ha) b (hdD b hb), fun x hx hx' => ?_, fun x hx y hy e => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c, hc', e⟩ := List.mem_map.1 hx'
    exact hc a ha (hinj c (hD c (List.mem_append_left _ hc')) a (hdD a ha) e ▸ hc')
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    rw [hr a ha, hr b hb] at e
    rw [hk a ha b hb e]

/-- The canonical order reads the matches and each child specification of a
specification whose descendants it reads. -/
theorem levelOk_top {rank : Name → Nat} {s : Specification}
    (h : ∀ d ∈ s.descendants, LevelOk rank (s.given.map (·.name)) d.matchList) :
    LevelOk rank (s.given.map (·.name)) s.matchList ∧
      ChildrenOk rank (s.given.map (·.name) ++ orderedNames rank (s.given.map (·.name)) s.matchList) s.projection := by
  have hp : ∀ x ∈ s.projection.paths, LevelOk rank (s.given.map (·.name)) (s.matchList ++ x.1) := fun x hx =>
    h _ (List.mem_map_of_mem (f := fun x => ({ given := s.given, matchList := s.matchList ++ x.1, projection := x.2 } :
      Specification)) hx)
  exact ⟨by simpa using hp _ (mem_paths.2 (.inl rfl)),
    fun c hc y hy => (hp _ (mem_paths.2 (.inr ⟨c, hc, y, hy, rfl⟩))).append.2⟩

/-! ## A specification in canonical order, renamed -/

/-- The specification in canonical order under the labelling `rank`. -/
abbrev canonBy (rank : Name → Nat) (s : Specification) : Specification :=
  { s with matchList := canonLevel rank (s.given.map (·.name)) s.matchList,
           projection := canonProjection rank (s.given.map (·.name) ++
             orderedNames rank (s.given.map (·.name)) s.matchList) s.projection }

theorem canonOrder_eq (s : Specification) : s.canonOrder = canonBy (rankIn (spreadSpec s).leafOrder) s := rfl

theorem canonBy_erase (rank : Name → Nat) (s : Specification) : (canonBy rank s).erase = canonBy rank s.erase := by
  simp only [canonBy, Specification.erase, canonProjection_erase]

/-- **A specification in canonical order reads no name**: renamed, under a
labelling that ranks each label as the first ranks its original, it is the
specification in canonical order renamed. -/
theorem canonBy_relabel {σ : Name → Name} {D : List Name} {rank rank' : Name → Nat} {s : Specification}
    (hinj : ∀ a ∈ D, ∀ b ∈ D, σ a = σ b → a = b) (hD : ∀ x ∈ s.domain, x ∈ D)
    (hr : ∀ x ∈ D, rank' (σ x) = rank x) (hg : ∀ l ∈ s.given, σ l.name = l.name) :
    canonBy rank' (s.relabel σ) = (canonBy rank s).relabel σ := by
  have hG : (s.given.map (·.name)).map σ = s.given.map (·.name) := by
    rw [List.map_map]; exact List.map_congr_left fun l hl => hg l hl
  have hms : ∀ x ∈ s.given.map (·.name) ++ labelsOf s.matchList, x ∈ D := fun x hx =>
    hD x ((List.mem_append.1 hx).elim (fun h => List.mem_append_right _ h)
      fun h => List.mem_append_left _ (List.mem_append_left _ h))
  have hrn : ∀ m ∈ s.matchList, rank' (σ m.unknown.name) = rank m.unknown.name := fun m hm =>
    hr _ ((level_dom hms).2.1 m hm)
  have hp : ∀ x ∈ s.given.map (·.name) ++ orderedNames rank (s.given.map (·.name)) s.matchList ++
      s.projection.allLabels, x ∈ D := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact hms x (List.mem_append_left _ hx)
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ((orderedNames_perm _ _ _).subset hx)
        exact (level_dom hms).2.1 m hm
    · exact hD x (List.mem_append_left _ (List.mem_append_right _ hx))
  have h1 := canonLevel_relabel (rank' := rank') hinj hms fun x hx =>
    hr x (hms x (List.mem_append_right _ (List.mem_append_left _ (by rwa [declaredInMatches_eq]))))
  have h2 := orderedNames_relabel (rank' := rank') hinj hms hrn
  have h3 := canonProjection_relabel hinj hr _ s.projection hp
  rw [hG] at h1 h2
  rw [List.map_append, hG] at h3
  simp only [canonBy, Specification.relabel, relabelMatches_eq, h1, h2, h3]

/-- The labels of a specification in canonical order are its own. -/
theorem labels_canonBy (rank : Name → Nat) (s : Specification) :
    ∀ x ∈ (canonBy rank s).labelsIn, x ∈ s.domain :=
  mem_of_fixed fun φ hφ => by
    have h := canonBy_relabel (σ := φ) (rank := rank) (rank' := rank)
      (fun a ha b hb e => by rwa [hφ a ha, hφ b hb] at e) (fun _ h => h) (fun x hx => by rw [hφ x hx])
      fun l hl => hφ _ (List.mem_append_right _ (List.mem_map_of_mem hl))
    rw [Specification.relabel_of_id fun x hx => hφ x (List.mem_append_left _ hx)] at h
    rw [← Specification.labelsIn_relabel, ← h]

/-- **Two specifications of one view, read by the canonical order, have one
canonical order**, their fact, field and hash projections aside. -/
theorem canonBy_congr {rank : Name → Nat} {u v : Specification} (hg : u.given = v.given)
    (hu : ∀ d ∈ u.descendants, LevelOk rank (u.given.map (·.name)) d.matchList)
    (hv : ∀ d ∈ v.descendants, LevelOk rank (v.given.map (·.name)) d.matchList)
    (h : (spreadSpec u).sorted = (spreadSpec v).sorted) : (canonBy rank u).erase = (canonBy rank v).erase := by
  obtain ⟨g, mu, pu⟩ := u
  obtain ⟨g', mv, pv⟩ := v
  obtain rfl : g = g' := hg
  obtain ⟨l1, c1⟩ := levelOk_top hu
  obtain ⟨l2, c2⟩ := levelOk_top hv
  have hl := canonLevel_congr l1 l2 (congrArg Specification.matchList h)
  have hO := (names_canonLevel rank _ mu).symm.trans ((congrArg names hl).trans (names_canonLevel rank _ mv))
  rw [← hO] at c2
  have hp := canonProjection_congr (congrArg Specification.projection h) c1 c2
  simp only [Specification.erase] at hp ⊢
  rw [hl, ← hO, hp]

/-! ## Every writing has one canonical order -/

/-- The labels of a specification apart, its fact, field and hash
projections aside, are unknowns of its spread or givens. -/
theorem Specification.erase_domain (s : Specification) : ∀ x ∈ s.erase.domain, x ∈ (spreadSpec s).domain :=
  fun x hx => (List.mem_append.1 hx).elim (fun h => List.mem_append_left _ (s.labels_sub_spread x h))
    (fun h => List.mem_append_right _ h)

theorem Specification.erase_leafOrder (s : Specification) :
    ∀ x ∈ s.erase.labelsIn, x ∉ s.erase.given.map (·.name) → x ∈ (spreadSpec s).leafOrder := fun x hx hg =>
  (spreadSpec s).leafOrder_perm.mem_iff.2 (mem_unknowns.2 ⟨s.labels_sub_spread x hx,
    fun _ hl e => hg (e ▸ List.mem_map_of_mem hl)⟩)

/-- **A writing of a specification has its canonical order, renamed**:
legally, its fact, field and hash projections aside. -/
theorem Specification.canonOrder_writing {s t : Specification} (hs : s.Apart) (ht : t.Apart) (h : SpreadWriting s t) :
    ∃ σ, s.canonOrder.erase.LegalRenaming σ ∧ s.canonOrder.erase.relabel σ = t.canonOrder.erase := by
  obtain ⟨ρ, hρ, hsort⟩ := h
  obtain ⟨σ, hσ, hsort, hrank⟩ := Specification.ranked_writing hρ hsort
  have hg : t.given = s.given := by
    simpa [Specification.sorted, Specification.relabel, spreadSpec, Specification.erase] using
      (congrArg Specification.given hsort).symm
  have hσs : s.erase.LegalRenaming σ :=
    ⟨hσ.1, fun x hx y hy => hσ.2 x (s.erase_domain x hx) y (s.erase_domain y hy)⟩
  have hu : ∀ d ∈ (s.erase.relabel σ).descendants,
      LevelOk (rankIn (spreadSpec t).leafOrder) ((s.erase.relabel σ).given.map (·.name)) d.matchList := by
    intro d hd
    rw [Specification.descendants_relabel] at hd
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
    have hG : (s.given.map (·.name)).map σ = s.given.map (·.name) := by
      rw [List.map_map]; exact List.map_congr_left fun l hl => hσ.1 l hl
    have := (hs.erase.levelOk s.erase_leafOrder d0 hd0).relabel hσ.inj
      (fun x hx => s.erase_domain x ((List.mem_append.1 hx).elim (fun h => List.mem_append_right _ h)
        fun h => labels_descendant hd0 h)) fun x hx => hrank x (s.erase_domain x (labels_descendant hd0
          (List.mem_append_left _ (by rwa [declaredInMatches_eq]))))
    rw [show s.erase.given = s.given from rfl, hG, ← relabelMatches_eq] at this
    exact this
  have hv : ∀ d ∈ t.erase.descendants,
      LevelOk (rankIn (spreadSpec t).leafOrder) (t.erase.given.map (·.name)) d.matchList :=
    ht.erase.levelOk t.erase_leafOrder
  have hview : (spreadSpec (s.erase.relabel σ)).sorted = (spreadSpec t.erase).sorted := by
    rw [spreadSpec_relabel hσs, spreadSpec_of_erase, spreadSpec_of_erase, hsort]
  refine ⟨σ, ?_, ?_⟩
  · rw [← Specification.canonOrder_erase, canonOrder_eq, spreadSpec_of_erase]
    have hl : ∀ x ∈ (canonBy (rankIn (spreadSpec s).leafOrder) s.erase).domain, x ∈ s.erase.domain := fun x hx =>
      (List.mem_append.1 hx).elim (labels_canonBy _ _ x) (List.mem_append_right _)
    exact ⟨hσs.1, fun x hx y hy => hσs.2 x (hl x hx) y (hl y hy)⟩
  · rw [← Specification.canonOrder_erase, ← Specification.canonOrder_erase, canonOrder_eq, canonOrder_eq,
      spreadSpec_of_erase, spreadSpec_of_erase, ← canonBy_relabel hσ.inj s.erase_domain hrank hσs.1]
    have e : ∀ u : Specification, u.erase = u → canonBy (rankIn (spreadSpec t).leafOrder) u =
        (canonBy (rankIn (spreadSpec t).leafOrder) u).erase := fun u hu => by rw [canonBy_erase, hu]
    rw [e _ (by rw [Specification.relabel_erase, Specification.erase_idem]), e _ t.erase_idem]
    exact canonBy_congr (hg ▸ rfl) hu hv hview


theorem Specification.Apart.canonOrder {s : Specification} (hs : s.Apart) : s.canonOrder.Apart :=
  have h := canonOrder_descendants fun d hd => ⟨hs.1 d hd, hs.2.1 d hd⟩
  ⟨fun d hd => (h d hd).1, fun d hd => (h d hd).2.1, hs.2.2⟩

theorem Specification.Apart.collapse {s : Specification} (hs : s.Apart) : s.collapse.Apart :=
  ⟨Specification.collapse_wellFormed hs.1, Specification.collapse_distinct hs.2.1, hs.2.2⟩

/-- **Collapsing keeps a writing**: a specification apart renamed legally,
its fact, field and hash projections aside, collapses to its collapse
renamed, which is a writing of it. -/
theorem Specification.Apart.collapse_writing {s t : Specification} (hs : s.Apart) {σ : Name → Name}
    (hσ : s.erase.LegalRenaming σ) (h : s.erase.relabel σ = t.erase) :
    s.collapse.erase.LegalRenaming σ ∧ s.collapse.erase.relabel σ = t.collapse.erase := by
  have he := hs.erase
  rw [← Specification.collapse_erase, ← Specification.collapse_erase,
    ← Specification.collapse_relabel hσ he.1 he.2.1 he.2.2, h]
  exact ⟨hσ.collapse he.1 he.2.1 he.2.2, rfl⟩

/-- Two mutants of `canonFeeds` that keep every writing's keys
(`keepsWritings`, `CheckFeeds.lean`): no collapse, the order once. -/
theorem canonOrder_feeds_writing {s t : Specification} (hs : s.Apart) (ht : t.Apart) (h : SpreadWriting s t) :
    (writtenFeeds s.canonOrder).map Specification.readKey = (writtenFeeds t.canonOrder).map Specification.readKey := by
  obtain ⟨σ, hσ, e⟩ := Specification.canonOrder_writing hs ht h
  show List.map _ (buildFeeds _) = List.map _ (buildFeeds _)
  rw [← buildFeeds_erase, ← buildFeeds_erase t.canonOrder, ← e, buildFeeds_readKeys_legal hσ]

/-- And collapsed after the order, not ordered again. -/
theorem canonOrder_collapse_feeds_writing {s t : Specification} (hs : s.Apart) (ht : t.Apart)
    (h : SpreadWriting s t) :
    (writtenFeeds s.canonOrder.collapse).map Specification.readKey =
      (writtenFeeds t.canonOrder.collapse).map Specification.readKey := by
  obtain ⟨σ, hσ, e⟩ := Specification.canonOrder_writing hs ht h
  obtain ⟨hσ2, e2⟩ := hs.canonOrder.collapse_writing hσ e
  show List.map _ (buildFeeds _) = List.map _ (buildFeeds _)
  rw [← buildFeeds_erase, ← buildFeeds_erase t.canonOrder.collapse, ← e2, buildFeeds_readKeys_legal hσ2]

/-- `Specification.givensNamedOnce` decides that no two givens share a name. -/
theorem Specification.givensNamedOnce_iff (s : Specification) :
    s.givensNamedOnce = true ↔ (s.given.map (·.name)).Nodup := decide_eq_true_iff

/-- **Every writing of a read has its feeds in canonical order, renamed**:
for two reads whose descendants are well formed and whose givens are named
once, one a writing of the other, one renaming, legal on every feed of the
one, takes its feeds in canonical order to the other's, feed for feed. -/
theorem canonFeeds_writing_relabel {s t : Specification} (hs : ∀ d ∈ s.descendants, WellFormed d)
    (ht : ∀ d ∈ t.descendants, WellFormed d) (hsg : (s.given.map (·.name)).Nodup)
    (htg : (t.given.map (·.name)).Nodup) (h : s.WritingOf t) :
    ∃ τ, (∀ e ∈ canonFeeds s, e.LegalRenaming τ) ∧ canonFeeds t = (canonFeeds s).map (Specification.relabel τ) := by
  have apart : ∀ {u : Specification}, (∀ d ∈ u.descendants, WellFormed d) → (u.given.map (·.name)).Nodup →
      (withDistinctLabels u).Apart := fun hu hg =>
    ⟨withDistinctLabels_descendants_wellFormed hu, withDistinctLabels_distinct _, by rw [withDistinctLabels_eq]; exact hg⟩
  have hA := apart hs hsg
  have hB := apart ht htg
  obtain ⟨σ, hσ, e⟩ := Specification.canonOrder_writing hA hB h
  obtain ⟨hσ2, e2⟩ := hA.canonOrder.collapse_writing hσ e
  obtain ⟨τ, hτ, e3⟩ := Specification.canonOrder_writing hA.canonOrder.collapse hB.canonOrder.collapse
    (spreadWriting_relabel hσ2 e2)
  have hs' : canonFeeds s = buildFeeds (Specification.inCanonOrder s).erase := (buildFeeds_erase _).symm
  refine ⟨τ, fun f hf => legal_of_mem_buildFeeds hτ (hs' ▸ hf), ?_⟩
  calc canonFeeds t = buildFeeds (Specification.inCanonOrder t).erase := (buildFeeds_erase _).symm
    _ = buildFeeds ((Specification.inCanonOrder s).erase.relabel τ) := congrArg buildFeeds e3.symm
    _ = _ := (buildFeeds_legal hτ).trans (congrArg _ hs'.symm)

/-- **Every writing of a read has feeds of the same keys** (jinaga-spec#156):
for two reads whose descendants are well formed and whose givens are named
once, one a writing of the other, their feeds in canonical order
(`canonFeeds`), each read as its key (`Specification.readKey`: whether it is
canonical, its givens and its feed key), are the same, feed for feed. -/
theorem canonFeeds_writing {s t : Specification} (hs : ∀ d ∈ s.descendants, WellFormed d)
    (ht : ∀ d ∈ t.descendants, WellFormed d) (hsg : (s.given.map (·.name)).Nodup)
    (htg : (t.given.map (·.name)).Nodup) (h : s.WritingOf t) :
    (canonFeeds s).map Specification.readKey = (canonFeeds t).map Specification.readKey := by
  obtain ⟨τ, hl, e⟩ := canonFeeds_writing_relabel hs ht hsg htg h
  rw [e, List.map_map]
  exact (List.map_congr_left fun f hf => (hl f hf).readKey).symm

end JinagaSpec
