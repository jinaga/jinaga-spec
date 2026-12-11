import JinagaSpec.Proofs.PlaceGivens
import JinagaSpec.Proofs.Repeated
import JinagaSpec.Proofs.Derivation

/-!
# The form a rule is cut from tracks each of its descendants (jinaga-spec#165 T15)

A rule's feeds are cut from its placed, collapsed form, renamed apart
(`Specification.feedForm`), but the content read runs the rule's descendants
as written (`Rule.contentMatches`). `Specification.feedForm_tracks` relates
the two: each descendant of a specification whose descendants are well
formed, and whose placed form's are, is tracked (`Tracks`) by a descendant of
the renamed form, on every graph that holds the givens the descendant uses.
Each step keeps the solutions, up to a renaming of the unknowns:

* placing every level (`Specification.place_tracks`, from `placeLevel_mem`);
* lifting the top level's conditions onto the givens
  (`Specification.liftGivens_tracks`): each solution gains the gates' fresh
  labels, bound to the givens they gate, which the gates need held;
* renaming apart (`withDistinctLabels_tracks`);
* collapsing (`Specification.collapse_tracks`, from `collapseMatches_eval`).
-/
namespace JinagaSpec

variable {G : Graph}

/-! ## Placing every level -/

theorem paths_placeLevel (ms : List Match) : (placeLevel ms).map Match.paths = ms.map Match.paths := by
  have hc : ∀ cs : List Condition, (placeInConditions cs).filter (·.isPath) = cs.filter (·.isPath) := fun cs => by
    induction cs with
    | nil => simp [placeInConditions]
    | cons c cs ih => cases c <;> rw [placeInConditions, List.filter_cons, List.filter_cons, ih] <;> rfl
  have hi : (placeIn ms).map Match.paths = ms.map Match.paths := by
    induction ms with
    | nil => simp [placeIn]
    | cons m ms ih => obtain ⟨u, cs⟩ := m; simp [placeIn, Match.paths, hc, ← ih]
  rw [placeLevel, paths_rehost, hi]

/-- Each path of a projection is a path of the projection placed, with the
same unknowns and, in scope, the same solutions. -/
theorem paths_place : ∀ (p : Projection) {x : List Match × Projection}, x ∈ p.paths →
    ∃ x' ∈ (placeProjection p).paths, names x'.1 = names x.1 ∧ ∀ A, ScopedMatches A x.1 → WellNamedMatches A x.1 →
      ∀ (G : Graph) env σ, σ ∈ evalMatches G env x'.1 ↔ σ ∈ evalMatches G env x.1
  | p, _, hx => by
    rcases mem_paths.mp hx with rfl | ⟨c, hc, y, hy, rfl⟩
    · exact ⟨([], placeProjection p), mem_paths.mpr (.inl rfl), rfl, fun _ _ _ _ _ _ => .rfl⟩
    · obtain ⟨y', hy', hn, he⟩ := paths_place c.2 hy
      refine ⟨(placeLevel c.1 ++ y'.1, y'.2),
        mem_paths.mpr (.inr ⟨_, (children_place p) ▸ List.mem_map_of_mem hc, y', hy', rfl⟩), ?_, fun A hs hw G env σ => ?_⟩
      · simp only [names, List.map_append] at hn ⊢
        rw [hn]; exact congrArg (· ++ _) (names_placeLevel c.1)
      · rw [scopedMatches_append] at hs
        rw [wellNamedMatches_append] at hw
        simp only [mem_evalMatches_append, placeLevel_mem hs.1 hw.1, he _ hs.2 hw.2 G]
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

theorem Specification.place_tracks {s d : Specification} (hd : d ∈ s.descendants) (hwf : WellFormed d)
    (P : Graph → Env → Prop) : ∃ d' ∈ s.place.descendants, Tracks P d d' := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  obtain ⟨x', hx', hn, he⟩ := paths_place _ hx
  have hs := scopedMatches_append.1 hwf.inScope
  have hw := wellNamedMatches_append.1 hwf.wellNamed
  refine ⟨_, List.mem_map.mpr ⟨x', hx', rfl⟩, Tracks.of_mem ?_ fun g env _ σ => ?_⟩
  · simp only [Specification.place, names, List.map_append] at hn ⊢
    rw [hn]; exact congrArg (· ++ _) (names_placeLevel s.matchList)
  · simp only [Specification.place, mem_evalMatches_append, placeLevel_mem hs.1 hw.1, he _ hs.2 hw.2 g]

/-! ## Lifting onto the givens -/

theorem evalMatches_bindAll : ∀ (bs : List (Name × FactId)) (ms : List Match) (σ : Env),
    (∀ y ∈ bs.map (·.1), y ∉ usedInMatches ms ∧ y ∉ declaredInMatches ms) →
    evalMatches G (bindAll bs σ) ms = (evalMatches G σ ms).map (bindAll bs)
  | [], _, _, _ => by simp [bindAll]
  | (x, v) :: bs, ms, σ, h => by
    have hx := h x (.head _)
    rw [bindAll, evalMatches_bind_fresh v ms _ hx.1 hx.2, evalMatches_bindAll bs ms σ fun y hy => h y (.tail _ hy),
      List.map_map]
    rfl

/-- A path's matches name only labels its projection names. -/
theorem allLabels_path : ∀ (p : Projection) {x : List Match × Projection}, x ∈ p.paths → ∀ {y : Name},
    y ∈ declaredInMatches x.1 ∨ y ∈ usedInMatches x.1 → y ∈ p.allLabels
  | p, _, hx, y, h => by
    rcases mem_paths.mp hx with rfl | ⟨c, hc, z, hz, rfl⟩
    · simp [declaredInMatches, usedInMatches] at h
    · simp only [declaredInMatches_append, usedInMatches_append, List.mem_append] at h
      rcases h with (h | h) | (h | h)
      · exact allLabels_child hc (.inl h)
      · exact allLabels_child hc (.inr (.inr (allLabels_path c.2 hz (.inl h))))
      · exact allLabels_child hc (.inr (.inl h))
      · exact allLabels_child hc (.inr (.inr (allLabels_path c.2 hz (.inr h))))
termination_by p => sizeOf p
decreasing_by all_goals exact Projection.sizeOf_children hc

theorem names_sub_declaredIn : ∀ {ms : List Match} {y : Name}, y ∈ names ms → y ∈ declaredInMatches ms
  | [], _, h => by simp [names] at h
  | .mk u cs :: rest, y, h => by
    simp only [names, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp [declaredInMatches]
    · simp [declaredInMatches, names_sub_declaredIn (ms := rest) h]

/-- **Lifting onto the givens tracks each descendant**, on every graph that
holds the givens the top level's path conditions name: each solution gains
the gates' labels, which no descendant names. -/
theorem Specification.liftGivens_tracks {t d : Specification} (hwf : WellFormed t) (hd : d ∈ t.descendants) :
    ∃ d' ∈ t.liftGivens.descendants,
      Tracks (fun g env => ∀ l ∈ t.given, l.name ∈ freeInMatches [] (t.matchList.map Match.paths) → g.has env l = true)
        d d' := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  refine ⟨⟨t.given, t.liftGivens.matchList ++ x.1, x.2⟩, List.mem_map.mpr ⟨x, hx, rfl⟩, id, fun n hn => ?_,
    fun g env hall => ?_⟩
  · simp only [names, List.map_append, List.mem_append] at hn ⊢
    refine hn.imp_left fun hn => ?_
    simp only [Specification.liftGivens, List.map_append, List.map_map, List.mem_append]
    exact .inr (by simpa [Function.comp_def] using hn)
  obtain ⟨bs, n, hfresh, hn, -, he⟩ := evalMatches_liftGivens hwf env hall
  have hlab : ∀ y ∈ bs.map (·.1), ∀ z ∈ names (t.matchList ++ x.1), y ≠ z := fun y hy z hz hyz => by
    refine hfresh y hy (mem_labels.mpr ?_)
    subst hyz
    simp only [names, List.map_append, List.mem_append] at hz
    rcases hz with hz | hz
    · exact .inr (.inl (names_sub_declaredIn hz))
    · exact .inr (.inr (.inr (allLabels_path _ hx (.inl (names_sub_declaredIn hz)))))
  have hx1 : ∀ y ∈ bs.map (·.1), y ∉ usedInMatches x.1 ∧ y ∉ declaredInMatches x.1 := fun y hy =>
    ⟨fun h => hfresh y hy (mem_labels.mpr (.inr (.inr (.inr (allLabels_path _ hx (.inr h)))))),
      fun h => hfresh y hy (mem_labels.mpr (.inr (.inr (.inr (allLabels_path _ hx (.inl h))))))⟩
  have hoff : ∀ σ, ∀ z ∈ names (t.matchList ++ x.1), σ z = bindAll bs σ z := fun σ z hz =>
    (bindAll_off bs σ z fun h => hlab z h z hz rfl).symm
  dsimp only
  simp only [Alike, mem_evalMatches_append, he, mem_flatten_replicate hn, List.mem_map]
  constructor
  · rintro σ ⟨τ, hτ, hσ⟩
    refine ⟨bindAll bs σ, ⟨_, ⟨τ, hτ, rfl⟩, ?_⟩, fun z hz => hoff σ z hz⟩
    rw [evalMatches_bindAll bs _ _ hx1]
    exact List.mem_map_of_mem hσ
  · rintro σ' ⟨_, ⟨τ, hτ, rfl⟩, hσ'⟩
    rw [evalMatches_bindAll bs _ _ hx1] at hσ'
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hσ'
    exact ⟨σ, ⟨τ, hτ, hσ⟩, fun z hz => hoff σ z hz⟩

/-! ## Collapsing -/

theorem paths_collapse_mem (L : List Label) : ∀ (p : Projection) {x : List Match × Projection}, x ∈ p.paths →
    (collapseMatches L x.1, collapseProjection (scopeLabels L x.1) x.2) ∈ (collapseProjection L p).paths
  | p, _, hx => by
    rcases mem_paths.mp hx with rfl | ⟨c, hc, y, hy, rfl⟩
    · exact mem_paths.mpr (.inl (by simp [collapseMatches, scopeLabels]))
    · have := paths_collapse_mem (scopeLabels L c.1) c.2 hy
      refine mem_paths.mpr (.inr ⟨_, (collapseProjection_children L p) ▸ List.mem_map_of_mem hc, _, this, ?_⟩)
      simp [collapseMatches_append, scopeLabels_append]
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

/-- **Collapsing tracks each descendant**, of a specification whose
descendants are well formed and declare each label once. -/
theorem Specification.collapse_tracks {s d : Specification} (hd : d ∈ s.descendants) (hwf : WellFormed d)
    (hdl : DistinctLabels d) (P : Graph → Env → Prop) : ∃ d' ∈ s.collapse.descendants, Tracks P d d' := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  refine ⟨_, List.mem_map.mpr ⟨_, paths_collapse_mem _ _ hx, rfl⟩, Tracks.of_mem ?_ fun g env _ σ => ?_⟩
  · have hu := congrArg (List.map (·.name)) (collapseMatches_unknown s.given (s.matchList ++ x.1))
    simp only [List.map_map, Function.comp_def, collapseMatches_append] at hu
    simpa [Specification.collapse, names] using hu
  · simp only [Specification.collapse, ← collapseMatches_append]
    rw [collapseMatches_eval g _ _ env ⟨hdl, wellNamed_declared _ _ hwf.wellNamed⟩ hwf.inScope]

/-! ## The form a rule is cut from -/

theorem freeIn_paths {inner : List Name} {x : Name} : ∀ {ms : List Match},
    x ∈ freeInMatches inner (ms.map Match.paths) → x ∈ freeInMatches inner ms
  | [], h => h
  | .mk u cs :: rest, h => by
    have hc : ∀ cs : List Condition, x ∈ freeInConditions inner (cs.filter (·.isPath)) → x ∈ freeInConditions inner cs :=
      fun cs => by
        induction cs with
        | nil => exact id
        | cons c cs ih =>
          cases c <;> rw [List.filter_cons] <;> simp only [Condition.isPath, ite_true, Bool.false_eq_true, ite_false] <;>
            simp only [freeInConditions, List.mem_append] <;> intro h <;> first | exact h.imp id ih | exact .inr (ih h)
    simp only [List.map_cons, Match.paths, freeInMatches, List.mem_append] at h ⊢
    exact h.imp (hc cs) freeIn_paths

theorem freeIn_append_left {inner : List Name} {x : Name} {b : List Match} : ∀ {a : List Match},
    x ∈ freeInMatches inner a → x ∈ freeInMatches inner (a ++ b)
  | [], h => by simp [freeInMatches] at h
  | .mk _ _ :: a, h => by
    simp only [List.cons_append, freeInMatches, List.mem_append] at h ⊢
    exact h.imp_right freeIn_append_left

/-- **The form a specification is cut from tracks each of its descendants**
(`Specification.feedForm`, renamed apart as `Specification.feeds` cuts it),
on every graph that holds the givens the descendant uses: for a
specification whose descendants are well formed, and whose placed form's
are. -/
theorem Specification.feedForm_tracks {s d : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hp : ∀ d ∈ s.placeGivens.descendants, WellFormed d) (hd : d ∈ s.descendants) :
    ∃ d' ∈ (withDistinctLabels s.feedForm).descendants, Tracks (fun g env => ∀ l ∈ d.usedGiven, g.has env l = true) d d' := by
  have h0 := hwf _ (mem_descendants (mem_paths.mpr (.inl rfl)))
  simp only [List.append_nil] at h0
  obtain ⟨dQ, hdQ, t1⟩ := s.place_tracks hd (hwf d hd) (fun g env => ∀ l ∈ d.usedGiven, g.has env l = true)
  obtain ⟨dP, hdP, t2⟩ := s.place.liftGivens_tracks (wellFormed_place h0) hdQ
  have hwC := withDistinctLabels_descendants_wellFormed hp
  obtain ⟨dC, hdC, t3⟩ := withDistinctLabels_tracks hp hdP (fun g env => ∀ l ∈ d.usedGiven, g.has env l = true)
  obtain ⟨dF, hdF, t4⟩ := (withDistinctLabels s.placeGivens).collapse_tracks hdC (hwC dC hdC)
    (withDistinctLabels_distinct _ dC hdC) (fun g env => ∀ l ∈ d.usedGiven, g.has env l = true)
  obtain ⟨dW, hdW, t5⟩ := withDistinctLabels_tracks (Specification.collapsed_wellFormed hp) hdF
    (fun g env => ∀ l ∈ d.usedGiven, g.has env l = true)
  refine ⟨dW, hdW, ((t1.trans (t2.mono fun g env h l hl hf => h l ?_)).trans t3).trans t4 |>.trans t5⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hd
  simp only [Specification.place, paths_placeLevel] at hl hf
  exact List.mem_filter.mpr ⟨hl, List.contains_iff_mem.mpr (freeIn_append_left (freeIn_paths hf))⟩
