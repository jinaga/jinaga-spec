import JinagaSpec.Walk
import JinagaSpec.Proofs.Defer

/-!
# The walk makes `buildFeeds`' feeds, and enters no branch that yields none

`walkFeeds_eq`: the walk (`Walk.lean`) makes the feeds `buildFeeds` makes,
in the same order. `levelWalk_ne_nil` and `negWalk_ne_nil`: a walk yields a
feed exactly when its test holds, so each branch the walk enters yields one.
Both rest on one fact about `buildFeeds`' walk (`levelWalk_eq`,
`negWalk_eq`): some feed of a branch walks a successor edge exactly when
the partial feed it starts from does, or something the branch adds does,
which reads the specification alone (`deepWalks`, `projectionGrows`).
-/
namespace JinagaSpec

theorem walksSuccessor_append (a b : List Match) :
    walksSuccessor (a ++ b) = (walksSuccessor a || walksSuccessor b) := List.any_append ..

/-- A filter is an existential condition, not a path condition. -/
theorem walksSuccessor_addLast (ms : List Match) :
    ∀ Q, walksSuccessor (addLast (.existential false ms) Q) = walksSuccessor Q
  | [] => rfl
  | [.mk u cs] => by simp [addLast, Match.addCondition, walksSuccessor, Match.conditions]
  | m :: m' :: rest => by
    have ih := walksSuccessor_addLast ms (m' :: rest)
    rw [show addLast _ (m :: m' :: rest) = m :: addLast (.existential false ms) (m' :: rest) from rfl]
    unfold walksSuccessor at ih ⊢
    rw [List.any_cons, ih]; rfl

theorem deepWalks_eq (ms : List Match) :
    deepWalks ms = (walksSuccessor (level ms) || (negativesOf ms).any deepWalks) := by
  rw [deepWalks, Bool.eq_iff_iff]; simp

theorem deepWalks_append (a b : List Match) : deepWalks (a ++ b) = (deepWalks a || deepWalks b) := by
  simp only [deepWalks_eq, level_append, negativesOf_append, walksSuccessor_append, List.any_append]
  cases walksSuccessor (level a) <;> cases walksSuccessor (level b) <;> simp

theorem filter_cons' (E : List Match) (L : List (List Match)) :
    (E :: L).filter walksSuccessor = (if walksSuccessor E then [E] else []) ++ L.filter walksSuccessor := by
  cases h : walksSuccessor E <;> simp [h]

theorem any_attach_congr {α : Type} {l : List α} {f : {x // x ∈ l} → Bool} {g : α → Bool}
    (h : ∀ x (hx : x ∈ l), f ⟨x, hx⟩ = g x) : l.attach.any f = l.any g := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨⟨x, hx⟩, _, e⟩ => ⟨x, hx, h x hx ▸ e⟩, fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, List.mem_attach _ _, (h x hx).symm ▸ e⟩⟩

/-- A branch's test reads what its feeds walk: the branch is entered when it
yields a feed, and only then. -/
theorem ite_filter {c : Bool} {X Y : List (List Match)} (hX : c = true → X = Y.filter walksSuccessor)
    (hY : Y.any walksSuccessor = c) : (if c then X else []) = Y.filter walksSuccessor := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (List.filter_eq_nil_iff.2 fun F hF h => by simp_all [List.any_eq_false]).symm
  · exact hX rfl

/-- What a list of branches adds, each tested with `c`, when `c` is already
known to hold of what the walk has. -/
theorem any_or_absorb {α : Type} (l : List α) (c : Bool) (g : α → Bool) :
    (c || l.any fun x => c || g x) = (c || l.any g) := by
  cases c <;> simp

mutual
  /-- **The walk of a level** yields the feeds of `levelFeeds` that walk a
  successor edge, given that its continuation `k'` yields those of `k`, and
  `kg` says whether `k` adds one. Some feed of `levelFeeds` walks one exactly
  when the partial feed does, or `k` adds one, or the level does. -/
  theorem levelWalk_eq (k k' : List Match → List (List Match)) (kg : Bool)
      (hk : ∀ Q, k' Q = (k Q).filter walksSuccessor) (hg : ∀ Q, (k Q).any walksSuccessor = (walksSuccessor Q || kg)) :
      ∀ P ms, levelWalk k' kg P ms = (levelFeeds k P ms).filter walksSuccessor ∧
        (levelFeeds k P ms).any walksSuccessor = (walksSuccessor P || kg || deepWalks ms)
    | P, [] => by simp [levelWalk, levelFeeds, hk, hg, deepWalks_eq, level, negativesOf, flatten, flattenMatches, walksSuccessor]
    | P, m :: rest => by
      have ih := fun Q => levelWalk_eq k k' kg hk hg Q rest
      obtain ⟨h1, h2⟩ := negWalk_eq (fun Q => levelFeeds k Q rest) (fun Q => levelWalk k' kg Q rest)
        (kg || deepWalks rest) (fun Q => (ih Q).1) (fun Q => by rw [(ih Q).2, Bool.or_assoc]) (P ++ level [m]) (negativesOf [m])
      refine ⟨by rw [levelWalk, levelFeeds, h1], ?_⟩
      rw [levelFeeds, h2, walksSuccessor_append, show m :: rest = [m] ++ rest from rfl, deepWalks_append,
        deepWalks_eq [m]]
      cases walksSuccessor P <;> cases kg <;> cases deepWalks rest <;> simp
  termination_by _ ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  /-- **The walk of negative conditions**, as `levelWalk_eq`: some feed of
  `negFeeds` walks a successor edge exactly when the partial feed does, or
  `k` adds one, or the level of one of the conditions does, at any depth. -/
  theorem negWalk_eq (k k' : List Match → List (List Match)) (kg : Bool)
      (hk : ∀ Q, k' Q = (k Q).filter walksSuccessor) (hg : ∀ Q, (k Q).any walksSuccessor = (walksSuccessor Q || kg)) :
      ∀ Q negs, negWalk k' kg Q negs = (negFeeds k Q negs).filter walksSuccessor ∧
        (negFeeds k Q negs).any walksSuccessor = (walksSuccessor Q || kg || negs.any deepWalks)
    | Q, [] => by simp [negWalk, negFeeds, hk, hg]
    | Q, ns :: rest => by
      have ihr := fun Q => negWalk_eq k k' kg hk hg Q rest
      have ihl := fun ns' (_ : ns' ∈ negativesOf ns) =>
        levelWalk_eq (fun Q' => negFeeds k Q' rest) (fun Q' => negWalk k' kg Q' rest) (kg || rest.any deepWalks)
          (fun Q' => (ihr Q').1) (fun Q' => by rw [(ihr Q').2, Bool.or_assoc]) (Q ++ level ns) ns'
      have hf := ihr (addLast (.existential false (level ns)) Q)
      rw [walksSuccessor_addLast] at hf
      constructor
      · rw [negWalk, negFeeds, filter_cons', List.filter_append, List.filter_flatMap,
          ite_filter (fun _ => hf.1) (by rw [hf.2, Bool.or_assoc])]
        refine congrArg (_ ++ ·) (congrArg (_ ++ ·) (congrArg (List.flatMap · _) (funext fun ⟨ns', h⟩ =>
          ite_filter (fun _ => (ihl ns' h).1) ?_)))
        rw [(ihl ns' h).2]
      · have hY : ((negativesOf ns).attach.flatMap fun ⟨ns', _⟩ =>
            levelFeeds (fun Q' => negFeeds k Q' rest) (Q ++ level ns) ns').any walksSuccessor =
            (negativesOf ns).any fun ns' => walksSuccessor (Q ++ level ns) || (kg || rest.any deepWalks) || deepWalks ns' := by
          rw [List.any_flatMap]; exact any_attach_congr fun ns' h => (ihl ns' h).2
        rw [negFeeds, List.any_cons, List.any_append, hY, hf.2, List.any_cons, deepWalks_eq ns, walksSuccessor_append]
        generalize walksSuccessor Q = a, walksSuccessor (level ns) = b, rest.any deepWalks = r
        cases a <;> cases b <;> cases kg <;> cases r <;> simp
  termination_by _ negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

/-- **The walk of a projection** yields the feeds of `projectionFeeds` that
walk a successor edge. Some feed of `projectionFeeds` walks one exactly when
the positive feed does, or a child specification, at any depth, adds one. -/
theorem projectionWalk_eq : ∀ p P, projectionWalk p P = (projectionFeeds p P).filter walksSuccessor ∧
    (projectionFeeds p P).any walksSuccessor = (walksSuccessor P || projectionGrows p)
  | p, P => by
    have ih := fun c (_ : c ∈ p.children) => levelWalk_eq (projectionFeeds c.2) (projectionWalk c.2)
      (projectionGrows c.2) (fun Q => (projectionWalk_eq c.2 Q).1) (fun Q => (projectionWalk_eq c.2 Q).2) P c.1
    constructor
    · rw [projectionWalk, projectionFeeds, filter_cons', List.filter_flatMap]
      refine congrArg (_ ++ ·) (congrArg (List.flatMap · _) (funext fun ⟨c, h⟩ => ite_filter (fun _ => (ih c h).1) ?_))
      rw [(ih c h).2]
      cases walksSuccessor P <;> cases projectionGrows c.2 <;> cases deepWalks c.1 <;> rfl
    · rw [projectionFeeds, List.any_cons, List.any_flatMap, any_attach_congr fun c h => (ih c h).2, projectionGrows,
        any_attach_congr (g := fun c => deepWalks c.1 || projectionGrows c.2) fun _ _ => rfl]
      cases walksSuccessor P <;> simp [Bool.or_comm]
termination_by p => sizeOf p
decreasing_by all_goals exact Projection.sizeOf_children ‹_›

/-- **The walk makes `buildFeeds`' feeds**, in the same order: those of the
partial feeds `buildFeeds` builds that it keeps. -/
theorem walkFeeds_eq (s : Specification) : walkFeeds s = buildFeeds s := by
  rw [walkFeeds, walk, buildFeeds, feedsOf, List.filter_map, (levelWalk_eq _ _ _ (fun Q => (projectionWalk_eq _ Q).1)
    (fun Q => (projectionWalk_eq _ Q).2) [] s.matchList).1]
  rfl

/-- **The walk of a level yields a feed exactly when its test holds**: the
partial feed walks a successor edge, or what follows does, or the level
does. So the walk enters a level, and the branches `negWalk` and
`projectionWalk` test the same way, only when it yields a feed. -/
theorem levelWalk_ne_nil {k k' : List Match → List (List Match)} {kg : Bool}
    (hk : ∀ Q, k' Q = (k Q).filter walksSuccessor) (hg : ∀ Q, (k Q).any walksSuccessor = (walksSuccessor Q || kg))
    (P ms : List Match) : levelWalk k' kg P ms ≠ [] ↔ (walksSuccessor P || kg || deepWalks ms) = true := by
  obtain ⟨h1, h2⟩ := levelWalk_eq k k' kg hk hg P ms
  rw [h1, ← h2, ne_eq, List.filter_eq_nil_iff, List.any_eq_true]; simp

/-- **The walk of negative conditions yields a feed exactly when its test
holds**, as `levelWalk_ne_nil`. -/
theorem negWalk_ne_nil {k k' : List Match → List (List Match)} {kg : Bool}
    (hk : ∀ Q, k' Q = (k Q).filter walksSuccessor) (hg : ∀ Q, (k Q).any walksSuccessor = (walksSuccessor Q || kg))
    (Q : List Match) (negs : List (List Match)) :
    negWalk k' kg Q negs ≠ [] ↔ (walksSuccessor Q || kg || negs.any deepWalks) = true := by
  obtain ⟨h1, h2⟩ := negWalk_eq k k' kg hk hg Q negs
  rw [h1, ← h2, ne_eq, List.filter_eq_nil_iff, List.any_eq_true]; simp

end JinagaSpec
