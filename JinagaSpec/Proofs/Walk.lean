import JinagaSpec.Walk
import JinagaSpec.Proofs.Feeds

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

/-- What a cut holds walks a successor edge only if the feed so far does:
its base, and what each condition it restored added. -/
def Cut.WalksIn (c : Cut) (Q : List Match) : Prop :=
  (walksSuccessor c.base → walksSuccessor Q) ∧
    (∀ s ∈ c.states, ∀ ms, s.2.2 = some ms → walksSuccessor ms → walksSuccessor Q) ∧
    ∀ seed, walksSuccessor (c.baseOf seed) → walksSuccessor Q

theorem walksSuccessor_foldl_state : ∀ (sts : List (Name × List Match × Option (List Match))) (L : List Match),
    walksSuccessor (sts.foldl Cut.state L) →
      walksSuccessor L ∨ ∃ s ∈ sts, ∃ ms, s.2.2 = some ms ∧ walksSuccessor ms
  | [], _, h => .inl h
  | (x, ns, st) :: sts, L, h => by
    rcases walksSuccessor_foldl_state sts _ h with h | ⟨s, hs, h⟩
    · cases st with
      | none => exact .inl (by rwa [Cut.state, walksSuccessor_addLast] at h)
      | some ms =>
        rw [Cut.state, walksSuccessor_append, Bool.or_eq_true] at h
        exact h.imp id fun h => ⟨_, List.mem_cons_self .., ms, rfl, h⟩
    · exact .inr ⟨s, List.mem_cons_of_mem _ hs, h⟩

theorem Cut.WalksIn.feed {c : Cut} {Q : List Match} (h : c.WalksIn Q) (hc : walksSuccessor c.feed) :
    walksSuccessor Q := by
  rcases walksSuccessor_foldl_state _ _ hc with hb | ⟨s, hs, ms, he, hw⟩
  · exact h.1 hb
  · exact h.2.1 s (List.mem_filter.mp hs).1 ms he hw

theorem Cut.WalksIn.ownFeed {c : Cut} {Q : List Match} (h : c.WalksIn Q) (N : List Match)
    (hc : walksSuccessor (c.ownFeed N)) : walksSuccessor Q := by
  rcases walksSuccessor_foldl_state _ _ hc with hb | ⟨s, hs, ms, he, hw⟩
  · exact h.2.2 _ hb
  · exact h.2.1 s (List.mem_filter.mp hs).1 ms he hw

theorem Cut.WalksIn.next {c : Cut} {Q Q' : List Match} (h : c.WalksIn Q) (hQ : walksSuccessor Q → walksSuccessor Q')
    (ns : List Match) {st : Option (List Match)} (hst : ∀ ms, st = some ms → walksSuccessor ms → walksSuccessor Q') :
    (c.next ns st).WalksIn Q' := by
  refine ⟨fun hb => hQ (h.1 hb), fun s hs ms he hw => ?_, fun seed hb => hQ (h.2.2 seed hb)⟩
  rcases List.mem_append.mp hs with hs | hs
  · exact hQ (h.2.1 s hs ms he hw)
  · simp at hs; subst hs; exact hst ms he hw

/-- What the excluding feed holds before its level walks a successor edge
only if the feed so far does. -/
theorem Cut.WalksIn.cut {c : Cut} {Q : List Match} (h : c.WalksIn Q) (dep : Cutting) (N : List Match) :
    walksSuccessor (cutAt dep c Q N) → walksSuccessor Q := by
  cases dep
  · exact id
  · exact h.feed
  · exact h.ownFeed N

theorem walksSuccessor_of_sub {a b : List Match} (h : ∀ x ∈ a, x ∈ b) (ha : walksSuccessor a) : walksSuccessor b := by
  obtain ⟨x, hx, e⟩ := List.any_eq_true.mp ha
  exact List.any_eq_true.mpr ⟨x, h x hx, e⟩

mutual
  /-- **The walk of a level** yields the feeds of `levelFeeds` that walk a
  successor edge, given that its continuation `k'` yields those of `k`, and
  `kg` says whether `k` adds one, on each feed it is handed. Some feed of
  `levelFeeds` walks one exactly when the partial feed does, or `k` adds
  one, or the level does. -/
  theorem levelWalk_eq (dep : Cutting) (k k' : List Match → List (List Match)) (kg : Bool) :
      ∀ X P before ms, (walksSuccessor X → walksSuccessor P) →
        (∀ Q, (walksSuccessor P → walksSuccessor Q) →
          k' Q = (k Q).filter walksSuccessor ∧ (k Q).any walksSuccessor = (walksSuccessor Q || kg)) →
        levelWalk dep k' kg X P before ms = (levelFeeds dep k X P before ms).filter walksSuccessor ∧
          (levelFeeds dep k X P before ms).any walksSuccessor = (walksSuccessor P || kg || deepWalks ms)
    | X, P, before, [], _, hk => by
      obtain ⟨h1, h2⟩ := hk P id
      simp [levelWalk, levelFeeds, h1, h2, deepWalks_eq, level, negativesOf, flatten, flattenMatches, walksSuccessor]
    | X, P, before, m :: rest, hX, hk => by
      have hP : walksSuccessor P → walksSuccessor (P ++ level [m]) := fun h => by
        rw [walksSuccessor_append, h]; rfl
      obtain ⟨h1, h2⟩ := negWalk_eq dep (fun Q => levelFeeds dep k X Q (before ++ [m]) rest)
        (fun Q => levelWalk dep k' kg X Q (before ++ [m]) rest) (kg || deepWalks rest)
        (Cut.unit X P before m)
        (P ++ level [m]) (negativesOf [m])
        (have hb : ∀ seed, walksSuccessor ((Cut.unit X P before m).baseOf seed) → walksSuccessor (P ++ level [m]) :=
          fun seed h => by
            simp only [Cut.unit, walksSuccessor_append, Bool.or_eq_true] at h
            rcases h with (h | h) | h
            · exact hP (hX h)
            · exact hP (walksSuccessor_of_sub (fun x hx => (List.mem_filter.mp hx).1) h)
            · rw [walksSuccessor_append, h, Bool.or_true]
         ⟨hb m, by simp [Cut.unit], hb⟩)
        fun Q hQ => by
          obtain ⟨i1, i2⟩ := levelWalk_eq dep k k' kg X Q (before ++ [m]) rest (fun h => hQ (hP (hX h)))
            fun Q' hQ' => hk Q' fun h => hQ' (hQ (hP h))
          exact ⟨i1, by rw [i2, Bool.or_assoc]⟩
      refine ⟨by rw [levelWalk, levelFeeds, h1], ?_⟩
      rw [levelFeeds, h2, walksSuccessor_append, show m :: rest = [m] ++ rest from rfl, deepWalks_append,
        deepWalks_eq [m]]
      cases walksSuccessor P <;> cases kg <;> cases deepWalks rest <;> simp
  termination_by _ _ _ ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  /-- **The walk of negative conditions**, as `levelWalk_eq`: some feed of
  `negFeeds` walks a successor edge exactly when the partial feed does, or
  `k` adds one, or the level of one of the conditions does, at any depth. -/
  theorem negWalk_eq (dep : Cutting) (k k' : List Match → List (List Match)) (kg : Bool) :
      ∀ c Q negs, c.WalksIn Q →
        (∀ Q', (walksSuccessor Q → walksSuccessor Q') →
          k' Q' = (k Q').filter walksSuccessor ∧ (k Q').any walksSuccessor = (walksSuccessor Q' || kg)) →
        negWalk dep k' kg c Q negs = (negFeeds dep k c Q negs).filter walksSuccessor ∧
          (negFeeds dep k c Q negs).any walksSuccessor = (walksSuccessor Q || kg || negs.any deepWalks)
    | c, Q, [], _, hk => by
      obtain ⟨h1, h2⟩ := hk Q id
      simp [negWalk, negFeeds, h1, h2]
    | c, Q, ns :: rest, hc, hk => by
      have hR : walksSuccessor Q → walksSuccessor (Q ++ level ns) := fun h => by rw [walksSuccessor_append, h]; rfl
      have hf := negWalk_eq dep k k' kg (c.next ns none) (addLast (.existential false (level ns)) Q) rest
        (hc.next (by rw [walksSuccessor_addLast]; exact id) ns (by simp))
        fun Q' hQ' => hk Q' fun h => hQ' (by rwa [walksSuccessor_addLast])
      rw [walksSuccessor_addLast] at hf
      have ihl := fun ns' (_ : ns' ∈ negativesOf ns) =>
        levelWalk_eq dep (fun Q' => negFeeds dep k (c.next ns (some (Q'.drop Q.length))) Q' rest)
          (fun Q' => negWalk dep k' kg (c.next ns (some (Q'.drop Q.length))) Q' rest) (kg || rest.any deepWalks)
          (cutAt dep c Q ns ++ level ns) (Q ++ level ns) [] ns'
          (fun h => by
            rw [walksSuccessor_append, Bool.or_eq_true] at h
            rcases h with h | h
            · exact hR (hc.cut dep ns h)
            · rw [walksSuccessor_append, h, Bool.or_true])
          fun Q' hQ' => by
            have hQQ : walksSuccessor Q → walksSuccessor Q' := fun h => hQ' (hR h)
            obtain ⟨i1, i2⟩ := negWalk_eq dep k k' kg (c.next ns (some (Q'.drop Q.length))) Q' rest
              (hc.next hQQ ns fun ms he hw => by
                cases he; exact walksSuccessor_of_sub (fun x hx => List.mem_of_mem_drop hx) hw)
              fun Q'' hQ'' => hk Q'' fun h => hQ'' (hQQ h)
            exact ⟨i1, by rw [i2, Bool.or_assoc]⟩
      constructor
      · rw [negWalk, negFeeds, filter_cons', List.filter_append, List.filter_flatMap,
          ite_filter (fun _ => hf.1) (by rw [hf.2, Bool.or_assoc])]
        refine congrArg (_ ++ ·) (congrArg (_ ++ ·) (congrArg (List.flatMap · _) (funext fun ⟨ns', h⟩ =>
          ite_filter (fun _ => (ihl ns' h).1) ?_)))
        rw [(ihl ns' h).2]
      · have hY : ((negativesOf ns).attach.flatMap fun ⟨ns', _⟩ =>
            levelFeeds dep (fun Q' => negFeeds dep k (c.next ns (some (Q'.drop Q.length))) Q' rest)
              (cutAt dep c Q ns ++ level ns) (Q ++ level ns) [] ns').any walksSuccessor =
            (negativesOf ns).any fun ns' => walksSuccessor (Q ++ level ns) || (kg || rest.any deepWalks) || deepWalks ns' := by
          rw [List.any_flatMap]; exact any_attach_congr fun ns' h => (ihl ns' h).2
        have he := hc.cut dep ns
        rw [negFeeds, List.any_cons, List.any_append, hY, hf.2, List.any_cons, deepWalks_eq ns]
        simp only [walksSuccessor_append]
        revert he
        generalize walksSuccessor (cutAt dep c Q ns) = e, walksSuccessor Q = a,
          walksSuccessor (level ns) = b, rest.any deepWalks = r
        cases e <;> cases a <;> cases b <;> cases kg <;> cases r <;> simp
  termination_by _ _ negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

/-- **The walk of a projection** yields the feeds of `projectionFeeds` that
walk a successor edge. Some feed of `projectionFeeds` walks one exactly when
the positive feed does, or a child specification, at any depth, adds one. -/
theorem projectionWalk_eq (dep : Cutting) : ∀ p P, projectionWalk dep p P = (projectionFeeds dep p P).filter walksSuccessor ∧
    (projectionFeeds dep p P).any walksSuccessor = (walksSuccessor P || projectionGrows p)
  | p, P => by
    have ih := fun c (_ : c ∈ p.children) => levelWalk_eq dep (projectionFeeds dep c.2) (projectionWalk dep c.2)
      (projectionGrows c.2) P P [] c.1 id fun Q _ => projectionWalk_eq dep c.2 Q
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

/-- **The walk makes `buildFeedsBy`' feeds**, in the same order, cut either
way: those of the partial feeds `buildFeedsBy` builds that it keeps. -/
theorem walkFeeds_eq (dep : Cutting) (s : Specification) : walkFeedsBy dep s = buildFeedsBy dep s := by
  rw [walkFeedsBy, walk, buildFeedsBy, feedsOf, List.filter_map, (levelWalk_eq dep _ _ _ [] [] [] s.matchList id
    fun Q _ => projectionWalk_eq dep _ Q).1]
  rfl

/-- **The walk of a level yields a feed exactly when its test holds**: the
partial feed walks a successor edge, or what follows does, or the level
does. So the walk enters a level, and the branches `negWalk` and
`projectionWalk` test the same way, only when it yields a feed. -/
theorem levelWalk_ne_nil {dep : Cutting} {k k' : List Match → List (List Match)} {kg : Bool} {X P before : List Match}
    (hX : walksSuccessor X → walksSuccessor P)
    (hk : ∀ Q, (walksSuccessor P → walksSuccessor Q) →
      k' Q = (k Q).filter walksSuccessor ∧ (k Q).any walksSuccessor = (walksSuccessor Q || kg))
    (ms : List Match) : levelWalk dep k' kg X P before ms ≠ [] ↔ (walksSuccessor P || kg || deepWalks ms) = true := by
  obtain ⟨h1, h2⟩ := levelWalk_eq dep k k' kg X P before ms hX hk
  rw [h1, ← h2, ne_eq, List.filter_eq_nil_iff, List.any_eq_true]; simp

/-- **The walk of negative conditions yields a feed exactly when its test
holds**, as `levelWalk_ne_nil`. -/
theorem negWalk_ne_nil {dep : Cutting} {k k' : List Match → List (List Match)} {kg : Bool} {c : Cut} {Q : List Match}
    (hc : c.WalksIn Q)
    (hk : ∀ Q', (walksSuccessor Q → walksSuccessor Q') →
      k' Q' = (k Q').filter walksSuccessor ∧ (k Q').any walksSuccessor = (walksSuccessor Q' || kg))
    (negs : List (List Match)) :
    negWalk dep k' kg c Q negs ≠ [] ↔ (walksSuccessor Q || kg || negs.any deepWalks) = true := by
  obtain ⟨h1, h2⟩ := negWalk_eq dep k k' kg c Q negs hc hk
  rw [h1, ← h2, ne_eq, List.filter_eq_nil_iff, List.any_eq_true]; simp

end JinagaSpec
