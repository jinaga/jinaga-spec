import JinagaSpec.Proofs.Defer

/-!
# What the walk hands on, and what it emits

The walk of a level (`levelFeeds`) emits excluding feeds along the way and
hands each feed that completes the level to its continuation. Which feeds
complete it does not depend on the cut (`levelComp`, `negComp`): a unit's
conditions are each filtered or restored, whatever the cut. So a walk's feeds
are those it emits with no continuation, and those its continuation makes of
each completion (`levelFeeds_mem`, `negFeeds_mem`), for any cut.
-/
namespace JinagaSpec

theorem addLast_append (c : Condition) : ∀ (P Q : List Match), Q ≠ [] → addLast c (P ++ Q) = P ++ addLast c Q
  | [], _, _ => rfl
  | [m], m' :: Q, _ => rfl
  | m :: m'' :: P, Q, h => by
    rw [List.cons_append, List.cons_append, show addLast c (m :: m'' :: (P ++ Q)) = m :: addLast c (m'' :: (P ++ Q)) from rfl,
      ← List.cons_append, addLast_append c (m'' :: P) Q h]; rfl

theorem addLast_ne_nil (c : Condition) : ∀ {Q : List Match}, Q ≠ [] → addLast c Q ≠ []
  | [m], _ => by simp [addLast]
  | m :: m' :: Q, _ => by simp [addLast]

mutual
  /-- The partial feeds the walk of a level hands on, each as what it adds
  after the feed it started from: each unit filtered by or restored through
  each of its negative conditions. -/
  def levelComp : List Match → List (List Match)
    | [] => [[]]
    | m :: rest => (negComp (level [m]) (negativesOf [m])).flatMap fun B => (levelComp rest).map (B ++ ·)
  termination_by ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  /-- The partial feeds the walk of a unit's negative conditions `negs` hands
  on, from `Q`. -/
  def negComp (Q : List Match) : List (List Match) → List (List Match)
    | [] => [Q]
    | ns :: rest => negComp (addLast (.existential false (level ns)) Q) rest ++
      (negativesOf ns).attach.flatMap fun ⟨ns', _⟩ => (levelComp ns').flatMap fun B => negComp (Q ++ level ns ++ B) rest
  termination_by negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

mutual
  /-- **A walk's feeds are those it emits and those its continuation makes of
  what it hands on.** -/
  theorem levelFeeds_mem (dep : Cutting) (k : List Match → List (List Match)) :
      ∀ (X P before ms F : List Match), F ∈ levelFeeds dep k X P before ms ↔
        F ∈ levelFeeds dep (fun _ => []) X P before ms ∨ ∃ B ∈ levelComp ms, F ∈ k (P ++ B)
    | X, P, before, [], F => by simp [levelFeeds, levelComp]
    | X, P, before, m :: rest, F => by
      have hn := negFeeds_mem dep (fun Q => levelFeeds dep k X Q (before ++ [m]) rest) (Cut.unit dep.purges X P (dep.hostsOf before) m (dep.hostOf before m)) P
        (level [m]) (negativesOf [m]) (level_ne_nil m) F
      have hn' := negFeeds_mem dep (fun Q => levelFeeds dep (fun _ => []) X Q (before ++ [m]) rest)
        (Cut.unit dep.purges X P (dep.hostsOf before) m (dep.hostOf before m)) P (level [m]) (negativesOf [m]) (level_ne_nil m) F
      simp only [levelFeeds, levelComp, List.mem_flatMap, List.mem_map] at hn hn' ⊢
      rw [hn, hn']
      constructor
      · rintro (h | ⟨B, hB, h⟩)
        · exact .inl (.inl h)
        · rcases (levelFeeds_mem dep k X (P ++ B) _ rest F).1 h with h | ⟨B', hB', h⟩
          · exact .inl (.inr ⟨B, hB, h⟩)
          · exact .inr ⟨B ++ B', ⟨B, hB, B', hB', rfl⟩, by rwa [← List.append_assoc]⟩
      · rintro ((h | ⟨B, hB, h⟩) | ⟨_, ⟨B, hB, B', hB', rfl⟩, h⟩)
        · exact .inl h
        · exact .inr ⟨B, hB, (levelFeeds_mem dep k X (P ++ B) _ rest F).2 (.inl h)⟩
        · exact .inr ⟨B, hB, (levelFeeds_mem dep k X (P ++ B) _ rest F).2 (.inr ⟨B', hB', by rwa [List.append_assoc]⟩)⟩
  termination_by _ _ _ ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  theorem negFeeds_mem (dep : Cutting) (k : List Match → List (List Match)) :
      ∀ (c : Cut) (P Q : List Match) (negs : List (List Match)), Q ≠ [] → ∀ F, F ∈ negFeeds dep k c (P ++ Q) negs ↔
        F ∈ negFeeds dep (fun _ => []) c (P ++ Q) negs ∨ ∃ Q' ∈ negComp Q negs, F ∈ k (P ++ Q')
    | c, P, Q, [], _, F => by simp [negFeeds, negComp]
    | c, P, Q, ns :: rest, hQ, F => by
      have hl : ∀ ns' ∈ negativesOf ns, ∀ k' : List Match → List (List Match),
          (F ∈ levelFeeds dep (fun Q' => negFeeds dep k' (c.next ns (some (Q'.drop (P ++ Q).length))) Q' rest)
              (cutAt dep c (P ++ Q) ns ++ level ns) (P ++ Q ++ level ns) [] ns' ↔
            F ∈ levelFeeds dep (fun _ => []) (cutAt dep c (P ++ Q) ns ++ level ns) (P ++ Q ++ level ns) [] ns' ∨
              ∃ B ∈ levelComp ns', F ∈ negFeeds dep k' (c.next ns (some (level ns ++ B))) (P ++ (Q ++ level ns ++ B)) rest) :=
        fun ns' _ k' => by
          rw [levelFeeds_mem dep _ _ _ _ ns' F]
          have hd : ∀ B, (P ++ (Q ++ (level ns ++ B))).drop (P ++ Q).length = level ns ++ B := fun B => by
            rw [← List.append_assoc, List.drop_left]
          simp only [List.append_assoc, hd]
      have hB : ∀ B, Q ++ level ns ++ B ≠ [] := fun B => by simp [hQ]
      have hk0 : ∀ c' Q', Q' ≠ [] → ∀ k' : List Match → List (List Match),
          (F ∈ negFeeds dep k' c' (P ++ Q') rest ↔
            F ∈ negFeeds dep (fun _ => []) c' (P ++ Q') rest ∨ ∃ Q'' ∈ negComp Q' rest, F ∈ k' (P ++ Q'')) :=
        fun c' Q' hQ' k' => negFeeds_mem dep k' c' P Q' rest hQ' F
      simp only [negFeeds, negComp, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
        Subtype.exists]
      rw [addLast_append _ _ _ hQ, hk0 _ _ (addLast_ne_nil _ hQ) k]
      constructor
      · rintro (h | (h | ⟨Q', hQ', h⟩) | ⟨ns', hns', h⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr (.inl h))
        · exact .inr ⟨Q', .inl hQ', h⟩
        · rcases (hl ns' hns' k).1 h with h | ⟨B, hB', h⟩
          · exact .inl (.inr (.inr ⟨ns', hns', (hl ns' hns' _).2 (.inl h)⟩))
          · rcases (hk0 _ _ (hB B) k).1 h with h | ⟨Q', hQ', h⟩
            · exact .inl (.inr (.inr ⟨ns', hns', (hl ns' hns' _).2 (.inr ⟨B, hB', h⟩)⟩))
            · exact .inr ⟨Q', .inr ⟨ns', hns', B, hB', hQ'⟩, h⟩
      · rintro ((h | (h | ⟨ns', hns', h⟩)) | ⟨Q', (hQ' | ⟨ns', hns', B, hB', hQ'⟩), h⟩)
        · exact .inl h
        · exact .inr (.inl (.inl h))
        · refine .inr (.inr ⟨ns', hns', (hl ns' hns' k).2 ?_⟩)
          rcases (hl ns' hns' _).1 h with h | ⟨B, hB', h⟩
          · exact .inl h
          · exact .inr ⟨B, hB', (hk0 _ _ (hB B) k).2 (.inl h)⟩
        · exact .inr (.inl (.inr ⟨Q', hQ', h⟩))
        · exact .inr (.inr ⟨ns', hns', (hl ns' hns' k).2 (.inr ⟨B, hB', (hk0 _ _ (hB B) k).2 (.inr ⟨Q', hQ', h⟩)⟩)⟩)
  termination_by _ _ _ negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end


/-! ## The walk, written out -/

/-- A state a negative condition can be walked in: filtered (`none`), or
restored through one of its negative conditions, with what that adds. -/
def StateOf (ns : List Match) (st : Option (List Match)) : Prop :=
  st = none ∨ ∃ ns' ∈ negativesOf ns, ∃ B ∈ levelComp ns', st = some (level ns ++ B)

/-- Each condition walked, with a state it can be walked in. -/
def Walked (hist : List (List Match × Option (List Match))) : Prop := ∀ p ∈ hist, StateOf p.1 p.2

/-- A partial feed after one condition, in a state. -/
def Cut.applyState (Q : List Match) : List Match × Option (List Match) → List Match
  | (ns, none) => addLast (.existential false (level ns)) Q
  | (_, some f) => Q ++ f

/-- The cut after the conditions `hist` are walked. -/
def walkCut (c : Cut) (hist : List (List Match × Option (List Match))) : Cut := hist.foldl (fun c p => c.next p.1 p.2) c

/-- The partial feed after the conditions `hist` are walked. -/
def walkQ (Q : List Match) (hist : List (List Match × Option (List Match))) : List Match := hist.foldl Cut.applyState Q

theorem walkQ_ne_nil : ∀ {Q : List Match} (hist : List (List Match × Option (List Match))), Q ≠ [] → walkQ Q hist ≠ []
  | _, [], h => h
  | Q, (ns, none) :: hist, h => walkQ_ne_nil (Q := addLast _ Q) hist (addLast_ne_nil _ h)
  | Q, (ns, some f) :: hist, h => walkQ_ne_nil (Q := Q ++ f) hist (by simp [h])

theorem walkQ_append (P : List Match) : ∀ {Q : List Match} (hist : List (List Match × Option (List Match))), Q ≠ [] →
    walkQ (P ++ Q) hist = P ++ walkQ Q hist
  | _, [], _ => rfl
  | Q, (ns, none) :: hist, h => by
    rw [walkQ, List.foldl_cons, Cut.applyState, addLast_append _ _ _ h]; exact walkQ_append P hist (addLast_ne_nil _ h)
  | Q, (ns, some f) :: hist, h => by
    rw [walkQ, List.foldl_cons, Cut.applyState, List.append_assoc]; exact walkQ_append P hist (by simp [h])

/-- **What the walk of a unit's conditions hands on**: the partial feed after
each condition is walked in some state. -/
theorem mem_negComp : ∀ (Q : List Match) (negs : List (List Match)) (Q' : List Match),
    Q' ∈ negComp Q negs ↔ ∃ hist, negs = hist.map (·.1) ∧ Walked hist ∧ Q' = walkQ Q hist
  | Q, [], Q' => by
    simp only [negComp, List.mem_singleton]
    exact ⟨fun h => ⟨[], rfl, nofun, h⟩, fun ⟨hist, he, _, h⟩ => by
      cases hist with
      | nil => exact h
      | cons => simp at he⟩
  | Q, ns :: rest, Q' => by
    rw [negComp]
    simp only [List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, mem_negComp _ rest]
    constructor
    · rintro (⟨hist, rfl, hw, rfl⟩ | ⟨ns', hns', B, hB, hist, rfl, hw, rfl⟩)
      · exact ⟨(ns, none) :: hist, rfl, fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ .inl rfl) (hw p), rfl⟩
      · exact ⟨(ns, some (level ns ++ B)) :: hist, rfl, fun p hp => (List.mem_cons.1 hp).elim
          (fun e => e ▸ .inr ⟨ns', hns', B, hB, rfl⟩) (hw p), by simp [walkQ, Cut.applyState]⟩
    · rintro ⟨_ | ⟨⟨ns0, st⟩, hist⟩, he, hw, rfl⟩
      · simp at he
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have h0 : StateOf ns st := hw _ (List.mem_cons_self ..)
      rcases h0 with rfl | ⟨ns', hns', B, hB, rfl⟩
      · exact .inl ⟨hist, rfl, fun p hp => hw p (List.mem_cons_of_mem _ hp), rfl⟩
      · exact .inr ⟨ns', hns', B, hB, hist, rfl, fun p hp => hw p (List.mem_cons_of_mem _ hp), by
          simp [walkQ, Cut.applyState]⟩

/-- The partial feeds a unit hands on: its level, each of its negative
conditions walked in some state. -/
abbrev unitComp (m : Match) : List (List Match) := negComp (level [m]) (negativesOf [m])

/-- **What the walk of a level hands on**: what each unit hands on, in order. -/
theorem mem_levelComp : ∀ (ms B : List Match),
    B ∈ levelComp ms ↔ ∃ Bs : List (Match × List Match), ms = Bs.map (·.1) ∧ (∀ p ∈ Bs, p.2 ∈ unitComp p.1) ∧
      B = (Bs.map (·.2)).flatten
  | [], B => by
    simp only [levelComp, List.mem_singleton]
    exact ⟨fun h => ⟨[], rfl, nofun, h⟩, fun ⟨Bs, he, _, h⟩ => by
      cases Bs with
      | nil => exact h
      | cons => simp at he⟩
  | m :: rest, B => by
    rw [levelComp]
    simp only [List.mem_flatMap, List.mem_map, mem_levelComp rest]
    constructor
    · rintro ⟨B0, hB0, _, ⟨Bs, rfl, hw, rfl⟩, rfl⟩
      exact ⟨(m, B0) :: Bs, rfl, fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ hB0) (hw p), rfl⟩
    · rintro ⟨_ | ⟨⟨m0, B0⟩, Bs⟩, he, hw, rfl⟩
      · simp at he
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨B0, hw _ (List.mem_cons_self ..), _, ⟨Bs, rfl, fun p hp => hw p (List.mem_cons_of_mem _ hp), rfl⟩, rfl⟩

/-- **The excluding feeds of a unit's conditions, cut at what each depends
on**: at a condition `ns`, after those before it are walked in some state,
the cut's feed then the condition's level; and the excluding feeds of the
restoration through a negative condition of `ns`, whose context that is. -/
theorem mem_negFeeds_dep {dep : Cutting} : ∀ (c : Cut) (Q : List Match) (negs : List (List Match)), Q ≠ [] → ∀ F : List Match,
    F ∈ negFeeds dep (fun _ => []) c Q negs ↔ ∃ hist ns post, negs = hist.map (·.1) ++ ns :: post ∧ Walked hist ∧
      (F = cutAt dep (walkCut c hist) (walkQ Q hist) ns ++ level ns ∨ ∃ ns' ∈ negativesOf ns,
        F ∈ levelFeeds dep (fun _ => []) (cutAt dep (walkCut c hist) (walkQ Q hist) ns ++ level ns) (walkQ Q hist ++ level ns) [] ns')
  | c, Q, [], _, F => by simp [negFeeds]
  | c, Q, ns :: rest, hQ, F => by
    have hl : ∀ ns' ∈ negativesOf ns,
        (F ∈ levelFeeds dep (fun Q' => negFeeds dep (fun _ => []) (c.next ns (some (Q'.drop Q.length))) Q' rest)
            (cutAt dep c Q ns ++ level ns) (Q ++ level ns) [] ns' ↔
          F ∈ levelFeeds dep (fun _ => []) (cutAt dep c Q ns ++ level ns) (Q ++ level ns) [] ns' ∨
            ∃ B ∈ levelComp ns', F ∈ negFeeds dep (fun _ => []) (c.next ns (some (level ns ++ B))) (Q ++ level ns ++ B) rest) :=
      fun ns' _ => by
        rw [levelFeeds_mem dep _ _ _ _ ns' F]
        have hd : ∀ B, (Q ++ level ns ++ B).drop Q.length = level ns ++ B := fun B => by
          rw [List.append_assoc, List.drop_left]
        simp only [hd]
    have ih := fun c' Q' (hQ' : Q' ≠ []) => mem_negFeeds_dep (dep := dep) c' Q' rest hQ' F
    rw [negFeeds_cons]
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro (rfl | h | ⟨ns', hns', h⟩)
      · exact ⟨[], ns, rest, rfl, nofun, .inl rfl⟩
      · obtain ⟨hist, ns0, post, he, hw, h⟩ := (ih _ _ (addLast_ne_nil _ hQ)).1 h
        exact ⟨(ns, none) :: hist, ns0, post, by rw [he]; rfl,
          fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ .inl rfl) (hw p), h⟩
      · rcases (hl ns' hns').1 h with h | ⟨B, hB, h⟩
        · exact ⟨[], ns, rest, rfl, nofun, .inr ⟨ns', hns', h⟩⟩
        · obtain ⟨hist, ns0, post, he, hw, h⟩ := (ih _ _ (by simp [hQ])).1 h
          exact ⟨(ns, some (level ns ++ B)) :: hist, ns0, post, by rw [he]; rfl,
            fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ .inr ⟨ns', hns', B, hB, rfl⟩) (hw p),
            by simpa [walkQ, walkCut, Cut.applyState, List.append_assoc] using h⟩
    · rintro ⟨_ | ⟨⟨ns1, st⟩, hist⟩, ns0, post, he, hw, h⟩
      · simp only [List.map_nil, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rcases h with rfl | ⟨ns', hns', h⟩
        · exact .inl rfl
        · exact .inr (.inr ⟨ns', hns', (hl ns' hns').2 (.inl h)⟩)
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hw' : Walked hist := fun p hp => hw p (List.mem_cons_of_mem _ hp)
      have h0 : StateOf ns st := hw _ (List.mem_cons_self ..)
      rcases h0 with rfl | ⟨ns', hns', B, hB, rfl⟩
      · exact .inr (.inl ((ih _ _ (addLast_ne_nil _ hQ)).2 ⟨hist, ns0, post, he, hw', h⟩))
      · exact .inr (.inr ⟨ns', hns', (hl ns' hns').2 (.inr ⟨B, hB, (ih _ _ (by simp [hQ])).2
          ⟨hist, ns0, post, he, hw', by simpa [walkQ, walkCut, Cut.applyState] using h⟩⟩)⟩)
termination_by _ _ negs => negs.length

/-- **The excluding feeds of a level, cut at what each condition depends on**:
those of each unit's conditions, after the units before it hand on what they
do. -/
theorem mem_levelFeeds_dep : ∀ (X P before ms F : List Match),
    F ∈ levelFeeds dep (fun _ => []) X P before ms ↔ ∃ (Bs : List (Match × List Match)) (m : Match) (post : List Match),
      ms = Bs.map (·.1) ++ m :: post ∧ (∀ p ∈ Bs, p.2 ∈ unitComp p.1) ∧
        F ∈ negFeeds dep (fun _ => []) (Cut.unit dep.purges X (P ++ (Bs.map (·.2)).flatten) (dep.hostsOf (before ++ Bs.map (·.1))) m (dep.hostOf (before ++ Bs.map (·.1)) m))
          (P ++ (Bs.map (·.2)).flatten ++ level [m]) (negativesOf [m])
  | X, P, before, [], F => by simp [levelFeeds]
  | X, P, before, m :: rest, F => by
    rw [levelFeeds, show P ++ level [m] = P ++ level [m] from rfl,
      negFeeds_mem dep _ _ P (level [m]) _ (level_ne_nil m) F]
    simp only [mem_levelFeeds_dep (dep := dep) X _ _ rest F]
    constructor
    · rintro (h | ⟨B, hB, Bs, m0, post, rfl, hw, h⟩)
      · exact ⟨[], m, rest, rfl, nofun, by simpa using h⟩
      · exact ⟨(m, B) :: Bs, m0, post, rfl, fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ hB) (hw p),
          by simpa [List.append_assoc] using h⟩
    · rintro ⟨_ | ⟨⟨m1, B⟩, Bs⟩, m0, post, he, hw, h⟩
      · simp only [List.map_nil, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .inl (by simpa using h)
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inr ⟨B, hw _ (List.mem_cons_self ..), Bs, m0, post, rfl, fun p hp => hw p (List.mem_cons_of_mem _ hp),
        by simpa [List.append_assoc] using h⟩
termination_by _ _ _ ms => ms.length

end JinagaSpec
