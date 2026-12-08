import JinagaSpec.Proofs.Relabel

/-!
# The written cut reads positive conditions only in their own order (jinaga-spec#165, T2)

`buildFeeds` joins each positive condition into its level (`flatten`), and
keeps the other conditions where they are. So moving a match's positive
conditions after its other conditions, at every depth
(`Specification.positivesLast`), keeps every feed: `buildFeeds_positivesLast`.
This is what lets a polar chain write its positive and negative condition in
either order, although the canonical order puts the negative one first.
-/
namespace JinagaSpec

/-- A positive existential condition. -/
def Condition.isPositive : Condition → Bool
  | .existential e _ => e
  | .path _ => false

@[simp] theorem Condition.isPositive_path (pc : PathCondition) : (Condition.path pc).isPositive = false := rfl
@[simp] theorem Condition.isPositive_existential (e : Bool) (ms : List Match) :
    (Condition.existential e ms).isPositive = e := rfl

/-- The conditions with the positive ones moved last, each part in its order. -/
def positivesLast (cs : List Condition) : List Condition := cs.filter (!·.isPositive) ++ cs.filter (·.isPositive)

mutual
  /-- Each match's positive conditions moved last, at every depth. -/
  def posLastIn : List Match → List Match
    | [] => []
    | .mk u cs :: rest => .mk u (positivesLast (posLastEach cs)) :: posLastIn rest

  def posLastEach : List Condition → List Condition
    | [] => []
    | .path pc :: cs => .path pc :: posLastEach cs
    | .existential e ms :: cs => .existential e (posLastIn ms) :: posLastEach cs
end

mutual
  def posLastProjection : Projection → Projection
    | .fact l => .fact l
    | .composite cs => .composite (posLastComponents cs)

  def posLastComponents : List Component → List Component
    | [] => []
    | .specification n ms p :: cs => .specification n (posLastIn ms) (posLastProjection p) :: posLastComponents cs
    | c :: cs => c :: posLastComponents cs
end

/-- **The specification with each match's positive conditions moved last**, at
every depth and in every child specification. -/
def Specification.positivesLast (s : Specification) : Specification :=
  { s with matchList := posLastIn s.matchList, projection := posLastProjection s.projection }

/-- One match with its positive conditions moved last. -/
def Match.positivesLast (m : Match) : Match := .mk m.unknown (JinagaSpec.positivesLast m.conditions)

/-- One match with its positive conditions moved last, at every depth. -/
def posLastMatch (m : Match) : Match := .mk m.unknown (positivesLast (posLastEach m.conditions))

theorem posLastIn_cons (m : Match) (rest : List Match) : posLastIn (m :: rest) = posLastMatch m :: posLastIn rest := by
  cases m; rw [posLastIn]; rfl

theorem posLastIn_eq_map : ∀ ms : List Match, posLastIn ms = ms.map posLastMatch
  | [] => by rw [posLastIn]; rfl
  | m :: rest => by rw [posLastIn_cons, posLastIn_eq_map rest]; rfl

theorem posLastIn_append (a b : List Match) : posLastIn (a ++ b) = posLastIn a ++ posLastIn b := by
  simp [posLastIn_eq_map]

/-- One condition with the matches of its level, if it has one, made so. -/
def posLastCond : Condition → Condition
  | .path pc => .path pc
  | .existential e ms => .existential e (posLastIn ms)

theorem posLastEach_eq_map : ∀ cs : List Condition, posLastEach cs = cs.map posLastCond
  | [] => by rw [posLastEach]; rfl
  | .path pc :: cs => by rw [posLastEach, posLastEach_eq_map cs]; rfl
  | .existential e ms :: cs => by rw [posLastEach, posLastEach_eq_map cs]; rfl

theorem isPositive_posLastCond (c : Condition) : (posLastCond c).isPositive = c.isPositive := by cases c <;> rfl

theorem posLastEach_isPositive (cs : List Condition) (p : Bool → Bool) :
    posLastEach (cs.filter (p ·.isPositive)) = (posLastEach cs).filter (p ·.isPositive) := by
  simp only [posLastEach_eq_map, List.filter_map, Function.comp_def, isPositive_posLastCond]

theorem positivesLast_of_none {cs : List Condition} (h : ∀ c ∈ cs, c.isPositive = false) : positivesLast cs = cs := by
  rw [positivesLast, List.filter_eq_self.2 (by simpa using h), List.filter_eq_nil_iff.2 (by simpa using h),
    List.append_nil]

/-! ## Flattening -/

/-- What `flatten` lifts out of a condition: a positive one's level, flattened. -/
def liftedOf : Condition → List Match
  | .existential true ms => flatten ms
  | _ => []

theorem flattenConditions_eq : ∀ cs : List Condition,
    flattenConditions (fun _ => true) cs = (cs.filter (!·.isPositive), cs.flatMap liftedOf)
  | [] => by simp [flattenConditions]
  | c :: cs => by
    rw [flattenConditions, flattenConditions_eq cs]
    cases c with
    | path => rfl
    | existential e ms => cases e <;> simp [liftedOf, flatten]

theorem flatMap_liftedOf_positivesLast (cs : List Condition) :
    (positivesLast cs).flatMap liftedOf = cs.flatMap liftedOf := by
  rw [positivesLast, List.flatMap_append, List.flatMap_eq_nil_iff.2, List.nil_append]
  · induction cs with
    | nil => rfl
    | cons c cs ih =>
      cases c with
      | path => simp [liftedOf, ih]
      | existential e ms => cases e <;> simp [List.filter_cons, liftedOf, ih]
  · intro c hc
    rcases c with _ | ⟨_ | _, _⟩ <;> simp_all [liftedOf]

theorem filter_positivesLast (cs : List Condition) :
    (positivesLast cs).filter (!·.isPositive) = cs.filter (!·.isPositive) := by
  simp [positivesLast, List.filter_append, List.filter_filter]

mutual
  /-- **Flattening commutes with moving positive conditions last.** -/
  theorem flatten_posLastIn : ∀ ms : List Match,
      flattenMatches (fun _ => true) (posLastIn ms) = posLastIn (flattenMatches (fun _ => true) ms)
    | [] => by simp [posLastIn, flattenMatches]
    | .mk u cs :: rest => by
      simp only [posLastIn, flattenMatches_cons, flattenConditions_eq]
      rw [posLastIn_append, flatMap_liftedOf_positivesLast, flatMap_liftedOf_posLastEach cs,
        flatten_posLastIn rest, filter_positivesLast, posLastEach_isPositive cs (fun b => !b),
        positivesLast_of_none (fun c hc => by simpa using (List.mem_filter.1 hc).2)]

  theorem flatMap_liftedOf_posLastEach : ∀ cs : List Condition,
      (posLastEach cs).flatMap liftedOf = posLastIn (cs.flatMap liftedOf)
    | [] => by simp [posLastEach, posLastIn]
    | .path _ :: cs => by simp [posLastEach, liftedOf, flatMap_liftedOf_posLastEach cs]
    | .existential e ms :: cs => by
      cases e <;> simp [posLastEach, liftedOf, flatMap_liftedOf_posLastEach cs, flatten_posLastIn ms, posLastIn_append]
end

/-! ## What the walk reads of a level -/

/-- What reads no positive condition reads `positivesLast` as written. -/
theorem filterMap_positivesLast {α} (f : Condition → Option α) (hf : ∀ c, c.isPositive → f c = none)
    (X : List Condition) : (positivesLast X).filterMap f = X.filterMap f := by
  induction X with
  | nil => rfl
  | cons c X ih =>
    rw [positivesLast] at ih ⊢
    cases h : c.isPositive
    · cases hfc : f c <;> simp [h, hfc, ← ih]
    · simp [h, hf c h, ← ih]

theorem paths_posLastMatch (m : Match) : (posLastMatch m).paths = m.paths := by
  obtain ⟨u, cs⟩ := m
  have h := filterMap_positivesLast (Option.guard (·.isPath)) (fun c h => by cases c <;> simp_all [Condition.isPath])
    (posLastEach cs)
  simp only [List.filterMap_eq_filter] at h
  simp only [posLastMatch, Match.paths, Match.unknown_mk, Match.conditions_mk]
  rw [h, posLastEach_eq_map, List.filter_map]
  clear h
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp_all [posLastCond, List.filter_cons, Condition.isPath]

theorem negatives_posLastMatch (m : Match) : (posLastMatch m).negatives = m.negatives.map posLastIn := by
  obtain ⟨u, cs⟩ := m
  let neg : Condition → Option (List Match) := fun | .existential false ms => some ms | _ => none
  have h2 : ∀ cs : List Condition, (posLastEach cs).filterMap neg = (cs.filterMap neg).map posLastIn := fun cs => by
    rw [posLastEach_eq_map]
    induction cs with
    | nil => rfl
    | cons c cs ih => rcases c with _ | ⟨_ | _, _⟩ <;> simp_all [posLastCond, neg]
  simp only [posLastMatch, Match.negatives, Match.unknown_mk, Match.conditions_mk]
  exact (filterMap_positivesLast neg (fun c h => by rcases c with _ | ⟨_ | _, _⟩ <;> simp_all [neg]) _).trans (h2 cs)

theorem level_posLastIn (ms : List Match) : level (posLastIn ms) = level ms := by
  rw [level, level, flatten, flatten_posLastIn, posLastIn_eq_map, List.map_map]
  exact List.map_congr_left fun m _ => paths_posLastMatch m

theorem negativesOf_posLastIn (ms : List Match) : negativesOf (posLastIn ms) = (negativesOf ms).map posLastIn := by
  rw [negativesOf, negativesOf, flatten, flatten_posLastIn, posLastIn_eq_map, List.flatMap_map, List.map_flatMap]
  exact flatMap_congr fun m _ => negatives_posLastMatch m

/-! ## Moved once is moved -/

theorem positivesLast_positivesLast (cs : List Condition) : positivesLast (positivesLast cs) = positivesLast cs := by
  have h : cs.filter (fun _ => false) = [] := List.filter_eq_nil_iff.2 (by simp)
  simp [positivesLast, List.filter_append, List.filter_filter, h]

theorem posLastEach_positivesLast (cs : List Condition) : posLastEach (positivesLast cs) = positivesLast (posLastEach cs) := by
  simp only [positivesLast, posLastEach_eq_map, List.map_append, List.filter_map, Function.comp_def,
    isPositive_posLastCond]

mutual
  theorem posLastIn_posLastIn : ∀ ms : List Match, posLastIn (posLastIn ms) = posLastIn ms
    | [] => by simp [posLastIn]
    | .mk u cs :: rest => by
      simp only [posLastIn]
      rw [posLastEach_positivesLast, posLastEach_posLastEach cs, positivesLast_positivesLast, posLastIn_posLastIn rest]

  theorem posLastEach_posLastEach : ∀ cs : List Condition, posLastEach (posLastEach cs) = posLastEach cs
    | [] => by simp [posLastEach]
    | .path _ :: cs => by simp only [posLastEach]; rw [posLastEach_posLastEach cs]
    | .existential _ ms :: cs => by simp only [posLastEach]; rw [posLastIn_posLastIn ms, posLastEach_posLastEach cs]
end

mutual
  theorem posLastProjection_posLast : ∀ p : Projection, posLastProjection (posLastProjection p) = posLastProjection p
    | .fact _ => by simp [posLastProjection]
    | .composite cs => by simp only [posLastProjection]; rw [posLastComponents_posLast cs]

  theorem posLastComponents_posLast : ∀ cs : List Component, posLastComponents (posLastComponents cs) = posLastComponents cs
    | [] => by simp [posLastComponents]
    | .specification n ms p :: cs => by
      simp only [posLastComponents]; rw [posLastIn_posLastIn, posLastProjection_posLast p, posLastComponents_posLast cs]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
      simp only [posLastComponents]; rw [posLastComponents_posLast cs]
end

theorem Specification.positivesLast_positivesLast (s : Specification) : s.positivesLast.positivesLast = s.positivesLast := by
  simp [Specification.positivesLast, posLastIn_posLastIn, posLastProjection_posLast]

/-! ## The walk -/

mutual
  /-- Cut as written, a level's feeds are the same with its positive
  conditions moved last. -/
  theorem levelFeeds_posLast (k : List Match → List (List Match)) :
      ∀ X X' P before before' ms, levelFeeds false k X P before (posLastIn ms) = levelFeeds false k X' P before' ms
    | X, X', P, before, before', [] => by simp [posLastIn, levelFeeds]
    | X, X', P, before, before', m :: rest => by
      have ih := fun Q => levelFeeds_posLast k X X' Q (before ++ posLastIn [m]) (before' ++ [m]) rest
      rw [posLastIn_cons, levelFeeds, levelFeeds, show [posLastMatch m] = posLastIn [m] by simp [posLastIn_eq_map],
        level_posLastIn, negativesOf_posLastIn, funext ih]
      exact negFeeds_posLast _ _ _ _ _
  termination_by _ _ _ _ _ ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  theorem negFeeds_posLast (k : List Match → List (List Match)) :
      ∀ c c' Q negs, negFeeds false k c Q (negs.map posLastIn) = negFeeds false k c' Q negs
    | c, c', Q, [] => by simp [negFeeds]
    | c, c', Q, ns :: rest => by
      have ihr := fun c c' Q => negFeeds_posLast k c c' Q rest
      have ihl := fun ns' (_ : ns' ∈ negativesOf ns) =>
        levelFeeds_posLast (fun Q' => negFeeds false k (c'.next ns (some (Q'.drop Q.length))) Q' rest)
          (Q ++ level ns) (Q ++ level ns) (Q ++ level ns) [] [] ns'
      rw [List.map_cons, negFeeds_false, negFeeds_false, level_posLastIn, ihr _ (c'.next ns none),
        flatMap_attach_val (F := fun ns' => levelFeeds false _ _ _ _ ns'),
        flatMap_attach_val (F := fun ns' => levelFeeds false _ _ _ _ ns'), negativesOf_posLastIn, List.flatMap_map]
      refine congrArg (_ :: _ ++ ·) (flatMap_congr fun ns' h => ?_)
      rw [← ihl ns' h]
      exact congrArg (levelFeeds false · _ _ _ _) (funext fun Q' => ihr _ _ Q')
  termination_by _ _ _ negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

theorem posLastProjection_children : ∀ p : Projection,
    (posLastProjection p).children = p.children.map fun c => (posLastIn c.1, posLastProjection c.2)
  | .fact _ => by simp [posLastProjection, Projection.children]
  | .composite cs => by
    induction cs with
    | nil => simp [posLastProjection, posLastComponents, Projection.children]
    | cons c cs ih =>
      simp only [posLastProjection, Projection.children] at ih ⊢
      cases c <;> simp [posLastComponents, ih]

theorem projectionFeeds_posLast : ∀ (p : Projection) (P : List Match),
    projectionFeeds false (posLastProjection p) P = projectionFeeds false p P
  | p, P => by
    rw [projectionFeeds_eq, projectionFeeds_eq, posLastProjection_children, List.flatMap_map]
    refine congrArg (_ :: ·) (flatMap_congr fun c hc => ?_)
    rw [funext (projectionFeeds_posLast c.2)]
    exact levelFeeds_posLast _ P P P [] [] c.1
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- **The written cut reads a match's positive conditions only in their own
order** (jinaga-spec#165, T2): moving them after its other conditions, at
every depth, keeps every feed `buildFeeds` cuts. -/
theorem buildFeeds_positivesLast (s : Specification) : buildFeeds s.positivesLast = buildFeeds s := by
  simp only [buildFeedsBy, feedsOf, Specification.positivesLast]
  rw [funext (projectionFeeds_posLast s.projection), levelFeeds_posLast _ [] [] [] [] [] s.matchList]

end JinagaSpec
