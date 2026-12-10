import JinagaSpec.Connected
import JinagaSpec.Proofs.DependentRel
import JinagaSpec.Proofs.Label

/-!
# Joinedness does not depend on the writing (jinaga-spec#165 T13)

`isConnected` runs a breadth-first search for as many rounds as there are
labels. It holds exactly when every two labels are joined by a path of edges
(`isConnected_iff`). From that, `isJoined_levelRel`: two feeds related as a
form reads them (`LevelRel id`: the same unknowns and path conditions, the
same existential conditions, each written again and written on any match of
its level) are joined together or not at all. Once the path conditions join
the outer labels, an existential condition joins its labels to whichever
outer match it is written on.
-/
namespace JinagaSpec

/-! ## Graphs -/

/-- `a` and `b` are joined by a path of `E`'s edges, either way round. -/
inductive Joins (E : List (Name × Name)) : Name → Name → Prop
  | refl (a : Name) : Joins E a a
  | edge {a b c : Name} : Joins E a b → ((b, c) ∈ E ∨ (c, b) ∈ E) → Joins E a c

theorem Joins.trans {E : List (Name × Name)} {a b c : Name} (h : Joins E a b) (h' : Joins E b c) : Joins E a c := by
  induction h' with
  | refl => exact h
  | edge _ he ih => exact .edge ih he

theorem Joins.single {E : List (Name × Name)} {a b : Name} (h : (a, b) ∈ E) : Joins E a b := .edge (.refl a) (.inl h)

theorem Joins.symm {E : List (Name × Name)} {a b : Name} (h : Joins E a b) : Joins E b a := by
  induction h with
  | refl => exact .refl _
  | edge _ he ih => exact .trans (.edge (.refl _) (he.elim .inr .inl)) ih

/-- A path of `E` is one of `E'` when each edge of `E` is. -/
theorem Joins.mono {E E' : List (Name × Name)} (hE : ∀ e ∈ E, Joins E' e.1 e.2) {a b : Name} (h : Joins E a b) :
    Joins E' a b := by
  induction h with
  | refl => exact .refl _
  | edge _ he ih => exact ih.trans (he.elim (hE _) fun h => (hE _ h).symm)

/-! ## The search -/

/-- One round of `isConnected`'s search. -/
def reachStep (E : List (Name × Name)) (r : List Name) : List Name :=
  (r ++ E.filterMap fun (a, b) => if r.contains a then some b else if r.contains b then some a else none).eraseDups

/-- `isConnected` on its labels and edges. -/
def connectedOn (L : List Name) (E : List (Name × Name)) : Bool :=
  match L with
  | [] => true
  | first :: _ => L.all ((List.range L.length).foldl (fun r _ => reachStep E r) [first]).contains

theorem isConnected_eq (s : Specification) :
    isConnected s = connectedOn ((usedGivens s.given s.matchList).map (·.name) ++ (connectionsInMatches s.matchList).1).eraseDups
      (connectionsInMatches s.matchList).2 := rfl

theorem mem_reachStep {E : List (Name × Name)} {r : List Name} {x : Name} :
    x ∈ reachStep E r ↔ x ∈ r ∨ ∃ y ∈ r, (y, x) ∈ E ∨ (x, y) ∈ E := by
  simp only [reachStep, List.mem_eraseDups, List.mem_append, List.mem_filterMap, List.contains_iff_mem]
  constructor
  · rintro (h | ⟨⟨a, b⟩, he, h⟩)
    · exact .inl h
    · by_cases ha : a ∈ r
      · simp only [ha, ite_true, Option.some.injEq] at h; subst h; exact .inr ⟨a, ha, .inl he⟩
      · by_cases hb : b ∈ r
        · simp only [ha, hb, ite_true, ite_false, Option.some.injEq] at h; subst h; exact .inr ⟨b, hb, .inr he⟩
        · simp [ha, hb] at h
  · rintro (h | ⟨y, hy, he | he⟩)
    · exact .inl h
    · exact .inr ⟨(y, x), he, by simp [hy]⟩
    · by_cases hx : x ∈ r
      · exact .inl hx
      · exact .inr ⟨(x, y), he, by simp [hx, hy]⟩

/-- The search after `k` rounds. -/
def reached (E : List (Name × Name)) (first : Name) (k : Nat) : List Name :=
  (List.range k).foldl (fun r _ => reachStep E r) [first]

theorem reached_succ (E : List (Name × Name)) (first : Name) (k : Nat) :
    reached E first (k + 1) = reachStep E (reached E first k) := by
  simp [reached, List.range_succ, List.foldl_append]

theorem reached_joins {E : List (Name × Name)} {first : Name} :
    ∀ k, ∀ x ∈ reached E first k, Joins E first x
  | 0, x, hx => by simp [reached] at hx; exact hx ▸ .refl _
  | k + 1, x, hx => by
    rw [reached_succ, mem_reachStep] at hx
    rcases hx with hx | ⟨y, hy, he⟩
    · exact reached_joins k x hx
    · exact .edge (reached_joins k y hy) he

theorem reached_sub {E : List (Name × Name)} {L : List Name} {first : Name} (hf : first ∈ L)
    (hE : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L) : ∀ k, ∀ x ∈ reached E first k, x ∈ L
  | 0, x, hx => by simp [reached] at hx; exact hx ▸ hf
  | k + 1, x, hx => by
    rw [reached_succ, mem_reachStep] at hx
    rcases hx with hx | ⟨y, -, he | he⟩
    · exact reached_sub hf hE k x hx
    · exact (hE _ he).2
    · exact (hE _ he).1

theorem reached_nodup (E : List (Name × Name)) (first : Name) : ∀ k, (reached E first k).Nodup
  | 0 => by simp [reached]
  | k + 1 => by rw [reached_succ]; exact List.nodup_eraseDups' _

theorem reached_first {E : List (Name × Name)} {first : Name} : ∀ k, first ∈ reached E first k
  | 0 => by simp [reached]
  | k + 1 => by rw [reached_succ, mem_reachStep]; exact .inl (reached_first k)

/-- Nothing joins what has been reached to anything else. -/
def SearchClosed (E : List (Name × Name)) (r : List Name) : Prop :=
  ∀ y ∈ r, ∀ x, (y, x) ∈ E ∨ (x, y) ∈ E → x ∈ r

/-- Each round reaches a new label, or none will. -/
theorem reached_grows (E : List (Name × Name)) (first : Name) :
    ∀ k, k + 1 ≤ (reached E first k).length ∨ SearchClosed E (reached E first k)
  | 0 => .inl (by simp [reached])
  | k + 1 => by
    have hsub : ∀ x ∈ reached E first k, x ∈ reached E first (k + 1) := fun x hx => by
      rw [reached_succ, mem_reachStep]; exact .inl hx
    by_cases hc : SearchClosed E (reached E first k)
    · refine .inr fun y hy x he => ?_
      have back : ∀ z ∈ reached E first (k + 1), z ∈ reached E first k := fun z hz => by
        rw [reached_succ, mem_reachStep] at hz
        exact hz.elim id fun ⟨w, hw, he⟩ => hc w hw z he
      exact hsub _ (hc y (back y hy) x he)
    · rcases reached_grows E first k with hl | hc'
      · refine .inl ?_
        simp only [SearchClosed, Classical.not_forall] at hc
        obtain ⟨y, hy, x, he, hx⟩ := hc
        have hx' : x ∈ reached E first (k + 1) := by rw [reached_succ, mem_reachStep]; exact .inr ⟨y, hy, he⟩
        have := (List.nodup_cons.2 ⟨hx, reached_nodup E first k⟩).length_le_of_subset
          (l₂ := reached E first (k + 1)) fun z hz => (List.mem_cons.1 hz).elim (· ▸ hx') (hsub z)
        simp only [List.length_cons] at this; omega
      · exact absurd hc' hc

theorem closed_joins {E : List (Name × Name)} {r : List Name} (hc : SearchClosed E r) {a b : Name} (ha : a ∈ r)
    (h : Joins E a b) : b ∈ r := by
  induction h with
  | refl => exact ha
  | edge _ he ih => exact hc _ ih _ he

/-- **The search finds the component**: on labels that hold every edge's
ends, `isConnected`'s search succeeds exactly when every two labels are
joined. -/
theorem connectedOn_iff {L : List Name} {E : List (Name × Name)} (hE : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L) :
    connectedOn L E = true ↔ ∀ x ∈ L, ∀ y ∈ L, Joins E x y := by
  match L with
  | [] => simp [connectedOn]
  | first :: rest =>
    simp only [connectedOn, List.all_eq_true, List.contains_iff_mem]
    have hf : first ∈ first :: rest := List.mem_cons_self
    change (∀ x ∈ first :: rest, x ∈ reached E first (first :: rest).length) ↔ _
    constructor
    · intro h x hx y hy
      exact (reached_joins _ x (h x hx)).symm.trans (reached_joins _ y (h y hy))
    · intro h x hx
      refine closed_joins ?_ (a := first) ?_ (h first hf x hx)
      · rcases reached_grows E first (first :: rest).length with hl | hc
        · have := (reached_nodup E first (first :: rest).length).length_le_of_subset
            (reached_sub hf hE (first :: rest).length)
          omega
        · exact hc
      · exact reached_first _

/-! ## The labels and edges of a level -/

/-- The labels a condition adds. -/
def labC : Condition → List Name
  | .path pc => [pc.labelRight]
  | .existential _ ms => (connectionsInMatches ms).1 ++ referencedInMatches ms

/-- The edges a condition on `u` adds. -/
def edgC (u : Name) : Condition → List (Name × Name)
  | .path pc => [(u, pc.labelRight)]
  | .existential _ ms => (connectionsInMatches ms).2 ++ (referencedInMatches ms).map (u, ·)

/-- The labels a condition names in its path conditions, at any depth. -/
def refC : Condition → List Name
  | .path pc => [pc.labelRight]
  | .existential _ ms => referencedInMatches ms

def labM (m : Match) : List Name := m.unknown.name :: m.conditions.flatMap labC
def edgM (m : Match) : List (Name × Name) := m.conditions.flatMap (edgC m.unknown.name)
def refM (m : Match) : List Name := m.conditions.flatMap refC

theorem connC_eq (u : Name) : ∀ cs, connectionsInConditions u cs = (cs.flatMap labC, cs.flatMap (edgC u))
  | [] => by simp [connectionsInConditions]
  | .path _ :: cs => by simp [connectionsInConditions, connC_eq u cs, labC, edgC]
  | .existential _ _ :: cs => by simp [connectionsInConditions, connC_eq u cs, labC, edgC]

theorem connM_eq : ∀ ms, connectionsInMatches ms = (ms.flatMap labM, ms.flatMap edgM)
  | [] => by simp [connectionsInMatches]
  | .mk _ _ :: ms => by simp [connectionsInMatches, connM_eq ms, connC_eq, labM, edgM]

theorem refC_eq : ∀ cs, referencedInConditions cs = cs.flatMap refC
  | [] => by simp [referencedInConditions]
  | .path _ :: cs => by simp [referencedInConditions, refC_eq cs, refC]
  | .existential _ _ :: cs => by simp [referencedInConditions, refC_eq cs, refC]

theorem refM_eq : ∀ ms, referencedInMatches ms = ms.flatMap refM
  | [] => by simp [referencedInMatches]
  | .mk _ _ :: ms => by simp [referencedInMatches, refM_eq ms, refC_eq, refM]

/-- Every edge's ends are labels. -/
theorem edge_ends : ∀ (ms : List Match), ∀ e ∈ ms.flatMap edgM, e.1 ∈ ms.flatMap labM ∧ e.2 ∈ ms.flatMap labM
  | ms, e, he => by
    obtain ⟨⟨u, cs⟩, hm, he⟩ := List.mem_flatMap.1 he
    obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
    have hl : ∀ x ∈ labC c, x ∈ ms.flatMap labM := fun x hx =>
      List.mem_flatMap.2 ⟨_, hm, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hc, hx⟩)⟩
    have hu : u.name ∈ ms.flatMap labM := List.mem_flatMap.2 ⟨_, hm, List.mem_cons_self⟩
    cases c with
    | path pc => simp only [edgC, List.mem_singleton] at he; subst he; exact ⟨hu, hl _ (by simp [labC])⟩
    | existential b ns =>
      simp only [edgC, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨r, hr, rfl⟩
      · rw [connM_eq] at he
        have := edge_ends ns e he
        exact ⟨hl _ (by simp [labC, connM_eq, this.1]), hl _ (by simp [labC, connM_eq, this.2])⟩
      · exact ⟨hu, hl _ (by simp [labC, hr])⟩
termination_by ms => sizeOf ms
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hm
  have h2 := List.sizeOf_lt_of_mem hc
  simp at h1 h2 ⊢; omega

/-- Every label the matches name but do not bind is one of their labels. -/
theorem free_labels : ∀ (inner : List Name) (ms : List Match), ∀ x ∈ freeInMatches inner ms, x ∈ ms.flatMap labM
  | inner, ms, x, hx => by
    obtain ⟨⟨u, cs⟩, hm, hx⟩ := mem_freeInMatches.1 hx
    have hl : ∀ c ∈ cs, x ∈ labC c → x ∈ ms.flatMap labM := fun c hc h =>
      List.mem_flatMap.2 ⟨_, hm, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hc, h⟩)⟩
    rcases mem_freeInConditions.1 hx with ⟨pc, hc, rfl, -⟩ | ⟨b, ns, hc, h⟩
    · exact hl _ hc (by simp [labC])
    · exact hl _ hc (by simp [labC, connM_eq, free_labels _ ns x h])
termination_by _ ms => sizeOf ms
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hm
  have h2 := List.sizeOf_lt_of_mem hc
  simp at h1 h2 ⊢; omega

/-- **`isConnected` is connectivity**: every two labels of the matches are
joined by their edges. The givens the matches use add no label. -/
theorem isConnected_iff (s : Specification) :
    isConnected s = true ↔ ∀ x ∈ s.matchList.flatMap labM, ∀ y ∈ s.matchList.flatMap labM, Joins (s.matchList.flatMap edgM) x y := by
  have hg : ∀ x, x ∈ ((usedGivens s.given s.matchList).map (·.name) ++ s.matchList.flatMap labM).eraseDups ↔
      x ∈ s.matchList.flatMap labM := fun x => by
    simp only [List.mem_eraseDups, List.mem_append, List.mem_map, or_iff_right_iff_imp]
    rintro ⟨l, hl, rfl⟩
    simp only [usedGivens, List.mem_filter, List.contains_iff_mem] at hl
    exact free_labels _ _ _ (by simpa using hl.2)
  rw [isConnected_eq, connM_eq, connectedOn_iff fun e he => by simp only [hg]; exact edge_ends _ e he]
  simp only [hg]

/-! ## A level written again -/

/-- Two lists with the same members. -/
def Same {α : Type} (l l' : List α) : Prop := ∀ x, x ∈ l ↔ x ∈ l'

theorem Both.same_flatMap {α β γ : Type} {r : α → β → Prop} {f : α → List γ} {g : β → List γ} {xs : List α}
    {ys : List β} (h : Both r xs ys) (hfg : ∀ x ∈ xs, ∀ y ∈ ys, r x y → Same (f x) (g y)) :
    Same (xs.flatMap f) (ys.flatMap g) := fun z => by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hz⟩; obtain ⟨y, hy, hr⟩ := h.1 x hx; exact ⟨y, hy, (hfg x hx y hy hr z).1 hz⟩
  · rintro ⟨y, hy, hz⟩; obtain ⟨x, hx, hr⟩ := h.2 y hy; exact ⟨x, hx, (hfg x hx y hy hr z).2 hz⟩

/-- Matches written again (`Corr RM`, at every depth in another order) have
the same labels, edges and referenced labels. -/
theorem corr_conn : ∀ (ms ms' : List Match), Corr RM ms ms' →
    Same (ms.flatMap labM) (ms'.flatMap labM) ∧ Same (ms.flatMap edgM) (ms'.flatMap edgM) ∧
      Same (ms.flatMap refM) (ms'.flatMap refM)
  | ms, ms', h => by
    have key : ∀ m ∈ ms, ∀ m' ∈ ms', RM m m' →
        Same (labM m) (labM m') ∧ Same (edgM m) (edgM m') ∧ Same (refM m) (refM m') := by
      rintro ⟨u, cs⟩ hm ⟨u', cs'⟩ - hr
      obtain ⟨rfl, hc⟩ := rm_iff.1 hr
      have kc : ∀ c ∈ cs, ∀ c' ∈ cs', RC c c' →
          Same (labC c) (labC c') ∧ Same (edgC u.name c) (edgC u.name c') ∧ Same (refC c) (refC c') := by
        intro c hcm c' _ hrc
        cases c with
        | path => rw [rc_path.1 hrc]; exact ⟨fun _ => .rfl, fun _ => .rfl, fun _ => .rfl⟩
        | existential b ns =>
          obtain ⟨ns', rfl, hns⟩ := rc_existential.1 hrc
          obtain ⟨hl, he, hf⟩ := corr_conn ns ns' hns
          simp only [labC, edgC, refC, connM_eq, refM_eq]
          refine ⟨fun x => ?_, fun e => ?_, hf⟩
          · simp only [List.mem_append, hl x, hf x]
          · simp only [List.mem_append, he e, List.mem_map, hf _]
      have hb := hc.withMem.both
      refine ⟨fun x => ?_, ?_, ?_⟩
      · simp only [labM, List.mem_cons, Match.unknown, Match.conditions]
        rw [hb.same_flatMap (f := labC) (g := labC) (fun c _ c' _ h => (kc c h.2.1 c' h.2.2 h.1).1) x]
      · exact hb.same_flatMap fun c _ c' _ h => (kc c h.2.1 c' h.2.2 h.1).2.1
      · exact hb.same_flatMap fun c _ c' _ h => (kc c h.2.1 c' h.2.2 h.1).2.2
    have hb := h.withMem.both
    exact ⟨hb.same_flatMap fun m _ m' _ h => (key m h.2.1 m' h.2.2 h.1).1,
      hb.same_flatMap fun m _ m' _ h => (key m h.2.1 m' h.2.2 h.1).2.1,
      hb.same_flatMap fun m _ m' _ h => (key m h.2.1 m' h.2.2 h.1).2.2⟩
termination_by ms => sizeOf ms
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hm
  have h2 := List.sizeOf_lt_of_mem hcm
  simp at h1 h2 ⊢; omega

/-! ## A feed written again -/

theorem mem_labM_paths {m : Match} {x : Name} :
    x ∈ labM m.paths ↔ x = m.unknown.name ∨ ∃ pc, .path pc ∈ m.conditions ∧ x = pc.labelRight := by
  obtain ⟨u, cs⟩ := m
  simp only [labM, Match.paths, Match.unknown, Match.conditions, List.mem_cons, List.mem_flatMap, List.mem_filter]
  refine or_congr .rfl ⟨fun ⟨c, ⟨hc, hp⟩, hx⟩ => ?_, fun ⟨pc, hc, hx⟩ => ⟨_, ⟨hc, rfl⟩, by simp [labC, hx]⟩⟩
  cases c with
  | path pc => exact ⟨pc, hc, by simpa [labC] using hx⟩
  | existential => cases hp

theorem mem_edgM_paths {m : Match} {e : Name × Name} :
    e ∈ edgM m.paths ↔ ∃ pc, .path pc ∈ m.conditions ∧ e = (m.unknown.name, pc.labelRight) := by
  obtain ⟨u, cs⟩ := m
  simp only [edgM, Match.paths, Match.unknown, Match.conditions, List.mem_flatMap, List.mem_filter]
  refine ⟨fun ⟨c, ⟨hc, hp⟩, he⟩ => ?_, fun ⟨pc, hc, he⟩ => ⟨_, ⟨hc, rfl⟩, by simp [edgC, he]⟩⟩
  cases c with
  | path pc => exact ⟨pc, hc, by simpa [edgC] using he⟩
  | existential => cases hp

theorem mem_labM {m : Match} {x : Name} :
    x ∈ labM m ↔ x ∈ labM m.paths ∨ ∃ c ∈ m.conditions, c.isPath = false ∧ x ∈ labC c := by
  obtain ⟨u, cs⟩ := m
  simp only [labM, Match.paths, Match.unknown, Match.conditions, List.mem_cons, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro (h | ⟨c, hc, hx⟩)
    · exact .inl (.inl h)
    · cases hp : c.isPath
      · exact .inr ⟨c, hc, hp, hx⟩
      · exact .inl (.inr ⟨c, ⟨hc, hp⟩, hx⟩)
  · rintro ((h | ⟨c, ⟨hc, -⟩, hx⟩) | ⟨c, hc, -, hx⟩)
    · exact .inl h
    · exact .inr ⟨c, hc, hx⟩
    · exact .inr ⟨c, hc, hx⟩

theorem mem_edgM {m : Match} {e : Name × Name} :
    e ∈ edgM m ↔ e ∈ edgM m.paths ∨ ∃ c ∈ m.conditions, c.isPath = false ∧ e ∈ edgC m.unknown.name c := by
  obtain ⟨u, cs⟩ := m
  simp only [edgM, Match.paths, Match.unknown, Match.conditions, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨c, hc, he⟩
    cases hp : c.isPath
    · exact .inr ⟨c, hc, hp, he⟩
    · exact .inl ⟨c, ⟨hc, hp⟩, he⟩
  · rintro (⟨c, ⟨hc, -⟩, he⟩ | ⟨c, hc, -, he⟩) <;> exact ⟨c, hc, he⟩

theorem pathRel_same {m m' : Match} (h : PathRel id m m') :
    Same (labM m.paths) (labM m'.paths) ∧ Same (edgM m.paths) (edgM m'.paths) := by
  obtain ⟨hu, h1, h2⟩ := h
  have hu : m'.unknown = m.unknown := hu.trans rfl
  have h1 : ∀ pc, Condition.path pc ∈ m.conditions → Condition.path pc ∈ m'.conditions := fun pc hc => by
    simpa using h1 pc hc
  have h2 : ∀ pc', Condition.path pc' ∈ m'.conditions → ∃ pc, Condition.path pc ∈ m.conditions ∧ pc' = pc :=
    fun pc' hc' => by simpa using h2 pc' hc'
  refine ⟨fun x => ?_, fun e => ?_⟩
  · simp only [mem_labM_paths, hu]
    exact or_congr .rfl ⟨fun ⟨pc, hc, hx⟩ => ⟨_, h1 pc hc, hx⟩,
      fun ⟨pc', hc', hx⟩ => let ⟨pc, hc, e⟩ := h2 pc' hc'; ⟨pc, hc, by rw [hx, e]⟩⟩
  · simp only [mem_edgM_paths, hu]
    exact ⟨fun ⟨pc, hc, he⟩ => ⟨_, h1 pc hc, he⟩,
      fun ⟨pc', hc', he⟩ => let ⟨pc, hc, e⟩ := h2 pc' hc'; ⟨pc, hc, by rw [he, e]⟩⟩

/-- The labels, and edges, of a level's path conditions are the same for a
level written again. -/
theorem LevelRel.paths_same {F F' : List Match} (h : LevelRel id F F') :
    Same ((F.map Match.paths).flatMap labM) ((F'.map Match.paths).flatMap labM) ∧
      Same ((F.map Match.paths).flatMap edgM) ((F'.map Match.paths).flatMap edgM) := by
  simp only [List.flatMap_map]
  exact ⟨h.paths.same_flatMap fun _ _ _ _ hr => (pathRel_same hr).1,
    h.paths.same_flatMap fun _ _ _ _ hr => (pathRel_same hr).2⟩

/-- An existential condition and its partner have the same labels and
referenced labels, and the same edges apart from the match they hang on. -/
theorem condRel_conn {c c' : Condition} (hp : c.isPath = false) (h : CondRel id c c') :
    ∃ ns ns' : List Match, labC c = (ns.flatMap labM) ++ ns.flatMap refM ∧ labC c' = (ns'.flatMap labM) ++ ns'.flatMap refM ∧
      (∀ u, edgC u c = ns.flatMap edgM ++ (ns.flatMap refM).map (u, ·)) ∧
      (∀ u, edgC u c' = ns'.flatMap edgM ++ (ns'.flatMap refM).map (u, ·)) ∧
      Same (ns.flatMap labM) (ns'.flatMap labM) ∧ Same (ns.flatMap edgM) (ns'.flatMap edgM) ∧
      Same (ns.flatMap refM) (ns'.flatMap refM) := by
  cases c with
  | path => cases hp
  | existential b ns =>
    obtain ⟨ns', rfl, hr⟩ := h
    exact ⟨ns, ns', by simp [labC, connM_eq, refM_eq], by simp [labC, connM_eq, refM_eq],
      fun _ => by simp [edgC, connM_eq, refM_eq], fun _ => by simp [edgC, connM_eq, refM_eq],
      corr_conn ns ns' (matchesRel_iff.1 hr)⟩

theorem LevelRel.labels {F F' : List Match} (h : LevelRel id F F') :
    ∀ x ∈ F.flatMap labM, x ∈ F'.flatMap labM := by
  intro x hx
  obtain ⟨m, hm, hx⟩ := List.mem_flatMap.1 hx
  rcases mem_labM.1 hx with hx | ⟨c, hc, hp, hx⟩
  · obtain ⟨m', hm', hr⟩ := h.paths.1 m hm
    exact List.mem_flatMap.2 ⟨m', hm', mem_labM.2 (.inl (((pathRel_same hr).1 x).1 hx))⟩
  · obtain ⟨m', hm', c', hc', hr⟩ := h.conds m hm c hc hp
    obtain ⟨ns, ns', e1, e2, -, -, hl, -, hf⟩ := condRel_conn hp hr
    have hp' : c'.isPath = false := by rw [condRel_isPath hr, hp]
    rw [e1, List.mem_append, hl x, hf x, ← List.mem_append, ← e2] at hx
    exact List.mem_flatMap.2 ⟨m', hm', mem_labM.2 (.inr ⟨c', hc', hp', hx⟩)⟩

/-- Every labels of a feed joined, its path conditions' labels joined by
them alone: the same of a writing of it (`LevelRel id`). -/
theorem LevelRel.joins {F F' : List Match} (h : LevelRel id F F')
    (hp' : ∀ x ∈ (F'.map Match.paths).flatMap labM, ∀ y ∈ (F'.map Match.paths).flatMap labM,
      Joins ((F'.map Match.paths).flatMap edgM) x y)
    (hc : ∀ x ∈ F.flatMap labM, ∀ y ∈ F.flatMap labM, Joins (F.flatMap edgM) x y) :
    ∀ x ∈ F'.flatMap labM, ∀ y ∈ F'.flatMap labM, Joins (F'.flatMap edgM) x y := by
  have hsub : ∀ e ∈ (F'.map Match.paths).flatMap edgM, Joins (F'.flatMap edgM) e.1 e.2 := fun e he => by
    simp only [List.flatMap_map, List.mem_flatMap] at he
    obtain ⟨m', hm', he⟩ := he
    exact .single (List.mem_flatMap.2 ⟨m', hm', mem_edgM.2 (.inl he)⟩)
  have hu : ∀ m ∈ F, ∀ m' ∈ F', Joins (F'.flatMap edgM) m.unknown.name m'.unknown.name := fun m hm m' hm' => by
    have hx : m.unknown.name ∈ (F'.map Match.paths).flatMap labM :=
      (h.paths_same.1 _).1 (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hm, mem_labM_paths.2 (.inl rfl)⟩)
    have hy : m'.unknown.name ∈ (F'.map Match.paths).flatMap labM :=
      List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hm', mem_labM_paths.2 (.inl rfl)⟩
    exact (hp' _ hx _ hy).mono hsub
  have hE : ∀ e ∈ F.flatMap edgM, Joins (F'.flatMap edgM) e.1 e.2 := by
    intro e he
    obtain ⟨m, hm, he⟩ := List.mem_flatMap.1 he
    rcases mem_edgM.1 he with he | ⟨c, hc, hp, he⟩
    · obtain ⟨m', hm', hr⟩ := h.paths.1 m hm
      exact .single (List.mem_flatMap.2 ⟨m', hm', mem_edgM.2 (.inl (((pathRel_same hr).2 e).1 he))⟩)
    · obtain ⟨m', hm', c', hc', hr⟩ := h.conds m hm c hc hp
      obtain ⟨ns, ns', -, -, e1, e2, -, he', hf⟩ := condRel_conn hp hr
      have hp' : c'.isPath = false := by rw [condRel_isPath hr, hp]
      have hin : ∀ e ∈ edgC m'.unknown.name c', e ∈ F'.flatMap edgM := fun e he =>
        List.mem_flatMap.2 ⟨m', hm', mem_edgM.2 (.inr ⟨c', hc', hp', he⟩)⟩
      rw [e1, List.mem_append] at he
      rcases he with he | he
      · exact .single (hin _ (by rw [e2, List.mem_append]; exact .inl ((he' e).1 he)))
      · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 he
        exact (hu m hm m' hm').trans (.single (hin _ (by
          rw [e2, List.mem_append]; exact .inr (List.mem_map.2 ⟨r, (hf r).1 hr', rfl⟩))))
  intro x hx y hy
  exact (hc x (h.symm.labels x hx) y (h.symm.labels y hy)).mono hE

/-- **Joinedness does not depend on the writing**: two feeds of the same
givens related as a form reads them (`LevelRel id`) are joined together or
not at all. -/
theorem isJoined_levelRel {g : List Label} {F F' : List Match} (h : LevelRel id F F') :
    isJoined (asFeed g F) = isJoined (asFeed g F') := by
  have conn : ∀ {A B : List Match}, Same (A.flatMap labM) (B.flatMap labM) → Same (A.flatMap edgM) (B.flatMap edgM) →
      (∀ x ∈ A.flatMap labM, ∀ y ∈ A.flatMap labM, Joins (A.flatMap edgM) x y) →
      ∀ x ∈ B.flatMap labM, ∀ y ∈ B.flatMap labM, Joins (B.flatMap edgM) x y := fun hl he hc x hx y hy =>
    (hc x ((hl x).2 hx) y ((hl y).2 hy)).mono fun e h => .single ((he e).1 h)
  have hs := h.paths_same
  have hs' := h.symm.paths_same
  rw [Bool.eq_iff_iff]
  simp only [isJoined, Bool.and_eq_true, isConnected_iff, asFeed]
  exact ⟨fun ⟨h1, h2⟩ => have h2' := conn hs.1 hs.2 h2; ⟨h.joins h2' h1, h2'⟩,
    fun ⟨h1, h2⟩ => have h2' := conn hs'.1 hs'.2 h2; ⟨h.symm.joins h2' h1, h2'⟩⟩

end JinagaSpec
