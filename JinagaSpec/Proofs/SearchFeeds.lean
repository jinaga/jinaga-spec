import JinagaSpec.Proofs.SearchForms

/-!
# SearchFeeds (jinaga-spec#116, S4)

The feeds of a level whose matches have no positive condition and only
negative conditions on one match of path conditions (`mem_levelFeeds`). See
`Proofs/Membership.lean` for the whole proof.
-/
namespace JinagaSpec

/-! ## The feeds of a flat level -/

/-- The filter a negative condition leaves on a feed that goes on past it. -/
def filterOf (ns : List Match) : Condition := .existential false (level ns)

/-- The feed `Q` filtered by each negative condition of `negs`, in order. -/
def addFilters (negs : List (List Match)) (Q : List Match) : List Match :=
  negs.foldl (fun Q ns => addLast (filterOf ns) Q) Q

/-- The feed `P` gone on through each match of `ms` and past all its
negative conditions. -/
def walked (P : List Match) : List Match → List Match
  | [] => P
  | m :: ms => walked (addFilters m.negatives (P ++ [m.paths])) ms

/-- A match with no positive existential condition. -/
def NoPositive (m : Match) : Prop := ∀ ms, Condition.existential true ms ∉ m.conditions

theorem flattenConditions_noPositive {lift : List Match → Bool} :
    ∀ {cs : List Condition}, (∀ ms, Condition.existential true ms ∉ cs) → flattenConditions lift cs = (cs, [])
  | [], _ => by simp [flattenConditions]
  | c :: cs, h => by
    have ih := flattenConditions_noPositive (lift := lift) (cs := cs) fun ms hm => h ms (List.mem_cons_of_mem _ hm)
    simp only [flattenConditions, ih]
    split
    · exact absurd (List.mem_cons_self ..) (h _)
    · rfl

theorem flatten_single {m : Match} (h : NoPositive m) : flatten [m] = [m] := by
  obtain ⟨u, cs⟩ := m
  have := flattenConditions_noPositive (lift := fun _ => true) (cs := cs) fun ms hm => h ms (by simpa using hm)
  simp [flatten, flattenMatches_cons, this, flattenMatches]

theorem level_single {m : Match} (h : NoPositive m) : level [m] = [m.paths] := by
  simp [level, flatten_single h]

theorem negativesOf_single {m : Match} (h : NoPositive m) : negativesOf [m] = m.negatives := by
  simp [negativesOf, flatten_single h]

/-- A negative condition on one match of path conditions alone. -/
def PathNegative (ns : List Match) : Prop := ∃ x, ns = [x] ∧ ∀ c ∈ x.conditions, c.isPath = true

theorem PathNegative.noPositive {x : Match} (h : ∀ c ∈ x.conditions, c.isPath = true) : NoPositive x :=
  fun ms hm => by simpa [Condition.isPath] using h _ hm

theorem PathNegative.negativesOf {ns : List Match} (h : PathNegative ns) : negativesOf ns = [] := by
  obtain ⟨x, rfl, hx⟩ := h
  rw [negativesOf_single (PathNegative.noPositive hx)]
  obtain ⟨u, cs⟩ := x
  simp only [Match.negatives, List.filterMap_eq_nil_iff]
  intro c hc
  have := hx c hc
  cases c <;> simp_all [Condition.isPath]

/-- **The feeds of the negative conditions `negs` after `Q`**, when none has
a negative condition of its own: for each, `Q` filtered by those before it
and then its level; and the continuation's of `Q` filtered by all of them. -/
theorem mem_negFeeds {k : List Match → List (List Match)} :
    ∀ {Q : List Match} {negs : List (List Match)}, (∀ ns ∈ negs, negativesOf ns = []) → ∀ {F : List Match},
      F ∈ negFeeds k Q negs ↔ (∃ a ns b, negs = a ++ ns :: b ∧ F = addFilters a Q ++ level ns) ∨
        F ∈ k (addFilters negs Q)
  | Q, [], _, F => by simp [negFeeds, addFilters]
  | Q, ns :: rest, h, F => by
    have ih := mem_negFeeds (k := k) (Q := addLast (filterOf ns) Q) (negs := rest)
      (fun ns' hns' => h ns' (List.mem_cons_of_mem _ hns')) (F := F)
    have hn : negativesOf ns = [] := h ns (List.mem_cons_self ..)
    simp only [negFeeds, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
      Subtype.exists]
    rw [show addLast (.existential false (level ns)) Q = addLast (filterOf ns) Q from rfl]
    constructor
    · rintro (rfl | hF | ⟨a, ha, -⟩)
      · exact .inl ⟨[], ns, rest, rfl, by simp [addFilters]⟩
      · rcases ih.1 hF with ⟨a, ns', b, rfl, rfl⟩ | hk
        · exact .inl ⟨ns :: a, ns', b, rfl, by simp [addFilters]⟩
        · exact .inr hk
      · rw [hn] at ha; cases ha
    · rintro (⟨a, ns', b, hab, rfl⟩ | hk)
      · cases a with
        | nil => cases hab; exact .inl (by simp [addFilters])
        | cons a0 a =>
          simp only [List.cons_append, List.cons.injEq] at hab
          obtain ⟨rfl, rfl⟩ := hab
          exact .inr (.inl (ih.2 (.inl ⟨a, ns', b, rfl, by simp [addFilters]⟩)))
      · exact .inr (.inl (ih.2 (.inr hk)))

/-- A flat match: no positive existential condition, and each negative one
on one match of path conditions alone. -/
def FlatMatch (m : Match) : Prop := NoPositive m ∧ ∀ ns ∈ m.negatives, PathNegative ns

/-- **The feeds of a flat level after `P`**: for each match and each of its
negative conditions, `P` gone on through the matches before it, then the
match filtered by its negative conditions before that one, then that one's
level; and the continuation's of `P` gone on through every match. -/
theorem mem_levelFeeds {k : List Match → List (List Match)} :
    ∀ {P ms : List Match}, (∀ m ∈ ms, FlatMatch m) → ∀ {F : List Match},
      F ∈ levelFeeds k P ms ↔ (∃ pre m post a ns b, ms = pre ++ m :: post ∧ m.negatives = a ++ ns :: b ∧
        F = addFilters a (walked P pre ++ [m.paths]) ++ level ns) ∨ F ∈ k (walked P ms)
  | P, [], _, F => by simp [levelFeeds, walked]
  | P, m :: rest, h, F => by
    have hm := h m (List.mem_cons_self ..)
    have ih := mem_levelFeeds (k := k) (P := addFilters m.negatives (P ++ [m.paths])) (ms := rest)
      (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) (F := F)
    rw [levelFeeds, level_single hm.1, negativesOf_single hm.1,
      mem_negFeeds fun ns hns => (hm.2 ns hns).negativesOf, ih]
    simp only [walked]
    constructor
    · rintro (⟨a, ns, b, hab, rfl⟩ | ⟨pre, m', post, a, ns, b, rfl, hab, rfl⟩ | hk)
      · exact .inl ⟨[], m, rest, a, ns, b, rfl, hab, by simp [walked]⟩
      · exact .inl ⟨m :: pre, m', post, a, ns, b, rfl, hab, by simp [walked]⟩
      · exact .inr hk
    · rintro (⟨pre, m', post, a, ns, b, hpre, hab, rfl⟩ | hk)
      · cases pre with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hpre
          exact .inl ⟨a, ns, b, hab, by simp [walked]⟩
        | cons p pre =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hpre
          exact .inr (.inl ⟨pre, m', post, a, ns, b, rfl, hab, by simp [walked]⟩)
      · exact .inr (.inr hk)

/-! ## What a feed holds -/

/-- Some match of the feed holds the condition. -/
def CondIn (Q : List Match) (c : Condition) : Prop := ∃ m ∈ Q, c ∈ m.conditions

theorem unknowns_addLast (c : Condition) : ∀ Q : List Match, (addLast c Q).map (·.unknown) = Q.map (·.unknown)
  | [] => rfl
  | [.mk u cs] => rfl
  | m :: m' :: ms => by
    rw [show addLast c (m :: m' :: ms) = m :: addLast c (m' :: ms) from rfl, List.map_cons, unknowns_addLast c (m' :: ms)]
    rfl

theorem condIn_addLast {c d : Condition} : ∀ {Q : List Match}, Q ≠ [] → (CondIn (addLast c Q) d ↔ CondIn Q d ∨ d = c)
  | [], hQ => absurd rfl hQ
  | [.mk u cs], _ => by simp [CondIn, addLast, Match.addCondition, or_comm]
  | m :: m' :: ms, _ => by
    rw [show addLast c (m :: m' :: ms) = m :: addLast c (m' :: ms) from rfl]
    have ih := condIn_addLast (c := c) (d := d) (Q := m' :: ms) (List.cons_ne_nil _ _)
    simp only [CondIn, List.mem_cons, exists_eq_or_imp] at ih ⊢
    rw [ih]; constructor
    · rintro (h | h | h) <;> simp [h]
    · rintro ((h | h) | h) <;> simp [h]

theorem unknowns_addFilters : ∀ (negs : List (List Match)) (Q : List Match),
    (addFilters negs Q).map (·.unknown) = Q.map (·.unknown)
  | [], _ => rfl
  | ns :: negs, Q => by
    rw [show addFilters (ns :: negs) Q = addFilters negs (addLast (filterOf ns) Q) from rfl,
      unknowns_addFilters, unknowns_addLast]

theorem addFilters_ne_nil : ∀ (negs : List (List Match)) {Q : List Match}, Q ≠ [] → addFilters negs Q ≠ []
  | [], _, h => h
  | ns :: negs, Q, h => by
    rw [show addFilters (ns :: negs) Q = addFilters negs (addLast (filterOf ns) Q) from rfl]
    refine addFilters_ne_nil negs fun h' => h ?_
    have := congrArg List.length (unknowns_addLast (filterOf ns) Q)
    rw [h'] at this; simpa using this.symm

theorem condIn_addFilters {d : Condition} : ∀ (negs : List (List Match)) {Q : List Match}, Q ≠ [] →
    (CondIn (addFilters negs Q) d ↔ CondIn Q d ∨ ∃ ns ∈ negs, d = filterOf ns)
  | [], _, _ => by simp [addFilters]
  | ns :: negs, Q, hQ => by
    rw [show addFilters (ns :: negs) Q = addFilters negs (addLast (filterOf ns) Q) from rfl,
      condIn_addFilters negs (fun h => by
        have := congrArg List.length (unknowns_addLast (filterOf ns) Q)
        rw [h] at this; exact hQ (List.eq_nil_of_length_eq_zero (by simpa using this.symm))),
      condIn_addLast hQ]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem condIn_append {Q R : List Match} {d : Condition} : CondIn (Q ++ R) d ↔ CondIn Q d ∨ CondIn R d := by
  simp [CondIn, or_and_right, exists_or]

theorem condIn_paths {m : Match} {d : Condition} : CondIn [m.paths] d ↔ d ∈ m.conditions ∧ d.isPath = true := by
  obtain ⟨u, cs⟩ := m; simp [CondIn, Match.paths]

theorem unknowns_walked : ∀ (P ms : List Match), (walked P ms).map (·.unknown) = (P ++ ms).map (·.unknown)
  | P, [] => by simp [walked]
  | P, m :: ms => by
    rw [walked, unknowns_walked, List.map_append, unknowns_addFilters]
    obtain ⟨u, cs⟩ := m; simp [Match.paths]

theorem condIn_walked {d : Condition} : ∀ (P ms : List Match), CondIn (walked P ms) d ↔
    CondIn P d ∨ (∃ m ∈ ms, d ∈ m.conditions ∧ d.isPath = true) ∨ ∃ m ∈ ms, ∃ ns ∈ m.negatives, d = filterOf ns
  | P, [] => by simp [walked]
  | P, m :: ms => by
    rw [walked, condIn_walked, condIn_addFilters _ (by simp), condIn_append, condIn_paths]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (((h | h) | h) | h | h)
      · exact .inl h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr (.inr h))
    · rintro (h | (h | h) | h | h)
      · exact .inl (.inl (.inl h))
      · exact .inl (.inl (.inr h))
      · exact .inr (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inr h)

end JinagaSpec
