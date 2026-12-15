import Std.Data.String.ToNat
import JinagaSpec.Proofs.Scoped

/-!
# Basic facts about evaluation and the split's helpers
-/
namespace JinagaSpec

/-- One match: some fact of the unknown's type satisfies the match's
conditions, and the rest of the matches have a solution from there. -/
theorem mem_evalMatches_cons {g : Graph} {env : Env} {u : Label} {cs : List Condition}
    {rest : List Match} {e2 : Env} :
    e2 ∈ evalMatches g env (.mk u cs :: rest) ↔
      ∃ f ∈ g, f.type = u.type ∧ allHold g (env.bind u.name f.id) u.name cs = true ∧
        e2 ∈ evalMatches g (env.bind u.name f.id) rest := by
  simp only [evalMatches, List.mem_flatMap, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨f, ⟨hf, ht⟩, h⟩
    by_cases hc : allHold g (env.bind u.name f.id) u.name cs = true
    · simp only [hc, ite_true] at h
      exact ⟨f, hf, ht, hc, h⟩
    · simp [hc] at h
  · rintro ⟨f, hf, ht, hc, h⟩
    exact ⟨f, ⟨hf, ht⟩, by simp only [hc, ite_true]; exact h⟩

theorem mem_evalMatches_append {g : Graph} {env : Env} {ms1 ms2 : List Match} {e2 : Env} :
    e2 ∈ evalMatches g env (ms1 ++ ms2) ↔
      ∃ e ∈ evalMatches g env ms1, e2 ∈ evalMatches g e ms2 := by
  induction ms1 generalizing env with
  | nil => simp [evalMatches]
  | cons m ms ih =>
    obtain ⟨u, cs⟩ := m
    rw [List.cons_append]
    simp only [mem_evalMatches_cons, ih]
    constructor
    · rintro ⟨f, hf, ht, hc, e, he, h⟩
      exact ⟨e, ⟨f, hf, ht, hc, he⟩, h⟩
    · rintro ⟨e, ⟨f, hf, ht, hc, he⟩, h⟩
      exact ⟨f, hf, ht, hc, e, he, h⟩

theorem allHold_eq_all {g : Graph} {env : Env} {u : Name} :
    ∀ cs : List Condition, allHold g env u cs = cs.all (holds g env u)
  | [] => rfl
  | c :: cs => by simp [allHold, allHold_eq_all cs]

theorem allHold_append {g : Graph} {env : Env} {u : Name} {a b : List Condition} :
    allHold g env u (a ++ b) = (allHold g env u a && allHold g env u b) := by
  induction a with
  | nil => simp [allHold]
  | cons c cs ih => simp [allHold, ih, Bool.and_assoc]

/-- Only the labels a match list declares change. -/
theorem evalMatches_frame {g : Graph} {ms : List Match} :
    ∀ {env e' : Env}, e' ∈ evalMatches g env ms →
      ∀ x, x ∉ ms.map (·.unknown.name) → e' x = env x := by
  induction ms with
  | nil =>
    intro env e' h x _
    simp [evalMatches] at h
    subst h
    rfl
  | cons m ms ih =>
    obtain ⟨u, cs⟩ := m
    intro env e' h x hx
    obtain ⟨f, _, _, _, h'⟩ := mem_evalMatches_cons.mp h
    have hxu : x ≠ u.name := fun heq => hx (by simp [heq])
    have hxms : x ∉ ms.map (·.unknown.name) := fun hmem => hx (by simp [hmem])
    rw [ih h' x hxms]
    simp [Env.bind, hxu]

/-! ## Split labels -/

theorem splitLabel_injective {i j : Nat} (h : splitLabel i = splitLabel j) : i = j := by
  simp only [splitLabel, toString] at h
  exact Nat.repr_injective ((String.append_right_inj "__s").mp h)

/-- A split label is reserved, so it is not a label the specification declares. -/
theorem isReserved_splitLabel (i : Nat) : isReserved (splitLabel i) = true := by
  simp only [isReserved, splitLabel, toString]
  simp

/-! ## Small shared facts

Used by more than one proof file, so stated once here instead of once per
file. -/

/-- The two halves of `span` make up the list. -/
theorem span_loop_append (p : Match → Bool) :
    ∀ (l acc : List Match), (List.span.loop p l acc).1 ++ (List.span.loop p l acc).2 = acc.reverse ++ l := by
  intro l
  induction l with
  | nil => intro acc; simp [List.span.loop]
  | cons a as ih =>
    intro acc
    simp only [List.span.loop]
    cases p a <;> simp [ih]

/-- The labels a list of matches binds. -/
def names (ms : List Match) : List Name := ms.map (·.unknown.name)

theorem scopeAfter_eq : ∀ (S : List Name) (ms : List Match), scopeAfter S ms = (names ms).reverse ++ S
  | _, [] => rfl
  | S, m :: ms => by simp [scopeAfter, scopeAfter_eq _ ms, names]

theorem declaredInMatches_flatMap : ∀ ms : List Match,
    declaredInMatches ms = ms.flatMap fun m => m.unknown.name :: declaredInConditions m.conditions
  | [] => rfl
  | .mk _ _ :: ms => by simp [declaredInMatches, declaredInMatches_flatMap ms]

theorem declaredInConditions_flatMap : ∀ cs : List Condition, declaredInConditions cs = cs.flatMap declaredInCondition
  | [] => rfl
  | _ :: cs => by simp [declaredInConditions, declaredInConditions_flatMap cs]

theorem declaredInMatches_perm {l l' : List Match} (hp : l.Perm l') :
    (declaredInMatches l).Perm (declaredInMatches l') := by
  rw [declaredInMatches_flatMap, declaredInMatches_flatMap]; exact hp.flatMap_right _

theorem declaredInConditions_perm {l l' : List Condition} (hp : l.Perm l') :
    (declaredInConditions l).Perm (declaredInConditions l') := by
  rw [declaredInConditions_flatMap, declaredInConditions_flatMap]; exact hp.flatMap_right _

theorem declaredInConditions_append (a b : List Condition) :
    declaredInConditions (a ++ b) = declaredInConditions a ++ declaredInConditions b := by
  simp [declaredInConditions_flatMap]

theorem declaredInMatches_append (a b : List Match) :
    declaredInMatches (a ++ b) = declaredInMatches a ++ declaredInMatches b := by
  induction a with
  | nil => rfl
  | cons m a ih => obtain ⟨u, cs⟩ := m; simp [declaredInMatches, ih]

theorem Graph.mem_of_factOf_eq_some {g : Graph} {id : FactId} {fact : Fact}
    (h : g.factOf id = some fact) : fact ∈ g := by
  unfold Graph.factOf at h
  exact List.mem_of_find?_eq_some h

theorem factOf_of_mem {g : Graph} (hu : g.IdsUnique) {f : Fact} (hf : f ∈ g) : g.factOf f.id = some f := by
  unfold Graph.factOf
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun x : Fact => x.id == f.id) |>.mpr ⟨f, hf, beq_self_eq_true _⟩)
  rw [ha, hu a (List.mem_of_find?_eq_some ha) f hf (by simpa using List.find?_some ha)]

/-- A member's length is at most the whole `flatMap`'s. -/
theorem length_le_flatMap {α β : Type} (g : α → List β) : ∀ {l : List α} {a : α}, a ∈ l → (g a).length ≤ (l.flatMap g).length
  | b :: l, a, h => by
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := length_le_flatMap g h; omega

mutual
  theorem Condition.eq_of_beq : ∀ {a b : Condition}, Condition.beq a b = true → a = b
    | .path _, .path _, h => by simp [Condition.beq] at h; rw [h]
    | .existential _ _, .existential _ _, h => by
      simp only [Condition.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, Match.eq_of_beqList h.2]
    | .path _, .existential _ _, h | .existential _ _, .path _, h => by simp [Condition.beq] at h

  theorem Match.eq_of_beqList : ∀ {a b : List Match}, Match.beqList a b = true → a = b
    | [], [], _ => rfl
    | .mk _ _ :: _, .mk _ _ :: _, h => by
      simp only [Match.beqList, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, Condition.eq_of_beqList h.1.2, Match.eq_of_beqList h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [Match.beqList] at h

  theorem Condition.eq_of_beqList : ∀ {a b : List Condition}, Condition.beqList a b = true → a = b
    | [], [], _ => rfl
    | _ :: _, _ :: _, h => by
      simp only [Condition.beqList, Bool.and_eq_true] at h
      rw [Condition.eq_of_beq h.1, Condition.eq_of_beqList h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [Condition.beqList] at h
end

/-- `==` on conditions is equality. -/
theorem Condition.eq_of_beq' {a b : Condition} (h : (a == b) = true) : a = b := Condition.eq_of_beq h

/-- `==` on matches is equality. -/
theorem Match.eq_of_beq' {a b : Match} (h : (a == b) = true) : a = b := by
  have := Match.eq_of_beqList (a := [a]) (b := [b]) h; simpa using this

mutual
  theorem Projection.eq_of_beq : ∀ {a b : Projection}, Projection.beq a b = true → a = b
    | .fact _, .fact _, h => by simp [Projection.beq] at h; rw [h]
    | .composite _, .composite _, h => by rw [Component.eq_of_beqList h]
    | .fact _, .composite _, h | .composite _, .fact _, h => by simp [Projection.beq] at h

  theorem Component.eq_of_beqList : ∀ {a b : List Component}, Component.beqList a b = true → a = b
    | [], [], _ => rfl
    | _ :: _, _ :: _, h => by
      simp only [Component.beqList, Bool.and_eq_true] at h
      rw [Component.eq_of_beq h.1, Component.eq_of_beqList h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [Component.beqList] at h

  theorem Component.eq_of_beq : ∀ {a b : Component}, Component.beq a b = true → a = b
    | .fact _ _, .fact _ _, h => by
      simp only [Component.beq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
    | .specification _ _ _, .specification _ _ _, h => by
      simp only [Component.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, Match.eq_of_beqList h.1.2, Projection.eq_of_beq h.2]
    | .field .., .field .., h => by
      simp only [Component.beq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
    | .hash .., .hash .., h => by
      simp only [Component.beq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
    | .fact .., .field .., h | .fact .., .hash .., h | .fact .., .specification .., h
    | .field .., .fact .., h | .field .., .hash .., h | .field .., .specification .., h
    | .hash .., .fact .., h | .hash .., .field .., h | .hash .., .specification .., h
    | .specification .., .fact .., h | .specification .., .field .., h | .specification .., .hash .., h => by
      simp [Component.beq] at h
end

/-- `exists ms` holds exactly when `ms` has a solution. -/
theorem holds_exists {G : Graph} {env : Env} {u : Name} {ms : List Match} :
    holds G env u (.existential true ms) = true ↔ ∃ σ, σ ∈ evalMatches G env ms := by
  simp only [holds]
  cases h : evalMatches G env ms <;> simp

/-- `notExists ms` holds exactly when `ms` has no solution. -/
theorem holds_notExists {G : Graph} {env : Env} {u : Name} {ms : List Match} :
    holds G env u (.existential false ms) = true ↔ ∀ σ, σ ∉ evalMatches G env ms := by
  simp only [holds]
  cases h : evalMatches G env ms <;> simp
  exact ⟨_, fun h => (h rfl).elim⟩

/-- Predicates that agree on a list's members give the same `all`. -/
theorem all_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.all_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]

/-- Functions that agree on a list's members give the same `flatMap`. -/
theorem flatMap_congr {l : List α} {g h : α → List β} (he : ∀ x ∈ l, g x = h x) :
    l.flatMap g = l.flatMap h := by
  simp only [List.flatMap_def]
  congr 1
  exact List.map_congr_left he

/-- A `flatMap` over a list's `attach` that reads only the values is the
`flatMap` over the list. -/
theorem flatMap_attach_val {α β : Type} {l : List α} (F : α → List β) : l.attach.flatMap (fun a => F a.1) = l.flatMap F := by
  simp [List.flatMap_def]

/-- Appending to a graph keeps every lookup the graph already answers. -/
theorem Graph.factOf_append {g : Graph} (h : g.factOf k = some f) (g' : Graph) :
    (g ++ g').factOf k = some f := by
  simp [Graph.factOf, List.find?_append] at h ⊢; simp [h]

/-- Two members of a list whose `flatMap` is nodup share no element. -/
theorem flatMap_apart {α β : Type} {f : α → List β} : ∀ {l : List α}, (l.flatMap f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → ∀ y ∈ f a, y ∉ f b
  | [], _, _, _, h, _, _, _, _, _ => absurd h List.not_mem_nil
  | _ :: _, h, a, b, ha, hb, hne, y, hya, hyb => by
    rw [List.flatMap_cons] at h
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact hne rfl
    · exact h3 y hya y (List.mem_flatMap.2 ⟨b, hb', hyb⟩) rfl
    · exact h3 y hyb y (List.mem_flatMap.2 ⟨a, ha', hya⟩) rfl
    · exact flatMap_apart h2 ha' hb' hne y hya hyb

/-- A value two members of a list hold, under a nodup `flatMap`, makes them one. -/
theorem eq_of_nodup_flatMap {α β : Type} {f : α → List β} {y : β} {L : List α} {a b : α} (h : (L.flatMap f).Nodup)
    (ha : a ∈ L) (hb : b ∈ L) (hya : y ∈ f a) (hyb : y ∈ f b) : a = b :=
  Classical.byContradiction fun hne => flatMap_apart h ha hb hne y hya hyb

/-- Each member's image, under a nodup `flatMap`, is nodup. -/
theorem nodup_flatMap_of_mem {α β : Type} {f : α → List β} : ∀ {l : List α}, (l.flatMap f).Nodup →
    ∀ {a : α}, a ∈ l → (f a).Nodup
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, h, _, ha => by
    rw [List.flatMap_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact (List.nodup_append.1 h).1
    · exact nodup_flatMap_of_mem (List.nodup_append.1 h).2.1 ha

end JinagaSpec
