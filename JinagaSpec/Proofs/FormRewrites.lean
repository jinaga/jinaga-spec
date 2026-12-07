import JinagaSpec.Proofs.FeedIdentity
import JinagaSpec.Proofs.DistinctLabels

/-!
# Equivalence composes, and a writing keeps the form (jinaga-spec#130)

* **Equivalence is transitive** (`Specification.equivUnder_trans`): forms
  equivalent under the pairing of givens `o` with `o'`, and `o'` with `o''`,
  are equivalent under the pairing of `o` with `o''`, the two bijections of
  the givens composed. Equivalence reads its correspondence as a set of pairs
  (`Form.equiv_congr`), and any two bijections can be written so that the
  second's first labels are the first's second, so this is composition in
  general. It is the transitivity of key equality (`canonKey_iff`).
* **A writing keeps the form** (`Specification.form_rewrites`): a canonical
  specification written again (`Specification.Rewrites`: its unknowns renamed
  legally, and the matches of every level and the conditions of every match
  in any order) uses the same givens and has an equivalent form, each given
  paired with itself. The writing need not be canonical: a reordering can
  put a match before the one it names (`swapped-out-of-scope`). If it is
  canonical too, it has the same canonical key
  (`Specification.canon_rewrites`), and a feed written again has the same
  identity (`Feed.key_rewrites`).
* **A form reads a level's existential conditions as one set**
  (`LevelRel`, `Specification.RenamedAs.form`): which match each is written
  on changes nothing. So two canonical feeds whose matches are one another's
  in another order, each negative condition on any match of its level, are
  one established feed (`Specification.sameFeed_of_levelRel`), as an
  excluding feed cut at what its condition depends on is a writing's
  (jinaga-spec#156).

A writing changes a form only in the names of its nodes: the merging of
aliases (`mergeTarget`) merges a class of labels joined by equalities into
its first unknown, and which unknown is first depends on the order. The
proof pairs each node with the node its unknown's renaming stands for
(`levelForm_rewrites`). That needs the closure of the equalities to be the
whole class, whatever their order (`closure_joined`): each of its steps
that adds a label joins one more equality, so the steps stop growing within
as many steps as there are equalities.
-/
namespace JinagaSpec

/-! ## Equivalence is transitive -/

/-- **Equivalence is transitive**: the pairings of the givens by place
compose. -/
theorem Specification.equivUnder_trans {s t u : Specification} {o o' o'' : List Label} (hs : s.canonical = true)
    (ht : t.canonical = true) (hu : u.canonical = true) (hp : o.Perm s.usedGiven) (hp' : o'.Perm t.usedGiven)
    (hp'' : o''.Perm u.usedGiven) (hty : o.map (·.type) = o'.map (·.type)) (hty' : o'.map (·.type) = o''.map (·.type))
    (h : Form.EquivUnder ((o.map (·.name)).zip (o'.map (·.name))) s.form t.form)
    (h' : Form.EquivUnder ((o'.map (·.name)).zip (o''.map (·.name))) t.form u.form) :
    Form.EquivUnder ((o.map (·.name)).zip (o''.map (·.name))) s.form u.form :=
  (canonKey_iff hs hu hp hp'' (hty.trans hty')).1
    (((canonKey_iff hs ht hp hp' hty).2 h).trans ((canonKey_iff ht hu hp' hp'' hty').2 h'))

/-! ## The closure of the equalities is a class -/

theorem countP_lt {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x → q x) → (∃ x ∈ l, q x ∧ ¬p x) →
    l.countP p < l.countP q
  | [], _, ⟨_, h, _⟩ => nomatch h
  | a :: l, h, ⟨x, hx, hq, hp⟩ => by
    have hle := List.countP_mono_left (l := l) fun y hy => h y (.tail _ hy)
    have h0 := h a (.head _)
    simp only [List.countP_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [hq, hp]; omega
    · have := countP_lt (fun y hy => h y (.tail _ hy)) ⟨x, hx, hq, hp⟩
      cases hpa : p a <;> cases hqa : q a <;> simp_all <;> omega

/-- **The closure is a union of classes**: a step that adds a label joins one
more equality, so within as many steps as there are equalities a step adds
none, and none after it does. -/
theorem closure_joined (eqs : List (Name × Name)) (x : Name) : Joined eqs (· ∈ closure eqs x) := by
  let S k := (List.range k).foldl (fun xs _ => linked eqs xs) [x]
  have hS : ∀ k, S (k + 1) = linked eqs (S k) := fun k => by simp [S, List.range_succ, List.foldl_append]
  have hmono : ∀ {xs ys}, (∀ y ∈ xs, y ∈ ys) → ∀ y ∈ linked eqs xs, y ∈ linked eqs ys := fun h y hy => by
    rcases mem_linked.1 hy with hy | ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact mem_linked.2 (.inl (h y hy))
    · exact mem_linked.2 (.inr ⟨p, hp, .inl ⟨h _ h1, h2⟩⟩)
    · exact mem_linked.2 (.inr ⟨p, hp, .inr ⟨h _ h1, h2⟩⟩)
  have hgrow : ∀ j i, ∀ y ∈ S j, y ∈ S (j + i) := fun j i => by
    induction i with
    | zero => exact fun _ h => h
    | succ i ih => exact fun y hy => by rw [← Nat.add_assoc, hS]; exact mem_linked.2 (.inl (ih y hy))
  let cnt (xs : List Name) := eqs.countP fun p => xs.contains p.1 && xs.contains p.2
  have hcnt : ∀ k, (∃ y ∈ S (k + 1), y ∉ S k) → cnt (S k) < cnt (S (k + 1)) := fun k ⟨y, hy, hn⟩ => by
    rw [hS] at hy ⊢
    refine countP_lt (fun p _ h => ?_) ?_
    · simp only [Bool.and_eq_true, List.contains_iff_mem] at h ⊢
      exact ⟨mem_linked.2 (.inl h.1), mem_linked.2 (.inl h.2)⟩
    · rcases mem_linked.1 hy with hy | ⟨p, hp, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
      · exact absurd hy hn
      · exact ⟨p, hp, by simp [hn, mem_linked.2 (.inl h1), hy]⟩
      · exact ⟨p, hp, by simp [hn, mem_linked.2 (.inl h1), hy]⟩
  have hstop : ∃ j, j ≤ eqs.length ∧ ∀ y ∈ S (j + 1), y ∈ S j := by
    refine Classical.byContradiction fun h => ?_
    have : ∀ k, k ≤ eqs.length + 1 → k ≤ cnt (S k) := fun k => by
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih => exact fun hk => Nat.lt_of_le_of_lt (ih (by omega)) (hcnt k (Classical.byContradiction fun h' =>
          h ⟨k, by omega, fun y hy => Classical.byContradiction fun hn => h' ⟨y, hy, hn⟩⟩))
    have h2 : cnt (S (eqs.length + 1)) ≤ eqs.length := List.countP_le_length
    have := this _ (Nat.le_refl _)
    omega
  obtain ⟨j, hj, hc⟩ := hstop
  have hback : ∀ i, ∀ y ∈ S (j + i), y ∈ S j := fun i => by
    induction i with
    | zero => exact fun _ h => h
    | succ i ih =>
      intro y hy
      rw [← Nat.add_assoc, hS] at hy
      exact hc y (by rw [hS]; exact hmono ih y hy)
  have hC : ∀ y, y ∈ closure eqs x ↔ y ∈ S j := fun y => by
    have : closure eqs x = S (j + (eqs.length + 1 - j)) := by
      simp only [closure, S]; congr 2; omega
    rw [this]
    exact ⟨hback _ y, hgrow _ _ y⟩
  intro p hp
  simp only [hC]
  constructor
  · intro h; exact hc _ (by rw [hS]; exact mem_linked.2 (.inr ⟨p, hp, .inl ⟨h, rfl⟩⟩))
  · intro h; exact hc _ (by rw [hS]; exact mem_linked.2 (.inr ⟨p, hp, .inr ⟨h, rfl⟩⟩))

/-- Two labels' closures are one class when one holds the other. -/
theorem closure_class {eqs : List (Name × Name)} {x y : Name} (h : y ∈ closure eqs x) (z : Name) :
    z ∈ closure eqs y ↔ z ∈ closure eqs x := by
  have hx : x ∈ closure eqs y := Classical.byContradiction fun hx =>
    closure_least (Z := (· ∉ closure eqs y)) (fun p hp => not_congr (closure_joined eqs y p hp)) hx y h
      (mem_closure_self eqs y)
  exact ⟨closure_least (closure_joined eqs x) h z, closure_least (closure_joined eqs y) hx z⟩

/-! ## Merging, by class -/

/-- Whether `mergeTarget` merges the class `P`. -/
def mergesBy (outer locals : List Label) (P : Name → Bool) : Bool :=
  match (locals.filter (P ·.name)).head? with
  | none => false
  | some l => ((outer.filter (P ·.name)) ++ locals.filter (P ·.name)).all (·.type == l.type) &&
      decide ((outer.filter (P ·.name)).length ≤ 1)

/-- The label `mergeTarget` merges the class `P` into, if it merges it. -/
def mergedBy (outer locals : List Label) (P : Name → Bool) : Name :=
  match (locals.filter (P ·.name)).head? with
  | none => ""
  | some l => ((outer.filter (P ·.name)).head?.map (·.name)).getD l.name

theorem mergeTarget_eq (outer locals : List Label) (eqs : List (Name × Name)) (x : Name) :
    mergeTarget outer locals eqs x = if mergesBy outer locals (closure eqs x).contains then
      mergedBy outer locals (closure eqs x).contains else x := by
  unfold mergeTarget mergesBy mergedBy
  dsimp only
  split <;> rename_i h <;> simp only [h] <;> split <;> simp_all

theorem mergesBy_congr {outer locals : List Label} {c c' : List Name} (h : ∀ z, z ∈ c ↔ z ∈ c') :
    mergesBy outer locals c.contains = mergesBy outer locals c'.contains ∧
      mergedBy outer locals c.contains = mergedBy outer locals c'.contains := by
  have : c.contains = c'.contains := funext fun z => Bool.eq_iff_iff.2 (by simp [h])
  rw [this]; exact ⟨rfl, rfl⟩

theorem length_le_one_iff {α : Type} : ∀ {l : List α}, l.Nodup → (l.length ≤ 1 ↔ ∀ a ∈ l, ∀ b ∈ l, a = b)
  | [], _ | [_], _ => by simp
  | a :: b :: l, h => by
    simp only [List.length_cons, List.mem_cons]
    refine ⟨fun h => by omega, fun h' => absurd (h' a (.inl rfl) b (.inr (.inl rfl))) ?_⟩
    exact fun e => (List.nodup_cons.1 h).1 (e ▸ List.mem_cons_self)

theorem eq_of_length_le_one {α : Type} : ∀ {l : List α}, l.length ≤ 1 → ∀ a ∈ l, ∀ b ∈ l, a = b
  | [], _ | [_], _ => by simp
  | _ :: _ :: _, h => by simp at h

/-- **What merging asks of a class**: an unknown in it, one type, and at most
one outer label. -/
theorem mergesBy_iff {outer locals : List Label} {P : Name → Bool} (hnd : outer.Nodup) :
    mergesBy outer locals P = true ↔ (∃ l ∈ locals, P l.name) ∧
      (∀ a ∈ outer ++ locals, P a.name → ∀ b ∈ outer ++ locals, P b.name → a.type = b.type) ∧
      ∀ a ∈ outer, P a.name → ∀ b ∈ outer, P b.name → a = b := by
  unfold mergesBy
  split
  · rename_i h
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro ⟨l, hl, hP⟩
    simp at h
    exact absurd hP (by simpa using h l hl)
  · rename_i l h
    have hl := List.mem_of_mem_head? h
    rw [List.mem_filter] at hl
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
      length_le_one_iff (hnd.filter _), List.mem_append, List.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨l, hl⟩, fun a ha hPa b hb hPb => ?_, fun a ha hPa b hb hPb => h2 a ⟨ha, hPa⟩ b ⟨hb, hPb⟩⟩
      rw [h1 a (ha.imp (⟨·, hPa⟩) (⟨·, hPa⟩)),
        h1 b (hb.imp (⟨·, hPb⟩) (⟨·, hPb⟩))]
    · rintro ⟨-, h2, h3⟩
      exact ⟨fun a ha => h2 a (by rcases ha with ha | ha <;> simp [ha.1]) (by rcases ha with ha | ha <;> exact ha.2)
        l (by simp [hl.1]) hl.2, fun a ha b hb => h3 a ha.1 ha.2 b hb.1 hb.2⟩

/-- A merged class with an outer label is merged into it; one without, into
one of its unknowns. -/
theorem mergedBy_spec {outer locals : List Label} {P : Name → Bool} (hm : mergesBy outer locals P = true) :
    (∀ o ∈ outer, P o.name = true → mergedBy outer locals P = o.name) ∧
      ((∀ o ∈ outer, P o.name = false) → ∃ l ∈ locals, P l.name = true ∧ mergedBy outer locals P = l.name) := by
  unfold mergesBy at hm
  unfold mergedBy
  split at hm
  · simp at hm
  · rename_i l h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    have hl := List.mem_filter.1 (List.mem_of_mem_head? h)
    refine ⟨fun o ho hP => ?_, fun hno => ⟨l, hl.1, hl.2, ?_⟩⟩
    · cases h' : (outer.filter (P ·.name)).head? with
      | none => simp at h'; exact absurd hP (by simpa using h' o ho)
      | some o' =>
        simp only [Option.map_some, Option.getD_some]
        rw [eq_of_length_le_one hm.2 _ (List.mem_of_mem_head? h') o (List.mem_filter.2 ⟨ho, hP⟩)]
    · rw [show outer.filter (P ·.name) = [] from List.filter_eq_nil_iff.2 fun o ho => by simp [hno o ho]]
      rfl

/-- **Two labels merge into one exactly when they are one, or one merged
class.** -/
theorem mergeTarget_eq_iff {outer locals : List Label} {eqs : List (Name × Name)} {x y : Name} :
    mergeTarget outer locals eqs x = mergeTarget outer locals eqs y ↔
      x = y ∨ (mergesBy outer locals (closure eqs x).contains = true ∧ ∀ z, z ∈ closure eqs x ↔ z ∈ closure eqs y) := by
  constructor
  · intro h
    by_cases hm : mergesBy outer locals (closure eqs x).contains = true
    · have hx := mergeTarget_mem outer locals eqs x
      have hy := mergeTarget_mem outer locals eqs y
      rw [h] at hx
      exact .inr ⟨hm, fun z => (closure_class hx z).symm.trans (closure_class hy z)⟩
    · have hx : mergeTarget outer locals eqs x = x := by rw [mergeTarget_eq]; simp [hm]
      have hy := mergeTarget_mem outer locals eqs y
      rw [← h, hx] at hy
      have hc := mergesBy_congr (outer := outer) (locals := locals) (closure_class hy)
      have : mergeTarget outer locals eqs y = y := by rw [mergeTarget_eq, ← hc.1]; simp [hm]
      exact .inl (hx.symm.trans (h.trans this))
  · rintro (rfl | ⟨hm, hc⟩)
    · rfl
    · have hc := mergesBy_congr (outer := outer) (locals := locals) hc
      rw [mergeTarget_eq, mergeTarget_eq, ← hc.1, ← hc.2]; simp [hm]

/-- A label merged into an unknown merges into itself. -/
theorem mergeTarget_idem {outer locals : List Label} {eqs : List (Name × Name)} (x : Name) :
    mergeTarget outer locals eqs (mergeTarget outer locals eqs x) = mergeTarget outer locals eqs x := by
  by_cases hm : mergesBy outer locals (closure eqs x).contains = true
  · have hc := closure_class (mergeTarget_mem outer locals eqs x)
    exact mergeTarget_eq_iff.2 (.inr ⟨(mergesBy_congr hc).1 ▸ hm, fun z => (hc z).trans .rfl⟩)
  · have hx : mergeTarget outer locals eqs x = x := by rw [mergeTarget_eq]; simp [hm]
    rw [hx, hx]

/-! ## Renamed classes -/

/-- The equalities `eqs'` are `eqs` renamed by `ρ`, which tells apart the
labels of `D`, where `eqs` lie: the closures are renamed too. -/
theorem closure_map {eqs eqs' : List (Name × Name)} {ρ : Name → Name} {D : List Name}
    (hD : ∀ a ∈ D, ∀ b ∈ D, ρ a = ρ b → a = b) (hin : ∀ p ∈ eqs, p.1 ∈ D ∧ p.2 ∈ D)
    (he : ∀ p ∈ eqs, (ρ p.1, ρ p.2) ∈ eqs') (he' : ∀ p ∈ eqs', ∃ q ∈ eqs, p = (ρ q.1, ρ q.2)) {x : Name} (hx : x ∈ D) :
    (∀ y ∈ D, ρ y ∈ closure eqs' (ρ x) ↔ y ∈ closure eqs x) ∧ (∀ y' ∈ closure eqs' (ρ x), ∃ y ∈ D, y' = ρ y) ∧
      ∀ y ∈ closure eqs x, y ∈ D := by
  have hZ : ∀ a ∈ D, (∀ y ∈ D, ρ a = ρ y → y ∈ closure eqs x) ↔ a ∈ closure eqs x :=
    fun a ha => ⟨fun h => h a ha rfl, fun h y hy e => hD a ha y hy e ▸ h⟩
  refine ⟨fun y hy => ⟨fun h => ?_, closure_least (Z := fun y => ρ y ∈ closure eqs' (ρ x))
      (fun p hp => closure_joined eqs' (ρ x) _ (he p hp)) (mem_closure_self _ _) y⟩,
    closure_least (Z := fun y' => ∃ y ∈ D, y' = ρ y) (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := he' p hp; exact iff_of_true ⟨_, (hin q hq).1, rfl⟩ ⟨_, (hin q hq).2, rfl⟩) ⟨x, hx, rfl⟩,
    closure_least (Z := (· ∈ D)) (fun p hp => iff_of_true (hin p hp).1 (hin p hp).2) hx⟩
  refine closure_least (Z := fun y' => ∀ y ∈ D, y' = ρ y → y ∈ closure eqs x) (fun p hp => ?_)
    (fun y hy e => hD x hx y hy e ▸ mem_closure_self _ _) _ h y hy rfl
  obtain ⟨q, hq, rfl⟩ := he' p hp
  dsimp only
  rw [hZ _ (hin q hq).1, hZ _ (hin q hq).2]
  exact closure_joined eqs x q hq

/-- Merging reads labels only by their class, type and outer-ness, so it
merges a renamed class as it does the class. -/
theorem mergesBy_map {outer locals outer' locals' : List Label} {P P' : Name → Bool} {ρ : Name → Name}
    {D : List Name} (hD : ∀ a ∈ D, ∀ b ∈ D, ρ a = ρ b → a = b) (hND : ∀ a ∈ outer ++ locals, a.name ∈ D)
    (hnd : outer.Nodup) (hnd' : outer'.Nodup) (ho : ∀ a', a' ∈ outer' ↔ ∃ a ∈ outer, a' = { a with name := ρ a.name })
    (hl : ∀ a', a' ∈ locals' ↔ ∃ a ∈ locals, a' = { a with name := ρ a.name })
    (hP : ∀ a ∈ outer ++ locals, P' (ρ a.name) = P a.name) :
    mergesBy outer' locals' P' = mergesBy outer locals P := by
  have hall : ∀ a', a' ∈ outer' ++ locals' ↔ ∃ a ∈ outer ++ locals, a' = { a with name := ρ a.name } := fun a' => by
    simp only [List.mem_append, ho, hl, or_and_right, exists_or]
  have hinj : ∀ a ∈ outer ++ locals, ∀ b ∈ outer ++ locals,
      ({ a with name := ρ a.name } : Label) = { b with name := ρ b.name } → a = b := fun a ha b hb e => by
    cases a; cases b; simp only [Label.mk.injEq] at e ⊢; exact ⟨hD _ (hND _ ha) _ (hND _ hb) e.1, e.2⟩
  have hin : ∀ {a}, a ∈ outer → a ∈ outer ++ locals := List.mem_append_left _
  rw [Bool.eq_iff_iff, mergesBy_iff hnd', mergesBy_iff hnd]
  refine and_congr ⟨fun ⟨l', hl', h⟩ => ?_, fun ⟨l, hl0, h⟩ => ⟨_, (hl _).2 ⟨l, hl0, rfl⟩, ?_⟩⟩
    (and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩)
  · obtain ⟨l, hl0, rfl⟩ := (hl l').1 hl'
    exact ⟨l, hl0, by rwa [← hP l (List.mem_append_right _ hl0)]⟩
  · rwa [hP l (List.mem_append_right _ hl0)]
  · intro a ha hPa b hb hPb
    exact h ⟨ρ a.name, a.type⟩ ((hall _).2 ⟨a, ha, rfl⟩) (by rwa [hP a ha]) ⟨ρ b.name, b.type⟩ ((hall _).2 ⟨b, hb, rfl⟩)
      (by rwa [hP b hb])
  · intro a' ha' hPa b' hb' hPb
    obtain ⟨a, ha, rfl⟩ := (hall a').1 ha'
    obtain ⟨b, hb, rfl⟩ := (hall b').1 hb'
    exact h a ha (by rwa [← hP a ha]) b hb (by rwa [← hP b hb])
  · intro a ha hPa b hb hPb
    exact hinj a (hin ha) b (hin hb) (h ⟨ρ a.name, a.type⟩ ((ho _).2 ⟨a, ha, rfl⟩) (by rwa [hP a (hin ha)])
      ⟨ρ b.name, b.type⟩ ((ho _).2 ⟨b, hb, rfl⟩)
      (by rwa [hP b (hin hb)]))
  · intro a' ha' hPa b' hb' hPb
    obtain ⟨a, ha, rfl⟩ := (ho a').1 ha'
    obtain ⟨b, hb, rfl⟩ := (ho b').1 hb'
    rw [h a ha (by rwa [← hP a (hin ha)]) b hb (by rwa [← hP b (hin hb)])]

/-! ## Levels renamed -/

/-- The level `ms'` inside `outer'` is the level `ms` inside `outer` renamed
by `ρ`, as far as merging reads them: its outer labels, unknowns and
equalities, as sets. `ρ` tells apart the labels of `D`, where they lie. -/
structure LevelCorr (ρ : Name → Name) (D : List Name) (outer outer' : List Label) (ms ms' : List Match) : Prop where
  inj : ∀ a ∈ D, ∀ b ∈ D, ρ a = ρ b → a = b
  dom : ∀ a ∈ outer ++ ms.map (·.unknown), a.name ∈ D
  eqs_dom : ∀ p ∈ equalities ms, p.1 ∈ D ∧ p.2 ∈ D
  eqs : ∀ p ∈ equalities ms, (ρ p.1, ρ p.2) ∈ equalities ms'
  eqs' : ∀ p ∈ equalities ms', ∃ q ∈ equalities ms, p = (ρ q.1, ρ q.2)
  nodup : outer.Nodup
  nodup' : outer'.Nodup
  outers : ∀ a', a' ∈ outer' ↔ ∃ a ∈ outer, a' = { a with name := ρ a.name }
  locals : ∀ a', a' ∈ ms'.map (·.unknown) ↔ ∃ a ∈ ms.map (·.unknown), a' = { a with name := ρ a.name }
  disj : ∀ a ∈ outer, a.name ∉ names ms
  disj' : ∀ a ∈ outer', a.name ∉ names ms'

theorem mem_names_iff {ms : List Match} {x : Name} : x ∈ names ms ↔ ∃ a ∈ ms.map (·.unknown), a.name = x := by
  simp only [names, List.mem_map]
  exact ⟨fun ⟨m, hm, e⟩ => ⟨_, ⟨m, hm, rfl⟩, e⟩, fun ⟨_, ⟨m, hm, rfl⟩, e⟩ => ⟨m, hm, e⟩⟩

/-- **Merging commutes with the renaming**: two unknowns merge together
exactly when their renamings do, an unknown merges into an unknown exactly
when its renaming does, and into an outer label's renaming when it merges
into that label. -/
theorem LevelCorr.target {ρ : Name → Name} {D : List Name} {outer outer' : List Label} {ms ms' : List Match}
    (h : LevelCorr ρ D outer outer' ms ms') {x : Name} (hx : x ∈ names ms) :
    (∀ y ∈ names ms, levelTarget outer ms x = levelTarget outer ms y ↔
      levelTarget outer' ms' (ρ x) = levelTarget outer' ms' (ρ y)) ∧
    (levelTarget outer ms x ∈ names ms ↔ levelTarget outer' ms' (ρ x) ∈ names ms') ∧
    (levelTarget outer ms x ∉ names ms → levelTarget outer' ms' (ρ x) = ρ (levelTarget outer ms x)) := by
  have hD : ∀ {y}, y ∈ names ms → y ∈ D := fun hy => by
    obtain ⟨a, ha, rfl⟩ := mem_names_iff.1 hy; exact h.dom a (List.mem_append_right _ ha)
  have hρ : ∀ {y}, y ∈ names ms → ρ y ∈ names ms' := fun hy => by
    obtain ⟨a, ha, rfl⟩ := mem_names_iff.1 hy
    exact mem_names_iff.2 ⟨_, (h.locals _).2 ⟨a, ha, rfl⟩, rfl⟩
  have cl := fun {y} (hy : y ∈ names ms) => closure_map h.inj h.eqs_dom h.eqs h.eqs' (hD hy)
  have hP : ∀ a ∈ outer ++ ms.map (·.unknown),
      (closure (equalities ms') (ρ x)).contains (ρ a.name) = (closure (equalities ms) x).contains a.name :=
    fun a ha => Bool.eq_iff_iff.2 (by simpa using (cl hx).1 _ (h.dom a ha))
  have hM := mergesBy_map h.inj h.dom h.nodup h.nodup' h.outers h.locals hP
  simp only [levelTarget]
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [mergeTarget_eq_iff, mergeTarget_eq_iff, hM]
    refine or_congr ⟨fun e => congrArg ρ e, h.inj _ (hD hx) _ (hD hy)⟩ (and_congr_right fun _ => ⟨fun hc z => ?_, fun hc z => ?_⟩)
    · constructor
      · intro hz
        obtain ⟨w, hw, rfl⟩ := (cl hx).2.1 z hz
        exact ((cl hy).1 w hw).2 ((hc w).1 (((cl hx).1 w hw).1 hz))
      · intro hz
        obtain ⟨w, hw, rfl⟩ := (cl hy).2.1 z hz
        exact ((cl hx).1 w hw).2 ((hc w).2 (((cl hy).1 w hw).1 hz))
    · constructor
      · intro hz
        have hzD := (cl hx).2.2 z hz
        exact ((cl hy).1 z hzD).1 ((hc (ρ z)).1 (((cl hx).1 z hzD).2 hz))
      · intro hz
        have hzD := (cl hy).2.2 z hz
        exact ((cl hx).1 z hzD).1 ((hc (ρ z)).2 (((cl hy).1 z hzD).2 hz))
  · rw [mergeTarget_eq, mergeTarget_eq, hM]
    split
    · rename_i hm
      have hm' := hM.symm ▸ hm
      by_cases ho : ∃ o ∈ outer, (closure (equalities ms) x).contains o.name = true
      · obtain ⟨o, ho, hPo⟩ := ho
        have ho' : ({ o with name := ρ o.name } : Label) ∈ outer' := (h.outers _).2 ⟨o, ho, rfl⟩
        rw [(mergedBy_spec hm).1 o ho hPo,
          (mergedBy_spec hm').1 _ ho' (by rw [hP o (List.mem_append_left _ ho)]; exact hPo)]
        exact ⟨iff_of_false (h.disj o ho) (h.disj' _ ho'), fun _ => rfl⟩
      · obtain ⟨l, hl, -, hl'⟩ := (mergedBy_spec hm).2 fun o ho' => by simpa using fun e => ho ⟨o, ho', by simpa using e⟩
        obtain ⟨l', hl0', -, hl''⟩ := (mergedBy_spec hm').2 fun o' ho' => by
          obtain ⟨o, ho0, rfl⟩ := (h.outers o').1 ho'
          rw [hP o (List.mem_append_left _ ho0)]
          simpa using fun e => ho ⟨o, ho0, by simpa using e⟩
        rw [hl', hl'']
        exact ⟨iff_of_true (mem_names_iff.2 ⟨l, hl, rfl⟩) (mem_names_iff.2 ⟨l', hl0', rfl⟩),
          fun hn => absurd (mem_names_iff.2 ⟨l, hl, rfl⟩) hn⟩
    · exact ⟨iff_of_true hx (hρ hx), fun hn => absurd hx hn⟩

/-! ## A writing, as sets -/

/-- Each item of `xs` is related to some item of `ys`, and each of `ys` to
some of `xs`. -/
def Both {α β : Type} (r : α → β → Prop) (xs : List α) (ys : List β) : Prop :=
  (∀ x ∈ xs, ∃ y ∈ ys, r x y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, r x y

theorem Both.nil {α β : Type} {r : α → β → Prop} : Both r ([] : List α) ([] : List β) := ⟨nofun, nofun⟩

theorem Both.cons {α β : Type} {r : α → β → Prop} {x : α} {y : β} {xs : List α} {ys : List β} (h : r x y)
    (h' : Both r xs ys) : Both r (x :: xs) (y :: ys) :=
  ⟨fun z hz => (List.mem_cons.1 hz).elim (fun e => ⟨y, .head _, e ▸ h⟩) fun hz =>
      let ⟨w, hw, hr⟩ := h'.1 z hz; ⟨w, .tail _ hw, hr⟩,
    fun z hz => (List.mem_cons.1 hz).elim (fun e => ⟨x, .head _, e ▸ h⟩) fun hz =>
      let ⟨w, hw, hr⟩ := h'.2 z hz; ⟨w, .tail _ hw, hr⟩⟩

theorem Both.perm {α β : Type} {r : α → β → Prop} {xs : List α} {ys ys' : List β} (h : Both r xs ys)
    (hp : ys.Perm ys') : Both r xs ys' :=
  ⟨fun x hx => let ⟨y, hy, hr⟩ := h.1 x hx; ⟨y, hp.subset hy, hr⟩, fun y hy => h.2 y (hp.symm.subset hy)⟩

/-- The matches `ms'` are `ms` renamed by `ρ` and reordered. -/
def MatchesRel (ρ : Name → Name) (ms ms' : List Match) : Prop :=
  ∃ l, ReordersMatches (relabelMatches ρ ms) l ∧ l.Perm ms'

/-- A condition and its renaming, its matches reordered. -/
def CondRel (ρ : Name → Name) : Condition → Condition → Prop
  | .path pc, c' => c' = .path { pc with labelRight := ρ pc.labelRight }
  | .existential e ns, c' => ∃ ns', c' = .existential e ns' ∧ MatchesRel ρ ns ns'

/-- A match and its renaming, its conditions reordered. -/
def MatchRel (ρ : Name → Name) (m m' : Match) : Prop :=
  m'.unknown = { m.unknown with name := ρ m.unknown.name } ∧ Both (CondRel ρ) m.conditions m'.conditions

theorem condRel_of_reorders (ρ : Name → Name) :
    ∀ cs l, ReordersConditions (relabelConditions ρ cs) l → Both (CondRel ρ) cs l
  | [], [], _ => .nil
  | .path _ :: cs, .path _ :: l, h => by
    simp only [relabelConditions, ReordersConditions] at h
    exact .cons (by rw [CondRel, ← h.1]) (condRel_of_reorders ρ cs l h.2)
  | .existential .. :: cs, .existential .. :: l, h => by
    simp only [relabelConditions, ReordersConditions] at h
    exact .cons ⟨_, by rw [h.1], h.2.1⟩ (condRel_of_reorders ρ cs l h.2.2)
  | [], _ :: _, h | _ :: _, [], h => by cases ‹Condition› <;> simp [relabelConditions, ReordersConditions] at h
  | .path _ :: _, .existential .. :: _, h | .existential .. :: _, .path _ :: _, h => by
    simp [relabelConditions, ReordersConditions] at h

theorem matchRel_of_reorders (ρ : Name → Name) :
    ∀ ms l, ReordersMatches (relabelMatches ρ ms) l → Both (MatchRel ρ) ms l
  | [], [], _ => .nil
  | .mk u cs :: ms, .mk u' cs' :: l, h => by
    simp only [relabelMatches, ReordersMatches] at h
    obtain ⟨rfl, ⟨l', hl, hp⟩, h⟩ := h
    exact .cons ⟨rfl, (condRel_of_reorders ρ cs l' hl).perm hp⟩ (matchRel_of_reorders ρ ms l h)
  | [], _ :: _, h => by simp [relabelMatches, ReordersMatches] at h
  | .mk .. :: _, [], h => by simp [relabelMatches, ReordersMatches] at h

theorem MatchesRel.both {ρ : Name → Name} {ms ms' : List Match} (h : MatchesRel ρ ms ms') : Both (MatchRel ρ) ms ms' :=
  let ⟨l, hl, hp⟩ := h; (matchRel_of_reorders ρ ms l hl).perm hp

/-- A match and its renaming, as far as its path conditions go. -/
def PathRel (ρ : Name → Name) (m m' : Match) : Prop :=
  m'.unknown = { m.unknown with name := ρ m.unknown.name } ∧
    (∀ pc, Condition.path pc ∈ m.conditions → Condition.path { pc with labelRight := ρ pc.labelRight } ∈ m'.conditions) ∧
    ∀ pc', Condition.path pc' ∈ m'.conditions → ∃ pc, Condition.path pc ∈ m.conditions ∧ pc' = { pc with labelRight := ρ pc.labelRight }

/-- The level `ms'` is the level `ms` renamed by `ρ` and reordered, as a form
reads a level: each match's unknown and path conditions, and the level's
existential conditions, whichever of its matches each is written on. -/
structure LevelRel (ρ : Name → Name) (ms ms' : List Match) : Prop where
  paths : Both (PathRel ρ) ms ms'
  conds : ∀ m ∈ ms, ∀ c ∈ m.conditions, c.isPath = false → ∃ m' ∈ ms', ∃ c' ∈ m'.conditions, CondRel ρ c c'
  conds' : ∀ m' ∈ ms', ∀ c' ∈ m'.conditions, c'.isPath = false → ∃ m ∈ ms, ∃ c ∈ m.conditions, CondRel ρ c c'

theorem Both.renamedAs {ρ : Name → Name} {ms ms' : List Match} (hb : Both (MatchRel ρ) ms ms') : LevelRel ρ ms ms' where
  paths := ⟨fun m hm => let ⟨m', hm', hr⟩ := hb.1 m hm; ⟨m', hm', hr.1, fun _ hc => let ⟨_, hc', e⟩ := hr.2.1 _ hc; e ▸ hc',
      fun _ hc' => by
        obtain ⟨c, hc, e⟩ := hr.2.2 _ hc'
        cases c with
        | path pc => cases e; exact ⟨pc, hc, rfl⟩
        | existential => obtain ⟨_, h, _⟩ := e; cases h⟩,
    fun m' hm' => let ⟨m, hm, hr⟩ := hb.2 m' hm'; ⟨m, hm, hr.1, fun _ hc => let ⟨_, hc', e⟩ := hr.2.1 _ hc; e ▸ hc',
      fun _ hc' => by
        obtain ⟨c, hc, e⟩ := hr.2.2 _ hc'
        cases c with
        | path pc => cases e; exact ⟨pc, hc, rfl⟩
        | existential => obtain ⟨_, h, _⟩ := e; cases h⟩⟩
  conds m hm c hc _ := let ⟨m', hm', hr⟩ := hb.1 m hm; let ⟨c', hc', e⟩ := hr.2.1 c hc; ⟨m', hm', c', hc', e⟩
  conds' m' hm' c' hc' _ := let ⟨m, hm, hr⟩ := hb.2 m' hm'; let ⟨c, hc, e⟩ := hr.2.2 c' hc'; ⟨m, hm, c, hc, e⟩

theorem MatchesRel.level {ρ : Name → Name} {ms ms' : List Match} (h : MatchesRel ρ ms ms') : LevelRel ρ ms ms' :=
  h.both.renamedAs

/-- An existential condition of a level, and its partner in the other. -/
theorem LevelRel.cond {ρ : Name → Name} {ms ms' : List Match} (h : LevelRel ρ ms ms') {m : Match} (hm : m ∈ ms)
    {e : Bool} {ns : List Match} (hc : Condition.existential e ns ∈ m.conditions) :
    ∃ m' ∈ ms', ∃ ns', Condition.existential e ns' ∈ m'.conditions ∧ MatchesRel ρ ns ns' := by
  obtain ⟨m', hm', c', hc', ns', rfl, hr⟩ := h.conds m hm _ hc rfl
  exact ⟨m', hm', ns', hc', hr⟩

theorem LevelRel.cond' {ρ : Name → Name} {ms ms' : List Match} (h : LevelRel ρ ms ms') {m' : Match} (hm' : m' ∈ ms')
    {e : Bool} {ns' : List Match} (hc' : Condition.existential e ns' ∈ m'.conditions) :
    ∃ m ∈ ms, ∃ ns, Condition.existential e ns ∈ m.conditions ∧ MatchesRel ρ ns ns' := by
  obtain ⟨m, hm, c, hc, hr⟩ := h.conds' m' hm' _ hc' rfl
  cases c with
  | path => cases hr
  | existential e₀ ns => obtain ⟨_, h, hr⟩ := hr; cases h; exact ⟨m, hm, ns, hc, hr⟩

/-- A writing's unknowns are the renamed unknowns. -/
theorem Both.unknowns {ρ : Name → Name} {ms ms' : List Match} (hb : Both (PathRel ρ) ms ms') (a' : Label) :
    a' ∈ ms'.map (·.unknown) ↔ ∃ a ∈ ms.map (·.unknown), a' = { a with name := ρ a.name } := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨m', hm', rfl⟩
    obtain ⟨m, hm, hr⟩ := hb.2 m' hm'
    exact ⟨_, ⟨m, hm, rfl⟩, hr.1⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    obtain ⟨m', hm', hr⟩ := hb.1 m hm
    exact ⟨m', hm', hr.1⟩

theorem Both.names {ρ : Name → Name} {ms ms' : List Match} (hb : Both (PathRel ρ) ms ms') (x : Name) :
    x ∈ names ms' ↔ ∃ y ∈ names ms, x = ρ y := by
  rw [mem_names_iff]
  constructor
  · rintro ⟨a', ha', rfl⟩
    obtain ⟨a, ha, rfl⟩ := (hb.unknowns a').1 ha'
    exact ⟨a.name, mem_names_iff.2 ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_names_iff.1 hy
    exact ⟨_, (hb.unknowns _).2 ⟨a, ha, rfl⟩, rfl⟩

theorem mem_freeInMatches {inner : List Name} {x : Name} : ∀ {ms : List Match},
    x ∈ freeInMatches inner ms ↔ ∃ m ∈ ms, x ∈ freeInConditions inner m.conditions
  | [] => by simp [freeInMatches]
  | .mk _ _ :: ms => by simp [freeInMatches, mem_freeInMatches (ms := ms)]

theorem mem_freeInConditions {inner : List Name} {x : Name} : ∀ {cs : List Condition},
    x ∈ freeInConditions inner cs ↔ (∃ pc, Condition.path pc ∈ cs ∧ x = pc.labelRight ∧ x ∉ inner) ∨
      ∃ e ns, Condition.existential e ns ∈ cs ∧ x ∈ freeInMatches (inner ++ names ns) ns
  | [] => by simp [freeInConditions]
  | .path pc :: cs => by
    simp only [freeInConditions, List.mem_append, mem_freeInConditions (cs := cs), List.mem_cons]
    by_cases h : pc.labelRight ∈ inner <;> simp [h, or_and_right, exists_or, or_assoc] <;> grind
  | .existential e ns :: cs => by
    simp only [freeInConditions, List.mem_append, mem_freeInConditions (cs := cs), List.mem_cons]
    simp [or_and_right, exists_or, names]; grind

/-- The labels a condition's level declares are its match's level's. -/
theorem declared_cond_sub {ms : List Match} {m : Match} (hm : m ∈ ms) {e : Bool} {ns : List Match}
    (hc : Condition.existential e ns ∈ m.conditions) {x : Name} (hx : x ∈ declaredMatches ns) : x ∈ declaredMatches ms :=
  mem_of_count_le (fun x => count_cond x hm hc) (List.mem_append_right _ hx)

/-- **A writing names the same free labels**, renamed. -/
theorem freeIn_rel {ρ : Name → Name} {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, ρ a = ρ b → a = b) :
    ∀ (ms ms' : List Match) (S inner inner' : List Name), LevelRel ρ ms ms' → ScopedMatches S ms →
      (∀ x ∈ S ++ declaredMatches ms, x ∈ D) → (∀ x, x ∈ inner' ↔ ∃ y ∈ inner, y ∈ D ∧ x = ρ y) →
      ∀ x ∈ D, (x ∈ freeInMatches inner ms ↔ ρ x ∈ freeInMatches inner' ms')
  | ms, ms', S, inner, inner', hb, hsc, hD, hin, x, hx => by
    have hρin : ∀ y ∈ D, (ρ y ∈ inner' ↔ y ∈ inner) := fun y hy => by
      rw [hin]; exact ⟨fun ⟨z, hz, hzD, e⟩ => hinj y hy z hzD e ▸ hz, fun h => ⟨y, h, hy, rfl⟩⟩
    have hpD : ∀ {m}, m ∈ ms → ∀ {pc}, Condition.path pc ∈ m.conditions → pc.labelRight ∈ D := fun hm _ hc => by
      rcases List.mem_append.1 (path_scope hsc hm hc) with h | h
      · exact hD _ (List.mem_append_left _ h)
      · exact hD _ (List.mem_append_right _ ((names_sublist ms).subset h))
    -- A condition's level, and its partner's.
    have hrec : ∀ {m}, m ∈ ms → ∀ {e ns ns'}, Condition.existential e ns ∈ m.conditions →
        MatchesRel ρ ns ns' → (x ∈ freeInMatches (inner ++ names ns) ns ↔ ρ x ∈ freeInMatches (inner' ++ names ns') ns') :=
      fun {_} hm {_ ns _} hc hr => freeIn_rel hinj ns _ (S ++ names ms) _ _ hr.level (scoped_cond hsc hm hc)
        (fun y hy => by
          rcases List.mem_append.1 hy with hy | hy
          · rcases List.mem_append.1 hy with hy | hy
            · exact hD _ (List.mem_append_left _ hy)
            · exact hD _ (List.mem_append_right _ ((names_sublist ms).subset hy))
          · exact hD _ (List.mem_append_right _ (declared_cond_sub hm hc hy)))
        (fun z => by
          have hns : ∀ y ∈ names ns, y ∈ D := fun y hy =>
            hD _ (List.mem_append_right _ (declared_cond_sub hm hc ((names_sublist ns).subset hy)))
          rw [List.mem_append, hin, hr.level.paths.names]
          constructor
          · rintro (⟨y, hy, hyD, rfl⟩ | ⟨y, hy, rfl⟩)
            · exact ⟨y, List.mem_append_left _ hy, hyD, rfl⟩
            · exact ⟨y, List.mem_append_right _ hy, hns y hy, rfl⟩
          · rintro ⟨y, hy, hyD, rfl⟩
            exact (List.mem_append.1 hy).imp (fun hy => ⟨y, hy, hyD, rfl⟩) fun hy => ⟨y, hy, rfl⟩)
        x hx
    rw [mem_freeInMatches, mem_freeInMatches]
    simp only [mem_freeInConditions]
    constructor
    · rintro ⟨m, hm, ⟨pc, hc, rfl, hn⟩ | ⟨e, ns, hc, hf⟩⟩
      · obtain ⟨m', hm', -, hp, -⟩ := hb.paths.1 m hm
        exact ⟨m', hm', .inl ⟨_, hp _ hc, rfl, (not_congr (hρin _ hx)).2 hn⟩⟩
      · obtain ⟨m', hm', ns', hc', hr⟩ := hb.cond hm hc
        exact ⟨m', hm', .inr ⟨e, ns', hc', (hrec hm hc hr).1 hf⟩⟩
    · rintro ⟨m', hm', ⟨pc', hc', e, hn⟩ | ⟨e, ns', hc', hf⟩⟩
      · obtain ⟨m, hm, -, -, hp⟩ := hb.paths.2 m' hm'
        obtain ⟨pc, hc, rfl⟩ := hp _ hc'
        exact ⟨m, hm, .inl ⟨pc, hc, hinj _ hx _ (hpD hm hc) e, (not_congr (hρin _ hx)).1 hn⟩⟩
      · obtain ⟨m, hm, ns, hc, hr⟩ := hb.cond' hm' hc'
        exact ⟨m, hm, .inr ⟨_, ns, hc, (hrec hm hc hr).2 hf⟩⟩
termination_by ms => sizeOf ms
decreasing_by exact sizeOf_cond_lt hm hc

theorem nodup_of_names {l : List Label} (h : (l.map (·.name)).Nodup) : l.Nodup :=
  List.Pairwise.of_map (·.name) (fun _ _ h e => h (congrArg _ e)) h

/-- The labels in scope inside a level are distinct. -/
theorem nodup_scope {S : List Name} {ms : List Match} (hS : S.Nodup) (hd : Distinct S ms) : (S ++ names ms).Nodup :=
  List.nodup_append.2 ⟨hS, (names_sublist ms).nodup hd.1, fun _ ha _ hb e => hd.2 _ ((names_sublist ms).subset hb) (e ▸ ha)⟩

/-- In a correspondence named once on each side, a label is paired with one. -/
theorem pair_unique {P : List (Name × Name)} (h1 : (P.map (·.1)).Nodup) (h2 : (P.map (·.2)).Nodup)
    {a b a' b' : Name} (h : (a, b) ∈ P) (h' : (a', b') ∈ P) : a = a' ↔ b = b' :=
  ⟨fun e => (Prod.mk.inj (inj_of_nodup_map h1 h h' e)).2, fun e => (Prod.mk.inj (inj_of_nodup_map h2 h h' e)).1⟩

/-- **A level written again has an equivalent form**: its matches renamed by
`ρ`, which tells apart the labels of `D`, and reordered, at every depth, inside
outer labels renamed likewise, which `π` pairs with what they stand for. Each
node is paired with the node its unknown's renaming stands for. -/
theorem levelForm_rewrites {ρ : Name → Name} {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, ρ a = ρ b → a = b) :
    ∀ (ms ms' : List Match) (e : Bool) (rep rep' : Name → Name) (outer outer' : List Label) (π : List (Name × Name)),
      LevelRel ρ ms ms' → Distinct (outer.map (·.name)) ms → Distinct (outer'.map (·.name)) ms' →
      ScopedMatches (outer.map (·.name)) ms → (outer.map (·.name)).Nodup → (outer'.map (·.name)).Nodup →
      (∀ a', a' ∈ outer' ↔ ∃ a ∈ outer, a' = { a with name := ρ a.name }) →
      (∀ x ∈ outer.map (·.name) ++ declaredMatches ms, x ∈ D) →
      (∀ z ∈ outer.map (·.name), (rep z, rep' (ρ z)) ∈ π) → (π.map (·.1)).Nodup → (π.map (·.2)).Nodup →
      (∀ p ∈ π, p.1 ∉ declaredMatches ms ∧ p.2 ∉ declaredMatches ms') →
      ∃ lam ∈ bijections (levelForm e rep outer ms).nodes (levelForm e rep' outer' ms').nodes,
        fresh lam π = true ∧ (levelForm e rep outer ms).equiv (lam ++ π) (levelForm e rep' outer' ms') = true
  | ms, ms', e, rep, rep', outer, outer', π, hb, hd, hd', hsc, hnd, hnd', ho, hD, hπ, hπ1, hπ2, hπd => by
    have hnD : ∀ x ∈ names ms, x ∈ D := fun x hx => hD x (List.mem_append_right _ ((names_sublist ms).subset hx))
    have hsD : ∀ x ∈ outer.map (·.name) ++ names ms, x ∈ D := fun x hx =>
      (List.mem_append.1 hx).elim (fun h => hD x (List.mem_append_left _ h)) (hnD x)
    have hρn : ∀ {m m'}, PathRel ρ m m' → m'.unknown.name = ρ m.unknown.name := fun h => by rw [h.1]
    have hpath : ∀ {m m'}, PathRel ρ m m' → ∀ {pc}, Condition.path pc ∈ m.conditions →
        Condition.path { pc with labelRight := ρ pc.labelRight } ∈ m'.conditions := fun h _ hc => h.2.1 _ hc
    have hpath' : ∀ {m m'}, PathRel ρ m m' → ∀ {pc'}, Condition.path pc' ∈ m'.conditions →
        ∃ pc, Condition.path pc ∈ m.conditions ∧ pc' = { pc with labelRight := ρ pc.labelRight } := fun h _ hc' => h.2.2 _ hc'
    have hlc : LevelCorr ρ D outer outer' ms ms' := {
      inj := hinj
      dom := fun a ha => by
        rcases List.mem_append.1 ha with h | h
        · exact hD _ (List.mem_append_left _ (List.mem_map_of_mem h))
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h; exact hnD _ (List.mem_map_of_mem hm)
      eqs_dom := fun p hp => by
        obtain ⟨m, hm, pc, hc, -, -, rfl⟩ := mem_equalities.1 hp
        exact ⟨hnD _ (List.mem_map_of_mem hm), hsD _ (path_scope hsc hm hc)⟩
      eqs := fun p hp => by
        obtain ⟨m, hm, pc, hc, h1, h2, rfl⟩ := mem_equalities.1 hp
        obtain ⟨m', hm', hr⟩ := hb.paths.1 m hm
        exact mem_equalities.2 ⟨m', hm', _, hpath hr hc, h1, h2, by rw [hρn hr]⟩
      eqs' := fun p hp => by
        obtain ⟨m', hm', pc', hc', h1, h2, rfl⟩ := mem_equalities.1 hp
        obtain ⟨m, hm, hr⟩ := hb.paths.2 m' hm'
        obtain ⟨pc, hc, rfl⟩ := hpath' hr hc'
        exact ⟨_, mem_equalities.2 ⟨m, hm, pc, hc, h1, h2, rfl⟩, by rw [hρn hr]⟩
      nodup := nodup_of_names hnd
      nodup' := nodup_of_names hnd'
      outers := ho
      locals := hb.paths.unknowns
      disj := fun a ha hn => hd.2 _ ((names_sublist ms).subset hn) (List.mem_map_of_mem ha)
      disj' := fun a ha hn => hd'.2 _ ((names_sublist ms').subset hn) (List.mem_map_of_mem ha) }
    have ht := fun {x} (hx : x ∈ names ms) => hlc.target hx
    have hρm : ∀ {z}, z ∈ names ms → ρ z ∈ names ms' := fun hz => (hb.paths.names _).2 ⟨_, hz, rfl⟩
    have hidem : ∀ x, levelTarget outer ms (levelTarget outer ms x) = levelTarget outer ms x := mergeTarget_idem
    have hr_out : ∀ z ∈ outer.map (·.name), levelRep rep outer ms z = rep z := fun z hz =>
      levelRep_outer fun h => hd.2 z ((names_sublist ms).subset h) hz
    have hr'_out : ∀ z ∈ outer.map (·.name), levelRep rep' outer' ms' (ρ z) = rep' (ρ z) := fun z hz => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      exact levelRep_outer (hlc.disj' _ ((ho _).2 ⟨a, ha, rfl⟩))
    -- `f`: each node to the node its renaming stands for.
    have hf : ∀ {n}, n ∈ names ms → levelTarget outer ms n ∈ names ms →
        levelRep rep' outer' ms' (ρ n) = levelTarget outer' ms' (ρ n) := fun hn h =>
      levelRep_local_target (hρm hn) ((ht hn).2.1.1 h)
    have hfr : ∀ {x}, x ∈ names ms → levelTarget outer ms x ∈ names ms →
        levelRep rep' outer' ms' (ρ (levelRep rep outer ms x)) = levelRep rep' outer' ms' (ρ x) := fun hx h => by
      rw [levelRep_local_target (rep := rep) hx h, hf h (by rwa [hidem]), hf hx h]
      exact ((ht h).1 _ hx).1 (hidem _)
    have hnode : ∀ l ∈ levelFacts rep outer ms true, l.name ∈ names ms ∧ levelTarget outer ms l.name = l.name := by
      intro l hl
      obtain ⟨m, hm, hloc, rfl⟩ := mem_levelFacts.1 hl
      have hx : m.unknown.name ∈ names ms := List.mem_map_of_mem hm
      have h := isLocalIn_iff.1 hloc
      simp only [levelRep_local_target (rep := rep) hx h]
      exact ⟨h, hidem _⟩
    have hnd0 := levelNodes_nodup (rep := rep) hd
    have hnd0' := levelNodes_nodup (rep := rep') hd'
    -- The nodes correspond.
    have NF : ∀ l ∈ levelFacts rep outer ms true, ∃ y ∈ levelFacts rep' outer' ms' true,
        y.name = levelRep rep' outer' ms' (ρ l.name) ∧ y.type = l.type := by
      intro l hl
      obtain ⟨m, hm, hloc, rfl⟩ := mem_levelFacts.1 hl
      have hx : m.unknown.name ∈ names ms := List.mem_map_of_mem hm
      obtain ⟨m', hm', hr⟩ := hb.paths.1 m hm
      refine ⟨_, mem_levelFacts.2 ⟨m', hm', ?_, rfl⟩, by simp only [hρn hr, hfr hx (isLocalIn_iff.1 hloc)], by rw [hr.1]⟩
      rw [hρn hr]; exact isLocalIn_iff.2 ((ht hx).2.1.1 (isLocalIn_iff.1 hloc))
    have NG : ∀ y ∈ levelFacts rep' outer' ms' true, ∃ l ∈ levelFacts rep outer ms true,
        y.name = levelRep rep' outer' ms' (ρ l.name) ∧ y.type = l.type := by
      intro y hy
      obtain ⟨m', hm', hloc, rfl⟩ := mem_levelFacts.1 hy
      obtain ⟨m, hm, hr⟩ := hb.paths.2 m' hm'
      have hx : m.unknown.name ∈ names ms := List.mem_map_of_mem hm
      rw [hρn hr] at hloc ⊢
      have h := (ht hx).2.1.2 (isLocalIn_iff.1 hloc)
      exact ⟨_, mem_levelFacts.2 ⟨m, hm, isLocalIn_iff.2 h, rfl⟩, by simp only [hfr hx h], by rw [hr.1]⟩
    have NI : ∀ a ∈ levelFacts rep outer ms true, ∀ b ∈ levelFacts rep outer ms true,
        levelRep rep' outer' ms' (ρ a.name) = levelRep rep' outer' ms' (ρ b.name) → a = b := fun a ha b hb e => by
      obtain ⟨ha1, ha2⟩ := hnode a ha
      obtain ⟨hb1, hb2⟩ := hnode b hb
      rw [hf ha1 (by rwa [ha2]), hf hb1 (by rwa [hb2])] at e
      exact inj_of_nodup_map hnd0 ha hb (ha2.symm.trans ((((ht ha1).1 _ hb1).2 e).trans hb2))
    let lam := (levelFacts rep outer ms true).map fun l => (l.name, levelRep rep' outer' ms' (ρ l.name))
    have hsnd : (lam.map (·.2)).Nodup := by
      simp only [lam, List.map_map]; exact nodup_map_of_inj (nodup_of_names hnd0) NI
    have hbij : lam ∈ bijections (levelFacts rep outer ms true) (levelFacts rep' outer' ms' true) := by
      refine map_mem_bijections (fun n => levelRep rep' outer' ms' (ρ n)) hnd0 hnd0' ?_ NI NF
      have hp : (lam.map (·.2)).Perm ((levelFacts rep' outer' ms' true).map (·.name)) :=
        (List.perm_ext_iff_of_nodup hsnd hnd0').2 fun z => by
          simp only [lam, List.map_map, List.mem_map, Function.comp_def]
          constructor
          · rintro ⟨l, hl, rfl⟩; obtain ⟨y, hy, e, -⟩ := NF l hl; exact ⟨y, hy, e⟩
          · rintro ⟨y, hy, rfl⟩; obtain ⟨l, hl, e, -⟩ := NG y hy; exact ⟨l, hl, e.symm⟩
      simpa [lam] using hp.length_eq.symm
    have hfresh : fresh lam π = true := fresh_iff.2 ⟨by simpa [lam, List.map_map, Function.comp_def] using hnd0, hsnd,
      fun p hp q hq => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp
        obtain ⟨y, hy, e, -⟩ := NF l hl
        refine ⟨fun h => (hπd q hq).1 (h ▸ (names_sublist ms).subset (hnode l hl).1),
          fun h => (hπd q hq).2 (h ▸ ?_)⟩
        exact (names_sublist ms').subset (e ▸ levelNodes_names (List.mem_map_of_mem hy))⟩
    obtain ⟨hl1, hl2, hl3⟩ := fresh_iff.1 hfresh
    have hP1 : ((lam ++ π).map (·.1)).Nodup := by
      rw [List.map_append, List.nodup_append]
      exact ⟨hl1, hπ1, fun a ha b hb e => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb; exact (hl3 p hp q hq).1 e⟩
    have hP2 : ((lam ++ π).map (·.2)).Nodup := by
      rw [List.map_append, List.nodup_append]
      exact ⟨hl2, hπ2, fun a ha b hb e => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb; exact (hl3 p hp q hq).2 e⟩
    -- What each label in scope stands for corresponds.
    have KC : ∀ z ∈ outer.map (·.name) ++ names ms,
        (levelRep rep outer ms z, levelRep rep' outer' ms' (ρ z)) ∈ lam ++ π := by
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · rw [hr_out z hz, hr'_out z hz]; exact List.mem_append_right _ (hπ z hz)
      · rcases levelRep_local (rep := rep) (outer := outer) hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h := levelNodes_names h2
          obtain ⟨l, hl, hle⟩ := List.mem_map.1 h2
          refine List.mem_append_left _ (List.mem_map.2 ⟨l, hl, ?_⟩)
          rw [← hfr hz h, hle, h1]
        · have hn : levelTarget outer ms z ∉ names ms := fun h => by
            obtain ⟨a, ha, e⟩ := List.mem_map.1 h1; exact hlc.disj a ha (e ▸ h)
          rw [h2, levelRep_outer_target (hρm hz) ((not_congr (ht hz).2.1).1 hn), (ht hz).2.2 hn]
          exact List.mem_append_right _ (hπ _ h1)
    have hON : (outer ++ ms.map (·.unknown)).map (·.name) = outer.map (·.name) ++ names ms := by simp [names]
    have hON' : (outer' ++ ms'.map (·.unknown)).map (·.name) = outer'.map (·.name) ++ names ms' := by simp [names]
    -- A condition's level and its partner's are equivalent.
    have hrec : ∀ {m m'}, m ∈ ms → m' ∈ ms' → ∀ {e' ns ns'}, Condition.existential e' ns ∈ m.conditions →
        Condition.existential e' ns' ∈ m'.conditions → MatchesRel ρ ns ns' →
        ((bijections (levelForm e' (levelRep rep outer ms) (outer ++ ms.map (·.unknown)) ns).nodes
          (levelForm e' (levelRep rep' outer' ms') (outer' ++ ms'.map (·.unknown)) ns').nodes).any fun lam' =>
          fresh lam' (lam ++ π) && (levelForm e' (levelRep rep outer ms) (outer ++ ms.map (·.unknown)) ns).equiv
            (lam' ++ (lam ++ π)) (levelForm e' (levelRep rep' outer' ms') (outer' ++ ms'.map (·.unknown)) ns')) = true := by
      intro m m' hm hm' e' ns ns' hc hc' hr
      have hdn := distinct_cond hd hm hc
      have hdn' := distinct_cond hd' hm' hc'
      obtain ⟨lam', hb', hf', hq'⟩ := levelForm_rewrites hinj ns ns' e' _ _ _ _ (lam ++ π) hr.level
        (by rw [hON]; exact hdn) (by rw [hON']; exact hdn') (by rw [hON]; exact scoped_cond hsc hm hc)
        (by rw [hON]; exact nodup_scope hnd hd) (by rw [hON']; exact nodup_scope hnd' hd')
        (fun a' => by simp only [List.mem_append, ho, hlc.locals, or_and_right, exists_or])
        (fun x hx => by
          rw [hON] at hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hsD x hx
          · exact hD x (List.mem_append_right _ (declared_cond_sub hm hc hx)))
        (by rw [hON]; exact KC) hP1 hP2
        (fun p hp => by
          rcases List.mem_append.1 hp with hp | hp
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp
            obtain ⟨y, hy, e, -⟩ := NF l hl
            exact ⟨fun h => hdn.2 _ h (List.mem_append_right _ (hnode l hl).1),
              fun h => hdn'.2 _ h (List.mem_append_right _ (e ▸ levelNodes_names (List.mem_map_of_mem hy)))⟩
          · exact ⟨fun h => (hπd p hp).1 (declared_cond_sub hm hc h), fun h => (hπd p hp).2 (declared_cond_sub hm' hc' h)⟩)
      exact List.any_eq_true.2 ⟨lam', hb', by rw [hf', hq']; rfl⟩
    -- A path condition and its partner's give related edges, trivial alike.
    have hedge : ∀ {m m'}, PathRel ρ m m' → m ∈ ms → ∀ {pc}, Condition.path pc ∈ m.conditions →
        Edge.trivial (levelRep rep outer ms m.unknown.name, { pc with labelRight := levelRep rep outer ms pc.labelRight }) =
          Edge.trivial (levelRep rep' outer' ms' m'.unknown.name,
            { pc with labelRight := levelRep rep' outer' ms' (ρ pc.labelRight) }) ∧
        edgeRelated (lam ++ π) (levelRep rep outer ms m.unknown.name, { pc with labelRight := levelRep rep outer ms pc.labelRight })
          (levelRep rep' outer' ms' m'.unknown.name,
            { pc with labelRight := levelRep rep' outer' ms' (ρ pc.labelRight) }) = true := by
      intro m m' hr hm pc hc
      have h1 := KC _ (List.mem_append_right _ (List.mem_map_of_mem hm : m.unknown.name ∈ names ms))
      have h2 := KC _ (path_scope hsc hm hc)
      rw [hρn hr]
      refine ⟨?_, by simp [edgeRelated, related, h1, h2]⟩
      simp only [Edge.trivial]
      congr 1
      exact Bool.eq_iff_iff.2 (by rw [beq_iff_eq, beq_iff_eq]; exact pair_unique hP1 hP2 h1 h2)
    have hlam : ∀ l ∈ levelFacts rep outer ms true, (l.name, levelRep rep' outer' ms' (ρ l.name)) ∈ lam ++ π :=
      fun l hl => List.mem_append_left _ (List.mem_map_of_mem (f := fun l => (l.name, levelRep rep' outer' ms' (ρ l.name))) hl)
    refine ⟨lam, by rw [levelForm, levelForm]; exact hbij, hfresh, ?_⟩
    rw [levelForm, levelForm, Form.equiv_mk]
    refine ⟨rfl, sameUnder_eq_true.2 ⟨fun l hl => ?_, fun y hy => ?_⟩, sameUnder_eq_true.2 ⟨fun l hl => ?_, fun y hy => ?_⟩,
      sameUnder_eq_true.2 ⟨fun d hd0 => ?_, fun d' hd0' => ?_⟩, sameUnder_eq_true.2 ⟨fun c hc0 => ?_, fun c' hc0' => ?_⟩⟩
    · obtain ⟨y, hy, e1, e2⟩ := NF l hl
      exact ⟨y, hy, labelRelated_iff.2 ⟨by rw [e1]; exact hlam l hl, e2.symm⟩⟩
    · obtain ⟨l, hl, e1, e2⟩ := NG y hy
      exact ⟨l, hl, labelRelated_iff.2 ⟨by rw [e1]; exact hlam l hl, e2.symm⟩⟩
    · obtain ⟨m, hm, hloc, rfl⟩ := mem_levelFacts.1 hl
      have hx : m.unknown.name ∈ names ms := List.mem_map_of_mem hm
      obtain ⟨m', hm', hr⟩ := hb.paths.1 m hm
      refine ⟨_, mem_levelFacts.2 ⟨m', hm', ?_, rfl⟩,
        labelRelated_iff.2 ⟨by rw [hρn hr]; exact KC _ (List.mem_append_right _ hx), by rw [hr.1]⟩⟩
      rw [hρn hr]
      cases h' : isLocalIn ms' (levelTarget outer' ms' (ρ m.unknown.name))
      · rfl
      · simp [isLocalIn_iff.2 ((ht hx).2.1.2 (isLocalIn_iff.1 h'))] at hloc
    · obtain ⟨m', hm', hloc, rfl⟩ := mem_levelFacts.1 hy
      obtain ⟨m, hm, hr⟩ := hb.paths.2 m' hm'
      have hx : m.unknown.name ∈ names ms := List.mem_map_of_mem hm
      refine ⟨_, mem_levelFacts.2 ⟨m, hm, ?_, rfl⟩,
        labelRelated_iff.2 ⟨by rw [hρn hr]; exact KC _ (List.mem_append_right _ hx), by rw [hr.1]⟩⟩
      rw [hρn hr] at hloc
      cases h' : isLocalIn ms (levelTarget outer ms m.unknown.name)
      · rfl
      · simp [isLocalIn_iff.2 ((ht hx).2.1.1 (isLocalIn_iff.1 h'))] at hloc
    · obtain ⟨htr, m, hm, pc, hc, rfl⟩ := mem_levelEdges.1 hd0
      obtain ⟨m', hm', hr⟩ := hb.paths.1 m hm
      obtain ⟨h1, h2⟩ := hedge hr hm hc
      exact ⟨_, mem_levelEdges.2 ⟨h1 ▸ htr, m', hm', _, hpath hr hc, rfl⟩, h2⟩
    · obtain ⟨htr, m', hm', pc', hc', rfl⟩ := mem_levelEdges.1 hd0'
      obtain ⟨m, hm, hr⟩ := hb.paths.2 m' hm'
      obtain ⟨pc, hc, rfl⟩ := hpath' hr hc'
      obtain ⟨h1, h2⟩ := hedge hr hm hc
      exact ⟨_, mem_levelEdges.2 ⟨h1.trans htr, m, hm, pc, hc, rfl⟩, h2⟩
    · obtain ⟨m, hm, e', ns, hc, rfl⟩ := mem_condForms.1 hc0
      obtain ⟨m', hm', ns', hc', hmr⟩ := hb.cond hm hc
      exact ⟨_, mem_condForms.2 ⟨m', hm', e', ns', hc', rfl⟩, hrec hm hm' hc hc' hmr⟩
    · obtain ⟨m', hm', e', ns', hc', rfl⟩ := mem_condForms.1 hc0'
      obtain ⟨m, hm, ns, hc, hmr⟩ := hb.cond' hm' hc'
      exact ⟨_, mem_condForms.2 ⟨m, hm, _, ns, hc, rfl⟩, hrec hm hm' hc hc' hmr⟩
termination_by ms => sizeOf ms
decreasing_by exact sizeOf_cond_lt hm hc

/-! ## A writing keeps the form -/

variable {s t : Specification}

/-- What a canonical specification's matches declare, and the givens they
use, are its labels. -/
theorem Specification.scope_domain : ∀ x ∈ s.usedGiven.map (·.name) ++ declaredMatches s.matchList, x ∈ s.domain := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.1 hl).1)
  · simp [Specification.labelsIn, declaredInMatches_eq, hx]

/-- `t`'s matches are `s`'s renamed by `ρ`, which keeps the givens and tells
apart `s`'s labels, and reordered, as a form reads them (`LevelRel`). -/
def Specification.RenamedAs (s t : Specification) (ρ : Name → Name) : Prop :=
  (∀ l ∈ s.given, ρ l.name = l.name) ∧ (∀ a ∈ s.domain, ∀ b ∈ s.domain, ρ a = ρ b → a = b) ∧ s.given = t.given ∧
    LevelRel ρ s.matchList t.matchList

theorem Specification.Rewrites.renamedAs (h : s.Rewrites t) : ∃ ρ, s.RenamedAs t ρ :=
  let ⟨ρ, ⟨hfix, hinj⟩, hg, hm, _⟩ := h; ⟨ρ, hfix, hinj, hg, MatchesRel.level (ms := s.matchList) hm⟩

/-- A canonical specification's matches, renamed and reordered, name the
same givens. -/
theorem Specification.RenamedAs.freeIn {ρ : Name → Name} (hs : s.canonical = true) (h : s.RenamedAs t ρ)
    {l : Label} (hl : l ∈ s.given) :
    l.name ∈ freeInMatches [] s.matchList ↔ l.name ∈ freeInMatches [] t.matchList := by
  obtain ⟨hfix, hinj, -, hm⟩ := h
  have := freeIn_rel hinj s.matchList t.matchList _ [] [] hm (canonical_spec hs).2.2
    Specification.scope_domain (by simp) l.name (List.mem_append_right _ (List.mem_map_of_mem hl))
  rwa [hfix l hl] at this

theorem Specification.freeIn_rewrites (hs : s.canonical = true) (h : s.Rewrites t) {l : Label} (hl : l ∈ s.given) :
    l.name ∈ freeInMatches [] s.matchList ↔ l.name ∈ freeInMatches [] t.matchList :=
  let ⟨_, h⟩ := h.renamedAs; h.freeIn hs hl

/-- A canonical specification's matches, renamed and reordered, use the same
givens. -/
theorem Specification.RenamedAs.usedGiven {ρ : Name → Name} (hs : s.canonical = true) (h : s.RenamedAs t ρ) :
    t.usedGiven = s.usedGiven := by
  rw [Specification.usedGiven, Specification.usedGiven, usedGivens, usedGivens, ← h.2.2.1]
  exact (List.filter_congr fun l hl => by simp [h.freeIn hs hl]).symm

theorem Specification.usedGiven_rewrites (hs : s.canonical = true) (h : s.Rewrites t) : t.usedGiven = s.usedGiven :=
  let ⟨_, hl⟩ := h.renamedAs; hl.usedGiven hs

/-- A writing of a canonical specification declares each label once, and
none of the givens its matches use. -/
theorem Specification.distinct_rewrites (hs : s.canonical = true) (h : s.Rewrites t) :
    Distinct (s.usedGiven.map (·.name)) t.matchList := by
  obtain ⟨ρ, ⟨hfix, hinj⟩, -, ⟨l, hl, hp⟩, -⟩ := h
  obtain ⟨-, hd, -⟩ := canonical_spec hs
  have hD : ∀ x ∈ declaredMatches s.matchList, x ∈ s.domain := fun x hx =>
    Specification.scope_domain x (List.mem_append_right _ hx)
  have hP : (declaredMatches t.matchList).Perm ((declaredMatches s.matchList).map ρ) := by
    rw [← declaredInMatches_eq, ← declaredInMatches_eq, ← declaredInMatches_relabel]
    exact ((declaredInMatches_reorders _ l hl).trans (declaredInMatches_perm hp)).symm
  refine ⟨hP.nodup_iff.2 (nodup_map_of_inj hd.1 fun a ha b hb => hinj a (hD a ha) b (hD b hb)), fun x hx hS => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hP.subset hx)
  obtain ⟨g, hg, e⟩ := List.mem_map.1 hS
  have hg' := (List.mem_filter.1 hg).1
  have : y = g.name := hinj y (hD y hy) g.name (List.mem_append_right _ (List.mem_map_of_mem hg')) (by rw [hfix g hg', e])
  exact hd.2 y hy (this ▸ List.mem_map_of_mem hg)

/-- **A writing has an equivalent form** (jinaga-spec#130): a writing of a
canonical specification uses the same givens, and its form is equivalent to
the specification's under the pairing of each given with itself. The writing
need not be canonical. -/
theorem Specification.RenamedAs.form {ρ : Name → Name} (hs : s.canonical = true) (h : s.RenamedAs t ρ)
    (hd' : Distinct (s.usedGiven.map (·.name)) t.matchList) :
    t.usedGiven = s.usedGiven ∧
      Form.EquivUnder ((s.usedGiven.map (·.name)).zip (t.usedGiven.map (·.name))) s.form t.form := by
  have hu := h.usedGiven hs
  obtain ⟨hfix, hinj, -, hm⟩ := h
  obtain ⟨hnd, hd, hsc⟩ := canonical_spec hs
  have hρ : ∀ l ∈ s.usedGiven, ρ l.name = l.name := fun l hl => hfix l (List.mem_filter.1 hl).1
  rw [hu]
  obtain ⟨lam, hb, hf, he⟩ := levelForm_rewrites hinj s.matchList t.matchList true id id s.usedGiven s.usedGiven
    ((s.usedGiven.map (·.name)).zip (s.usedGiven.map (·.name)))
    hm hd hd' hsc hnd hnd
    (fun a' => ⟨fun h => ⟨a', h, by rw [hρ a' h]⟩, fun ⟨a, ha, e⟩ => by rw [e, hρ a ha]; exact ha⟩)
    Specification.scope_domain
    (fun z hz => by obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz; simp [hρ l hl, mem_zip_self, hz])
    (by rwa [List.map_fst_zip (Nat.le_refl _)]) (by rwa [List.map_snd_zip (Nat.le_refl _)])
    (fun ⟨_, _⟩ hp => by
      obtain ⟨h1, h2⟩ := mem_zip_self.1 hp
      exact ⟨fun h => hd.2 _ h h1, fun h => hd'.2 _ h (h2 ▸ h1)⟩)
  obtain ⟨h1, h2⟩ := mem_bijections hb
  refine ⟨rfl, lam, h1 ▸ .refl _, ?_, hf, ?_⟩ <;> unfold Specification.form <;> rwa [hu]

/-- **A writing has an equivalent form** (jinaga-spec#130): a writing of a
canonical specification uses the same givens, and its form is equivalent to
the specification's under the pairing of each given with itself. The writing
need not be canonical. -/
theorem Specification.form_rewrites (hs : s.canonical = true) (h : s.Rewrites t) :
    t.usedGiven = s.usedGiven ∧
      Form.EquivUnder ((s.usedGiven.map (·.name)).zip (t.usedGiven.map (·.name))) s.form t.form :=
  let ⟨_, hl⟩ := h.renamedAs; hl.form hs (s.distinct_rewrites hs h)

/-- **Two feeds, one established feed**, when one's matches are the other's
in another order, each negative condition written on any match of its level
(`LevelRel`), as an excluding feed cut at what its condition depends on is a
writing's (jinaga-spec#156). -/
theorem Specification.sameFeed_of_levelRel {e f : Specification} (he : e.canonical = true) (hf : f.canonical = true)
    (hg : e.given = f.given) (h : LevelRel id e.matchList f.matchList) : e.SameFeed f := by
  have hl : e.RenamedAs f id := ⟨fun _ _ => rfl, fun _ _ _ _ => id, hg, h⟩
  have hu := hl.usedGiven he
  obtain ⟨-, hd', -⟩ := canonical_spec hf
  refine ⟨he, hf, hu.symm, ?_⟩
  have := (hl.form he (hu ▸ hd')).2
  rwa [hu] at this

/-- **A writing has the same key** (jinaga-spec#130): the canonical key of
the form of a writing of a canonical specification, if it is canonical too,
under its givens, is the specification's. -/
theorem Specification.canon_rewrites (hs : s.canonical = true) (ht : t.canonical = true) (h : s.Rewrites t) :
    (s.form.canon (s.usedGiven.map (·.name))).2 = (t.form.canon (t.usedGiven.map (·.name))).2 :=
  let ⟨hu, he⟩ := s.form_rewrites hs h
  (canonKey_iff hs ht (.refl _) (.refl _) (by rw [hu])).2 he

/-! ## A feed written again keeps its identity -/

/-- A writing of a specification, both with no projection. -/
theorem Specification.Rewrites.feed (h : s.Rewrites t) :
    ({ s with projection := .composite [] } : Specification).Rewrites { t with projection := .composite [] } := by
  obtain ⟨ρ, hρ, hg, hm, -⟩ := h
  exact ⟨ρ, hρ.mono rfl fun x hx => by
    simp only [Specification.labelsIn, Projection.allLabels, Component.allLabelsList, List.mem_append,
      List.not_mem_nil, or_false] at hx ⊢; exact .inl hx, hg, hm, by
    simp [Specification.relabel, relabelProjection, relabelComponents, ReordersProjection, ReordersComponents]⟩

/-- The feed `Feed.of` gives: canonical, of the specification's givens with
their start facts, and its matches. -/
theorem Feed.of_some {start : List (Name × FactRef)} {f : Feed} (h : Feed.of s start = some f) :
    f.spec.canonical = true ∧ s.given.mapM (fun l => (start.lookup l.name).map ((l, ·))) = some f.given ∧
      f.spec = { s with projection := .composite [] } := by
  unfold Feed.of at h
  split at h
  · rename_i G hG
    split at h
    · cases h
      refine ⟨‹_›, hG, ?_⟩
      have hmap : ∀ {L : List Label} {G : List (Label × FactRef)},
          L.mapM (fun l => (start.lookup l.name).map ((l, ·))) = some G → G.map (·.1) = L := by
        intro L
        induction L with
        | nil => intro G h; cases h; rfl
        | cons l L ih =>
          intro G h
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq, Option.map_eq_some_iff] at h
          obtain ⟨_, ⟨_, -, rfl⟩, G', hG', rfl⟩ := h
          simp [ih hG']
      simp [Feed.spec, hmap hG]
    · cases h
  · cases h

/-- **A feed written again keeps its identity** (jinaga-spec#130): the feeds
of a specification and of a writing of it, from one start, have one key. -/
theorem Feed.key_rewrites {start : List (Name × FactRef)} {f g : Feed} (h : s.Rewrites t)
    (hf : Feed.of s start = some f) (hg : Feed.of t start = some g) : f.key = g.key := by
  obtain ⟨hfc, hfg, hfs⟩ := Feed.of_some hf
  obtain ⟨hgc, hgg, hgs⟩ := Feed.of_some hg
  have h' := h.feed
  rw [← hfs, ← hgs] at h'
  have hG : f.given = g.given := by
    obtain ⟨_, -, e, -⟩ := h
    rw [← e] at hgg
    exact Option.some.inj (hfg.symm.trans hgg)
  have hused : f.used = g.used := by
    rw [Feed.used, Feed.used, ← hG]
    refine List.filter_congr fun x hx => ?_
    have hx : x.1 ∈ f.spec.given := List.mem_map_of_mem hx
    exact Bool.eq_iff_iff.2 (by simpa [Feed.spec] using f.spec.freeIn_rewrites hfc h' hx)
  refine Feed.key_of_corresponds hfc hgc ⟨f.used, g.used, .refl _, .refl _, by rw [hused], ?_⟩
  rw [Feed.names_used, Feed.names_used]
  exact (f.spec.form_rewrites hfc h').2

end JinagaSpec
