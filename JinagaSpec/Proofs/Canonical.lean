import JinagaSpec.Canonical
import JinagaSpec.Proofs.Reorder
import JinagaSpec.Proofs.Flat
import JinagaSpec.Proofs.NormalForm

/-!
# Equivalent specifications have corresponding solutions

`Canonical.lean` relates two specifications when their canonical forms are
one form under some correspondence of their labels. This file proves what that
means.

* **A form is a conjunction** (`Form.Sat`): its nodes and typed facts are
  facts of their types, its edges hold, and each condition has a solution
  exactly when its flag says it must. Equivalent forms are satisfied together,
  under environments the correspondence relates (`Form.equiv_sat`).
* **A level's solutions are its form's** (`level_ok`): reading a level's matches in order binds labels that
  satisfy its form, each label bound to the fact of the node it was merged
  into, and every environment that satisfies the form is read so.
* **Corresponding solutions** (`correspondences_sound`): if `γ` is a
  correspondence of `s` to `t`, every solution of `s`'s matches from `env` has
  a solution of `t`'s from the facts `γ` gives `t`'s givens
  (`assignment γ env`), binding each fact `s` binds to an unknown to some
  unknown of `t`. So the tuple of one names only facts in tuples of the other.
  And the solution of `s` is one on every graph on which that solution of
  `t` is one, so `s` keeps from one graph to another whatever solutions `t`
  keeps (T6 for a covered feed's page, `page_local`).
* **Every canonical specification corresponds to itself** under the identity
  of its givens (`correspondences_refl`), since its form is closed over its
  nodes and givens (`levelForm_closed`) and a closed form is one with itself
  (`Form.equiv_refl`). This is what keeps the comparison from refusing a
  rule's own feeds (T7).

What is not proved: that the decision is complete for equivalence in
general. Two specifications with the same solutions may have forms no
correspondence relates (a redundant match, an equality two outer labels
share), and are then refused. `Specification.correspondences` is sound and
reflexive, not a decision procedure for equivalence.
-/
namespace JinagaSpec

variable {g : Graph}

/-- The label is bound to a fact of the graph of its type. -/
def Typed (g : Graph) (σ : Env) (l : Label) : Prop := ∃ x ∈ g, x.type = l.type ∧ σ l.name = some x.id

/-- The environment satisfies the form: what its level asks of the facts. -/
def Form.Sat (g : Graph) : Form → Env → Prop
  | .mk _ ns ts es cs, σ => (∀ l ∈ ns, Typed g σ l) ∧ (∀ l ∈ ts, Typed g σ l) ∧
      (∀ e ∈ es, e.2.holds g σ e.1 = true) ∧
      ∀ c ∈ cs.attach, ((∃ τ, (∀ z, z ∉ c.1.nodes.map (·.name) → τ z = σ z) ∧ c.1.Sat g τ) ↔ c.1.flag = true)
termination_by F => sizeOf F
decreasing_by have := List.sizeOf_lt_of_mem c.2; simp; omega

/-- A path condition holds read from either end. -/
theorem PathCondition.holds_reverse (σ : Env) (u : Name) (pc : PathCondition) :
    pc.holds g σ u = ({ rolesLeft := pc.rolesRight, labelRight := u, rolesRight := pc.rolesLeft } : PathCondition).holds
      g σ pc.labelRight := by
  simp only [PathCondition.holds]
  split <;> split <;> simp_all
  rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩, fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩⟩

/-- Related environments read a related edge alike. -/
theorem edgeRelated_holds {π : List (Name × Name)} {σ σ' : Env} (hπ : ∀ p ∈ π, σ p.1 = σ' p.2) {e e' : Edge}
    (h : edgeRelated π e e' = true) : e.2.holds g σ e.1 = e'.2.holds g σ' e'.1 := by
  simp only [edgeRelated, related, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  obtain ⟨⟨u, pc⟩, ⟨u', pc'⟩⟩ := (e, e')
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · simp only [PathCondition.holds, hπ _ h1, hπ _ h2, h3, h4]
  · rw [PathCondition.holds_reverse]
    simp only [PathCondition.holds, hπ _ h1, hπ _ h2, h3, h4]

theorem labelRelated_typed {π : List (Name × Name)} {σ σ' : Env} (hπ : ∀ p ∈ π, σ p.1 = σ' p.2) {l l' : Label}
    (h : labelRelated π l l' = true) : Typed g σ l ↔ Typed g σ' l' := by
  simp only [labelRelated, related, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  simp only [Typed, ← hπ _ h.1, h.2]

theorem sameUnder_iff {α β : Type} {r : α → β → Bool} {xs : List α} {ys : List β} {P : α → Prop} {Q : β → Prop}
    (h : sameUnder r xs ys = true) (hPQ : ∀ x y, r x y = true → (P x ↔ Q y)) :
    (∀ x ∈ xs, P x) ↔ ∀ y ∈ ys, Q y := by
  simp only [sameUnder, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  constructor
  · intro hx y hy; obtain ⟨x, hx', hr⟩ := h.2 y hy; exact (hPQ x y hr).mp (hx x hx')
  · intro hy x hx; obtain ⟨y, hy', hr⟩ := h.1 x hx; exact (hPQ x y hr).mpr (hy y hy')

/-! ## Bijections -/

/-- A bijection pairs the labels of `xs`, in order, with a permutation of
those of `ys`. -/
theorem mem_bijections : ∀ {xs ys : List Label} {lam : List (Name × Name)}, lam ∈ bijections xs ys →
    lam.map (·.1) = xs.map (·.name) ∧ (lam.map (·.2)).Perm (ys.map (·.name))
  | [], [], lam, h => by simp [bijections] at h; simp [h]
  | [], _ :: _, _, h => by simp [bijections] at h
  | x :: xs, ys, lam, h => by
    simp only [bijections, List.mem_flatMap, List.mem_map, List.mem_eraseDups, List.mem_filter] at h
    obtain ⟨y, ⟨hy, -⟩, lam', hlam', rfl⟩ := h
    obtain ⟨h1, h2⟩ := mem_bijections hlam'
    refine ⟨by simp [h1], ?_⟩
    exact (h2.cons y.name).trans ((List.perm_cons_erase hy).map Label.name).symm

theorem self_mem_bijections : ∀ xs : List Label, xs.map (fun l => (l.name, l.name)) ∈ bijections xs xs
  | [] => by simp [bijections]
  | x :: xs => by
    simp only [bijections, List.map_cons, List.mem_flatMap, List.mem_map, List.mem_eraseDups, List.mem_filter]
    exact ⟨x, ⟨List.mem_cons_self, by simp⟩, _, by rw [List.erase_cons_head]; exact self_mem_bijections xs, rfl⟩

/-- In a list whose items have distinct keys, the item found by its key is it. -/
theorem find?_key {α β : Type} [BEq β] [LawfulBEq β] {f : α → β} {l : List α} (hnd : (l.map f).Nodup) {p : α}
    (hp : p ∈ l) : l.find? (f · == f p) = some p := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have : f q ≠ f p := fun h => hnd.1 ⟨p, hp, h.symm⟩
      simp [this, ih hnd.2 hp]

theorem find?_snd {lam : List (Name × Name)} (hnd : (lam.map (·.2)).Nodup) {p : Name × Name} (hp : p ∈ lam) :
    lam.find? (·.2 == p.2) = some p := find?_key hnd hp

/-- Extend related environments across a bijection of new labels: an
environment that changes only `lam`'s first labels has one, changing only its
second labels, that `lam ++ π` relates to it. -/
theorem extend {lam π : List (Name × Name)} {σ σ' τ : Env} (hnd : (lam.map (·.2)).Nodup)
    (hfr : ∀ p ∈ lam, ∀ q ∈ π, p.1 ≠ q.1 ∧ p.2 ≠ q.2) (hπ : ∀ q ∈ π, σ q.1 = σ' q.2)
    (hτ : ∀ z, z ∉ lam.map (·.1) → τ z = σ z) :
    ∃ τ' : Env, (∀ z, z ∉ lam.map (·.2) → τ' z = σ' z) ∧ ∀ p ∈ lam ++ π, τ p.1 = τ' p.2 := by
  refine ⟨fun z => match lam.find? (·.2 == z) with | some p => τ p.1 | none => σ' z, fun z hz => ?_, fun p hp => ?_⟩
  · have : lam.find? (·.2 == z) = none := List.find?_eq_none.mpr fun p hp h =>
      hz (List.mem_map.mpr ⟨p, hp, by simpa using h⟩)
    simp [this]
  · rcases List.mem_append.mp hp with hp | hp
    · have hf : lam.find? (·.2 == p.2) = some p := find?_snd hnd hp
      simp [hf]
    · have hnot : lam.find? (·.2 == p.2) = none := List.find?_eq_none.mpr fun q hq h =>
        (hfr q hq p hp).2 (by simpa using h)
      have h1 : p.1 ∉ lam.map (·.1) := fun h => by
        obtain ⟨q, hq, he⟩ := List.mem_map.mp h; exact (hfr q hq p hp).1 he
      simp [hnot, hτ _ h1, hπ p hp]

theorem Form.sat_mk {e : Bool} {ns ts : List Label} {es : List Edge} {cs : List Form} {σ : Env} :
    (Form.mk e ns ts es cs).Sat g σ ↔ (∀ l ∈ ns, Typed g σ l) ∧ (∀ l ∈ ts, Typed g σ l) ∧
      (∀ e ∈ es, e.2.holds g σ e.1 = true) ∧
      ∀ c ∈ cs, ((∃ τ, (∀ z, z ∉ c.nodes.map (·.name) → τ z = σ z) ∧ c.Sat g τ) ↔ c.flag = true) := by
  rw [Form.Sat]
  simp only [List.mem_attach, true_implies, Subtype.forall]

theorem Form.equiv_mk {π : List (Name × Name)} {e e' : Bool} {ns ts ns' ts' : List Label} {es es' : List Edge}
    {cs cs' : List Form} : (Form.mk e ns ts es cs).equiv π (.mk e' ns' ts' es' cs') = true ↔
      e = e' ∧ sameUnder (labelRelated π) ns ns' = true ∧ sameUnder (labelRelated π) ts ts' = true ∧
      sameUnder (edgeRelated π) es es' = true ∧
      sameUnder (fun c c' => (bijections c.nodes c'.nodes).any fun lam => fresh lam π && c.equiv (lam ++ π) c') cs cs' =
        true := by
  rw [Form.equiv]
  simp only [sameUnder, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true, List.mem_attach,
    true_and, Subtype.exists, Subtype.forall, and_assoc, exists_prop, true_implies]

theorem fresh_iff {lam π : List (Name × Name)} : fresh lam π = true ↔
    (lam.map (·.1)).Nodup ∧ (lam.map (·.2)).Nodup ∧ ∀ p ∈ lam, ∀ q ∈ π, p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  simp [fresh, List.all_eq_true, and_assoc]

/-- **Equivalent forms are satisfied together**, by environments the
correspondence relates. -/
theorem Form.equiv_sat : ∀ (F F' : Form) (π : List (Name × Name)) (σ σ' : Env), F.equiv π F' = true →
    (∀ p ∈ π, σ p.1 = σ' p.2) → (F.Sat g σ ↔ F'.Sat g σ')
  | .mk e ns ts es cs, .mk e' ns' ts' es' cs', π, σ, σ', h, hπ => by
    obtain ⟨-, hns, hts, hes, hcs⟩ := Form.equiv_mk.mp h
    have cond : ∀ c ∈ cs, ∀ c', (∃ lam ∈ bijections c.nodes c'.nodes, fresh lam π = true ∧ c.equiv (lam ++ π) c' = true) →
        c.flag = c'.flag ∧ ((∃ τ, (∀ z, z ∉ c.nodes.map (·.name) → τ z = σ z) ∧ c.Sat g τ) ↔
          (∃ τ, (∀ z, z ∉ c'.nodes.map (·.name) → τ z = σ' z) ∧ c'.Sat g τ)) := by
      intro c hc c' hlam
      obtain ⟨lam, hlam, hfr, heq⟩ := hlam
      obtain ⟨hnd1, hnd2, hfr⟩ := fresh_iff.mp hfr
      obtain ⟨h1, h2⟩ := mem_bijections hlam
      refine ⟨by obtain ⟨_, _, _, _, _⟩ := c; obtain ⟨_, _, _, _, _⟩ := c'; exact (Form.equiv_mk.mp heq).1, ?_, ?_⟩
      · rintro ⟨τ, hτ, hs⟩
        obtain ⟨τ', hτ', hp⟩ := extend hnd2 hfr hπ (fun z hz => hτ z (h1 ▸ hz))
        exact ⟨τ', fun z hz => hτ' z fun h => hz (h2.mem_iff.mp h),
          (Form.equiv_sat c c' (lam ++ π) τ τ' heq hp).mp hs⟩
      · rintro ⟨τ', hτ', hs⟩
        obtain ⟨τ, hτ, hp⟩ := extend (lam := lam.map Prod.swap) (π := π.map Prod.swap) (σ := σ') (σ' := σ) (τ := τ')
          (by rw [List.map_map]; exact hnd1)
          (by simp only [List.mem_map]; rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; exact (hfr p hp q hq).symm)
          (by simp only [List.mem_map]; rintro _ ⟨q, hq, rfl⟩; exact (hπ q hq).symm)
          (fun z hz => hτ' z fun h => hz (by rw [List.map_map]; exact h2.mem_iff.mpr h))
        refine ⟨τ, fun z hz => hτ z fun h => hz (by rw [List.map_map] at h; rw [← h1]; exact h), ?_⟩
        refine (Form.equiv_sat c c' (lam ++ π) τ τ' heq fun p hp' => ?_).mpr hs
        exact (hp p.swap (by simpa [List.map_append] using List.mem_map_of_mem (f := Prod.swap) hp')).symm
    rw [Form.sat_mk, Form.sat_mk]
    refine and_congr (sameUnder_iff hns fun _ _ => labelRelated_typed hπ) <|
      and_congr (sameUnder_iff hts fun _ _ => labelRelated_typed hπ) <|
      and_congr (sameUnder_iff hes fun _ _ h => by rw [edgeRelated_holds hπ h]) ?_
    simp only [sameUnder, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hcs
    constructor
    · intro hl c' hc'
      obtain ⟨c, hc, hr⟩ := hcs.2 c' hc'
      obtain ⟨hf, hx⟩ := cond c hc c' hr
      rw [← hx, ← hf]; exact hl c hc
    · intro hr c hc
      obtain ⟨c', hc', hr'⟩ := hcs.1 c hc
      obtain ⟨hf, hx⟩ := cond c hc c' hr'
      rw [hx, hf]; exact hr c' hc'
termination_by F => sizeOf F
decreasing_by all_goals (have := List.sizeOf_lt_of_mem hc; simp; omega)

/-! ## A level's solutions are its form's -/

theorem holds_existential {σ : Env} {u : Name} {e : Bool} {ms : List Match} :
    holds g σ u (.existential e ms) = true ↔ ((∃ τ, τ ∈ evalMatches g σ ms) ↔ e = true) := by
  cases e
  · rw [holds_notExists]; simp
  · rw [holds_exists]; simp

/-- An invariant of each step holds after a fold. -/
theorem foldl_inv {α β : Type} {P : α → Prop} {step : α → β → α} (h : ∀ a b, P a → P (step a b)) :
    ∀ (L : List β) (a : α), P a → P (L.foldl step a)
  | [], _, ha => ha
  | b :: L, a, ha => foldl_inv h L _ (h a b ha)

theorem mem_closure_self (eqs : List (Name × Name)) (x : Name) : x ∈ closure eqs x :=
  foldl_inv (P := (x ∈ ·)) (fun _ _ h => List.mem_append_left _ h) _ _ (List.mem_singleton_self x)

/-- Every label the closure joins to `x` has `x`'s fact, if every equality
holds. -/
theorem closure_respects {f : Name → Option FactId} {eqs : List (Name × Name)} (h : ∀ p ∈ eqs, f p.1 = f p.2)
    (x : Name) : ∀ y ∈ closure eqs x, f y = f x := by
  refine foldl_inv (P := fun xs => ∀ y ∈ xs, f y = f x) (fun xs _ hxs y hy => ?_) _ _ (by simp)
  rcases List.mem_append.mp hy with hy | hy
  · exact hxs y hy
  · obtain ⟨⟨a, b⟩, hp, hy⟩ := List.mem_filterMap.mp hy
    simp only [List.contains_iff_mem] at hy
    by_cases ha : a ∈ xs
    · simp only [ha, ite_true, Option.some.injEq] at hy; subst hy
      rw [← h _ hp]; exact hxs a ha
    · by_cases hb : b ∈ xs
      · simp only [ha, hb, ite_true, Option.some.injEq, ite_false] at hy; subst hy
        rw [h _ hp]; exact hxs b hb
      · simp [ha, hb] at hy

theorem levelTarget_mem (outer : List Label) (ms : List Match) (x : Name) :
    levelTarget outer ms x ∈ closure (equalities ms) x := by
  unfold levelTarget mergeTarget
  dsimp only
  split
  · exact mem_closure_self _ x
  · rename_i l hl
    have hl := (List.mem_filter.mp (List.mem_of_mem_head? hl)).2
    split
    · cases ho : (outer.filter fun o => (closure (equalities ms) x).contains o.name).head? with
      | none => exact List.contains_iff_mem.mp hl
      | some o => exact List.contains_iff_mem.mp (List.mem_filter.mp (List.mem_of_mem_head? ho)).2
    · exact mem_closure_self _ x

/-- An unknown merged into a label that is not an unknown is merged into an
outer label. -/
theorem levelTarget_outer {outer : List Label} {ms : List Match} {x : Name} (hx : isLocalIn ms x = true)
    (hy : isLocalIn ms (levelTarget outer ms x) = false) : levelTarget outer ms x ∈ outer.map (·.name) := by
  revert hy
  unfold levelTarget mergeTarget
  dsimp only
  split
  · simp [hx]
  · rename_i l hl
    have hl := (List.mem_filter.mp (List.mem_of_mem_head? hl)).1
    have hll : isLocalIn ms l.name = true := by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl; exact List.any_eq_true.mpr ⟨m, hm, by simp⟩
    split
    · cases ho : (outer.filter fun o => (closure (equalities ms) x).contains o.name).head? with
      | none => simp [hll]
      | some o => exact fun _ => List.mem_map_of_mem (List.mem_filter.mp (List.mem_of_mem_head? ho)).1
    · simp [hx]

theorem isLocalIn_iff {ms : List Match} {z : Name} : isLocalIn ms z = true ↔ z ∈ names ms := by
  simp [isLocalIn, names, List.any_eq_true]

theorem mem_condFormsOf {rep : Name → Name} {outer : List Label} {F : Form} :
    ∀ {cs : List Condition}, F ∈ condFormsOf rep outer cs ↔
      ∃ e ms, Condition.existential e ms ∈ cs ∧ F = levelForm e rep outer ms
  | [] => by simp [condFormsOf]
  | .path _ :: cs => by rw [condFormsOf, mem_condFormsOf]; simp
  | .existential e ms :: cs => by
    rw [condFormsOf, List.mem_cons, mem_condFormsOf]
    constructor
    · rintro (rfl | ⟨e', ms', h, rfl⟩)
      · exact ⟨e, ms, List.mem_cons_self .., rfl⟩
      · exact ⟨e', ms', List.mem_cons_of_mem _ h, rfl⟩
    · rintro ⟨e', ms', h, rfl⟩
      rcases List.mem_cons.mp h with h | h
      · cases h; exact Or.inl rfl
      · exact Or.inr ⟨e', ms', h, rfl⟩

theorem mem_condForms {rep : Name → Name} {outer : List Label} {F : Form} :
    ∀ {ms : List Match}, F ∈ condForms rep outer ms ↔
      ∃ m ∈ ms, ∃ e ms', Condition.existential e ms' ∈ m.conditions ∧ F = levelForm e rep outer ms'
  | [] => by simp [condForms]
  | .mk u cs :: rest => by
    rw [condForms, List.mem_append, mem_condFormsOf, mem_condForms]
    simp only [List.mem_cons, exists_eq_or_imp, Match.conditions_mk]

theorem mem_levelFacts {rep : Name → Name} {outer : List Label} {ms : List Match} {b : Bool} {l : Label} :
    l ∈ levelFacts rep outer ms b ↔ ∃ m ∈ ms, isLocalIn ms (levelTarget outer ms m.unknown.name) = b ∧
      l = { m.unknown with name := levelRep rep outer ms m.unknown.name } := by
  simp only [levelFacts, List.mem_eraseDups, List.mem_filterMap, beq_iff_eq]
  constructor
  · rintro ⟨m, hm, h⟩
    split at h
    · exact ⟨m, hm, ‹_›, (Option.some.inj h).symm⟩
    · simp at h
  · rintro ⟨m, hm, hb, rfl⟩
    exact ⟨m, hm, by simp [hb]⟩

theorem mem_levelEdges {rep : Name → Name} {outer : List Label} {ms : List Match} {e : Edge} :
    e ∈ levelEdges rep outer ms ↔ e.trivial = false ∧ ∃ m ∈ ms, ∃ pc, Condition.path pc ∈ m.conditions ∧
      e = (levelRep rep outer ms m.unknown.name, { pc with labelRight := levelRep rep outer ms pc.labelRight }) := by
  simp only [levelEdges, List.mem_eraseDups, List.mem_filter, List.mem_flatMap, List.mem_filterMap,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨⟨m, hm, c, hc, h⟩, ht⟩
    cases c with
    | path pc => exact ⟨ht, m, hm, pc, hc, (Option.some.inj h).symm⟩
    | existential => simp at h
  · rintro ⟨ht, m, hm, pc, hc, rfl⟩
    exact ⟨⟨m, hm, _, hc, rfl⟩, ht⟩

/-- Where a match's conditions see: a path condition, the labels in scope
before it, and an existential condition, those and its unknown. -/
theorem scoped_mem : ∀ {S : List Name} {ms : List Match}, ScopedMatches S ms → ∀ m ∈ ms,
    ∃ T, (∀ x ∈ T, x ∈ S ∨ x ∈ names ms) ∧ m.unknown.name ∈ names ms ∧
      ScopedConditions (m.unknown.name :: T) T m.conditions
  | _, [], _, _, hm => by simp at hm
  | S, .mk u cs :: rest, ⟨hcs, hrest⟩, m, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨S, fun x hx => .inl hx, by simp [names], hcs⟩
    · obtain ⟨T, hT, hn, h⟩ := scoped_mem hrest m hm
      refine ⟨T, fun x hx => ?_, by simp [names] at hn ⊢; exact .inr hn, h⟩
      rcases hT x hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact .inr (by simp [names])
        · exact .inl hx
      · exact .inr (by simp [names] at hx ⊢; exact .inr hx)

theorem names_sublist : ∀ ms : List Match, (names ms).Sublist (declaredMatches ms)
  | [] => by simp [names, declaredMatches]
  | .mk u cs :: rest => by
    simp only [names, List.map_cons, declaredMatches]
    exact (names_sublist rest).cons_cons _ |>.trans (List.Sublist.cons_cons _ (List.sublist_append_right _ _))

theorem declared_sublist {e : Bool} {ms : List Match} :
    ∀ {cs : List Condition}, Condition.existential e ms ∈ cs → (declaredMatches ms).Sublist (declaredConditions cs)
  | c :: cs, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [declaredConditions]; exact List.sublist_append_left _ _
    · have := declared_sublist h
      cases c with
      | path => simpa [declaredConditions] using this
      | existential => simp only [declaredConditions]; exact this.trans (List.sublist_append_right _ _)

theorem count_cond {e : Bool} {ms' : List Match} (x : Name) : ∀ {ms : List Match} {m : Match}, m ∈ ms →
    Condition.existential e ms' ∈ m.conditions →
      (names ms ++ declaredMatches ms').count x ≤ (declaredMatches ms).count x
  | .mk u cs :: rest, m, hm, hc => by
    simp only [names, List.map_cons, declaredMatches, List.cons_append, List.count_cons, List.count_append]
    rcases List.mem_cons.mp hm with rfl | hm
    · have h1 := (declared_sublist hc).count_le x
      have h2 := (names_sublist rest).count_le x
      simp only [names, Match.conditions_mk] at h1 h2; simp only [Match.unknown_mk]
      by_cases hux : u.name = x <;> simp [hux] <;> omega
    · have := count_cond x hm hc; simp only [names, List.count_append] at this; simp only [Match.unknown_mk]
      by_cases hux : u.name = x <;> simp [hux] at this ⊢ <;> omega

/-- A condition's level declares labels new to its level's own and to the
scope. -/
theorem distinct_cond {S : List Name} {ms : List Match} (hd : Distinct S ms) {m : Match} (hm : m ∈ ms) {e : Bool}
    {ms' : List Match} (hc : Condition.existential e ms' ∈ m.conditions) : Distinct (S ++ names ms) ms' := by
  have hcount := fun x => count_cond x hm hc
  have hnd := nodup_of_count_le hcount hd.1
  refine ⟨(List.nodup_append.mp hnd).2.1, fun x hx hxS => ?_⟩
  rcases List.mem_append.mp hxS with hxS | hxS
  · exact hd.2 x (mem_of_count_le hcount (List.mem_append_right _ hx)) hxS
  · exact (List.nodup_append.mp hnd).2.2 x hxS x hx rfl

theorem sizeOf_cond_lt {ms : List Match} {m : Match} (hm : m ∈ ms) {e : Bool} {ms' : List Match}
    (hc : Condition.existential e ms' ∈ m.conditions) : sizeOf ms' < sizeOf ms := by
  have h1 := List.sizeOf_lt_of_mem hm
  obtain ⟨u, cs⟩ := m
  have h2 := List.sizeOf_lt_of_mem hc
  simp at h1 h2 ⊢; omega

/-- A path condition with no roles holds when its two labels are one fact. -/
theorem PathCondition.holds_nil {pc : PathCondition} (hl : pc.rolesLeft = []) (hr : pc.rolesRight = [])
    {σ : Env} {u : Name} : pc.holds g σ u = true ↔ ∃ a, σ u = some a ∧ σ pc.labelRight = some a := by
  simp only [PathCondition.holds, hl, hr, Graph.walk]
  split <;> simp_all [eq_comm]

/-- A path condition read from labels bound to the same facts. -/
theorem PathCondition.holds_congr (pc : PathCondition) {σ σ' : Env} {u u' r : Name} (hu : σ u = σ' u')
    (hr : σ pc.labelRight = σ' r) : pc.holds g σ u = ({ pc with labelRight := r } : PathCondition).holds g σ' u' := by
  simp only [PathCondition.holds, hu, hr]

theorem typed_congr {σ σ' : Env} {l : Label} {n : Name} (h : σ l.name = σ' n) : Typed g σ l ↔ Typed g σ' { l with name := n } := by
  simp only [Typed, h]

/-- The facts the level's form describes are its unknowns, as the facts they
stand for. -/
theorem levelFacts_mem {rep : Name → Name} {outer : List Label} {ms : List Match} {m : Match} (hm : m ∈ ms) :
    { m.unknown with name := levelRep rep outer ms m.unknown.name } ∈
      levelFacts rep outer ms (isLocalIn ms (levelTarget outer ms m.unknown.name)) :=
  mem_levelFacts.mpr ⟨m, hm, rfl, rfl⟩

variable {rep : Name → Name} {outer : List Label} {ms : List Match}

theorem levelRep_outer {z : Name} (hz : z ∉ names ms) : levelRep rep outer ms z = rep z := by
  simp [levelRep, show isLocalIn ms z = false from by cases h : isLocalIn ms z; rfl; exact absurd (isLocalIn_iff.mp h) hz]

/-- The level's nodes are among its unknowns. -/
theorem levelNodes_names {z : Name} (hz : z ∈ (levelFacts rep outer ms true).map (·.name)) : z ∈ names ms := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hz
  obtain ⟨m, hm, hb, rfl⟩ := mem_levelFacts.mp hl
  simp only [levelRep, isLocalIn_iff.mpr (List.mem_map_of_mem hm), hb, ite_true]
  exact isLocalIn_iff.mp hb

/-- An unknown stands for its node, or for an outer label. -/
theorem levelRep_local {x : Name} (hx : x ∈ names ms) :
    (levelRep rep outer ms x = levelTarget outer ms x ∧ levelTarget outer ms x ∈ (levelFacts rep outer ms true).map (·.name)) ∨
      (levelTarget outer ms x ∈ outer.map (·.name) ∧ levelRep rep outer ms x = rep (levelTarget outer ms x)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
  have hxl := isLocalIn_iff.mpr hx
  cases ht : isLocalIn ms (levelTarget outer ms m.unknown.name)
  · exact .inr ⟨levelTarget_outer hxl ht, by simp [levelRep, hxl, ht]⟩
  · refine .inl ⟨by simp [levelRep, hxl, ht], ?_⟩
    have := levelFacts_mem (rep := rep) (outer := outer) hm
    rw [ht] at this
    exact List.mem_map.mpr ⟨_, this, by simp [levelRep, hxl, ht]⟩

/-- Each label in scope stands for a node or for what an outer label stands for. -/
theorem levelRep_mem {S R : List Name} (hS : outer.map (·.name) = S) (hd : Distinct S ms)
    (hrep : ∀ z ∈ S, rep z ∈ R) : ∀ z ∈ S ++ names ms, levelRep rep outer ms z ∈ (levelFacts rep outer ms true).map (·.name) ++ R := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · rw [levelRep_outer fun h => hd.2 z ((names_sublist ms).subset h) hz]; exact List.mem_append_right _ (hrep z hz)
  · rcases levelRep_local (rep := rep) (outer := outer) hz with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h]; exact List.mem_append_left _ h'
    · rw [h']; exact List.mem_append_right _ (hrep _ (hS ▸ h))

/-- A path condition names a label in scope. -/
theorem path_scope {S : List Name} (hsc : ScopedMatches S ms) {m : Match} (hm : m ∈ ms) {pc : PathCondition}
    (hc : Condition.path pc ∈ m.conditions) : pc.labelRight ∈ S ++ names ms := by
  obtain ⟨T, hT, -, hcs⟩ := scoped_mem hsc m hm
  exact List.mem_append.mpr (hT _ (scopedConditions_mem hcs hc))

/-- What a condition's level inherits: its labels are new, it names only labels
in scope, and the facts its outer labels stand for are its parent's nodes or
what the parent's outer labels stand for. -/
theorem cond_level {S R : List Name} (hS : outer.map (·.name) = S) (hd : Distinct S ms) (hsc : ScopedMatches S ms)
    (hrep : ∀ z ∈ S, rep z ∈ R) {m : Match} (hm : m ∈ ms) {e : Bool} {ms' : List Match}
    (hc : Condition.existential e ms' ∈ m.conditions) :
    (outer ++ ms.map (·.unknown)).map (·.name) = S ++ names ms ∧ Distinct (S ++ names ms) ms' ∧
      ScopedMatches (S ++ names ms) ms' ∧
      ∀ z ∈ S ++ names ms, levelRep rep outer ms z ∈ (levelFacts rep outer ms true).map (·.name) ++ R := by
  refine ⟨by simp [hS, names], distinct_cond hd hm hc, ?_, levelRep_mem hS hd hrep⟩
  · obtain ⟨T, hT, hmn, hcs⟩ := scoped_mem hsc m hm
    refine scopedMatches_mono _ _ _ (fun x hx => ?_) (scopedConditions_mem hcs hc)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_right _ hmn
    · exact List.mem_append.mpr (hT x hx)

/-- **A level's solutions are its form's.** Read with `σ` around it, each
solution of the matches satisfies the form, each label bound to the fact of
the node it stands for (`τ'`); and each environment that satisfies the form,
changing `τ` only at its nodes, gives a solution that binds each unknown to
its node's fact. `rep` says which fact each outer label stands for, and `τ`
binds those facts as `σ` binds the outer labels. -/
theorem level_ok : ∀ (ms : List Match) (e : Bool) (rep : Name → Name) (outer : List Label) (σ τ : Env),
    Distinct (outer.map (·.name)) ms → ScopedMatches (outer.map (·.name)) ms →
    (∀ z ∈ outer.map (·.name), rep z ∈ outer.map (·.name)) →
    (∀ z ∈ outer.map (·.name), σ z = τ (rep z)) →
    (∀ σ' ∈ evalMatches g σ ms,
      (levelForm e rep outer ms).Sat g (fun z => if z ∈ (levelForm e rep outer ms).nodes.map (·.name) then σ' z else τ z) ∧
      ∀ z ∈ outer.map (·.name) ++ names ms,
        σ' z = (fun z => if z ∈ (levelForm e rep outer ms).nodes.map (·.name) then σ' z else τ z) (levelRep rep outer ms z)) ∧
    (∀ τ', (levelForm e rep outer ms).Sat g τ' → (∀ z, z ∉ (levelForm e rep outer ms).nodes.map (·.name) → τ' z = τ z) →
      (fun z => if z ∈ names ms then τ' (levelRep rep outer ms z) else σ z) ∈ evalMatches g σ ms)
  | ms, e, rep, outer, σ, τ, hd, hsc, hrep, hrel => by
    -- Names for the level's pieces.
    generalize hS : outer.map (·.name) = S at hd hsc hrep hrel
    generalize hF : levelForm e rep outer ms = F
    have hnd : (names ms).Nodup := (names_sublist ms).nodup hd.1
    have hdis : ∀ x ∈ names ms, x ∉ S := fun x hx => hd.2 x ((names_sublist ms).subset hx)
    have hnodes : F.nodes = levelFacts rep outer ms true := by rw [← hF, levelForm]; rfl
    have hsat : ∀ τ', F.Sat g τ' ↔ (∀ l ∈ levelFacts rep outer ms true, Typed g τ' l) ∧
        (∀ l ∈ levelFacts rep outer ms false, Typed g τ' l) ∧ (∀ e ∈ levelEdges rep outer ms, e.2.holds g τ' e.1 = true) ∧
        ∀ c ∈ condForms (levelRep rep outer ms) (outer ++ ms.map (·.unknown)) ms,
          ((∃ τ, (∀ z, z ∉ c.nodes.map (·.name) → τ z = τ' z) ∧ c.Sat g τ) ↔ c.flag = true) := fun τ' => by
      rw [← hF, levelForm]; exact Form.sat_mk
    -- Outer labels stand for what `rep` says; they are no unknown and no node.
    have hrepS : ∀ z ∈ S, levelRep rep outer ms z = rep z := fun z hz => levelRep_outer fun h => hdis z h hz
    have hnodeN : ∀ z ∈ F.nodes.map (·.name), z ∈ names ms := fun z hz => levelNodes_names (hnodes ▸ hz)
    have hnotS : ∀ z ∈ S, rep z ∉ F.nodes.map (·.name) := fun z hz h => hdis _ (hnodeN _ h) (hrep z hz)
    -- The conditions' levels: their solutions are their forms'.
    have cond : ∀ m ∈ ms, ∀ e' ms', Condition.existential e' ms' ∈ m.conditions → ∀ σ' τ' : Env,
        (∀ z ∈ S ++ names ms, σ' z = τ' (levelRep rep outer ms z)) →
        ((∃ σ'', σ'' ∈ evalMatches g σ' ms') ↔ ∃ τ'', (∀ z, z ∉ (levelForm e' (levelRep rep outer ms)
          (outer ++ ms.map (·.unknown)) ms').nodes.map (·.name) → τ'' z = τ' z) ∧
          (levelForm e' (levelRep rep outer ms) (outer ++ ms.map (·.unknown)) ms').Sat g τ'') := by
      intro m hm e' ms' hc σ' τ' hrel'
      obtain ⟨hS', hd', hsc', hrep'⟩ := cond_level hS hd hsc hrep hm hc
      have ih := level_ok ms' e' (levelRep rep outer ms) (outer ++ ms.map (·.unknown)) σ' τ' (hS' ▸ hd') (hS' ▸ hsc')
        (fun z hz => by
          rw [hS'] at hz ⊢
          rcases List.mem_append.mp (hrep' z hz) with h | h
          · exact List.mem_append_right _ (levelNodes_names h)
          · exact List.mem_append_left _ h)
        (hS' ▸ hrel')
      constructor
      · rintro ⟨σ'', hσ''⟩
        exact ⟨_, fun z hz => by simp [hz], (ih.1 σ'' hσ'').1⟩
      · rintro ⟨τ'', hag, hs⟩
        exact ⟨_, ih.2 τ'' hs hag⟩
    have hunk : ∀ m ∈ ms, m.unknown.name ∈ names ms := fun m hm => List.mem_map_of_mem hm
    refine ⟨fun σ' hσ' => ?_, fun τ' hs hag => ?_⟩
    · -- Soundness: the solution satisfies the form.
      have hsat' := (evalMatches_iff ms S σ σ' hsc hnd hdis).mp hσ'
      have heqs : ∀ p ∈ equalities ms, σ' p.1 = σ' p.2 := by
        intro p hp
        obtain ⟨m, hm, hp⟩ := List.mem_flatMap.mp hp
        obtain ⟨c, hc, hp⟩ := List.mem_filterMap.mp hp
        cases c with
        | existential => simp at hp
        | path pc =>
          simp only at hp
          split at hp
          · rename_i hn
            simp only [Bool.and_eq_true, List.isEmpty_iff] at hn
            cases hp
            have := (allHold_iff _).mp (hsat'.hold m hm) _ hc
            obtain ⟨a, h1, h2⟩ := (PathCondition.holds_nil hn.1 hn.2).mp this
            exact h1.trans h2.symm
          · simp at hp
      have hcl := closure_respects heqs
      generalize hτ' : (fun z => if z ∈ F.nodes.map (·.name) then σ' z else τ z) = τ'
      have hS1 : ∀ z ∈ S, σ' z = τ' (rep z) := fun z hz => by
        rw [← hτ']; simp only [hnotS z hz, ite_false]
        rw [← hrel z hz, evalMatches_frame hσ' z (fun h => hdis z h hz)]
      have hrel' : ∀ z ∈ S ++ names ms, σ' z = τ' (levelRep rep outer ms z) := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · rw [hrepS z hz]; exact hS1 z hz
        · rcases levelRep_local (rep := rep) (outer := outer) hz with ⟨h, h'⟩ | ⟨h, h'⟩
          · rw [h, ← hτ']; simp only [hnodes ▸ h', ite_true]
            exact (hcl z _ (levelTarget_mem outer ms z)).symm
          · rw [h', ← hS1 _ (hS ▸ h)]; exact (hcl z _ (levelTarget_mem outer ms z)).symm
      refine ⟨(hsat τ').mpr ⟨?_, ?_, ?_, ?_⟩, hrel'⟩
      · intro l hl
        obtain ⟨m, hm, -, rfl⟩ := mem_levelFacts.mp hl
        exact (typed_congr (hrel' _ (List.mem_append_right _ (hunk m hm)))).mp
          (hsat'.typed m hm |> fun ⟨x, hx, ht, hv⟩ => ⟨x, hx, ht, hv⟩)
      · intro l hl
        obtain ⟨m, hm, -, rfl⟩ := mem_levelFacts.mp hl
        exact (typed_congr (hrel' _ (List.mem_append_right _ (hunk m hm)))).mp
          (hsat'.typed m hm |> fun ⟨x, hx, ht, hv⟩ => ⟨x, hx, ht, hv⟩)
      · intro ed hed
        obtain ⟨-, m, hm, pc, hc, rfl⟩ := mem_levelEdges.mp hed
        rw [← PathCondition.holds_congr pc (hrel' _ (List.mem_append_right _ (hunk m hm)))
          (hrel' _ (path_scope hsc hm hc))]
        exact (allHold_iff _).mp (hsat'.hold m hm) _ hc
      · intro c hc
        obtain ⟨m, hm, e', ms', hc', rfl⟩ := mem_condForms.mp hc
        rw [← cond m hm e' ms' hc' σ' τ' hrel', show (levelForm e' _ _ ms').flag = e' by rw [levelForm]; rfl]
        exact holds_existential.mp ((allHold_iff _).mp (hsat'.hold m hm) _ hc')
    · -- Completeness: the form's solution is read.
      obtain ⟨hn, ht, he, hc⟩ := (hsat τ').mp hs
      generalize hσ' : (fun z => if z ∈ names ms then τ' (levelRep rep outer ms z) else σ z) = σ'
      have hrel' : ∀ z ∈ S ++ names ms, σ' z = τ' (levelRep rep outer ms z) := by
        intro z hz
        rw [← hσ']
        rcases List.mem_append.mp hz with hz | hz
        · have : z ∉ names ms := fun h => hdis z h hz
          simp only [this, ↓reduceIte]
          rw [hrepS z hz, hrel z hz, hag _ (hnotS z hz)]
        · simp [hz]
      have htyped : ∀ m ∈ ms, Typed g σ' m.unknown := fun m hm => by
        have hl := levelFacts_mem (rep := rep) (outer := outer) hm
        have := (typed_congr (g := g) (hrel' _ (List.mem_append_right _ (hunk m hm)))).mpr
        cases hb : isLocalIn ms (levelTarget outer ms m.unknown.name) <;> rw [hb] at hl
        · exact this (ht _ hl)
        · exact this (hn _ hl)
      refine (evalMatches_iff ms S σ σ' hsc hnd hdis).mpr ⟨fun x hx => by rw [← hσ']; simp [hx],
        fun m hm => htyped m hm, fun m hm => (allHold_iff _).mpr fun c hcm => ?_⟩
      cases c with
      | path pc =>
        have hu := hrel' _ (List.mem_append_right _ (hunk m hm))
        have hr := hrel' _ (path_scope hsc hm hcm)
        cases htr : Edge.trivial (levelRep rep outer ms m.unknown.name,
            { pc with labelRight := levelRep rep outer ms pc.labelRight })
        · show pc.holds g σ' m.unknown.name = true
          rw [PathCondition.holds_congr pc hu hr]
          exact he _ (mem_levelEdges.mpr ⟨htr, m, hm, pc, hcm, rfl⟩)
        · simp only [Edge.trivial, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at htr
          obtain ⟨⟨hl, hr'⟩, heq⟩ := htr
          obtain ⟨x, -, -, hx⟩ := htyped m hm
          exact (PathCondition.holds_nil hl hr').mpr ⟨x.id, hx, by rw [hr, ← heq, ← hu, hx]⟩
      | existential e' ms' =>
        refine holds_existential.mpr ((cond m hm e' ms' hcm σ' τ' hrel').trans ?_)
        have := hc _ (mem_condForms.mpr ⟨m, hm, e', ms', hcm, rfl⟩)
        rwa [show (levelForm e' _ _ ms').flag = e' by rw [levelForm]; rfl] at this
termination_by ms => sizeOf ms
decreasing_by exact sizeOf_cond_lt hm hc

theorem canonical_spec {s : Specification} (h : s.canonical = true) :
    (s.usedGiven.map (·.name)).Nodup ∧ Distinct (s.usedGiven.map (·.name)) s.matchList ∧
      ScopedMatches (s.usedGiven.map (·.name)) s.matchList := by
  simp only [Specification.canonical, bindsOnceDeep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact ⟨h.1, ⟨h.2.1.1, fun x hx hS => by simpa [hS] using h.2.1.2 x hx⟩, isScopedMatches_spec _ _ h.2.2⟩

/-- The facts a correspondence gives the second specification's givens are
those the first's bind. -/
theorem assignment_pair {γ : List (Name × Name)} (hnd : (γ.map (·.2)).Nodup) (env : Env) :
    ∀ p ∈ γ, env p.1 = assignment γ env p.2 := fun p hp => by
  simp [assignment, find?_snd hnd hp]

/-- The identity correspondence gives each given the fact it had. -/
theorem assignment_refl {U : List Label} (hnd : (U.map (·.name)).Nodup) (env : Env) {n : Name}
    (hn : n ∈ U.map (·.name)) : assignment (U.map fun l => (l.name, l.name)) env n = env n := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hn
  exact (assignment_pair (by simpa [List.map_map, Function.comp_def] using hnd) env _ (List.mem_map_of_mem hl)).symm

/-- Only specifications in canonical form correspond. -/
theorem canonical_of_correspondences {s t : Specification} {γ : List (Name × Name)} (h : γ ∈ s.correspondences t) :
    s.canonical = true ∧ t.canonical = true := by
  simp only [Specification.correspondences] at h
  split at h
  · simp_all
  · cases h

/-- **Corresponding solutions.** If `γ` is a correspondence of `s` to `t`,
every solution of `s`'s matches from `env` has a solution of `t`'s matches
from the facts `γ` gives `t`'s givens, which binds every fact `s` binds to an
unknown to an unknown of its own; and the solution of `s` is one on every
graph on which that solution of `t` is one. So whatever keeps `t`'s solutions
from one graph to another keeps `s`'s. -/
theorem correspondences_sound {s t : Specification} {γ : List (Name × Name)} (hγ : γ ∈ s.correspondences t)
    {env σ : Env} (hσ : σ ∈ evalMatches g env s.matchList) :
    ∃ σ' ∈ evalMatches g (assignment γ env) t.matchList,
      (∀ x ∈ names s.matchList, ∃ y ∈ names t.matchList, σ x = σ' y) ∧
      ∀ g' : Graph, σ' ∈ evalMatches g' (assignment γ env) t.matchList → σ ∈ evalMatches g' env s.matchList := by
  simp only [Specification.correspondences] at hγ
  split at hγ
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hγb, hlam⟩ := List.mem_filter.mp hγ
    obtain ⟨lam, h1, h2, hfr, heq⟩ : ∃ lam : List (Name × Name), lam.map (·.1) = s.form.nodes.map (·.name) ∧
        (lam.map (·.2)).Perm (t.form.nodes.map (·.name)) ∧ fresh lam γ = true ∧ s.form.equiv (lam ++ γ) t.form = true := by
      simp only [Bool.and_eq_true] at hlam
      exact ⟨_, by simp [List.map_map, Function.comp_def], List.isPerm_iff.1 hlam.1.1, hlam.1.2, hlam.2⟩
    have hγnd : (γ.map (·.2)).Nodup := by
      obtain ⟨-, h⟩ := mem_bijections hγb
      exact h.nodup_iff.mpr (canonical_spec hc.2).1
    obtain ⟨hnd1, hnd2, hfr⟩ := fresh_iff.mp hfr
    obtain ⟨-, hds, hss⟩ := canonical_spec hc.1
    obtain ⟨-, hdt, hst⟩ := canonical_spec hc.2
    have hs := (level_ok s.matchList true id s.usedGiven env env hds hss (fun z hz => hz) fun _ _ => rfl).1 σ hσ
    generalize hτs : (fun z => if z ∈ (levelForm true id s.usedGiven s.matchList).nodes.map (·.name) then σ z else env z) = τs at hs
    obtain ⟨τt, hτt, hp⟩ := extend (σ := env) (σ' := assignment γ env) (τ := τs) hnd2 hfr (assignment_pair hγnd env)
      (fun z hz => by rw [← hτs]; simp only [Specification.form] at h1; rw [h1] at hz; simp [hz])
    have hsat := (Form.equiv_sat _ _ _ τs τt heq hp).mp hs.1
    have hlt := level_ok (g := g) t.matchList true id t.usedGiven (assignment γ env) (assignment γ env) hdt hst
      (fun z hz => hz) fun _ _ => rfl
    have ht := hlt.2 τt hsat fun z hz => hτt z fun h => hz (h2.mem_iff.mp h)
    -- `τt` binds each node as the solution read from it does, so that solution's form on any graph is `τt`'s.
    have hτ : (fun z => if z ∈ (levelForm true id t.usedGiven t.matchList).nodes.map (·.name) then
        (fun z => if z ∈ names t.matchList then τt (levelRep id t.usedGiven t.matchList z) else assignment γ env z) z
        else assignment γ env z) = τt := funext fun r => by
      split
      · rename_i hr
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
        obtain ⟨m, hm, -, rfl⟩ := mem_levelFacts.mp (by rw [levelForm] at hl; exact hl)
        have hrn := levelNodes_names (by rw [levelForm] at hr; exact hr)
        have hmn : m.unknown.name ∈ names t.matchList := List.mem_map_of_mem hm
        have := (hlt.1 _ ht).2 m.unknown.name (List.mem_append_right _ hmn)
        simp only [hmn, hr, hrn, ite_true] at this ⊢
        exact this.symm
      · exact (hτt r fun h => ‹¬_› (h2.mem_iff.mp h)).symm
    refine ⟨_, ht, fun x hx => ?_, fun g' ht' => ?_⟩
    rotate_left
    · have hsat' := ((level_ok (g := g') t.matchList true id t.usedGiven (assignment γ env) (assignment γ env) hdt hst
        (fun z hz => hz) fun _ _ => rfl).1 _ ht').1
      rw [hτ] at hsat'
      have := (level_ok (g := g') s.matchList true id s.usedGiven env env hds hss (fun z hz => hz) fun _ _ => rfl).2 τs
        ((Form.equiv_sat _ _ _ τs τt heq hp).mpr hsat') fun z hz => by rw [← hτs]; simp [hz]
      rwa [show (fun z => if z ∈ names s.matchList then τs (levelRep id s.usedGiven s.matchList z) else env z) = σ from
        funext fun z => by
          split
          · exact (hs.2 z (List.mem_append_right _ ‹_›)).symm
          · exact (evalMatches_frame hσ z ‹_›).symm] at this
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    rw [hs.2 _ (List.mem_append_right _ hx)]
    have hl := levelFacts_mem (rep := id) (outer := s.usedGiven) hm
    obtain ⟨-, hns, hts, -, -⟩ := Form.equiv_mk.mp (by simp only [Specification.form] at heq; rw [levelForm, levelForm] at heq; exact heq)
    have hrel : ∀ l' ∈ levelFacts id t.usedGiven t.matchList true ++ levelFacts id t.usedGiven t.matchList false,
        (levelRep id s.usedGiven s.matchList m.unknown.name, l'.name) ∈ lam ++ γ →
        ∃ y ∈ names t.matchList, τs (levelRep id s.usedGiven s.matchList m.unknown.name) =
          (fun z => if z ∈ names t.matchList then τt (levelRep id t.usedGiven t.matchList z) else assignment γ env z) y := by
      intro l' hl' hr
      have : ∃ b, l' ∈ levelFacts id t.usedGiven t.matchList b := by
        rcases List.mem_append.mp hl' with h | h
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      obtain ⟨b, hb⟩ := this
      obtain ⟨m', hm', -, rfl⟩ := mem_levelFacts.mp hb
      have hmn : m'.unknown.name ∈ names t.matchList := List.mem_map_of_mem hm'
      exact ⟨m'.unknown.name, hmn, by simp [hmn, hp _ hr]⟩
    simp only [sameUnder, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, labelRelated, related,
      List.contains_iff_mem] at hns hts
    cases hb : isLocalIn s.matchList (levelTarget s.usedGiven s.matchList m.unknown.name) <;> rw [hb] at hl
    · obtain ⟨l', hl', hr, -⟩ := hts.1 _ hl
      exact hrel l' (List.mem_append_right _ hl') hr
    · obtain ⟨l', hl', hr, -⟩ := hns.1 _ hl
      exact hrel l' (List.mem_append_left _ hl') hr
  · simp at hγ

/-! ## Reflexivity -/

theorem inj_of_nodup_map {α β : Type} {f : α → β} : ∀ {U : List α}, (U.map f).Nodup →
    ∀ {a b : α}, a ∈ U → b ∈ U → f a = f b → a = b
  | x :: U, h, a, b, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · exact absurd (he ▸ List.mem_map_of_mem hb) h.1
    · exact absurd (he.symm ▸ List.mem_map_of_mem ‹a ∈ U›) h.1
    · exact inj_of_nodup_map h.2 ha hb he

/-- Without duplicates, a list drawn from `U` names each thing once when `U`
does. -/
theorem nodup_map_eraseDups {α β : Type} [BEq α] [LawfulBEq α] {f : α → β} {U : List α} (hU : (U.map f).Nodup) :
    ∀ (n : Nat) (L : List α), L.length ≤ n → (∀ a ∈ L, a ∈ U) → (L.eraseDups.map f).Nodup
  | _, [], _, _ => by simp
  | n + 1, a :: as, hn, hL => by
    rw [List.eraseDups_cons, List.map_cons, List.nodup_cons]
    have hsub : ∀ b ∈ as.filter (fun b => !b == a), b ∈ U := fun b hb => hL b (.tail _ (List.mem_filter.mp hb).1)
    refine ⟨fun h => ?_, nodup_map_eraseDups hU n _
      (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hn)) hsub⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp h
    have hb' := List.mem_eraseDups.mp hb
    have := inj_of_nodup_map hU (hsub b hb') (hL a (List.mem_cons_self ..)) he
    simp [this] at hb'

/-- A node is one of the level's unknowns: an unknown merged into another
has its type. -/
theorem levelTarget_label (hdis : ∀ x ∈ names ms, x ∉ outer.map (·.name)) {m : Match} (hm : m ∈ ms)
    (ht : isLocalIn ms (levelTarget outer ms m.unknown.name) = true) :
    { m.unknown with name := levelTarget outer ms m.unknown.name } ∈ ms.map (·.unknown) := by
  revert ht
  unfold levelTarget mergeTarget
  dsimp only
  split
  · exact fun _ => List.mem_map_of_mem hm
  · rename_i l hl
    have hl := List.mem_filter.mp (List.mem_of_mem_head? hl)
    split
    · rename_i h
      cases ho : (outer.filter fun o => (closure (equalities ms) m.unknown.name).contains o.name).head? with
      | some o =>
        simp only [Option.map_some, Option.getD_some]
        intro hx
        exact absurd (List.mem_map_of_mem (List.mem_filter.mp (List.mem_of_mem_head? ho)).1)
          (hdis _ (isLocalIn_iff.mp hx))
      | none =>
        simp only [Option.map_none, Option.getD_none]
        intro _
        have hty : m.unknown.type = l.type := by
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
          exact h.1 _ (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map_of_mem hm,
            List.contains_iff_mem.mpr (mem_closure_self _ _)⟩))
        show Label.mk l.name m.unknown.type ∈ _
        rw [hty]; exact hl.1
    · exact fun _ => List.mem_map_of_mem hm


/-- Every label the form names is in `N`, and each condition's nodes are new
to `N` and named once. -/
def Form.Closed : List Name → Form → Prop
  | N, .mk _ ns ts es cs => (∀ l ∈ ns ++ ts, l.name ∈ N) ∧ (∀ e ∈ es, e.1 ∈ N ∧ e.2.labelRight ∈ N) ∧
      ∀ c ∈ cs.attach, (c.1.nodes.map (·.name)).Nodup ∧ (∀ l ∈ c.1.nodes, l.name ∉ N) ∧
        c.1.Closed (c.1.nodes.map (·.name) ++ N)
termination_by _ F => sizeOf F
decreasing_by have := List.sizeOf_lt_of_mem c.2; simp; omega

theorem Form.closed_mk {N : List Name} {e : Bool} {ns ts : List Label} {es : List Edge} {cs : List Form} :
    (Form.mk e ns ts es cs).Closed N ↔ (∀ l ∈ ns ++ ts, l.name ∈ N) ∧ (∀ e ∈ es, e.1 ∈ N ∧ e.2.labelRight ∈ N) ∧
      ∀ c ∈ cs, (c.nodes.map (·.name)).Nodup ∧ (∀ l ∈ c.nodes, l.name ∉ N) ∧ c.Closed (c.nodes.map (·.name) ++ N) := by
  rw [Form.Closed]; simp only [List.mem_attach, true_implies, Subtype.forall]

/-- **A closed form is one form with itself**, each label for itself. -/
theorem Form.equiv_refl : ∀ (F : Form) (N : List Name), F.Closed N → F.equiv (N.map fun z => (z, z)) F = true
  | .mk e ns ts es cs, N, h => by
    obtain ⟨hl, he, hc⟩ := Form.closed_mk.mp h
    have hrel : ∀ z ∈ N, related (N.map fun z => (z, z)) z z = true := fun z hz => by
      simp [related]; exact hz
    have hlab : ∀ l ∈ ns ++ ts, labelRelated (N.map fun z => (z, z)) l l = true := fun l h' => by
      simp [labelRelated, hrel _ (hl l h')]
    have hself : ∀ {α : Type} (r : α → α → Bool) (xs : List α), (∀ x ∈ xs, r x x = true) → sameUnder r xs xs = true :=
      fun r xs h => by simp only [sameUnder, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]; exact
        ⟨fun x hx => ⟨x, hx, h x hx⟩, fun x hx => ⟨x, hx, h x hx⟩⟩
    refine Form.equiv_mk.mpr ⟨rfl, hself _ _ fun l h' => hlab l (List.mem_append_left _ h'),
      hself _ _ fun l h' => hlab l (List.mem_append_right _ h'),
      hself _ _ fun ed h' => by simp [edgeRelated, hrel _ (he ed h').1, hrel _ (he ed h').2], hself _ _ fun c h' => ?_⟩
    obtain ⟨hnd, hnew, hcl⟩ := hc c h'
    refine List.any_eq_true.mpr ⟨c.nodes.map fun l => (l.name, l.name), self_mem_bijections _, ?_⟩
    have hfr : fresh (c.nodes.map fun l => (l.name, l.name)) (N.map fun z => (z, z)) = true :=
      fresh_iff.mpr ⟨by simpa [List.map_map, Function.comp_def] using hnd,
        by simpa [List.map_map, Function.comp_def] using hnd, by
        simp only [List.mem_map]
        rintro _ ⟨l, hl', rfl⟩ _ ⟨z, hz, rfl⟩
        exact ⟨fun h => hnew l hl' (by simp only at h; subst h; exact hz),
          fun h => hnew l hl' (by simp only at h; subst h; exact hz)⟩⟩
    have := Form.equiv_refl c _ hcl
    rw [List.map_append, List.map_map] at this
    simp only [hfr, Bool.true_and]
    exact this
termination_by F => sizeOf F
decreasing_by have := List.sizeOf_lt_of_mem h'; simp; omega

/-- A level names each of its nodes once. -/
theorem levelNodes_nodup (hd : Distinct (outer.map (·.name)) ms) : ((levelFacts rep outer ms true).map (·.name)).Nodup := by
  have hn := (names_sublist ms).nodup hd.1
  refine nodup_map_eraseDups (U := ms.map (·.unknown)) (by simpa [List.map_map, Function.comp_def, names] using hn) _ _ (Nat.le_refl _)
    fun a ha => ?_
  obtain ⟨m, hm, hb, rfl⟩ := mem_levelFacts.mp (List.mem_eraseDups.mpr ha)
  have hx := isLocalIn_iff.mpr (List.mem_map_of_mem hm : m.unknown.name ∈ names ms)
  simp only [levelRep, hx, hb, ite_true]
  exact levelTarget_label (fun x hx => hd.2 x ((names_sublist ms).subset hx)) hm hb

/-- **A level's form is closed** over its nodes and the labels its outer
labels stand for. -/
theorem levelForm_closed : ∀ (ms : List Match) (e : Bool) (rep : Name → Name) (outer : List Label) (R : List Name),
    Distinct (outer.map (·.name)) ms → ScopedMatches (outer.map (·.name)) ms →
    (∀ z ∈ outer.map (·.name), rep z ∈ R) → (∀ z ∈ R, z ∈ outer.map (·.name)) →
    (levelForm e rep outer ms).Closed ((levelFacts rep outer ms true).map (·.name) ++ R)
  | ms, e, rep, outer, R, hd, hsc, hrep, hR => by
    have hK := levelRep_mem rfl hd hrep
    rw [levelForm]
    refine Form.closed_mk.mpr ⟨fun l hl => ?_, fun ed hed => ?_, fun c hc => ?_⟩
    · have : ∃ b, l ∈ levelFacts rep outer ms b := by
        rcases List.mem_append.mp hl with h | h
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      obtain ⟨b, hb⟩ := this
      obtain ⟨m, hm, -, rfl⟩ := mem_levelFacts.mp hb
      exact hK _ (List.mem_append_right _ (List.mem_map_of_mem hm))
    · obtain ⟨-, m, hm, pc, hc, rfl⟩ := mem_levelEdges.mp hed
      exact ⟨hK _ (List.mem_append_right _ (List.mem_map_of_mem hm)), hK _ (path_scope hsc hm hc)⟩
    · obtain ⟨m, hm, e', ms', hc', rfl⟩ := mem_condForms.mp hc
      obtain ⟨hS', hd', hsc', hrep'⟩ := cond_level rfl hd hsc hrep hm hc'
      rw [show ∀ r o, (levelForm e' r o ms').nodes = levelFacts r o ms' true from fun _ _ => by rw [levelForm]; rfl]
      refine ⟨levelNodes_nodup (hS' ▸ hd'), fun l hl hN => hd'.2 _
          ((names_sublist ms').subset (levelNodes_names (List.mem_map_of_mem hl))) ?_,
        levelForm_closed ms' e' _ _ _ (hS' ▸ hd') (hS' ▸ hsc') (hS' ▸ hrep') fun z hz => hS' ▸ ?_⟩
      · rcases List.mem_append.mp hN with h | h
        · exact List.mem_append_right _ (levelNodes_names h)
        · exact List.mem_append_left _ (hR _ h)
      · rcases List.mem_append.mp hz with h | h
        · exact List.mem_append_right _ (levelNodes_names h)
        · exact List.mem_append_left _ (hR _ h)
termination_by ms => sizeOf ms
decreasing_by exact sizeOf_cond_lt hm hc'

/-- **Every canonical specification corresponds to itself**, each given to
itself. -/
theorem correspondences_refl {s : Specification} (hc : s.canonical = true) :
    s.usedGiven.map (fun l => (l.name, l.name)) ∈ s.correspondences s := by
  obtain ⟨hgn, hd, hsc⟩ := canonical_spec hc
  have hnodes : s.form.nodes = levelFacts id s.usedGiven s.matchList true := by
    simp only [Specification.form]; rw [levelForm]; rfl
  simp only [Specification.correspondences, hc, Bool.and_self, ite_true]
  refine List.mem_filter.mpr ⟨self_mem_bijections _, ?_⟩
  have hγ : (s.usedGiven.map fun l => (l.name, l.name)).map (·.2) =
      (s.usedGiven.map fun l => (l.name, l.name)).map (·.1) := by simp
  simp only [hγ, alignWith_self, Bool.and_eq_true]
  refine ⟨⟨List.isPerm_iff.2 (by simp [List.map_map, Function.comp_def]), fresh_iff.mpr ⟨?_, ?_, ?_⟩⟩, ?_⟩
  all_goals try (simpa [List.map_map, Function.comp_def, hnodes] using levelNodes_nodup (rep := id) hd)
  · simp only [List.mem_map]
    rintro _ ⟨l, hl, rfl⟩ _ ⟨x, hx, rfl⟩
    have hn := hd.2 l.name ((names_sublist _).subset (levelNodes_names (List.mem_map_of_mem (hnodes ▸ hl))))
    have hx := List.mem_map_of_mem (f := (·.name)) hx
    exact ⟨fun h => hn (by simp only at h; rw [h]; exact hx), fun h => hn (by simp only at h; rw [h]; exact hx)⟩
  · have := Form.equiv_refl _ _ (levelForm_closed s.matchList true id s.usedGiven _ hd hsc (fun z hz => hz) fun z hz => hz)
    rw [List.map_append, List.map_map, List.map_map] at this
    rw [hnodes]; exact this

end JinagaSpec
