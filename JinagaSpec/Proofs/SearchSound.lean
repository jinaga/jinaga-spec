import JinagaSpec.Proofs.SearchEmbed

/-!
# SearchSound (jinaga-spec#116, S4)

What the search finds, it finds in the definition (`flatSearch_found`). See
`Proofs/Membership.lean` for the whole proof.
-/
namespace JinagaSpec

/-! ## Soundness -/

theorem embedNodes_sound {α : Type} {sites : List Match} {ruleEdges feedEdges : List Edge}
    {k : List (Name × Name) → Option α} {v : α} :
    ∀ {xs : List Label} {φ : List (Name × Name)}, embedNodes sites ruleEdges feedEdges k xs φ = some v →
      ∃ φ', k φ' = some v
  | [], φ, h => by rw [embedNodes] at h; exact ⟨φ, h⟩
  | x :: xs, φ, h => by
    rw [embedNodes] at h
    obtain ⟨m, -, hm⟩ := List.exists_of_findSome?_eq_some h
    exact embedNodes_sound hm

/-- A verdict of `found` names a writing that connects every feed, one of
whose feeds corresponds. -/
theorem flatCheck_found {n f : Specification} {γ lam : List (Name × Name)} {p : Plan}
    (h : flatCheck n f γ lam p = some .found) : ∃ f' ∈ writingFeedsOf n, γ ∈ f.correspondences f' := by
  unfold flatCheck at h
  split at h
  · cases h
  · rename_i W hW
    split at h
    · rename_i hg
      split at h
      · simp only [Bool.and_eq_true] at hg
        obtain ⟨f', hf', hcu⟩ := List.any_eq_true.1 ‹_›
        exact ⟨f', List.mem_flatMap.2 ⟨W, List.mem_filter.2 ⟨writeSpec_mem hW hg.1.1, hg.1.2⟩, hf'⟩,
          correspondences_of_correspondsUnder hcu⟩
      · cases h
    · cases h

theorem flatSearch_found {n f : Specification} {γ : List (Name × Name)} (h : flatSearch n f γ = some .found) :
    ∃ f' ∈ writingFeedsOf n, γ ∈ f.correspondences f' :=
  let ⟨_, hφ⟩ := embedNodes_sound h
  let ⟨_, _, hc⟩ := Option.bind_eq_some_iff.1 hφ
  flatCheck_found hc

/-! ## Forms of flat feeds -/

theorem isFlat_path {o : Name} {pc : PathCondition} (h : (Condition.path pc).isFlat o = true) : pc.hasRoles = true := h

theorem isFlat_existential {o : Name} {e : Bool} {ns : List Match} (h : (Condition.existential e ns).isFlat o = true) :
    e = false ∧ ∃ t, ns = [t] ∧ ∀ d ∈ t.conditions, ∃ pc, d = .path pc ∧ pc.hasRoles = true ∧ pc.labelRight = o := by
  match e, ns, h with
  | false, [.mk u cs], h =>
    refine ⟨rfl, _, rfl, fun d hd => ?_⟩
    simp only [Condition.isFlat, List.all_eq_true] at h
    have := h d hd
    cases d with
    | path pc => simp only [Bool.and_eq_true, beq_iff_eq] at this; exact ⟨pc, rfl, this⟩
    | existential _ _ => simp at this

theorem equalities_nil {ms : List Match} (h : ∀ m ∈ ms, ∀ pc, Condition.path pc ∈ m.conditions → pc.hasRoles = true) :
    equalities ms = [] := by
  simp only [equalities, List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff]
  intro m hm c hc
  cases c with
  | path pc =>
    have := h m hm pc hc
    simp only [PathCondition.hasRoles, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff] at this
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false, Bool.and_eq_true, not_and, Bool.not_eq_true]
    rcases this with h' | h' <;> simp [h']
  | existential _ _ => rfl

/-- The level of a negative condition of a flat match has the same form
inside any labels. -/
theorem levelForm_flat_outer {o : Name} {e : Bool} {ns : List Match} {outer outer' : List Label}
    (h : (Condition.existential e ns).isFlat o = true) :
    levelForm e id outer ns = levelForm e id outer' ns := by
  obtain ⟨-, t, rfl, ht⟩ := isFlat_existential h
  refine levelForm_outer (equalities_nil fun m hm pc hpc => ?_) fun m hm c hc => ?_
  · rw [List.mem_singleton.1 hm] at hpc
    obtain ⟨pc', he, hr, -⟩ := ht _ hpc; cases he; exact hr
  · rw [List.mem_singleton.1 hm] at hc
    obtain ⟨pc', rfl, -⟩ := ht c hc; rfl

/-- **Two flat feeds whose matches cover each other have one form**, up to
the negative conditions of the second the first lacks, when the form `F`
accounts for each. -/
theorem equiv_of_cover {G : List Label} {Q Q' : List Match} {π : List (Name × Name)} {F : Form}
    (hQ : ∀ q ∈ Q, ∀ c ∈ q.conditions, c.isFlat q.unknown.name = true)
    (hQ' : ∀ q ∈ Q', ∀ c ∈ q.conditions, c.isFlat q.unknown.name = true)
    (h1 : ∀ q ∈ Q, ∃ q' ∈ Q', q'.unknown = q.unknown ∧ ∀ c ∈ q.conditions, c ∈ q'.conditions)
    (h2 : ∀ q' ∈ Q', ∃ q ∈ Q, q.unknown = q'.unknown ∧ ∀ c ∈ q'.conditions, c ∈ q.conditions ∨
      ∃ t, c = .existential false [t] ∧ F.conds.any (fun d => (bijections d.nodes (levelForm false id [] [t]).nodes).any
        fun lam => fresh lam π && d.equiv (lam ++ π) (levelForm false id [] [t])) = true)
    (h : F.equiv π (levelForm true id G Q) = true) : F.equiv π (levelForm true id G Q') = true := by
  have hr : ∀ (Q : List Match), (∀ q ∈ Q, ∀ c ∈ q.conditions, c.isFlat q.unknown.name = true) →
      ∀ m ∈ Q, ∀ pc, Condition.path pc ∈ m.conditions → pc.hasRoles = true :=
    fun Q hQ m hm pc hpc => isFlat_path (hQ m hm _ hpc)
  obtain ⟨hn, ht, he, hc⟩ := levelForm_noEq (e := true) (outer := G) (equalities_nil (hr Q hQ)) (hr Q hQ)
  obtain ⟨hn', ht', he', hc'⟩ := levelForm_noEq (e := true) (outer := G) (equalities_nil (hr Q' hQ')) (hr Q' hQ')
  have hmk : ∀ ms : List Match, levelForm true id G ms = .mk true (levelForm true id G ms).nodes
      (levelForm true id G ms).typed (levelForm true id G ms).edges (levelForm true id G ms).conds := fun ms => by
    rw [levelForm]; rfl
  rw [hmk Q] at h
  rw [hmk Q']
  -- Each condition of a feed's form is that of a negative condition of one of its matches.
  have hcond : ∀ {Q : List Match}, (∀ q ∈ Q, ∀ c ∈ q.conditions, c.isFlat q.unknown.name = true) →
      ∀ q ∈ Q, ∀ e ns, Condition.existential e ns ∈ q.conditions → ∀ outer, levelForm e id outer ns = levelForm e id [] ns :=
    fun hQ q hq e ns hc outer => levelForm_flat_outer (hQ q hq _ hc)
  refine Form.equiv_of_parts h (fun l => ?_) (fun x => by rw [ht, ht']) (fun x => ?_) (fun c hcm => ?_) (fun c hcm => ?_)
  · rw [hn, hn']
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨q', hq', hu, -⟩ := h1 q hq
      exact ⟨q', hq', hu.symm⟩
    · rintro ⟨q', hq', rfl⟩
      obtain ⟨q, hq, hu, -⟩ := h2 q' hq'
      exact ⟨q, hq, hu.symm⟩
  · rw [he, he']
    constructor
    · rintro ⟨q, hq, pc, hpc, rfl⟩
      obtain ⟨q', hq', hu, hcs⟩ := h1 q hq
      exact ⟨q', hq', pc, hcs _ hpc, by rw [hu]⟩
    · rintro ⟨q', hq', pc, hpc, rfl⟩
      obtain ⟨q, hq, hu, hcs⟩ := h2 q' hq'
      rcases hcs _ hpc with hpc | ⟨t, ht, -⟩
      · exact ⟨q, hq, pc, hpc, by rw [hu]⟩
      · cases ht
  · obtain ⟨q, hq, e, ns, hens, rfl⟩ := (hc c).1 hcm
    obtain ⟨q', hq', -, hcs⟩ := h1 q hq
    refine (hc' _).2 ⟨q', hq', e, ns, hcs _ hens, ?_⟩
    exact (hcond hQ q hq e ns hens _).trans (hcond hQ' q' hq' e ns (hcs _ hens) _).symm
  · obtain ⟨q', hq', e, ns, hens, rfl⟩ := (hc' c).1 hcm
    obtain ⟨q, hq, -, hcs⟩ := h2 q' hq'
    rcases hcs _ hens with hens' | ⟨t, ht, hF⟩
    · refine .inl ((hc _).2 ⟨q, hq, e, ns, hens', ?_⟩)
      exact (hcond hQ' q' hq' e ns hens _).trans (hcond hQ q hq e ns hens' _).symm
    · cases ht
      refine .inr ?_
      rw [hcond hQ' q' hq' false [t] hens]
      exact hF

end JinagaSpec
