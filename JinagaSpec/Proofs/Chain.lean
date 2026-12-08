import JinagaSpec.Chain
import JinagaSpec.Proofs.CanonWriting

/-!
# Chain specifications (jinaga-spec#165, T1)

* `chainErrors_nil_iff`, `isChain_iff`: the located refusals are none
  exactly when the specification is a chain.
* `chain_freeLabels`: clause 2 follows from clauses 1 and 3. An existential
  condition of a chain names, from outside itself, only the match it is
  written on.
-/
namespace JinagaSpec

/-! ## Clause 2 follows -/

mutual
  /-- What a chain level names from outside the labels `inner` holding its
  own: one of its targets, none of `inner`. -/
  theorem ChainMatches.free {ts : List Name} : ∀ {ms : List Match}, ChainMatches ts ms → ∀ {inner : List Name},
      (∀ m ∈ ms, m.unknown.name ∈ inner) → ∀ l ∈ freeInMatches inner ms, l ∈ ts ∧ l ∉ inner
    | _, .nil, _, _, l, hl => by simp [freeInMatches] at hl
    | _, .cons (u := u) (pc := pc) hpc ht hr, inner, hin, l, hl => by
      have hu : u.name ∈ inner := hin _ (List.mem_cons_self ..)
      simp only [freeInMatches, freeInConditions, List.mem_append] at hl
      rcases hl with (hl | hl) | hl
      · split at hl
        · simp at hl
        · rename_i h; simp only [List.mem_singleton] at hl; subst hl; exact ⟨hpc, by simpa using h⟩
      · exact (ht.free hu l hl).elim
      · obtain ⟨h1, h2⟩ := hr.free (fun m hm => hin m (.tail _ hm)) l hl
        exact absurd (List.mem_singleton.1 h1 ▸ hu) h2

  /-- A chain tail names nothing from outside `inner`, which holds its host. -/
  theorem ChainTail.free {h : Name} : ∀ {cs : List Condition}, ChainTail h cs → ∀ {inner : List Name}, h ∈ inner →
      ∀ l ∈ freeInConditions inner cs, False
    | _, .nil, _, _, l, hl => by simp [freeInConditions] at hl
    | _, .existential hm, inner, hh, l, hl => by
      simp only [freeInConditions, List.append_nil] at hl
      obtain ⟨h1, h2⟩ := hm.free (fun m hm => List.mem_append_right _ (List.mem_map_of_mem (f := (·.unknown.name)) hm)) l hl
      exact h2 (List.mem_append_left _ (List.mem_singleton.1 h1 ▸ hh))
end

/-- **Clause 2 follows from clauses 1 and 3**: an existential condition whose
level is a chain from its host names, from outside itself, only its host. -/
theorem chain_freeLabels {h : Name} {e : Bool} {ms : List Match} (hm : ChainMatches [h] ms) :
    ∀ l ∈ (Condition.existential e ms).freeLabels, l = h := fun l hl =>
  List.mem_singleton.1 (hm.free (fun _ hm => List.mem_map_of_mem (f := (·.unknown.name)) hm) l hl).1

/-! ## The check decides the predicate -/

theorem ChainTail.paths {h : Name} {cs : List Condition} (ht : ChainTail h cs) :
    pathsOf cs = [] ∧ existentialCount cs ≤ 1 := by
  cases ht <;> simp [pathsOf, existentialCount, Condition.isPath]

mutual
  theorem matchesErrors_nil_iff (ts : List Name) : ∀ ms, matchesErrors ts ms = [] ↔ ChainMatches ts ms
    | [] => by simp [matchesErrors, ChainMatches.nil]
    | .mk u cs :: rest => by
      rw [matchesErrors]
      simp only [List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not,
        Bool.not_eq_true, Bool.not_eq_false, matchesErrors_nil_iff [u.name] rest]
      match cs with
      | [] | .existential .. :: _ => simp [joinsFirst]; rintro (_ | _)
      | .path pc :: tl =>
        have e1 : existentialCount (.path pc :: tl) = existentialCount tl := by
          simp [existentialCount, Condition.isPath]
        simp only [joinsFirst, Bool.and_eq_true, List.contains_iff_mem, List.isEmpty_iff, e1, conditionsErrors]
        constructor
        · rintro ⟨⟨⟨⟨hpc, hp⟩, hc⟩, he⟩, hr⟩
          exact .cons hpc ((tail_iff u.name tl hp hc).1 he) hr
        · rintro (_ | ⟨hpc, ht, hr⟩)
          exact ⟨⟨⟨⟨hpc, ht.paths.1⟩, ht.paths.2⟩, (tail_iff u.name tl ht.paths.1 ht.paths.2).2 ht⟩, hr⟩

  /-- What follows a match's only path condition, with at most one
  existential condition, is checked exactly when it is a chain tail. -/
  theorem tail_iff (h : Name) : ∀ cs, pathsOf cs = [] → existentialCount cs ≤ 1 →
      (conditionsErrors h cs = [] ↔ ChainTail h cs)
    | [], _, _ => by simp [conditionsErrors, ChainTail.nil]
    | .path _ :: _, hp, _ => by simp [pathsOf] at hp
    | .existential _ _ :: .path _ :: _, hp, _ => by simp [pathsOf] at hp
    | .existential _ _ :: .existential _ _ :: _, _, hc => by
      simp [existentialCount, Condition.isPath] at hc
    | [.existential e ms], _, _ => by
      have hm := matchesErrors_nil_iff [h] ms
      simp only [conditionsErrors, List.append_nil, List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq,
        imp_false, Decidable.not_not, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true, beq_iff_eq, hm]
      constructor
      · rintro ⟨⟨hne, -⟩, hc⟩
        obtain ⟨n, ns, rfl⟩ := List.exists_cons_of_ne_nil hne
        exact .existential hc
      · rintro (_ | hc)
        exact ⟨⟨List.cons_ne_nil _ _, chain_freeLabels hc⟩, hc⟩
end

theorem projectionErrors_nil_iff (gs : List Name) :
    ∀ (p : Projection) (enc : List Name), projectionErrors gs enc p = [] ↔ ChainProjection gs enc p
  | p, enc => by
    rw [projectionErrors]
    simp only [List.flatMap_eq_nil_iff, List.mem_attach, true_implies, Subtype.forall, List.append_eq_nil_iff,
      matchesErrors_nil_iff]
    constructor
    · intro h
      exact .mk (fun c hc => (h c hc).1) (fun c hc => (projectionErrors_nil_iff gs c.2 _).1 (h c hc).2)
    · intro hw c hc
      let .mk h1 h2 := hw
      exact ⟨h1 c hc, (projectionErrors_nil_iff gs c.2 _).2 (h2 c hc)⟩
termination_by p => sizeOf p
decreasing_by all_goals exact Projection.sizeOf_children ‹_ ∈ _›

/-- **The located refusals are none exactly when the specification is a chain.** -/
theorem chainErrors_nil_iff (s : Specification) : chainErrors s = [] ↔ s.Chain := by
  simp only [chainErrors, Specification.Chain, List.append_eq_nil_iff, matchesErrors_nil_iff,
    projectionErrors_nil_iff]

theorem isChain_iff (s : Specification) : isChain s = true ↔ s.Chain := by
  rw [isChain, List.isEmpty_iff, chainErrors_nil_iff]

end JinagaSpec
