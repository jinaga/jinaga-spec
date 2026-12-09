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
  theorem ChainMatches.free {polar : Bool} {ts : List Name} : ∀ {ms : List Match}, ChainMatches polar ts ms → ∀ {inner : List Name},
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
  theorem ChainTail.free {polar : Bool} {h : Name} : ∀ {cs : List Condition}, ChainTail polar h cs → ∀ {inner : List Name}, h ∈ inner →
      ∀ l ∈ freeInConditions inner cs, False
    | _, .nil, _, _, l, hl => by simp [freeInConditions] at hl
    | _, .existential hm, inner, hh, l, hl => by
      simp only [freeInConditions, List.append_nil] at hl
      exact hm.freeIn hh l hl
    | _, .pair _ hm hm', inner, hh, l, hl => by
      simp only [freeInConditions, List.append_nil, List.mem_append] at hl
      exact hl.elim (hm.freeIn hh l) (hm'.freeIn hh l)

  /-- An existential condition's level, a chain from `h`, names nothing from
  outside `inner`, which holds `h`. -/
  theorem ChainMatches.freeIn {polar : Bool} {h : Name} {ms : List Match} (hm : ChainMatches polar [h] ms)
      {inner : List Name} (hh : h ∈ inner) : ∀ l ∈ freeInMatches (inner ++ ms.map (·.unknown.name)) ms, False := fun l hl => by
    obtain ⟨h1, h2⟩ := hm.free (fun m hm => List.mem_append_right _ (List.mem_map_of_mem (f := (·.unknown.name)) hm)) l hl
    exact h2 (List.mem_append_left _ (List.mem_singleton.1 h1 ▸ hh))
end

/-- **Clause 2 follows from clauses 1 and 3**: an existential condition whose
level is a chain from its host names, from outside itself, only its host. -/
theorem chain_freeLabels {polar : Bool} {h : Name} {e : Bool} {ms : List Match} (hm : ChainMatches polar [h] ms) :
    ∀ l ∈ (Condition.existential e ms).freeLabels, l = h := fun l hl =>
  List.mem_singleton.1 (hm.free (fun _ hm => List.mem_map_of_mem (f := (·.unknown.name)) hm) l hl).1

/-! ## The check decides the predicate -/

theorem ChainTail.paths {polar : Bool} {h : Name} {cs : List Condition} (ht : ChainTail polar h cs) :
    pathsOf cs = [] ∧ oneExistential polar cs = true := by
  cases ht with
  | nil => cases polar <;> simp [pathsOf, oneExistential, existentialCount, polarCount]
  | @existential _ e _ _ _ => cases polar <;> cases e <;> simp [pathsOf, oneExistential, existentialCount, polarCount, Condition.isPath]
  | @pair _ e _ _ _ _ hp _ _ => subst hp; cases e <;> simp [pathsOf, oneExistential, polarCount, Condition.isPath]

mutual
  theorem matchesErrors_nil_iff (polar : Bool) (ts : List Name) :
      ∀ ms, matchesErrors polar ts ms = [] ↔ ChainMatches polar ts ms
    | [] => by simp [matchesErrors, ChainMatches.nil]
    | .mk u cs :: rest => by
      rw [matchesErrors]
      simp only [List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Bool.not_eq_true,
        Bool.not_eq_false, matchesErrors_nil_iff polar [u.name] rest]
      match cs with
      | [] | .existential .. :: _ => simp [joinsFirst]; rintro (_ | _)
      | .path pc :: tl =>
        have e1 : oneExistential polar (.path pc :: tl) = oneExistential polar tl := by
          cases polar <;> rfl
        simp only [joinsFirst, Bool.and_eq_true, List.contains_iff_mem, List.isEmpty_iff, e1, conditionsErrors]
        constructor
        · rintro ⟨⟨⟨⟨hpc, hp⟩, hc⟩, he⟩, hr⟩
          exact .cons hpc ((tail_iff polar u.name tl hp hc).1 he) hr
        · rintro (_ | ⟨hpc, ht, hr⟩)
          exact ⟨⟨⟨⟨hpc, ht.paths.1⟩, ht.paths.2⟩, (tail_iff polar u.name tl ht.paths.1 ht.paths.2).2 ht⟩, hr⟩

  /-- One existential condition written on `h` is checked exactly when its
  level has a match and is a chain from `h`. -/
  theorem existential_iff (polar : Bool) (h : Name) (e : Bool) (ms : List Match) :
      (if (!ms.isEmpty && (Condition.existential e ms).freeLabels.all (· == h)) = true then []
        else [⟨.namesOnlyHost, h, (Condition.existential e ms).freeLabels.filter (· != h)⟩]) ++
        matchesErrors polar [h] ms = [] ↔ ∃ n ns, ms = n :: ns ∧ ChainMatches polar [h] (n :: ns) := by
    simp only [List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not, Bool.and_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, beq_iff_eq, matchesErrors_nil_iff polar [h] ms]
    constructor
    · rintro ⟨⟨hne, -⟩, hc⟩
      obtain ⟨n, ns, rfl⟩ := List.exists_cons_of_ne_nil hne
      exact ⟨n, ns, rfl, hc⟩
    · rintro ⟨n, ns, rfl, hc⟩
      exact ⟨⟨List.cons_ne_nil _ _, chain_freeLabels hc⟩, hc⟩

  /-- What follows a match's only path condition, clause 3 holding of it, is
  checked exactly when it is a chain tail. -/
  theorem tail_iff (polar : Bool) (h : Name) : ∀ cs, pathsOf cs = [] → oneExistential polar cs = true →
      (conditionsErrors polar h cs = [] ↔ ChainTail polar h cs)
    | [], _, _ => by simp [conditionsErrors, ChainTail.nil]
    | .path _ :: _, hp, _ => by simp [pathsOf] at hp
    | .existential _ _ :: .path _ :: _, hp, _ => by simp [pathsOf] at hp
    | .existential _ _ :: .existential _ _ :: .path _ :: _, hp, _ => by simp [pathsOf] at hp
    | .existential e _ :: .existential e' _ :: .existential e'' _ :: _, _, hc => by
      cases polar <;> cases e <;> cases e' <;> cases e'' <;>
        simp [oneExistential, existentialCount, polarCount, Condition.isPath] at hc <;> omega
    | [.existential e ms], _, _ => by
      rw [conditionsErrors, conditionsErrors, List.append_nil, existential_iff]
      constructor
      · rintro ⟨n, ns, rfl, hc⟩; exact .existential hc
      · rintro (_ | hc); exact ⟨_, _, rfl, hc⟩
    | [.existential e ms, .existential e' ms'], _, hc => by
      rw [conditionsErrors, conditionsErrors, conditionsErrors, List.append_nil, List.append_eq_nil_iff,
        existential_iff, existential_iff]
      constructor
      · rintro ⟨⟨n, ns, rfl, hm⟩, ⟨n', ns', rfl, hm'⟩⟩
        cases polar <;> cases e <;> cases e' <;>
          simp [oneExistential, existentialCount, polarCount, Condition.isPath] at hc
        · exact .pair rfl hm hm'
        · exact .pair (e := true) rfl hm hm'
      · rintro (_ | _ | ⟨_, hm, hm'⟩); exact ⟨⟨_, _, rfl, hm⟩, ⟨_, _, rfl, hm'⟩⟩
end

theorem projectionErrors_nil_iff (polar : Bool) (gs : List Name) :
    ∀ (p : Projection) (enc : List Name), projectionErrors polar gs enc p = [] ↔ ChainProjection polar gs enc p
  | p, enc => by
    rw [projectionErrors]
    simp only [List.flatMap_eq_nil_iff, List.mem_attach, true_implies, Subtype.forall, List.append_eq_nil_iff,
      matchesErrors_nil_iff]
    constructor
    · intro h
      exact .mk (fun c hc => (h c hc).1) (fun c hc => (projectionErrors_nil_iff polar gs c.2 _).1 (h c hc).2)
    · intro hw c hc
      let .mk h1 h2 := hw
      exact ⟨h1 c hc, (projectionErrors_nil_iff polar gs c.2 _).2 (h2 c hc)⟩
termination_by p => sizeOf p
decreasing_by all_goals exact Projection.sizeOf_children ‹_ ∈ _›

theorem chainErrorsBy_nil_iff (polar : Bool) (s : Specification) : chainErrorsBy polar s = [] ↔ s.ChainBy polar := by
  simp only [chainErrorsBy, Specification.ChainBy, List.append_eq_nil_iff, matchesErrors_nil_iff,
    projectionErrors_nil_iff]

/-- **The located refusals are none exactly when the specification is a chain.** -/
theorem chainErrors_nil_iff (s : Specification) : chainErrors s = [] ↔ s.Chain := chainErrorsBy_nil_iff false s

theorem isChain_iff (s : Specification) : isChain s = true ↔ s.Chain := by
  rw [isChain, List.isEmpty_iff, chainErrors_nil_iff]

/-- **The located refusals of the second tier are none exactly when the
specification is a polar chain.** -/
theorem polarChainErrors_nil_iff (s : Specification) : polarChainErrors s = [] ↔ s.PolarChain :=
  chainErrorsBy_nil_iff true s

theorem isPolarChain_iff (s : Specification) : isPolarChain s = true ↔ s.PolarChain := by
  rw [isPolarChain, List.isEmpty_iff, polarChainErrors_nil_iff]

/-! ## The first tier is in the second -/

mutual
  theorem ChainMatches.polar {ts : List Name} : ∀ {ms : List Match}, ChainMatches false ts ms → ChainMatches true ts ms
    | _, .nil => .nil
    | _, .cons hpc ht hr => .cons hpc ht.polar hr.polar

  theorem ChainTail.polar {h : Name} : ∀ {cs : List Condition}, ChainTail false h cs → ChainTail true h cs
    | _, .nil => .nil
    | _, .existential hm => .existential hm.polar
end

theorem ChainProjection.polar {gs : List Name} : ∀ {enc : List Name} {p : Projection},
    ChainProjection false gs enc p → ChainProjection true gs enc p
  | _, _, .mk h1 h2 => .mk (fun c hc => (h1 c hc).polar) (fun c hc => (h2 c hc).polar)

/-- **A chain is a polar chain**: the first tier is in the second. -/
theorem Specification.Chain.polar {s : Specification} (h : s.Chain) : s.PolarChain := ⟨h.1.polar, h.2.polar⟩

end JinagaSpec
