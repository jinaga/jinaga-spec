import JinagaSpec.ContextChain
import JinagaSpec.Proofs.Chain

/-!
# Context chains (jinaga-spec#165, T4)

* `contextChainErrors_nil_iff`, `isContextChain_iff`: the located refusals are
  none exactly when the specification is a context chain.
* `ctx_freeLabels`: clause 2 follows from clauses 1 and 3. An existential
  condition of a context chain names, from outside itself, only the match it
  is written on and the context of its level.
* `Specification.Chain.contextChain`: a chain is a context chain (and sorted
  already, `Specification.Chain.sortPaths`, `Proofs/ContextChainFeeds.lean`).
-/
namespace JinagaSpec

theorem mem_pathsOf {pc : PathCondition} {cs : List Condition} : pc ∈ pathsOf cs ↔ .path pc ∈ cs := by
  simp only [pathsOf, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, e⟩
    cases c <;> simp_all
  · exact fun h => ⟨_, h, rfl⟩

/-! ## Clause 2 follows -/

mutual
  /-- What a context-chain level names from outside the labels `inner` holding
  its own: one of its targets, its extra joins or its context, none of `inner`. -/
  theorem CtxMatches.free {ctx extra ts : List Name} : ∀ {ms : List Match}, CtxMatches ctx extra ts ms →
      ∀ {inner : List Name}, (∀ m ∈ ms, m.unknown.name ∈ inner) →
      ∀ l ∈ freeInMatches inner ms, (l ∈ ts ∨ l ∈ extra ∨ l ∈ ctx) ∧ l ∉ inner
    | _, .nil, _, _, l, hl => by simp [freeInMatches] at hl
    | _, .cons (u := u) _ hall _ ht hr, inner, hin, l, hl => by
      have hu : u.name ∈ inner := hin _ (List.mem_cons_self ..)
      simp only [freeInMatches, List.mem_append] at hl
      rcases hl with hl | hl
      · rcases mem_freeInConditions.1 hl with ⟨pc, hpc, rfl, hni⟩ | ⟨e, ns, hc, hl⟩
        · exact ⟨(hall pc (mem_pathsOf.2 hpc)).imp_right .inl, hni⟩
        · obtain ⟨h1, h2⟩ := ht.free (List.mem_filter.2 ⟨hc, rfl⟩) hu l hl
          exact ⟨.inr (.inr h1), h2⟩
      · obtain ⟨h1, h2⟩ := hr.free (fun m hm => hin m (.tail _ hm)) l hl
        rcases h1 with h1 | h1 | h1
        · exact absurd (List.mem_singleton.1 h1 ▸ hu) h2
        · simp at h1
        · exact ⟨.inr (.inr h1), h2⟩

  /-- An existential condition of a context-chain tail names, from outside
  `inner`, which holds its host, only its context. -/
  theorem CtxTail.free {ctx : List Name} {h : Name} : ∀ {cs : List Condition}, CtxTail ctx h cs →
      ∀ {e : Bool} {ns : List Match}, .existential e ns ∈ cs → ∀ {inner : List Name}, h ∈ inner →
      ∀ l ∈ freeInMatches (inner ++ names ns) ns, l ∈ ctx ∧ l ∉ inner
    | _, .nil, _, _, hc, _, _, _, _ => by simp at hc
    | _, .existential hm, _, _, hc, inner, hh, l, hl => by
      obtain ⟨-, rfl⟩ := Condition.existential.inj (List.mem_singleton.1 hc)
      obtain ⟨h1, h2⟩ := hm.free (fun m hm => List.mem_append_right _ (List.mem_map_of_mem (f := (·.unknown.name)) hm)) l hl
      have hne : l ≠ h := fun e => h2 (List.mem_append_left _ (e ▸ hh))
      have hni : l ∉ inner := fun hi => h2 (List.mem_append_left _ hi)
      simp only [List.mem_append, List.mem_singleton, hne, or_false, or_self] at h1
      exact ⟨by simpa using h1, hni⟩
end

/-- **Clause 2 follows from clauses 1 and 3**: an existential condition on
`h` whose level is a context chain from `h` names, from outside itself, only
`h` and the context `ctx` of the level holding `h`. -/
theorem ctx_freeLabels {ctx : List Name} {h : Name} {e : Bool} {ms : List Match}
    (hm : CtxMatches (ctx ++ [h]) (ctx ++ [h]) [h] ms) :
    ∀ l ∈ (Condition.existential e ms).freeLabels, l ∈ ctx ++ [h] := fun l hl => by
  obtain ⟨h1, -⟩ := hm.free (fun _ hm => List.mem_map_of_mem (f := (·.unknown.name)) hm) l hl
  rcases h1 with h1 | h1 | h1
  · exact List.mem_append_right _ h1
  · exact h1
  · exact h1

/-! ## The check decides the predicate -/

theorem ctxConditionsErrors_paths (ctx : List Name) (h : Name) :
    ∀ cs : List Condition, existentialCount cs = 0 → ctxConditionsErrors ctx h cs = []
  | [], _ => by simp [ctxConditionsErrors]
  | .path _ :: cs, hc => by
    rw [ctxConditionsErrors]
    exact ctxConditionsErrors_paths ctx h cs (by simpa [existentialCount, Condition.isPath] using hc)
  | .existential .. :: _, hc => by simp [existentialCount, Condition.isPath] at hc

mutual
  theorem ctxMatchesErrors_nil_iff (ctx extra ts : List Name) :
      ∀ ms, ctxMatchesErrors ctx extra ts ms = [] ↔ CtxMatches ctx extra ts ms
    | [] => by simp [ctxMatchesErrors, CtxMatches.nil]
    | .mk u cs :: rest => by
      rw [ctxMatchesErrors]
      simp only [List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not,
        ctxMatchesErrors_nil_iff ctx [] [u.name] rest, joinsContext, Bool.and_eq_true, List.any_eq_true,
        List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨⟨⟨hany, hall⟩, hnd⟩, hc⟩, he⟩, hr⟩
        exact .cons hany hall hnd ((ctxTail_iff ctx u.name cs hc).1 he) hr
      · rintro (_ | ⟨hany, hall, hnd, ht, hr⟩)
        have hc : existentialCount cs ≤ 1 := by
          rw [existentialCount]
          generalize cs.filter (!·.isPath) = fl at ht
          cases ht <;> simp
        exact ⟨⟨⟨⟨⟨hany, hall⟩, hnd⟩, hc⟩, (ctxTail_iff ctx u.name cs hc).2 ht⟩, hr⟩

  /-- A match's existential conditions, at most one, are checked exactly when
  they are a context-chain tail. -/
  theorem ctxTail_iff (ctx : List Name) (h : Name) : ∀ cs, existentialCount cs ≤ 1 →
      (ctxConditionsErrors ctx h cs = [] ↔ CtxTail ctx h (cs.filter (!·.isPath)))
    | [], _ => by simp [ctxConditionsErrors, CtxTail.nil]
    | .path _ :: cs, hc => by
      rw [ctxConditionsErrors]
      simpa [Condition.isPath] using ctxTail_iff ctx h cs (by simpa [existentialCount, Condition.isPath] using hc)
    | .existential e ms :: cs, hc => by
      have h0 : existentialCount cs = 0 := by simp [existentialCount, Condition.isPath] at hc ⊢; omega
      have hf : cs.filter (!·.isPath) = [] := List.length_eq_zero_iff.1 h0
      have hm := ctxMatchesErrors_nil_iff (ctx ++ [h]) (ctx ++ [h]) [h] ms
      have hf' : (Condition.existential e ms :: cs).filter (!·.isPath) = [.existential e ms] := by
        rw [List.filter_cons, hf]; rfl
      rw [ctxConditionsErrors, ctxConditionsErrors_paths ctx h cs h0, hf']
      simp only [List.append_nil,
        List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not, Bool.and_eq_true,
        Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, List.contains_iff_mem, hm]
      constructor
      · rintro ⟨⟨hne, -⟩, hc⟩
        obtain ⟨n, ns, rfl⟩ := List.exists_cons_of_ne_nil hne
        exact .existential hc
      · rintro (_ | hm')
        exact ⟨⟨List.cons_ne_nil _ _, ctx_freeLabels hm'⟩, hm'⟩
end

theorem ctxProjectionErrors_nil_iff (gs : List Name) :
    ∀ (p : Projection) (enc : List Name), ctxProjectionErrors gs enc p = [] ↔ CtxProjection gs enc p
  | p, enc => by
    rw [ctxProjectionErrors]
    simp only [List.flatMap_eq_nil_iff, List.mem_attach, true_implies, Subtype.forall, List.append_eq_nil_iff,
      ctxMatchesErrors_nil_iff]
    constructor
    · intro h
      exact .mk (fun c hc => (h c hc).1) (fun c hc => (ctxProjectionErrors_nil_iff gs c.2 _).1 (h c hc).2)
    · intro hw c hc
      let .mk h1 h2 := hw
      exact ⟨h1 c hc, (ctxProjectionErrors_nil_iff gs c.2 _).2 (h2 c hc)⟩
termination_by p => sizeOf p
decreasing_by all_goals exact Projection.sizeOf_children ‹_ ∈ _›

/-- **The located refusals are none exactly when the specification is a
context chain.** -/
theorem contextChainErrors_nil_iff (s : Specification) : contextChainErrors s = [] ↔ s.ContextChain := by
  simp only [contextChainErrors, Specification.ContextChain, List.append_eq_nil_iff, ctxMatchesErrors_nil_iff,
    ctxProjectionErrors_nil_iff]

theorem isContextChain_iff (s : Specification) : isContextChain s = true ↔ s.ContextChain := by
  rw [isContextChain, List.isEmpty_iff, contextChainErrors_nil_iff]

/-! ## A chain is a context chain, sorted already -/

mutual
  theorem ChainMatches.ctx {ts : List Name} : ∀ {ms : List Match}, ChainMatches false ts ms →
      ∀ (ctx extra : List Name), CtxMatches ctx extra ts ms
    | _, .nil, _, _ => .nil
    | _, .cons (pc := pc) (rest := tl) hpc ht hr, ctx, extra => by
      have hp : pathsOf (.path pc :: tl) = [pc] := by
        rw [show (Condition.path pc :: tl) = [.path pc] ++ tl from rfl, pathsOf_append, ht.paths.1]; rfl
      refine .cons ⟨pc, by simp [hp], hpc⟩ (fun q hq => .inl (by simp [hp] at hq; exact hq ▸ hpc)) (by simp [hp])
        ?_ (hr.ctx ctx [])
      simpa [Condition.isPath] using ht.ctx ctx

  theorem ChainTail.ctx {h : Name} : ∀ {tl : List Condition}, ChainTail false h tl →
      ∀ ctx : List Name, CtxTail ctx h (tl.filter (!·.isPath))
    | _, .nil, _ => .nil
    | _, .existential hm, ctx => by simpa [Condition.isPath] using CtxTail.existential (hm.ctx _ _)
    | _, .pair h .., _ => absurd h (by decide)
end

theorem ChainProjection.ctx {gs : List Name} :
    ∀ {p : Projection} {enc : List Name}, ChainProjection false gs enc p → CtxProjection gs enc p
  | p, enc, .mk h1 h2 => .mk (fun c hc => (h1 c hc).ctx _ _) (fun c hc => (h2 c hc).ctx)
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_ ∈ _›

/-- **A chain is a context chain** (jinaga-spec#165: T1 ⊆ T4). -/
theorem Specification.Chain.contextChain {s : Specification} (hc : s.Chain) : s.ContextChain :=
  ⟨hc.1.ctx _ _, hc.2.ctx⟩

end JinagaSpec
