import JinagaSpec.ContextChain
import JinagaSpec.Proofs.Chain

/-!
# Context chains (jinaga-spec#165, T4)

* `contextChainErrors_nil_iff`, `isContextChain_iff`: the located refusals are
  none exactly when the specification is a context chain.
* `ctx_freeLabels`: clause 2 follows from clauses 1 and 3. An existential
  condition of a context chain names, from outside itself, only the match it
  is written on and the context of its level.
* `Specification.ChainBy.contextChain`, `Specification.Chain.contextChain`:
  a chain or a polar chain is a context chain (and sorted it is its positive
  conditions moved last, `Specification.ChainBy.sortPaths`,
  `Proofs/ContextChainFeeds.lean`).
-/
namespace JinagaSpec

theorem mem_pathsOf {pc : PathCondition} {cs : List Condition} : pc ∈ pathsOf cs ↔ .path pc ∈ cs := by
  simp only [pathsOf, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, e⟩
    cases c <;> simp_all
  · exact fun h => ⟨_, h, rfl⟩

/-! ## Clause 2 follows -/

/-- What an existential condition's level names from outside, on the host `h`
of its context: the context, if not the host's own labels. -/
theorem free_host {ctx inner ns : List Name} {h l : Name} (hh : h ∈ inner)
    (hf : (l ∈ [h] ∨ l ∈ ctx ++ [h] ∨ l ∈ ctx ++ [h]) ∧ l ∉ inner ++ ns) : l ∈ ctx ∧ l ∉ inner := by
  obtain ⟨h1, h2⟩ := hf
  have hne : l ≠ h := fun e => h2 (List.mem_append_left _ (e ▸ hh))
  simp only [List.mem_append, List.mem_singleton, hne, or_false, or_self, false_or] at h1
  exact ⟨h1, fun hi => h2 (List.mem_append_left _ hi)⟩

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
    | _, .existential hm, _, _, hc, _, hh, l, hl => by
      obtain ⟨-, rfl⟩ := Condition.existential.inj (List.mem_singleton.1 hc)
      exact free_host hh (hm.free (fun _ hm => List.mem_append_right _ (List.mem_map_of_mem (f := (·.unknown.name)) hm)) l hl)
    | _, .pair hm hm', _, _, hc, _, hh, l, hl => by
      rcases List.mem_cons.1 hc with hc | hc
      · obtain ⟨-, rfl⟩ := Condition.existential.inj hc
        exact free_host hh (hm.free (fun _ hm => List.mem_append_right _ (List.mem_map_of_mem (f := (·.unknown.name)) hm)) l hl)
      · obtain ⟨-, rfl⟩ := Condition.existential.inj (List.mem_singleton.1 hc)
        exact free_host hh (hm'.free (fun _ hm => List.mem_append_right _ (List.mem_map_of_mem (f := (·.unknown.name)) hm)) l hl)
end

/-- Each condition of a context-chain tail is existential, its level a
context chain from the match it is on. -/
theorem CtxTail.mem {ctx : List Name} {h : Name} {cs : List Condition} (ht : CtxTail ctx h cs) :
    ∀ c ∈ cs, ∃ e n ns, c = .existential e (n :: ns) ∧ CtxMatches (ctx ++ [h]) (ctx ++ [h]) [h] (n :: ns) := by
  cases ht with
  | nil => simp
  | existential hm => intro c hc; exact ⟨_, _, _, List.mem_singleton.1 hc, hm⟩
  | pair hm hm' =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨_, _, _, rfl, hm⟩
    · exact ⟨_, _, _, List.mem_singleton.1 hc, hm'⟩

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

theorem ctxConditionsErrors_filter (ctx : List Name) (h : Name) :
    ∀ cs : List Condition, ctxConditionsErrors ctx h cs = ctxConditionsErrors ctx h (cs.filter (!·.isPath))
  | [] => rfl
  | .path _ :: cs => by rw [ctxConditionsErrors, ctxConditionsErrors_filter ctx h cs]; simp [Condition.isPath]
  | .existential .. :: cs => by
    rw [ctxConditionsErrors, ctxConditionsErrors_filter ctx h cs]; simp [Condition.isPath, ctxConditionsErrors]

theorem oneExistential_filter (cs : List Condition) :
    oneExistential true (cs.filter (!·.isPath)) = oneExistential true cs := by
  have h : ∀ p : Condition → Bool, (cs.filter (!·.isPath)).filter (fun c => !c.isPath && p c) =
      cs.filter (fun c => !c.isPath && p c) := fun p => by
    rw [List.filter_filter]; congr 1; funext c; cases c.isPath <;> simp
  simp only [oneExistential, polarCount, ite_true, h]; rfl

/-- One existential condition on `h` is checked exactly when its level has a
match and is a context chain from `h`, if its level is checked exactly when it
is one. -/
theorem ctxExistential_iff (ctx : List Name) (h : Name) (e : Bool) (ms : List Match)
    (ih : ctxMatchesErrors (ctx ++ [h]) (ctx ++ [h]) [h] ms = [] ↔ CtxMatches (ctx ++ [h]) (ctx ++ [h]) [h] ms) :
    (if (!ms.isEmpty && (Condition.existential e ms).freeLabels.all (ctx ++ [h]).contains) = true then []
      else [⟨.namesOnlyHost, h, (Condition.existential e ms).freeLabels.filter (!(ctx ++ [h]).contains ·)⟩]) ++
      ctxMatchesErrors (ctx ++ [h]) (ctx ++ [h]) [h] ms = [] ↔
      ∃ n ns, ms = n :: ns ∧ CtxMatches (ctx ++ [h]) (ctx ++ [h]) [h] (n :: ns) := by
  simp only [List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not, Bool.and_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, List.contains_iff_mem, ih]
  constructor
  · rintro ⟨⟨hne, -⟩, hc⟩
    obtain ⟨n, ns, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨n, ns, rfl, hc⟩
  · rintro ⟨n, ns, rfl, hc⟩
    exact ⟨⟨List.cons_ne_nil _ _, ctx_freeLabels hc⟩, hc⟩

/-- A match's existential conditions, at most one of each polarity, are
checked exactly when they are a context-chain tail, if each level is checked
exactly when it is a context chain. -/
theorem ctxTail_iff (ctx : List Name) (h : Name) : ∀ fl : List Condition, (∀ c ∈ fl, c.isPath = false) →
    oneExistential true fl = true →
    (∀ e ms, .existential e ms ∈ fl →
      (ctxMatchesErrors (ctx ++ [h]) (ctx ++ [h]) [h] ms = [] ↔ CtxMatches (ctx ++ [h]) (ctx ++ [h]) [h] ms)) →
    (ctxConditionsErrors ctx h fl = [] ↔ CtxTail ctx h fl)
  | [], _, _, _ => by simp [ctxConditionsErrors, CtxTail.nil]
  | .path _ :: _, hp, _, _ => by simp [Condition.isPath] at hp
  | .existential _ _ :: .path _ :: _, hp, _, _ => by simp [Condition.isPath] at hp
  | .existential _ _ :: .existential _ _ :: .path _ :: _, hp, _, _ => by simp [Condition.isPath] at hp
  | .existential e _ :: .existential e' _ :: .existential e'' _ :: _, _, hc, _ => by
    cases e <;> cases e' <;> cases e'' <;> simp [oneExistential, polarCount, Condition.isPath] at hc <;> omega
  | [.existential e ms], _, _, ih => by
    rw [ctxConditionsErrors, ctxConditionsErrors, List.append_nil, ctxExistential_iff _ _ _ _ (ih e ms (by simp))]
    constructor
    · rintro ⟨n, ns, rfl, hc⟩; exact .existential hc
    · rintro (_ | hc); exact ⟨_, _, rfl, hc⟩
  | [.existential e ms, .existential e' ms'], _, hc, ih => by
    rw [ctxConditionsErrors, ctxConditionsErrors, ctxConditionsErrors, List.append_nil, List.append_eq_nil_iff,
      ctxExistential_iff _ _ _ _ (ih e ms (by simp)), ctxExistential_iff _ _ _ _ (ih e' ms' (by simp))]
    constructor
    · rintro ⟨⟨n, ns, rfl, hm⟩, ⟨n', ns', rfl, hm'⟩⟩
      cases e <;> cases e' <;> simp [oneExistential, polarCount, Condition.isPath] at hc
      · exact .pair (e := false) hm hm'
      · exact .pair (e := true) hm hm'
    · rintro (_ | _ | ⟨hm, hm'⟩); exact ⟨⟨_, _, rfl, hm⟩, ⟨_, _, rfl, hm'⟩⟩

theorem ctxMatchesErrors_nil_iff (ctx extra ts : List Name) :
    ∀ ms, ctxMatchesErrors ctx extra ts ms = [] ↔ CtxMatches ctx extra ts ms
  | [] => by simp [ctxMatchesErrors, CtxMatches.nil]
  | .mk u cs :: rest => by
    rw [ctxMatchesErrors, ctxConditionsErrors_filter]
    simp only [List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not,
      ctxMatchesErrors_nil_iff ctx [] [u.name] rest, joinsContext, Bool.and_eq_true, List.any_eq_true,
      List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq]
    have hp : ∀ c ∈ cs.filter (!·.isPath), c.isPath = false := fun c hc => by simpa using (List.mem_filter.1 hc).2
    have ih : ∀ e ms, Condition.existential e ms ∈ cs.filter (!·.isPath) →
        (ctxMatchesErrors (ctx ++ [u.name]) (ctx ++ [u.name]) [u.name] ms = [] ↔
          CtxMatches (ctx ++ [u.name]) (ctx ++ [u.name]) [u.name] ms) := fun e ms hm =>
      have : sizeOf ms < sizeOf (Match.mk u cs :: rest) :=
        sizeOf_existential (mem_existentials.2 ⟨_, List.mem_cons_self .., (List.mem_filter.1 hm).1, rfl⟩)
      ctxMatchesErrors_nil_iff _ _ _ ms
    constructor
    · rintro ⟨⟨⟨⟨⟨hany, hall⟩, hnd⟩, hc⟩, he⟩, hr⟩
      exact .cons hany hall hnd ((ctxTail_iff ctx u.name _ hp (oneExistential_filter cs ▸ hc) ih).1 he) hr
    · rintro (_ | ⟨hany, hall, hnd, ht, hr⟩)
      have hc : oneExistential true cs = true := by
        rw [← oneExistential_filter]
        generalize cs.filter (!·.isPath) = fl at ht
        cases ht with
        | nil => rfl
        | existential => rename_i e _ _ _; cases e <;> rfl
        | pair => rename_i e _ _ _ _ _ _; cases e <;> rfl
      exact ⟨⟨⟨⟨⟨hany, hall⟩, hnd⟩, hc⟩,
        (ctxTail_iff ctx u.name _ hp (oneExistential_filter cs ▸ hc) ih).2 ht⟩, hr⟩
termination_by ms => sizeOf ms
decreasing_by all_goals first | (simp_wf; omega) | assumption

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

/-! ## A polar chain is a context chain -/

mutual
  theorem ChainMatches.ctx {polar : Bool} {ts : List Name} : ∀ {ms : List Match}, ChainMatches polar ts ms →
      ∀ (ctx extra : List Name), CtxMatches ctx extra ts ms
    | _, .nil, _, _ => .nil
    | _, .cons (pc := pc) (rest := tl) hpc ht hr, ctx, extra => by
      have hp : pathsOf (.path pc :: tl) = [pc] := by
        rw [show (Condition.path pc :: tl) = [.path pc] ++ tl from rfl, pathsOf_append, ht.paths.1]; rfl
      refine .cons ⟨pc, by simp [hp], hpc⟩ (fun q hq => .inl (by simp [hp] at hq; exact hq ▸ hpc)) (by simp [hp])
        ?_ (hr.ctx ctx [])
      simpa [Condition.isPath] using ht.ctx ctx

  theorem ChainTail.ctx {polar : Bool} {h : Name} : ∀ {tl : List Condition}, ChainTail polar h tl →
      ∀ ctx : List Name, CtxTail ctx h (tl.filter (!·.isPath))
    | _, .nil, _ => .nil
    | _, .existential hm, ctx => by simpa [Condition.isPath] using CtxTail.existential (hm.ctx _ _)
    | _, .pair _ hm hm', ctx => by simpa [Condition.isPath] using CtxTail.pair (hm.ctx _ _) (hm'.ctx _ _)
end

theorem ChainProjection.ctx {polar : Bool} {gs : List Name} :
    ∀ {p : Projection} {enc : List Name}, ChainProjection polar gs enc p → CtxProjection gs enc p
  | p, enc, .mk h1 h2 => .mk (fun c hc => (h1 c hc).ctx _ _) (fun c hc => (h2 c hc).ctx)
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_ ∈ _›

/-- **A polar chain is a context chain** (jinaga-spec#165: T2 ⊆ T4). -/
theorem Specification.ChainBy.contextChain {polar : Bool} {s : Specification} (hc : s.ChainBy polar) :
    s.ContextChain :=
  ⟨hc.1.ctx _ _, hc.2.ctx⟩

/-- **A chain is a context chain** (jinaga-spec#165: T1 ⊆ T4). -/
theorem Specification.Chain.contextChain {s : Specification} (hc : s.Chain) : s.ContextChain :=
  Specification.ChainBy.contextChain hc

end JinagaSpec
