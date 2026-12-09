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

/-- What a context-chain level names from outside the labels `inner` holding
its own: one of its targets, its extra joins or its context, none of `inner`. -/
theorem CtxLevel.free {several : Bool} {ctx extra ts : List Name} {ms : List Match}
    (h : CtxLevel several ctx extra ts ms) : ∀ {inner : List Name}, (∀ m ∈ ms, m.unknown.name ∈ inner) →
      ∀ l ∈ freeInMatches inner ms, (l ∈ ts ∨ l ∈ extra ∨ l ∈ ctx) ∧ l ∉ inner := by
  induction h with
  | nil => simp [freeInMatches]
  | @cons ctx extra ts u cs ms _ hall _ _ _ _ _ ihe ihr =>
    intro inner hin l hl
    have hu : u.name ∈ inner := hin _ (List.mem_cons_self ..)
    simp only [freeInMatches, List.mem_append] at hl
    rcases hl with hl | hl
    · rcases mem_freeInConditions.1 hl with ⟨pc, hpc, rfl, hni⟩ | ⟨e, ns, hc, hl⟩
      · exact ⟨(hall pc (mem_pathsOf.2 hpc)).imp_right .inl, hni⟩
      · obtain ⟨h1, h2⟩ := free_host hu (ihe e ns hc
          (fun _ hm => List.mem_append_right _ (List.mem_map_of_mem (f := (·.unknown.name)) hm)) l hl)
        exact ⟨.inr (.inr h1), h2⟩
    · obtain ⟨h1, h2⟩ := ihr (fun m hm => hin m (.tail _ hm)) l hl
      rcases h1 with h1 | h1 | h1
      · exact absurd (List.mem_singleton.1 h1 ▸ hu) h2
      · simp at h1
      · exact ⟨.inr (.inr h1), h2⟩

/-- **Clause 2 follows from clause 1**: an existential condition on `h` whose
level is a context chain from `h` names, from outside itself, only `h` and
the context `ctx` of the level holding `h`. -/
theorem ctx_freeLabels {several : Bool} {ctx : List Name} {h : Name} {e : Bool} {ms : List Match}
    (hm : CtxLevel several (ctx ++ [h]) (ctx ++ [h]) [h] ms) :
    ∀ l ∈ (Condition.existential e ms).freeLabels, l ∈ ctx ++ [h] := fun l hl => by
  obtain ⟨h1, -⟩ := hm.free (fun _ hm => List.mem_map_of_mem (f := (·.unknown.name)) hm) l hl
  rcases h1 with h1 | h1 | h1
  · exact List.mem_append_right _ h1
  · exact h1
  · exact h1

theorem EachChild.imp {P Q : List Name → List Match → Prop} (hpq : ∀ enc ms, P enc ms → Q enc ms)
    {enc : List Name} {p : Projection} (h : EachChild P enc p) : EachChild Q enc p := by
  induction h with
  | mk h1 _ ih => exact .mk (fun c hc => hpq _ _ (h1 c hc)) ih

/-- A fourth tier's level is one of the fifth: clause 3 only drops. -/
theorem CtxLevel.several {ctx extra ts : List Name} {ms : List Match} (h : CtxLevel false ctx extra ts ms) :
    ∀ several, CtxLevel several ctx extra ts ms := by
  intro several
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 h4 h5 _ _ ihe ihr => exact .cons h1 h2 h3 (h4.imp (by simp) id) h5 ihe ihr

/-! ## The check decides the predicate -/

/-- The existential conditions on `h` are checked exactly when each has a
match and a level that is a context chain from `h`, if each level is checked
exactly when it is one. -/
theorem ctxConditionsErrors_nil_iff (several : Bool) (ctx : List Name) (h : Name) : ∀ cs : List Condition,
    (∀ e ms, .existential e ms ∈ cs →
      (ctxMatchesErrors several (ctx ++ [h]) (ctx ++ [h]) [h] ms = [] ↔ CtxLevel several (ctx ++ [h]) (ctx ++ [h]) [h] ms)) →
    (ctxConditionsErrors several ctx h cs = [] ↔ (∀ e ms, .existential e ms ∈ cs → ms ≠ []) ∧
      ∀ e ms, .existential e ms ∈ cs → CtxLevel several (ctx ++ [h]) (ctx ++ [h]) [h] ms)
  | [], _ => by simp [ctxConditionsErrors]
  | .path _ :: cs, ih => by
    rw [ctxConditionsErrors, ctxConditionsErrors_nil_iff several ctx h cs fun e ms hm => ih e ms (.tail _ hm)]
    simp
  | .existential e ms :: cs, ih => by
    rw [ctxConditionsErrors]
    simp only [List.append_eq_nil_iff, ctxConditionsErrors_nil_iff several ctx h cs fun e ms hm => ih e ms (.tail _ hm), ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not, Bool.and_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, List.contains_iff_mem,
      ih e ms (List.mem_cons_self ..), List.mem_cons, Condition.existential.injEq]
    constructor
    · rintro ⟨⟨⟨hne, -⟩, hm⟩, h1, h2⟩
      exact ⟨fun e' ms' h => h.elim (fun ⟨_, e⟩ => e ▸ hne) (h1 e' ms'),
        fun e' ms' h => h.elim (fun ⟨_, e⟩ => e ▸ hm) (h2 e' ms')⟩
    · rintro ⟨h1, h2⟩
      have hm := h2 e ms (.inl ⟨rfl, rfl⟩)
      exact ⟨⟨⟨h1 e ms (.inl ⟨rfl, rfl⟩), ctx_freeLabels hm⟩, hm⟩, fun e' ms' h => h1 e' ms' (.inr h),
        fun e' ms' h => h2 e' ms' (.inr h)⟩

theorem ctxMatchesErrors_nil_iff (several : Bool) (ctx extra ts : List Name) :
    ∀ ms, ctxMatchesErrors several ctx extra ts ms = [] ↔ CtxLevel several ctx extra ts ms
  | [] => by simp [ctxMatchesErrors, CtxLevel.nil]
  | .mk u cs :: rest => by
    have ih : ∀ e ms, Condition.existential e ms ∈ cs →
        (ctxMatchesErrors several (ctx ++ [u.name]) (ctx ++ [u.name]) [u.name] ms = [] ↔
          CtxLevel several (ctx ++ [u.name]) (ctx ++ [u.name]) [u.name] ms) := fun e ms hm =>
      have : sizeOf ms < sizeOf (Match.mk u cs :: rest) :=
        sizeOf_existential (mem_existentials.2 ⟨_, List.mem_cons_self .., hm, rfl⟩)
      ctxMatchesErrors_nil_iff several _ _ _ ms
    rw [ctxMatchesErrors]
    simp only [List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not,
      ctxMatchesErrors_nil_iff several ctx [] [u.name] rest, joinsContext, Bool.and_eq_true, List.any_eq_true,
      List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq,
      ctxConditionsErrors_nil_iff several ctx u.name cs ih]
    constructor
    · rintro ⟨⟨⟨⟨⟨hany, hall⟩, hnd⟩, hc⟩, he, hl⟩, hr⟩
      exact .cons hany hall hnd hc he hl hr
    · rintro (_ | ⟨hany, hall, hnd, hc, he, hl, hr⟩)
      exact ⟨⟨⟨⟨⟨hany, hall⟩, hnd⟩, hc⟩, he, hl⟩, hr⟩
termination_by ms => sizeOf ms
decreasing_by all_goals first | (simp_wf; omega) | assumption

theorem ctxProjectionErrors_nil_iff (several : Bool) (gs : List Name) :
    ∀ (p : Projection) (enc : List Name), ctxProjectionErrors several gs enc p = [] ↔
      EachChild (fun enc ms => CtxLevel several (gs ++ enc) (gs ++ enc) (childTargets gs enc) ms) enc p
  | p, enc => by
    rw [ctxProjectionErrors]
    simp only [List.flatMap_eq_nil_iff, List.mem_attach, true_implies, Subtype.forall, List.append_eq_nil_iff,
      ctxMatchesErrors_nil_iff]
    constructor
    · intro h
      exact .mk (fun c hc => (h c hc).1) (fun c hc => (ctxProjectionErrors_nil_iff several gs c.2 _).1 (h c hc).2)
    · intro hw c hc
      let .mk h1 h2 := hw
      exact ⟨h1 c hc, (ctxProjectionErrors_nil_iff several gs c.2 _).2 (h2 c hc)⟩
termination_by p => sizeOf p
decreasing_by all_goals exact Projection.sizeOf_children ‹_ ∈ _›

/-- **The located refusals are none exactly when the specification is a
context chain**, clause 3 checked unless `several`. -/
theorem contextChainErrorsBy_nil_iff (several : Bool) (s : Specification) :
    contextChainErrorsBy several s = [] ↔ s.ContextChainBy several := by
  simp only [contextChainErrorsBy, Specification.ContextChainBy, List.append_eq_nil_iff, ctxMatchesErrors_nil_iff,
    ctxProjectionErrors_nil_iff]

theorem isContextChainBy_iff (several : Bool) (s : Specification) :
    isContextChainBy several s = true ↔ s.ContextChainBy several := by
  rw [isContextChainBy, List.isEmpty_iff, contextChainErrorsBy_nil_iff]

/-! ## The fourth tier's levels are those of `ContextChainBy false` -/

theorem oneExistential_filter (cs : List Condition) :
    oneExistential true (cs.filter (!·.isPath)) = oneExistential true cs := by
  have h : ∀ p : Condition → Bool, (cs.filter (!·.isPath)).filter (fun c => !c.isPath && p c) =
      cs.filter (fun c => !c.isPath && p c) := fun p => by
    rw [List.filter_filter]; congr 1; funext c; cases c.isPath <;> simp
  simp only [oneExistential, polarCount, ite_true, h]; rfl

theorem mem_filter_existential {cs : List Condition} {e : Bool} {ns : List Match} :
    .existential e ns ∈ cs.filter (!·.isPath) ↔ .existential e ns ∈ cs := by
  simp [Condition.isPath]

/-- A context-chain tail has at most one existential condition of each
polarity. -/
theorem CtxTail.one {ctx : List Name} {h : Name} {fl : List Condition} (ht : CtxTail ctx h fl) :
    oneExistential true fl = true := by
  cases ht with
  | nil => rfl
  | existential => rename_i e _ _ _; cases e <;> rfl
  | pair => rename_i e _ _ _ _ _ _; cases e <;> rfl

mutual
  theorem CtxMatches.level {ctx extra ts : List Name} : ∀ {ms : List Match}, CtxMatches ctx extra ts ms →
      CtxLevel false ctx extra ts ms
    | _, .nil => .nil
    | _, .cons (cs := cs) hany hall hnd ht hr =>
      .cons hany hall hnd (.inr (oneExistential_filter cs ▸ ht.one))
        (fun e ns hc => (ht.level e ns (mem_filter_existential.2 hc)).1)
        (fun e ns hc => (ht.level e ns (mem_filter_existential.2 hc)).2) hr.level

  theorem CtxTail.level {ctx : List Name} {h : Name} : ∀ {fl : List Condition}, CtxTail ctx h fl →
      ∀ e ns, .existential e ns ∈ fl → ns ≠ [] ∧ CtxLevel false (ctx ++ [h]) (ctx ++ [h]) [h] ns
    | _, .nil, _, _, hc => by simp at hc
    | _, .existential hm, _, _, hc => by
      obtain ⟨-, rfl⟩ := Condition.existential.inj (List.mem_singleton.1 hc)
      exact ⟨List.cons_ne_nil _ _, hm.level⟩
    | _, .pair hm hm', _, _, hc => by
      rcases List.mem_cons.1 hc with hc | hc
      · obtain ⟨-, rfl⟩ := Condition.existential.inj hc
        exact ⟨List.cons_ne_nil _ _, hm.level⟩
      · obtain ⟨-, rfl⟩ := Condition.existential.inj (List.mem_singleton.1 hc)
        exact ⟨List.cons_ne_nil _ _, hm'.level⟩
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

/-- Existential conditions, at most one of each polarity, each with a match
and a fourth tier's level from `h`, are a context-chain tail. -/
theorem ctxTail_of {ctx : List Name} {h : Name} : ∀ {fl : List Condition}, (∀ c ∈ fl, c.isPath = false) →
    oneExistential true fl = true →
    (∀ e ns, .existential e ns ∈ fl → ns ≠ [] ∧ CtxMatches (ctx ++ [h]) (ctx ++ [h]) [h] ns) → CtxTail ctx h fl
  | [], _, _, _ => .nil
  | .path _ :: _, hp, _, _ => by simp [Condition.isPath] at hp
  | .existential _ _ :: .path _ :: _, hp, _, _ => by simp [Condition.isPath] at hp
  | .existential _ _ :: .existential _ _ :: .path _ :: _, hp, _, _ => by simp [Condition.isPath] at hp
  | .existential e _ :: .existential e' _ :: .existential e'' _ :: _, _, hc, _ => by
    cases e <;> cases e' <;> cases e'' <;> simp [oneExistential, polarCount, Condition.isPath] at hc <;> omega
  | [.existential e ms], _, _, hm => by
    obtain ⟨hne, hm⟩ := hm e ms (by simp)
    obtain ⟨n, ns, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact .existential hm
  | [.existential e ms, .existential e' ms'], _, hc, hm => by
    obtain ⟨hne, h1⟩ := hm e ms (by simp)
    obtain ⟨hne', h2⟩ := hm e' ms' (by simp)
    obtain ⟨n, ns, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨n', ns', rfl⟩ := List.exists_cons_of_ne_nil hne'
    cases e <;> cases e' <;> simp [oneExistential, polarCount, Condition.isPath] at hc
    · exact .pair (e := false) h1 h2
    · exact .pair (e := true) h1 h2

theorem CtxLevel.ctx {ctx extra ts : List Name} {ms : List Match} (h : CtxLevel false ctx extra ts ms) :
    CtxMatches ctx extra ts ms := by
  induction h with
  | nil => exact .nil
  | @cons _ _ _ _ cs _ hany hall hnd hc he _ _ ihe ihr =>
    refine .cons hany hall hnd (ctxTail_of (fun c hc => by simpa using (List.mem_filter.1 hc).2)
      (by rw [oneExistential_filter]; simpa using hc) fun e ns hm =>
        ⟨he e ns (mem_filter_existential.1 hm), ihe e ns (mem_filter_existential.1 hm)⟩) ihr

theorem ctxProjection_iff {gs : List Name} : ∀ {p : Projection} {enc : List Name}, CtxProjection gs enc p ↔
    EachChild (fun enc ms => CtxLevel false (gs ++ enc) (gs ++ enc) (childTargets gs enc) ms) enc p
  | p, enc => ⟨fun ⟨h1, h2⟩ => .mk (fun c hc => (h1 c hc).level) fun c hc =>
      have := Projection.sizeOf_children hc
      ctxProjection_iff.1 (h2 c hc),
    fun ⟨h1, h2⟩ => .mk (fun c hc => (h1 c hc).ctx) fun c hc =>
      have := Projection.sizeOf_children hc
      ctxProjection_iff.2 (h2 c hc)⟩
termination_by p => sizeOf p

/-- **A context chain of the fourth tier is one with clause 3 checked.** -/
theorem Specification.contextChain_iff (s : Specification) : s.ContextChain ↔ s.ContextChainBy false :=
  and_congr ⟨CtxMatches.level, CtxLevel.ctx⟩ ctxProjection_iff

/-- **The located refusals are none exactly when the specification is a
context chain.** -/
theorem contextChainErrors_nil_iff (s : Specification) : contextChainErrors s = [] ↔ s.ContextChain := by
  rw [contextChainErrors, contextChainErrorsBy_nil_iff, Specification.contextChain_iff]

theorem isContextChain_iff (s : Specification) : isContextChain s = true ↔ s.ContextChain := by
  rw [isContextChain, isContextChainBy_iff, Specification.contextChain_iff]

/-- **A context chain is one of the fifth tier** (jinaga-spec#165: T4 ⊆ T5). -/
theorem Specification.ContextChain.several {s : Specification} (hc : s.ContextChain) : s.ContextChainBy true := by
  obtain ⟨h1, h2⟩ := (Specification.contextChain_iff s).1 hc
  exact ⟨h1.several true, h2.imp fun _ _ h => h.several true⟩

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
