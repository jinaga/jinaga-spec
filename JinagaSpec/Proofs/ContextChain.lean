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
of its scope `S` and context `C`: the scope or the context, not the host's own
labels. -/
theorem free_host {S C inner ns : List Name} {h l : Name} (hh : h ∈ inner)
    (hf : (l ∈ [h] ∨ l ∈ S ++ [h] ∨ l ∈ C) ∧ l ∉ inner ++ ns) : (l ∈ S ∨ l ∈ C) ∧ l ≠ h ∧ l ∉ inner := by
  obtain ⟨h1, h2⟩ := hf
  have hne : l ≠ h := fun e => h2 (List.mem_append_left _ (e ▸ hh))
  simp only [List.mem_append, List.mem_singleton, hne, or_false, false_or] at h1
  exact ⟨h1, hne, fun hi => h2 (List.mem_append_left _ hi)⟩

/-- What a level of a tier names from outside the labels `inner` holding its
own: one of its targets, its extra joins or its context, none of `inner`. -/
theorem LevelBy.free {several forks : Bool} {ctx extra ts : List Name} {ms : List Match}
    (h : LevelBy several forks ctx extra ts ms) : ∀ {inner : List Name}, (∀ m ∈ ms, m.unknown.name ∈ inner) →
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
      · obtain ⟨h1, hne, h2⟩ := free_host hu (ihe e ns hc
          (fun _ hm => List.mem_append_right _ (List.mem_map_of_mem (f := (·.unknown.name)) hm)) l hl)
        refine ⟨.inr ?_, h2⟩
        cases forks
        · exact .inr (h1.elim id fun h => (List.mem_append.1 h).resolve_right (by simpa using hne))
        · exact h1
    · obtain ⟨h1, h2⟩ := ihr (fun m hm => hin m (.tail _ hm)) l hl
      have hne : ∀ {A}, l ∈ A ++ [u.name] → l ∈ A := fun h =>
        (List.mem_append.1 h).resolve_right fun e => h2 (List.mem_singleton.1 e ▸ hu)
      refine ⟨.inr ?_, h2⟩
      cases forks <;> rcases h1 with h1 | h1 | h1
      · exact absurd (hne (A := []) h1) List.not_mem_nil
      · exact absurd h1 List.not_mem_nil
      · exact .inr h1
      · exact .inl (hne (List.mem_of_mem_drop h1))
      · exact .inl (hne h1)
      · exact .inr h1

/-- **Clause 2 follows from clause 1**: an existential condition on `h` whose
level is one from `h`, in a context within its scope, names, from outside
itself, only `h` and what the condition may name, `S`. -/
theorem ctx_freeLabels {several forks : Bool} {C S : List Name} {h : Name} {e : Bool} {ms : List Match}
    (hm : LevelBy several forks C (S ++ [h]) [h] ms) (hC : ∀ x ∈ C, x ∈ S ++ [h]) :
    ∀ l ∈ (Condition.existential e ms).freeLabels, l ∈ S ++ [h] := fun l hl => by
  obtain ⟨h1, -⟩ := hm.free (fun _ hm => List.mem_map_of_mem (f := (·.unknown.name)) hm) l hl
  rcases h1 with h1 | h1 | h1
  · exact List.mem_append_right _ h1
  · exact h1
  · exact hC l h1

theorem EachChild.imp {P Q : List Name → List Match → Prop} (hpq : ∀ enc ms, P enc ms → Q enc ms)
    {enc : List Name} {p : Projection} (h : EachChild P enc p) : EachChild Q enc p := by
  induction h with
  | mk h1 _ ih => exact .mk (fun c hc => hpq _ _ (h1 c hc)) ih

/-- A level with clause 3 is one without: clause 3 only drops. -/
theorem LevelBy.several {forks : Bool} {ctx extra ts : List Name} {ms : List Match}
    (h : LevelBy false forks ctx extra ts ms) : ∀ several, LevelBy several forks ctx extra ts ms := by
  intro several
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 h4 h5 _ _ ihe ihr => exact .cons h1 h2 h3 (h4.imp (by simp) id) h5 ihe ihr

/-- **A level of a context chain is one of the forked tier** (T5 ⊆ T6), in a
context `C` (the givens) followed by matches `E` holding its context and its
extra joins, its targets within `ts'`. -/
theorem LevelBy.forks {several : Bool} {ctx extra ts : List Name} {ms : List Match}
    (h : LevelBy several false ctx extra ts ms) : ∀ {C E ts' : List Name}, (∀ x ∈ ctx, x ∈ C ++ E) →
      (∀ x ∈ extra, x ∈ C ++ E) → (∀ t ∈ ts, t ∈ ts') → LevelBy several true C (C ++ E) ts' ms := by
  induction h with
  | nil => exact fun _ _ _ => .nil
  | @cons ctx extra ts u cs ms h1 h2 h3 h4 h5 _ _ ihe ihr =>
    intro C E ts' hC hA hts
    have hu : ∀ x ∈ ctx ++ [u.name], x ∈ C ++ (E ++ [u.name]) := fun x hx => by
      rw [← List.append_assoc]
      exact (List.mem_append.1 hx).elim (fun hx => List.mem_append_left _ (hC x hx)) (List.mem_append_right _)
    obtain ⟨pc, hpc, ht⟩ := h1
    refine .cons ⟨pc, hpc, hts _ ht⟩ (fun pc hpc => (h2 pc hpc).imp (hts _) (hA _)) h3 h4 h5
      (fun e ns hm => by simpa using ihe e ns hm hu hu (fun _ => id)) ?_
    show LevelBy several true C (C ++ E ++ [u.name]) ((C ++ E ++ [u.name]).drop C.length) ms
    rw [List.append_assoc, List.drop_left]
    exact ihr (fun x hx => hu x (List.mem_append_left _ hx)) (by simp) (by simp)

/-! ## The check decides the predicate -/

/-- The existential conditions on `h` are checked exactly when each has a
match and a level that is one from `h`, if each level is checked exactly when
it is one. -/
theorem ctxConditionsErrors_nil_iff (several forks : Bool) (ctx scope : List Name) (h : Name)
    (hC : ∀ x ∈ (bif forks then ctx else ctx ++ [h]), x ∈ scope ++ [h]) : ∀ cs : List Condition,
    (∀ e ms, .existential e ms ∈ cs →
      (ctxMatchesErrors several forks (bif forks then ctx else ctx ++ [h]) (scope ++ [h]) [h] ms = [] ↔
        LevelBy several forks (bif forks then ctx else ctx ++ [h]) (scope ++ [h]) [h] ms)) →
    (ctxConditionsErrors several forks ctx scope h cs = [] ↔ (∀ e ms, .existential e ms ∈ cs → ms ≠ []) ∧
      ∀ e ms, .existential e ms ∈ cs → LevelBy several forks (bif forks then ctx else ctx ++ [h]) (scope ++ [h]) [h] ms)
  | [], _ => by simp [ctxConditionsErrors]
  | .path _ :: cs, ih => by
    rw [ctxConditionsErrors, ctxConditionsErrors_nil_iff several forks ctx scope h hC cs fun e ms hm => ih e ms (.tail _ hm)]
    simp
  | .existential e ms :: cs, ih => by
    rw [ctxConditionsErrors]
    simp only [List.append_eq_nil_iff, ctxConditionsErrors_nil_iff several forks ctx scope h hC cs fun e ms hm => ih e ms (.tail _ hm), ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not, Bool.and_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, List.contains_iff_mem,
      ih e ms (List.mem_cons_self ..), List.mem_cons, Condition.existential.injEq]
    constructor
    · rintro ⟨⟨⟨hne, -⟩, hm⟩, h1, h2⟩
      exact ⟨fun e' ms' h => h.elim (fun ⟨_, e⟩ => e ▸ hne) (h1 e' ms'),
        fun e' ms' h => h.elim (fun ⟨_, e⟩ => e ▸ hm) (h2 e' ms')⟩
    · rintro ⟨h1, h2⟩
      have hm := h2 e ms (.inl ⟨rfl, rfl⟩)
      exact ⟨⟨⟨h1 e ms (.inl ⟨rfl, rfl⟩), ctx_freeLabels hm hC⟩, hm⟩, fun e' ms' h => h1 e' ms' (.inr h),
        fun e' ms' h => h2 e' ms' (.inr h)⟩

/-- A level is checked exactly when it is one, if with `forks` its context
(the givens) is within its scope. -/
theorem ctxMatchesErrors_nil_iff (several forks : Bool) (ctx extra ts : List Name)
    (hx : forks = true → ∀ x ∈ ctx, x ∈ extra) :
    ∀ ms, ctxMatchesErrors several forks ctx extra ts ms = [] ↔ LevelBy several forks ctx extra ts ms
  | [] => by simp [ctxMatchesErrors, LevelBy.nil]
  | .mk u cs :: rest => by
    have hC : ∀ x ∈ (bif forks then ctx else ctx ++ [u.name]), x ∈ (bif forks then extra else ctx) ++ [u.name] := by
      cases forks
      · exact fun _ => id
      · exact fun x hx' => List.mem_append_left _ (hx rfl x hx')
    have ih : ∀ e ms, Condition.existential e ms ∈ cs →
        (ctxMatchesErrors several forks (bif forks then ctx else ctx ++ [u.name])
          ((bif forks then extra else ctx) ++ [u.name]) [u.name] ms = [] ↔
          LevelBy several forks (bif forks then ctx else ctx ++ [u.name])
            ((bif forks then extra else ctx) ++ [u.name]) [u.name] ms) := fun e ms hm =>
      have : sizeOf ms < sizeOf (Match.mk u cs :: rest) :=
        sizeOf_existential (mem_existentials.2 ⟨_, List.mem_cons_self .., hm, rfl⟩)
      ctxMatchesErrors_nil_iff several forks _ _ _ (fun _ => hC) ms
    have hr := ctxMatchesErrors_nil_iff several forks ctx (bif forks then extra ++ [u.name] else [])
      (bif forks then (extra ++ [u.name]).drop ctx.length else [u.name])
      (fun hf x hx' => by subst hf; exact List.mem_append_left _ (hx rfl x hx')) rest
    rw [ctxMatchesErrors]
    simp only [List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not,
      hr, joinsContext, Bool.and_eq_true, List.any_eq_true,
      List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq,
      ctxConditionsErrors_nil_iff several forks ctx _ u.name hC cs ih]
    constructor
    · rintro ⟨⟨⟨⟨⟨hany, hall⟩, hnd⟩, hc⟩, he, hl⟩, hr⟩
      exact .cons hany hall hnd hc he hl hr
    · rintro (_ | ⟨hany, hall, hnd, hc, he, hl, hr⟩)
      exact ⟨⟨⟨⟨⟨hany, hall⟩, hnd⟩, hc⟩, he, hl⟩, hr⟩
termination_by ms => sizeOf ms
decreasing_by all_goals first | (simp_wf; omega) | assumption

theorem ctxProjectionErrors_nil_iff (several forks : Bool) (gs : List Name) :
    ∀ (p : Projection) (enc : List Name), ctxProjectionErrors several forks gs enc p = [] ↔
      EachChild (fun enc ms => LevelBy several forks (bif forks then gs else gs ++ enc) (gs ++ enc)
        (childTargets gs enc) ms) enc p
  | p, enc => by
    rw [ctxProjectionErrors]
    simp only [List.flatMap_eq_nil_iff, List.mem_attach, true_implies, Subtype.forall, List.append_eq_nil_iff,
      ctxMatchesErrors_nil_iff several forks (bif forks then gs else gs ++ enc) (gs ++ enc) _
        fun h x hx => by subst h; exact List.mem_append_left _ hx]
    constructor
    · intro h
      exact .mk (fun c hc => (h c hc).1) (fun c hc => (ctxProjectionErrors_nil_iff several forks gs c.2 _).1 (h c hc).2)
    · intro hw c hc
      let .mk h1 h2 := hw
      exact ⟨h1 c hc, (ctxProjectionErrors_nil_iff several forks gs c.2 _).2 (h2 c hc)⟩
termination_by p => sizeOf p
decreasing_by all_goals exact Projection.sizeOf_children ‹_ ∈ _›

/-- **The located refusals are none exactly when the specification is of the
tier**, clause 3 checked unless `several`, forks refused unless `forks`. -/
theorem tierErrorsBy_nil_iff (several forks : Bool) (s : Specification) :
    tierErrorsBy several forks s = [] ↔ s.TierBy several forks := by
  simp only [tierErrorsBy, Specification.TierBy, List.append_eq_nil_iff,
    ctxMatchesErrors_nil_iff several forks _ _ _ fun _ _ => id, ctxProjectionErrors_nil_iff]

theorem isTierBy_iff (several forks : Bool) (s : Specification) :
    isTierBy several forks s = true ↔ s.TierBy several forks := by
  rw [isTierBy, List.isEmpty_iff, tierErrorsBy_nil_iff]

/-- **The located refusals are none exactly when the specification is a
context chain**, clause 3 checked unless `several`. -/
theorem contextChainErrorsBy_nil_iff (several : Bool) (s : Specification) :
    contextChainErrorsBy several s = [] ↔ s.ContextChainBy several :=
  tierErrorsBy_nil_iff several false s

theorem isContextChainBy_iff (several : Bool) (s : Specification) :
    isContextChainBy several s = true ↔ s.ContextChainBy several :=
  isTierBy_iff several false s

/-- **The sixth tier's refusals are none exactly when the specification is
forked.** -/
theorem forkErrors_nil_iff (s : Specification) : forkErrors s = [] ↔ s.Forked := tierErrorsBy_nil_iff true true s

theorem isForked_iff (s : Specification) : isForked s = true ↔ s.Forked := isTierBy_iff true true s

/-- **A context chain is forked** (jinaga-spec#165: T5 ⊆ T6), of either tier
of context chain. -/
theorem Specification.ContextChainBy.forks {several : Bool} {s : Specification} (hc : s.ContextChainBy several) :
    s.TierBy several true :=
  ⟨by simpa using hc.1.forks (E := []) (by simp) (by simp) (fun _ => id),
    hc.2.imp fun _ _ h => h.forks (by simp) (by simp) (fun _ => id)⟩

/-! ## The fourth tier: clause 3 -/

theorem oneExistential_filter (cs : List Condition) :
    oneExistential true (cs.filter (!·.isPath)) = oneExistential true cs := by
  have h : ∀ p : Condition → Bool, (cs.filter (!·.isPath)).filter (fun c => !c.isPath && p c) =
      cs.filter (fun c => !c.isPath && p c) := fun p => by
    rw [List.filter_filter]; congr 1; funext c; cases c.isPath <;> simp
  simp only [oneExistential, polarCount, ite_true, h]; rfl

/-- **The existential conditions of a match of the fourth tier**: none, one,
or two of opposite polarities. -/
theorem tail_shape {cs : List Condition} (h : false = true ∨ oneExistential true cs = true) :
    let fl := cs.filter (!·.isPath)
    fl = [] ∨ (∃ e ns, fl = [.existential e ns]) ∨ ∃ e ns ns', fl = [.existential e ns, .existential (!e) ns'] := by
  have hc := (oneExistential_filter cs).trans (h.resolve_left Bool.false_ne_true)
  have hp : ∀ c ∈ cs.filter (!·.isPath), c.isPath = false := fun c hc => by simpa using (List.mem_filter.1 hc).2
  generalize cs.filter (!·.isPath) = fl at hc hp ⊢
  match fl, hp, hc with
  | [], _, _ => exact .inl rfl
  | [.existential _ _], _, _ => exact .inr (.inl ⟨_, _, rfl⟩)
  | [.existential e _, .existential e' _], _, hc => cases e <;> cases e' <;> simp [oneExistential, polarCount, Condition.isPath] at hc ⊢
  | .path _ :: _, hp, _ | .existential _ _ :: .path _ :: _, hp, _
  | .existential _ _ :: .existential _ _ :: .path _ :: _, hp, _ => simp [Condition.isPath] at hp
  | .existential e _ :: .existential e' _ :: .existential e'' _ :: _, _, hc =>
    cases e <;> cases e' <;> cases e'' <;> simp [oneExistential, polarCount, Condition.isPath] at hc <;> omega

/-- **The located refusals are none exactly when the specification is a
context chain.** -/
theorem contextChainErrors_nil_iff (s : Specification) : contextChainErrors s = [] ↔ s.ContextChain :=
  contextChainErrorsBy_nil_iff false s

theorem isContextChain_iff (s : Specification) : isContextChain s = true ↔ s.ContextChain :=
  isContextChainBy_iff false s

/-- **A context chain is one of the fifth tier** (jinaga-spec#165: T4 ⊆ T5). -/
theorem Specification.ContextChain.several {s : Specification} (hc : s.ContextChain) : s.ContextChainBy true :=
  ⟨LevelBy.several hc.1 true, hc.2.imp fun _ _ h => LevelBy.several h true⟩

/-! ## A polar chain is a context chain -/

mutual
  theorem ChainMatches.ctx {polar : Bool} {ts : List Name} : ∀ {ms : List Match}, ChainMatches polar ts ms →
      ∀ (ctx extra : List Name), CtxLevel false ctx extra ts ms
    | _, .nil, _, _ => .nil
    | _, .cons (pc := pc) (rest := tl) hpc ht hr, ctx, extra => by
      have hp : pathsOf (.path pc :: tl) = [pc] := by
        rw [show (Condition.path pc :: tl) = [.path pc] ++ tl from rfl, pathsOf_append, ht.paths.1]; rfl
      have hl := ht.ctx ctx
      refine .cons ⟨pc, by simp [hp], hpc⟩ (fun q hq => .inl (by simp [hp] at hq; exact hq ▸ hpc)) (by simp [hp])
        (.inr ?_) (fun e ns h => (hl e ns (List.mem_cons.1 h |>.resolve_left (by simp))).1)
        (fun e ns h => (hl e ns (List.mem_cons.1 h |>.resolve_left (by simp))).2) (hr.ctx ctx [])
      cases ht with
      | nil => rfl
      | @existential _ e => cases e <;> rfl
      | @pair _ e => cases e <;> rfl

  theorem ChainTail.ctx {polar : Bool} {h : Name} : ∀ {tl : List Condition}, ChainTail polar h tl →
      ∀ ctx : List Name, ∀ e ns, .existential e ns ∈ tl → ns ≠ [] ∧ CtxLevel false (ctx ++ [h]) (ctx ++ [h]) [h] ns
    | _, .nil, _, _, _, hc => absurd hc List.not_mem_nil
    | _, .existential hm, ctx, _, _, hc => by
      obtain ⟨-, rfl⟩ := Condition.existential.inj (List.mem_singleton.1 hc)
      exact ⟨List.cons_ne_nil _ _, hm.ctx _ _⟩
    | _, .pair _ hm hm', ctx, _, _, hc => by
      rcases List.mem_cons.1 hc with hc | hc
      · obtain ⟨-, rfl⟩ := Condition.existential.inj hc
        exact ⟨List.cons_ne_nil _ _, hm.ctx _ _⟩
      · obtain ⟨-, rfl⟩ := Condition.existential.inj (List.mem_singleton.1 hc)
        exact ⟨List.cons_ne_nil _ _, hm'.ctx _ _⟩
end

theorem ChainProjection.ctx {polar : Bool} {gs : List Name} : ∀ {p : Projection} {enc : List Name},
    ChainProjection polar gs enc p → EachChild (fun enc ms => CtxLevel false (gs ++ enc) (gs ++ enc) (childTargets gs enc) ms) enc p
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
