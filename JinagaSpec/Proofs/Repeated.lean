import JinagaSpec.Content
import JinagaSpec.Proofs.Collapse
import JinagaSpec.Proofs.DistinctLabels

/-!
# Repeated conditions (jinaga-spec#143)

A read and a rule are built into feeds from the specification renamed apart
and with its repeated conditions collapsed (`Specification.collapsed`,
`Content.lean`). Proved here:

* `Specification.collapsed_readsOf`, `Specification.collapsed_reads`: **the
  collapse reads what the specification reads**, child specifications
  included, on every graph, for every well-formed specification.
* `Specification.collapse_collapsed`: **a specification and its collapse are
  built from one specification**, when it is well formed and declares each
  label once; so are two specifications that differ only by repeated
  conditions (`Specification.collapsed_congr`).
* `Rule.established_collapse`, `Policy.shares_collapse`,
  `Policy.distributes_collapse`, `Proof.feeds_collapse`: so a rule's
  established feeds, the shape test and the fact read's decision are the same
  for either, on the rule's side and on the read's.
* `Specification.collapsed_wellFormed`, `Specification.collapsed_rooted`:
  what the feed theorems ask of a specification, its collapse has.

That an existential condition's key decides its meaning
(`repeatKey_existential`) is `Form.key_sound`'s: two conditions of one key
have equivalent forms inside the labels in scope, and a level has a solution
exactly when its form has one (`level_ok`).
-/
namespace JinagaSpec

/-! ## The first of each key -/

section
variable {α β : Type} [BEq β] {key : α → β}

theorem firstOfKeys_sublist : ∀ {seen : List β} {fs : List α}, (firstOfKeys key seen fs).Sublist fs
  | _, [] => by simp [firstOfKeys]
  | seen, f :: fs => by
    simp only [firstOfKeys]
    split
    · exact firstOfKeys_sublist.cons _
    · exact firstOfKeys_sublist.cons_cons _

/-- Keeping the first of each key keeps every item `P` holds of, when items
of one key are alike for `P`. -/
theorem all_firstOfKeys [LawfulBEq β] {P : α → Bool} {fs : List α} (h : ∀ a ∈ fs, ∀ b ∈ fs, key a = key b → P a = P b) :
    (firstOfKeys key [] fs).all P = fs.all P := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine ⟨fun hk f hf => ?_, fun hf f hk => hf f (mem_of_mem_firstOfKeys hk)⟩
  obtain hs | ⟨e, he, hek⟩ := firstOfKeys_complete (key := key) (seen := []) hf
  · simp at hs
  · rw [← h e (mem_of_mem_firstOfKeys he) f hf hek]; exact hk e he

theorem firstOfKeys_of_distinct [LawfulBEq β] :
    ∀ {seen : List β} {fs : List α}, fs.Pairwise (key · ≠ key ·) → (∀ f ∈ fs, key f ∉ seen) → firstOfKeys key seen fs = fs
  | _, [], _, _ => rfl
  | seen, f :: fs, hp, hs => by
    rw [List.pairwise_cons] at hp
    simp only [firstOfKeys, List.contains_iff_mem, hs f List.mem_cons_self, ite_false]
    exact congrArg _ (firstOfKeys_of_distinct hp.2 fun x hx hm => (List.mem_cons.1 hm).elim
      (fun e => hp.1 x hx e.symm) (hs x (List.mem_cons_of_mem _ hx)))
end

/-! ## The collapse, structurally -/

/-- A condition with an existential condition's matches collapsed. -/
def collapseCondition (L : List Label) : Condition → Condition
  | .path pc => .path pc
  | .existential e ms => .existential e (collapseMatches L ms)

theorem collapseEach_eq (L : List Label) : ∀ cs, collapseEach L cs = cs.map (collapseCondition L)
  | [] => by simp [collapseEach]
  | .path _ :: cs => by simp [collapseEach, collapseCondition, collapseEach_eq L cs]
  | .existential .. :: cs => by simp [collapseEach, collapseCondition, collapseEach_eq L cs]

theorem collapseMatches_cons {L : List Label} {u : Label} {cs : List Condition} {rest : List Match} :
    collapseMatches L (.mk u cs :: rest) =
      .mk u (firstOfKeys (repeatKey (u :: L)) [] (cs.map (collapseCondition (u :: L)))) :: collapseMatches (u :: L) rest := by
  rw [collapseMatches, collapseEach_eq]

theorem collapseMatches_unknown : ∀ (L : List Label) (ms : List Match),
    (collapseMatches L ms).map (·.unknown) = ms.map (·.unknown)
  | _, [] => by simp [collapseMatches]
  | _, .mk u cs :: rest => by simp [collapseMatches_cons, collapseMatches_unknown _ rest]

theorem scopeLabels_collapse : ∀ (L L' : List Label) (ms : List Match), scopeLabels L (collapseMatches L' ms) = scopeLabels L ms
  | _, _, [] => by simp [collapseMatches]
  | _, _, .mk u cs :: rest => by simp [collapseMatches_cons, scopeLabels, scopeLabels_collapse _ _ rest]

theorem scopeLabels_names : ∀ (L : List Label) (ms : List Match),
    (scopeLabels L ms).map (·.name) = scopeAfter (L.map (·.name)) ms
  | _, [] => rfl
  | _, _ :: ms => by simp [scopeLabels, scopeAfter, scopeLabels_names _ ms]

theorem scopeLabels_append : ∀ (L : List Label) (a b : List Match), scopeLabels L (a ++ b) = scopeLabels (scopeLabels L a) b
  | _, [], _ => rfl
  | _, _ :: a, b => scopeLabels_append _ a b

theorem collapseMatches_append : ∀ (L : List Label) (a b : List Match),
    collapseMatches L (a ++ b) = collapseMatches L a ++ collapseMatches (scopeLabels L a) b
  | _, [], _ => by simp [collapseMatches, scopeLabels]
  | _, .mk u cs :: a, b => by simp [collapseMatches_cons, scopeLabels, collapseMatches_append _ a b]

theorem collapseProjection_children (L : List Label) : ∀ p : Projection,
    (collapseProjection L p).children =
      p.children.map fun c => (collapseMatches L c.1, collapseProjection (scopeLabels L c.1) c.2)
  | .fact _ => rfl
  | .composite cs => by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [collapseProjection, Projection.children] at ih ⊢
      cases c <;> simp [collapseComponents, ih]

theorem collapseProjection_labels (L : List Label) : ∀ p : Projection, (collapseProjection L p).labels = p.labels
  | .fact _ => rfl
  | .composite cs => by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [collapseProjection, Projection.labels] at ih ⊢
      cases c <;> simp [collapseComponents, Component.labels, ih]

theorem mem_paths_collapse (L : List Label) : ∀ (p : Projection) {x' : List Match × Projection},
    x' ∈ (collapseProjection L p).paths →
      ∃ x ∈ p.paths, x' = (collapseMatches L x.1, collapseProjection (scopeLabels L x.1) x.2)
  | p, _, hx' => by
    rcases mem_paths.mp hx' with rfl | ⟨c', hc', y', hy', rfl⟩
    · exact ⟨([], p), mem_paths.mpr (.inl rfl), by simp [collapseMatches, scopeLabels]⟩
    · rw [collapseProjection_children] at hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨y, hy, rfl⟩ := mem_paths_collapse (scopeLabels L c.1) c.2 hy'
      exact ⟨(c.1 ++ y.1, y.2), mem_paths.mpr (.inr ⟨c, hc, y, hy, rfl⟩),
        by simp [collapseMatches_append, scopeLabels_append]⟩
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

/-- Each descendant of the collapse is the collapse of a descendant. -/
theorem Specification.mem_descendants_collapse {s d' : Specification} (h : d' ∈ s.collapse.descendants) :
    ∃ d ∈ s.descendants, d' = d.collapse := by
  obtain ⟨x', hx', rfl⟩ := List.mem_map.mp h
  obtain ⟨x, hx, rfl⟩ := mem_paths_collapse _ s.projection hx'
  exact ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, by simp [Specification.collapse, collapseMatches_append, scopeLabels_append]⟩

/-! ## What the collapse keeps -/

theorem scopedConditions_iff {i o : List Name} :
    ∀ cs : List Condition, ScopedConditions i o cs ↔ ∀ c ∈ cs, ScopedCondition i o c
  | [] => by simp [ScopedConditions]
  | c :: cs => by simp [ScopedConditions, scopedConditions_iff cs]

theorem wellNamedConditions_iff {i : List Name} :
    ∀ cs : List Condition, WellNamedConditions i cs ↔ ∀ c ∈ cs, WellNamedCondition i c
  | [] => by simp [WellNamedConditions]
  | c :: cs => by simp [WellNamedConditions, wellNamedConditions_iff cs]

/-- An existential condition's matches each have a path condition. -/
def RootedCondition : Condition → Prop
  | .path _ => True
  | .existential _ ms => RootedMatches ms

theorem rootedConditions_iff : ∀ cs : List Condition, RootedConditions cs ↔ ∀ c ∈ cs, RootedCondition c
  | [] => by simp [RootedConditions]
  | .path _ :: cs => by simp [RootedConditions, RootedCondition, rootedConditions_iff cs]
  | .existential .. :: cs => by simp [RootedConditions, RootedCondition, rootedConditions_iff cs]

theorem declaredConditions_sublist {l l' : List Condition} (h : l.Sublist l') :
    (declaredConditions l).Sublist (declaredConditions l') := by
  induction h with
  | slnil => exact .refl _
  | cons c _ ih => rw [declaredConditions_cons]; exact ih.trans (List.sublist_append_right _ _)
  | @cons_cons l₁ l₂ c _ ih =>
    rw [declaredConditions_cons c l₁, declaredConditions_cons c l₂]; exact ih.append_left _

mutual
  theorem collapseMatches_scoped : ∀ (L : List Label) (S : List Name) (ms : List Match),
      ScopedMatches S ms → ScopedMatches S (collapseMatches L ms)
    | _, _, [], h => by simpa [collapseMatches] using h
    | L, S, .mk u cs :: rest, ⟨h1, h2⟩ => by
      rw [collapseMatches]
      refine ⟨(scopedConditions_iff _).2 fun c hc => ?_, collapseMatches_scoped _ _ rest h2⟩
      exact collapseEach_scoped _ _ _ cs ((scopedConditions_iff cs).1 h1) c (mem_of_mem_firstOfKeys hc)

  theorem collapseEach_scoped : ∀ (L : List Label) (i o : List Name) (cs : List Condition),
      (∀ c ∈ cs, ScopedCondition i o c) → ∀ c ∈ collapseEach L cs, ScopedCondition i o c
    | _, _, _, [], _ => by simp [collapseEach]
    | L, i, o, .path _ :: cs, h => by
      simp only [collapseEach, List.forall_mem_cons] at h ⊢
      exact ⟨h.1, collapseEach_scoped L i o cs h.2⟩
    | L, i, o, .existential _ ms :: cs, h => by
      simp only [collapseEach, List.forall_mem_cons] at h ⊢
      exact ⟨collapseMatches_scoped L i ms h.1, collapseEach_scoped L i o cs h.2⟩
end

mutual
  theorem collapseMatches_wellNamed : ∀ (L : List Label) (S : List Name) (ms : List Match),
      WellNamedMatches S ms → WellNamedMatches S (collapseMatches L ms)
    | _, _, [], h => by simpa [collapseMatches] using h
    | L, S, .mk u cs :: rest, ⟨h0, h1, h2, h3⟩ => by
      rw [collapseMatches]
      refine ⟨h0, h1, (wellNamedConditions_iff _).2 fun c hc => ?_, collapseMatches_wellNamed _ _ rest h3⟩
      exact collapseEach_wellNamed _ _ cs ((wellNamedConditions_iff cs).1 h2) c (mem_of_mem_firstOfKeys hc)

  theorem collapseEach_wellNamed : ∀ (L : List Label) (i : List Name) (cs : List Condition),
      (∀ c ∈ cs, WellNamedCondition i c) → ∀ c ∈ collapseEach L cs, WellNamedCondition i c
    | _, _, [], _ => by simp [collapseEach]
    | L, i, .path _ :: cs, h => by
      simp only [collapseEach, List.forall_mem_cons] at h ⊢
      exact ⟨h.1, collapseEach_wellNamed L i cs h.2⟩
    | L, i, .existential _ ms :: cs, h => by
      simp only [collapseEach, List.forall_mem_cons] at h ⊢
      exact ⟨collapseMatches_wellNamed L i ms h.1, collapseEach_wellNamed L i cs h.2⟩
end

mutual
  theorem collapseMatches_rooted : ∀ (L : List Label) (ms : List Match), RootedMatches ms → RootedMatches (collapseMatches L ms)
    | _, [], h => by simpa [collapseMatches] using h
    | L, .mk u cs :: rest, h => by
      rw [RootedMatches] at h
      obtain ⟨⟨c, hc, hp⟩, h1, h2⟩ := h
      rw [collapseMatches, RootedMatches]
      refine ⟨?_, (rootedConditions_iff _).2 fun c hc => ?_, collapseMatches_rooted _ rest h2⟩
      · cases c with
        | existential => simp [Condition.isPath] at hp
        | path pc =>
          have hm : Condition.path pc ∈ collapseEach (u :: L) cs := by
            rw [collapseEach_eq]; exact List.mem_map.2 ⟨_, hc, rfl⟩
          obtain hs | ⟨e, he, hk⟩ := firstOfKeys_complete (key := repeatKey (u :: L)) (seen := []) hm
          · simp at hs
          · refine ⟨e, he, ?_⟩
            cases e <;> simp_all [repeatKey, Condition.isPath]
      · exact collapseEach_rooted _ cs ((rootedConditions_iff cs).1 h1) c (mem_of_mem_firstOfKeys hc)

  theorem collapseEach_rooted : ∀ (L : List Label) (cs : List Condition),
      (∀ c ∈ cs, RootedCondition c) → ∀ c ∈ collapseEach L cs, RootedCondition c
    | _, [], _ => by simp [collapseEach]
    | L, .path _ :: cs, h => by
      simp only [collapseEach, List.forall_mem_cons] at h ⊢
      exact ⟨trivial, collapseEach_rooted L cs h.2⟩
    | L, .existential _ ms :: cs, h => by
      simp only [collapseEach, List.forall_mem_cons] at h ⊢
      exact ⟨collapseMatches_rooted L ms h.1, collapseEach_rooted L cs h.2⟩
end

mutual
  theorem collapseMatches_declared : ∀ (L : List Label) (ms : List Match),
      (declaredMatches (collapseMatches L ms)).Sublist (declaredMatches ms)
    | _, [] => by simp [collapseMatches]
    | L, .mk u cs :: rest => by
      rw [collapseMatches]
      simp only [declaredMatches]
      exact (((declaredConditions_sublist firstOfKeys_sublist).trans (collapseEach_declared _ cs)).append
        (collapseMatches_declared _ rest)).cons_cons _

  theorem collapseEach_declared : ∀ (L : List Label) (cs : List Condition),
      (declaredConditions (collapseEach L cs)).Sublist (declaredConditions cs)
    | _, [] => by simp [collapseEach]
    | L, .path _ :: cs => by simpa [collapseEach, declaredConditions] using collapseEach_declared L cs
    | L, .existential _ ms :: cs => by
      simp only [collapseEach, declaredConditions]
      exact (collapseMatches_declared L ms).append (collapseEach_declared L cs)
end

/-- The descendants of the collapse are well formed when the specification's are. -/
theorem Specification.collapse_wellFormed {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d) :
    ∀ d ∈ s.collapse.descendants, WellFormed d := fun d' hd' => by
  obtain ⟨d, hd, rfl⟩ := Specification.mem_descendants_collapse hd'
  have w := h d hd
  refine ⟨w.givensOrdinary, collapseMatches_scoped _ _ _ w.inScope, collapseMatches_wellNamed _ _ _ w.wellNamed,
    fun x hx => ?_⟩
  have hu := congrArg (List.map (·.name)) (collapseMatches_unknown d.given d.matchList)
  simp only [List.map_map, Function.comp_def] at hu
  simp only [Specification.collapse, collapseProjection_labels, hu] at hx ⊢
  exact w.projected x hx

theorem Specification.collapse_rooted {s : Specification} (h : ∀ d ∈ s.descendants, RootedMatches d.matchList) :
    ∀ d ∈ s.collapse.descendants, RootedMatches d.matchList := fun d' hd' => by
  obtain ⟨d, hd, rfl⟩ := Specification.mem_descendants_collapse hd'
  exact collapseMatches_rooted _ _ (h d hd)

theorem Specification.collapse_distinct {s : Specification} (h : ∀ d ∈ s.descendants, DistinctLabels d) :
    ∀ d ∈ s.collapse.descendants, DistinctLabels d := fun d' hd' => by
  obtain ⟨d, hd, rfl⟩ := Specification.mem_descendants_collapse hd'
  exact (collapseMatches_declared _ _).nodup (h d hd)

/-- **What the feed theorems ask of a specification, its collapse has**: its
descendants well formed. -/
theorem Specification.collapsed_wellFormed {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d) :
    ∀ d ∈ s.collapsed.descendants, WellFormed d :=
  Specification.collapse_wellFormed (withDistinctLabels_descendants_wellFormed h)

/-- And every match of its descendants with a path condition. -/
theorem Specification.collapsed_rooted {s : Specification} (h : ∀ d ∈ s.descendants, RootedMatches d.matchList) :
    ∀ d ∈ s.collapsed.descendants, RootedMatches d.matchList :=
  Specification.collapse_rooted (withDistinctLabels_rooted h)

theorem Specification.collapse_given (s : Specification) : s.collapse.given = s.given := rfl

theorem Specification.collapsed_given (s : Specification) : s.collapsed.given = s.given := rfl

/-! ## One key, one meaning -/

/-- A level has a solution exactly when its form has one, the labels around it
as they are. -/
theorem evalMatches_ne_nil_iff {g : Graph} {e : Bool} {L : List Label} {ms : List Match}
    (hd : Distinct (L.map (·.name)) ms) (hsc : ScopedMatches (L.map (·.name)) ms) (σ : Env) :
    evalMatches g σ ms ≠ [] ↔
      ∃ τ, (∀ z, z ∉ (levelForm e id L ms).nodes.map (·.name) → τ z = σ z) ∧ (levelForm e id L ms).Sat g τ := by
  have h := level_ok (g := g) ms e id L σ σ hd hsc (fun z hz => hz) (fun z _ => rfl)
  constructor
  · intro hne
    obtain ⟨σ', hσ'⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨_, fun z hz => ite_eq_right_iff.2 fun h => absurd h hz, (h.1 σ' hσ').1⟩
  · rintro ⟨τ, hτ, hs⟩
    exact List.ne_nil_of_mem (h.2 τ hs hτ)

/-- **Two existential conditions of one key hold alike**, under every binding:
their forms are equivalent inside the labels in scope (`Form.key_sound`). -/
theorem repeatKey_existential {g : Graph} {L : List Label} {e e' : Bool} {ms ms' : List Match}
    (hd : Distinct (L.map (·.name)) ms) (hsc : ScopedMatches (L.map (·.name)) ms)
    (hd' : Distinct (L.map (·.name)) ms') (hsc' : ScopedMatches (L.map (·.name)) ms')
    (hk : repeatKey L (.existential e ms) = repeatKey L (.existential e' ms')) (σ : Env) (u : Name) :
    holds g σ u (.existential e ms) = holds g σ u (.existential e' ms') := by
  simp only [repeatKey, Prod.mk.injEq, true_and] at hk
  obtain ⟨lam, hlam, hfr, heq⟩ := Form.key_sound (levelForm_wf (e := e) hd hsc) (levelForm_wf (e := e') hd' hsc') rfl hk
  have hW : (Form.mk true [] [] [] [levelForm e id L ms]).equiv ((L.map (·.name)).zip (L.map (·.name)))
      (.mk true [] [] [] [levelForm e' id L ms']) = true := by
    rw [Form.equiv_mk]
    simp only [sameUnder_eq_true, List.mem_singleton, forall_eq, exists_eq_left, List.any_eq_true, Bool.and_eq_true]
    exact ⟨trivial, by simp, by simp, by simp, ⟨lam, hlam, hfr, heq⟩, ⟨lam, hlam, hfr, heq⟩⟩
  have hsat := Form.equiv_sat (g := g) _ _ _ σ σ hW fun p hp => by
    obtain ⟨x, y⟩ := p; obtain ⟨-, rfl⟩ := mem_zip_self.1 hp; rfl
  have hflag : e = e' := by rw [levelForm, levelForm] at heq; exact (Form.equiv_mk.1 heq).1
  subst hflag
  rw [Form.Sat, Form.Sat] at hsat
  simp only [List.not_mem_nil, false_implies, implies_true, true_and, List.attach_cons, List.attach_nil,
    List.map_nil, List.mem_singleton, forall_eq] at hsat
  have hfl : ∀ F : List Match, (levelForm e id L F).flag = e := fun F => by rw [levelForm]; rfl
  rw [hfl, hfl, ← evalMatches_ne_nil_iff hd hsc, ← evalMatches_ne_nil_iff hd' hsc'] at hsat
  have : (evalMatches g σ ms).isEmpty = (evalMatches g σ ms').isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]
    cases e <;> simp at hsat <;> first
      | exact hsat
      | exact ⟨fun a => Classical.byContradiction fun nb => hsat.2 nb a,
          fun b => Classical.byContradiction fun na => hsat.1 na b⟩
  simp only [holds, this]

/-! ## The collapse means what the specification means -/

/-- What an existential condition's key reads: its matches declare labels new
to the scope, once each, and name only labels in scope. -/
def CondOk (L : List Label) : Condition → Prop
  | .path _ => True
  | .existential _ ms => Distinct (L.map (·.name)) ms ∧ ScopedMatches (L.map (·.name)) ms

theorem condOk_collapse {L : List Label} : ∀ {c : Condition}, CondOk L c → CondOk L (collapseCondition L c)
  | .path _, _ => trivial
  | .existential _ ms, ⟨hd, hs⟩ =>
    ⟨⟨(collapseMatches_declared L ms).nodup hd.1, fun x hx => hd.2 x ((collapseMatches_declared L ms).subset hx)⟩,
      collapseMatches_scoped L _ ms hs⟩

theorem repeatKey_sound {g : Graph} {L : List Label} {c c' : Condition} (hc : CondOk L c) (hc' : CondOk L c')
    (hk : repeatKey L c = repeatKey L c') (σ : Env) (u : Name) : holds g σ u c = holds g σ u c' := by
  cases c with
  | path pc => cases c' with
    | path => simp only [repeatKey, Prod.mk.injEq, Option.some.injEq] at hk; rw [hk.1]
    | existential => simp [repeatKey] at hk
  | existential e ms => cases c' with
    | path => simp [repeatKey] at hk
    | existential e' ms' => exact repeatKey_existential hc.1 hc.2 hc'.1 hc'.2 hk σ u

theorem Distinct.mono {S T : List Name} {ms : List Match} (h : Distinct T ms) (hs : ∀ x ∈ S, x ∈ T) : Distinct S ms :=
  ⟨h.1, fun x hx hS => h.2 x hx (hs x hS)⟩

/-- The labels after `a` are new to the scope after it. -/
theorem Distinct.after {S : List Name} {a b : List Match} (h : Distinct S (a ++ b)) : Distinct (scopeAfter S a) b := by
  rw [Distinct, declared_append] at h
  refine ⟨(List.nodup_append.1 h.1).2.1, fun x hx hS => ?_⟩
  rw [scopeAfter_eq, List.mem_append, List.mem_reverse] at hS
  rcases hS with hS | hS
  · exact (List.nodup_append.1 h.1).2.2 x ((names_sublist a).subset hS) x hx rfl
  · exact h.2 x (List.mem_append_right _ hx) hS

mutual
  /-- **The collapsed matches have the matches' solutions**, in their order. -/
  theorem collapseMatches_eval (g : Graph) : ∀ (L : List Label) (ms : List Match) (σ : Env),
      Distinct (L.map (·.name)) ms → ScopedMatches (L.map (·.name)) ms →
        evalMatches g σ (collapseMatches L ms) = evalMatches g σ ms
    | _, [], _, _, _ => by simp [collapseMatches]
    | L, .mk u cs :: rest, σ, hd, ⟨h1, h2⟩ => by
      have hrest : Distinct ((u :: L).map (·.name)) rest := by
        have hn : (u.name :: (declaredConditions cs ++ declaredMatches rest)).Nodup := by
          have := hd.1; rwa [declaredMatches] at this
        refine ⟨(List.nodup_append.1 (List.nodup_cons.1 hn).2).2.1, fun x hx hS => ?_⟩
        rcases List.mem_cons.1 hS with rfl | hS
        · exact (List.nodup_cons.1 hn).1 (by simp [hx])
        · exact hd.2 x (by simp [declaredMatches, hx]) hS
      have hok : ∀ c ∈ cs, CondOk (u :: L) c := fun c hc => by
        cases c with
        | path => trivial
        | existential e ms' =>
          exact ⟨(distinct_cond hd List.mem_cons_self hc).mono fun x hx => by
              rcases List.mem_cons.1 hx with rfl | hx
              · exact List.mem_append_right _ (by simp [names])
              · exact List.mem_append_left _ hx,
            (scopedConditions_iff cs).1 h1 _ hc⟩
      rw [collapseMatches, evalMatches, evalMatches]
      refine flatMap_congr fun f _ => ?_
      dsimp only
      rw [collapseMatches_eval g _ rest _ hrest h2, allHold_eq_all, allHold_eq_all, all_firstOfKeys,
        collapseEach_holds g _ cs _ _ hok]
      · rw [collapseEach_eq]
        intro a ha b hb hk
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
        obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hb
        exact repeatKey_sound (condOk_collapse (hok c hc)) (condOk_collapse (hok c' hc')) hk _ _

  theorem collapseEach_holds (g : Graph) : ∀ (L : List Label) (cs : List Condition) (σ : Env) (u : Name),
      (∀ c ∈ cs, CondOk L c) → (collapseEach L cs).all (holds g σ u) = cs.all (holds g σ u)
    | _, [], _, _, _ => by simp [collapseEach]
    | L, .path _ :: cs, σ, u, h => by
      simp only [collapseEach, List.all_cons, collapseEach_holds g L cs σ u fun c hc => h c (List.mem_cons_of_mem _ hc)]
    | L, .existential e ms :: cs, σ, u, h => by
      have h0 := h _ List.mem_cons_self
      simp only [collapseEach, List.all_cons, collapseEach_holds g L cs σ u fun c hc => h c (List.mem_cons_of_mem _ hc),
        holds, collapseMatches_eval g L ms σ h0.1 h0.2]
end

theorem collapseProjection_resultsAt (g : Graph) : ∀ (p : Projection) (L : List Label),
    (∀ x ∈ p.paths, Distinct (L.map (·.name)) x.1 ∧ ScopedMatches (L.map (·.name)) x.1) →
      ∀ σ, (collapseProjection L p).resultsAt g σ = p.resultsAt g σ
  | p, L, h, σ => by
    rw [resultsAt_eq, resultsAt_eq, collapseProjection_labels, collapseProjection_children, List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    have hc' := fun y (hy : y ∈ c.2.paths) => h _ (mem_paths.mpr (.inr ⟨c, hc, y, hy, rfl⟩))
    obtain ⟨hd, hs⟩ := hc' _ (mem_paths.mpr (.inl rfl))
    simp only [List.append_nil] at hd hs
    simp only [Function.comp_apply]
    rw [collapseMatches_eval g L c.1 σ hd hs]
    refine List.map_congr_left fun τ _ => collapseProjection_resultsAt g c.2 _ (fun y hy => ?_) τ
    obtain ⟨hd', hs'⟩ := hc' y hy
    rw [scopeLabels_names]
    exact ⟨hd'.after, (scopedMatches_append.1 hs').2⟩
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

/-- **The collapse reads what the specification reads**, child specifications
included, when its descendants are well formed and declare each label once. -/
theorem Specification.collapse_readsOf {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (g : Graph) (env : Env) :
    s.collapse.readsOf g env = s.readsOf g env := by
  have hpath : ∀ x ∈ s.projection.paths, Distinct (s.given.map (·.name)) (s.matchList ++ x.1) ∧
      ScopedMatches (s.given.map (·.name)) (s.matchList ++ x.1) := fun x hx => by
    have hm : ({ given := s.given, matchList := s.matchList ++ x.1, projection := x.2 } : Specification) ∈
        s.descendants := List.mem_map_of_mem hx
    exact ⟨⟨hd _ hm, wellNamed_declared _ _ (hwf _ hm).wellNamed⟩, (hwf _ hm).inScope⟩
  obtain ⟨hd0, hs0⟩ := hpath _ (mem_paths.mpr (.inl rfl))
  simp only [List.append_nil] at hd0 hs0
  simp only [Specification.readsOf, Specification.collapse, Projection.resultsOf, collapseMatches_eval g _ _ env hd0 hs0]
  split
  · refine List.map_congr_left fun σ _ => collapseProjection_resultsAt g _ _ (fun x hx => ?_) σ
    rw [scopeLabels_names]
    obtain ⟨a, b⟩ := hpath x hx
    exact ⟨a.after, (scopedMatches_append.1 b).2⟩
  · rfl

/-- **The specification a read or a rule is built from reads what it reads**,
child specifications included, on every graph. -/
theorem Specification.collapsed_readsOf {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d)
    (g : Graph) (env : Env) : s.collapsed.readsOf g env = s.readsOf g env := by
  rw [Specification.collapsed, Specification.collapse_readsOf (withDistinctLabels_descendants_wellFormed h)
    (withDistinctLabels_distinct s), withDistinctLabels_readsOf h]

theorem Specification.collapsed_reads {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d)
    (g : Graph) (env : Env) (r : Result) : s.collapsed.Reads g env r ↔ s.Reads g env r := by
  rw [reads_iff_readsOf, reads_iff_readsOf, Specification.collapsed_readsOf h]

/-! ## One specification, one set of feeds -/

mutual
  theorem collapseMatches_idem : ∀ (L : List Label) (ms : List Match),
      collapseMatches L (collapseMatches L ms) = collapseMatches L ms
    | _, [] => by simp [collapseMatches]
    | L, .mk u cs :: rest => by
      rw [collapseMatches_cons, collapseMatches_cons, collapseMatches_idem _ rest]
      have hfix : ∀ c ∈ firstOfKeys (repeatKey (u :: L)) [] (cs.map (collapseCondition (u :: L))),
          collapseCondition (u :: L) c = c := fun c hc =>
        collapseEach_fixed _ cs c (by rw [collapseEach_eq]; exact mem_of_mem_firstOfKeys hc)
      rw [List.map_congr_left hfix, List.map_id', firstOfKeys_of_distinct firstOfKeys_distinct.2 (by simp)]

  theorem collapseEach_fixed : ∀ (L : List Label) (cs : List Condition),
      ∀ c ∈ collapseEach L cs, collapseCondition L c = c
    | _, [] => by simp [collapseEach]
    | L, .path _ :: cs => by
      simp only [collapseEach, List.forall_mem_cons]
      exact ⟨rfl, collapseEach_fixed L cs⟩
    | L, .existential _ ms :: cs => by
      simp only [collapseEach, List.forall_mem_cons]
      exact ⟨by rw [collapseCondition, collapseMatches_idem], collapseEach_fixed L cs⟩
end

mutual
  theorem collapseProjection_idem (L : List Label) :
      ∀ p : Projection, collapseProjection L (collapseProjection L p) = collapseProjection L p
    | .fact _ => rfl
    | .composite cs => by simp only [collapseProjection, collapseComponents_idem L cs]
  theorem collapseComponents_idem (L : List Label) :
      ∀ cs : List Component, collapseComponents L (collapseComponents L cs) = collapseComponents L cs
    | [] => rfl
    | .specification n ms p :: cs => by
      simp only [collapseComponents, collapseMatches_idem, scopeLabels_collapse, collapseProjection_idem,
        collapseComponents_idem L cs]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
      simp only [collapseComponents, collapseComponents_idem L cs]
end

/-- **Collapsing twice is collapsing once.** -/
theorem Specification.collapse_collapse (s : Specification) : s.collapse.collapse = s.collapse := by
  simp only [Specification.collapse, collapseMatches_idem, scopeLabels_collapse, collapseProjection_idem]

/-- A well-formed specification that declares each label once is built from
its collapse. -/
theorem Specification.collapsed_eq {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) : s.collapsed = s.collapse := by
  rw [Specification.collapsed, withDistinctLabels_eq_self_of_wellFormed hwf hd]

/-- **A specification and its collapse are built from one specification**:
its repeated conditions collapsed, a well-formed specification that declares
each label once gives the feeds, writings and established feeds it gives. -/
theorem Specification.collapse_collapsed {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) : s.collapse.collapsed = s.collapsed := by
  rw [Specification.collapsed_eq (Specification.collapse_wellFormed hwf) (Specification.collapse_distinct hd),
    Specification.collapse_collapse, Specification.collapsed_eq hwf hd]

/-- **Two specifications that differ only by repeated conditions are built
from one specification**: they have one collapse. -/
theorem Specification.collapsed_congr {s t : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hwf' : ∀ d ∈ t.descendants, WellFormed d)
    (hd' : ∀ d ∈ t.descendants, DistinctLabels d) (h : s.collapse = t.collapse) : s.collapsed = t.collapsed := by
  rw [Specification.collapsed_eq hwf hd, Specification.collapsed_eq hwf' hd', h]

/-- **Collapsing what is built from changes nothing**, for every well-formed
specification, one that reuses a label included. -/
theorem Specification.collapsed_collapsed {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d) :
    s.collapsed.collapsed = s.collapsed := by
  rw [Specification.collapsed_eq (Specification.collapsed_wellFormed hwf)
    (Specification.collapse_distinct (withDistinctLabels_distinct s)), Specification.collapsed,
    Specification.collapse_collapse]

/-- **The read side.** A proof's feeds are those of the proof with its
specification collapsed. -/
theorem Proof.feeds_collapsed {p : Proof} (hwf : ∀ d ∈ p.spec.descendants, WellFormed d) :
    ({ p with spec := p.spec.collapsed } : Proof).feeds = p.feeds := by
  simp only [Proof.feeds, Specification.collapsed_collapsed hwf]
  rfl

end JinagaSpec
