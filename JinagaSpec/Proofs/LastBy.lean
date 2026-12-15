import JinagaSpec.Proofs.Relabel
import JinagaSpec.Chain

/-!
# Moving the conditions a predicate selects last

`lastIn p` (`Chain.lean`) rewrites each match's conditions, at every depth,
with those `p` selects after the others. It serves two forms: each match's
positive conditions moved last (`Specification.positivesLast`, T2,
`Proofs/PositivesLast.lean`) and each match's purge conditions moved first
(`Specification.purgeOrdered`, T19, `Proofs/Purge.lean`). Whatever `p`
selects, the rewritten specification reads what the specification reads
(`lastBy_reads`) and keeps what the cut theorems assume: well formed, rooted
and scoped as before.
-/

namespace JinagaSpec

section
variable (p : Label → Condition → Bool)

theorem lastIn_nil : lastIn p [] = [] := by rw [lastIn]
theorem lastIn_mk (u : Label) (cs : List Condition) (rest : List Match) :
    lastIn p (.mk u cs :: rest) = .mk u ((lastEach p cs).filter (!p u ·) ++ (lastEach p cs).filter (p u)) :: lastIn p rest := by
  rw [lastIn]
theorem lastEach_nil : lastEach p [] = [] := by rw [lastEach]
theorem lastEach_path (pc : PathCondition) (cs : List Condition) : lastEach p (.path pc :: cs) = .path pc :: lastEach p cs := by
  rw [lastEach]
theorem lastEach_existential (e : Bool) (ms : List Match) (cs : List Condition) :
    lastEach p (.existential e ms :: cs) = .existential e (lastIn p ms) :: lastEach p cs := by rw [lastEach]
theorem lastProjection_fact (l : Name) : lastProjection p (.fact l) = .fact l := by rw [lastProjection]
theorem lastProjection_composite (cs : List Component) : lastProjection p (.composite cs) = .composite (lastComponents p cs) := by
  rw [lastProjection]
theorem lastComponents_nil : lastComponents p [] = [] := by rw [lastComponents]
theorem lastComponents_specification (n : Name) (ms : List Match) (q : Projection) (cs : List Component) :
    lastComponents p (.specification n ms q :: cs) = .specification n (lastIn p ms) (lastProjection p q) :: lastComponents p cs := by
  rw [lastComponents]

/-- One condition with the matches of its level, if it has one, made so. -/
def lastCond : Condition → Condition
  | .path pc => .path pc
  | .existential e ms => .existential e (lastIn p ms)

/-- A match's conditions' levels made so, then those `p` selects moved last. -/
abbrev lastMatch (m : Match) : Match :=
  .mk m.unknown ((m.conditions.map (lastCond p)).filter (!p m.unknown ·) ++ (m.conditions.map (lastCond p)).filter (p m.unknown))

theorem lastEach_eq_map : ∀ cs : List Condition, lastEach p cs = cs.map (lastCond p)
  | [] => lastEach_nil p
  | .path pc :: cs => by rw [lastEach_path, lastEach_eq_map cs]; rfl
  | .existential e ms :: cs => by rw [lastEach_existential, lastEach_eq_map cs]; rfl

theorem lastIn_cons (m : Match) (rest : List Match) : lastIn p (m :: rest) = lastMatch p m :: lastIn p rest := by
  cases m; rw [lastIn_mk, lastEach_eq_map]; rfl

theorem lastIn_eq_map : ∀ ms : List Match, lastIn p ms = ms.map (lastMatch p)
  | [] => lastIn_nil p
  | m :: rest => by rw [lastIn_cons, lastIn_eq_map rest]; rfl

theorem lastIn_append (a b : List Match) : lastIn p (a ++ b) = lastIn p a ++ lastIn p b := by
  simp [lastIn_eq_map]

theorem lastIn_names (ms : List Match) : (lastIn p ms).map (·.unknown.name) = ms.map (·.unknown.name) := by
  simp [lastIn_eq_map]

theorem lastProjection_children (q : Projection) :
    (lastProjection p q).children = q.children.map fun c => (lastIn p c.1, lastProjection p c.2) := by
  cases q with
  | fact => simp [lastProjection_fact, Projection.children]
  | composite cs =>
    rw [lastProjection_composite]; simp only [Projection.children]
    induction cs with
    | nil => simp [lastComponents_nil]
    | cons c cs ih => cases c <;> simp [lastComponents, ih]

theorem lastProjection_labels (q : Projection) : (lastProjection p q).labels = q.labels := by
  cases q with
  | fact => rfl
  | composite cs =>
    rw [lastProjection_composite]; simp only [Projection.labels]
    induction cs with
    | nil => simp [lastComponents_nil]
    | cons c cs ih => cases c <;> simp [lastComponents, ih, Component.labels]

theorem forall_partition {α : Type} {q : α → Bool} {l : List α} {Q : α → Prop} :
    (∀ x ∈ l.filter (!q ·) ++ l.filter q, Q x) ↔ ∀ x ∈ l, Q x :=
  forall_congr' fun _ => imp_congr_left (List.perm_append_comm.trans (List.filter_append_perm q l)).mem_iff

/-! ## It reads what the specification reads -/

theorem filter_last_perm (q : Condition → Bool) (l : List Condition) : (l.filter (!q ·) ++ l.filter q).Perm l :=
  List.perm_append_comm.trans (List.filter_append_perm q l)

mutual
  theorem lastIn_eval (g : Graph) : ∀ (env : Env) (ms : List Match), evalMatches g env (lastIn p ms) = evalMatches g env ms
    | _, [] => by rw [lastIn_nil]
    | env, .mk u cs :: ms => by
      rw [lastIn_mk, evalMatches, evalMatches]
      refine flatMap_congr fun f _ => ?_
      dsimp only
      rw [allHold_eq_all, (filter_last_perm _ _).all_eq, ← allHold_eq_all, lastEach_allHold g _ u.name cs, lastIn_eval g _ ms]

  theorem lastEach_allHold (g : Graph) :
      ∀ (σ : Env) (v : Name) (cs : List Condition), allHold g σ v (lastEach p cs) = allHold g σ v cs
    | _, _, [] => by rw [lastEach_nil]
    | σ, v, .path pc :: cs => by rw [lastEach_path, allHold, allHold, lastEach_allHold g]
    | σ, v, .existential e ms :: cs => by
      rw [lastEach_existential, allHold, allHold, lastEach_allHold g, holds, holds, lastIn_eval g]
end

/-- **Moving conditions last reads what the specification reads.** -/
theorem lastBy_reads (s : Specification) (G : Graph) (env : Env) (r : Result) :
    (s.lastBy p).Reads G env r ↔ s.Reads G env r := by
  simp only [Specification.Reads, Specification.lastBy, Projection.Reads, lastIn_eval]
  exact and_congr_right fun _ => exists_congr fun σ => and_congr_right fun _ =>
    readsAt_map (Q := fun _ => True) (fun (_ : Unit) => lastProjection p) (fun _ => lastIn p)
      (fun _ _ => ()) (fun _ => lastProjection_labels p) (fun _ => lastProjection_children p)
      (fun _ _ _ _ _ _ => by rw [lastIn_eval]) _ () [] σ r fun _ _ => trivial

/-! ## It keeps what the cut theorems assume -/

mutual
  theorem lastIn_scoped : ∀ (A : List Name) (ms : List Match), ScopedMatches A (lastIn p ms) ↔ ScopedMatches A ms
    | _, [] => by rw [lastIn_nil]
    | A, .mk u cs :: ms => by
      rw [lastIn_mk, ScopedMatches, ScopedMatches, scopedConditions_iff, forall_partition,
        ← scopedConditions_iff, lastEach_scoped, lastIn_scoped _ ms]

  theorem lastEach_scoped : ∀ {i o : List Name} (cs : List Condition), ScopedConditions i o (lastEach p cs) ↔ ScopedConditions i o cs
    | _, _, [] => by rw [lastEach_nil]
    | _, _, .path _ :: cs => by rw [lastEach_path, ScopedConditions, ScopedConditions, lastEach_scoped cs]
    | _, _, .existential _ ms :: cs => by
      rw [lastEach_existential, ScopedConditions, ScopedConditions, lastEach_scoped cs, ScopedCondition,
        ScopedCondition, lastIn_scoped _ ms]
end

mutual
  theorem lastIn_wellNamed : ∀ (A : List Name) (ms : List Match), WellNamedMatches A (lastIn p ms) ↔ WellNamedMatches A ms
    | _, [] => by rw [lastIn_nil]
    | A, .mk u cs :: ms => by
      rw [lastIn_mk, WellNamedMatches, WellNamedMatches, wellNamedConditions_iff, forall_partition,
        ← wellNamedConditions_iff, lastEach_wellNamed, lastIn_wellNamed _ ms]

  theorem lastEach_wellNamed : ∀ {i : List Name} (cs : List Condition), WellNamedConditions i (lastEach p cs) ↔ WellNamedConditions i cs
    | _, [] => by rw [lastEach_nil]
    | _, .path _ :: cs => by rw [lastEach_path, WellNamedConditions, WellNamedConditions, lastEach_wellNamed cs]
    | _, .existential _ ms :: cs => by
      rw [lastEach_existential, WellNamedConditions, WellNamedConditions, lastEach_wellNamed cs,
        WellNamedCondition, WellNamedCondition, lastIn_wellNamed _ ms]
end

theorem lastEach_filterPath : ∀ cs : List Condition, (lastEach p cs).filter (·.isPath) = cs.filter (·.isPath)
  | [] => by rw [lastEach_nil]
  | .path _ :: cs => by rw [lastEach_path, List.filter_cons, List.filter_cons, lastEach_filterPath cs]
  | .existential _ _ :: cs => by
    rw [lastEach_existential, List.filter_cons, List.filter_cons, lastEach_filterPath cs]; rfl

mutual
  theorem lastIn_rooted : ∀ ms : List Match, RootedMatches (lastIn p ms) ↔ RootedMatches ms
    | [] => by rw [lastIn_nil]
    | .mk u cs :: ms => by
      rw [lastIn_mk, RootedMatches, RootedMatches, rootedConditions_iff, forall_partition,
        ← rootedConditions_iff, lastEach_rooted, lastIn_rooted ms]
      refine and_congr_left fun _ => ?_
      simpa [List.mem_filter, (filter_last_perm _ _).mem_iff] using
        congrArg (∃ c, c ∈ ·) (lastEach_filterPath p cs)

  theorem lastEach_rooted : ∀ cs : List Condition, RootedConditions (lastEach p cs) ↔ RootedConditions cs
    | [] => by rw [lastEach_nil]
    | .path _ :: cs => by rw [lastEach_path, RootedConditions, RootedConditions, lastEach_rooted cs]
    | .existential _ ms :: cs => by
      rw [lastEach_existential, RootedConditions, RootedConditions, lastEach_rooted cs, lastIn_rooted ms]
end

theorem lastProjection_paths : ∀ (q : Projection) (x : List Match × Projection), x ∈ (lastProjection p q).paths →
      ∃ y ∈ q.paths, x = (lastIn p y.1, lastProjection p y.2)
  | q, x, h => by
    rcases mem_paths.1 h with rfl | ⟨c, hc, y, hy, rfl⟩
    · exact ⟨([], q), mem_paths.2 (.inl rfl), by simp [lastIn_nil]⟩
    · rw [lastProjection_children] at hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
      have := Projection.sizeOf_children hc0
      obtain ⟨z, hz, rfl⟩ := lastProjection_paths c0.2 y hy
      exact ⟨(c0.1 ++ z.1, z.2), mem_paths.2 (.inr ⟨c0, hc0, z, hz, rfl⟩), by simp [lastIn_append]⟩
termination_by q => sizeOf q

theorem lastBy_descendants {s d' : Specification} (h : d' ∈ (s.lastBy p).descendants) :
    ∃ d ∈ s.descendants, d' = d.lastBy p := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  obtain ⟨y, hy, rfl⟩ := lastProjection_paths p _ x hx
  exact ⟨_, List.mem_map_of_mem hy, by simp [Specification.lastBy, lastIn_append]⟩

theorem lastBy_wellFormed {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d) :
    ∀ d ∈ (s.lastBy p).descendants, WellFormed d := fun d' hd' => by
  obtain ⟨d, hd, rfl⟩ := lastBy_descendants p hd'
  have w := h d hd
  refine ⟨w.givensOrdinary, (lastIn_scoped p _ _).2 w.inScope, (lastIn_wellNamed p _ _).2 w.wellNamed, fun x hx => ?_⟩
  simp only [Specification.lastBy, lastProjection_labels, lastIn_names] at hx ⊢
  exact w.projected x hx

theorem lastBy_rooted {s : Specification} (h : ∀ d ∈ s.descendants, RootedMatches d.matchList) :
    ∀ d ∈ (s.lastBy p).descendants, RootedMatches d.matchList := fun d' hd' => by
  obtain ⟨d, hd, rfl⟩ := lastBy_descendants p hd'
  exact (lastIn_rooted p _).2 (h d hd)

end

/-! ## Selecting every condition moves none -/

section
variable {p : Label → Condition → Bool}

mutual
  theorem lastIn_of_all (h : ∀ u c, p u c = true) : ∀ ms : List Match, lastIn p ms = ms
    | [] => lastIn_nil p
    | .mk u cs :: ms => by
      rw [lastIn_mk, lastEach_of_all h cs, lastIn_of_all h ms, List.filter_eq_nil_iff.2 (by simp [h]),
        List.filter_eq_self.2 (by simp [h]), List.nil_append]

  theorem lastEach_of_all (h : ∀ u c, p u c = true) : ∀ cs : List Condition, lastEach p cs = cs
    | [] => lastEach_nil p
    | .path _ :: cs => by rw [lastEach_path, lastEach_of_all h cs]
    | .existential _ ms :: cs => by rw [lastEach_existential, lastIn_of_all h ms, lastEach_of_all h cs]
end

mutual
  theorem lastProjection_of_all (h : ∀ u c, p u c = true) : ∀ q : Projection, lastProjection p q = q
    | .fact _ => lastProjection_fact p _
    | .composite cs => by rw [lastProjection_composite, lastComponents_of_all h cs]

  theorem lastComponents_of_all (h : ∀ u c, p u c = true) : ∀ cs : List Component, lastComponents p cs = cs
    | [] => lastComponents_nil p
    | .specification _ ms q :: cs => by
      rw [lastComponents_specification, lastIn_of_all h ms, lastProjection_of_all h q, lastComponents_of_all h cs]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by simp only [lastComponents, lastComponents_of_all h cs]
end

theorem lastBy_of_all (h : ∀ u c, p u c = true) (s : Specification) : s.lastBy p = s := by
  simp [Specification.lastBy, lastIn_of_all h, lastProjection_of_all h]

end

end JinagaSpec
