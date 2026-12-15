import JinagaSpec.Purge
import JinagaSpec.Proofs.Grant

/-!
# Cut G under purge conditions (jinaga-spec#165 T19)

`Specification.feedsUnder` walks each match's purge conditions first
(`Specification.purgeOrdered`) and cuts with each guarding the other
conditions on its match. Walking them first changes nothing a read
reads (`purgeOrdered_reads`): each match keeps its conditions, in another
order.
-/

namespace JinagaSpec

theorem all_partition {α : Type} (p f : α → Bool) (l : List α) :
    (l.filter p ++ l.filter (!p ·)).all f = l.all f := by
  rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, List.mem_append, List.mem_filter]
  exact ⟨fun h x hx => by cases hp : p x <;> simp_all, fun h x hx => by rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> exact h x hx⟩

theorem mem_partition {α : Type} {p : α → Bool} {l : List α} {x : α} :
    x ∈ l.filter p ++ l.filter (!p ·) ↔ x ∈ l := by
  simp only [List.mem_append, List.mem_filter]; cases p x <;> simp

theorem forall_partition {α : Type} {p : α → Bool} {l : List α} {Q : α → Prop} :
    (∀ x ∈ l.filter p ++ l.filter (!p ·), Q x) ↔ ∀ x ∈ l, Q x :=
  forall_congr' fun _ => imp_congr_left mem_partition

mutual
  theorem purgeFirst_eval (g : Graph) (pcs : List PurgeCondition) :
      ∀ (env : Env) (ms : List Match), evalMatches g env (purgeFirstMatches pcs ms) = evalMatches g env ms
    | _, [] => by rw [purgeFirstMatches]
    | env, .mk u cs :: ms => by
      rw [purgeFirstMatches, evalMatches, evalMatches]
      refine flatMap_congr fun f _ => ?_
      dsimp only
      rw [allHold_eq_all, all_partition, ← allHold_eq_all, purgeFirst_allHold g pcs _ u.name cs, purgeFirst_eval g pcs _ ms]

  theorem purgeFirst_allHold (g : Graph) (pcs : List PurgeCondition) :
      ∀ (σ : Env) (v : Name) (cs : List Condition), allHold g σ v (purgeFirstConditions pcs cs) = allHold g σ v cs
    | _, _, [] => by rw [purgeFirstConditions]
    | σ, v, .path pc :: cs => by rw [purgeFirstConditions, allHold, allHold, purgeFirst_allHold g pcs]
    | σ, v, .existential e ms :: cs => by
      rw [purgeFirstConditions, allHold, allHold, purgeFirst_allHold g pcs, holds, holds, purgeFirst_eval g pcs]
end

theorem purgeFirst_children (pcs : List PurgeCondition) : ∀ cs : List Component,
    (purgeFirstComponents pcs cs).filterMap (fun
      | .specification _ ms p => some (ms, p)
      | .fact .. | .field .. | .hash .. => none) =
    (cs.filterMap fun
      | .specification _ ms p => some (ms, p)
      | .fact .. | .field .. | .hash .. => none).map fun c => (purgeFirstMatches pcs c.1, purgeFirstProjection pcs c.2)
  | [] => by simp [purgeFirstComponents]
  | c :: cs => by cases c <;> simp [purgeFirstComponents, purgeFirst_children pcs cs]

theorem purgeFirst_labels (pcs : List PurgeCondition) (p : Projection) : (purgeFirstProjection pcs p).labels = p.labels := by
  cases p with
  | fact => rfl
  | composite cs =>
    simp only [purgeFirstProjection, Projection.labels]
    induction cs with
    | nil => simp [purgeFirstComponents]
    | cons c cs ih => cases c <;> simp [purgeFirstComponents, ih, Component.labels]

theorem purgeFirst_children' (pcs : List PurgeCondition) (p : Projection) : (purgeFirstProjection pcs p).children =
    p.children.map fun c => (purgeFirstMatches pcs c.1, purgeFirstProjection pcs c.2) := by
  cases p with
  | fact => simp [purgeFirstProjection, Projection.children]
  | composite cs => simp only [purgeFirstProjection, Projection.children]; exact purgeFirst_children pcs cs

/-- **Walking each match's purge conditions first reads what the
specification reads.** -/
theorem purgeOrdered_reads (pcs : List PurgeCondition) (s : Specification) (G : Graph) (env : Env) (r : Result) :
    (s.purgeOrdered pcs).Reads G env r ↔ s.Reads G env r := by
  simp only [Specification.Reads, Specification.purgeOrdered, Projection.Reads, purgeFirst_eval]
  exact and_congr_right fun _ => exists_congr fun σ => and_congr_right fun _ =>
    readsAt_map (Q := fun _ => True) (fun (_ : Unit) => purgeFirstProjection pcs) (fun _ => purgeFirstMatches pcs)
      (fun _ _ => ()) (fun _ => purgeFirst_labels pcs) (fun _ => purgeFirst_children' pcs)
      (fun _ _ _ _ _ _ => by rw [purgeFirst_eval]) _ () [] σ r fun _ _ => trivial

/-! ## Walking purge conditions first keeps what the cut theorems assume -/

theorem purgeFirst_append (pcs : List PurgeCondition) :
    ∀ a b : List Match, purgeFirstMatches pcs (a ++ b) = purgeFirstMatches pcs a ++ purgeFirstMatches pcs b
  | [], _ => by simp [purgeFirstMatches]
  | .mk _ _ :: a, b => by simp [purgeFirstMatches, purgeFirst_append pcs a b]

theorem purgeFirst_names (pcs : List PurgeCondition) :
    ∀ ms : List Match, (purgeFirstMatches pcs ms).map (·.unknown.name) = ms.map (·.unknown.name)
  | [] => by simp [purgeFirstMatches]
  | .mk _ _ :: ms => by simp [purgeFirstMatches, purgeFirst_names pcs ms]

mutual
  theorem purgeFirst_scoped (pcs : List PurgeCondition) :
      ∀ (A : List Name) (ms : List Match), ScopedMatches A (purgeFirstMatches pcs ms) ↔ ScopedMatches A ms
    | _, [] => by rw [purgeFirstMatches]
    | A, .mk u cs :: ms => by
      rw [purgeFirstMatches, ScopedMatches, ScopedMatches, scopedConditions_iff, forall_partition,
        ← scopedConditions_iff, purgeFirst_scopedC pcs, purgeFirst_scoped pcs _ ms]

  theorem purgeFirst_scopedC (pcs : List PurgeCondition) :
      ∀ {i o : List Name} (cs : List Condition), ScopedConditions i o (purgeFirstConditions pcs cs) ↔ ScopedConditions i o cs
    | _, _, [] => by rw [purgeFirstConditions]
    | _, _, .path _ :: cs => by rw [purgeFirstConditions, ScopedConditions, ScopedConditions, purgeFirst_scopedC pcs cs]
    | _, _, .existential _ ms :: cs => by
      rw [purgeFirstConditions, ScopedConditions, ScopedConditions, purgeFirst_scopedC pcs cs, ScopedCondition,
        ScopedCondition, purgeFirst_scoped pcs _ ms]
end

mutual
  theorem purgeFirst_wellNamed (pcs : List PurgeCondition) :
      ∀ (A : List Name) (ms : List Match), WellNamedMatches A (purgeFirstMatches pcs ms) ↔ WellNamedMatches A ms
    | _, [] => by rw [purgeFirstMatches]
    | A, .mk u cs :: ms => by
      rw [purgeFirstMatches, WellNamedMatches, WellNamedMatches, wellNamedConditions_iff, forall_partition,
        ← wellNamedConditions_iff, purgeFirst_wellNamedC pcs, purgeFirst_wellNamed pcs _ ms]

  theorem purgeFirst_wellNamedC (pcs : List PurgeCondition) :
      ∀ {i : List Name} (cs : List Condition), WellNamedConditions i (purgeFirstConditions pcs cs) ↔ WellNamedConditions i cs
    | _, [] => by rw [purgeFirstConditions]
    | _, .path _ :: cs => by rw [purgeFirstConditions, WellNamedConditions, WellNamedConditions, purgeFirst_wellNamedC pcs cs]
    | _, .existential _ ms :: cs => by
      rw [purgeFirstConditions, WellNamedConditions, WellNamedConditions, purgeFirst_wellNamedC pcs cs,
        WellNamedCondition, WellNamedCondition, purgeFirst_wellNamed pcs _ ms]
end

theorem purgeFirst_path (pcs : List PurgeCondition) :
    ∀ (cs : List Condition) (c : Condition), c ∈ purgeFirstConditions pcs cs → c.isPath = true → ∃ c ∈ cs, c.isPath = true
  | [], _, h, _ => by simp [purgeFirstConditions] at h
  | .path pc :: _, _, _, _ => ⟨.path pc, .head _, rfl⟩
  | .existential _ _ :: cs, c, h, hp => by
    rw [purgeFirstConditions] at h
    rcases List.mem_cons.1 h with rfl | h
    · simp [Condition.isPath] at hp
    · obtain ⟨c', hc', hp'⟩ := purgeFirst_path pcs cs c h hp; exact ⟨c', .tail _ hc', hp'⟩

theorem purgeFirst_path' (pcs : List PurgeCondition) :
    ∀ (cs : List Condition) (c : Condition), c ∈ cs → c.isPath = true → c ∈ purgeFirstConditions pcs cs ∧ c.isPath = true
  | [], _, h, _ => nomatch h
  | .path pc :: cs, c, h, hp => by
    rw [purgeFirstConditions]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨.head _, hp⟩
    · exact ⟨.tail _ (purgeFirst_path' pcs cs c h hp).1, hp⟩
  | .existential _ _ :: cs, c, h, hp => by
    rw [purgeFirstConditions]
    rcases List.mem_cons.1 h with rfl | h
    · simp [Condition.isPath] at hp
    · exact ⟨.tail _ (purgeFirst_path' pcs cs c h hp).1, hp⟩

mutual
  theorem purgeFirst_rooted (pcs : List PurgeCondition) :
      ∀ ms : List Match, RootedMatches (purgeFirstMatches pcs ms) ↔ RootedMatches ms
    | [] => by rw [purgeFirstMatches]
    | .mk u cs :: ms => by
      rw [purgeFirstMatches, RootedMatches, RootedMatches, rootedConditions_iff, forall_partition,
        ← rootedConditions_iff, purgeFirst_rootedC pcs, purgeFirst_rooted pcs ms]
      refine and_congr_left fun _ => ⟨fun ⟨c, hc, hp⟩ => ?_, fun ⟨c, hc, hp⟩ => ?_⟩
      · exact purgeFirst_path pcs cs c (mem_partition.1 hc) hp
      · exact ⟨_, mem_partition.2 (purgeFirst_path' pcs cs c hc hp).1, (purgeFirst_path' pcs cs c hc hp).2⟩

  theorem purgeFirst_rootedC (pcs : List PurgeCondition) :
      ∀ cs : List Condition, RootedConditions (purgeFirstConditions pcs cs) ↔ RootedConditions cs
    | [] => by rw [purgeFirstConditions]
    | .path _ :: cs => by rw [purgeFirstConditions, RootedConditions, RootedConditions, purgeFirst_rootedC pcs cs]
    | .existential _ ms :: cs => by
      rw [purgeFirstConditions, RootedConditions, RootedConditions, purgeFirst_rootedC pcs cs, purgeFirst_rooted pcs ms]
end

mutual
  theorem purgeFirst_nil : ∀ ms : List Match, purgeFirstMatches [] ms = ms
    | [] => by rw [purgeFirstMatches]
    | .mk u cs :: ms => by
      have h : ∀ c : Condition, c.isPurgeOn [] u = false := fun c => by
        cases c with
        | path => rfl
        | existential e _ => cases e <;> rfl
      simp [purgeFirstMatches, purgeFirstC_nil cs, purgeFirst_nil ms, h]
      rw [List.filter_eq_nil_iff.2 (by simp), List.filter_eq_self.2 (by simp), List.nil_append]

  theorem purgeFirstC_nil : ∀ cs : List Condition, purgeFirstConditions [] cs = cs
    | [] => by rw [purgeFirstConditions]
    | .path _ :: cs => by rw [purgeFirstConditions, purgeFirstC_nil cs]
    | .existential _ ms :: cs => by rw [purgeFirstConditions, purgeFirstC_nil cs, purgeFirst_nil ms]
end

mutual
  theorem purgeFirstP_nil : ∀ p : Projection, purgeFirstProjection [] p = p
    | .fact _ => by rw [purgeFirstProjection]
    | .composite cs => by rw [purgeFirstProjection, purgeFirstComponents_nil cs]

  theorem purgeFirstComponents_nil : ∀ cs : List Component, purgeFirstComponents [] cs = cs
    | [] => by rw [purgeFirstComponents]
    | .specification _ ms p :: cs => by
      rw [purgeFirstComponents, purgeFirst_nil ms, purgeFirstP_nil p, purgeFirstComponents_nil cs]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by simp [purgeFirstComponents, purgeFirstComponents_nil cs]
end

theorem purgeOrdered_nil (s : Specification) : s.purgeOrdered [] = s := by
  simp [Specification.purgeOrdered, purgeFirst_nil, purgeFirstP_nil]

theorem purgeFirst_paths (pcs : List PurgeCondition) :
    ∀ (p : Projection) (x : List Match × Projection), x ∈ (purgeFirstProjection pcs p).paths →
      ∃ y ∈ p.paths, x = (purgeFirstMatches pcs y.1, purgeFirstProjection pcs y.2)
  | p, x, h => by
    rcases mem_paths.1 h with rfl | ⟨c, hc, y, hy, rfl⟩
    · exact ⟨([], p), mem_paths.2 (.inl rfl), by simp [purgeFirstMatches]⟩
    · rw [purgeFirst_children'] at hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
      have := Projection.sizeOf_children hc0
      obtain ⟨z, hz, rfl⟩ := purgeFirst_paths pcs c0.2 y hy
      exact ⟨(c0.1 ++ z.1, z.2), mem_paths.2 (.inr ⟨c0, hc0, z, hz, rfl⟩), by simp [purgeFirst_append]⟩
termination_by p => sizeOf p

theorem purgeOrdered_descendants (pcs : List PurgeCondition) {s d' : Specification}
    (h : d' ∈ (s.purgeOrdered pcs).descendants) : ∃ d ∈ s.descendants, d' = d.purgeOrdered pcs := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  obtain ⟨y, hy, rfl⟩ := purgeFirst_paths pcs _ x hx
  exact ⟨_, List.mem_map_of_mem hy, by simp [Specification.purgeOrdered, purgeFirst_append]⟩

theorem purgeOrdered_wellFormed (pcs : List PurgeCondition) {s : Specification}
    (h : ∀ d ∈ s.descendants, WellFormed d) : ∀ d ∈ (s.purgeOrdered pcs).descendants, WellFormed d := fun d' hd' => by
  obtain ⟨d, hd, rfl⟩ := purgeOrdered_descendants pcs hd'
  have w := h d hd
  refine ⟨w.givensOrdinary, (purgeFirst_scoped pcs _ _).2 w.inScope, (purgeFirst_wellNamed pcs _ _).2 w.wellNamed,
    fun x hx => ?_⟩
  simp only [Specification.purgeOrdered, purgeFirst_labels, purgeFirst_names] at hx ⊢
  exact w.projected x hx

theorem purgeOrdered_rooted (pcs : List PurgeCondition) {s : Specification}
    (h : ∀ d ∈ s.descendants, RootedMatches d.matchList) :
    ∀ d ∈ (s.purgeOrdered pcs).descendants, RootedMatches d.matchList := fun d' hd' => by
  obtain ⟨d, hd, rfl⟩ := purgeOrdered_descendants pcs hd'
  exact (purgeFirst_rooted pcs _).2 (h d hd)

/-! ## Cut G under purge conditions: what cut G owes -/

section
variable {pcs : List PurgeCondition} {s : Specification}

/-- **Cut G under purge conditions covers**: a replica holding what its feeds
deliver reads what the replicator reads (`cutFeeds_cover_renamed`). -/
theorem feedsUnder_cover (hwf : ∀ d ∈ s.descendants, WellFormed d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    {g : Graph} {B : List Fact} (hf : Fresh g B) {env : Env} (henv : Settled B env)
    (hgiv : ∀ l ∈ s.given, g.has env l = true) (hdel : ∀ id ∈ deliver (s.feedsUnder pcs) (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r := fun r =>
  (purgeOrdered_reads pcs s g env r).symm.trans <| (cutFeeds_cover_renamed (dep := .grant _) nofun
    (purgeOrdered_wellFormed pcs hwf) (purgeOrdered_rooted pcs hr) hf henv hgiv hdel r).trans (purgeOrdered_reads pcs s _ env r)

/-- **Cut G under purge conditions has monotone cover**: convergence. -/
theorem feedsUnder_monotone (hwf : ∀ d ∈ s.descendants, WellFormed d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) :
    MonotoneCover s (s.feedsUnder pcs) :=
  .of_cover fun _ _ _ hf henv hgiv hdel => feedsUnder_cover hwf hr hf henv hgiv hdel

/-- **Each feed under purge conditions reads on the replica what it reads on
the replicator's graph**: the page (`cutFeeds_local`). -/
theorem feedsUnder_local (hwf : ∀ d ∈ s.descendants, WellFormed d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    {g : Graph} {B : List Fact} {env : Env} (hf : Fresh g B) (henv : Settled B env)
    (hdel : ∀ id ∈ deliver (s.feedsUnder pcs) (g ++ B) env, Outside B id) :
    ∀ f ∈ s.feedsUnder pcs, ∀ σ, σ ∈ evalMatches g env f.matchList ↔ σ ∈ evalMatches (g ++ B) env f.matchList :=
  cutFeeds_local (dep := .grant _) nofun (purgeOrdered_wellFormed pcs hwf) (purgeOrdered_rooted pcs hr) hf henv hdel

/-- **Feeds under purge conditions are canonical** (`cutFeeds_canonical`). -/
theorem feedsUnder_canonical (hwf : ∀ d ∈ s.descendants, WellFormed d) (hg : (s.given.map (·.name)).Nodup) :
    ∀ f ∈ s.feedsUnder pcs, f.canonical = true :=
  cutFeeds_canonical (dep := .grant _) nofun (withDistinctLabels_apart (purgeOrdered_wellFormed pcs hwf) hg)

/-- **Each feed under purge conditions binds each label once** (`cutFeeds_nodup`). -/
theorem feedsUnder_nodup (hwf : ∀ d ∈ s.descendants, WellFormed d) : ∀ f ∈ s.feedsUnder pcs, (names f.matchList).Nodup :=
  cutFeeds_nodup (dep := .grant _) nofun (withDistinctLabels_descendants_wellFormed (purgeOrdered_wellFormed pcs hwf))
    (withDistinctLabels_distinct _)

/-- **With no purge conditions, nothing changes**: cut G as production builds it. -/
theorem feedsUnder_nil (s : Specification) : s.feedsUnder [] = s.feeds := by
  have hk : ∀ w : Specification, w.purgeCtx [] = w.grantCtx := fun w => by
    simp [Specification.purgeCtx, Specification.purgeTags, Match.purgeNegatives, Specification.grantCtx]
  rw [Specification.feedsUnder, Specification.purgeForm, purgeOrdered_nil, hk]; rfl
end

/-! ## Purged facts are not in feeds -/

theorem purgeSpares_iff {t : Specification} {pg : List Name} {pcs : List PurgeCondition} {g : Graph} {env : Env}
    {r : FactId} : purgeSpares t pg pcs g env r = true ↔ ∀ φ ∈ t.permitted g env pg, g.purgeKeeps pcs r φ = true :=
  List.all_eq_true

/-- **Purged facts are not in feeds**: feeds that withhold what the form `t`
does not permit under the purge conditions `pg` names deliver nothing the
purge of `r` removes, where it spares what `t` permits, and deliver the same
from the purged graph. -/
theorem purge_withheld {t : Specification} {Fs : List Specification} {pg : List Name} (h : WithholdsP t Fs pg)
    {pcs : List PurgeCondition} {g : Graph} {env : Env} {r : FactId} (hs : purgeSpares t pg pcs g env r = true) :
    (∀ φ ∈ deliver Fs g env, g.purgeKeeps pcs r φ = true) ∧
      ∀ f ∈ Fs, ∀ φ, φ ∈ deliver [f] (g.purge pcs r) env ↔ φ ∈ deliver [f] g env :=
  ⟨fun φ hφ => purgeSpares_iff.1 hs φ ((h g env).1 φ hφ), (h g env).2 _ (purgeSpares_iff.1 hs)⟩

/-- **Cut G under purge conditions withholds purged facts**, where its check
passes (`withholdPChecks`, under the form's purge tags) and the purge spares
what the read permits. -/
theorem feedsUnder_purge {pcs : List PurgeCondition} {s : Specification}
    (h : withholdPChecks (s.purgeForm pcs) (s.feedsUnder pcs) ((s.purgeForm pcs).purgeTags pcs) = true)
    {g : Graph} {env : Env} {r : FactId} (hs : purgeSpares (s.purgeForm pcs) ((s.purgeForm pcs).purgeTags pcs) pcs g env r = true) :
    (∀ φ ∈ deliver (s.feedsUnder pcs) g env, g.purgeKeeps pcs r φ = true) ∧
      ∀ f ∈ s.feedsUnder pcs, ∀ φ, φ ∈ deliver [f] (g.purge pcs r) env ↔ φ ∈ deliver [f] g env :=
  purge_withheld (withholdsP_of_checks h) hs

end JinagaSpec
