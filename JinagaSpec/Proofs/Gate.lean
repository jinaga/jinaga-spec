import JinagaSpec.Gate
import JinagaSpec.Proofs.ChainFeeds
import JinagaSpec.Proofs.GivenConditions

/-!
# Conditions on a given, through a gate (jinaga-spec#165, T3)

* `read_gateGivenConditions`: naming the gate where the specification named
  its given keeps the rows a replica reads (`Specification.read`, the facts
  the projection names), with the hypotheses of `read_reduceGivenConditions`
  and no other. Child specifications' results are checked on the vectors,
  not proved.
* `gateChainErrors_nil_iff`, `isGateChain_iff`: the third tier's refusals are
  none exactly when the specification is, through its gate, a chain.
* `gate_tier`: the first tier's theorem on the gated specification, from
  the client's one check, `inGateTier`.
* `gateGivenConditions_plain`, `gateChain_of_chain`: a specification with no
  condition on a given is its own gate, so every chain is in the third tier.
* `gate_binds_given`: the gate has no fan-out. Every solution binds it to the
  given's own fact.
-/
namespace JinagaSpec

/-! ## Naming a label by another that is bound alike -/

/-- `σ` moves only labels of the scope `S`, and onto labels of `S`: a match
that declares a label not in scope is neither moved nor moved onto. -/
def MovesIn (σ : Name → Name) (S : List Name) : Prop := ∀ l, σ l ≠ l → l ∈ S ∧ σ l ∈ S

theorem MovesIn.cons {σ : Name → Name} {S : List Name} (h : MovesIn σ S) (u : Name) : MovesIn σ (u :: S) :=
  fun l hl => ⟨.tail _ (h l hl).1, .tail _ (h l hl).2⟩

/-- Binding a label not in scope keeps each label bound as its image. -/
theorem bind_invisible {σ : Name → Name} {S : List Name} (hm : MovesIn σ S) {u : Name} (hu : u ∉ S) {e : Env}
    (he : ∀ l, e (σ l) = e l) (f : FactId) : ∀ l, (e.bind u f) (σ l) = (e.bind u f) l := fun l => by
  by_cases hl : σ l = l
  · rw [hl]
  obtain ⟨h1, h2⟩ := hm l hl
  have : l ≠ u := fun h => hu (h ▸ h1)
  have : σ l ≠ u := fun h => hu (h ▸ h2)
  simp [Env.bind, *]

mutual
  /-- **Naming a label by another bound alike changes no solution**, of
  matches that declare no label in scope. -/
  theorem evalMatches_subst (gr : Graph) (σ : Name → Name) : ∀ (S : List Name) (ms : List Match) (e : Env),
      WellNamedMatches S ms → MovesIn σ S → (∀ l, e (σ l) = e l) →
      evalMatches gr e (relabelMatches σ ms) = evalMatches gr e ms
    | _, [], _, _, _, _ => by simp [relabelMatches]
    | S, .mk u cs :: rest, e, ⟨hu, _, hwc, hwr⟩, hm, he => by
      have hσu : σ u.name = u.name := Decidable.byContradiction fun h => hu (hm _ h).1
      simp only [relabelMatches, evalMatches, hσu]
      refine congrArg (fun F => List.flatMap F _) (funext fun f => ?_)
      have he' := bind_invisible hm hu he f.id
      rw [allHold_subst gr σ _ cs _ u.name hwc (hm.cons _) he', evalMatches_subst gr σ _ rest _ hwr (hm.cons _) he']

  theorem allHold_subst (gr : Graph) (σ : Name → Name) : ∀ (S : List Name) (cs : List Condition) (e : Env) (u : Name),
      WellNamedConditions S cs → MovesIn σ S → (∀ l, e (σ l) = e l) →
      allHold gr e u (relabelConditions σ cs) = allHold gr e u cs
    | _, [], _, _, _, _, _ => by simp [relabelConditions, allHold]
    | S, .path pc :: cs, e, u, ⟨_, hw⟩, hm, he => by
      simp only [relabelConditions, allHold, holds, PathCondition.holds, he, allHold_subst gr σ S cs e u hw hm he]
    | S, .existential b ms :: cs, e, u, ⟨hw1, hw⟩, hm, he => by
      simp only [relabelConditions, allHold, holds, evalMatches_subst gr σ S ms e hw1 hm he,
        allHold_subst gr σ S cs e u hw hm he]
end

theorem labels_relabelProjection (σ : Name → Name) : ∀ p, (relabelProjection σ p).labels = p.labels.map σ
  | .fact _ => rfl
  | .composite cs => by
    simp only [relabelProjection, Projection.labels]
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      cases c <;> simp [relabelComponents, Component.labels, ih]

/-! ## The gate reads the reduction's rows -/

/-- A path condition that walks no role holds only of the fact it names. -/
theorem holds_identity {gr : Graph} {e : Env} {u l : Name}
    (h : PathCondition.holds gr e u { rolesLeft := [], labelRight := l, rolesRight := [] } = true) : e u = e l := by
  unfold PathCondition.holds at h
  split at h
  · simp_all [Graph.walk]
  · simp at h

/-- **Naming the gate where the specification named its given keeps the rows
a replica reads**: the reduction's (`read_reduceGivenConditions`). -/
theorem read_gate_eq_reduce (c : ConditionedSpecification) (x : Name)
    (hwf : WellFormed (reduceGivenConditions x c)) (gr : Graph) (env : Env) :
    (gateGivenConditions x c).read gr env = (reduceGivenConditions x c).read gr env := by
  cases hfind : c.given.find? (!·.2.isEmpty) with
  | none => simp [gateGivenConditions, reduceGivenConditions, hfind]
  | some p =>
  obtain ⟨g0, gcs⟩ := p
  simp only [gateGivenConditions, reduceGivenConditions, hfind] at hwf ⊢
  obtain ⟨-, -, ⟨-, -, ⟨-, hwc⟩, hwm⟩, -⟩ := hwf
  have hmem := List.mem_of_find?_eq_some hfind
  have hg0 : g0.name ∈ x :: c.spec.given.map (·.name) := .tail _ (List.mem_map.2 ⟨g0, List.mem_map.2 ⟨_, hmem, rfl⟩, rfl⟩)
  have hm : MovesIn (substLabel g0.name x) (x :: c.spec.given.map (·.name)) := fun l hl => by
    unfold substLabel at hl ⊢; split at hl
    · subst_vars; exact ⟨hg0, by simp⟩
    · exact absurd rfl hl
  simp only [Specification.read, Specification.evaluate]
  congr 1
  simp only [evalMatches, List.map_flatMap]
  refine congrArg (fun F => List.flatMap F _) (funext fun f => ?_)
  simp only [allHold]
  cases hp : PathCondition.holds gr (env.bind x f.id) x { rolesLeft := [], labelRight := g0.name, rolesRight := [] }
  · simp [holds, hp]
  have hx := holds_identity hp
  have he : ∀ l, (env.bind x f.id) (substLabel g0.name x l) = (env.bind x f.id) l := fun l => by
    unfold substLabel; split <;> simp_all
  simp only [holds, hp, Bool.true_and, allHold_subst gr _ _ _ _ x hwc hm he,
    evalMatches_subst gr _ _ _ _ hwm hm he]
  split
  · refine List.map_congr_left fun e' he' => ?_
    rw [labels_relabelProjection, List.map_map]
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply]
    unfold substLabel
    split
    · subst_vars
      have hn : ∀ y ∈ x :: c.spec.given.map (·.name), y ∉ c.matchList.map (·.unknown.name) := fun y hy hy' =>
        wellNamed_declared _ _ hwm y ((names_sublist _).subset hy') hy
      rw [evalMatches_frame he' _ (hn _ (.head _)), evalMatches_frame he' _ (hn _ hg0), hx]
    · rfl
  · rfl

/-- **Naming the gate where the specification named its given keeps the rows
a replica reads**, with the hypotheses of `read_reduceGivenConditions` and no
other. Rows only: `Specification.read` reads the facts the projection names,
not its child specifications' results. -/
theorem read_gateGivenConditions (c : ConditionedSpecification) (x : Name)
    (hwf : WellFormed (reduceGivenConditions x c))
    (hx : x ∉ usedInConditions c.conditions ++ usedInMatches c.matchList ++ c.projection.labels)
    (gr : Graph) (env : Env) (r : Row) :
    r ∈ (gateGivenConditions x c).read gr env ↔ r ∈ c.read gr env := by
  rw [read_gate_eq_reduce c x hwf]; exact read_reduceGivenConditions c x hwf hx gr env r

/-! ## The third tier -/

theorem gateChainErrors_nil_iff (c : ConditionedSpecification) : c.gateChainErrors = [] ↔ c.GateChain :=
  chainErrors_nil_iff _

theorem isGateChain_iff (c : ConditionedSpecification) : c.isGateChain = true ↔ c.GateChain := by
  rw [ConditionedSpecification.isGateChain, List.isEmpty_iff, gateChainErrors_nil_iff]

theorem gateGivenConditions_given (x : Name) (c : ConditionedSpecification) :
    (gateGivenConditions x c).given = c.given.map (·.1) := by
  unfold gateGivenConditions; split <;> rfl

/-- **A specification with no condition on a given is its own gate.** -/
theorem gateGivenConditions_plain (x : Name) (s : Specification) :
    gateGivenConditions x (.ofSpecification s) = s := by
  have hf : (ConditionedSpecification.ofSpecification s).given.find? (!·.2.isEmpty) = none := by
    simp [ConditionedSpecification.ofSpecification]
  rw [gateGivenConditions, hf]
  simp [ConditionedSpecification.spec, ConditionedSpecification.ofSpecification, Function.comp_def]

/-- **Every chain is in the third tier** (`Chain ⊆ T3`). -/
theorem gateChain_of_chain {s : Specification} (h : s.Chain) : (ConditionedSpecification.ofSpecification s).GateChain := by
  rw [ConditionedSpecification.GateChain, ConditionedSpecification.gated, gateGivenConditions_plain]; exact h

/-- **The third tier** (jinaga-spec#165, T3), from the client's one check
(`inGateTier`): reduce the givens' conditions onto a gate and name the gate
where the given was named (`gateGivenConditions`); every descendant well
formed, the givens named once, and renamed apart (`withDistinctLabels`) a
chain. Then its feeds are joined (`Bridged`), and the renamed read's feeds cut
as written are, key for key, its feeds in canonical order. -/
theorem gate_tier {c : ConditionedSpecification} (h : c.inGateTier = true) :
    Bridged c.gated ∧
      (buildFeeds (withDistinctLabels c.gated)).map Specification.readKey = (canonFeeds c.gated).map Specification.readKey := by
  simp only [ConditionedSpecification.inGateTier, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hwf, hg⟩, hc⟩ := h
  exact chain_tier_renamed ((isWellFormedDeep_iff _).1 hwf)
    (by rw [ConditionedSpecification.gated, gateGivenConditions_given, List.map_map]; exact hg) hc

/-- **The gate has no fan-out**: each solution of the gate binds it to the
given's own fact, whatever its conditions. -/
theorem gate_binds_given {gr : Graph} {env : Env} {x : Name} {g0 : Label} {cs : List Condition} (hx : x ≠ g0.name)
    {e : Env} (he : e ∈ evalMatches gr env
      [.mk { name := x, type := g0.type } (.path { rolesLeft := [], labelRight := g0.name, rolesRight := [] } :: cs)]) :
    e x = env g0.name := by
  obtain ⟨f, -, -, hall, he⟩ := mem_evalMatches_cons.1 he
  simp only [evalMatches, List.mem_singleton] at he
  subst he
  simp only [allHold, holds, Bool.and_eq_true] at hall
  rw [holds_identity hall.1]; simp [Env.bind, Ne.symm hx]

end JinagaSpec
