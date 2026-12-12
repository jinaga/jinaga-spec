import JinagaSpec.GivenConditions
import JinagaSpec.Proofs.Stream
import JinagaSpec.Proofs.Derivation
import JinagaSpec.Proofs.Main
import JinagaSpec.Proofs.Hoist
import JinagaSpec.Proofs.Relabel

/-!
# Conditions on a given, reduced

`read_reduceGivenConditions`: reducing a specification's conditions on its
givens to a match of their own does not change what a replica reads, provided
the reduced specification is well-formed and its new label is one the
specification does not name. Every theorem about the stream then applies to the
reduction (`stream_correct_given`).
-/
namespace JinagaSpec

/-- The conditions on the givens hold, as conditions of any match. -/
theorem allHold_conditions (c : ConditionedSpecification) (g : Graph) (env : Env) (u : Name) :
    allHold g env u c.conditions = c.conditionsHold g env := by
  simp [allHold_eq_all, ConditionedSpecification.conditions, ConditionedSpecification.conditionsHold,
    List.all_flatMap, List.all_map, Function.comp_def, holds]

/-- Conditions scoped with `x` in scope, that never name `x`, are scoped
without it, as the conditions of any match. -/
theorem scopedConditions_drop {x u : Name} {G : List Name} :
    ∀ cs : List Condition, ScopedConditions (x :: G) G cs → x ∉ usedInConditions cs →
      ScopedConditions (u :: G) G cs
  | [], _, _ => trivial
  | c :: cs, h, hx => by
    obtain ⟨h1, h2⟩ : ScopedCondition (x :: G) G c ∧ ScopedConditions (x :: G) G cs := h
    simp only [usedInConditions, List.mem_append, not_or] at hx
    refine ⟨?_, scopedConditions_drop cs h2 hx.2⟩
    cases c with
    | path p => exact h1
    | existential e ms =>
      refine scopedMatches_mono ms G (u :: G) (fun _ h => List.mem_cons_of_mem _ h)
        (scopedMatches_shrink ms (x :: G) G h1 fun y hy hyx => ?_)
      rcases List.mem_cons.mp hyx with rfl | h
      · exact absurd hy hx.1
      · exact h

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

/-- A path condition that walks no role holds only of the fact it names. -/
theorem holds_identity {gr : Graph} {e : Env} {u l : Name}
    (h : PathCondition.holds gr e u { rolesLeft := [], labelRight := l, rolesRight := [] } = true) : e u = e l := by
  unfold PathCondition.holds at h
  split at h
  · simp_all [Graph.walk]
  · simp at h

/-- **Reducing conditions on a given keeps what a replica reads.** -/
theorem read_reduceGivenConditions (c : ConditionedSpecification) (x : Name)
    (hwf : WellFormed (reduceGivenConditions x c))
    (hx : x ∉ usedInConditions c.conditions ++ usedInMatches c.matchList ++ c.projection.labels)
    (g : Graph) (env : Env) (r : Row) :
    r ∈ (reduceGivenConditions x c).read g env ↔ r ∈ c.read g env := by
  simp only [List.mem_append, not_or] at hx
  obtain ⟨⟨hxc, hxm⟩, hxp⟩ := hx
  cases hfind : c.given.find? (!·.2.isEmpty) with
  | none =>
    -- No given has a condition.
    have hc : c.conditionsHold g env = true := by
      simp only [ConditionedSpecification.conditionsHold, List.all_eq_true]
      rintro ⟨l, gcs⟩ hp
      simp [show gcs = [] by simpa using List.find?_eq_none.mp hfind (l, gcs) hp]
    simp [reduceGivenConditions, hfind, ConditionedSpecification.read, hc]
  | some p =>
    obtain ⟨g0, gcs⟩ := p
    simp only [reduceGivenConditions, hfind] at hwf ⊢
    have hmem := List.mem_of_find?_eq_some hfind
    have hg0 : g0 ∈ c.given.map (·.1) := List.mem_map.mpr ⟨_, hmem, rfl⟩
    let G := c.given.map (·.1.name)
    obtain ⟨-, hsc, hwn, hproj⟩ := hwf
    simp only [ConditionedSpecification.spec, List.map_map, Function.comp_def] at hsc hwn hproj
    obtain ⟨hsc0, hms⟩ := hsc
    obtain ⟨-, hconds⟩ := hsc0
    have hxG : x ∉ G := hwn.1
    have hg0G : g0.name ∈ G := List.mem_map.mpr ⟨_, hmem, rfl⟩
    have hxg0 : g0.name ≠ x := fun h => hxG (h ▸ hg0G)
    -- The matches name the gate where they named `g0`; naming `g0` back recovers them.
    let σ' : Name → Name := fun l => if l = x then g0.name else l
    have hwnR := hwn.2.2.2
    have hdecl : declaredMatches (relabelMatches (substLabel g0.name x) c.matchList) =
        (declaredMatches c.matchList).map (substLabel g0.name x) := by
      rw [relabelMatches_eq, declaredMatches_relabel]
    have hxd : x ∉ declaredMatches c.matchList := fun h => by
      have := wellNamed_declared _ _ hwnR (if x = g0.name then x else x)
        (by rw [hdecl]; exact List.mem_map.2 ⟨x, h, rfl⟩)
      simp at this
    have hback : relabelMatches σ' (relabelMatches (substLabel g0.name x) c.matchList) =
        c.matchList := by
      rw [relabelMatches_relabel (h := id) _ fun y hy => ?_, relabelMatches_id]
      have hyx : y ≠ x := fun e => by
        rcases List.mem_append.1 hy with h | h
        · exact hxd (e ▸ by rwa [declaredInMatches_eq] at h)
        · exact hxm (e ▸ h)
      simp only [σ', id, substLabel]; split <;> simp_all
    have hmv : MovesIn σ' (x :: G) := fun l hl => by
      by_cases h : l = x
      · subst h; simp only [σ', ite_true]; exact ⟨.head _, .tail _ hg0G⟩
      · simp [σ', h] at hl
    have hevr : ∀ e : Env, e x = e g0.name →
        evalMatches g e (relabelMatches (substLabel g0.name x) c.matchList) =
          evalMatches g e c.matchList := fun e he => by
      conv => rhs; rw [← hback]
      exact (evalMatches_subst g σ' _ _ e hwnR hmv fun l => by simp only [σ']; split <;> simp_all).symm
    have hmsG : ScopedMatches G c.matchList := by
      have h := scopedMatches_relabel (f := σ') hms
      rw [hback] at h
      refine scopedMatches_shrink _ _ G h fun y hy hyS => ?_
      simp only [List.map_cons, σ', ite_true, List.mem_cons] at hyS
      rcases hyS with rfl | hyS
      · exact hg0G
      · obtain ⟨z, hz, e⟩ := List.mem_map.1 hyS
        by_cases hzx : z = x
        · exact absurd (hzx ▸ hz) hxG
        · simp only [hzx, ite_false] at e; exact e ▸ hz
    have hnames : (relabelMatches (substLabel g0.name x) c.matchList).map (·.unknown.name) =
        c.matchList.map (·.unknown.name) := by
      have := names_relabel (σ := substLabel g0.name x) c.matchList
      simp only [names] at this
      rw [relabelMatches_eq, this]
      conv => rhs; rw [← List.map_id (c.matchList.map _)]
      refine List.map_congr_left fun z hz => ?_
      simp only [id, substLabel, ite_eq_right_iff]; intro e; subst e
      exact (wellNamed_declared _ _ hwnR x
        (by rw [hdecl]; exact List.mem_map.2 ⟨_, (names_sublist _).subset hz, by simp [substLabel]⟩)
        (.head _)).elim
    have hcondsG : ScopedConditions (g0.name :: G) G c.conditions := scopedConditions_drop _ hconds hxc
    have hL : ∀ y ∈ c.projection.labels, y ∈ G ++ c.matchList.map (·.unknown.name) := by
      intro y hy
      rcases hproj y hy with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd hy hxp
        · exact List.mem_append_right _ (hnames ▸ h)
    have hagree : ∀ v, Agree (g0.name :: G) (env.bind x v) env := fun v y hy => by
      have : y ∈ G := (List.mem_cons.mp hy).elim (· ▸ hg0G) id
      simp [Env.bind, show y ≠ x from fun h => hxG (h ▸ this)]
    -- The conditions read the same with `x` bound.
    have hguard : ∀ v, allHold g (env.bind x v) x c.conditions = c.conditionsHold g env := fun v =>
      calc allHold g (env.bind x v) x c.conditions
          = allHold g (env.bind x v) g0.name c.conditions := by rw [allHold_conditions, allHold_conditions]
        _ = allHold g env g0.name c.conditions := allHold_agree g _ g0.name G _ env hcondsG (hagree v)
        _ = c.conditionsHold g env := allHold_conditions ..
    have hrows : ∀ v r, (∃ e ∈ evalMatches g (env.bind x v) c.matchList, c.projection.labels.map e = r) ↔
        (∃ e ∈ evalMatches g env c.matchList, c.projection.labels.map e = r) := fun v =>
      exists_projection_iff hmsG ((hagree v).mono fun _ => List.mem_cons_of_mem _) hL
    simp only [Specification.read, ConditionedSpecification.read, ConditionedSpecification.spec]
    rcases (Bool.eq_false_or_eq_true ((c.given.map (·.1)).all (g.has env))).symm with hP | hP
    · simp [hP]
    -- The first given is stored, so the new match has its one solution.
    have hhas : g.has env g0 = true := List.all_eq_true.mp hP g0 hg0
    obtain ⟨id0, hid0⟩ : ∃ id0, env g0.name = some id0 := by
      cases h : env g0.name <;> simp_all [Graph.has]
    obtain ⟨f, hf, hft⟩ : ∃ f, g.factOf id0 = some f ∧ f.type = g0.type := by
      simp only [Graph.has, hid0] at hhas
      cases h : g.factOf id0 <;> simp_all
    have hfid : f.id = id0 := by simpa using List.find?_some hf
    simp only [hP, ite_true, Specification.evaluate, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨f', -, -, hall, hrest⟩ := mem_evalMatches_cons.mp he
      simp only [allHold, Bool.and_eq_true, hguard] at hall
      rw [hevr _ (holds_identity (by simpa [holds] using hall.1))] at hrest
      simpa [hall.2] using (hrows _ _).mp ⟨e, hrest, rfl⟩
    · intro h
      rcases (Bool.eq_false_or_eq_true (c.conditionsHold g env)).symm with hc | hc
      · simp [hc] at h
      simp only [hc, ite_true, List.mem_map] at h
      obtain ⟨e, he, hr⟩ := (hrows f.id r).mpr h
      rw [← hevr _ (by simp [Env.bind, hxg0, hid0, hfid])] at he
      refine ⟨e, mem_evalMatches_cons.mpr ⟨f, Graph.mem_of_factOf_eq_some hf, hft, ?_, he⟩, hr⟩
      simp [allHold, hguard, hc, holds, PathCondition.holds, Env.bind, hxg0, hid0, hfid, Graph.walk]

/-- **The candidates of the reduction cover a conditioned specification.** -/
theorem candidates_complete_given (c : ConditionedSpecification) (x : Name)
    (hwf : WellFormed (reduceGivenConditions x c))
    (hx : x ∉ usedInConditions c.conditions ++ usedInMatches c.matchList ++ c.projection.labels)
    {g : Graph} {B : List Fact} (hf : Fresh g B) (env : Env) :
    Covers (c.read · env) g B (candidates (reduceGivenConditions x c) env g B) := fun r => by
  simpa only [read_reduceGivenConditions c x hwf hx] using candidates_complete _ hwf hf env r

/-- The candidate labels for a new match, `given`, `given2`, `given3`, ..., are
distinct. -/
theorem givenCandidates_nodup (n : Nat) : (givenCandidates n).Nodup := by
  refine List.nodup_cons.2 ⟨fun h => ?_, List.pairwise_map.2 (List.nodup_range.imp fun hne h => hne ?_)⟩
  · obtain ⟨i, -, hi⟩ := List.mem_map.1 h
    have := (String.append_right_inj "given").mp (hi.trans (String.append_empty (s := "given")).symm)
    simp only [Nat.toString_eq_repr] at this
    exact Nat.repr_ne_empty this
  · have := (String.append_right_inj _).mp h
    simp only [Nat.toString_eq_repr] at this
    exact Nat.add_right_cancel (Nat.repr_injective this)

theorem freshLabels_fresh {used : List Name} {k : Nat} {x : Name} (h : x ∈ freshLabels used k) : x ∉ used := by
  simpa using (List.mem_filter.mp (List.mem_of_mem_take h)).2

theorem freshLabels_nodup (used : List Name) (k : Nat) : (freshLabels used k).Nodup :=
  ((List.take_sublist _ _).trans List.filter_sublist).nodup (givenCandidates_nodup _)

theorem isReserved_given (t : String) : isReserved ("given" ++ t) = false := by
  rw [isReserved, String.startsWith_string_eq_false_iff, String.toList_append]
  intro h
  simpa using h.getElem (i := 0) (by decide)

/-- The fresh labels are ordinary: none is reserved for the split. -/
theorem freshLabels_ordinary {used : List Name} {k : Nat} {x : Name} (h : x ∈ freshLabels used k) :
    isReserved x = false := by
  have := (List.mem_filter.mp (List.mem_of_mem_take h)).1
  simp only [givenCandidates, List.mem_cons, List.mem_map] at this
  rcases this with rfl | ⟨_, -, rfl⟩
  · exact isReserved_given ""
  · exact isReserved_given _

theorem length_filter_add {α : Type} (f : α → Bool) (l : List α) :
    (l.filter f).length + (l.filter (!f ·)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h] <;> omega

/-- There are `k` fresh labels: at most `used.length` of the
`used.length + k + 1` candidates are used. -/
theorem length_freshLabels (used : List Name) (k : Nat) : (freshLabels used k).length = k := by
  have hnd := givenCandidates_nodup (used.length + k)
  have h1 := (hnd.sublist List.filter_sublist).length_le_of_subset (l₂ := used)
    (l₁ := ((givenCandidates (used.length + k)).filter fun x => !!used.contains x))
    fun x hx => by simpa using (List.mem_filter.mp hx).2
  have h2 := length_filter_add (fun x => !used.contains x) (givenCandidates (used.length + k))
  have h3 : (givenCandidates (used.length + k)).length = used.length + k + 1 := by simp [givenCandidates]
  simp only [freshLabels, List.length_take]
  simp only [Bool.not_not] at h1 h2
  omega

/-- **`givenConditionsLabel` is unused**: it is the one fresh label. -/
theorem givenConditionsLabel_fresh (c : ConditionedSpecification) :
    givenConditionsLabel c ∉ c.labels := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (length_freshLabels c.labels 1)
  have h := freshLabels_fresh (hx ▸ List.mem_singleton_self x : x ∈ freshLabels c.labels 1)
  simpa [givenConditionsLabel, hx] using h

/-- `givenConditionsLabel` meets the hypothesis on the new label of
`read_reduceGivenConditions`, `candidates_complete_given` and
`stream_correct_given`. -/
theorem givenConditionsLabel_unused (c : ConditionedSpecification) :
    givenConditionsLabel c ∉ usedInConditions c.conditions ++ usedInMatches c.matchList ++ c.projection.labels :=
  fun h => givenConditionsLabel_fresh c <| by
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · simp [ConditionedSpecification.labels, h]
    · simp [ConditionedSpecification.labels, h]
    · simp [ConditionedSpecification.labels, Projection.labels_sub_allLabels _ _ h]

/-- **The candidates of the reduction `candidates` reads cover a conditioned
specification**, with the label `givenConditionsLabel` picks. -/
theorem candidates_complete_reduced (c : ConditionedSpecification)
    (hwf : WellFormed (reduceGivenConditions (givenConditionsLabel c) c))
    {g : Graph} {B : List Fact} (hf : Fresh g B) (env : Env) :
    Covers (c.read · env) g B (candidates (reduceGivenConditions (givenConditionsLabel c) c) env g B) :=
  candidates_complete_given c _ hwf (givenConditionsLabel_unused c) hf env

/-- **A stream of a conditioned specification is its result.** Re-checking
the candidates of the reduction, after each fresh batch, holds exactly what a
replica reads. -/
theorem stream_correct_given (c : ConditionedSpecification) (x : Name)
    (hwf : WellFormed (reduceGivenConditions x c))
    (hx : x ∉ usedInConditions c.conditions ++ usedInMatches c.matchList ++ c.projection.labels)
    (env : Env) :
    ∀ (bs : List (List Fact)) (g : Graph) (held : List Row),
      (∀ r, r ∈ held ↔ r ∈ c.read g env) →
      (∀ pre B post, bs = pre ++ B :: post → Fresh (g ++ pre.flatten) B) →
      ∀ r, r ∈ (bs.foldl (maintainStep (c.read · env) (candidates (reduceGivenConditions x c) env)) (g, held)).2 ↔
        r ∈ c.read (g ++ bs.flatten) env :=
  fun bs g held hheld hfresh =>
    maintain_correct (c.read · env) _ bs g held hheld
      fun pre B post h => candidates_complete_given c x hwf hx (hfresh pre B post h) env

end JinagaSpec
