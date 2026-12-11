import JinagaSpec.Proofs.ContentCache
import JinagaSpec.Proofs.WellFormedCheck
import JinagaSpec.Proofs.DistinctLabels

/-!
# Validating a policy (jinaga-spec#101)

`Rule.check` (`Content.lean`) is what a replicator's loader asks of each rule
of its policy. It decides `Rule.Valid`, the conjunction of what the rules
must meet for the theorems to cover them:

| conjunct | check | decided by |
|---|---|---|
| each descendant of the share specification `WellFormed` | `isWellFormedDeep` | `isWellFormedDeep_iff` |
| each descendant `RootedMatches` | `isRootedDeep` | `isRootedDeep_iff` |
| the user query bound (`Rule.UserBound`) | `Rule.userBound` | `Rule.userBound_iff` |
| the share placed, each descendant `WellFormed` and `RootedMatches` (`Rule.Placeable`) | `Rule.isPlaceable` | `Rule.isPlaceable_iff` |

`Rule.check_eq_none` assembles them; `Policy.isValid_iff` asks it of every
rule, and `Policy.check_eq_none` and `Policy.check_some` say the loader
refuses exactly an invalid policy, naming a rule it refuses.

Of these, T6 on the content read (`admits_local`, `read_local`) reads
the share's well-formedness and `Rule.Placeable` (`Policy.placeable_of_isValid`).
A user query that is not bound counts for nothing in `Rule.names`
(`Rule.userProof_bound` says a loaded rule's never is), so a rule with one
would silently name nobody. Well-formedness and rootedness are language
rules: jinaga.js's parser refuses a specification with a match that has no
path condition (`matchStructureError`), and its loader refuses a
distribution rule, share specification or user query, with such a match
(`validateSpecificationOrThrow` in `distribution-rules.ts`, which checks
rootedness only; `assertWellFormed` is asked of authorization rules). Both
are stricter than `isRootedDeep`: they ask that a match's first condition be
a path condition, so the spec accepts every rule jinaga.js accepts here, not
the converse. No conjunct bounds the rule's size (jinaga-spec#113, #134):
the policy's complexity is its author's choice, paid once at load. Normalizing needs no check of its own:
canonical labelling (jinaga-spec#114) takes no fuel.
-/
namespace JinagaSpec

/-- The rule's user query, if any, takes the share specification's givens
and passes what `Proof.Bound` asks of its specification. -/
def Rule.UserBound (R : Rule) : Prop :=
  ∀ q, R.user = some q → q.given.length = R.share.given.length ∧ (∀ d ∈ q.descendants, WellFormed d) ∧
    (∀ d ∈ q.placeGivens.descendants, WellFormed d) ∧ ConnectedDescendants q.placeGivens ∧
    (∀ d ∈ q.placeGivens.descendants, RootedMatches d.matchList) ∧ ∀ f ∈ q.feedForm.feeds, isJoined f = true

theorem Rule.userBound_iff {R : Rule} : R.userBound = true ↔ R.UserBound := by
  cases h : R.user <;>
    simp [Rule.userBound, Rule.UserBound, h, Specification.isBindable, isWellFormedDeep_iff, isConnectedDeep_iff,
      isRootedDeep_iff, Bool.and_assoc]

/-- What `Rule.isPlaceable` checks: the share specification placed onto its
givens has every descendant well formed and every match rooted. -/
def Rule.Placeable (R : Rule) : Prop :=
  (∀ d ∈ R.share.placeGivens.descendants, WellFormed d) ∧ ∀ d ∈ R.share.placeGivens.descendants, RootedMatches d.matchList

theorem Rule.isPlaceable_iff {R : Rule} : R.isPlaceable = true ↔ R.Placeable := by
  simp [Rule.isPlaceable, Rule.Placeable, isWellFormedDeep_iff, isRootedDeep_iff]

/-- **A loaded rule's user query is never ignored.** Every proof the rule
builds from its user query is bound, so `Rule.names` runs it. -/
theorem Rule.userProof_bound {R : Rule} (h : R.userBound = true) {a : Env} {p : Proof} (hp : R.userProof a = some p) :
    p.bound = true := by
  simp only [Rule.userProof, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
  obtain ⟨q, hq, givens, hg, rfl⟩ := hp
  obtain ⟨hl, hw, hwp, hc, hr, hj⟩ := Rule.userBound_iff.1 h q hq
  exact (Proof.bound_iff _).2 ⟨by rw [length_of_mapM hg, hl], hw, hwp, hc, hr, hj⟩

/-- What the loader asks of a rule (`Rule.check`). -/
def Rule.Valid (R : Rule) : Prop :=
  (∀ d ∈ R.share.descendants, WellFormed d) ∧ (∀ d ∈ R.share.descendants, RootedMatches d.matchList) ∧
    R.UserBound ∧ R.Placeable

/-- What the loader asks of a policy: every rule valid. -/
def Policy.Valid (P : Policy) : Prop := ∀ R ∈ P.rules, R.Valid

/-- **`Rule.check_eq_none`.** The loader accepts a rule exactly when it is valid. -/
theorem Rule.check_eq_none {R : Rule} : R.check = none ↔ R.Valid := by
  simp only [Rule.check, Rule.Valid, ← isWellFormedDeep_iff, ← isRootedDeep_iff, ← Rule.userBound_iff,
    ← Rule.isPlaceable_iff]
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp_all

/-- **`Policy.isValid_iff`.** `Policy.isValid` decides `Policy.Valid`. -/
theorem Policy.isValid_iff {P : Policy} : P.isValid = true ↔ P.Valid := by
  simp only [Policy.isValid, List.all_eq_true, Option.isNone_iff_eq_none, Rule.check_eq_none, Policy.Valid]

/-- The loader refuses no rule exactly when the policy is valid. -/
theorem Policy.check_eq_none {P : Policy} : P.check = none ↔ P.isValid = true := by
  simp only [Policy.check, List.findSome?_eq_none_iff, Option.map_eq_none_iff, Policy.isValid, List.all_eq_true,
    Option.isNone_iff_eq_none, Prod.forall, List.mem_zipIdx_iff_getElem?]
  exact ⟨fun h R hR => let ⟨i, hi⟩ := List.mem_iff_getElem?.1 hR; h R i hi, fun h R i hi =>
    h R (List.mem_of_getElem? hi)⟩

/-- **The loader names the rule it refuses.** A refusal names the index of a
rule of the policy and that rule's own refusal. -/
theorem Policy.check_some {P : Policy} {i : Nat} {e : RuleRefusal} (h : P.check = some (i, e)) :
    ∃ R, P.rules[i]? = some R ∧ R.check = some e := by
  obtain ⟨⟨R, j⟩, hm, he⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨e', he', heq⟩ := Option.map_eq_some_iff.1 he
  cases heq
  exact ⟨R, List.mem_zipIdx_iff_getElem?.1 hm, he'⟩

/-- A rule of a valid policy has a well-formed share specification that can be
placed: what T6 on the content read asks. -/
theorem Policy.placeable_of_isValid {P : Policy} (h : P.isValid = true) {R : Rule} (hR : R ∈ P.rules) :
    (∀ d ∈ R.share.descendants, WellFormed d) ∧ R.Placeable :=
  ⟨(Policy.isValid_iff.1 h R hR).1, (Policy.isValid_iff.1 h R hR).2.2.2⟩

/-! ## A loaded rule's key specifications are well formed -/

/-- **A well-formed descendant's key specification is well formed.** Its
givens are those the matches use, and its projection names only unknowns. -/
theorem Specification.keySpec_wellFormed {d : Specification} (hwf : WellFormed d) : WellFormed d.keySpec := by
  have hsub : ∀ x ∈ d.usedGiven.map (·.name), x ∈ d.given.map (·.name) := by
    simp only [Specification.usedGiven, usedGivens, List.mem_map, List.mem_filter]
    rintro x ⟨l, ⟨hl, -⟩, rfl⟩
    exact ⟨l, hl, rfl⟩
  refine ⟨fun g hg => hwf.givensOrdinary g (List.mem_filter.mp hg).1, ?_,
    wellNamedMatches_antitone _ _ _ hsub hwf.wellNamed, ?_⟩
  · refine scopedMatches_restrict _ _ _ [] hwf.inScope hwf.wellNamed fun x hx h => ?_
    simp only [List.not_mem_nil, or_false] at h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hl, by simpa [Specification.keySpec] using h⟩)
  · intro x hx
    simp only [Specification.keySpec, Projection.labels, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, ⟨m, hm, rfl⟩, hx⟩ := hx
    simp only [Component.labels, List.mem_singleton] at hx
    exact Or.inr (List.mem_map.mpr ⟨m, hm, hx.symm⟩)

/-- **A well-formed specification passes `isKeyRunnable`.** Its key
specification is well formed and has no child specification. -/
theorem Specification.isKeyRunnable_of_wellFormed {d : Specification} (hwf : WellFormed d) :
    d.isKeyRunnable = true := by
  rw [Specification.isKeyRunnable, isWellFormedDeep_iff]
  intro e he
  have hc : d.keySpec.projection.children = [] := by
    simp [Specification.keySpec, Projection.children, List.filterMap_map]
  simp only [Specification.descendants, paths_of_children_nil hc, List.map_cons, List.map_nil,
    List.append_nil, List.mem_singleton] at he
  subst he
  exact Specification.keySpec_wellFormed hwf

/-- **A loaded rule's descendants pass `isKeyRunnable`**, so the content read's
check of them never refuses one (`Specification.isKeyRunnable`). -/
theorem Rule.check_keyRunnable {R : Rule} (h : R.check = none) :
    ∀ d ∈ R.share.descendants, d.isKeyRunnable = true := fun d hd =>
  Specification.isKeyRunnable_of_wellFormed ((Rule.check_eq_none.1 h).1 d hd)

end JinagaSpec
