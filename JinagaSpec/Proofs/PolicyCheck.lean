import JinagaSpec.Proofs.Writings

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
| `writingBound ≤ writingLimit` | the same comparison | (a `Nat` comparison) |
| `normalizesWithin normalizeFuel` | the same test | (a `Bool`, kept as one) |
| `Rule.Connectable` | `Rule.isConnectable` | `Rule.isConnectable_iff` |

`Rule.check_eq_none` assembles them; `Policy.isValid_iff` asks it of every
rule, and `Policy.check_eq_none` and `Policy.check_some` say the loader
refuses exactly an invalid policy, naming a rule it refuses.

Only `Rule.Connectable` is read by a theorem (`admits_local`, `read_local`).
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
the converse. The bound keeps the enumeration of writings that
`Rule.isConnectable` and the rule's feeds run within reach (jinaga-spec#104's
limit), and comes before it. The cost check (`Rule.normalizesWithin`) comes
after the bound, because `Rule.fuelLeft` counts the writing feeds' searches,
and before `Rule.isConnectable`: a loader must run it before anything that
enumerates writings or normalizes them, since a rule it refuses (a
`lopsided` tree, `ContentCases.lean`) can have a single writing and still
take longer to normalize than a loader can wait.
-/
namespace JinagaSpec

/-- The rule's user query, if any, takes the share specification's givens
and passes what `Proof.Bound` asks of its specification. -/
def Rule.UserBound (R : Rule) : Prop :=
  ∀ q, R.user = some q → q.given.length = R.share.given.length ∧ (∀ d ∈ q.descendants, WellFormed d) ∧
    ConnectedDescendants q ∧ ∀ d ∈ q.descendants, RootedMatches d.matchList

theorem Rule.userBound_iff {R : Rule} : R.userBound = true ↔ R.UserBound := by
  cases h : R.user <;>
    simp [Rule.userBound, Rule.UserBound, h, isWellFormedDeep_iff, isConnectedDeep_iff, isRootedDeep_iff, Bool.and_assoc]

/-- **A loaded rule's user query is never ignored.** Every proof the rule
builds from its user query is bound, so `Rule.names` runs it. -/
theorem Rule.userProof_bound {R : Rule} (h : R.userBound = true) {a : Env} {p : Proof} (hp : R.userProof a = some p) :
    p.bound = true := by
  simp only [Rule.userProof, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
  obtain ⟨q, hq, givens, hg, rfl⟩ := hp
  obtain ⟨hl, hw, hc, hr⟩ := Rule.userBound_iff.1 h q hq
  exact (Proof.bound_iff _).2 ⟨by rw [length_of_mapM hg, hl], hw, hc, hr⟩

/-- What the loader asks of a rule (`Rule.check`). -/
def Rule.Valid (R : Rule) : Prop :=
  (∀ d ∈ R.share.descendants, WellFormed d) ∧ (∀ d ∈ R.share.descendants, RootedMatches d.matchList) ∧
    R.UserBound ∧ R.share.writingBound ≤ writingLimit ∧ R.normalizesWithin normalizeFuel = true ∧ R.Connectable

/-- What the loader asks of a policy: every rule valid. -/
def Policy.Valid (P : Policy) : Prop := ∀ R ∈ P.rules, R.Valid

/-- **`Rule.check_eq_none`.** The loader accepts a rule exactly when it is valid. -/
theorem Rule.check_eq_none {R : Rule} : R.check = none ↔ R.Valid := by
  simp only [Rule.check, Rule.Valid, ← isWellFormedDeep_iff, ← isRootedDeep_iff, ← Rule.userBound_iff,
    ← Rule.isConnectable_iff]
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> exact fun h => absurd h (Nat.not_le.2 ‹_›)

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

/-- A rule of a valid policy is connectable: what T6 on the content read asks. -/
theorem Policy.connectable_of_isValid {P : Policy} (h : P.isValid = true) {R : Rule} (hR : R ∈ P.rules) :
    R.Connectable :=
  (Policy.isValid_iff.1 h R hR).2.2.2.2.2

end JinagaSpec
