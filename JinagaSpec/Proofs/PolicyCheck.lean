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
| `writingBound ≤ writingLimit` | the same comparison | (a `Nat` comparison) |
| `Rule.Connectable` | `Rule.isConnectable` | `Rule.isConnectable_iff` |

`Rule.check_eq_none` assembles them; `Policy.isValid_iff` asks it of every
rule, and `Policy.check_eq_none` and `Policy.check_some` say the loader
refuses exactly an invalid policy, naming a rule it refuses.

Only `Rule.Connectable` is read by a theorem (`admits_local`, `read_local`);
the first two are the language rules jinaga.js asks of a distribution rule
when it loads one (`validateSpecificationOrThrow`), so that a rule that could
never be parsed is refused where its author sees it; the bound keeps the
enumeration of writings that `Rule.isConnectable` and the rule's feeds run
within reach (jinaga-spec#104's limit), and comes before it.
-/
namespace JinagaSpec

/-- What the loader asks of a rule (`Rule.check`). -/
def Rule.Valid (R : Rule) : Prop :=
  (∀ d ∈ R.share.descendants, WellFormed d) ∧ (∀ d ∈ R.share.descendants, RootedMatches d.matchList) ∧
    R.share.writingBound ≤ writingLimit ∧ R.Connectable

/-- What the loader asks of a policy: every rule valid. -/
def Policy.Valid (P : Policy) : Prop := ∀ R ∈ P.rules, R.Valid

/-- **`Rule.check_eq_none`.** The loader accepts a rule exactly when it is valid. -/
theorem Rule.check_eq_none {R : Rule} : R.check = none ↔ R.Valid := by
  simp only [Rule.check, Rule.Valid, ← isWellFormedDeep_iff, ← isRootedDeep_iff, ← Rule.isConnectable_iff]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> exact fun h => absurd h (Nat.not_le.2 ‹_›)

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
  (Policy.isValid_iff.1 h R hR).2.2.2

end JinagaSpec
