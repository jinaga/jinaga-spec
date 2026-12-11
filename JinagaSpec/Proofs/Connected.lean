import JinagaSpec.Connected
import JinagaSpec.Proofs.Children

/-!
# Connected descendants

* `isConnectedDeep_iff`: the check decides `ConnectedDescendants`;
  `isConnectedEach_iff`, its first clause alone.
* `isConnected_asFeed`: a specification is connected exactly when its
  matches, as a feed, are. So clause 1 of `ConnectedDescendants`, at the
  specification itself, is `isConnected`.

Clause 2, that every feed is joined, is a definition with no theorem behind
it: `isJoined` is what "not a product" means here. `feeds_cover` and
`feeds_defer` (`Proofs/Children.lean`) need no new hypothesis: `buildFeeds` is
unchanged, and the check only refuses.
-/
namespace JinagaSpec

/-- The check decides `ConnectedEach`. -/
theorem isConnectedEach_iff (s : Specification) : isConnectedEach s = true ↔ ConnectedEach s := by
  simp [isConnectedEach, ConnectedEach]

/-- The check decides `ConnectedDescendants`. -/
theorem isConnectedDeep_iff (s : Specification) : isConnectedDeep s = true ↔ ConnectedDescendants s := by
  simp [isConnectedDeep, ConnectedDescendants]

/-- `isConnected` reads only the matches and the givens they use, which are a
feed's givens, so a specification is connected exactly when its matches, as a
feed, are. -/
theorem isConnected_asFeed (s : Specification) :
    isConnected (asFeed s.given s.matchList) = isConnected s := by
  simp [isConnected, asFeed, usedGivens]

mutual
  theorem isRootedMatches_iff : ∀ ms : List Match, isRootedMatches ms = true ↔ RootedMatches ms
    | [] => by simp [isRootedMatches, RootedMatches]
    | .mk _ cs :: rest => by
      simp only [isRootedMatches, RootedMatches, Bool.and_eq_true, List.any_eq_true, isRootedConditions_iff cs,
        isRootedMatches_iff rest, and_assoc]

  theorem isRootedConditions_iff : ∀ cs : List Condition, isRootedConditions cs = true ↔ RootedConditions cs
    | [] => by simp [isRootedConditions, RootedConditions]
    | .path _ :: cs => by simp only [isRootedConditions, RootedConditions, isRootedConditions_iff cs]
    | .existential _ ms :: cs => by
      simp only [isRootedConditions, RootedConditions, Bool.and_eq_true, isRootedMatches_iff ms,
        isRootedConditions_iff cs]
end

/-- **`isRootedDeep_iff`.** `isRootedDeep` decides `RootedMatches` of every descendant. -/
theorem isRootedDeep_iff (s : Specification) :
    isRootedDeep s = true ↔ ∀ d ∈ s.descendants, RootedMatches d.matchList := by
  simp [isRootedDeep, isRootedMatches_iff]

end JinagaSpec
