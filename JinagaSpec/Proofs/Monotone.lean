import JinagaSpec.Proofs.Serve
import JinagaSpec.Proofs.DependentFeeds
import JinagaSpec.Proofs.PlaceGivens

/-!
# Monotone cover (jinaga-spec#165 T18): convergence first

A replica receives facts in no global order. Some of them reached it through
an earlier state of the replicator's graph, and stay there. Monotone cover is
the convergence requirement: a replica that holds what the feeds delivered
on some other graph `G0` (an earlier state, say), and what they deliver on
the replicator's graph now, reads what the replicator reads
(`MonotoneCover`). The user decided that
convergence takes precedence over withholding (`docs/status.md`).

The requirement rules out a cut whose excluding feeds guard each other: one
condition's witnesses sent only while a partner's condition does not hold,
and the partner's witnesses only while the first does not. A replica that
received the row before either exclusion is then sent neither witness, and
reads the row forever (`withhold-closed-group-item`, the `check-feeds`
mutant "dependent: keep every partner, with its states").

It is what the project's cover theorems already state: `feeds_cover`,
`cutFeeds_cover` and `dependentFeeds_cover` hold for every replica that holds
the givens and the delivered facts, whatever else it holds. So each gives
monotone cover (`MonotoneCover.of_cover`), and production, the dependent cut
of the feed form, has it (`Specification.feeds_monotone`). Conversely, for
feeds that deliver nothing on the empty graph, `G0 = []` gives cover back
(`MonotoneCover.cover`): the two are one requirement. `MonotoneCover` is
kept because it is the requirement as the user stated it, and each theorem
here derives it from cover in one line.
-/
namespace JinagaSpec

/-- **Monotone cover** of the feeds `F` of `s`: a replica `g` that holds the
givens, what `F` delivered on any graph `G0` (such as an earlier state), and
what `F` deliver on the replicator's graph `g ++ B`, reads what the replicator reads, child
specifications included. `B` is what of that graph the replica does not hold,
fresh to `g` because a replica saves each fact with its predecessors. -/
def MonotoneCover (s : Specification) (F : List Specification) : Prop :=
  ∀ (g : Graph) (B : List Fact) (G0 : Graph) (env : Env), Fresh g B → Settled B env →
    (∀ l ∈ s.given, g.has env l = true) → (∀ id ∈ deliver F G0 env ++ deliver F (g ++ B) env, Outside B id) →
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r

/-- Cover for every replica that holds what the feeds deliver gives monotone
cover: what they delivered earlier is one more thing such a replica holds. -/
theorem MonotoneCover.of_cover {s : Specification} {F : List Specification}
    (h : ∀ (g : Graph) (B : List Fact) (env : Env), Fresh g B → Settled B env → (∀ l ∈ s.given, g.has env l = true) →
      (∀ id ∈ deliver F (g ++ B) env, Outside B id) → ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r) :
    MonotoneCover s F :=
  fun g B _ env hf henv hgiv hdel => h g B env hf henv hgiv fun id hid => hdel id (List.mem_append_right _ hid)

/-- Monotone cover gives cover, for feeds that deliver nothing on the empty
graph: take `G0 = []`. -/
theorem MonotoneCover.cover {s : Specification} {F : List Specification} (h : MonotoneCover s F) {g : Graph}
    {B : List Fact} {env : Env} (h0 : deliver F [] env = []) (hf : Fresh g B) (henv : Settled B env)
    (hgiv : ∀ l ∈ s.given, g.has env l = true) (hdel : ∀ id ∈ deliver F (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r :=
  h g B [] env hf henv hgiv (by rw [h0]; exact hdel)

/-- **The dependent cut, or the own-paths cut, has monotone cover**, under
`cutFeeds_cover`'s hypotheses. -/
theorem cutFeeds_monotone {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d)
    (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) : MonotoneCover s (buildFeedsBy dep s) :=
  .of_cover fun _ _ _ hf henv hgiv hdel => cutFeeds_cover hdep hpl hwf hd hr hf henv hgiv hdel

/-- **Production's feeds cover the read**: the dependent cut of the feed form
(`Specification.feedForm`: placed onto the givens, renamed apart, collapsed),
for every replica that holds the givens and what the feeds deliver. The feed
form reads what the read reads (`placeGivens_reads`,
`Specification.collapsed_reads`). -/
theorem Specification.feedForm_cover {s : Specification} {g : Graph} {B : List Fact}
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    (hf : Fresh g B) {env : Env} (henv : Settled B env) (hgiv : ∀ l ∈ s.given, g.has env l = true)
    (hdel : ∀ id ∈ deliver s.feedForm.feeds (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r := fun r => by
  have hwfp := wellFormed_placeGivens_descendants hwf
  rw [← placeGivens_reads hwf, ← placeGivens_reads hwf, ← Specification.collapsed_reads hwfp,
    ← Specification.collapsed_reads hwfp]
  exact dependentFeeds_cover_renamed (Specification.collapsed_wellFormed hwfp)
    (Specification.collapsed_rooted (rooted_placeGivens_descendants hr)) hf henv
    (by rwa [← Specification.feedForm, Specification.feedForm_given]) hdel r

/-- **Production has monotone cover**: a replica that holds what the feeds of
`s`'s feed form delivered on any other graph, and what they deliver now,
reads what the replicator reads. -/
theorem Specification.feeds_monotone {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) : MonotoneCover s s.feedForm.feeds :=
  .of_cover fun _ _ _ hf henv hgiv hdel => s.feedForm_cover hwf hr hf henv hgiv hdel

end JinagaSpec
