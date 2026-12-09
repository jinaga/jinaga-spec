import JinagaSpec.Proofs.Forks

/-!
# Several existential conditions on a match (jinaga-spec#165, T5)

The fifth tier is a context chain with clause 3 dropped
(`Specification.ContextChainBy true`, decided by `isContextChainBy true`):
any number of existential conditions on a match, of either polarity,
written in any order among its path conditions. Its feeds are cut as written
(`buildFeeds`), with no normalization, and the tier does not claim they are
the canonical ones: the order in which a match's existential conditions are
written can change the set of feeds (`docs/tiers.md`, T5). What it proves
holds for every writing, since the predicate reads a match's conditions as a
set:

* `contextChainBy_linked` (`Proofs/ContextChainFeeds.lean`): no feed cut as
  written is a product;
* `contextChainBy_productFree`: no level is a product (`ProductFree`);
* `contextChainBy_rooted`: every match at every depth has a path condition,
  the hypothesis `feeds_cover` adds to an apart read's;
* `contextChainBy_cover`: so a replica holding what the feeds deliver, with
  its predecessors, reads what the replicator reads (`feeds_cover`), child
  specifications included.

Each feed binds only the labels of one descendant and carries details only
past its negative conditions by `feeds_defer` itself, which holds of every
apart read with no tier hypothesis.

Each is the case `forks = false` of the sixth tier's theorem
(`Proofs/Forks.lean`), stated of `Specification.TierBy several forks`.

`contextChains_tier` collects them from the checks, and
`contextChains_tier_renamed` as a client checks them, after renaming apart.
-/
namespace JinagaSpec

/-- **Every descendant of a context chain is rooted.** -/
theorem contextChainBy_rooted {several : Bool} {s : Specification} (hc : s.ContextChainBy several) :
    ∀ d ∈ s.descendants, RootedMatches d.matchList := tierBy_rooted hc

/-- **No level of a context chain apart is a product**, of either tier. -/
theorem contextChainBy_productFree {several : Bool} {s : Specification} (hs : s.Apart)
    (hc : s.ContextChainBy several) : ProductFree s := tierBy_productFree hs hc

/-- **The feeds of a context chain apart cover it**, of either tier, however
its conditions are written: a replica holding the givens and every fact the
feeds deliver, with its predecessors, reads what the replicator reads
(`feeds_cover`). -/
theorem contextChainBy_cover {several : Bool} {s : Specification} {g : Graph} {B : List Fact} (hs : s.Apart)
    (hc : s.ContextChainBy several) (hf : Fresh g B) {env : Env} (henv : Settled B env)
    (hgiv : ∀ l ∈ s.given, g.has env l = true) (hdel : ∀ id ∈ delivered s (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r :=
  tierBy_cover hs hc hf henv hgiv hdel

/-- **The fifth tier** (jinaga-spec#165, T5): an apart context chain with any
number of existential conditions on a match, in any order. Its feeds cut as
written are joined, none of its levels is a product, and every match at
every depth has a path condition, so that its feeds cover it
(`contextChainBy_cover`). Nothing is claimed of the canonical feeds. -/
theorem contextChains_tier {s : Specification} (ha : s.isApart = true) (hc : isContextChainBy true s = true) :
    (∀ f ∈ buildFeeds s, Linked (level f.matchList)) ∧ ProductFree s ∧
      ∀ d ∈ s.descendants, RootedMatches d.matchList :=
  have hs := (Specification.isApart_iff s).1 ha
  have hc := (isContextChainBy_iff true s).1 hc
  ⟨contextChainBy_linked hc, contextChainBy_productFree hs hc, contextChainBy_rooted hc⟩

/-- **The fifth tier, as a client checks it**: reduce the givens'
conditions, rename apart, check `isContextChainBy true`, and cut the feeds as
written. -/
theorem contextChains_tier_renamed {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) (hc : isContextChainBy true (withDistinctLabels s) = true) :
    (∀ f ∈ buildFeeds (withDistinctLabels s), Linked (level f.matchList)) ∧ ProductFree s ∧
      ∀ d ∈ (withDistinctLabels s).descendants, RootedMatches d.matchList := by
  have ha := withDistinctLabels_apart hwf hg
  have hc := (isContextChainBy_iff true _).1 hc
  refine ⟨contextChainBy_linked hc, fun x hx => ?_, contextChainBy_rooted hc⟩
  have := contextChainBy_productFree ha hc
  rw [ProductFree, withDistinctLabels_eq_self_of_wellFormed ha.1 ha.2.1] at this
  exact this x hx

end JinagaSpec
