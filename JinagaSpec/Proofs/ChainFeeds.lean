import JinagaSpec.Proofs.ContextChainFeeds

/-!
# The feeds of a chain (jinaga-spec#165, T1 and T2)

A chain or polar chain (`Specification.ChainBy`) is a context chain
(`Specification.ChainBy.contextChain`) whose path conditions, sorted, are as
written, its positive conditions moved last
(`Specification.ChainBy.sortPaths`). So each result here is a corollary of
the one argument of `Proofs/ContextChainFeeds.lean`:

* `canonBy_chain`, `Specification.inCanonOrder_chainBy`: in canonical order,
  whatever the labelling, a chain apart is as written with each match's
  positive condition moved after its negative one
  (`Specification.positivesLast`); `Specification.inCanonOrder_chain`: a
  chain of the first tier is as written.
* `chain_canonFeeds`: so its feeds cut as written are its feeds in canonical
  order, the same list (`buildFeeds_positivesLast`).
* `chain_hookedFeeds`, `chain_bridged`: every match of a feed but the first
  joins a match before it, so no feed is a product.
* `polarChain_tier`, `chain_tier`: both, from the Bool checks.
-/
namespace JinagaSpec

/-! ## A chain, sorted, is as written with its positive conditions last -/

theorem positivesLast_path_cons (pc : PathCondition) (cs : List Condition) :
    positivesLast (.path pc :: cs) = .path pc :: positivesLast cs := by
  simp [positivesLast]

mutual
  theorem ChainMatches.sorted {polar : Bool} {ts : List Name} : ∀ {ms : List Match}, ChainMatches polar ts ms →
      ∀ C, sortIn C ms = posLastIn ms
    | _, .nil, _ => by rw [sortIn, posLastIn_nil]
    | _, .cons (pc := pc) (rest := tl) _ ht hr, C => by
      rw [sortIn, hr.sorted, show sortExistentials C (.path pc :: tl) = sortExistentials C tl from by
        rw [sortExistentials], ht.sorted, posLastIn_mk, posLastEach_path, positivesLast_path_cons]
      have hp : pathsOf (.path pc :: tl) = [pc] := by
        rw [show (Condition.path pc :: tl) = [.path pc] ++ tl from rfl, pathsOf_append, ht.paths.1]; rfl
      simp [sortedPaths, hp]

  theorem ChainTail.sorted {polar : Bool} {h : Name} : ∀ {tl : List Condition}, ChainTail polar h tl →
      ∀ C, sortExistentials C tl = posLastEach tl
    | _, .nil, _ => by simp [sortExistentials, posLastEach_nil]
    | _, .existential hm, C => by simp [sortExistentials, posLastEach_existential, posLastEach_nil, hm.sorted]
    | _, .pair _ hm hm', C => by simp [sortExistentials, posLastEach_existential, posLastEach_nil, hm.sorted, hm'.sorted]
end

theorem ChainProjection.tail {polar : Bool} {gs enc : List Name} {c : Component} {cs : List Component}
    (h : ChainProjection polar gs enc (.composite (c :: cs))) : ChainProjection polar gs enc (.composite cs) := by
  let .mk h1 h2 := h
  exact .mk (fun d hd => h1 d (Projection.mem_children_tail hd)) (fun d hd => h2 d (Projection.mem_children_tail hd))

mutual
  theorem sortProjection_chain {polar : Bool} (gs : List Name) :
      ∀ (p : Projection) {enc : List Name}, ChainProjection polar gs enc p → ∀ ctx, sortProjection ctx p = posLastProjection p
    | .fact _, _, _, _ => by rw [sortProjection, posLastProjection_fact]
    | .composite cs, _, h, ctx => by rw [sortProjection, posLastProjection_composite, sortComponents_chain gs cs h ctx]

  theorem sortComponents_chain {polar : Bool} (gs : List Name) :
      ∀ (cs : List Component) {enc : List Name}, ChainProjection polar gs enc (.composite cs) → ∀ ctx,
        sortComponents ctx cs = posLastComponents cs
    | [], _, _, _ => by rw [sortComponents, posLastComponents_nil]
    | .specification n ms q :: cs, enc, h, ctx => by
      have hc : (ms, q) ∈ (Projection.composite (.specification n ms q :: cs)).children := by
        simp [Projection.children]
      let .mk h1 h2 := h
      rw [sortComponents, posLastComponents_specification, (h1 _ hc).sorted, sortProjection_chain gs q (h2 _ hc),
        sortComponents_chain gs cs h.tail]
    | .fact .. :: cs, _, h, ctx | .field .. :: cs, _, h, ctx | .hash .. :: cs, _, h, ctx => by
      simp only [sortComponents, lastComponents, sortComponents_chain gs cs h.tail]
end

/-- **A chain, sorted, is as written with its positive conditions last**: its
path condition is one on each match, and its levels are sorted in turn. So
T4's normalization (`Specification.sortPaths`) is, on a chain, T2's
(`Specification.positivesLast`), and on a chain of the first tier nothing
(`Specification.Chain.positivesLast_eq`). -/
theorem Specification.ChainBy.sortPaths {polar : Bool} {s : Specification} (hc : s.ChainBy polar) :
    s.sortPaths = s.positivesLast := by
  simp only [Specification.sortPaths, Specification.lastBy, hc.1.sorted, sortProjection_chain _ _ hc.2]

/-! ## A chain of the first tier has its positive conditions last already -/

mutual
  theorem ChainMatches.posLast_eq {ts : List Name} : ∀ {ms : List Match}, ChainMatches false ts ms → posLastIn ms = ms
    | _, .nil => by rw [posLastIn_nil]
    | _, .cons (pc := pc) _ ht hr => by
      rw [posLastIn_mk, posLastEach_path, ht.posLast_eq, hr.posLast_eq]
  theorem ChainTail.posLast_eq {h : Name} : ∀ {tl : List Condition}, ChainTail false h tl →
      positivesLast (.path pc :: posLastEach tl) = .path pc :: tl
    | _, .nil => by simp [posLastEach_nil, positivesLast]
    | _, .existential (e := e) hm => by
      rw [posLastEach_existential, posLastEach_nil, hm.posLast_eq]; cases e <;> simp [positivesLast]
end

mutual
  theorem ChainProjection.posLast_eq {gs : List Name} : ∀ (p : Projection) {enc : List Name},
      ChainProjection false gs enc p → posLastProjection p = p
    | .fact _, _, _ => by rw [posLastProjection_fact]
    | .composite cs, _, h => by rw [posLastProjection_composite, posLastComponents_chain cs h]

  theorem posLastComponents_chain {gs : List Name} : ∀ (cs : List Component) {enc : List Name},
      ChainProjection false gs enc (.composite cs) → posLastComponents cs = cs
    | [], _, _ => by rw [posLastComponents_nil]
    | .specification n ms q :: cs, _, h => by
      let .mk h1 h2 := h
      have hc : (ms, q) ∈ (Projection.composite (.specification n ms q :: cs)).children := by simp [Projection.children]
      rw [posLastComponents_specification, (h1 _ hc).posLast_eq, ChainProjection.posLast_eq q (h2 _ hc), posLastComponents_chain cs h.tail]
    | .fact .. :: cs, _, h | .field .. :: cs, _, h | .hash .. :: cs, _, h => by
      simp only [lastComponents, posLastComponents_chain cs h.tail]
end

/-- A chain of the first tier has its positive conditions last already. -/
theorem Specification.Chain.positivesLast_eq {s : Specification} (hc : s.Chain) : s.positivesLast = s := by
  simp only [Specification.lastBy, hc.1.posLast_eq, ChainProjection.posLast_eq _ hc.2]

/-! ## The feeds of a chain -/

/-- **A chain in canonical order is as written, its positive conditions
last**, whatever the labelling. -/
theorem canonBy_chain (rank : Name → Nat) {polar : Bool} {s : Specification} (hs : s.ApartLevels)
    (hc : s.ChainBy polar) : canonBy rank s = s.positivesLast := by
  rw [canonBy_contextChain rank hs hc.contextChain, hc.sortPaths]

/-- **A chain apart is in canonical order** (`Specification.inCanonOrder`),
but that each match's negative condition comes before its positive one:
renamed apart, ordered, collapsed and ordered again, it is as written with
its positive conditions moved last. A chain of the first tier is as written
(`Specification.inCanonOrder_chain`). -/
theorem Specification.inCanonOrder_chainBy {polar : Bool} {s : Specification} (hs : s.Apart) (hc : s.ChainBy polar) :
    s.inCanonOrder = s.positivesLast := by
  rw [Specification.inCanonOrder_contextChain hs hc.contextChain, hc.sortPaths]

/-- **A chain of the first tier apart is in canonical order**, whatever the
labelling: with at most one existential condition on a match, moving
positive conditions last leaves it as written. -/
theorem Specification.inCanonOrder_chain {s : Specification} (hs : s.Apart) (hc : s.Chain) : s.inCanonOrder = s := by
  rw [Specification.inCanonOrder_chainBy hs hc, hc.positivesLast_eq]

/-- **The feeds of a chain cut as written are its feeds in canonical order**
(jinaga-spec#165, T1 and T2): `buildFeeds`, which jinaga.js and Jinaga.NET
implement, and `canonFeeds`, which the replicator defines, are the same
list, with no normalization. The canonical order moves a match's positive
condition after its negative one, and the written cut reads positive
conditions only in their own order (`buildFeeds_positivesLast`). -/
theorem chain_canonFeeds {polar : Bool} {s : Specification} (hs : s.Apart) (hc : s.ChainBy polar) :
    canonFeeds s = buildFeeds s := by
  rw [canonFeeds, Specification.inCanonOrder_chainBy hs hc]
  exact buildFeeds_positivesLast s

/-- So their keys (`Specification.readKey`) are the same, feed for feed. -/
theorem chain_readKeys {polar : Bool} {s : Specification} (hs : s.Apart) (hc : s.ChainBy polar) :
    (buildFeeds s).map Specification.readKey = (canonFeeds s).map Specification.readKey := by
  rw [chain_canonFeeds hs hc]

/-! ## No feed of a chain is a product -/

/-- **Each feed of a chain hangs each match from an earlier one** (the cost
of a chain's feed, jinaga-spec#165, T1): every match of a feed in canonical
order but the first has a path condition joining a match before it. So the
matches with those joins are a tree, and a feed's tuples on a graph are at
most the product, over its matches, of the most facts one fact joins along
that path condition (argued in `docs/findings.md`, not proved). -/
theorem chain_hookedFeeds {s : Specification} {polar : Bool} (hs : s.Apart) (hc : s.ChainBy polar) :
    ∀ f ∈ canonFeeds s, Hooked [] f.matchList :=
  contextChain_hookedFeeds hs hc.contextChain

/-- **No feed of a chain is a product** (jinaga-spec#165, T1): every feed
of an apart chain, in canonical order, is joined (`Bridged`). -/
theorem chain_bridged {s : Specification} {polar : Bool} (hs : s.Apart) (hc : s.ChainBy polar) : Bridged s :=
  contextChain_bridged hs hc.contextChain

/-- **The second tier** (jinaga-spec#165, T2): an apart polar chain, whose
matches may each carry one positive existential condition beside one
negative, has joined feeds, and cut as written they are, key for key, the
replicator's. No normalization is needed: the canonical order moves each
positive condition after the negative beside it (`inCanonOrder_chainBy`),
and the written cut reads a positive condition only through `flatten`, which
lifts it into its host's level wherever it stands (`buildFeeds_positivesLast`). -/
theorem polarChain_tier {s : Specification} (ha : s.isApart = true) (hc : isPolarChain s = true) :
    Bridged s ∧ (buildFeeds s).map Specification.readKey = (canonFeeds s).map Specification.readKey :=
  have hs := (Specification.isApart_iff s).1 ha
  have hc := (isPolarChain_iff s).1 hc
  ⟨chain_bridged hs hc, chain_readKeys hs hc⟩

/-- **A chain is a polar chain**, decided: the first tier is inside the second. -/
theorem isChain_polar {s : Specification} (hc : isChain s = true) : isPolarChain s = true :=
  (isPolarChain_iff s).2 ((isChain_iff s).1 hc).polar

/-- **The first tier** (jinaga-spec#165, T1): an apart chain's feeds are
joined, and cut as written they are, key for key, the replicator's. -/
theorem chain_tier {s : Specification} (ha : s.isApart = true) (hc : isChain s = true) :
    Bridged s ∧ (buildFeeds s).map Specification.readKey = (canonFeeds s).map Specification.readKey :=
  polarChain_tier ha (isChain_polar hc)

/-- **The second tier, as a client checks it**: reduce the givens'
conditions, rename apart (`withDistinctLabels`), then check `isPolarChain`.
As for the first tier, the renamed read's feeds cut as written are, key for
key, the read's feeds in canonical order, and they are joined. -/
theorem polarChain_tier_renamed {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) (hc : isPolarChain (withDistinctLabels s) = true) :
    Bridged s ∧ (buildFeeds (withDistinctLabels s)).map Specification.readKey = (canonFeeds s).map Specification.readKey := by
  have ha := withDistinctLabels_apart hwf hg
  have hc := (isPolarChain_iff _).1 hc
  have he : canonFeeds (withDistinctLabels s) = canonFeeds s := by
    simp only [canonFeeds, Specification.inCanonOrder, withDistinctLabels_eq_self_of_wellFormed ha.1 ha.2.1]
  exact ⟨fun f hf => chain_bridged ha hc f (he ▸ hf), he ▸ chain_readKeys ha hc⟩

/-- **The first tier, as a client checks it**: reduce the givens' conditions,
rename apart (`withDistinctLabels`, as jinaga.js does before it builds
feeds), then check `isChain`. A read whose descendants are well formed, whose
givens are named once, and which renamed apart is a chain, has joined feeds
(`Bridged`), and the renamed read's feeds cut as written are, key for key,
the read's feeds in canonical order. Renaming is needed: a chain whose
sibling conditions reuse a label is not apart, and its feeds cut as written
can differ from the canonical ones (`reused-label`, `ChainCases.lean`). -/
theorem chain_tier_renamed {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) (hc : isChain (withDistinctLabels s) = true) :
    Bridged s ∧ (buildFeeds (withDistinctLabels s)).map Specification.readKey = (canonFeeds s).map Specification.readKey :=
  polarChain_tier_renamed hwf hg (isChain_polar hc)

end JinagaSpec
