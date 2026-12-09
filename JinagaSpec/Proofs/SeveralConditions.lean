import JinagaSpec.Proofs.ContextChainFeeds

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

`contextChains_tier` collects them from the checks, and
`contextChains_tier_renamed` as a client checks them, after renaming apart.
-/
namespace JinagaSpec

/-- **A level that hangs is rooted**: every match at every depth has a path
condition. -/
theorem Hangs.rooted {ts : List Name} {ms : List Match} (h : Hangs ts ms) : RootedMatches ms := by
  induction h with
  | nil => simp [RootedMatches]
  | @cons ts u cs rest hpc _ _ ihe ihr =>
    obtain ⟨pc, hpc, -⟩ := hpc
    have hcs : ∀ cs' : List Condition, (∀ e ns, .existential e ns ∈ cs' → RootedMatches ns) → RootedConditions cs' := by
      intro cs'
      induction cs' with
      | nil => intro; simp [RootedConditions]
      | cons c cs' ih =>
        intro hr
        cases c with
        | path => rw [RootedConditions]; exact ih fun e ns h => hr e ns (.tail _ h)
        | existential e ns => rw [RootedConditions]; exact ⟨hr e ns (.head _), ih fun e ns h => hr e ns (.tail _ h)⟩
    rw [RootedMatches]
    exact ⟨⟨_, hpc, rfl⟩, hcs cs ihe, ihr⟩

/-- Every path of a projection each of whose child specifications is rooted is
rooted. -/
theorem EachChild.rooted {P : List Name → List Match → Prop} (hP : ∀ enc ms, P enc ms → RootedMatches ms) :
    ∀ {p : Projection} {enc : List Name}, EachChild P enc p → ∀ x ∈ p.paths, RootedMatches x.1
  | p, enc, .mk h1 h2, x, hx => by
    rcases mem_paths.1 hx with rfl | ⟨c, hc, y, hy, rfl⟩
    · simp [RootedMatches]
    · have := Projection.sizeOf_children hc
      exact rootedMatches_append.2 ⟨hP _ _ (h1 c hc), EachChild.rooted hP (h2 c hc) y hy⟩
termination_by p => sizeOf p

/-- **Every descendant of a context chain is rooted.** -/
theorem contextChainBy_rooted {several : Bool} {s : Specification} (hc : s.ContextChainBy several) :
    ∀ d ∈ s.descendants, RootedMatches d.matchList := by
  simp only [Specification.descendants, List.forall_mem_map]
  exact fun x hx => rootedMatches_append.2 ⟨hc.1.hangs.rooted, (hc.2.imp fun _ _ h => h.hangs).rooted
    (fun _ _ h => h.rooted) x hx⟩

/-- Each level of a level that hangs, in a hooked context holding its targets,
is hooked after its context. -/
theorem levelsOf_hooked : ∀ (X ms : List Match) (ts : List Name), Hangs ts ms → Hooked [] X →
    (X = [] ∨ ∀ t ∈ ts, t ∈ names X) → ∀ x ∈ levelsOf X ms, Hooked [] (x.1 ++ level x.2)
  | X, ms, ts, h, hX, hts, x, hx => by
    have hE : Hooked [] (X ++ level ms) :=
      (hooked_append _ _ _).2 ⟨hX, h.hooked (hts.imp (fun e => by rw [e]; rfl) id)⟩
    rw [levelsOf] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hE
    obtain ⟨⟨ns, hns⟩, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨y, hy, hc⟩ := h.negatives ns hns
    have := sizeOf_negativesOf ns hns
    exact levelsOf_hooked _ ns [y] hc hE (.inr fun t ht => by
      rw [List.mem_singleton.1 ht, names_append, names_level]; exact List.mem_append_right _ hy) x hx
termination_by _ ms => sizeOf ms

/-- Each level of the child specifications of a projection that hang is
hooked after its context. -/
theorem projectionLevels_hooked (gs : List Name) : ∀ (p : Projection) (enc : List Name) (X : List Match),
    EachChild (fun enc ms => Hangs (childTargets gs enc) ms) enc p → Hooked [] X →
    (∀ e ∈ enc, e ∈ names X) → (enc = [] → X = []) → ∀ x ∈ projectionLevels X p, Hooked [] (x.1 ++ level x.2)
  | p, enc, X, .mk h1 h2, hX, he, h0, x, hx => by
    rw [projectionLevels] at hx
    obtain ⟨⟨c, hc⟩, -, hx⟩ := List.mem_flatMap.1 hx
    have hts : X = [] ∨ ∀ t ∈ childTargets gs enc, t ∈ names X := by
      unfold childTargets
      split
      · exact .inl (h0 (List.isEmpty_iff.1 ‹_›))
      · exact .inr he
    have hE : Hooked [] (X ++ level c.1) :=
      (hooked_append _ _ _).2 ⟨hX, (h1 c hc).hooked (hts.imp (fun e => by rw [e]; rfl) id)⟩
    have := Projection.sizeOf_children hc
    rcases List.mem_append.1 hx with hx | hx
    · exact levelsOf_hooked X c.1 _ (h1 c hc) hX hts x hx
    · refine projectionLevels_hooked gs c.2 _ _ (h2 c hc) hE (fun e he' => ?_) (fun h => ?_) x hx
      · rw [names_append, names_level]
        rcases List.mem_append.1 he' with he' | he'
        · exact List.mem_append_left _ (he e he')
        · exact List.mem_append_right _ (mem_names_flatten he')
      · obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
        rw [h0 h1, List.map_eq_nil_iff.1 h2]; simp [level, flatten, flattenMatches]
termination_by p => sizeOf p

/-- **No level of a context chain apart is a product**, of either tier. -/
theorem contextChainBy_productFree {several : Bool} {s : Specification} (hs : s.Apart)
    (hc : s.ContextChainBy several) : ProductFree s := by
  intro x hx
  rw [withDistinctLabels_eq_self_of_wellFormed hs.1 hs.2.1, Specification.levels, List.mem_append] at hx
  refine Hooked.linked ?_
  rcases hx with hx | hx
  · exact levelsOf_hooked [] _ _ hc.1.hangs trivial (.inl rfl) x hx
  · refine projectionLevels_hooked _ _ _ _ (hc.2.imp fun _ _ h => h.hangs) (hc.1.hangs.hooked (.inl rfl))
      (fun e he => by rw [names_level]; exact mem_names_flatten he) (fun h => ?_) x hx
    rw [List.map_eq_nil_iff.1 h]; simp [level, flatten, flattenMatches]

/-- **The feeds of a context chain apart cover it**, of either tier, however
its conditions are written: a replica holding the givens and every fact the
feeds deliver, with its predecessors, reads what the replicator reads
(`feeds_cover`). -/
theorem contextChainBy_cover {several : Bool} {s : Specification} {g : Graph} {B : List Fact} (hs : s.Apart)
    (hc : s.ContextChainBy several) (hf : Fresh g B) {env : Env} (henv : Settled B env)
    (hgiv : ∀ l ∈ s.given, g.has env l = true) (hdel : ∀ id ∈ delivered s (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r :=
  feeds_cover hs.1 hs.2.1 (contextChainBy_rooted hc) hf henv hgiv hdel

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
