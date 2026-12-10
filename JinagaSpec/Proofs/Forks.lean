import JinagaSpec.Proofs.ContextChainFeeds

/-!
# Forks (jinaga-spec#165, T6)

The sixth tier is a specification in which every match hangs from an earlier
one (`Specification.Forked`, decided by `isForked`): a later match of a level
joins some earlier match of its level, not only the one before it; a further
path condition may join anything in scope; an existential condition's first
match joins its host, and the condition may also name the earlier matches of
its host's level; any number of existential conditions on a match. Its feeds
are cut as written (`buildFeeds`), and may depend on the writing order, as
the fifth tier's do. What it proves holds for every writing that keeps the
predicate, and the predicate reads a match's conditions as a set:

* `tierBy_linked` (`Proofs/ContextChainFeeds.lean`): no feed cut as written
  is a product;
* `tierBy_productFree`: no level is a product (`ProductFree`);
* `tierBy_rooted`: every match at every depth has a path condition, the
  hypothesis `feeds_cover` adds to an apart read's;
* `tierBy_cover`: so a replica holding what the feeds deliver, with its
  predecessors, reads what the replicator reads, child specifications
  included.

Each is stated of `Specification.TierBy several forks`, so of the fourth and
fifth tiers too (`Proofs/SeveralConditions.lean`), which are its case
`forks = false`; a context chain is forked
(`Specification.ContextChainBy.forks`). `forked_tier` collects them from the
checks, and `forked_tier_renamed` as a client checks them, after renaming
apart.
-/
namespace JinagaSpec

/-- **A level of a tier is rooted**: every match at every depth has a path
condition. -/
theorem LevelBy.rooted {several forks : Bool} {X A ts : List Name} {ms : List Match}
    (h : LevelBy several forks X A ts ms) : RootedMatches ms := by
  induction h with
  | nil => simp [RootedMatches]
  | @cons _ _ _ u cs _ hpc _ _ _ _ _ _ ihe ihr =>
    obtain ⟨pc, hpc, -⟩ := hpc
    rw [RootedMatches]; exact ⟨⟨_, mem_pathsOf.1 hpc, rfl⟩, (rootedConditions_existentials cs).2 ihe, ihr⟩

/-- Every path of a projection has a property of match lists closed under
appending if each of its child specifications has it. -/
theorem EachChild.paths {P : List Name → List Match → Prop} {Q : List Match → Prop} (h0 : Q [])
    (happ : ∀ a b, Q a → Q b → Q (a ++ b)) (hP : ∀ enc ms, P enc ms → Q ms) :
    ∀ {p : Projection} {enc : List Name}, EachChild P enc p → ∀ x ∈ p.paths, Q x.1
  | p, enc, .mk h1 h2, x, hx => by
    rcases mem_paths.1 hx with rfl | ⟨c, hc, y, hy, rfl⟩
    · exact h0
    · have := Projection.sizeOf_children hc
      exact happ _ _ (hP _ _ (h1 c hc)) (EachChild.paths h0 happ hP (h2 c hc) y hy)
termination_by p => sizeOf p

/-- **Every descendant of a tier has a property of match lists** closed under
appending that every level of a tier has. -/
theorem tierBy_descendants {several forks : Bool} {s : Specification} {Q : List Match → Prop} (h0 : Q [])
    (happ : ∀ a b, Q a → Q b → Q (a ++ b))
    (hl : ∀ {X A ts : List Name} {ms : List Match}, LevelBy several forks X A ts ms → Q ms)
    (hc : s.TierBy several forks) : ∀ d ∈ s.descendants, Q d.matchList := by
  simp only [Specification.descendants, List.forall_mem_map]
  exact fun x hx => happ _ _ (hl hc.1) (EachChild.paths h0 happ (fun _ _ h => hl h) hc.2 x hx)

/-- **Every descendant of a tier is rooted.** -/
theorem tierBy_rooted {several forks : Bool} {s : Specification} (hc : s.TierBy several forks) :
    ∀ d ∈ s.descendants, RootedMatches d.matchList :=
  tierBy_descendants (by simp [RootedMatches]) (fun _ _ ha hb => rootedMatches_append.2 ⟨ha, hb⟩) LevelBy.rooted hc

/-- Each level of a level that hangs, in a hooked context holding its targets
(none if it has none), is hooked after its context. -/
theorem levelsOf_hooked : ∀ (X ms : List Match) (ts : List Name), Hangs ts ms → Hooked [] X →
    (ts = [] → X = []) → (∀ t ∈ ts, t ∈ names X) → ∀ x ∈ levelsOf X ms, Hooked [] (x.1 ++ level x.2)
  | X, ms, ts, h, hX, h0, hts, x, hx => by
    have hE : Hooked [] (X ++ level ms) :=
      (hooked_append _ _ _).2 ⟨hX, h.hooked (fun e => by rw [h0 e]; rfl) hts⟩
    rw [levelsOf] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hE
    obtain ⟨⟨ns, hns⟩, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨T, hT, hTm, hc⟩ := h.negatives ns hns
    have := sizeOf_negativesOf ns hns
    exact levelsOf_hooked _ ns T hc hE (fun e => absurd e hT) (fun t ht => by
      rw [names_append, names_level]
      exact (hTm t ht).elim (fun h => List.mem_append_left _ (hts t h)) (List.mem_append_right _)) x hx
termination_by _ ms => sizeOf ms

/-- Each level of the child specifications of a projection that hang is
hooked after its context. -/
theorem projectionLevels_hooked : ∀ (p : Projection) (enc : List Name) (X : List Match),
    EachChild Hangs enc p → Hooked [] X →
    (∀ e ∈ enc, e ∈ names X) → (enc = [] → X = []) → ∀ x ∈ projectionLevels X p, Hooked [] (x.1 ++ level x.2)
  | p, enc, X, .mk h1 h2, hX, he, h0, x, hx => by
    rw [projectionLevels] at hx
    obtain ⟨⟨c, hc⟩, -, hx⟩ := List.mem_flatMap.1 hx
    have hE : Hooked [] (X ++ level c.1) :=
      (hooked_append _ _ _).2 ⟨hX, (h1 c hc).hooked (fun e => by rw [h0 e]; rfl) he⟩
    have := Projection.sizeOf_children hc
    rcases List.mem_append.1 hx with hx | hx
    · exact levelsOf_hooked X c.1 _ (h1 c hc) hX h0 he x hx
    · refine projectionLevels_hooked c.2 _ _ (h2 c hc) hE (fun e he' => ?_) (fun h => ?_) x hx
      · rw [names_append, names_level]
        rcases List.mem_append.1 he' with he' | he'
        · exact List.mem_append_left _ (he e he')
        · exact List.mem_append_right _ (mem_names_flatten he')
      · obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
        rw [h0 h1, List.map_eq_nil_iff.1 h2]; simp [level, flatten, flattenMatches]
termination_by p => sizeOf p

/-- **No level of a tier apart is a product.** -/
theorem tierBy_productFree {several forks : Bool} {s : Specification} (hs : s.Apart)
    (hc : s.TierBy several forks) : ProductFree s := by
  intro x hx
  rw [withDistinctLabels_eq_self_of_wellFormed hs.1 hs.2.1, Specification.levels, List.mem_append] at hx
  refine Hooked.linked ?_
  rcases hx with hx | hx
  · exact levelsOf_hooked [] _ _ hc.hangs.1 trivial (fun _ => rfl) (by simp) x hx
  · refine projectionLevels_hooked _ _ _ hc.hangs.2 (hc.hangs.1.hooked (fun _ => rfl) (by simp))
      (fun e he => by rw [names_level]; exact mem_names_flatten he) (fun h => ?_) x hx
    rw [List.map_eq_nil_iff.1 h]; simp [level, flatten, flattenMatches]

/-- **The feeds of a tier apart cover it**, however its conditions are
written: a replica holding the givens and every fact the feeds deliver, with
its predecessors, reads what the replicator reads (`feeds_cover`). -/
theorem tierBy_cover {several forks : Bool} {s : Specification} {g : Graph} {B : List Fact} (hs : s.Apart)
    (hc : s.TierBy several forks) (hf : Fresh g B) {env : Env} (henv : Settled B env)
    (hgiv : ∀ l ∈ s.given, g.has env l = true) (hdel : ∀ id ∈ delivered s (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r :=
  feeds_cover hs.1 hs.2.1 (tierBy_rooted hc) hf henv hgiv hdel

/-- **The sixth tier** (jinaga-spec#165, T6): an apart forked specification.
Its feeds cut as written are joined, none of its levels is a product, and
every match at every depth has a path condition, so that its feeds cover it
(`tierBy_cover`). Nothing is claimed of the canonical feeds. -/
theorem forked_tier {s : Specification} (ha : s.isApart = true) (hc : isForked s = true) :
    (∀ f ∈ buildFeeds s, Linked (level f.matchList)) ∧ ProductFree s ∧
      ∀ d ∈ s.descendants, RootedMatches d.matchList :=
  have hs := (Specification.isApart_iff s).1 ha
  have hc := (isForked_iff s).1 hc
  ⟨tierBy_linked hc, tierBy_productFree hs hc, tierBy_rooted hc⟩

/-- **The sixth tier, as a client checks it**: reduce the givens'
conditions, rename apart, check `isForked`, and cut the feeds as written. -/
theorem forked_tier_renamed {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hg : (s.given.map (·.name)).Nodup) (hc : isForked (withDistinctLabels s) = true) :
    (∀ f ∈ buildFeeds (withDistinctLabels s), Linked (level f.matchList)) ∧ ProductFree s ∧
      ∀ d ∈ (withDistinctLabels s).descendants, RootedMatches d.matchList := by
  have ha := withDistinctLabels_apart hwf hg
  have hc := (isForked_iff _).1 hc
  refine ⟨tierBy_linked hc, fun x hx => ?_, tierBy_rooted hc⟩
  have := tierBy_productFree ha hc
  rw [ProductFree, withDistinctLabels_eq_self_of_wellFormed ha.1 ha.2.1] at this
  exact this x hx

end JinagaSpec
