import JinagaSpec.Proofs.Cover
import JinagaSpec.WellFormed

/-!
# Child specifications

A child specification is a specification: one with the same givens, whose
matches are its parent's followed by its own (`Specification.descendants`). The
feeds of a specification are the flat feeds of its descendants
(`mem_buildFeeds`): `projectionFeeds` hands each positive feed on to the
children's matches, which is what walking the parent's matches and then the
child's does. So every requirement of a specification with child
specifications follows from the same requirement of its descendants, which
have none:

* `buildFeeds_feedShape` and `buildFeeds_nodup` (append-only);
* `feeds_defer` (deferral): each feed is one of a descendant's, and defers the
  details of each entity that descendant matches, a child specification's
  entities included;
* `feeds_cover` (consistency): a replica reads the replicator's results, child
  specifications' included, at every depth, because the flat feeds give it the
  replicator's solutions of each descendant's matches (`flatFeeds_cover`), and
  those determine the nested results (`reads_congr`);
* `feed_converges`.
-/
namespace JinagaSpec

/-! ## The feeds of a specification are the flat feeds of its descendants -/

mutual
  /-- A walk whose continuation hands each partial to any of the continuations
  `k' i` makes the feeds of any of the walks with `k' i`. Excluding feeds do not
  depend on the continuation, so `I` must not be empty. -/
  theorem levelFeeds_mem_iff {ι : Type} (dep : Cutting) (I : List ι) (hI : I ≠ []) :
      ∀ (k : List Match → List (List Match)) (k' : ι → List Match → List (List Match)),
        (∀ Q F, F ∈ k Q ↔ ∃ i ∈ I, F ∈ k' i Q) →
        ∀ (X P before ms F : List Match), F ∈ levelFeeds dep k X P before ms ↔
          ∃ i ∈ I, F ∈ levelFeeds dep (k' i) X P before ms
    | k, k', hk, X, P, before, [], F => by simp only [levelFeeds]; exact hk P F
    | k, k', hk, X, P, before, m :: rest, F => by
      simp only [levelFeeds]
      exact negFeeds_mem_iff dep I hI _ (fun i Q => levelFeeds dep (k' i) X Q (before ++ [m]) rest)
        (fun Q F => levelFeeds_mem_iff dep I hI k k' hk X Q _ rest F) _ _ _ F
  termination_by _ _ _ _ _ _ ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  theorem negFeeds_mem_iff {ι : Type} (dep : Cutting) (I : List ι) (hI : I ≠ []) :
      ∀ (k : List Match → List (List Match)) (k' : ι → List Match → List (List Match)),
        (∀ Q F, F ∈ k Q ↔ ∃ i ∈ I, F ∈ k' i Q) →
        ∀ (c : Cut) (Q : List Match) (negs : List (List Match)) (F : List Match),
          F ∈ negFeeds dep k c Q negs ↔ ∃ i ∈ I, F ∈ negFeeds dep (k' i) c Q negs
    | k, k', hk, c, Q, [], F => by simp only [negFeeds]; exact hk Q F
    | k, k', hk, c, Q, ns :: rest, F => by
      have hl : ∀ ns' ∈ negativesOf ns,
          (F ∈ levelFeeds dep (fun Q' => negFeeds dep k (c.next ns (some (Q'.drop Q.length))) Q' rest)
              (cutAt dep c Q ns ++ level ns) (Q ++ level ns) [] ns' ↔
            ∃ i ∈ I, F ∈ levelFeeds dep (fun Q' => negFeeds dep (k' i) (c.next ns (some (Q'.drop Q.length))) Q' rest)
              (cutAt dep c Q ns ++ level ns) (Q ++ level ns) [] ns') := fun ns' _ =>
        levelFeeds_mem_iff dep I hI _ _ (fun Q' F => negFeeds_mem_iff dep I hI k k' hk _ Q' rest F) _ _ _ ns' F
      have hn := negFeeds_mem_iff dep I hI k k' hk (c.next ns none) (addLast (.existential false (level ns)) Q) rest F
      obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil I hI
      simp only [negFeeds, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
        Subtype.exists, hn]
      constructor
      · rintro (h | ⟨i, hi, h⟩ | ⟨ns', hns', h⟩)
        · exact ⟨i0, hi0, Or.inl h⟩
        · exact ⟨i, hi, Or.inr (Or.inl h)⟩
        · obtain ⟨i, hi, h⟩ := (hl ns' hns').mp h
          exact ⟨i, hi, Or.inr (Or.inr ⟨ns', hns', h⟩)⟩
      · rintro ⟨i, hi, h | h | ⟨ns', hns', h⟩⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨i, hi, h⟩)
        · exact Or.inr (Or.inr ⟨ns', hns', (hl ns' hns').mpr ⟨i, hi, h⟩⟩)
  termination_by _ _ _ _ _ negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

theorem mem_paths {p : Projection} {x : List Match × Projection} :
    x ∈ p.paths ↔ x = ([], p) ∨ ∃ c ∈ p.children, ∃ y ∈ c.2.paths, (c.1 ++ y.1, y.2) = x := by
  rw [Projection.paths]; simp

theorem paths_ne_nil (p : Projection) : p.paths ≠ [] := by
  rw [Projection.paths]; exact List.cons_ne_nil _ _

/-- A projection's paths, each as the matches of each child specification it
goes through, in order: `Projection.paths` joins them (`paths_segments`). -/
def Projection.segments : Projection → List (List (List Match) × Projection)
  | p => ([], p) :: p.children.attach.flatMap fun ⟨c, _⟩ => c.2.segments.map fun x => (c.1 :: x.1, x.2)
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

theorem mem_segments {p : Projection} {y : List (List Match) × Projection} :
    y ∈ p.segments ↔ y = ([], p) ∨ ∃ c ∈ p.children, ∃ x ∈ c.2.segments, (c.1 :: x.1, x.2) = y := by
  rw [Projection.segments]; simp

theorem paths_segments : ∀ p : Projection, p.paths = p.segments.map fun x => (x.1.flatten, x.2)
  | p => by
    rw [Projection.paths, Projection.segments, List.map_cons, List.map_flatMap]
    refine congrArg _ (congrArg (List.flatMap · _) (funext fun ⟨c, hc⟩ => ?_))
    show List.map _ c.2.paths = List.map _ (List.map _ c.2.segments)
    rw [paths_segments c.2, List.map_map, List.map_map]; rfl
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

/-- The specification a path of the projection reads is a descendant. -/
theorem mem_descendants {s : Specification} {x : List Match × Projection} (hx : x ∈ s.projection.paths) :
    (⟨s.given, s.matchList ++ x.1, x.2⟩ : Specification) ∈ s.descendants := List.mem_map_of_mem hx

theorem segment_descendant {s : Specification} {y : List (List Match) × Projection} (hy : y ∈ s.projection.segments) :
    (⟨s.given, s.matchList ++ y.1.flatten, y.2⟩ : Specification) ∈ s.descendants :=
  mem_descendants (by rw [paths_segments]; exact List.mem_map_of_mem (f := fun x => (x.1.flatten, x.2)) hy)

theorem segments_ne_nil (p : Projection) : p.segments ≠ [] := by
  rw [Projection.segments]; exact List.cons_ne_nil _ _

/-- **Going on to a projection's feeds is going on through the matches of each
child specification of any of its paths**, either cut, each child's walk with
the feed it starts from as its context. -/
theorem mem_projectionFeedsBy (dep : Cutting) : ∀ (p : Projection) (Q F : List Match),
    F ∈ projectionFeeds dep p Q ↔ ∃ x ∈ p.segments, F ∈ segK dep (fun P => [P]) x.1 Q
  | p, Q, F => by
    have hc : ∀ c ∈ p.children, (F ∈ levelFeeds dep (projectionFeeds dep c.2) Q Q [] c.1 ↔
        ∃ y ∈ c.2.segments, F ∈ segK dep (fun P => [P]) (c.1 :: y.1) Q) := fun c _ =>
      levelFeeds_mem_iff dep c.2.segments (segments_ne_nil _) _ (fun y Q' => segK dep (fun P => [P]) y.1 Q')
        (fun Q' F => mem_projectionFeedsBy dep c.2 Q' F) Q Q [] c.1 F
    rw [projectionFeeds, Projection.segments]
    simp only [List.mem_cons, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map]
    constructor
    · rintro (rfl | ⟨c, hc', h⟩)
      · exact ⟨_, .inl rfl, by simp [segK]⟩
      · obtain ⟨y, hy, h⟩ := (hc c hc').mp h
        exact ⟨_, .inr ⟨c, hc', y, hy, rfl⟩, h⟩
    · rintro ⟨x, rfl | ⟨c, hc', y, hy, rfl⟩, h⟩
      · exact .inl (by simpa [segK] using h)
      · exact .inr ⟨c, hc', (hc c hc').mpr ⟨y, hy, h⟩⟩
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- Cut as written, walking each child's matches in turn is walking them all. -/
theorem segK_false : ∀ (segs : List (List Match)) (Q : List Match),
    segK .written (fun P => [P]) segs Q = levelFeeds .written (fun P => [P]) [] Q [] segs.flatten
  | [], Q => by simp [segK, levelFeeds]
  | ms :: segs, Q => by
    rw [segK, List.flatten_cons, levelFeeds_append]
    simp only [levelFeeds_written_nil]
    exact congrArg (levelFeeds .written · [] Q [] ms) (funext (segK_false segs))

/-- Going on to a projection's feeds is going on through the matches of any of
its paths. -/
theorem mem_projectionFeeds (p : Projection) (Q F : List Match) :
    F ∈ projectionFeeds .written p Q ↔ ∃ x ∈ p.paths, F ∈ levelFeeds .written (fun P => [P]) [] Q [] x.1 := by
  simp only [mem_projectionFeedsBy, paths_segments, segK_false, List.mem_map]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨_, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, e⟩, h⟩ => ⟨x, hx, by subst e; exact h⟩⟩

theorem mem_feedsOf {s : Specification} {Fs : List (List Match)} {α : Type} {X : List α}
    {G : α → List (List Match)} (h : ∀ F, F ∈ Fs ↔ ∃ x ∈ X, F ∈ G x) (f : Specification) :
    f ∈ feedsOf s Fs ↔ ∃ x ∈ X, f ∈ feedsOf s (G x) := by
  simp only [feedsOf, List.mem_filter, List.mem_map, h]
  constructor
  · rintro ⟨⟨F, ⟨x, hx, hF⟩, rfl⟩, ht⟩; exact ⟨x, hx, ⟨F, hF, rfl⟩, ht⟩
  · rintro ⟨x, hx, ⟨F, hF, rfl⟩, ht⟩; exact ⟨⟨F, ⟨x, hx, hF⟩, rfl⟩, ht⟩

/-- The walk of a specification, either cut, is the walk through its matches,
then the matches of each child specification on a path of its projection,
each walked with the feed it starts from as its context. -/
theorem mem_walk (dep : Cutting) (s : Specification) (F : List Match) :
    F ∈ levelFeeds dep (projectionFeeds dep s.projection) [] [] [] s.matchList ↔
      ∃ x ∈ s.projection.segments, F ∈ levelFeeds dep (segK dep (fun P => [P]) x.1) [] [] [] s.matchList :=
  levelFeeds_mem_iff dep _ (segments_ne_nil _) _ _ (mem_projectionFeedsBy dep _) [] [] [] s.matchList F

/-- Cut as written, the walk of a specification is the walks of the matches of
its descendants. -/
theorem mem_walk_false (s : Specification) (F : List Match) :
    F ∈ levelFeeds .written (projectionFeeds .written s.projection) [] [] [] s.matchList ↔
      ∃ x ∈ s.projection.paths, F ∈ levelFeeds .written (fun P => [P]) [] [] [] (s.matchList ++ x.1) := by
  rw [levelFeeds_mem_iff .written _ (paths_ne_nil _) _ _ (mem_projectionFeeds _) [] [] [] s.matchList F]
  simp only [levelFeeds_append, levelFeeds_written_nil]

/-- **The feeds of a specification are the flat feeds of its descendants.** -/
theorem mem_buildFeeds {s : Specification} {f : Specification} :
    f ∈ buildFeeds s ↔ ∃ d ∈ s.descendants, f ∈ flatFeeds .written d := by
  rw [buildFeeds, buildFeedsBy, mem_feedsOf (mem_walk_false s)]
  simp only [Specification.descendants, List.mem_map]
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨_, ⟨x, hx, rfl⟩, h⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩; exact ⟨x, hx, h⟩

/-! ## The requirements -/

/-- **Append-only.** Every feed has one level of negative condition, over
matches with only path conditions. -/
theorem buildFeeds_feedShape (s : Specification) : ∀ f ∈ buildFeeds s, FeedShape f.matchList :=
  buildFeedsBy_feedShape .written s

/-- Every feed binds each of its labels once, none of them a given: what
`feed_grow` needs, with `buildFeeds_feedShape`, to page it by bookmark. -/
theorem buildFeeds_nodup {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) : ∀ f ∈ buildFeeds s, (names f.matchList).Nodup := fun f hf => by
  obtain ⟨d, hdd, hf⟩ := mem_buildFeeds.mp hf
  exact flatFeeds_nodup (hwf d hdd) (hd d hdd) f hf

/-- **Deferral.** Every feed is a feed of one of the specification's
descendants, the specification or one of its child specifications at any
depth, and binds only its labels. And it carries any of the details of one of
that descendant's top-level matches `m`, the matches after it, only for tuples
at which each of `m`'s negative conditions, with its positive conditions
joined, is either not witnessed, or has a witness with a fact of one of its own
negative conditions.

So a new client is not sent the details of an entity excluded by a fact that
nothing has tried to cancel, a child specification's facts about it included:
the names of a deleted menu item, while no restore of its delete exists.
No feeds can do better. `restore-revoked-and-unrevoked` (`FeedCases.lean`) is
an entity excluded, its one witness standing, whose details these feeds carry,
and any consistent, append-only feeds carry them on such a graph
(`exact_deferral_impossible`, `Proofs/Contested.lean`). -/
theorem feeds_defer {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (G : Graph) (env : Env) :
    ∀ f ∈ buildFeeds s, ∃ d ∈ s.descendants, (∀ x ∈ names f.matchList, x ∈ declaredMatches d.matchList) ∧
      ∀ a m b, d.matchList = a ++ m :: b → (∃ y ∈ names (flatten b), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns := by
  intro f hf
  obtain ⟨d, hdd, hf⟩ := mem_buildFeeds.mp hf
  refine ⟨d, hdd, fun x hx => ?_, fun a m b hs => flatFeeds_defer (hwf d hdd) (hd d hdd) hs G env f hf⟩
  obtain ⟨hf, -⟩ := List.mem_filter.mp hf
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hf
  exact mem_within (levelFeeds_within (hwf d hdd) (hd d hdd) F hF) hx

/-! ## Consistency -/

/-- A solution of `ms` that a solution of `X` goes on from, binding nothing of
`ms` again, is determined by it. -/
theorem prefix_unique {G1 G2 : Graph} {env σ1 σ2 τ : Env} {ms X : List Match}
    (h1 : σ1 ∈ evalMatches G1 env ms) (h2 : σ2 ∈ evalMatches G2 env ms)
    (hτ1 : τ ∈ evalMatches G1 σ1 X) (hτ2 : τ ∈ evalMatches G2 σ2 X) (hdis : ∀ x ∈ names ms, x ∉ names X) :
    σ1 = σ2 :=
  eq_of_agree h1 h2 fun x hx => by
    rw [← evalMatches_frame hτ1 x (hdis x hx), ← evalMatches_frame hτ2 x (hdis x hx)]

/-- Two graphs with the same solutions of `ms ++ X` from `env` have the same
solutions of `X` from any solution of `ms` they share. -/
theorem prefix_iff {G1 G2 : Graph} {env σ : Env} {ms X : List Match}
    (h1 : σ ∈ evalMatches G1 env ms) (h2 : σ ∈ evalMatches G2 env ms) (hdis : ∀ x ∈ names ms, x ∉ names X)
    (h : ∀ τ, τ ∈ evalMatches G1 env (ms ++ X) ↔ τ ∈ evalMatches G2 env (ms ++ X)) :
    ∀ τ, τ ∈ evalMatches G1 σ X ↔ τ ∈ evalMatches G2 σ X := by
  have go : ∀ {G G' : Graph}, σ ∈ evalMatches G env ms → σ ∈ evalMatches G' env ms →
      (∀ τ, τ ∈ evalMatches G env (ms ++ X) → τ ∈ evalMatches G' env (ms ++ X)) →
      ∀ τ, τ ∈ evalMatches G σ X → τ ∈ evalMatches G' σ X := fun hG hG' h τ hτ => by
    obtain ⟨σ', hσ', hτ'⟩ := mem_evalMatches_append.mp (h τ (mem_evalMatches_append.mpr ⟨σ, hG, hτ⟩))
    exact prefix_unique hG hσ' hτ hτ' hdis ▸ hτ'
  exact fun τ => ⟨go h1 h2 (fun τ => (h τ).mp) τ, go h2 h1 (fun τ => (h τ).mpr) τ⟩

theorem names_sub_declared {ms : List Match} {x : Name} (h : x ∈ names ms) : x ∈ declaredMatches ms :=
  mem_within (within_level ms) (List.mem_append_left _ (by rw [names_level]; exact mem_names_flatten h))

/-- Matching a child's listed results to its solutions, in both directions,
respects solutions and readings that agree. -/
theorem matched_congr {A A' : Env → Prop} {R R' : Env → Result → Prop} {l : List Result}
    (hA : ∀ τ, A τ ↔ A' τ) (hR : ∀ τ, A τ → ∀ r, R τ r ↔ R' τ r) :
    ((∀ r ∈ l, ∃ τ, A τ ∧ R τ r) ∧ ∀ τ, A τ → ∃ r ∈ l, R τ r) ↔
      ((∀ r ∈ l, ∃ τ, A' τ ∧ R' τ r) ∧ ∀ τ, A' τ → ∃ r ∈ l, R' τ r) := by
  have go : ∀ {A A' : Env → Prop} {R R' : Env → Result → Prop}, (∀ τ, A τ ↔ A' τ) →
      (∀ τ, A τ → ∀ r, R τ r ↔ R' τ r) →
      ((∀ r ∈ l, ∃ τ, A τ ∧ R τ r) ∧ ∀ τ, A τ → ∃ r ∈ l, R τ r) →
      ((∀ r ∈ l, ∃ τ, A' τ ∧ R' τ r) ∧ ∀ τ, A' τ → ∃ r ∈ l, R' τ r) :=
    fun hA hR ⟨h1, h2⟩ => ⟨fun r hr => let ⟨τ, ha, h⟩ := h1 r hr; ⟨τ, (hA τ).mp ha, (hR τ ha r).mp h⟩,
      fun τ ha => let ⟨r, hr, h⟩ := h2 τ ((hA τ).mpr ha); ⟨r, hr, (hR τ ((hA τ).mpr ha) r).mp h⟩⟩
  exact ⟨go hA hR, go (fun τ => (hA τ).symm) fun τ ha r => (hR τ ((hA τ).mpr ha) r).symm⟩

/-- **Nested results are determined by the solutions along each path.** Two
graphs that have the same solutions of the matches along every path to a child
specification read the same results from each solution of `ms`, at every
depth. -/
theorem readsAt_congr {g g' : Graph} : ∀ (p : Projection) (ms : List Match) (env σ : Env),
    (∀ x ∈ p.paths, (declaredMatches (ms ++ x.1)).Nodup) →
    (∀ x ∈ p.paths, ∀ σ, σ ∈ evalMatches g env (ms ++ x.1) ↔ σ ∈ evalMatches g' env (ms ++ x.1)) →
    σ ∈ evalMatches g env ms → ∀ r, p.ReadsAt g σ r ↔ p.ReadsAt g' σ r
  | p, ms, env, σ, hd, he, hσ, .mk row cs => by
    have hσ' : σ ∈ evalMatches g' env ms := (by simpa using he _ (mem_paths.mpr (Or.inl rfl)) σ : _ ↔ _).mp hσ
    -- A child's paths are paths of `p`, through the child.
    have hchild : ∀ c ∈ p.children, ∀ y ∈ c.2.paths, (c.1 ++ y.1, y.2) ∈ p.paths := fun c hc y hy =>
      mem_paths.mpr (Or.inr ⟨c, hc, y, hy, rfl⟩)
    have hnd : ∀ c ∈ p.children, ∀ y ∈ c.2.paths, (declaredMatches ms ++ declaredMatches (c.1 ++ y.1)).Nodup :=
      fun c hc y hy => by have := hd _ (hchild c hc y hy); rwa [declared_append] at this
    have he' : ∀ c ∈ p.children, ∀ y ∈ c.2.paths, ∀ τ,
        τ ∈ evalMatches g σ (c.1 ++ y.1) ↔ τ ∈ evalMatches g' σ (c.1 ++ y.1) := fun c hc y hy =>
      prefix_iff hσ hσ' (fun x hx hx' => (List.nodup_append.mp (hnd c hc y hy)).2.2 x (names_sub_declared hx) x
        (names_sub_declared hx') rfl) (he _ (hchild c hc y hy))
    rw [Projection.ReadsAt, Projection.ReadsAt]
    exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ =>
      matched_congr (by simpa using he' _ x.1.2 _ (mem_paths.mpr (Or.inl rfl))) fun τ hτ =>
        readsAt_congr x.1.1.2 x.1.1.1 σ τ (fun y hy => (List.nodup_append.mp (hnd _ x.1.2 y hy)).2.1)
          (he' _ x.1.2) hτ
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children x.1.2

/-- `readsAt_congr`, from the environment the matches `ms` start from. -/
theorem reads_congr {g g' : Graph} (p : Projection) (ms : List Match) (env : Env)
    (hd : ∀ x ∈ p.paths, (declaredMatches (ms ++ x.1)).Nodup)
    (he : ∀ x ∈ p.paths, ∀ σ, σ ∈ evalMatches g env (ms ++ x.1) ↔ σ ∈ evalMatches g' env (ms ++ x.1)) :
    ∀ r, p.Reads g ms env r ↔ p.Reads g' ms env r := by
  have he0 : ∀ σ, σ ∈ evalMatches g env ms ↔ σ ∈ evalMatches g' env ms := by
    simpa using he _ (mem_paths.mpr (Or.inl rfl))
  exact fun r => ⟨fun ⟨σ, hσ, h⟩ => ⟨σ, (he0 σ).mp hσ, (readsAt_congr p ms env σ hd he hσ r).mp h⟩,
    fun ⟨σ, hσ, h⟩ => ⟨σ, (he0 σ).mpr hσ, (readsAt_congr p ms env σ hd he ((he0 σ).mpr hσ) r).mpr h⟩⟩

section Top
variable {g : Graph} {B : List Fact}

/-- **The feeds cover each descendant, either cut**: every descendant has on
`g` the solutions it has on `g ++ B`, for a cut at which each excluding feed
covers its condition (`CutInv`), and each feed of whose walk is rooted and
binds each of its labels once. No given need be held. -/
theorem feedsBy_descendants {s : Specification} {dep : Cutting} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hf : Fresh g B) {env : Env} (henv : Settled B env)
    {Ctx : List Match → List Match → List Match → List Match → Prop}
    (I : CutInv dep (s.given.map (·.name)) (g ++ B) env Ctx) (hC : Ctx [] [] [] s.matchList)
    (hroot : ∀ F ∈ levelFeeds dep (projectionFeeds dep s.projection) [] [] [] s.matchList,
      RootedOnce (s.given.map (·.name)) F)
    (hdel : ∀ id ∈ deliver (buildFeedsBy dep s) (g ++ B) env, Outside B id) :
    ∀ d ∈ s.descendants, ∀ σ, σ ∈ evalMatches g env d.matchList ↔ σ ∈ evalMatches (g ++ B) env d.matchList := by
  have hall := feedsOf_settled hroot hf henv fun f hf id hid => hdel id (List.mem_flatMap.mpr ⟨f, hf, hid⟩)
  intro d hd'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd'
  rw [paths_segments] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have hdy := segment_descendant hy
  exact walk_cover (hwf _ hdy).inScope ⟨hd _ hdy, wellNamed_declared _ _ (hwf _ hdy).wellNamed⟩ hf henv I hC
    (fun F hF => (mem_walk dep s F).2 ⟨y, hy, hF⟩) hall

/-- **The feeds cover the specification, either cut**: as `feeds_cover`, for a
cut at which each excluding feed covers its condition (`CutInv`), and each
feed of whose walk is rooted and binds each of its labels once. -/
theorem feedsBy_cover {s : Specification} {dep : Cutting} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hf : Fresh g B) {env : Env} (henv : Settled B env)
    {Ctx : List Match → List Match → List Match → List Match → Prop}
    (I : CutInv dep (s.given.map (·.name)) (g ++ B) env Ctx) (hC : Ctx [] [] [] s.matchList)
    (hroot : ∀ F ∈ levelFeeds dep (projectionFeeds dep s.projection) [] [] [] s.matchList,
      RootedOnce (s.given.map (·.name)) F)
    (hgiv : ∀ l ∈ s.given, g.has env l = true) (hdel : ∀ id ∈ deliver (buildFeedsBy dep s) (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r := by
  have hgivG : ∀ l ∈ s.given, (g ++ B).has env l = true := fun l hl => (has_settled henv l).symm ▸ hgiv l hl
  intro r
  simp only [Specification.Reads, List.all_eq_true.mpr hgiv, List.all_eq_true.mpr hgivG, true_and]
  exact reads_congr _ _ _ (fun x hx => hd _ (mem_descendants hx))
    (fun x hx => feedsBy_descendants hwf hd hf henv I hC hroot hdel _ (mem_descendants hx)) r

/-- **The feeds cover the specification.** A replica `g` that holds the givens
and every fact the feeds deliver on the replicator's graph `g ++ B`, where `B`
is what of that graph the replica does not hold, reads what the replicator
reads, the results of its child specifications included, at every depth.

`B` is fresh to `g` because a replica saves each fact with its predecessors.
Each descendant declares each label once (`DistinctLabels`), so that joining a
positive condition into its level binds nothing twice, and every match has a
path condition (`RootedMatches`), so that a feed walking only to predecessors
reaches nothing the replica does not hold. -/
theorem feeds_cover {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    (hf : Fresh g B) {env : Env} (henv : Settled B env)
    (hgiv : ∀ l ∈ s.given, g.has env l = true) (hdel : ∀ id ∈ delivered s (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r :=
  feedsBy_cover hwf hd hf henv (cutInv_false _ _ _) trivial (fun F hF => by
    obtain ⟨x, hx, hF⟩ := (mem_walk_false s F).1 hF
    have hdx := mem_descendants hx
    exact levelFeeds_rootedOnce (hwf _ hdx) (hd _ hdx) (hr _ hdx) F hF) hgiv hdel

/-- **Eventual consistency.** A replica that has paged every feed of `s` until a
page came back empty, and holds what the pages delivered with its
predecessors, reads what the replicator reads.

The replica is `g`; what of the replicator's graph it does not hold is `B`.
`caught_start`, `caught_page` and `feed_grow` keep each feed `Caught` from the
first page to the last while the replicator's graph grows; this theorem takes
the last step, from `caught_sync` and `feeds_cover`. -/
theorem feed_converges {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    (hf : Fresh g B) {env : Env} (henv : Settled B env)
    (hgiv : ∀ l ∈ s.given, g.has env l = true)
    (bookmark : Specification → List Nat) (D : List FactId)
    (hcaught : ∀ f ∈ buildFeeds s, Caught (f.tuples (g ++ B) env) (bookmark f) D)
    (hsync : ∀ f ∈ buildFeeds s, IsPage (f.tuples (g ++ B) env) [] (bookmark f))
    (hheld : ∀ id ∈ D, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r :=
  feeds_cover hwf hd hr hf henv hgiv fun id hid => by
    obtain ⟨f, hf, hid⟩ := List.mem_flatMap.mp hid
    obtain ⟨t, ht, hid⟩ := List.mem_flatten.mp hid
    exact hheld id (caught_sync (hcaught f hf) (hsync f hf) t ht id hid)

end Top

/-! ## Every solution has a result -/

theorem forall_attach_zip {α β : Type} {l : List α} {cs : List β} {P : α → β → Prop} :
    (∀ x ∈ l.attach.zip cs, P x.1.1 x.2) ↔ ∀ x ∈ l.zip cs, P x.1 x.2 := by
  have e : l.zip cs = (l.attach.zip cs).map (Prod.map Subtype.val id) := by
    rw [← List.zip_map_left, List.attach_map_subtype_val]
  exact ⟨fun h y hy => by rw [e] at hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact h x hx,
    fun h x hx => h (x.1.1, x.2) (e ▸ List.mem_map_of_mem hx)⟩

/-- **A projection rewritten level by level reads what it reads**: when `tr`
keeps the labels, maps each child to its level under `lev` and its projection
under `tr` again (in the context `next` gives), and each level, after matches
`ms` with `Q`, keeps its solutions. Used by `Specification.place`
(`place_correct`) and `Specification.canonOrder` (`canonOrder_reads`). -/
theorem readsAt_map {G : Graph} {α : Type} {Q : List Match → Prop} (tr : α → Projection → Projection)
    (lev : α → List Match → List Match) (next : α → List Match → α)
    (hl : ∀ a p, (tr a p).labels = p.labels)
    (hc : ∀ a p, (tr a p).children = p.children.map fun c => (lev a c.1, tr (next a c.1) c.2))
    (hlev : ∀ a ms ms' σ τ, Q (ms ++ ms') → (τ ∈ evalMatches G σ (lev a ms') ↔ τ ∈ evalMatches G σ ms')) :
    ∀ (p : Projection) (a : α) (ms : List Match) (σ : Env) (r : Result),
      (∀ x ∈ p.paths, Q (ms ++ x.1)) → ((tr a p).ReadsAt G σ r ↔ p.ReadsAt G σ r)
  | p, a, ms, σ, .mk row cs, h => by
    rw [Projection.ReadsAt, Projection.ReadsAt, hl, hc, List.length_map]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    let P := fun (c : List Match × Projection) (rs : List Result) =>
      (∀ r ∈ rs, ∃ τ ∈ evalMatches G σ c.1, c.2.ReadsAt G τ r) ∧ ∀ τ ∈ evalMatches G σ c.1, ∃ r ∈ rs, c.2.ReadsAt G τ r
    refine (forall_attach_zip (P := P)).trans (Iff.trans ?_ (forall_attach_zip (P := P)).symm)
    rw [List.zip_map_left, List.forall_mem_map]
    refine forall_congr' fun y => imp_congr_right fun hy => ?_
    have hc' := (List.of_mem_zip hy).1
    have hcp : ∀ x ∈ y.1.2.paths, (y.1.1 ++ x.1, x.2) ∈ p.paths := fun x hx =>
      mem_paths.mpr (Or.inr ⟨y.1, hc', x, hx, rfl⟩)
    have hq := h _ (hcp _ (mem_paths.mpr (Or.inl rfl)))
    rw [List.append_nil] at hq
    have ih := fun τ r => readsAt_map tr lev next hl hc hlev y.1.2 (next a y.1.1) (ms ++ y.1.1) τ r
      fun x hx => by simpa [List.append_assoc] using h _ (hcp x hx)
    simp only [P, Prod.map, id, hlev a ms y.1.1 σ _ hq, ih]
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc'

theorem resultsAt_eq (g : Graph) (p : Projection) (σ : Env) :
    p.resultsAt g σ = .mk (p.labels.map σ) (p.children.map fun c => (evalMatches g σ c.1).map (c.2.resultsAt g)) := by
  rw [Projection.resultsAt]
  simp [List.map_attach_eq_pmap, List.pmap_eq_map]

/-- The result `resultsAt` builds from a solution is read from it. -/
theorem readsAt_resultsAt (g : Graph) : ∀ (p : Projection) (σ : Env), p.ReadsAt g σ (p.resultsAt g σ)
  | p, σ => by
    rw [Projection.resultsAt, Projection.ReadsAt]
    refine ⟨rfl, by simp, fun x hx => ?_⟩
    have e := List.zip_map' (f := id) (g := fun c : {c // c ∈ p.children} =>
      (evalMatches g σ c.1.1).map (c.1.2.resultsAt g)) (l := p.children.attach)
    simp only [List.map_id] at e
    rw [e] at hx; obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨fun r hr => let ⟨τ, hτ, e⟩ := List.mem_map.mp hr; ⟨τ, hτ, e ▸ readsAt_resultsAt g a.1.2 τ⟩,
      fun τ hτ => ⟨_, List.mem_map_of_mem hτ, readsAt_resultsAt g a.1.2 τ⟩⟩
termination_by p => sizeOf p
decreasing_by all_goals exact Projection.sizeOf_children a.2

theorem reads_of_mem_resultsOf {g : Graph} {p : Projection} {ms : List Match} {env : Env} {r : Result}
    (h : r ∈ p.resultsOf g ms env) : p.Reads g ms env r :=
  let ⟨σ, hσ, e⟩ := List.mem_map.mp h; ⟨σ, hσ, e ▸ readsAt_resultsAt g p σ⟩

/-- Each result `Specification.readsOf` lists is read. -/
theorem reads_of_mem_readsOf {s : Specification} {g : Graph} {env : Env} {r : Result}
    (h : r ∈ s.readsOf g env) : s.Reads g env r := by
  unfold Specification.readsOf at h
  split at h
  · exact ⟨‹_›, reads_of_mem_resultsOf h⟩
  · simp at h

/-- **A solution has a result.** A replica that holds the givens reads a
result from each solution of the matches, at any depth of child
specifications. -/
theorem reads_of_solution {s : Specification} {g : Graph} {env : Env}
    (hgiv : ∀ l ∈ s.given, g.has env l = true) {σ : Env} (hσ : σ ∈ evalMatches g env s.matchList) :
    s.Reads g env (s.projection.resultsAt g σ) :=
  ⟨List.all_eq_true.mpr hgiv, σ, hσ, readsAt_resultsAt g _ σ⟩

/-! ## Every result read is one `readsOf` lists -/

theorem forall_mem_zip {α β : Type} {l : List α} {m : List β} {P : α → β → Prop} :
    (∀ x ∈ l.zip m, P x.1 x.2) ↔ ∀ i (h1 : i < l.length) (h2 : i < m.length), P l[i] m[i] := by
  constructor
  · intro h i h1 h2
    have hi : i < (l.zip m).length := by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨h1, h2⟩
    have := h _ (List.getElem_mem hi)
    simp only [List.getElem_zip] at this; exact this
  · intro h x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_zip, Nat.lt_min] at hi; simpa using h i hi.1 hi.2


theorem setEq_iff {row row' : List (Option FactId)} {cs cs' : List (List Result)} :
    (Result.mk row cs).SetEq (.mk row' cs') ↔ row = row' ∧ cs.length = cs'.length ∧
      ∀ i (h1 : i < cs.length) (h2 : i < cs'.length),
        (∀ a ∈ cs[i], ∃ b ∈ cs'[i], a.SetEq b) ∧ ∀ b ∈ cs'[i], ∃ a ∈ cs[i], a.SetEq b := by
  rw [Result.SetEq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine (forall_mem_zip (P := fun (xs ys : List Result) =>
    (∀ a ∈ xs, ∃ b ∈ ys, a.SetEq b) ∧ ∀ b ∈ ys, ∃ a : {a // a ∈ xs}, a.1.SetEq b)).trans ?_
  simp only [Subtype.exists, exists_prop]

/-- `ReadsAt`, by index rather than by `attach` and `zip`. -/
theorem readsAt_index {g : Graph} {p : Projection} {σ : Env} {row : List (Option FactId)} {cs : List (List Result)} :
    p.ReadsAt g σ (.mk row cs) ↔ row = p.labels.map σ ∧ cs.length = p.children.length ∧
      ∀ i (h1 : i < p.children.length) (h2 : i < cs.length),
        (∀ r ∈ cs[i], ∃ τ ∈ evalMatches g σ p.children[i].1, p.children[i].2.ReadsAt g τ r) ∧
        ∀ τ ∈ evalMatches g σ p.children[i].1, ∃ r ∈ cs[i], p.children[i].2.ReadsAt g τ r := by
  rw [Projection.ReadsAt]
  let P := fun (c : List Match × Projection) (rs : List Result) =>
    (∀ r ∈ rs, ∃ τ ∈ evalMatches g σ c.1, c.2.ReadsAt g τ r) ∧ ∀ τ ∈ evalMatches g σ c.1, ∃ r ∈ rs, c.2.ReadsAt g τ r
  exact and_congr_right fun _ => and_congr_right fun _ =>
    (forall_attach_zip (P := P)).trans (forall_mem_zip (P := P))

/-- **A solution's result is unique** up to `SetEq`: it is `resultsAt`'s. -/
theorem setEq_resultsAt (g : Graph) : ∀ (p : Projection) (σ : Env) (r : Result),
    p.ReadsAt g σ r → r.SetEq (p.resultsAt g σ)
  | p, σ, .mk row cs, h => by
    rw [readsAt_index] at h; obtain ⟨hrow, hlen, hch⟩ := h
    rw [Projection.resultsAt, setEq_iff]
    refine ⟨hrow, by simp [hlen], fun i h1 h2 => ?_⟩
    have hi : i < p.children.length := hlen ▸ h1
    obtain ⟨hA, hB⟩ := hch i hi h1
    simp only [List.getElem_map, List.getElem_attach]
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨τ, hτ, hr⟩ := hA a ha; exact ⟨_, List.mem_map_of_mem hτ, setEq_resultsAt g _ τ a hr⟩
    · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hb
      obtain ⟨r, hr, h⟩ := hB τ hτ; exact ⟨r, hr, setEq_resultsAt g _ τ r h⟩
termination_by p => sizeOf p
decreasing_by all_goals exact Projection.sizeOf_children (List.getElem_mem hi)

/-- `ReadsAt` respects `SetEq`. -/
theorem readsAt_of_setEq (g : Graph) : ∀ (p : Projection) (σ : Env) (r r' : Result),
    r.SetEq r' → p.ReadsAt g σ r' → p.ReadsAt g σ r
  | p, σ, .mk row cs, .mk row' cs', he, h => by
    rw [setEq_iff] at he; rw [readsAt_index] at h ⊢
    obtain ⟨rfl, hl, he⟩ := he; obtain ⟨hrow, hlen, hch⟩ := h
    refine ⟨hrow, hl.trans hlen, fun i h1 h2 => ?_⟩
    obtain ⟨hA, hB⟩ := hch i h1 (hl ▸ h2); obtain ⟨eA, eB⟩ := he i h2 (hl ▸ h2)
    refine ⟨fun a ha => ?_, fun τ hτ => ?_⟩
    · obtain ⟨b, hb, hab⟩ := eA a ha; obtain ⟨τ, hτ, h⟩ := hA b hb
      exact ⟨τ, hτ, readsAt_of_setEq g _ τ a b hab h⟩
    · obtain ⟨b, hb, h⟩ := hB τ hτ; obtain ⟨a, ha, hab⟩ := eB b hb
      exact ⟨a, ha, readsAt_of_setEq g _ τ a b hab h⟩
termination_by p => sizeOf p
decreasing_by all_goals exact Projection.sizeOf_children (List.getElem_mem h1)

/-- **`readsOf` is complete.** Every result read is, as a set at every depth,
one `Specification.readsOf` lists, and each one it lists is read. -/
theorem reads_iff_readsOf {s : Specification} {g : Graph} {env : Env} {r : Result} :
    s.Reads g env r ↔ ∃ r' ∈ s.readsOf g env, r.SetEq r' := by
  unfold Specification.Reads Specification.readsOf
  split
  · refine ⟨fun ⟨_, σ, hσ, h⟩ => ⟨_, List.mem_map_of_mem hσ, setEq_resultsAt g _ σ r h⟩, fun ⟨_, hr', he⟩ => ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hr'
    exact ⟨‹_›, σ, hσ, readsAt_of_setEq g _ σ r _ he (readsAt_resultsAt g _ σ)⟩
  · simp [*]

/-! ## Two levels of child specifications

The definition `Reads` replaced compared a child's results with a list by
membership. A list with duplicates has the same members, so a document with
one comment had infinitely many results (`[c]`, `[c, c]`, …), no list could
hold them all, and the group read nothing (jinaga/jinaga-spec#53). -/

/-- `Group 1`, `Document 2 → group 1`, `Comment 3 → document 2`. -/
def twoDeepGraph : Graph :=
  [⟨1, "Group", []⟩, ⟨2, "Document", [("group", 1)]⟩, ⟨3, "Comment", [("document", 2)]⟩]

/-- `(g: Group) { } => { documents = { d: Document [d->group: Group = g] } =>
{ comments = { c: Comment [c->document: Document = d] } => c } }`. -/
def twoDeep : Specification where
  given := [⟨"g", "Group"⟩]
  matchList := []
  projection := .composite [.specification "documents"
    [.mk ⟨"d", "Document"⟩ [.path ⟨[⟨"group", "Group"⟩], "g", []⟩]]
    (.composite [.specification "comments"
      [.mk ⟨"c", "Comment"⟩ [.path ⟨[⟨"document", "Document"⟩], "d", []⟩]] (.fact "c")])]

theorem twoDeep_wellFormed : isWellFormedDeep twoDeep = true := by decide +kernel

/-- The group reads its document, and the document its comment. -/
theorem twoDeep_reads : twoDeep.Reads twoDeepGraph (twoDeep.bindGivens [1]) (.mk [] [[.mk [] [[.mk [some 3] []]]]]) := by
  refine ⟨by decide, _, List.mem_singleton_self _, ?_⟩
  simp [twoDeep, readsAt_index, Projection.children, Projection.labels, Component.labels, evalMatches,
    allHold, holds, PathCondition.holds, Graph.walk, Graph.step, Graph.factOf, twoDeepGraph, Env.bind,
    Specification.bindGivens]

end JinagaSpec
