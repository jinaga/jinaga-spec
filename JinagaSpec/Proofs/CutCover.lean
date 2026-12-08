import JinagaSpec.Proofs.Children

/-!
# The dependent cut's feeds cover the specification

Cut at what each condition depends on (`dependentFeeds`), the walk hands on
the same partial feeds as cut at the feed so far; only the excluding feeds,
and the contexts of the levels restorations walk, differ. So the evidence the
excluding feeds deliver is all that needs a new argument (`evd_level`, with
the cut's invariants, `Proofs/CutInv.lean`), and here, that every feed of the
walk is rooted and binds each of its labels once (`levelFeeds_good`), so that
a feed dropped for walking no successor walks only to predecessors. Then
each child level is walked from each partial the walk hands on, its context
that partial (`child_cover`), so the dependent cut covers the specification
(`dependentFeeds_cover`).
-/
namespace JinagaSpec

mutual
  theorem levelFeeds_good (G0 : List Name) (k : List Match → List (List Match)) :
      ∀ (T : List Name) (X P before ms : List Match), Hygiene G0 P [ms] → LevelOK G0 T X P before ms →
        LevelGood G0 X P before ms →
        (∀ Q', Rooted G0 Q' → LOut P ms Q' → Within (names Q') (names P ++ declaredMatches ms) →
          (∀ x ∈ names (P ++ level ms), x ∈ names Q') → ∀ F ∈ k Q', Good G0 F) →
        ∀ F ∈ levelFeeds true k X P before ms, Good G0 F
    | T, X, P, before, [], _, _, hg, hk, F, hF => by
      rw [levelFeeds] at hF
      exact hk P hg.root (LOut.refl P) (fun x => by simp [declaredMatches])
        (fun x hx => by simpa [level, flatten, flattenMatches] using hx) F hF
    | T, X, P, before, m :: rest, h, hl, hg, hk, F, hF => by
      rw [levelFeeds] at hF
      refine negFeeds_good G0 _ _ _ (P ++ level [m]) (negativesOf [m]) (by simp [level_ne_nil]) (hygiene_unit h)
        hl.unit (hg.unit hl h) (fun Q1 hr1 o1 w1 g1 F hF => ?_) F hF
      have h2 := hygiene_rest h w1 g1
      refine levelFeeds_good G0 k T X Q1 (before ++ [m]) rest h2 (hl.next o1) (hg.next hl h o1 hr1 h2.names_nodup)
        (fun Q' hr' o2 w2 g2 => hk Q' hr' (LOut.unit o1 o2) (fun x => ?_) fun x hx => ?_) F hF
      · have := w2 x; have := w1 x; have := within_level [m] x; have := declared_cons m rest x
        simp only [names_append, List.count_append] at *
        omega
      · rw [show m :: rest = [m] ++ rest from rfl, level_append, ← List.append_assoc, names_append] at hx
        rw [names_append] at g2
        exact (List.mem_append.mp hx).elim (fun hx => g2 x (List.mem_append_left _ (g1 x hx)))
          fun hx => g2 x (List.mem_append_right _ hx)
  termination_by _ _ _ _ ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  theorem negFeeds_good (G0 : List Name) (k : List Match → List (List Match)) :
      ∀ (Tc : List Name) (c : Cut) (Q : List Match) (negs : List (List Match)), Q ≠ [] → Hygiene G0 Q negs →
        CutOK G0 Tc c Q negs → CutGood G0 c Q negs →
        (∀ Q', Rooted G0 Q' → NOut Q negs Q' → Within (names Q') (names Q ++ negs.flatMap declaredMatches) →
          (∀ x ∈ names Q, x ∈ names Q') → ∀ F ∈ k Q', Good G0 F) →
        ∀ F ∈ negFeeds true k c Q negs, Good G0 F
    | Tc, c, Q, [], _, _, _, hg, hk, F, hF => by
      rw [negFeeds] at hF
      exact hk Q hg.root (NOut.refl Q) (fun x => by simp) (fun _ h => h) F hF
    | Tc, c, Q, N :: rest, hQ, h, ok, hg, hk, F, hF => by
      rw [negFeeds_cons] at hF
      rcases List.mem_cons.mp hF with rfl | hF
      · exact hg.emit ok h _
      rcases List.mem_append.mp hF with hF | hF
      · have hQf : addLast (.existential false (level N)) Q ≠ [] := fun he =>
          names_ne_nil hQ (by rw [← names_addLast (.existential false (level N)) Q, he]; rfl)
        refine negFeeds_good G0 k Tc _ _ rest hQf (hygiene_filter h) ok.filter hg.filter
          (fun Q' hr' o w g => hk Q' hr' (NOut.trans NOut.filter o) (fun x => ?_)
            fun x hx => g x (by rwa [names_addLast])) F hF
        have := w x; rw [names_addLast] at this
        simp only [List.flatMap_cons, List.count_append] at *; omega
      · obtain ⟨⟨N', hN'⟩, -, hF⟩ := List.mem_flatMap.mp hF
        have hscN := ok.negs N (List.mem_cons_self ..)
        refine levelFeeds_good G0 _ _ _ _ [] N' (hygiene_restore h hN') (ok.restore_level h hN')
          (hg.restore_level ok h hN') (fun Q'' hr'' lo w'' _ F hF => ?_) F hF
        obtain ⟨R', rfl, hR', -⟩ := lo Q (level N) Tc rfl (scoped_level hscN) (scoped_negativesOf hscN hN')
        have hgQ : ∀ x ∈ names Q, x ∈ names (Q ++ R') := fun x hx => by
          rw [names_append]; exact List.mem_append_left _ hx
        have h' := hygiene_after_restore h hN' w'' hgQ
        refine negFeeds_good G0 k Tc _ (Q ++ R') rest (ne_nil_of_names hQ hgQ) h' ok.restore
          (hg.restore ok hR' hr'' h'.names_nodup)
          (fun Q3 hr3 o3 w3 g3 => hk Q3 hr3 (NOut.trans (NOut.restore hN' lo) o3) (fun x => ?_)
            fun x hx => g3 x (hgQ x hx)) F hF
        have := w3 x; have := w'' x; have := within_level N x; have := within_negative hN' x
        simp only [names_append, List.flatMap_cons, List.count_append] at *; omega
  termination_by _ _ _ negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

/-! ## Child specifications -/

/-- What each path through the projection `p`, after the matches `M`, keeps
of a well-formed descendant: it is scoped, declares each label once, none of
them a given, and each of its matches has a path condition. -/
def PathsOK (G0 : List Name) (M : List Match) (p : Projection) : Prop :=
  ∀ x ∈ p.paths, ScopedMatches G0 (M ++ x.1) ∧ (declaredMatches (M ++ x.1)).Nodup ∧
    (∀ y ∈ declaredMatches (M ++ x.1), y ∉ G0) ∧ RootedMatches (M ++ x.1)

theorem PathsOK.head {G0 : List Name} {M : List Match} {p : Projection} (h : PathsOK G0 M p) :
    ScopedMatches G0 M ∧ (declaredMatches M).Nodup ∧ (∀ y ∈ declaredMatches M, y ∉ G0) ∧ RootedMatches M := by
  simpa using h _ (mem_paths.mpr (Or.inl rfl))

theorem PathsOK.child {G0 : List Name} {M : List Match} {p : Projection} {c : List Match × Projection}
    (h : PathsOK G0 M p) (hc : c ∈ p.children) : PathsOK G0 (M ++ c.1) c.2 := fun x hx => by
  simpa using h _ (mem_paths.mpr (Or.inr ⟨c, hc, x, hx, rfl⟩))

/-- A partial the walk handed on after the matches `M`: binding each label
once, each declared by `M`, and each label `M` binds at the top. -/
structure Landed (M Q : List Match) : Prop where
  nodup : (names Q).Nodup
  within : ∀ x ∈ names Q, x ∈ declaredMatches M
  top : ∀ x ∈ names M, x ∈ names Q

section Child
variable {G0 : List Name} {M Q ms : List Match} {p : Projection}

/-- A child level walked from a partial landed after `M`, its context the
partial. -/
theorem child_setup (hP : PathsOK G0 (M ++ ms) p) (hQ : Landed M Q) :
    Hygiene G0 Q [ms] ∧ LevelOK G0 (G0 ++ names Q) Q Q [] ms := by
  obtain ⟨hsc, hnd, hG, hr⟩ := hP.head
  rw [declared_append] at hnd hG
  have hdis := (List.nodup_append.mp hnd).2.2
  have hscms : ScopedMatches (G0 ++ names Q) ms :=
    scopedMatches_mono _ _ _ (fun x hx => (mem_scopeAfter.mp hx).elim
      (fun h => List.mem_append_right _ (hQ.top x h)) (List.mem_append_left _)) (scopedMatches_append.mp hsc).2
  have hGms : ∀ x ∈ declaredMatches ms, x ∉ G0 := fun x hx => hG x (List.mem_append_right _ hx)
  have hQms : ∀ x ∈ names Q, x ∉ declaredMatches ms := fun x hx hx' => hdis x (hQ.within x hx) x hx' rfl
  refine ⟨⟨?_, fun x hx => ?_, by simpa using hscms⟩, ⟨fun _ h => h, fun x hx => List.mem_append.mp hx,
    by simpa using hscms, ⟨(List.nodup_append.mp hnd).2.1, fun x hx hx' => ?_⟩,
    fun _ h => absurd h List.not_mem_nil⟩⟩
  · simpa using List.nodup_append.mpr ⟨hQ.nodup, (List.nodup_append.mp hnd).2.1,
      fun a ha b hb hab => hQms a ha (hab ▸ hb)⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
    exact hx.elim (fun hx => hG x (List.mem_append_left _ (hQ.within x hx))) (hGms x)
  · simp only [List.nil_append] at hx
    exact (List.mem_append.mp hx').elim (hGms x hx) fun h => hQms x h hx

theorem child_good (hP : PathsOK G0 (M ++ ms) p) (hQ : Landed M Q) (hr : Rooted G0 Q) : LevelGood G0 Q Q [] ms :=
  ⟨hr, (rootedMatches_append.mp hP.head.2.2.2).2, fun D hD _ => by
    rw [List.sublist_nil.mp hD, filter_declFilter_nil, List.append_nil]; exact ⟨hr, hQ.nodup⟩⟩

/-- What the walk of a child level hands on is landed after it. -/
theorem landed_after (hP : PathsOK G0 (M ++ ms) p) (hQ : Landed M Q) {Q' : List Match}
    (hw : Within (names Q') (names Q ++ declaredMatches ms)) (hg : ∀ x ∈ names (Q ++ level ms), x ∈ names Q') :
    Landed (M ++ ms) Q' := by
  have hy := (child_setup hP hQ).1
  refine ⟨nodup_within hw (by simpa using hy.nodup), fun x hx => ?_, fun x hx => ?_⟩
  · rw [declared_append]
    exact List.mem_append.mpr ((List.mem_append.mp (mem_within hw hx)).imp (hQ.within x) id)
  · rw [names_append] at hg
    rw [names_append] at hx
    exact (List.mem_append.mp hx).elim (fun h => hg x (List.mem_append_left _ (hQ.top x h)))
      fun h => hg x (List.mem_append_right _ (by rw [names_level]; exact mem_names_flatten h))

end Child

/-- Every feed of the walk of a projection from a landed partial is rooted and
binds each of its labels once. -/
theorem projection_good (G0 : List Name) : ∀ (p : Projection) (M Q : List Match), PathsOK G0 M p → Landed M Q →
    Rooted G0 Q → ∀ F ∈ projectionFeeds true p Q, Good G0 F
  | p, M, Q, hP, hQ, hr, F, hF => by
    rw [projectionFeeds] at hF
    rcases List.mem_cons.mp hF with rfl | hF
    · exact ⟨hr, hQ.nodup, fun x hx => hP.head.2.2.1 x (hQ.within x hx)⟩
    obtain ⟨⟨c, hc⟩, -, hF⟩ := List.mem_flatMap.mp hF
    have hPc := hP.child hc
    obtain ⟨hy, hl⟩ := child_setup hPc hQ
    exact levelFeeds_good G0 _ _ _ _ [] c.1 hy hl (child_good hPc hQ hr) (fun Q' hr' _ hw hgr =>
      projection_good G0 c.2 (M ++ c.1) Q' hPc (landed_after hPc hQ hw hgr) hr') F hF
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- The paths of a specification's projection, from what its descendants
keep. -/
theorem pathsOK_of {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) :
    PathsOK (s.given.map (·.name)) s.matchList s.projection := fun x hx => by
  have hdx : ({ given := s.given, matchList := s.matchList ++ x.1, projection := x.2 } : Specification) ∈ s.descendants :=
    List.mem_map_of_mem hx
  exact ⟨(hwf _ hdx).inScope, hd _ hdx, wellNamed_declared _ _ (hwf _ hdx).wellNamed, hr _ hdx⟩

/-- **Every feed of the dependent cut is rooted and binds each of its labels
once.** -/
theorem dependentFeeds_good {s : Specification} (hP : PathsOK (s.given.map (·.name)) s.matchList s.projection) :
    ∀ F ∈ levelFeeds true (projectionFeeds true s.projection) [] [] [] s.matchList, Good (s.given.map (·.name)) F := by
  have hQ : Landed [] [] := ⟨by simp [names], by simp [names], by simp [names]⟩
  have hP' : PathsOK (s.given.map (·.name)) ([] ++ s.matchList) s.projection := by simpa using hP
  have hr : Rooted (s.given.map (·.name)) [] := ⟨trivial, by simp⟩
  obtain ⟨hy, hl⟩ := child_setup hP' hQ
  exact levelFeeds_good _ _ _ _ _ [] _ hy hl (child_good hP' hQ hr) fun Q' hr' _ hw hgr =>
    projection_good _ s.projection s.matchList Q' hP (by simpa using landed_after hP' hQ hw hgr) hr'



/-! ## The dependent cut covers the specification -/

section Cover
variable {g : Graph} {B : List Fact}

/-- Two environments agreeing on what the matches are scoped in read them the
same on either graph, if one does. -/
theorem iff_of_agree {G1 G2 : Graph} {S : List Name} {L : List Match} {τ τ' : Env} (hsc : ScopedMatches S L)
    (hag : Agree S τ τ') (h : ∀ σ, σ ∈ evalMatches G1 τ' L ↔ σ ∈ evalMatches G2 τ' L) :
    ∀ σ, σ ∈ evalMatches G1 τ L ↔ σ ∈ evalMatches G2 τ L := by
  have dir : ∀ {G1 G2 : Graph}, (∀ σ, σ ∈ evalMatches G1 τ' L → σ ∈ evalMatches G2 τ' L) →
      ∀ σ, σ ∈ evalMatches G1 τ L → σ ∈ evalMatches G2 τ L := fun {G1 G2} h σ hσ => by
    obtain ⟨σ', hσ', ag⟩ := evalMatches_agree G1 L S τ τ' hsc hag σ hσ
    obtain ⟨σ'', hσ'', ag'⟩ := evalMatches_agree G2 L S τ' τ hsc hag.symm σ' (h σ' hσ')
    exact eq_of_agree hσ hσ'' (fun x hx => (ag x (List.mem_append_right _ hx)).trans
      (ag' x (List.mem_append_right _ hx))) ▸ hσ''
  exact fun σ => ⟨dir (fun σ => (h σ).mp) σ, dir (fun σ => (h σ).mpr) σ⟩

theorem LevelRestricts.self {G : Graph} {env : Env} {G0 : List Name} {P : List Match} :
    LevelRestricts G env G0 P P [] := fun D hD _ => by
  rw [List.sublist_nil.mp hD, filter_declFilter_nil, List.append_nil]
  exact fun τ hτ => ⟨τ, hτ, fun _ _ => rfl⟩

theorem mem_projectionFeeds_child {p : Projection} {c : List Match × Projection} (hc : c ∈ p.children)
    {Q F : List Match} (hF : F ∈ levelFeeds true (projectionFeeds true c.2) Q Q [] c.1) :
    F ∈ projectionFeeds true p Q := by
  rw [projectionFeeds]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨⟨c, hc⟩, List.mem_attach .., hF⟩)

/-- **A child level, and every path below it, from a delivered partial.** The
walk of the level `ms` from the partial `Q` it lands on, its context `Q`, and
of each child specification below from each partial it hands on, gives the
replica the replicator's solutions of the level and of each path through
the projection `p`, from each tuple of `Q` the replica holds. -/
theorem child_cover {G0 : List Name} (hf : Fresh g B) {env : Env} (henv : Settled B env) {Out : List (List Match)}
    (hall : ∀ F ∈ Out, ∀ τ ∈ evalMatches (g ++ B) env F, Settled B τ) :
    ∀ (p : Projection) (M Q ms : List Match) (τQ : Env), PathsOK G0 (M ++ ms) p → Landed M Q →
      (∀ F ∈ levelFeeds true (projectionFeeds true p) Q Q [] ms, F ∈ Out) →
      τQ ∈ evalMatches (g ++ B) env Q → Settled B τQ →
      ∀ y ∈ p.paths, ∀ σ, σ ∈ evalMatches g τQ (ms ++ y.1) ↔ σ ∈ evalMatches (g ++ B) τQ (ms ++ y.1)
  | p, M, Q, ms, τQ, hP, hQ, hR, hτQ, hτS, y, hy => by
    obtain ⟨hyg, hl⟩ := child_setup hP hQ
    have hk : ∀ Q', Q' ∈ projectionFeeds true p Q' := fun Q' => by rw [projectionFeeds]; exact List.mem_cons_self ..
    have hlev := level_cover hf henv hall hk hR hyg (fun _ => ⟨_, hl, LevelRestricts.self⟩) hτQ hτS
    rcases mem_paths.mp hy with rfl | ⟨c, hc, z, hz, rfl⟩
    · simpa using hlev
    have hsc : ScopedMatches (G0 ++ names Q) ms := hyg.inScope _ (List.mem_singleton_self _)
    have hdist : Distinct (G0 ++ names Q) ms := distinct_of_hygieneN hyg (List.mem_singleton_self _)
    -- Below the level, from the partial the walk hands on with each of its solutions.
    have hstep : ∀ σ1 ∈ evalMatches (g ++ B) τQ ms,
        ∀ σ, σ ∈ evalMatches g σ1 (c.1 ++ z.1) ↔ σ ∈ evalMatches (g ++ B) σ1 (c.1 ++ z.1) := by
      intro σ1 hσ1
      obtain ⟨σ1', hσ1', hv, ag1⟩ := (nf (G := g ++ B) hsc hdist τQ).1 σ1 hσ1
      obtain ⟨Q', τ', c', ag', gl, -⟩ := walk_level (G := g ++ B) (env := env) (Out := Out) G0 _ Q Q [] ms τQ σ1'
        hR hyg hτQ hσ1' fun N hN => choosable_of_holds (scoped_negativesOf hsc hN)
          (by simpa [List.append_assoc] using distinct_of_hygiene hyg hN) (hv N hN)
      have hQ' : Landed (M ++ ms) Q' := landed_after hP hQ c'.within fun x hx => by
        rw [names_append] at hx; exact (List.mem_append.mp hx).elim (c'.grows x) (gl x)
      have ih := child_cover hf henv hall c.2 (M ++ ms) Q' c.1 τ' (hP.child hc) hQ'
        (fun F hF => c'.reached F (mem_projectionFeeds_child hc hF)) c'.mem
        (hall Q' (c'.reached Q' (hk Q')) τ' c'.mem) z hz
      refine iff_of_agree (S := G0 ++ names Q ++ names ms) ?_ (fun x hx => ?_) ih
      · refine scopedMatches_mono _ _ _ (fun x hx => ?_) (scopedMatches_append.mp (hP _ hy).1).2
        rcases mem_scopeAfter.mp hx with hx | hx
        · have hx : x ∈ names M ++ names ms := by rw [← names_append]; exact hx
          exact (List.mem_append.mp hx).elim (fun h => List.mem_append_left _ (List.mem_append_right _ (hQ.top x h)))
            (List.mem_append_right _)
        · exact List.mem_append_left _ (List.mem_append_left _ hx)
      rcases List.mem_append.mp hx with hx | hx
      · rw [evalMatches_frame hσ1 x fun hm => hdist.2 x (mem_declared_of_names hm) hx]
        rcases List.mem_append.mp hx with hx | hx
        · exact agree_outside hτQ c'.mem (fun y hy => hyg.ordinary y (List.mem_append_left _ hy))
            (fun y hy => hP.head.2.2.1 y (hQ'.within y hy)) x hx
        · exact c'.agree x hx
      · exact (ag1 x hx).trans (ag' x (by rw [names_level]; exact mem_names_flatten hx))
    intro σ
    rw [mem_evalMatches_append, mem_evalMatches_append]
    constructor
    · rintro ⟨σ1, h1, h2⟩
      have h1' := (hlev σ1).mp h1
      exact ⟨σ1, h1', (hstep σ1 h1' σ).mp h2⟩
    · rintro ⟨σ1, h1, h2⟩
      exact ⟨σ1, (hlev σ1).mpr h1, (hstep σ1 h1 σ).mpr h2⟩
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

/-- **The dependent cut covers the specification.** A replica `g` that holds
the givens and every fact the feeds cut at what each condition depends on
(`dependentFeeds`) deliver on the replicator's graph `g ++ B` reads what the
replicator reads, the results of its child specifications included, at every
depth: `feeds_cover`, for `dependentFeeds`. Every path through the
specification is in scope, declares each label once and no given, and is
rooted (`PathsOK`): so it is if each descendant is well formed, declares each
label once and is rooted (`pathsOK_of`), and so is the specification placed
(`pathsOK_place`, `placedFeeds_cover`). -/
theorem dependentFeeds_cover {s : Specification} (hP : PathsOK (s.given.map (·.name)) s.matchList s.projection)
    (hf : Fresh g B) {env : Env} (henv : Settled B env) (hgiv : ∀ l ∈ s.given, g.has env l = true)
    (hdel : ∀ id ∈ deliver (dependentFeeds s) (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r := by
  have hall : ∀ F ∈ levelFeeds true (projectionFeeds true s.projection) [] [] [] s.matchList,
      ∀ τ ∈ evalMatches (g ++ B) env F, Settled B τ := fun F hF =>
    good_settled hf henv (dependentFeeds_good hP F hF) fun ht id hid =>
      hdel id (List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨F, hF, rfl⟩, ht⟩, hid⟩)
  have hgivG : ∀ l ∈ s.given, (g ++ B).has env l = true := fun l hl => (has_settled henv l).symm ▸ hgiv l hl
  intro r
  simp only [Specification.Reads, List.all_eq_true.mpr hgiv, List.all_eq_true.mpr hgivG, true_and]
  exact reads_congr _ _ _ (fun x hx => (hP x hx).2.1) (fun x hx => child_cover hf henv hall s.projection [] []
    s.matchList env (by simpa using hP) ⟨by simp [names], by simp [names], by simp [names]⟩ (fun _ h => h)
    (by simp [evalMatches]) henv x hx) r

end Cover

end JinagaSpec
