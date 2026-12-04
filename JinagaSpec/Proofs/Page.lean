import JinagaSpec.Proofs.DistinctLabels

/-!
# A feed's page reads only what the feeds deliver

`feeds_cover` says a replica holding what the feeds deliver reads the
specification's results. `feeds_local` says the same of each feed's own
tuples: a replica `g` that holds every fact the feeds of `s` deliver on the
replicator's graph `g ++ B` finds, for each feed, the solutions the
replicator finds. So a page of a feed depends on the store only through what
the feeds of the same specification deliver.

One direction is `evalMatches_paths_antitone`. The other is the walk's own
argument: a solution on the replica passes every filter there, and a filter
that failed on the replicator would have a witness, which with the feed so
far is a tuple of the excluding feed the walk emitted at that condition, so
the replica holds it.
-/
namespace JinagaSpec

variable {g : Graph} {B : List Fact} {env : Env}

/-- Every solution of `Q` on the replica is one on the replicator. -/
def Local (g : Graph) (B : List Fact) (env : Env) (Q : List Match) : Prop :=
  ∀ σ ∈ evalMatches g env Q, σ ∈ evalMatches (g ++ B) env Q

/-- `F` binds each label once, and each of its solutions on the replicator
binds only facts the replica holds. -/
def Kept (g : Graph) (B : List Fact) (env : Env) (F : List Match) : Prop :=
  (names F).Nodup ∧ ∀ τ ∈ evalMatches (g ++ B) env F, Settled B τ

theorem local_level (hf : Fresh g B) (henv : Settled B env) {Q : List Match} (hQ : Local g B env Q)
    {L : List Match} (hL : PathsOnly L) : Local g B env (Q ++ L) := fun σ hσ => by
  obtain ⟨τ, hτ, hσ⟩ := mem_evalMatches_append.mp hσ
  exact mem_evalMatches_append.mpr ⟨τ, hQ τ hτ, evalMatches_paths_mono hf hL (settled_eval hf henv hτ) hσ⟩

theorem local_filter (hf : Fresh g B) (henv : Settled B env) {Q ns : List Match} (hQ : Local g B env Q)
    (hE : Kept g B env (Q ++ level ns)) : Local g B env (addLast (.existential false (level ns)) Q) := fun σ hσ => by
  cases Q with
  | nil => simpa [addLast, evalMatches] using hσ
  | cons m Q =>
    obtain ⟨h1, h2⟩ := mem_addLast (List.cons_ne_nil _ _) hσ
    refine mem_addLast_of (hQ σ h1) (List.eq_nil_iff_forall_not_mem.mpr fun w hw => ?_)
    have hnd : (names (level ns)).Nodup := by
      have := hE.1; rw [names_append] at this; exact (List.nodup_append.mp this).2.1
    have : w ∈ evalMatches g σ (level ns) := evalMatches_paths_antitone hf (pathsOnly_paths _).shape hnd
      (settled_eval hf henv h1) hw (hE.2 w (mem_evalMatches_append.mpr ⟨σ, hQ σ h1, hw⟩))
    simp [h2] at this

mutual
  theorem levelFeeds_local (hf : Fresh g B) (henv : Settled B env) (k : List Match → List (List Match))
      (hk : ∀ Q, Local g B env Q → (∀ F ∈ k Q, Kept g B env F) → ∀ F ∈ k Q, Local g B env F) :
      ∀ (P ms : List Match), Local g B env P → (∀ F ∈ levelFeeds k P ms, Kept g B env F) →
        ∀ F ∈ levelFeeds k P ms, Local g B env F
    | P, [], hP, hH, F, hF => by rw [levelFeeds] at hF hH; exact hk P hP hH F hF
    | P, m :: rest, hP, hH, F, hF => by
      rw [levelFeeds] at hF hH
      exact negFeeds_local hf henv _ (fun Q hQ hH' F hF => levelFeeds_local hf henv k hk Q rest hQ hH' F hF) _ _
        (local_level hf henv hP (pathsOnly_paths _)) hH F hF
  termination_by _ ms => (sizeOf ms, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.left
         have := maxSize_lt (b := sizeOf (m :: rest)) (by simp; omega) fun p hp => sizeOf_negativesOf_unit p hp
         simpa using this)
      | (apply Prod.Lex.left; omega)

  theorem negFeeds_local (hf : Fresh g B) (henv : Settled B env) (k : List Match → List (List Match))
      (hk : ∀ Q, Local g B env Q → (∀ F ∈ k Q, Kept g B env F) → ∀ F ∈ k Q, Local g B env F) :
      ∀ (Q : List Match) (negs : List (List Match)), Local g B env Q → (∀ F ∈ negFeeds k Q negs, Kept g B env F) →
        ∀ F ∈ negFeeds k Q negs, Local g B env F
    | Q, [], hQ, hH, F, hF => by rw [negFeeds] at hF hH; exact hk Q hQ hH F hF
    | Q, ns :: rest, hQ, hH, F, hF => by
      rw [negFeeds] at hF hH
      have hlevel : Local g B env (Q ++ level ns) := local_level hf henv hQ (pathsOnly_paths _)
      rcases List.mem_cons.mp hF with rfl | hF
      · exact hlevel
      rcases List.mem_append.mp hF with hF | hF
      · exact negFeeds_local hf henv k hk _ rest (local_filter hf henv hQ (hH _ List.mem_cons_self))
          (fun F hF => hH F (List.mem_cons_of_mem _ (List.mem_append_left _ hF))) F hF
      · obtain ⟨⟨ns', hns'⟩, hmem, hF⟩ := List.mem_flatMap.mp hF
        exact levelFeeds_local hf henv _ (fun Q' hQ' hH' F hF => negFeeds_local hf henv k hk Q' rest hQ' hH' F hF) _ ns'
          hlevel (fun F hF => hH F (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨⟨ns', hns'⟩, hmem, hF⟩)))) F hF
  termination_by _ negs => (maxSize negs, negs.length)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | exact maxSize_lex _ _
      | exact Prod.Lex.left _ _ (Nat.lt_of_lt_of_le (sizeOf_negativesOf _ ‹_›) (le_maxSize (List.mem_cons_self ..)))
end

/-- **A flat feed reads only what the flat feeds deliver.** Under
`flatFeeds_cover`'s hypotheses, each feed of the walk, kept or not, has the
same solutions on the replica as on the replicator. -/
theorem flatFeeds_local {s : Specification} (hwf : WellFormed s) (hd : DistinctLabels s)
    (hr : RootedMatches s.matchList) (hf : Fresh g B) (henv : Settled B env)
    (hdel : ∀ f ∈ flatFeeds s, ∀ id ∈ (f.tuples (g ++ B) env).flatten, Outside B id) :
    ∀ F ∈ levelFeeds (fun P => [P]) [] s.matchList, ∀ σ,
      σ ∈ evalMatches g env F ↔ σ ∈ evalMatches (g ++ B) env F := by
  have hall := feeds_settled hwf hd hr hf henv hdel
  have hnd := fun F hF => nodup_within (levelFeeds_within hwf hd F hF) hd
  intro F hF σ
  refine ⟨levelFeeds_local hf henv _ (fun Q hQ _ F hF => by simp at hF; exact hF ▸ hQ) [] _
    (fun σ hσ => by simpa [evalMatches] using hσ) (fun F hF => ⟨hnd F hF, hall F hF⟩) F hF σ, fun h => ?_⟩
  exact evalMatches_paths_antitone hf
    (levelFeeds_shape _ (fun Q hQ F hF => by simp at hF; exact hF ▸ hQ) [] _ (by simp [FeedShape]) F hF)
    (hnd F hF) henv h (hall F hF σ h)

/-- **A feed reads only what the feeds deliver.** A replica `g` that holds
every fact the feeds of `s` deliver on the replicator's graph `g ++ B` finds,
for each feed, the solutions the replicator finds. The feeds are those of the
renamed specification (`withDistinctLabels`), as a port builds them. -/
theorem feeds_local {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) (hf : Fresh g B) (henv : Settled B env)
    (hdel : ∀ id ∈ delivered (withDistinctLabels s) (g ++ B) env, Outside B id) :
    ∀ f ∈ buildFeeds (withDistinctLabels s), ∀ σ,
      σ ∈ evalMatches g env f.matchList ↔ σ ∈ evalMatches (g ++ B) env f.matchList := by
  intro f hfm σ
  obtain ⟨d, hd, hfd⟩ := mem_buildFeeds.mp hfm
  obtain ⟨hfd', -⟩ := List.mem_filter.mp hfd
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hfd'
  exact flatFeeds_local (withDistinctLabels_descendants_wellFormed hwf d hd) (withDistinctLabels_distinct s d hd)
    (withDistinctLabels_rooted hr d hd) hf henv
    (fun f1 hf1 id hid => hdel id (List.mem_flatMap.mpr ⟨f1, mem_buildFeeds.mpr ⟨d, hd, hf1⟩, hid⟩)) F hF σ

end JinagaSpec
