import JinagaSpec.Proofs.Defer

/-!
# What an excluding feed's cut is scoped in

An excluding feed cut at what its condition depends on (`Cut.feed`) is not a
prefix of the feed so far: it drops the units the condition's unit does not
need, and the states of the conditions its condition does not depend on.
`feeds_cover` needs its tuples to go on from the feed so far's: every
solution of the feed so far restricts to a solution of the cut
(`restrict_eval`). That holds when the cut's path conditions are a sublist
of the feed so far's, its filters are among the feed so far's, and the cut is
scoped on its own (`ScopedMatches`): a match it keeps names nothing it drops.

The last is a fact about what a level's matches name. A match names only the
labels in scope, the labels it declares, and the unknowns of the matches
before it that it needs (`refs_level`); `needed` is closed under needing
(`needed_closed`). So the matches of the feed so far that the unit needs, and
the context the level is walked in, are scoped without the rest
(`scoped_sublist`).
-/
namespace JinagaSpec

/-! ## What a scoped list names -/

mutual
  /-- A scoped list names only labels in scope and labels it declares. -/
  theorem used_scoped : ∀ {S : List Name} {ms : List Match}, ScopedMatches S ms →
      ∀ x ∈ usedInMatches ms, x ∈ S ∨ x ∈ declaredMatches ms
    | _, [], _, _, h => by simp [usedInMatches] at h
    | S, .mk u cs :: rest, ⟨hcs, hrest⟩, x, h => by
      simp only [usedInMatches, List.mem_append] at h
      simp only [declaredMatches, List.mem_cons, List.mem_append]
      rcases h with h | h
      · rcases usedConditions_scoped hcs x h with h | h | h
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases used_scoped hrest x h with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))

  theorem usedConditions_scoped : ∀ {inner outer : List Name} {cs : List Condition},
      ScopedConditions inner outer cs → ∀ x ∈ usedInConditions cs, x ∈ inner ∨ x ∈ outer ∨ x ∈ declaredConditions cs
    | _, _, [], _, _, h => by simp [usedInConditions] at h
    | inner, outer, .path pc :: cs, ⟨hc, hcs⟩, x, h => by
      simp only [usedInConditions, usedInCondition, List.mem_append, List.mem_singleton] at h
      rcases h with rfl | h
      · exact Or.inr (Or.inl hc)
      · rcases usedConditions_scoped hcs x h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simpa [declaredConditions] using h))
    | inner, outer, .existential e ms :: cs, ⟨hc, hcs⟩, x, h => by
      simp only [usedInConditions, usedInCondition, List.mem_append] at h
      simp only [declaredConditions, List.mem_append]
      rcases h with h | h
      · exact (used_scoped hc x h).elim Or.inl fun h => Or.inr (Or.inr (Or.inl h))
      · rcases usedConditions_scoped hcs x h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
end

mutual
  /-- Scope needs only the labels the matches name: a scoped list is scoped in
  any `S1` that holds each label of `S2` it names. -/
  theorem scoped_restrictUsed : ∀ {S2 S1 : List Name} {ms : List Match}, ScopedMatches S2 ms →
      (∀ x ∈ usedInMatches ms, x ∈ S2 → x ∈ S1) → ScopedMatches S1 ms
    | _, _, [], _, _ => trivial
    | S2, S1, .mk u cs :: rest, ⟨hcs, hrest⟩, h => by
      simp only [usedInMatches, List.mem_append] at h
      have lift : ∀ x, (x ∈ S2 → x ∈ S1) → x ∈ u.name :: S2 → x ∈ u.name :: S1 := fun x hx h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hx h)
      exact ⟨scopedConditions_restrictUsed hcs (fun x hx => lift x (h x (.inl hx))) (fun x hx => h x (.inl hx)),
        scoped_restrictUsed hrest fun x hx => lift x (h x (.inr hx))⟩

  theorem scopedConditions_restrictUsed : ∀ {inner2 inner1 outer2 outer1 : List Name} {cs : List Condition},
      ScopedConditions inner2 outer2 cs → (∀ x ∈ usedInConditions cs, x ∈ inner2 → x ∈ inner1) →
      (∀ x ∈ usedInConditions cs, x ∈ outer2 → x ∈ outer1) → ScopedConditions inner1 outer1 cs
    | _, _, _, _, [], _, _, _ => trivial
    | _, _, _, _, .path pc :: cs, ⟨hc, hcs⟩, hi, ho => by
      simp only [usedInConditions, usedInCondition, List.mem_append, List.mem_singleton] at hi ho
      exact ⟨ho _ (.inl rfl) hc, scopedConditions_restrictUsed hcs (fun x hx => hi x (.inr hx)) (fun x hx => ho x (.inr hx))⟩
    | _, _, _, _, .existential _ ms :: cs, ⟨hc, hcs⟩, hi, ho => by
      simp only [usedInConditions, usedInCondition, List.mem_append] at hi ho
      exact ⟨scoped_restrictUsed hc fun x hx => hi x (.inl hx),
        scopedConditions_restrictUsed hcs (fun x hx => hi x (.inr hx)) (fun x hx => ho x (.inr hx))⟩
end

/-- **A sublist is scoped on its own** when every label it names that the
list binds, it binds too. -/
theorem scoped_sublist : ∀ {L1 L2 : List Match}, List.Sublist L1 L2 → ∀ {S2 S1 : List Name}, ScopedMatches S2 L2 →
    (names L2).Nodup → (∀ x ∈ names L2, x ∉ S2) →
    (∀ x ∈ usedInMatches L1, (x ∈ S2 → x ∈ S1) ∧ (x ∈ names L2 → x ∈ names L1)) → ScopedMatches S1 L1
  | _, _, .slnil, _, _, _, _, _, _ => trivial
  | L1, _, .cons q hs, S2, S1, hsc, hnd, hdis, h => by
    obtain ⟨u, cs⟩ := q
    obtain ⟨-, hrest⟩ := hsc
    have hq : u.name ∉ names L1 := fun hm =>
      (List.nodup_cons.mp (show (_ :: names _).Nodup from hnd)).1 (hs.map _ |>.subset hm)
    refine scoped_sublist hs hrest (List.nodup_cons.mp (show (_ :: names _).Nodup from hnd)).2
      (fun x hx hS => ?_) fun x hx => ⟨fun hS => ?_, fun hn => (h x hx).2 (List.mem_cons_of_mem _ hn)⟩
    · rcases List.mem_cons.mp hS with rfl | hS
      · exact (List.nodup_cons.mp (show (_ :: names _).Nodup from hnd)).1 hx
      · exact hdis x (List.mem_cons_of_mem _ hx) hS
    · rcases List.mem_cons.mp hS with rfl | hS
      · exact absurd ((h _ hx).2 (List.mem_cons_self ..)) hq
      · exact (h x hx).1 hS
  | _, _, .cons_cons a hs, S2, S1, hsc, hnd, hdis, h => by
    obtain ⟨u, cs⟩ := a
    obtain ⟨hcs, hrest⟩ := hsc
    have hnd' := List.nodup_cons.mp (show (_ :: names _).Nodup from hnd)
    simp only [usedInMatches, List.mem_append] at h
    have lift : ∀ x, (x ∈ S2 → x ∈ S1) → x ∈ u.name :: S2 → x ∈ u.name :: S1 := fun x hx h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hx h)
    refine ⟨scopedConditions_restrictUsed hcs (fun x hx => lift x (h x (.inl hx)).1) (fun x hx => (h x (.inl hx)).1),
      scoped_sublist hs hrest hnd'.2 (fun x hx hS => ?_) fun x hx => ⟨lift x (h x (.inr hx)).1, fun hn => ?_⟩⟩
    · rcases List.mem_cons.mp hS with rfl | hS
      · exact hnd'.1 hx
      · exact hdis x (List.mem_cons_of_mem _ hx) hS
    · rcases List.mem_cons.mp ((h x (.inr hx)).2 (List.mem_cons_of_mem _ hn)) with rfl | h'
      · exact absurd hn hnd'.1
      · exact h'

/-! ## Negative conditions can be checked at the end of a flat level -/

theorem allHold_flat_iff {G : Graph} {e : Env} {u : Name} :
    ∀ {cs : List Condition}, FlatConditions cs →
      (allHold G e u cs = true ↔ allHold G e u (cs.filter (·.isPath)) = true ∧
        ∀ ns, Condition.existential false ns ∈ cs → evalMatches G e ns = [])
  | [], _ => by simp [allHold]
  | c :: cs, hfl => by
    have ih := allHold_flat_iff (u := u) (e := e) (G := G) (cs := cs) fun d hd => hfl d (List.mem_cons_of_mem _ hd)
    rcases hfl c (List.mem_cons_self ..) with hp | ⟨ns, rfl⟩
    · cases c with
      | path pc =>
        simp only [allHold, List.filter_cons, Condition.isPath, ite_true, Bool.and_eq_true, ih, List.mem_cons,
          reduceCtorEq, false_or]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
      | existential => simp [Condition.isPath] at hp
    · simp only [allHold, List.filter_cons, Condition.isPath, Bool.false_eq_true, ite_false, Bool.and_eq_true, ih,
        List.mem_cons, Condition.existential.injEq, true_and]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h2, fun n hn => ?_⟩
        rcases hn with rfl | hn
        · simp only [holds] at h1; cases h : evalMatches G e n <;> simp_all
        · exact h3 n hn
      · rintro ⟨h2, h3⟩
        refine ⟨?_, h2, fun n hn => h3 n (Or.inr hn)⟩
        have := h3 ns (Or.inl rfl)
        simp [holds, this]

theorem negatives_cons (m : Match) (L : List Match) :
    (m :: L).flatMap Match.negatives = m.negatives ++ L.flatMap Match.negatives := rfl

/-- In a flat level, scoped and binding each label once, a solution is a
solution of the path conditions at which every negative condition has none. -/
theorem flat_end {G : Graph} : ∀ (L : List Match) (S : List Name) (e σ : Env),
    Flat L → ScopedMatches S L → (names L).Nodup → (∀ x ∈ names L, x ∉ S) →
    (σ ∈ evalMatches G e L ↔ σ ∈ evalMatches G e (L.map Match.paths) ∧
      ∀ ns ∈ L.flatMap Match.negatives, evalMatches G σ ns = [])
  | [], _, _, _, _, _, _, _ => by simp [evalMatches]
  | .mk u cs :: L, S, e, σ, hfl, ⟨hcs, hL⟩, hnd, hdis => by
    have hnd' : u.name ∉ names L ∧ (names L).Nodup := by simpa [names] using hnd
    have hdis' : ∀ x ∈ names L, x ∉ u.name :: S := by
      intro x hx hxS
      rcases List.mem_cons.mp hxS with rfl | hxS
      · exact hnd'.1 hx
      · exact hdis x (by simp [names] at hx ⊢; exact Or.inr hx) hxS
    have hflc : FlatConditions cs := hfl _ (List.mem_cons_self ..)
    have hflL : Flat L := fun m hm => hfl m (List.mem_cons_of_mem _ hm)
    -- A negative condition of this match reads the same where it is checked as at the end.
    have hneg : ∀ (f : Fact) (σ : Env), σ ∈ evalMatches G (e.bind u.name f.id) (L.map Match.paths) →
        ∀ ns ∈ (Match.mk u cs).negatives,
          (evalMatches G (e.bind u.name f.id) ns = [] ↔ evalMatches G σ ns = []) := by
      intro f σ hσ ns hns
      have hag : Agree (u.name :: S) (e.bind u.name f.id) σ := fun x hx =>
        (evalMatches_frame hσ x (show x ∉ names (L.map Match.paths) by
          rw [names_paths]; exact fun hm => hdis' x hm hx)).symm
      have hsc := scopedConditions_mem hcs (Match.mem_negatives.mp hns)
      have := holds_agree G (.existential false ns) u.name S _ σ hsc hag
      simp only [holds] at this
      cases h1 : evalMatches G (e.bind u.name f.id) ns <;> cases h2 : evalMatches G σ ns <;> simp_all
    constructor
    · intro h
      obtain ⟨f, hf, ht, hc, hr⟩ := mem_evalMatches_cons.mp h
      obtain ⟨hp, hn'⟩ := (allHold_flat_iff hflc).mp hc
      have hn : ∀ ns ∈ (Match.mk u cs).negatives, evalMatches G (e.bind u.name f.id) ns = [] :=
        fun ns hns => hn' ns (Match.mem_negatives.mp hns)
      obtain ⟨hr1, hr2⟩ := (flat_end L _ _ σ hflL hL hnd'.2 hdis').mp hr
      refine ⟨mem_evalMatches_cons.mpr ⟨f, hf, ht, hp, hr1⟩, fun ns hns => ?_⟩
      rw [negatives_cons] at hns
      rcases List.mem_append.mp hns with hns | hns
      · exact (hneg f σ hr1 ns hns).mp (hn ns hns)
      · exact hr2 ns hns
    · rintro ⟨h, hn⟩
      obtain ⟨f, hf, ht, hp, hr⟩ := mem_evalMatches_cons.mp h
      refine mem_evalMatches_cons.mpr ⟨f, hf, ht, (allHold_flat_iff hflc).mpr ⟨hp, fun ns hns =>
        (hneg f σ hr ns (Match.mem_negatives.mpr hns)).mpr
          (hn ns (by rw [negatives_cons]; exact List.mem_append_left _ (Match.mem_negatives.mpr hns)))⟩, ?_⟩
      exact (flat_end L _ _ σ hflL hL hnd'.2 hdis').mpr ⟨hr, fun ns hns =>
        hn ns (by rw [negatives_cons]; exact List.mem_append_right _ hns)⟩

theorem empty_agree {G : Graph} {S : List Name} {e e' : Env} {L : List Match} (hag : Agree S e e')
    (hsc : ScopedMatches S L) (h : evalMatches G e L = []) : evalMatches G e' L = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    obtain ⟨x', hx', -⟩ := evalMatches_agree G L S e' e hsc hag.symm x hx
    simp [h] at hx'

/-! ## A sublist's solutions -/

/-- **Every solution of a list restricts to one of a scoped sublist**, from an
environment that agrees on the sublist's scope. -/
theorem eval_sublist {G : Graph} : ∀ {L1 L2 : List Match}, List.Sublist L1 L2 → ∀ {S : List Name} {env env' σ : Env},
    ScopedMatches S L1 → (names L2).Nodup → (∀ x ∈ names L2, x ∉ S) → Agree S env env' →
    σ ∈ evalMatches G env L2 → ∃ σ1 ∈ evalMatches G env' L1, Agree (names L1) σ1 σ
  | _, _, .slnil, _, _, env', σ, _, _, _, _, _ => ⟨env', by simp [evalMatches], fun x hx => by simp [names] at hx⟩
  | L1, _, .cons q hs, S, env, env', σ, hsc, hnd, hdis, hag, h => by
    obtain ⟨u, cs⟩ := q
    obtain ⟨f, -, -, -, hr⟩ := mem_evalMatches_cons.mp h
    have hnd' := List.nodup_cons.mp (show (_ :: names _).Nodup from hnd)
    refine eval_sublist hs hsc hnd'.2 (fun x hx => hdis x (List.mem_cons_of_mem _ hx)) (fun x hx => ?_) hr
    have : x ≠ u.name := fun he => hdis x (by simp [names, he]) hx
    simp [Env.bind, this, hag x hx]
  | _, _, .cons_cons a hs, S, env, env', σ, hsc, hnd, hdis, hag, h => by
    obtain ⟨u, cs⟩ := a
    obtain ⟨hcs, hrest⟩ := hsc
    obtain ⟨f, hf, ht, hc, hr⟩ := mem_evalMatches_cons.mp h
    have hnd' := List.nodup_cons.mp (show (_ :: names _).Nodup from hnd)
    have hag' := hag.bind u.name f.id
    obtain ⟨σ1, hσ1, ag⟩ := eval_sublist hs hrest hnd'.2 (fun x hx hS => by
      rcases List.mem_cons.mp hS with rfl | hS
      · exact hnd'.1 hx
      · exact hdis x (List.mem_cons_of_mem _ hx) hS) hag' hr
    have hc' : allHold G (env'.bind u.name f.id) u.name cs = true := by
      rw [allHold_eq_all, List.all_eq_true] at hc ⊢
      exact fun c hm => (holds_agree G c u.name S _ _ (scopedConditions_mem hcs hm) hag') ▸ hc c hm
    refine ⟨σ1, mem_evalMatches_cons.mpr ⟨f, hf, ht, hc', hσ1⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp (show x ∈ u.name :: names _ from hx) with rfl | hx
    · have h1 : u.name ∉ names _ := hnd'.1
      rw [evalMatches_frame hσ1 _ fun hm => h1 (hs.map _ |>.subset hm), evalMatches_frame hr _ h1]
      simp [Env.bind]
    · exact ag x hx

theorem FeedShape.flat {L : List Match} (h : FeedShape L) : Flat L := fun m hm c hc =>
  (h m hm c hc).imp id fun ⟨ns, he, _⟩ => ⟨ns, he⟩

/-- The negative conditions written on a feed's matches. -/
abbrev filtersOf (A : List Match) : List (List Match) := A.flatMap Match.negatives

/-- **Every solution of a feed restricts to one of a scoped feed** whose path
conditions are a sublist of its own and whose filters are among its own. -/
theorem restrict_eval {G : Graph} {env : Env} {G0 : List Name} {A Q : List Match}
    (hA : ScopedMatches G0 A) (hAf : FeedShape A) (hQ : ScopedMatches G0 Q) (hQf : FeedShape Q)
    (hnd : (names Q).Nodup) (hdis : ∀ x ∈ names Q, x ∉ G0)
    (hsub : List.Sublist (A.map Match.paths) (Q.map Match.paths)) (hneg : ∀ N ∈ filtersOf A, N ∈ filtersOf Q)
    {τ : Env} (hτ : τ ∈ evalMatches G env Q) : ∃ τA ∈ evalMatches G env A, Agree (G0 ++ names A) τA τ := by
  have hsubn : List.Sublist (names A) (names Q) := by
    have : List.Sublist (names (A.map Match.paths)) (names (Q.map Match.paths)) := hsub.map _
    rwa [names_paths, names_paths] at this
  have hndA := hsubn.nodup hnd
  have hdisA : ∀ x ∈ names A, x ∉ G0 := fun x hx => hdis x (hsubn.subset hx)
  obtain ⟨hτp, hτn⟩ := (flat_end Q G0 env τ hQf.flat hQ hnd hdis).mp hτ
  obtain ⟨τA, hτA, ag⟩ := eval_sublist hsub (scoped_paths hA) (by rw [names_paths]; exact hnd)
    (by rw [names_paths]; exact hdis) (fun _ _ => rfl) hτp
  rw [names_paths] at ag
  have agG : Agree (G0 ++ names A) τA τ := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · rw [evalMatches_frame hτA x (show x ∉ names (A.map Match.paths) by rw [names_paths]; exact fun h => hdisA x h hx),
        evalMatches_frame hτ x fun h => hdis x h hx]
    · exact ag x hx
  refine ⟨τA, (flat_end A G0 env τA hAf.flat hA hndA hdisA).mpr ⟨hτA, fun N hN => ?_⟩, agG⟩
  obtain ⟨m, hm, hN'⟩ := List.mem_flatMap.mp hN
  refine empty_agree agG.symm (scopedMatches_mono _ _ _ (fun x hx => ?_) (scoped_negatives hA m hm N hN'))
    (hτn N (hneg N hN))
  rcases mem_scopeAfter.mp hx with hx | hx
  · exact List.mem_append_right _ hx
  · exact List.mem_append_left _ hx

/-! ## What a level's matches name of each other -/

theorem mem_declared_of_names : ∀ {ms : List Match} {x : Name}, x ∈ names ms → x ∈ declaredMatches ms
  | .mk u cs :: rest, x, h => by
    rcases List.mem_cons.mp (show x ∈ u.name :: names rest from h) with rfl | h
    · simp [declaredMatches]
    · simp [declaredMatches, mem_declared_of_names h]

mutual
  /-- A label used and not declared inside is free. -/
  theorem free_of_used : ∀ {I : List Name} {x : Name} {ms : List Match}, x ∉ I → x ∈ usedInMatches ms →
      x ∉ declaredMatches ms → x ∈ freeInMatches I ms
    | _, _, [], _, h, _ => by simp [usedInMatches] at h
    | I, x, .mk u cs :: rest, hI, h, hd => by
      simp only [usedInMatches, declaredMatches, freeInMatches, List.mem_append, List.mem_cons, not_or] at h hd ⊢
      exact h.imp (freeConditions_of_used hI · hd.2.1) (free_of_used hI · hd.2.2)

  theorem freeConditions_of_used : ∀ {I : List Name} {x : Name} {cs : List Condition}, x ∉ I →
      x ∈ usedInConditions cs → x ∉ declaredConditions cs → x ∈ freeInConditions I cs
    | _, _, [], _, h, _ => by simp [usedInConditions] at h
    | I, x, .path pc :: cs, hI, h, hd => by
      simp only [usedInConditions, usedInCondition, declaredConditions, freeInConditions, List.mem_append,
        List.mem_singleton] at h hd ⊢
      rcases h with rfl | h
      · exact .inl (by simp [hI])
      · exact .inr (freeConditions_of_used hI h hd)
    | I, x, .existential _ ms :: cs, hI, h, hd => by
      simp only [usedInConditions, usedInCondition, declaredConditions, freeInConditions, List.mem_append,
        not_or] at h hd ⊢
      refine h.imp (fun h => free_of_used ?_ h hd.1) (freeConditions_of_used hI · hd.2)
      simp only [List.mem_append, not_or]
      exact ⟨hI, fun hn => hd.1 (mem_declared_of_names hn)⟩
end

mutual
  /-- A free label is used. -/
  theorem used_of_free : ∀ {I : List Name} {x : Name} {ms : List Match}, x ∈ freeInMatches I ms → x ∈ usedInMatches ms
    | _, _, [], h => by simp [freeInMatches] at h
    | _, _, .mk _ cs :: rest, h => by
      simp only [freeInMatches, usedInMatches, List.mem_append] at h ⊢
      exact h.imp usedConditions_of_free used_of_free

  theorem usedConditions_of_free : ∀ {I : List Name} {x : Name} {cs : List Condition},
      x ∈ freeInConditions I cs → x ∈ usedInConditions cs
    | _, _, [], h => by simp [freeInConditions] at h
    | _, _, .path pc :: cs, h => by
      simp only [freeInConditions, usedInConditions, usedInCondition, List.mem_append] at h ⊢
      refine h.imp (fun h => ?_) usedConditions_of_free
      split at h <;> simp_all
    | _, _, .existential _ ms :: cs, h => by
      simp only [freeInConditions, usedInConditions, usedInCondition, List.mem_append] at h ⊢
      exact h.imp used_of_free usedConditions_of_free
end

theorem freeLabels_iff {x : Name} : ∀ {cs : List Condition},
    (∃ c ∈ cs, x ∈ c.freeLabels) ↔ x ∈ freeInConditions [] cs
  | [] => by simp [freeInConditions]
  | .path pc :: cs => by simp [freeInConditions, Condition.freeLabels, ← freeLabels_iff (cs := cs)]
  | .existential e ms :: cs => by simp [freeInConditions, Condition.freeLabels, ← freeLabels_iff (cs := cs)]

/-- A match needs a match whose unknown it uses and does not declare. -/
theorem needs_of_used {h h' : Match} (hx : h'.unknown.name ∈ usedInConditions h.conditions)
    (hd : h'.unknown.name ∉ declaredConditions h.conditions) : h.needs h' = true := by
  obtain ⟨c, hc, hf⟩ := freeLabels_iff.mpr (freeConditions_of_used (I := []) (by simp) hx hd)
  exact List.any_eq_true.mpr ⟨c, hc, List.elem_iff.mpr hf⟩

theorem used_of_needs {h h' : Match} (hn : h.needs h' = true) : h'.unknown.name ∈ usedInConditions h.conditions := by
  obtain ⟨c, hc, hf⟩ := List.any_eq_true.mp hn
  exact usedConditions_of_free (freeLabels_iff.mp ⟨c, hc, List.elem_iff.mp hf⟩)

theorem declared_mk (u : Label) (cs : List Condition) (rest : List Match) :
    declaredMatches (.mk u cs :: rest) = u.name :: (declaredConditions cs ++ declaredMatches rest) := by
  simp [declaredMatches]

/-- **A match names of the other matches of its level only the unknowns of
earlier ones, which it needs.** -/
theorem refs_level {S : List Name} {a b : List Match} {h : Match} (hsc : ScopedMatches S (a ++ h :: b))
    (hd : Distinct S (a ++ h :: b)) {x : Name} (hx : x ∈ usedInConditions h.conditions)
    (hab : x ∈ declaredMatches a ∨ x ∈ declaredMatches b) :
    ∃ h' ∈ a, x = h'.unknown.name ∧ h.needs h' = true := by
  obtain ⟨u, cs⟩ := h
  have hsc' := (scopedMatches_append.mp hsc).2.1
  have hnd := hd.1
  rw [declared_append, declared_mk] at hnd
  have hnd' := List.nodup_append.mp hnd
  have hnd2 := List.nodup_cons.mp hnd'.2.1
  have hnd3 := List.nodup_append.mp hnd2.2
  have hxu : x ≠ u.name ∧ x ∉ declaredConditions cs := by
    rcases hab with hab | hab
    · exact ⟨fun he => hnd'.2.2 x hab u.name (by simp) he,
        fun hc => hnd'.2.2 x hab x (by simp [hc]) rfl⟩
    · exact ⟨fun he => hnd2.1 (by simp [← he, hab]), fun hc => hnd3.2.2 x hc x hab rfl⟩
  have hxS : x ∉ S := hd.2 x (by
    rw [declared_append, declared_mk]; rcases hab with hab | hab <;> simp [hab])
  rcases usedConditions_scoped hsc' x hx with h | h | h
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h hxu.1
    · rcases mem_scopeAfter.mp h with h | h
      · obtain ⟨h', hh', rfl⟩ := List.mem_map.mp h
        exact ⟨h', hh', rfl, needs_of_used hx hxu.2⟩
      · exact absurd h hxS
  · rcases mem_scopeAfter.mp h with h | h
    · obtain ⟨h', hh', rfl⟩ := List.mem_map.mp h
      exact ⟨h', hh', rfl, needs_of_used hx hxu.2⟩
    · exact absurd h hxS
  · exact absurd h hxu.2

/-- No match of a level needs a later one. -/
theorem needs_later {S : List Name} {a b : List Match} {h : Match} (hsc : ScopedMatches S (a ++ h :: b))
    (hd : Distinct S (a ++ h :: b)) {h' : Match} (hh' : h' ∈ b) : h.needs h' = false := by
  cases hn : h.needs h' with
  | false => rfl
  | true =>
    have hb : h'.unknown.name ∈ declaredMatches b := by
      obtain ⟨b1, b2, rfl⟩ := List.append_of_mem hh'
      obtain ⟨u', cs'⟩ := h'
      rw [declared_append, declared_mk]; simp
    obtain ⟨h'', hh'', he, -⟩ := refs_level hsc hd (used_of_needs hn) (.inr hb)
    have hnd := hd.1
    rw [declared_append] at hnd
    exact absurd rfl ((List.nodup_append.mp hnd).2.2 _ (he ▸ mem_declared_of_names (List.mem_map_of_mem hh''))
      _ (by obtain ⟨u, cs⟩ := h; rw [declared_mk]; simp [hb]))

/-! ## The matches a unit needs -/

theorem needed_cons (m b : Match) (bs : List Match) :
    needed m (b :: bs) = if (m :: needed m bs).any (·.needs b) then b :: needed m bs else needed m bs := rfl

theorem needed_sublist (m : Match) : ∀ before : List Match, List.Sublist (needed m before) before
  | [] => .slnil
  | b :: bs => by
    rw [needed_cons]; split
    · exact (needed_sublist m bs).cons_cons b
    · exact (needed_sublist m bs).cons b

/-- A set of matches of `before` that holds every match of `before` one of
them needs, besides itself. -/
def NeedClosed (D before : List Match) : Prop := ∀ y ∈ D, ∀ h ∈ before, y ≠ h → y.needs h = true → h ∈ D

/-- **`needed` holds what the unit needs, and is closed**, when no match of
`before` needs a later one. -/
theorem needed_closed (m : Match) : ∀ {before : List Match},
    (∀ a h b, before = a ++ h :: b → ∀ h' ∈ b, h.needs h' = false) →
    ∀ y ∈ m :: needed m before, ∀ h ∈ before, y ≠ h → y.needs h = true → h ∈ needed m before
  | [], _, _, _, _, hh, _, _ => by simp at hh
  | b :: bs, hno, y, hy, h, hh, hne, hn => by
    have ih := needed_closed m (before := bs) fun a h c he => hno (b :: a) h c (by simp [he])
    have hy' : y ∈ m :: needed m bs ∨ y = b := by
      rw [needed_cons] at hy; split at hy
      · simp only [List.mem_cons] at hy ⊢; rcases hy with h | h | h <;> simp [h]
      · exact .inl hy
    rw [needed_cons]
    rcases List.mem_cons.mp hh with rfl | hb
    · split
      · exact List.mem_cons_self ..
      · exact absurd (List.any_eq_true.mpr ⟨y, hy'.resolve_right hne, hn⟩) ‹_›
    · rcases hy' with hy' | rfl
      · have := ih y hy' h hb hne hn
        split <;> simp [this]
      · exact absurd hn (by rw [hno [] _ bs rfl h hb]; simp)

theorem needed_closed' (m : Match) {before : List Match}
    (hno : ∀ a h b, before = a ++ h :: b → ∀ h' ∈ b, h.needs h' = false) : NeedClosed (needed m before) before :=
  fun y hy => needed_closed m hno y (List.mem_cons_of_mem _ hy)


/-! ## What the walk hands on -/

theorem scopedConditions_append_ex {inner outer : List Name} {ns : List Match} (b : Bool) :
    ∀ {cs : List Condition}, ScopedConditions inner outer cs → ScopedMatches inner ns →
      ScopedConditions inner outer (cs ++ [.existential b ns])
  | [], _, hn => ⟨hn, trivial⟩
  | _ :: _, h, hn => ⟨h.1, scopedConditions_append_ex b h.2 hn⟩

/-- A filter scoped after a scoped feed keeps it scoped. -/
theorem scoped_addLast {ns : List Match} : ∀ {T : List Name} {S : List Match}, ScopedMatches T S →
    ScopedMatches (T ++ names S) ns → ScopedMatches T (addLast (.existential false ns) S)
  | _, [], _, _ => trivial
  | T, [.mk u cs], h, hns =>
    ⟨scopedConditions_append_ex false h.1 (scopedMatches_mono _ _ _ (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_cons_of_mem _ hx
      · simp only [names, List.map_cons, List.map_nil, List.mem_singleton] at hx; exact hx ▸ List.mem_cons_self ..) hns),
      trivial⟩
  | T, .mk u cs :: m' :: ms, h, hns =>
    ⟨h.1, scoped_addLast h.2 (scopedMatches_mono _ _ _ (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)
      · rcases List.mem_cons.mp (show x ∈ u.name :: names (m' :: ms) from hx) with rfl | hx
        · exact List.mem_append_left _ (List.mem_cons_self ..)
        · exact List.mem_append_right _ hx) hns)⟩

theorem addLast_cons (c : Condition) (m : Match) : ∀ {Q : List Match}, Q ≠ [] → addLast c (m :: Q) = m :: addLast c Q
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem addLast_append (c : Condition) {S : List Match} (hS : S ≠ []) :
    ∀ P : List Match, addLast c (P ++ S) = P ++ addLast c S
  | [] => rfl
  | m :: P => by
    rw [List.cons_append, addLast_cons c m (by simp [hS]), addLast_append c hS P]; rfl

/-- What the walk of pending negative conditions hands on: the partial before
a nonempty stretch `S` stays, and the stretch grows to `S'`, scoped where `S`
and the conditions are, binding only what `S` and the conditions declare. -/
def NOut (Q : List Match) (negs : List (List Match)) (Q' : List Match) : Prop :=
  ∀ P S T, Q = P ++ S → S ≠ [] → ScopedMatches T S → (∀ N ∈ negs, ScopedMatches (T ++ names S) N) →
    ∃ S', Q' = P ++ S' ∧ ScopedMatches T S' ∧ (∀ x ∈ names S, x ∈ names S') ∧
      ∀ x ∈ names S', x ∈ names S ∨ x ∈ negs.flatMap declaredMatches

/-- What the walk of a level hands on: the partial before `R` stays, and `R`
grows to `R'`, scoped where `R` and the level are, binding only what `R` and
the level declare. -/
def LOut (P ms Q' : List Match) : Prop :=
  ∀ P0 R T, P = P0 ++ R → ScopedMatches T R → ScopedMatches (T ++ names R) ms →
    ∃ R', Q' = P0 ++ R' ∧ ScopedMatches T R' ∧ (∀ x ∈ names R, x ∈ names R') ∧
      ∀ x ∈ names R', x ∈ names R ∨ x ∈ declaredMatches ms

theorem NOut.refl (Q : List Match) : NOut Q [] Q := fun _ S _ he _ hT _ => ⟨S, he, hT, fun _ h => h, fun _ h => .inl h⟩

theorem LOut.refl (P : List Match) : LOut P [] P := fun _ R _ he hT _ => ⟨R, he, hT, fun _ h => h, fun _ h => .inl h⟩

theorem NOut.trans {Q Q1 Q' : List Match} {N : List Match} {rest : List (List Match)} (h1 : NOut Q [N] Q1)
    (h2 : NOut Q1 rest Q') : NOut Q (N :: rest) Q' := by
  intro P S T he hS hT hN
  obtain ⟨S1, he1, hT1, g1, b1⟩ := h1 P S T he hS hT fun n hn => hN n (by simp at hn; simp [hn])
  obtain ⟨S', he', hT', g', b'⟩ := h2 P S1 T he1 (ne_nil_of_names hS g1) hT1 fun n hn =>
    scopedMatches_mono _ _ _ (fun x hx => (List.mem_append.mp hx).elim (List.mem_append_left _)
      fun hx => List.mem_append_right _ (g1 x hx)) (hN n (List.mem_cons_of_mem _ hn))
  refine ⟨S', he', hT', fun x hx => g' x (g1 x hx), fun x hx => ?_⟩
  rcases b' x hx with hx | hx
  · rcases b1 x hx with hx | hx
    · exact .inl hx
    · exact .inr (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx ⊢
                     exact List.mem_append_left _ hx)
  · exact .inr (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)

/-- Filtering keeps the stretch, with the filter on its last match. -/
theorem NOut.filter {Q N : List Match} : NOut Q [N] (addLast (.existential false (level N)) Q) := by
  intro P S T he hS hT hN
  subst he
  exact ⟨_, addLast_append _ hS P, scoped_addLast hT (scoped_level (hN N (List.mem_singleton_self _))),
    fun x hx => by rwa [names_addLast], fun x hx => .inl (by rwa [names_addLast] at hx)⟩

/-- Restoring hands on what the level of a negative condition of the condition
hands on, from the stretch and the condition's level. -/
theorem NOut.restore {Q N N' Q'' : List Match} (hN' : N' ∈ negativesOf N) (h : LOut (Q ++ level N) N' Q'') :
    NOut Q [N] Q'' := by
  intro P S T he hS hT hN
  subst he
  have hsc := hN N (List.mem_singleton_self _)
  obtain ⟨R', he', hT', g', b'⟩ := h P (S ++ level N) T (List.append_assoc ..)
    (scopedMatches_append.mpr ⟨hT, scopedMatches_mono _ _ _ (fun x hx => by
      rw [mem_scopeAfter]; rcases List.mem_append.mp hx with hx | hx
      · exact Or.inr hx
      · exact Or.inl hx) (scoped_level hsc)⟩)
    (scopedMatches_mono _ _ _ (fun x hx => by
      rw [names_append, ← List.append_assoc]; exact hx) (scoped_negativesOf hsc hN'))
  refine ⟨R', he', hT', fun x hx => g' x (by rw [names_append]; exact List.mem_append_left _ hx), fun x hx => ?_⟩
  have hw := within_level N
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rcases b' x hx with hx | hx
  · rw [names_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl hx
    · exact .inr (mem_within hw (List.mem_append_left _ hx))
  · exact .inr (mem_within hw (List.mem_append_right _ (mem_within (within_negative hN') hx)))

/-- A level's first unit, then the rest. -/
theorem LOut.unit {P Q1 Q' : List Match} {m : Match} {rest : List Match}
    (h1 : NOut (P ++ level [m]) (negativesOf [m]) Q1) (h2 : LOut Q1 rest Q') : LOut P (m :: rest) Q' := by
  intro P0 R T he hT hms
  subst he
  have hdc := declared_cons m rest
  have hwl := within_level [m]
  obtain ⟨u, cs⟩ := m
  obtain ⟨hcs, hrest⟩ := hms
  have hm : ScopedMatches (T ++ names R) [.mk u cs] := ⟨hcs, trivial⟩
  obtain ⟨S1, he1, hT1, g1, b1⟩ := h1 P0 (R ++ level [.mk u cs]) T (List.append_assoc ..) (by simp [level_ne_nil])
    (scopedMatches_append.mpr ⟨hT, scopedMatches_mono _ _ _ (fun x hx => by
      rw [mem_scopeAfter]; rcases List.mem_append.mp hx with hx | hx
      · exact Or.inr hx
      · exact Or.inl hx) (scoped_level hm)⟩)
    fun N hN => scopedMatches_mono _ _ _ (fun x hx => by
      rw [names_append, ← List.append_assoc]; exact hx) (scoped_negativesOf hm hN)
  obtain ⟨R', he', hT', g', b'⟩ := h2 P0 S1 T he1 hT1 (scopedMatches_mono _ _ _ (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_right _ (g1 _ (by rw [names_append]; exact List.mem_append_right _ (mem_names_level u cs)))
    · rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (g1 _ (by rw [names_append]; exact List.mem_append_left _ hx))) hrest)
  refine ⟨R', he', hT', fun x hx => g' x (g1 x (by rw [names_append]; exact List.mem_append_left _ hx)),
    fun x hx => ?_⟩
  rcases b' x hx with hx | hx
  · rcases b1 x hx with hx | hx
    · rw [names_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact .inl hx
      · exact .inr (mem_within hdc (List.mem_append_left _ (mem_within hwl (List.mem_append_left _ hx))))
    · exact .inr (mem_within hdc (List.mem_append_left _ (mem_within hwl (List.mem_append_right _ hx))))
  · exact .inr (mem_within hdc (List.mem_append_right _ hx))

end JinagaSpec
