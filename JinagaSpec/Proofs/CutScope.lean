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

end JinagaSpec
