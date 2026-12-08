import JinagaSpec.Proofs.CutScope
import JinagaSpec.Proofs.Cursor

/-!
# What the dependent cut keeps along the walk

Cut at what each condition depends on (`dependentFeeds`), an excluding feed
holds the cut `Cut.feed` rather than the feed so far. `flatFeeds_cover` needs
two things of every cut the walk reaches: a solution of the feed so far
restricts to a solution of the cut (`Restricts`), so the excluding feed
delivers the witnesses the read needs; and the cut is rooted (`Rooted`), so a
dropped excluding feed walks only to predecessors.

Both hold of every part of the cut, whichever of its conditions' states it
keeps (`Cut.part`), and are carried from one step of the walk to the next by
what the walk hands on (`NOut`, `LOut`, `Proofs/CutScope.lean`):

* `CutOK`, at a unit's pending negative conditions: the cut is within the
  feed so far, and each pending condition is scoped in `Tc`, which the base
  of the cut binds.
* `LevelOK`, at a level: the context `X` is within the partial `P`, binds the
  level's scope `T`, and the matches of `P` that any set of the level's
  matches closed under needing (`NeedClosed`) declare are scoped in `T`.
-/
namespace JinagaSpec

/-! ## Every feed is scoped and rooted -/

/-- A feed's path conditions name only givens and labels bound before them, and
each of its matches has one. -/
def Rooted (G0 : List Name) (Q : List Match) : Prop :=
  ScopedMatches G0 (Q.map Match.paths) ∧ ∀ m ∈ Q, HasPath m

theorem paths_paths (m : Match) : m.paths.paths = m.paths := by
  cases m; simp [Match.paths, List.filter_filter]

theorem negativesOf_rooted {N : List Match} (hr : RootedMatches N) : ∀ ns ∈ negativesOf N, RootedMatches ns := by
  intro ns hns
  obtain ⟨m, hm, hn⟩ := List.mem_flatMap.mp hns
  exact (flatten_rooted N hr).2 m hm ns hn

theorem Rooted.append {G0 : List Name} {Q N : List Match} (h : Rooted G0 Q) (hsc : ScopedMatches (G0 ++ names Q) N)
    (hr : RootedMatches N) : Rooted G0 (Q ++ level N) := by
  refine ⟨?_, fun m hm => ?_⟩
  · rw [List.map_append, scopedMatches_append]
    refine ⟨h.1, ?_⟩
    rw [show (level N).map Match.paths = level N by simp [level, List.map_map, Function.comp_def, paths_paths]]
    refine scopedMatches_mono _ _ _ (fun x hx => ?_) (scoped_level hsc)
    rw [mem_scopeAfter]
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inr hx
    · exact Or.inl (by rw [← names, names_paths]; exact hx)
  · rcases List.mem_append.mp hm with hm | hm
    · exact h.2 m hm
    · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      obtain ⟨c, hc, hp⟩ := (flatten_rooted N hr).1 m0 hm0
      obtain ⟨u, cs⟩ := m0
      exact ⟨c, List.mem_filter.mpr ⟨hc, hp⟩, hp⟩

theorem paths_addLast {c : Condition} (hc : c.isPath = false) :
    ∀ Q : List Match, (addLast c Q).map Match.paths = Q.map Match.paths
  | [] => rfl
  | [.mk u cs] => by simp [addLast, Match.addCondition, Match.paths, List.filter_append, hc]
  | m :: m' :: ms => by
    rw [show addLast c (m :: m' :: ms) = m :: addLast c (m' :: ms) from rfl, List.map_cons, paths_addLast hc (m' :: ms)]
    rfl

theorem hasPath_addLast (c : Condition) : ∀ Q : List Match, (∀ m ∈ Q, HasPath m) → ∀ m ∈ addLast c Q, HasPath m
  | [], _ => by simp [addLast]
  | [.mk u cs], h => by
    intro m hm
    simp [addLast, Match.addCondition] at hm; subst hm
    obtain ⟨c', hc', hp⟩ := h _ (List.mem_singleton_self _)
    exact ⟨c', List.mem_append_left _ hc', hp⟩
  | m :: m' :: ms, h => by
    rw [show addLast c (m :: m' :: ms) = m :: addLast c (m' :: ms) from rfl]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h x (List.mem_cons_self ..)
    · exact hasPath_addLast c (m' :: ms) (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx

theorem Rooted.addLast {G0 : List Name} {Q ns : List Match} (h : Rooted G0 Q) :
    Rooted G0 (JinagaSpec.addLast (.existential false ns) Q) :=
  ⟨by rw [paths_addLast rfl]; exact h.1, hasPath_addLast _ Q h.2⟩

theorem scoped_sub {S S' : List Name} {ms : List Match} (h : ScopedMatches S ms) (hs : ∀ x ∈ S, x ∈ S') :
    ScopedMatches S' ms := scopedMatches_mono _ _ _ hs h

/-- A filter on the last match keeps each solution at which it holds. -/
theorem mem_addLast_of {G : Graph} {ns : List Match} :
    ∀ {Q : List Match} {e σ : Env}, σ ∈ evalMatches G e Q → evalMatches G σ ns = [] →
      σ ∈ evalMatches G e (addLast (.existential false ns) Q)
  | [], _, _, h, _ => by simpa [addLast] using h
  | [.mk u cs], e, σ, h, hn => by
    simp only [addLast, Match.addCondition]
    obtain ⟨f, hf, ht, hc, hr⟩ := mem_evalMatches_cons.mp h
    simp only [evalMatches, List.mem_singleton] at hr
    subst hr
    refine mem_evalMatches_cons.mpr ⟨f, hf, ht, ?_, by simp [evalMatches]⟩
    rw [allHold_append]
    simp [hc, allHold, holds, hn]
  | m :: m' :: ms, e, σ, h, hn => by
    rw [show addLast (.existential false ns) (m :: m' :: ms) = m :: addLast (.existential false ns) (m' :: ms) from rfl]
    obtain ⟨u, cs⟩ := m
    obtain ⟨f, hf, ht, hc, hr⟩ := mem_evalMatches_cons.mp h
    exact mem_evalMatches_cons.mpr ⟨f, hf, ht, hc, mem_addLast_of hr hn⟩


/-! ## The matches a unit needs, at least -/

/-- **`needed` is the least set closed under needing**: a set that holds what
`m` and each of its own members need of `before` holds `needed m before`. -/
theorem needed_min (m : Match) {D : List Match} :
    ∀ {before : List Match}, (∀ y ∈ m :: D, ∀ h ∈ before, y.needs h = true → h ∈ D) →
      ∀ h ∈ needed m before, h ∈ D
  | [], _, h, hh => by simp [needed] at hh
  | b :: bs, hD, h, hh => by
    have ih := needed_min m (before := bs) fun y hy h' hh' => hD y hy h' (List.mem_cons_of_mem _ hh')
    rw [needed_cons] at hh
    split at hh
    · rename_i hc
      rcases List.mem_cons.mp hh with rfl | hh
      · obtain ⟨y, hy, hn⟩ := List.any_eq_true.mp hc
        refine hD y ?_ h (List.mem_cons_self ..) hn
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih y hy)
      · exact ih h hh
    · exact ih h hh

/-! ## Parts of a cut -/

/-- The cut with the states of the conditions `p` keeps. -/
def Cut.part (c : Cut) (p : Name × List Match × Option (List Match) → Bool) : List Match :=
  (c.states.filter p).foldl Cut.state c.base

theorem Cut.feed_part (c : Cut) : c.feed = c.part fun s => (c.holders.headD ("", [])).2.contains s.1 := rfl

theorem Cut.part_next (c : Cut) (ns : List Match) (st : Option (List Match))
    (p : Name × List Match × Option (List Match) → Bool) :
    (c.next ns st).part p =
      if p ((c.holders.headD ("", [])).1, ns, st) then Cut.state (c.part p) ((c.holders.headD ("", [])).1, ns, st)
      else c.part p := by
  unfold Cut.part Cut.next
  simp only [List.filter_append, List.filter_cons, List.filter_nil, List.foldl_append]
  split <;> rfl

theorem names_state_sub (L : List Match) (s : Name × List Match × Option (List Match)) :
    ∀ x ∈ names L, x ∈ names (Cut.state L s) := by
  obtain ⟨_, ns, st⟩ := s
  cases st <;> intro x hx <;> simp [Cut.state, names_addLast, names_append, hx]

theorem names_foldl_state : ∀ (sts : List (Name × List Match × Option (List Match))) (L : List Match),
    ∀ x ∈ names L, x ∈ names (sts.foldl Cut.state L)
  | [], _, _, hx => hx
  | s :: sts, L, x, hx => names_foldl_state sts _ x (names_state_sub L s x hx)

theorem Cut.base_sub_part (c : Cut) (p : Name × List Match × Option (List Match) → Bool) :
    ∀ x ∈ names c.base, x ∈ names (c.part p) := names_foldl_state _ _

/-! ## Restriction -/

/-- Every solution of `Q` restricts to one of `A`, agreeing on the givens and
`A`'s labels. -/
def Restricts (G : Graph) (env : Env) (G0 : List Name) (A Q : List Match) : Prop :=
  ∀ τ ∈ evalMatches G env Q, ∃ τA ∈ evalMatches G env A, Agree (G0 ++ names A) τA τ

section Restricts
variable {G : Graph} {env : Env} {G0 : List Name}

/-- Filtering the feed so far keeps a restriction. -/
theorem Restricts.filter {A Q ns : List Match} (hQ : Q ≠ []) (h : Restricts G env G0 A Q) :
    Restricts G env G0 A (JinagaSpec.addLast (.existential false ns) Q) :=
  fun τ hτ => h τ (mem_addLast hQ hτ).1

/-- Filtering both by a condition scoped in the restriction keeps it. -/
theorem Restricts.filter_both {A Q ns : List Match} (hQ : Q ≠ []) (hsc : ScopedMatches (G0 ++ names A) ns)
    (h : Restricts G env G0 A Q) :
    Restricts G env G0 (JinagaSpec.addLast (.existential false ns) A) (JinagaSpec.addLast (.existential false ns) Q) := by
  intro τ hτ
  obtain ⟨hτ, hn⟩ := mem_addLast hQ hτ
  obtain ⟨τA, hA, ag⟩ := h τ hτ
  exact ⟨τA, mem_addLast_of hA (empty_agree ag.symm hsc hn), by rw [names_addLast]; exact ag⟩

/-- Extending both by matches scoped in the restriction keeps it. -/
theorem Restricts.append_both {A Q ms : List Match} (hsc : ScopedMatches (G0 ++ names A) ms)
    (h : Restricts G env G0 A Q) : Restricts G env G0 (A ++ ms) (Q ++ ms) := by
  intro τ'' hτ''
  obtain ⟨τ, hτ, h2⟩ := mem_evalMatches_append.mp hτ''
  obtain ⟨τA, hA, ag⟩ := h τ hτ
  obtain ⟨e2, he2, ag2⟩ := evalMatches_agree G ms _ τ τA hsc ag.symm τ'' h2
  exact ⟨e2, mem_evalMatches_append.mpr ⟨τA, hA, he2⟩, fun x hx => (ag2 x (by
    rw [names_append, ← List.append_assoc] at hx; exact hx)).symm⟩

/-- Extending the feed so far by matches the restriction does not bind keeps it. -/
theorem Restricts.extend {A Q ms : List Match} (hdis : ∀ x ∈ names ms, x ∉ G0 ++ names A)
    (h : Restricts G env G0 A Q) : Restricts G env G0 A (Q ++ ms) := by
  intro τ'' hτ''
  obtain ⟨τ, hτ, h2⟩ := mem_evalMatches_append.mp hτ''
  obtain ⟨τA, hA, ag⟩ := h τ hτ
  exact ⟨τA, hA, fun x hx => (ag x hx).trans (evalMatches_frame h2 x fun hm => hdis x hm hx).symm⟩

end Restricts

/-! ## At a unit's pending negative conditions -/

/-- What the walk keeps of a unit's cut `c`, with `Q` the feed so far and
`negs` the conditions still to walk: every part of the cut binds only labels
of `Q`, and each pending condition is scoped in `Tc`, which the givens and the
cut's base bind. -/
structure CutOK (G0 Tc : List Name) (c : Cut) (Q : List Match) (negs : List (List Match)) : Prop where
  sub : ∀ p, ∀ x ∈ names (c.part p), x ∈ names Q
  negs : ∀ N ∈ negs, ScopedMatches Tc N
  scope : ∀ x ∈ Tc, x ∈ G0 ∨ x ∈ names c.base

theorem CutOK.scope_part {G0 Tc : List Name} {c : Cut} {Q : List Match} {negs : List (List Match)}
    (h : CutOK G0 Tc c Q negs) (p : Name × List Match × Option (List Match) → Bool) :
    ∀ x ∈ Tc, x ∈ G0 ++ names (c.part p) := fun x hx =>
  (h.scope x hx).elim (List.mem_append_left _) fun hb => List.mem_append_right _ (c.base_sub_part p x hb)

theorem CutOK.filter {G0 Tc : List Name} {c : Cut} {Q N : List Match} {rest : List (List Match)}
    (h : CutOK G0 Tc c Q (N :: rest)) :
    CutOK G0 Tc (c.next N none) (addLast (.existential false (level N)) Q) rest where
  sub p x hx := by
    rw [names_addLast]
    rw [Cut.part_next] at hx
    split at hx
    · exact h.sub p x (by simpa [Cut.state, names_addLast] using hx)
    · exact h.sub p x hx
  negs N' hN' := h.negs N' (List.mem_cons_of_mem _ hN')
  scope := h.scope

theorem CutOK.restore {G0 Tc : List Name} {c : Cut} {Q N ms : List Match} {rest : List (List Match)}
    (h : CutOK G0 Tc c Q (N :: rest)) :
    CutOK G0 Tc (c.next N (some ((Q ++ ms).drop Q.length))) (Q ++ ms) rest where
  sub p x hx := by
    rw [List.drop_left, Cut.part_next] at hx
    rw [names_append]
    split at hx
    · simp only [Cut.state, names_append, List.mem_append] at hx
      exact List.mem_append.mpr (hx.imp (h.sub p x) id)
    · exact List.mem_append_left _ (h.sub p x hx)
  negs N' hN' := h.negs N' (List.mem_cons_of_mem _ hN')
  scope := h.scope

/-- The emitted feed's restriction: a solution of the feed so far and a tuple
of the condition's level go on, on the cut. -/
theorem CutOK.emit {G : Graph} {env : Env} {G0 Tc : List Name} {c : Cut} {Q N : List Match}
    {rest : List (List Match)} (h : CutOK G0 Tc c Q (N :: rest)) (hr : Restricts G env G0 c.feed Q)
    {τ x : Env} (hτ : τ ∈ evalMatches G env Q) (hx : x ∈ evalMatches G τ (level N)) :
    ∃ x' ∈ evalMatches G env (c.feed ++ level N), Agree (G0 ++ names c.feed ++ names (level N)) x' x := by
  obtain ⟨τA, hA, ag⟩ := hr τ hτ
  have hsc : ScopedMatches (G0 ++ names c.feed) N :=
    scopedMatches_mono _ _ _ (h.scope_part _) (h.negs N (List.mem_cons_self ..))
  obtain ⟨x', hx', ag'⟩ := evalMatches_agree G _ _ τ τA (scoped_level hsc) ag.symm x hx
  exact ⟨x', mem_evalMatches_append.mpr ⟨τA, hA, hx'⟩, fun y hy => (ag' y hy).symm⟩

end JinagaSpec
