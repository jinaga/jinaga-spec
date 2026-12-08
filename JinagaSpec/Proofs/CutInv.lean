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

/-- Matches scoped after a rooted feed, each with a path condition, keep it
rooted. -/
theorem Rooted.app {G0 : List Name} {Q ms : List Match} (h : Rooted G0 Q) (hsc : ScopedMatches (G0 ++ names Q) ms)
    (hp : ∀ m ∈ ms, HasPath m) : Rooted G0 (Q ++ ms) := by
  refine ⟨?_, fun m hm => (List.mem_append.mp hm).elim (h.2 m) (hp m)⟩
  rw [List.map_append, scopedMatches_append]
  refine ⟨h.1, scopedMatches_mono _ _ _ (fun x hx => ?_) (scoped_paths hsc)⟩
  rw [mem_scopeAfter]
  rcases List.mem_append.mp hx with hx | hx
  · exact Or.inr hx
  · exact Or.inl (by rw [← names, names_paths]; exact hx)

theorem Rooted.append {G0 : List Name} {Q N : List Match} (h : Rooted G0 Q) (hsc : ScopedMatches (G0 ++ names Q) N)
    (hr : RootedMatches N) : Rooted G0 (Q ++ level N) := h.app (scoped_level hsc) fun m hm => by
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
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


/-! ## Passing a negative condition -/

/-- How the walk passes the negative condition `N`: filtered by it, or
restored through the level of one of its own negative conditions. -/
def Step (c : Cut) (Q N : List Match) (c' : Cut) (Q' : List Match) : Prop :=
  (c' = c.next N none ∧ Q' = addLast (.existential false (level N)) Q) ∨
    ∃ N' ∈ negativesOf N, LOut (Q ++ level N) N' Q' ∧ c' = c.next N (some (Q'.drop Q.length))

theorem Step.nout {c c' : Cut} {Q N Q' : List Match} (h : Step c Q N c' Q') : NOut Q [N] Q' := by
  rcases h with ⟨-, rfl⟩ | ⟨N', hN', ho, -⟩
  · exact NOut.filter
  · exact NOut.restore hN' ho

/-- What the walk keeps of a unit's cut `c` for the dependent cut: `CutOK`,
and every part of the cut restricts the feed so far. -/
structure NegInv (G : Graph) (env : Env) (G0 Tc : List Name) (c : Cut) (Q : List Match)
    (negs : List (List Match)) : Prop where
  ok : CutOK G0 Tc c Q negs
  res : ∀ p, Restricts G env G0 (c.part p) Q

section Neg
variable {G : Graph} {env : Env} {G0 Tc : List Name} {c : Cut} {Q N : List Match} {rest : List (List Match)}

/-- The labels the walk of `N` adds are declared by `N`, so fresh. -/
theorem fresh_of_hygiene (hy : Hygiene G0 Q (N :: rest)) {x : Name} (hx : x ∈ declaredMatches N) :
    x ∉ G0 ∧ x ∉ names Q := by
  have hx' : x ∈ (N :: rest).flatMap declaredMatches := by simp [hx]
  exact ⟨hy.ordinary x (List.mem_append_right _ hx'),
    fun hq => (List.nodup_append.mp hy.nodup).2.2 x hq x hx' rfl⟩

theorem NegInv.step {c' : Cut} {Q' : List Match} (h : NegInv G env G0 Tc c Q (N :: rest))
    (hy : Hygiene G0 Q (N :: rest)) (hQ : Q ≠ []) (hs : Step c Q N c' Q') : NegInv G env G0 Tc c' Q' rest := by
  have hscN := h.ok.negs N (List.mem_cons_self ..)
  rcases hs with ⟨rfl, rfl⟩ | ⟨N', hN', ho, rfl⟩
  · refine ⟨h.ok.filter, fun p => ?_⟩
    rw [Cut.part_next]; split
    · exact (h.res p).filter_both hQ (scopedMatches_mono _ _ _ (h.ok.scope_part p) (scoped_level hscN))
    · exact (h.res p).filter hQ
  · obtain ⟨R', rfl, hR', -, hb⟩ := ho Q (level N) Tc rfl (scoped_level hscN) (scoped_negativesOf hscN hN')
    refine ⟨h.ok.restore, fun p => ?_⟩
    rw [List.drop_left, Cut.part_next]; split
    · exact (h.res p).append_both (scopedMatches_mono _ _ _ (h.ok.scope_part p) hR')
    · refine (h.res p).extend fun x hx hx' => ?_
      have hd : x ∈ declaredMatches N := (hb x hx).elim
        (fun h => mem_within (within_level N) (List.mem_append_left _ h))
        fun h => mem_within (within_level N) (List.mem_append_right _ (mem_within (within_negative hN') h))
      obtain ⟨hg, hq⟩ := fresh_of_hygiene hy hd
      exact (List.mem_append.mp hx').elim hg fun hp => hq (h.ok.sub p x hp)

end Neg

/-! ## At a level -/

/-- The matches of a feed whose labels the matches `D` declare. -/
def declFilter (D : List Match) (x : Match) : Bool := (declaredMatches D).contains x.unknown.name

theorem filter_declFilter_nil (L : List Match) : L.filter (declFilter []) = [] := by
  simp [declFilter, declaredMatches]

theorem mem_declared_iff {x : Name} : ∀ {L : List Match}, x ∈ declaredMatches L ↔ ∃ h ∈ L, x ∈ declaredMatches [h]
  | [] => by simp [declaredMatches]
  | a :: L => by
    rw [show declaredMatches (a :: L) = declaredMatches [a] ++ declaredMatches L from declared_append [a] L,
      List.mem_append, mem_declared_iff (L := L)]
    simp

theorem needs_mem_needed (m : Match) {h : Match} : ∀ {before : List Match}, h ∈ before → m.needs h = true →
    h ∈ needed m before
  | b :: bs, hh, hn => by
    rw [needed_cons]
    rcases List.mem_cons.mp hh with rfl | hh
    · split
      · exact List.mem_cons_self ..
      · exact absurd (List.any_eq_true.mpr ⟨m, List.mem_cons_self .., hn⟩) ‹_›
    · have := needs_mem_needed m hh hn
      split <;> simp [this]

/-- What the walk keeps at a level `ms`, after the partial feed `P`, with the
level's context `X` and its matches before (`before`): `X` is within `P` and
binds the level's scope `T`, the level is scoped and distinct in `T`, and each
match before is bound by `P`. -/
structure LevelOK (G0 T : List Name) (X P before ms : List Match) : Prop where
  xsub : ∀ x ∈ names X, x ∈ names P
  scope : ∀ x ∈ T, x ∈ G0 ∨ x ∈ names X
  inScope : ScopedMatches T (before ++ ms)
  distinct : Distinct T (before ++ ms)
  bound : ∀ h ∈ before, h.unknown.name ∈ names P

/-- A solution of `P` restricts to the context and the matches of `P` that
any set of the matches before closed under needing declares. -/
def LevelRestricts (G : Graph) (env : Env) (G0 : List Name) (X P before : List Match) : Prop :=
  ∀ D, List.Sublist D before → NeedClosed D before → Restricts G env G0 (X ++ P.filter (declFilter D)) P

section Level
variable {G0 T : List Name} {X P before : List Match} {m : Match} {rest : List Match}

theorem LevelOK.no_later {ms : List Match} (hl : LevelOK G0 T X P before ms) :
    ∀ a h b, before = a ++ h :: b → ∀ h' ∈ b, h.needs h' = false := fun a y b he h' hh' => by
  subst he
  exact needs_later (b := b ++ ms) (by simpa using hl.inScope) (by simpa using hl.distinct) (List.mem_append_left _ hh')

theorem LevelOK.not_mem (hl : LevelOK G0 T X P before (m :: rest)) : m ∉ before := fun hm => by
  have hnd := hl.distinct.1
  rw [declared_append] at hnd
  obtain ⟨u, cs⟩ := m
  exact (List.nodup_append.mp hnd).2.2 u.name (mem_declared_of_names (List.mem_map_of_mem hm)) u.name
    (by rw [declared_mk]; exact List.mem_cons_self ..) rfl

/-- The unit is scoped in `T` and the matches of `P` it needs. -/
theorem LevelOK.unit_scoped (hl : LevelOK G0 T X P before (m :: rest)) :
    ScopedMatches (T ++ names (P.filter (declFilter (needed m before)))) [m] := by
  have hs := (scopedMatches_append.mp hl.inScope).2
  obtain ⟨u, cs⟩ := m
  refine scoped_restrictUsed (S2 := scopeAfter T before) ⟨hs.1, trivial⟩ fun x hx hxS => ?_
  rcases mem_scopeAfter.mp hxS with hb | hT
  · obtain ⟨h', hh', rfl, hn⟩ := refs_level hl.inScope hl.distinct (h := .mk u cs)
      (by simpa [usedInMatches] using hx) (.inl (mem_declared_of_names hb))
    obtain ⟨p, hp, hpn⟩ := List.mem_map.mp (hl.bound h' hh')
    refine List.mem_append_right _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, hpn⟩)
    simp only [declFilter, hpn]
    exact List.contains_iff_mem.mpr (mem_declared_of_names (List.mem_map_of_mem (needs_mem_needed _ hh' hn)))
  · exact List.mem_append_left _ hT

/-- At the unit's conditions, from the level's. -/
theorem LevelOK.unit (hl : LevelOK G0 T X P before (m :: rest)) :
    CutOK G0 (T ++ names (P.filter (declFilter (needed m before))) ++ names (level [m])) (Cut.unit X P before m)
      (P ++ level [m]) (negativesOf [m]) where
  sub p x hx := by
    change x ∈ names (X ++ P.filter _ ++ level [m]) at hx
    simp only [names_append, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact .inl (hl.xsub x hx)
    · exact .inl ((List.filter_sublist.map _).subset hx)
    · exact .inr hx
  negs N hN := scoped_negativesOf hl.unit_scoped hN
  scope x hx := by
    change x ∈ G0 ∨ x ∈ names (X ++ P.filter _ ++ level [m])
    simp only [names_append, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact (hl.scope x hx).imp id fun h => .inl (.inl h)
    · exact .inr (.inl (.inr hx))
    · exact .inr (.inr hx)

theorem LevelOK.unit_restricts {G : Graph} {env : Env} (hl : LevelOK G0 T X P before (m :: rest))
    (hr : LevelRestricts G env G0 X P before) (p : Name × List Match × Option (List Match) → Bool) :
    Restricts G env G0 ((Cut.unit X P before m).part p) (P ++ level [m]) :=
  Restricts.append_both (scopedMatches_mono _ _ _ (fun x hx => by
      rw [names_append, ← List.append_assoc]
      rcases List.mem_append.mp hx with hx | hx
      · exact (hl.scope x hx).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h))
          fun h => List.mem_append_left _ (List.mem_append_right _ h)
      · exact List.mem_append_right _ hx) (scoped_level hl.unit_scoped))
    (hr _ (needed_sublist m before) (needed_closed' m hl.no_later))

/-- What the walk of the unit's conditions hands on. -/
theorem LevelOK.out (hl : LevelOK G0 T X P before (m :: rest)) {Q1 : List Match}
    (ho : NOut (P ++ level [m]) (negativesOf [m]) Q1) :
    ∃ S', Q1 = P ++ S' ∧ ScopedMatches (T ++ names (P.filter (declFilter (needed m before)))) S' ∧
      (∀ x ∈ names (level [m]), x ∈ names S') ∧ ∀ x ∈ names S', x ∈ declaredMatches [m] := by
  obtain ⟨S', he, hs, hg, hb⟩ := ho P _ _ rfl (level_ne_nil m) (scoped_level hl.unit_scoped)
    fun N hN => scoped_negativesOf hl.unit_scoped hN
  exact ⟨S', he, hs, hg, fun x hx => mem_within (within_level [m])
    ((hb x hx).elim (List.mem_append_left _) (List.mem_append_right _))⟩

theorem LevelOK.next (hl : LevelOK G0 T X P before (m :: rest)) {Q1 : List Match}
    (ho : NOut (P ++ level [m]) (negativesOf [m]) Q1) : LevelOK G0 T X Q1 (before ++ [m]) rest := by
  obtain ⟨S', rfl, -, hg, -⟩ := hl.out ho
  refine ⟨fun x hx => ?_, hl.scope, by simpa using hl.inScope, by simpa using hl.distinct, fun h hh => ?_⟩
  · rw [names_append]; exact List.mem_append_left _ (hl.xsub x hx)
  · rw [names_append]
    rcases List.mem_append.mp hh with hh | hh
    · exact List.mem_append_left _ (hl.bound h hh)
    · obtain ⟨u, cs⟩ := m
      rw [List.mem_singleton.mp hh]
      exact List.mem_append_right _ (hg _ (mem_names_level u cs))

theorem LevelOK.sub_filter {ms : List Match} (hl : LevelOK G0 T X P before ms) (D : List Match) :
    ∀ x ∈ names (X ++ P.filter (declFilter D)), x ∈ names P := fun x hx => by
  rw [names_append] at hx
  exact (List.mem_append.mp hx).elim (hl.xsub x) fun hx => (List.filter_sublist.map _).subset hx

/-- **A set of the matches up to the unit, closed under needing, split at the
unit.** The partial after the unit, `P ++ S'`, filtered by it, is the partial
before it filtered by its part before the unit, `D1`; and, when the set holds
the unit, what the walk of the unit added, which is scoped in what `D1`'s part
of the partial and the context bind. -/
theorem LevelOK.split (hl : LevelOK G0 T X P before (m :: rest)) (hy : Hygiene G0 P [m :: rest]) {S' : List Match}
    (hs : ScopedMatches (T ++ names (P.filter (declFilter (needed m before)))) S')
    (hb : ∀ x ∈ names S', x ∈ declaredMatches [m]) {D' : List Match} (hD' : List.Sublist D' (before ++ [m]))
    (hcl : NeedClosed D' (before ++ [m])) :
    ∃ D1, List.Sublist D1 before ∧ NeedClosed D1 before ∧
      (((P ++ S').filter (declFilter D') = P.filter (declFilter D1) ∧
          ∀ x ∈ names S', x ∉ G0 ++ names (X ++ P.filter (declFilter D1))) ∨
        ((P ++ S').filter (declFilter D') = P.filter (declFilter D1) ++ S' ∧
          ScopedMatches (G0 ++ names (X ++ P.filter (declFilter D1))) S')) := by
  have hm := hl.not_mem
  have hnd : (names P ++ declaredMatches (m :: rest)).Nodup := by simpa using hy.nodup
  have hdm : ∀ x ∈ declaredMatches [m], x ∈ declaredMatches (m :: rest) := fun x hx =>
    mem_within (declared_cons m rest) (List.mem_append_left _ hx)
  have hBm : ∀ x ∈ declaredMatches before, x ∉ declaredMatches [m] := fun x hx hx' => by
    have := hl.distinct.1; rw [declared_append] at this
    exact (List.nodup_append.mp this).2.2 x hx x (hdm x hx') rfl
  have hPm : ∀ x ∈ names P, x ∉ declaredMatches [m] := fun x hx hx' =>
    (List.nodup_append.mp hnd).2.2 x hx x (hdm x hx') rfl
  obtain ⟨D1, D2, rfl, h1, h2⟩ := List.sublist_append_iff.mp hD'
  have hD1 : ∀ x ∈ declaredMatches D1, x ∈ declaredMatches before := fun x hx => by
    obtain ⟨h, hh, hx⟩ := mem_declared_iff.mp hx
    exact mem_declared_iff.mpr ⟨h, h1.subset hh, hx⟩
  have hcl1 : NeedClosed D1 before := fun y hy h hh hne hn =>
    (List.mem_append.mp (hcl y (List.mem_append_left _ hy) h (List.mem_append_left _ hh) hne hn)).resolve_right
      fun h2' => hm (by rw [← List.mem_singleton.mp (h2.subset h2')]; exact hh)
  have hf : ∀ D x, declFilter (D1 ++ D) x = (declFilter D1 x || declFilter D x) := fun D x => by
    simp [declFilter, declared_append]
  have hS1 : S'.filter (declFilter D1) = [] := List.filter_eq_nil_iff.mpr fun x hx h => by
    simp only [declFilter, List.contains_iff_mem] at h
    exact hBm _ (hD1 _ h) (hb _ (List.mem_map_of_mem hx))
  rcases D2 with _ | ⟨a, t⟩
  · refine ⟨D1, h1, hcl1, .inl ⟨by rw [List.append_nil, List.filter_append, hS1, List.append_nil],
      fun x hx hx' => ?_⟩⟩
    have hxm := hb x hx
    rcases List.mem_append.mp hx' with hg | hx'
    · exact hy.ordinary x (by simp [hdm x hxm]) hg
    · exact hPm x (hl.sub_filter D1 x hx') hxm
  · have ht : t = [] := List.eq_nil_of_length_eq_zero (by have := h2.length_le; simp only [List.length_cons, List.length_nil] at this; omega)
    subst ht
    have ha := List.mem_singleton.mp (h2.subset (List.mem_singleton_self a))
    subst ha
    have hP : P.filter (declFilter (D1 ++ [a])) = P.filter (declFilter D1) := List.filter_congr fun x hx => by
      rw [hf]
      have : declFilter [a] x = false := by
        simp only [declFilter]
        exact Bool.eq_false_iff.mpr fun h => hPm _ (List.mem_map_of_mem hx) (List.contains_iff_mem.mp h)
      simp [this]
    have hS : S'.filter (declFilter (D1 ++ [a])) = S' := List.filter_eq_self.mpr fun x hx => by
      rw [hf]; simp only [declFilter, Bool.or_eq_true, List.contains_iff_mem]
      exact .inr (hb _ (List.mem_map_of_mem hx))
    -- The unit needs only matches of `D1`.
    have hN : ∀ h ∈ needed a before, h ∈ D1 := needed_min a fun y hy h hh hn => by
      rcases List.mem_cons.mp hy with rfl | hy
      · have := hcl y (by simp) h (List.mem_append_left _ hh) (fun he => hm (he ▸ hh)) hn
        exact (List.mem_append.mp this).resolve_right fun he => hm (List.mem_singleton.mp he ▸ hh)
      · by_cases he : y = h
        · exact he ▸ hy
        · exact hcl1 y hy h hh he hn
    refine ⟨D1, h1, hcl1, .inr ⟨by rw [List.filter_append, hP, hS], scopedMatches_mono _ _ _ (fun x hx => ?_) hs⟩⟩
    rw [names_append, ← List.append_assoc]
    rcases List.mem_append.mp hx with hx | hx
    · exact (hl.scope x hx).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h))
        fun h => List.mem_append_left _ (List.mem_append_right _ h)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hp, hpf⟩ := List.mem_filter.mp hp
      refine List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hp, ?_⟩))
      simp only [declFilter, List.contains_iff_mem] at hpf ⊢
      obtain ⟨h, hh, hx⟩ := mem_declared_iff.mp hpf
      exact mem_declared_iff.mpr ⟨h, hN h hh, hx⟩

theorem LevelRestricts.next {G : Graph} {env : Env} (hl : LevelOK G0 T X P before (m :: rest))
    (hy : Hygiene G0 P [m :: rest]) (hr : LevelRestricts G env G0 X P before) {Q1 : List Match}
    (ho : NOut (P ++ level [m]) (negativesOf [m]) Q1) : LevelRestricts G env G0 X Q1 (before ++ [m]) := by
  obtain ⟨S', rfl, hs, -, hb⟩ := hl.out ho
  intro D' hD' hcl
  obtain ⟨D1, h1, hcl1, ⟨he, hf⟩ | ⟨he, hsc⟩⟩ := hl.split hy hs hb hD' hcl
  · rw [he]; exact (hr D1 h1 hcl1).extend hf
  · rw [he, ← List.append_assoc]; exact (hr D1 h1 hcl1).append_both hsc

/-- At the level of a restoration through `N'`, a negative condition of the
pending `N`, from the unit's cut. -/
theorem CutOK.restore_level {Tc : List Name} {c : Cut} {Q N N' : List Match} {rest' : List (List Match)}
    (ok : CutOK G0 Tc c Q (N :: rest')) (hy : Hygiene G0 Q (N :: rest')) (hN' : N' ∈ negativesOf N) :
    LevelOK G0 (Tc ++ names (level N)) (c.feed ++ level N) (Q ++ level N) [] N' := by
  have hr := hygiene_restore hy hN'
  have hnd : (names Q ++ names (level N) ++ declaredMatches N').Nodup := by simpa [names_append] using hr.nodup
  refine ⟨fun x hx => ?_, fun x hx => ?_, by simpa using scoped_negativesOf (ok.negs N (List.mem_cons_self ..)) hN',
    ⟨(List.nodup_append.mp hnd).2.1, fun x hx hT => ?_⟩, fun _ h => absurd h List.not_mem_nil⟩
  · rw [names_append] at hx ⊢
    exact List.mem_append.mpr ((List.mem_append.mp hx).imp (ok.sub _ x) id)
  · rw [names_append]
    rcases List.mem_append.mp hx with hx | hx
    · exact (ok.scope x hx).imp id fun hb => List.mem_append_left _ (c.base_sub_part _ x hb)
    · exact .inr (List.mem_append_right _ hx)
  · simp only [List.nil_append] at hx
    rcases List.mem_append.mp hT with hT | hT
    · rcases ok.scope x hT with hg | hb
      · exact hr.ordinary x (by simp [hx]) hg
      · exact (List.nodup_append.mp hnd).2.2 x (List.mem_append_left _ (ok.sub _ x (c.base_sub_part
          (fun s => (c.holders.headD ("", [])).2.contains s.1) x hb))) x hx rfl
    · exact (List.nodup_append.mp hnd).2.2 x (List.mem_append_right _ hT) x hx rfl

theorem NegInv.restore_level {G : Graph} {env : Env} {Tc : List Name} {c : Cut} {Q N N' : List Match}
    {rest' : List (List Match)} (h : NegInv G env G0 Tc c Q (N :: rest')) (hy : Hygiene G0 Q (N :: rest'))
    (hN' : N' ∈ negativesOf N) :
    LevelOK G0 (Tc ++ names (level N)) (c.feed ++ level N) (Q ++ level N) [] N' ∧
      LevelRestricts G env G0 (c.feed ++ level N) (Q ++ level N) [] := by
  refine ⟨h.ok.restore_level hy hN', fun D hD _ => ?_⟩
  rw [List.sublist_nil.mp hD, filter_declFilter_nil, List.append_nil]
  exact (h.res _).append_both (scopedMatches_mono _ _ _ (h.ok.scope_part _)
    (scoped_level (h.ok.negs N (List.mem_cons_self ..))))

end Level


/-! ## Every part of the cut is rooted -/

theorem rootedMatches_append {a b : List Match} : RootedMatches (a ++ b) ↔ RootedMatches a ∧ RootedMatches b := by
  induction a with
  | nil => simp [RootedMatches]
  | cons m a ih => obtain ⟨u, cs⟩ := m; simp only [List.cons_append, RootedMatches, ih, and_assoc]

theorem Hygiene.names_nodup {G0 : List Name} {Q : List Match} {negs : List (List Match)} (h : Hygiene G0 Q negs) :
    (names Q).Nodup := (List.nodup_append.mp h.nodup).1

/-- What the walk keeps of a unit's cut for its feeds to be rooted and bind
each label once: the feed so far is rooted, so are the pending conditions,
and every part of the cut is rooted and binds each label once. -/
structure CutGood (G0 : List Name) (c : Cut) (Q : List Match) (negs : List (List Match)) : Prop where
  root : Rooted G0 Q
  negs : ∀ N ∈ negs, RootedMatches N
  part : ∀ p, Rooted G0 (c.part p) ∧ (names (c.part p)).Nodup

section Good
variable {G0 Tc : List Name} {c : Cut} {Q N : List Match} {rest : List (List Match)}

/-- A part of the cut, followed by the pending condition's level, is rooted
and binds each label once, none of them a given. -/
theorem CutGood.emit (h : CutGood G0 c Q (N :: rest)) (ok : CutOK G0 Tc c Q (N :: rest)) (hy : Hygiene G0 Q (N :: rest))
    (p : Name × List Match × Option (List Match) → Bool) :
    Rooted G0 (c.part p ++ level N) ∧ (names (c.part p ++ level N)).Nodup ∧ ∀ x ∈ names (c.part p ++ level N), x ∉ G0 := by
  have hlev : ∀ x ∈ names (level N), x ∉ G0 ∧ x ∉ names Q := fun x hx =>
    fresh_of_hygiene hy (mem_within (within_level N) (List.mem_append_left _ hx))
  have hnd : (names (level N)).Nodup := nodup_within (fun x => by
    have := within_level N x; simp only [List.flatMap_cons, List.count_append] at *; omega) hy.nodup
  refine ⟨(h.part p).1.append (scopedMatches_mono _ _ _ (ok.scope_part p) (ok.negs N (List.mem_cons_self ..)))
    (h.negs N (List.mem_cons_self ..)), ?_, fun x hx => ?_⟩
  · rw [names_append]
    exact List.nodup_append.mpr ⟨(h.part p).2, hnd, fun a ha b hb hab => (hlev b hb).2 (hab ▸ ok.sub p a ha)⟩
  · rw [names_append] at hx
    exact (List.mem_append.mp hx).elim (fun hx => hy.ordinary x (List.mem_append_left _ (ok.sub p x hx)))
      fun hx => (hlev x hx).1

theorem CutGood.filter (h : CutGood G0 c Q (N :: rest)) :
    CutGood G0 (c.next N none) (addLast (.existential false (level N)) Q) rest where
  root := h.root.addLast
  negs N' hN' := h.negs N' (List.mem_cons_of_mem _ hN')
  part p := by
    rw [Cut.part_next]; split
    · exact ⟨(h.part p).1.addLast, by rw [Cut.state, names_addLast]; exact (h.part p).2⟩
    · exact h.part p

theorem CutGood.restore (h : CutGood G0 c Q (N :: rest)) (ok : CutOK G0 Tc c Q (N :: rest)) {R' : List Match}
    (hsc : ScopedMatches Tc R') (hr : Rooted G0 (Q ++ R')) (hnd : (names (Q ++ R')).Nodup) :
    CutGood G0 (c.next N (some ((Q ++ R').drop Q.length))) (Q ++ R') rest where
  root := hr
  negs N' hN' := h.negs N' (List.mem_cons_of_mem _ hN')
  part p := by
    rw [List.drop_left, Cut.part_next]; split
    · refine ⟨(h.part p).1.app (scopedMatches_mono _ _ _ (ok.scope_part p) hsc)
        fun m hm => hr.2 m (List.mem_append_right _ hm), ?_⟩
      rw [names_append] at hnd
      rw [Cut.state, names_append]
      exact List.nodup_append.mpr ⟨(h.part p).2, (List.nodup_append.mp hnd).2.1,
        fun a ha b hb => (List.nodup_append.mp hnd).2.2 a (ok.sub p a ha) b hb⟩
    · exact h.part p

end Good

/-- What the walk keeps at a level for its feeds to be rooted and bind each
label once: the partial is rooted, so is the level, and the context with the
matches of the partial that any set of the matches before closed under
needing declares is rooted and binds each label once. -/
structure LevelGood (G0 : List Name) (X P before ms : List Match) : Prop where
  root : Rooted G0 P
  rooted : RootedMatches ms
  part : ∀ D, List.Sublist D before → NeedClosed D before →
    Rooted G0 (X ++ P.filter (declFilter D)) ∧ (names (X ++ P.filter (declFilter D))).Nodup

section LevelGood
variable {G0 T : List Name} {X P before : List Match} {m : Match} {rest : List Match}

theorem LevelGood.unit (hg : LevelGood G0 X P before (m :: rest)) (hl : LevelOK G0 T X P before (m :: rest))
    (hy : Hygiene G0 P [m :: rest]) : CutGood G0 (Cut.unit X P before m) (P ++ level [m]) (negativesOf [m]) := by
  have hr1 := (rootedMatches_append (a := [m]) (b := rest)).mp hg.rooted |>.1
  have hsc1 : ScopedMatches (G0 ++ names P) [m] := by
    have := hy.inScope _ (List.mem_singleton_self _)
    obtain ⟨u, cs⟩ := m; exact ⟨this.1, trivial⟩
  have hu := (hygiene_unit hy).names_nodup
  rw [names_append] at hu
  refine ⟨hg.root.append hsc1 hr1, negativesOf_rooted hr1, fun _ => ?_⟩
  obtain ⟨hR, hn⟩ := hg.part _ (needed_sublist m before) (needed_closed' m hl.no_later)
  refine ⟨hR.append (scopedMatches_mono _ _ _ (fun x hx => ?_) hl.unit_scoped) hr1, ?_⟩
  · rw [names_append, ← List.append_assoc]
    rcases List.mem_append.mp hx with hx | hx
    · exact (hl.scope x hx).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h))
        fun h => List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ hx
  · show (names (X ++ P.filter _ ++ level [m])).Nodup
    rw [names_append]
    exact List.nodup_append.mpr ⟨hn, (List.nodup_append.mp hu).2.1,
      fun a ha b hb => (List.nodup_append.mp hu).2.2 a (hl.sub_filter _ a ha) b hb⟩

theorem LevelGood.next (hg : LevelGood G0 X P before (m :: rest)) (hl : LevelOK G0 T X P before (m :: rest))
    (hy : Hygiene G0 P [m :: rest]) {Q1 : List Match} (ho : NOut (P ++ level [m]) (negativesOf [m]) Q1)
    (hr : Rooted G0 Q1) (hnd : (names Q1).Nodup) : LevelGood G0 X Q1 (before ++ [m]) rest := by
  obtain ⟨S', rfl, hs, -, hb⟩ := hl.out ho
  refine ⟨hr, ((rootedMatches_append (a := [m]) (b := rest)).mp hg.rooted).2, fun D' hD' hcl => ?_⟩
  obtain ⟨D1, h1, hcl1, ⟨he, -⟩ | ⟨he, hsc⟩⟩ := hl.split hy hs hb hD' hcl
  · rw [he]; exact hg.part D1 h1 hcl1
  · rw [he, ← List.append_assoc]
    obtain ⟨hR, hn⟩ := hg.part D1 h1 hcl1
    refine ⟨hR.app hsc fun m hm => hr.2 m (List.mem_append_right _ hm), ?_⟩
    rw [names_append] at hnd ⊢
    exact List.nodup_append.mpr ⟨hn, (List.nodup_append.mp hnd).2.1,
      fun a ha b hb => (List.nodup_append.mp hnd).2.2 a (hl.sub_filter D1 a ha) b hb⟩

end LevelGood

theorem CutGood.restore_level {G0 Tc : List Name} {c : Cut} {Q N N' : List Match} {rest : List (List Match)}
    (h : CutGood G0 c Q (N :: rest)) (ok : CutOK G0 Tc c Q (N :: rest)) (hy : Hygiene G0 Q (N :: rest))
    (hN' : N' ∈ negativesOf N) : LevelGood G0 (c.feed ++ level N) (Q ++ level N) [] N' where
  root := h.root.append (hy.inScope N (List.mem_cons_self ..)) (h.negs N (List.mem_cons_self ..))
  rooted := negativesOf_rooted (h.negs N (List.mem_cons_self ..)) N' hN'
  part D hD _ := by
    rw [List.sublist_nil.mp hD, filter_declFilter_nil, List.append_nil]
    obtain ⟨hR, hn, -⟩ := h.emit ok hy _
    exact ⟨hR, hn⟩

end JinagaSpec
