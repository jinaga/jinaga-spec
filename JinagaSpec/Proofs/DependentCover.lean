import JinagaSpec.Proofs.Dependent

/-!
# The dependent cut covers the read

`dependentFeeds_cover`: a replica that holds every fact the dependent feeds
deliver reads what the replicator reads, under `feeds_cover`'s hypotheses.

The cover proof (`Proofs/Cover.lean`, `feedsBy_cover`) reads an excluding feed
only where the first condition that fails is checked: there it needs each
witness of the condition, at each tuple of the feed so far, to be a tuple of
the excluding feed (`CutCovers`). Cut at what the condition depends on, the
excluding feed keeps some of the feed's matches, in order, each with its path
conditions, and some of its existential conditions (`Sub`), and it names
nothing it does not bind but the givens: the matches before the unit that the
unit does not need are exactly those its conditions do not name. So every
tuple of the feed so far restricts to a tuple of the cut (`restrict`).
-/
namespace JinagaSpec

/-! ## A tuple of a feed restricts to a tuple of a feed it keeps -/

/-- `R` keeps some of `Q`'s matches, in order, each with its path conditions,
and some of its existential conditions. -/
def Sub (R Q : List Match) : Prop := (R.map Match.paths).Sublist (Q.map Match.paths) ∧ ∀ c ∈ ncs R, c ∈ ncs Q

theorem Sub.refl (Q : List Match) : Sub Q Q := ⟨.refl _, fun _ h => h⟩

theorem Sub.append {R Q R' Q' : List Match} (h : Sub R Q) (h' : Sub R' Q') : Sub (R ++ R') (Q ++ Q') :=
  ⟨by simpa using h.1.append h'.1, fun c hc => by
    rw [ncs_append, List.mem_append] at hc ⊢; exact hc.imp (h.2 c) (h'.2 c)⟩

theorem Sub.names {R Q : List Match} (h : Sub R Q) : (names R).Sublist (names Q) := by
  have := h.1.map (·.unknown.name)
  rwa [List.map_map, List.map_map, show (fun x : Match => x.unknown.name) ∘ Match.paths = (·.unknown.name) from
    funext fun m => by cases m; rfl] at this

/-- Each match is a fact of its type, at which each of its conditions holds. -/
def Sat (G : Graph) (σ : Env) (ms : List Match) : Prop :=
  ∀ m ∈ ms, (∃ f ∈ G, f.type = m.unknown.type ∧ σ m.unknown.name = some f.id) ∧
    ∀ c ∈ m.conditions, holds G σ m.unknown.name c = true

theorem sat_of_eval {G : Graph} : ∀ {ms : List Match} {S : List Name} {e σ : Env}, ScopedMatches S ms →
    (names ms).Nodup → (∀ x ∈ names ms, x ∉ S) → σ ∈ evalMatches G e ms → Sat G σ ms
  | [], _, _, _, _, _, _, _ => nofun
  | .mk u cs :: rest, S, e, σ, ⟨hcs, hrest⟩, hnd, hS, h => by
    obtain ⟨f, hf, ht, hc, hr⟩ := mem_evalMatches_cons.mp h
    simp only [names, List.map_cons, Match.unknown_mk, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hnd hS
    have hag : Agree (u.name :: S) (e.bind u.name f.id) σ := fun x hx => (evalMatches_frame hr x fun hm =>
      (List.mem_cons.1 hx).elim (fun e => hnd.1 (e ▸ hm)) (hS.2 x hm)).symm
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · simp only [Match.unknown_mk, Match.conditions]
      refine ⟨⟨f, hf, ht, by rw [← hag _ (.head _)]; simp [Env.bind]⟩, fun c hc' => ?_⟩
      rw [← holds_agree G c u.name S _ σ ((scopedConditions_iff cs).1 hcs c hc') hag]
      exact (allHold_eq_all cs ▸ hc : cs.all _ = true) |> List.all_eq_true.1 |> (· c hc')
    · exact sat_of_eval hrest hnd.2 (fun x hx => by
        simp only [List.mem_cons, not_or]; exact ⟨fun e => hnd.1 (e ▸ hx), hS.2 x hx⟩) hr m hm

theorem eval_of_sat {G : Graph} : ∀ {ms : List Match} {S : List Name} {e σ : Env}, ScopedMatches S ms →
    Sat G σ ms → Agree S e σ → ∃ ρ ∈ evalMatches G e ms, Agree (S ++ names ms) σ ρ
  | [], S, e, _, _, _, hag => ⟨e, by simp [evalMatches], fun x hx => (hag x (by simpa [names] using hx)).symm⟩
  | .mk u cs :: rest, S, e, σ, ⟨hcs, hrest⟩, hs, hag => by
    obtain ⟨⟨f, hf, ht, hσ⟩, hc⟩ := hs _ (.head _)
    simp only [Match.unknown_mk, Match.conditions] at hf ht hσ hc
    have hag' : Agree (u.name :: S) (e.bind u.name f.id) σ := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [Env.bind, hσ]
      · by_cases hxu : x = u.name
        · subst hxu; simp [Env.bind, hσ]
        · simp only [Env.bind, hxu, ite_false]; exact hag x hx
    obtain ⟨ρ, hρ, aρ⟩ := eval_of_sat hrest (fun m hm => hs m (.tail _ hm)) hag'
    refine ⟨ρ, mem_evalMatches_cons.mpr ⟨f, hf, ht, ?_, hρ⟩, fun x hx => aρ x ?_⟩
    · rw [allHold_agree G cs u.name S _ σ hcs hag', allHold_eq_all]
      exact List.all_eq_true.2 hc
    · simp only [names, List.map_cons, Match.unknown_mk, List.mem_append, List.mem_cons] at hx ⊢; grind

theorem Sat.sub {G : Graph} {σ : Env} {R Q : List Match} (hs : Sat G σ Q) (h : Sub R Q) : Sat G σ R := by
  intro m hm
  obtain ⟨m', hm', e⟩ := List.mem_map.1 (h.1.subset (List.mem_map_of_mem hm))
  obtain ⟨hf, hc⟩ := hs m' hm'
  obtain ⟨u', cs'⟩ := m'; obtain ⟨u, cs⟩ := m
  simp only [Match.paths, Match.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  refine ⟨hf, fun c hc' => ?_⟩
  cases hp : c.isPath
  · obtain ⟨m'', hm'', hc''⟩ := List.mem_flatMap.1 (h.2 c (List.mem_flatMap.2 ⟨_, hm, List.mem_filter.2 ⟨hc', by simp [hp]⟩⟩))
    cases c with
    | path => simp [Condition.isPath] at hp
    | existential => simpa [holds] using (hs m'' hm'').2 _ (List.mem_filter.1 hc'').1
  · exact hc c (List.mem_filter.1 (e ▸ List.mem_filter.2 ⟨hc', hp⟩ : c ∈ cs'.filter (·.isPath))).1

/-- **A tuple of a feed restricts to a tuple of a feed it keeps**, when both are
scoped and the feed binds each of its labels once, none a given. -/
theorem restrict {G : Graph} {env : Env} {G0 : List Name} {R Q : List Match} (h : Sub R Q)
    (hR : ScopedMatches G0 R) (hQ : ScopedMatches G0 Q) (hnd : (names Q).Nodup) (hord : ∀ x ∈ names Q, x ∉ G0)
    {τ : Env} (hτ : τ ∈ evalMatches G env Q) : ∃ ρ ∈ evalMatches G env R, Agree (G0 ++ names R) τ ρ :=
  eval_of_sat hR ((sat_of_eval hQ hnd hord hτ).sub h) fun x hx =>
    (evalMatches_frame hτ x fun hm => hord x hm hx).symm

/-- What the cover proof needs of a cut, syntactically: it keeps some of the
feed so far, it is scoped, and the condition is scoped after it. -/
structure CutOK (G0 : List Name) (E Q N : List Match) : Prop where
  sub : Sub E Q
  cut : ScopedMatches G0 E
  cond : ScopedMatches (G0 ++ names E) N

/-- **A cut that keeps what its condition names covers the condition.** -/
theorem CutOK.covers {G : Graph} {env : Env} {G0 : List Name} {E Q N : List Match} (h : CutOK G0 E Q N)
    (hQ : ScopedMatches G0 Q) (hnd : (names Q).Nodup) (hord : ∀ x ∈ names Q, x ∉ G0) : CutCovers G env E Q N :=
  fun τ hτ x hx => by
    obtain ⟨ρ, hρ, aρ⟩ := restrict h.sub h.cut hQ hnd hord hτ
    obtain ⟨x', hx', ax⟩ := evalMatches_agree G _ _ τ ρ (scoped_level h.cond) aρ x hx
    exact ⟨x', mem_evalMatches_append.2 ⟨ρ, hρ, hx'⟩, fun z hz => ax z (List.mem_append_right _ hz)⟩

/-! ## What the walk hands on is scoped and rooted -/

theorem scoped_addLast {S : List Name} {ns : List Match} :
    ∀ {Q : List Match}, ScopedMatches S Q → ScopedMatches (S ++ names Q) ns →
      ScopedMatches S (addLast (.existential false ns) Q)
  | [], h, _ => h
  | [.mk u cs], ⟨hcs, _⟩, hns => by
    refine ⟨(scopedConditions_iff _).2 fun c hc => ?_, trivial⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact (scopedConditions_iff _).1 hcs c hc
    · rw [List.mem_singleton.1 hc]
      exact scopedMatches_mono _ _ _ (fun x hx => by
        simp only [names, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (List.mem_cons_of_mem _) fun e => e ▸ List.mem_cons_self ..) hns
  | .mk u cs :: m' :: Q, ⟨hcs, hQ⟩, hns =>
    ⟨hcs, scoped_addLast (Q := m' :: Q) hQ (scopedMatches_mono _ _ _ (fun x hx => by
      simp only [names, List.map_cons, Match.unknown_mk, List.mem_append, List.mem_cons] at hx ⊢; grind) hns)⟩

/-- Scoped, and each match with a path condition. -/
def ScopedRooted (S : List Name) (Q : List Match) : Prop := ScopedMatches S Q ∧ ∀ m ∈ Q, HasPath m

theorem ScopedRooted.append {S : List Name} {Q F : List Match} (h : ScopedRooted S Q)
    (hF : ScopedRooted (S ++ names Q) F) : ScopedRooted S (Q ++ F) :=
  ⟨scopedMatches_append.2 ⟨h.1, scopedMatches_mono _ _ _ (fun x hx => by
    rw [mem_scopeAfter]; exact (List.mem_append.1 hx).symm) hF.1⟩,
    fun m hm => (List.mem_append.1 hm).elim (h.2 m) (hF.2 m)⟩

theorem scopedRooted_level {S : List Name} {ms : List Match} (hs : ScopedMatches S ms) (hr : RootedMatches ms) :
    ScopedRooted S (level ms) := by
  refine ⟨scoped_level hs, fun m hm => ?_⟩
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
  obtain ⟨c, hc, hp⟩ := (flatten_rooted ms hr).1 m0 hm0
  obtain ⟨u, cs⟩ := m0
  exact ⟨c, List.mem_filter.mpr ⟨hc, hp⟩, hp⟩

/-- A partial feed after conditions it walks, each scoped after it, is scoped
and rooted. -/
theorem walkQ_scopedRooted {S : List Name} : ∀ {Q : List Match} (hist : List (List Match × Option (List Match))),
    ScopedRooted S Q → (∀ p ∈ hist, ScopedMatches (S ++ names Q) (level p.1) ∧
      ∀ f, p.2 = some f → ScopedRooted (S ++ names Q) f) → ScopedRooted S (walkQ Q hist)
  | _, [], h, _ => h
  | Q, (ns, st) :: hist, h, hp => by
    have hQ' : ScopedRooted S (Cut.applyState Q (ns, st)) ∧ ∀ x ∈ names Q, x ∈ names (Cut.applyState Q (ns, st)) := by
      cases st with
      | none => exact ⟨⟨scoped_addLast h.1 (hp _ (.head _)).1, hasPath_addLast _ Q h.2⟩,
          fun x hx => by rwa [Cut.applyState, names_addLast]⟩
      | some f => exact ⟨h.append ((hp _ (.head _)).2 f rfl),
          fun x hx => by rw [Cut.applyState, names_append]; exact List.mem_append_left _ hx⟩
    exact walkQ_scopedRooted hist hQ'.1 fun p hp' => by
      have hmono : ∀ x ∈ S ++ names Q, x ∈ S ++ names (Cut.applyState Q (ns, st)) := fun x hx =>
        (List.mem_append.1 hx).elim (List.mem_append_left _) fun hx => List.mem_append_right _ (hQ'.2 x hx)
      exact ⟨scopedMatches_mono _ _ _ hmono (hp p (.tail _ hp')).1, fun f hf =>
        ⟨scopedMatches_mono _ _ _ hmono ((hp p (.tail _ hp')).2 f hf).1, ((hp p (.tail _ hp')).2 f hf).2⟩⟩

/-- Blocks each scoped and rooted where their unit is make a scoped and rooted
partial feed. -/
theorem blocks_scopedRooted {T : List Name} : ∀ (Bs : List (Match × List Match)),
    (∀ p ∈ Bs, ∀ T', ScopedMatches T' [p.1] → ScopedRooted T' p.2 ∧ p.1.unknown.name ∈ names p.2) →
    ScopedMatches T (Bs.map (·.1)) → ScopedRooted T (Bs.map (·.2)).flatten
  | [], _, _ => ⟨trivial, nofun⟩
  | (.mk u cs, B) :: Bs, hu, ⟨hcs, hrest⟩ => by
    obtain ⟨hB, hn⟩ := hu _ (.head _) T ⟨hcs, trivial⟩
    simp only [List.map_cons, List.flatten_cons]
    exact hB.append (blocks_scopedRooted Bs (fun p hp => hu p (.tail _ hp)) (scopedMatches_mono _ _ _ (fun x hx =>
      (List.mem_cons.1 hx).elim (fun e => List.mem_append_right _ (e ▸ hn)) (List.mem_append_left _)) hrest))

theorem rooted_unit {m : Match} {rest : List Match} (h : RootedMatches (m :: rest)) : RootedMatches [m] ∧ RootedMatches rest := by
  obtain ⟨u, cs⟩ := m
  simp only [RootedMatches] at h ⊢
  exact ⟨⟨h.1, h.2.1, trivial⟩, h.2.2⟩

theorem rooted_append : ∀ {a b : List Match}, RootedMatches (a ++ b) ↔ RootedMatches a ∧ RootedMatches b
  | [], _ => by simp [RootedMatches]
  | .mk u cs :: a, b => by simp only [List.cons_append, RootedMatches, rooted_append, and_assoc]

mutual
  /-- **What a level hands on is scoped and rooted where the level is.** -/
  theorem levelComp_scopedRooted : ∀ (ms B : List Match) (T : List Name), ScopedMatches T ms → RootedMatches ms →
      B ∈ levelComp ms → ScopedRooted T B
    | ms, B, T, hs, hr, hB => by
      obtain ⟨Bs, e, hu, rfl⟩ := (mem_levelComp _ B).1 hB
      refine blocks_scopedRooted Bs (fun p hp T' hT' => ?_) (e ▸ hs)
      have : sizeOf [p.1] ≤ sizeOf ms := sizeOf_unit_le (e ▸ List.mem_map_of_mem hp)
      have hm : p.1 ∈ ms := e ▸ List.mem_map_of_mem hp
      obtain ⟨pre, post, hpp⟩ := List.append_of_mem hm
      rw [hpp] at hr
      refine ⟨unitComp_scopedRooted p.1 p.2 T' hT' (rooted_unit (rooted_append.1 hr).2).1 (hu p hp),
        (unitComp_within _ _ (hu p hp)).2 _ ?_⟩
      obtain ⟨u, cs⟩ := p.1; exact mem_names_level u cs
  termination_by ms => (sizeOf ms, 1)
  decreasing_by exact Prod.Lex.right' _ this (by omega)

  theorem unitComp_scopedRooted : ∀ (m : Match) (B : List Match) (T : List Name), ScopedMatches T [m] →
      RootedMatches [m] → B ∈ unitComp m → ScopedRooted T B
    | m, B, T, hs, hr, hB => by
      obtain ⟨hist, e, hw, rfl⟩ := (mem_negComp _ _ _).1 hB
      refine walkQ_scopedRooted hist (scopedRooted_level hs hr) fun p hp => ?_
      have hn : p.1 ∈ negativesOf [m] := e ▸ List.mem_map_of_mem hp
      have hsn := scoped_negativesOf hs hn
      have hrn := negativesOf_rooted hr p.1 hn
      refine ⟨scoped_level hsn, fun f hf => ?_⟩
      rcases hw p hp with h | ⟨n, hn', B', hB', h⟩
      · rw [h] at hf; cases hf
      · rw [h] at hf; cases hf
        have : sizeOf n < sizeOf [m] := Nat.lt_trans (sizeOf_negativesOf _ hn') (sizeOf_negativesOf _ hn)
        exact (scopedRooted_level hsn hrn).append (levelComp_scopedRooted n B' _ (scoped_negativesOf hsn hn')
          (negativesOf_rooted hrn n hn') hB')
  termination_by m => (sizeOf [m], 0)
  decreasing_by exact Prod.Lex.left _ _ this
end

end JinagaSpec
