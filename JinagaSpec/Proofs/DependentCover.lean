import JinagaSpec.Proofs.Dependent
import JinagaSpec.Proofs.Children
import JinagaSpec.Proofs.Forks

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
      refine ⟨unitComp_scopedRooted p.1 p.2 T' hT' (rooted_unit (rootedMatches_append.1 hr).2).1 (hu p hp),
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

/-! ## A cut keeps what its unit names -/

mutual
  /-- A label a list of matches uses, that it does not declare, it names freely. -/
  theorem used_free {x : Name} : ∀ {ms : List Match} {I : List Name}, x ∈ usedInMatches ms →
      x ∉ declaredMatches ms → x ∉ I → x ∈ freeInMatches I ms
    | [], _, h, _, _ => by simp [usedInMatches] at h
    | .mk u cs :: rest, I, h, hd, hI => by
      simp only [usedInMatches, declaredMatches, freeInMatches, List.mem_append, List.mem_cons, not_or] at h hd ⊢
      exact h.imp (fun h => used_freeC h hd.2.1 hI) fun h => used_free h hd.2.2 hI

  theorem used_freeC {x : Name} : ∀ {cs : List Condition} {I : List Name}, x ∈ usedInConditions cs →
      x ∉ declaredConditions cs → x ∉ I → x ∈ freeInConditions I cs
    | [], _, h, _, _ => by simp [usedInConditions] at h
    | .path pc :: cs, I, h, hd, hI => by
      simp only [usedInConditions, usedInCondition, declaredConditions, freeInConditions, List.mem_append,
        List.mem_singleton] at h hd ⊢
      rcases h with rfl | h
      · exact .inl (by simp [hI])
      · exact .inr (used_freeC h hd hI)
    | .existential e ns :: cs, I, h, hd, hI => by
      simp only [usedInConditions, usedInCondition, declaredConditions, freeInConditions, List.mem_append,
        not_or] at h hd ⊢
      exact h.imp (fun h => used_free h hd.1 fun hx => (List.mem_append.1 hx).elim hI
        fun hx => hd.1 ((names_sublist ns).subset hx)) fun h => used_freeC h hd.2 hI
end

/-- A match that uses a label it does not declare needs the match of that label. -/
theorem needs_of_used {w v : Match} (h : v.unknown.name ∈ usedInMatches [w])
    (hd : v.unknown.name ∉ declaredMatches [w]) : w.needs v = true := by
  obtain ⟨u, cs⟩ := w
  simp only [usedInMatches, declaredMatches, List.append_nil, List.mem_cons, not_or] at h hd
  simp only [Match.needs, Match.conditions, List.any_eq_true, List.contains_iff_mem]
  induction cs with
  | nil => simp [usedInConditions] at h
  | cons c cs ih =>
    simp only [usedInConditions, List.mem_append] at h
    rcases h with h | h
    · refine ⟨c, .head _, ?_⟩
      cases c with
      | path pc => simpa [usedInCondition, Condition.freeLabels] using h
      | existential e ns =>
        simp only [declaredConditions, List.mem_append, not_or] at hd
        exact used_free h hd.2.1 fun hx => hd.2.1 ((names_sublist ns).subset hx)
    · cases c with
      | path pc =>
        obtain ⟨c', hc', h'⟩ := ih h (by simpa [declaredConditions] using hd)
        exact ⟨c', .tail _ hc', h'⟩
      | existential e ns =>
        simp only [declaredConditions, List.mem_append, not_or] at hd
        obtain ⟨c', hc', h'⟩ := ih h ⟨hd.1, hd.2.2⟩
        exact ⟨c', .tail _ hc', h'⟩

/-- **The kept blocks are scoped where the context is.** Walking units each
handing on a block, scoped wherever its unit is (`hb`), the blocks of those
kept are scoped after the context, provided no kept unit uses a label of a
unit dropped, or one `D` holds of what the scope `A` has that `T` lacks. -/
theorem kept_scoped (Kp : Match → Bool) : ∀ (Ps : List (Match × List Match)) (A T D : List Name),
    ScopedMatches A (Ps.map (·.1)) → (∀ x ∈ A, x ∈ T ∨ x ∈ D) →
    (∀ p ∈ Ps, ∀ T', ScopedMatches T' [p.1] → ScopedMatches T' p.2 ∧ p.1.unknown.name ∈ names p.2) →
    (∀ p ∈ Ps, Kp p.1 = true → ∀ x ∈ usedInMatches [p.1], x ∉ D ∧ ∀ q ∈ Ps, Kp q.1 = false → x ≠ q.1.unknown.name) →
    ScopedMatches T ((Ps.filter (Kp ·.1)).map (·.2)).flatten ∧
      ∀ x ∈ scopeAfter A (Ps.map (·.1)), x ∈ T ++ names ((Ps.filter (Kp ·.1)).map (·.2)).flatten ∨ x ∈ D ∨
        ∃ q ∈ Ps, Kp q.1 = false ∧ x = q.1.unknown.name
  | [], A, T, D, _, hA, _, _ => ⟨trivial, fun x hx => by
      rcases hA x (by simpa [scopeAfter] using hx) with h | h
      · exact .inl (by simp [h])
      · exact .inr (.inl h)⟩
  | (.mk u cs, B) :: Ps, A, T, D, ⟨hcs, hrest⟩, hA, hb, hk => by
    have hb' := fun p hp => hb p (.tail _ hp)
    by_cases hw : Kp (.mk u cs) = true
    · have hsT : ScopedMatches T [.mk u cs] := scopedMatches_shrink [.mk u cs] A T ⟨hcs, trivial⟩ fun x hx hxA =>
        (hA x hxA).resolve_right fun hD => (hk _ (.head _) hw x hx).1 hD
      obtain ⟨hB, hn⟩ := hb _ (.head _) T hsT
      obtain ⟨h1, h2⟩ := kept_scoped Kp Ps (u.name :: A) (T ++ names B) D hrest
        (fun x hx => (List.mem_cons.1 hx).elim (fun e => .inl (List.mem_append_right _ (e ▸ hn)))
          fun hx => (hA x hx).imp_left (List.mem_append_left _)) hb'
        fun p hp hkp x hx => ⟨(hk p (.tail _ hp) hkp x hx).1, fun q hq => (hk p (.tail _ hp) hkp x hx).2 q (.tail _ hq)⟩
      simp only [List.filter_cons, hw, ite_true, List.map_cons, List.flatten_cons]
      refine ⟨scopedMatches_append.2 ⟨hB, scopedMatches_mono _ _ _ (fun x hx => by
        rw [mem_scopeAfter]; exact (List.mem_append.1 hx).symm) h1⟩, fun x hx => ?_⟩
      rcases h2 x (by simpa [scopeAfter] using hx) with h | h | ⟨q, hq, h⟩
      · exact .inl (by simpa [names_append, List.append_assoc] using h)
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨q, .tail _ hq, h⟩)
    · have hw' : Kp (.mk u cs) = false := by simpa using hw
      obtain ⟨h1, h2⟩ := kept_scoped Kp Ps (u.name :: A) T (u.name :: D) hrest
        (fun x hx => (List.mem_cons.1 hx).elim (fun e => .inr (e ▸ List.mem_cons_self ..))
          fun hx => (hA x hx).imp_right (List.mem_cons_of_mem _)) hb'
        fun p hp hkp x hx => ⟨fun hD => (List.mem_cons.1 hD).elim
          (fun e => (hk p (.tail _ hp) hkp x hx).2 _ (.head _) hw' e)
          (hk p (.tail _ hp) hkp x hx).1, fun q hq => (hk p (.tail _ hp) hkp x hx).2 q (.tail _ hq)⟩
      simp only [List.filter_cons, hw']
      refine ⟨h1, fun x hx => ?_⟩
      rcases h2 x (by simpa [scopeAfter] using hx) with h | h | ⟨q, hq, h⟩
      · exact .inl h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (.inr ⟨_, .head _, hw', rfl⟩)
        · exact .inr (.inl h)
      · exact .inr (.inr ⟨q, .tail _ hq, h⟩)

/-! ## The cut of a unit -/

theorem sublist_flatMap {α β : Type} (f : α → List β) {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (l₁.flatMap f).Sublist (l₂.flatMap f) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => rw [List.flatMap_cons]; exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => rw [List.flatMap_cons, List.flatMap_cons]; exact ih.append_left _

theorem Sub.of_sublist {R Q : List Match} (h : R.Sublist Q) : Sub R Q :=
  ⟨h.map _, fun _ hc => (sublist_flatMap _ h).subset hc⟩

theorem names_walkQ (Q : List Match) (S : List (List Match × Option (List Match))) :
    names (walkQ Q S) = names Q ++ names (S.flatMap fragOf) := by
  rw [← names_paths, paths_walkQ, names_append, names_paths, names_paths]

/-- Walking some of the conditions from a feed it keeps keeps a sub-feed. -/
theorem Sub.walkQ {R Q : List Match} (h : Sub R Q) (hR : R ≠ []) (hQ : Q ≠ [])
    {S S' : List (List Match × Option (List Match))} (hS : S'.Sublist S) : Sub (walkQ R S') (walkQ Q S) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [paths_walkQ, paths_walkQ]; exact h.1.append ((sublist_flatMap _ hS).map _)
  · rw [mem_ncs_walkQ _ hR] at hc; rw [mem_ncs_walkQ _ hQ]
    exact hc.imp (h.2 c) fun hc => (sublist_flatMap _ hS).subset hc

theorem rooted_of_mem {L : List Match} {m : Match} (h : RootedMatches L) (hm : m ∈ L) : RootedMatches [m] := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  exact (rooted_unit (rootedMatches_append.1 h).2).1

theorem scoped_head {S : List Name} {m : Match} {post : List Match} (h : ScopedMatches S (m :: post)) :
    ScopedMatches S [m] := (scopedMatches_append (ms1 := [m]) (ms2 := post)).1 h |>.1

/-- A walk of conditions scoped and rooted after a scoped and rooted feed is
scoped and rooted. -/
theorem walk_scoped {S : List Name} {Q : List Match} {hist : List (List Match × Option (List Match))}
    (hQ : ScopedRooted S Q) (hw : Walked hist)
    (hn : ∀ p ∈ hist, ScopedMatches (S ++ names Q) p.1 ∧ RootedMatches p.1) : ScopedRooted S (walkQ Q hist) :=
  walkQ_scopedRooted hist hQ fun p hp => ⟨scoped_level (hn p hp).1, fun f hf => by
    rcases hw p hp with h | ⟨n, hn', B, hB, h⟩
    · rw [h] at hf; cases hf
    · rw [h] at hf; cases hf
      exact (scopedRooted_level (hn p hp).1 (hn p hp).2).append (levelComp_scopedRooted n B _
        (scoped_negativesOf (hn p hp).1 hn') (negativesOf_rooted (hn p hp).2 n hn') hB)⟩

theorem block_ok {u : Match} {B : List Match} (hB : B ∈ unitComp u) (hr : RootedMatches [u]) (T : List Name)
    (h : ScopedMatches T [u]) : ScopedRooted T B ∧ u.unknown.name ∈ names B :=
  ⟨unitComp_scopedRooted u B T h hr hB, (unitComp_within u B hB).2 _ (by obtain ⟨u, cs⟩ := u; exact mem_names_level u cs)⟩

/-- Where the walk of a level stands, for the dependent cut: the partial feed
is a feed `P0` the level starts from, then the blocks its units before handed
on; the context keeps some of `P0`; both are scoped and rooted, and so is the
level, after the context. -/
structure LevelCtx (G0 : List Name) (X P before ms : List Match) : Prop where
  blocks : ∃ (P0 : List Match) (Bs : List (Match × List Match)), P = P0 ++ (Bs.map (·.2)).flatten ∧ before = Bs.map (·.1) ∧ (∀ p ∈ Bs, p.2 ∈ unitComp p.1) ∧
    Sub X P0 ∧ Hygiene G0 P0 [before ++ ms] ∧ ScopedRooted G0 P0
  ctx : ScopedRooted G0 X
  inScope : ScopedMatches (G0 ++ names X) (before ++ ms)
  rooted : RootedMatches (before ++ ms)

theorem LevelCtx.feed {G0 : List Name} {X P before ms : List Match} (h : LevelCtx G0 X P before ms) :
    ScopedRooted G0 P := by
  obtain ⟨P0, Bs, rfl, rfl, hu, hX, -, hP0⟩ := h.blocks
  exact hP0.append (blocks_scopedRooted Bs (fun p hp => block_ok (hu p hp)
    (rooted_of_mem h.rooted (List.mem_append_left _ (List.mem_map_of_mem hp))))
    (scopedMatches_mono _ _ _ (fun x hx => (List.mem_append.1 hx).elim (List.mem_append_left _)
      fun hx => List.mem_append_right _ (hX.names.subset hx)) (scopedMatches_append.1 h.inScope).1))

theorem LevelCtx.step {G0 : List Name} {X P before : List Match} {m : Match} {post B : List Match}
    (h : LevelCtx G0 X P before (m :: post)) (hB : B ∈ unitComp m) : LevelCtx G0 X (P ++ B) (before ++ [m]) post := by
  obtain ⟨P0, Bs, rfl, rfl, hu, hX, hy, hP0⟩ := h.blocks
  have e : Bs.map (·.1) ++ [m] ++ post = Bs.map (·.1) ++ m :: post := by simp
  refine ⟨⟨P0, Bs ++ [(m, B)], by simp, by simp, fun p hp => ?_, hX, by rwa [e], hP0⟩, h.ctx, by rw [e]; exact h.inScope,
    by rw [e]; exact h.rooted⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact hu p hp
  · rw [List.mem_singleton.1 hp]; exact hB

theorem hygiene_prefix {G0 : List Name} {P ms L : List Match} (h : Hygiene G0 P [ms ++ L]) : Hygiene G0 P [ms] :=
  h.within (fun x => by simp [declared_append, List.count_append]) fun n hn => by
    rw [List.mem_singleton.1 hn]; exact (scopedMatches_append.1 (h.inScope _ (.head _))).1

theorem LevelCtx.next {G0 : List Name} {X P before ms L : List Match} (h : LevelCtx G0 X P before [])
    (hy : Hygiene G0 P [ms ++ L]) (hr : RootedMatches ms) : LevelCtx G0 P P [] ms :=
  ⟨⟨P, [], by simp, rfl, nofun, Sub.refl P, hygiene_prefix hy, h.feed⟩, h.feed,
    (hygiene_prefix hy).inScope _ (.head _), hr⟩

/-- Where the walk of a specification's matches starts. -/
theorem LevelCtx.top {G0 : List Name} {ms L : List Match} (hy : Hygiene G0 [] [ms ++ L]) (hr : RootedMatches (ms ++ L)) :
    LevelCtx G0 [] [] [] ms :=
  ⟨⟨[], [], rfl, rfl, nofun, Sub.refl _, hygiene_prefix hy, ⟨trivial, nofun⟩⟩, ⟨trivial, nofun⟩,
    (hygiene_prefix hy).inScope _ (.head _), (rootedMatches_append.1 hr).1⟩

theorem LevelCtx.steps {G0 : List Name} {X : List Match} {rest : List Match} :
    ∀ {P before : List Match} (Bs : List (Match × List Match)), LevelCtx G0 X P before (Bs.map (·.1) ++ rest) →
      (∀ p ∈ Bs, p.2 ∈ unitComp p.1) → LevelCtx G0 X (P ++ (Bs.map (·.2)).flatten) (before ++ Bs.map (·.1)) rest
  | _, _, [], h, _ => by simpa using h
  | _, _, (u, B) :: Bs, h, hu => by
    simpa [List.append_assoc] using LevelCtx.steps Bs (h.step (hu _ (.head _))) fun p hp => hu p (.tail _ hp)

/-- **The cut of a unit's condition keeps what the condition names**: it keeps
some of the feed so far, it is scoped and rooted, and the condition is scoped
after it. -/
theorem LevelCtx.unit {G0 : List Name} {X P before : List Match} {m : Match} {post : List Match}
    (h : LevelCtx G0 X P before (m :: post)) {hist : List (List Match × Option (List Match))} {N : List Match}
    {post' : List (List Match)} (en : negativesOf [m] = hist.map (·.1) ++ N :: post') (hw : Walked hist) :
    CutOK G0 (walkCut (Cut.unit X P before m) hist).feed (walkQ (P ++ level [m]) hist) N ∧
      ScopedRooted G0 (walkCut (Cut.unit X P before m) hist).feed ∧ ScopedRooted G0 (walkQ (P ++ level [m]) hist) ∧
      Hygiene G0 (walkQ (P ++ level [m]) hist) (N :: post') ∧ RootedMatches N := by
  have hP := h.feed
  obtain ⟨P0, Bs, rfl, rfl, hu, hX, hy, hP0⟩ := h.blocks
  have hrm : RootedMatches [m] := rooted_of_mem h.rooted (List.mem_append_right _ (.head _))
  have hyB := hygiene_units P0 Bs hu hy
  have hyU := hygiene_unit hyB
  have hNin : ∀ p ∈ hist, p.1 ∈ negativesOf [m] := fun p hp => en ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
  have hN : N ∈ negativesOf [m] := en ▸ List.mem_append_right _ (.head _)
  have hQ : ScopedRooted G0 (walkQ (P0 ++ (Bs.map (·.2)).flatten ++ level [m]) hist) :=
    walk_scoped (hP.append (scopedRooted_level (scoped_head (hyB.inScope _ (.head _))) hrm)) hw
      fun p hp => ⟨hyU.inScope _ (hNin p hp), negativesOf_rooted hrm _ (hNin p hp)⟩
  have hyQ : Hygiene G0 (walkQ (P0 ++ (Bs.map (·.2)).flatten ++ level [m]) hist) (N :: post') :=
    hygiene_hist _ hist hw (en ▸ hyU)
  refine ?_
  -- the conditions walked before `N`, paired with the entries of the unit's conditions
  have en' := en
  rw [negativesOf_eq, List.map_eq_append_iff] at en'
  obtain ⟨T1, T2', ht, eT1, eT2⟩ := en'
  obtain ⟨t, T2, rfl, eN, -⟩ := List.map_eq_cons_iff.1 eT2
  obtain ⟨hs1, h1, rfl⟩ := pair_up T1 hist eT1
  rw [unit_feed ht hs1 h1]
  -- what the unit needs
  have hdist := distinct_of_hyg hy
  have hnf := noForward_of_distinct (hy.inScope _ (.head _)) hdist
  have hdn := hdist.1
  rw [declared_append] at hdn
  have hpre := (List.nodup_append.1 hdn).1
  have hneed := fun z => mem_needed (m := m) (post := post) (Bs.map (·.1)) [] (by simpa using hnf) z
  have hclose : ∀ w, (w = m ∨ w ∈ needed m (Bs.map (·.1))) → ∀ q ∈ Bs.map (·.1), q ∉ needed m (Bs.map (·.1)) →
      q.unknown.name ∉ usedInMatches [w] := by
    intro w hw q hq hqn hused
    have hqd : q.unknown.name ∉ declaredMatches [w] := fun hd => by
      rcases hw with rfl | hw
      · exact (List.nodup_append.1 hdn).2.2 _ (mem_declared.2 ⟨q, hq, name_declared q⟩) _
          (by rw [show w :: post = [w] ++ post from rfl, declared_append]; exact List.mem_append_left _ hd) rfl
      · exact hqn ((eq_of_nodup_flatMap (declared_flatMap _ ▸ hpre) hq (needed_sub hw) (name_declared q) hd) ▸ hw)
    have hn := needs_of_used hused hqd
    refine hqn ((hneed q).2 ⟨hq, ?_⟩)
    rcases hw with rfl | hw
    · exact .base hn
    · exact .step ((hneed w).1 hw).2 (by simp [needed_sub hw]) hn
  have hkeep : ∀ q ∈ Bs.map (·.1), (declaredMatches (needed m (Bs.map (·.1)))).contains q.unknown.name = false →
      q ∉ needed m (Bs.map (·.1)) := fun q hq hk hn => by rw [(keep_iff hpre hq).2 hn] at hk; cases hk
  -- the blocks the unit needs are scoped after the context, and the unit after them
  obtain ⟨hK, hK2⟩ := kept_scoped (fun u => (declaredMatches (needed m (Bs.map (·.1)))).contains u.unknown.name) Bs
    (G0 ++ names X) (G0 ++ names X) [] (scopedMatches_append.1 h.inScope).1 (fun x hx => .inl hx)
    (fun p hp T hT => ⟨(block_ok (hu p hp) (rooted_of_mem h.rooted (List.mem_append_left _ (List.mem_map_of_mem hp))) T hT).1.1,
      (block_ok (hu p hp) (rooted_of_mem h.rooted (List.mem_append_left _ (List.mem_map_of_mem hp))) T hT).2⟩)
    fun p hp hkp x hx => ⟨List.not_mem_nil, fun q hq hkq e => hclose p.1 (.inr ((keep_iff hpre (List.mem_map_of_mem hp)).1 hkp))
      q.1 (List.mem_map_of_mem hq) (hkeep _ (List.mem_map_of_mem hq) hkq) (e ▸ hx)⟩
  rw [← keep_eq hy hu] at hK hK2
  have hm : ScopedMatches (G0 ++ names X ++ names ((P0 ++ (Bs.map (·.2)).flatten).filter
      fun x => (declaredMatches (needed m (Bs.map (·.1)))).contains x.unknown.name)) [m] :=
    scopedMatches_shrink [m] _ _ (scoped_head (scopedMatches_append.1 h.inScope).2) fun x hx hxA =>
      (hK2 x hxA).resolve_right fun h' => h'.elim (fun h => absurd h List.not_mem_nil) fun ⟨q, hq, hkq, e⟩ =>
        hclose m (.inl rfl) q.1 (List.mem_map_of_mem hq) (hkeep _ (List.mem_map_of_mem hq) hkq) (e ▸ hx)
  -- the cut's base: the context, those blocks, the unit
  show CutOK G0 (walkQ (X ++ _ ++ level [m]) _) _ _ ∧ ScopedRooted G0 (walkQ (X ++ _ ++ level [m]) _) ∧ _
  have hK' : ∀ x ∈ (P0 ++ (Bs.map (·.2)).flatten).filter
      (fun x => (declaredMatches (needed m (Bs.map (·.1)))).contains x.unknown.name), HasPath x :=
    fun x hx => hP.2 x (List.mem_filter.1 hx).1
  generalize hKd : (P0 ++ (Bs.map (·.2)).flatten).filter
    (fun x => (declaredMatches (needed m (Bs.map (·.1)))).contains x.unknown.name) = K at hK hK' hm ⊢
  have hassoc : ∀ x ∈ G0 ++ names X ++ names K, x ∈ G0 ++ names (X ++ K) := fun x hx => by
    simpa only [names_append, List.append_assoc] using hx
  have hB : ScopedRooted G0 (X ++ K ++ level [m]) :=
    (h.ctx.append ⟨hK, hK'⟩).append ⟨scopedMatches_mono _ _ _ hassoc (scopedRooted_level hm hrm).1,
      (scopedRooted_level hm hrm).2⟩
  have hNb : ∀ n ∈ negativesOf [m], ScopedMatches (G0 ++ names (X ++ K ++ level [m])) n := fun n hn =>
    scopedMatches_mono _ _ _ (fun x hx => by simpa only [names_append, List.append_assoc] using hx)
      (scoped_negativesOf hm hn)
  have hsubF := (List.filter_sublist (p := fun q => t.fst.snd.contains q.fst.fst.fst) (l := hs1)).map
    fun q => (q.fst.snd, q.snd)
  have hE := walk_scoped hB (fun p hp => hw p (hsubF.subset hp)) fun p hp =>
    ⟨hNb _ (hNin p (hsubF.subset hp)), negativesOf_rooted hrm _ (hNin p (hsubF.subset hp))⟩
  refine ⟨⟨Sub.walkQ ((hX.append (Sub.of_sublist ?_)).append (Sub.refl _)) (by simp [level_ne_nil])
    (by simp [level_ne_nil]) hsubF, hE.1, scopedMatches_mono _ _ _ (fun x hx => ?_) (hNb N hN)⟩,
    hE, hQ, hyQ, negativesOf_rooted hrm _ hN⟩
  · rw [← hKd, keep_eq hy hu]; exact sublist_flatMap (fun p : Match × List Match => p.2) List.filter_sublist
  · rw [names_walkQ]
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_append_left _ hx)

/-- A restoration through a condition of a unit's cut starts where the level
context holds. -/
theorem LevelCtx.restore {G0 : List Name} {E Q N : List Match} {post' : List (List Match)}
    (h : CutOK G0 E Q N) (hE : ScopedRooted G0 E) (hQ : ScopedRooted G0 Q) (hy : Hygiene G0 Q (N :: post'))
    (hr : RootedMatches N) {N' : List Match} (hN' : N' ∈ negativesOf N) :
    LevelCtx G0 (E ++ level N) (Q ++ level N) [] N' :=
  ⟨⟨Q ++ level N, [], by simp, rfl, nofun, h.sub.append (Sub.refl _), by simpa using hygiene_restore hy hN',
      hQ.append (scopedRooted_level (hy.inScope _ (.head _)) hr)⟩,
    hE.append (scopedRooted_level h.cond hr),
    by simpa [names_append, List.append_assoc] using scoped_negativesOf h.cond hN',
    by simpa using negativesOf_rooted hr N' hN'⟩

/-- **Cut at what each condition depends on, each excluding feed covers its
condition**, wherever the walk enters a level. -/
theorem cutInv_dep (G0 : List Name) (G : Graph) (env : Env) : CutInv true G0 G env (LevelCtx G0) where
  step := LevelCtx.step
  next := LevelCtx.next
  unit h hist N post' en hw := by
    obtain ⟨hok, hE, hQ, hy, hr⟩ := h.unit en hw
    exact ⟨hok.covers hQ.1 (List.nodup_append.1 hy.nodup).1 fun x hx => hy.ordinary x (List.mem_append_left _ hx),
      fun N' hN' => LevelCtx.restore hok hE hQ hy hr hN'⟩

/-! ## Every dependent feed is rooted and binds its labels once -/

theorem rootedOnce_of {G0 : List Name} {F : List Match} {negs : List (List Match)} (hF : ScopedRooted G0 F)
    (hy : Hygiene G0 F negs) : RootedOnce G0 F :=
  ⟨⟨scoped_paths hF.1, hF.2⟩, (List.nodup_append.1 hy.nodup).1, fun x hx => hy.ordinary x (List.mem_append_left _ hx)⟩

/-- An excluding feed cut where the condition is covered is rooted and binds
its labels once. -/
theorem CutOK.rootedOnce {G0 : List Name} {E Q N : List Match} {post' : List (List Match)} (h : CutOK G0 E Q N)
    (hE : ScopedRooted G0 E) (hy : Hygiene G0 Q (N :: post')) (hr : RootedMatches N) : RootedOnce G0 (E ++ level N) := by
  have hyN : Hygiene G0 (Q ++ level N) [] := hy.within (fun x => by
    have := within_level N x
    simp only [names_append, List.count_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at this ⊢
    omega) nofun
  have hsub : (names (E ++ level N)).Sublist (names (Q ++ level N)) := by
    rw [names_append, names_append]; exact h.sub.names.append (.refl _)
  have hF := hE.append (scopedRooted_level h.cond hr)
  exact ⟨⟨scoped_paths hF.1, hF.2⟩, hsub.nodup (by simpa using hyN.nodup),
    fun x hx => hyN.ordinary x (by simpa using hsub.subset hx)⟩

/-- The excluding feeds of a level, cut at what each condition depends on. -/
theorem excluding_rootedOnce {G0 : List Name} : ∀ (X P ms : List Match), LevelCtx G0 X P [] ms →
    ∀ F ∈ levelFeeds true (fun _ => []) X P [] ms, RootedOnce G0 F
  | X, P, ms, h, F, hF => by
    obtain ⟨Bs, m, post, e, hu, hF⟩ := (mem_levelFeeds_dep _ _ _ _ _).1 hF
    rw [e] at h
    have hm := LevelCtx.steps Bs h hu
    simp only [List.nil_append] at hF hm
    obtain ⟨hist, N, post', en, hw, hF⟩ := (mem_negFeeds_dep _ _ _ (by simp [level_ne_nil]) F).1 hF
    obtain ⟨hok, hE, hQ, hy, hr⟩ := hm.unit en hw
    have hN : N ∈ negativesOf [m] := en ▸ List.mem_append_right _ (.head _)
    rcases hF with rfl | ⟨N', hN', hF⟩
    · exact hok.rootedOnce hE hy hr
    · have : sizeOf N' < sizeOf ms := Nat.lt_of_lt_of_le (Nat.lt_trans (sizeOf_negativesOf _ hN')
        (sizeOf_negativesOf _ hN)) (sizeOf_unit_le (e ▸ List.mem_append_right _ (.head _)))
      exact excluding_rootedOnce _ _ N' (LevelCtx.restore hok hE hQ hy hr hN') F hF
termination_by _ _ ms => sizeOf ms

/-- The feeds of a level and of the levels after it, each walked with the feed
it starts from as its context. -/
theorem walk_rootedOnce {G0 : List Name} : ∀ (segs : List (List Match)) (X P ms : List Match), LevelCtx G0 X P [] ms →
    (∀ n ∈ segs, RootedMatches n) → Hygiene G0 P [ms ++ segs.flatten] →
    ∀ F ∈ levelFeeds true (segK true (fun P => [P]) segs) X P [] ms, RootedOnce G0 F
  | segs, X, P, ms, h, hrs, hy, F, hF => by
    rcases (levelFeeds_mem true _ X P [] ms F).1 hF with hF | ⟨B, hB, hF⟩
    · exact excluding_rootedOnce X P ms h F hF
    have hyB := hygiene_comp hy hB
    obtain ⟨Bs, e, hu, rfl⟩ := (mem_levelComp ms B).1 hB
    have hB' := LevelCtx.steps (rest := []) Bs (by simpa [e] using h) hu
    match segs, hF with
    | [], hF =>
      rw [segK, List.mem_singleton] at hF
      exact hF ▸ rootedOnce_of hB'.feed hyB
    | ms' :: segs', hF =>
      rw [List.flatten_cons] at hyB
      exact walk_rootedOnce segs' _ _ ms' (hB'.next hyB (hrs ms' (.head _))) (fun n hn => hrs n (.tail _ hn)) hyB F hF
termination_by segs => segs.length

theorem segment_descendant {s : Specification} {y : List (List Match) × Projection} (hy : y ∈ s.projection.segments) :
    (⟨s.given, s.matchList ++ y.1.flatten, y.2⟩ : Specification) ∈ s.descendants :=
  List.mem_map_of_mem (f := fun x : List Match × Projection => (⟨s.given, s.matchList ++ x.1, x.2⟩ : Specification))
    (show (y.1.flatten, y.2) ∈ s.projection.paths by
      rw [paths_segments]; exact List.mem_map_of_mem (f := fun x => (x.1.flatten, x.2)) hy)

variable {g : Graph} {B : List Fact}

/-- **The dependent cut covers the read.** A replica `g` that holds the givens
and every fact the dependent feeds deliver on the replicator's graph `g ++ B`,
where `B` is what of that graph the replica does not hold, reads what the
replicator reads, the results of its child specifications included, at every
depth: under `feeds_cover`'s hypotheses, for the feeds cut at what each
condition depends on. -/
theorem dependentFeeds_cover {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    (hf : Fresh g B) {env : Env} (henv : Settled B env)
    (hgiv : ∀ l ∈ s.given, g.has env l = true) (hdel : ∀ id ∈ deliver (dependentFeeds s) (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r := by
  have hy0 := segment_descendant (s := s) (by rw [Projection.segments]; exact List.mem_cons_self ..)
  refine feedsBy_cover hwf hd hr hf henv (cutInv_dep _ _ _)
    (LevelCtx.top (hygiene_top (hwf _ hy0) (hd _ hy0)) (hr _ hy0)) (fun F hF => ?_) hgiv hdel
  obtain ⟨y, hy, hF⟩ := (mem_walk true s F).1 hF
  have hdy := segment_descendant hy
  exact walk_rootedOnce y.1 [] [] s.matchList (LevelCtx.top (hygiene_top (hwf _ hdy) (hd _ hdy)) (hr _ hdy))
    (rootedMatches_flatten (rootedMatches_append.1 (hr _ hdy)).2) (by simpa using hygiene_top (hwf _ hdy) (hd _ hdy)) F hF

/-! ## Every dependent feed of a tier is joined -/

/-- Keeping some of a hooked feed's matches, in order, each scoped after those
kept before it, keeps it hooked. -/
theorem hooked_sublist {F F' : List Match} (hs : F.Sublist F') :
    ∀ {A A' T : List Name}, Hooked A' F' → ScopedMatches T F → (∀ y ∈ A' ++ names F', y ∈ T → y ∈ A) →
      (A' = [] → A = []) → Hooked A F := by
  induction hs with
  | slnil => intros; trivial
  | cons x _ ih =>
    intro A A' T hH hsc hA h0
    exact ih hH.2 hsc (fun y hy hyT => hA y (by simpa [names] using hy) hyT) fun h => absurd h (by simp)
  | @cons_cons l₁ l₂ x _ ih =>
    intro A A' T hH hsc hA h0
    obtain ⟨u, cs⟩ := x
    refine ⟨?_, ih hH.2 hsc.2 (fun y hy hyT => ?_) fun h => absurd h (by simp)⟩
    · by_cases hA0 : A = []
      · exact .inl hA0
      obtain ⟨pc, hpc, hr⟩ := hH.1.resolve_left fun e => hA0 (h0 e)
      exact .inr ⟨pc, hpc, hA _ (List.mem_append_left _ hr) ((scopedConditions_iff _).1 hsc.1 _ hpc)⟩
    · rcases List.mem_cons.1 hyT with rfl | hyT
      · exact List.mem_append_right _ (List.mem_singleton_self _)
      · have hy' : y ∈ A' ++ names (.mk u cs :: l₂) := by
          simp only [names, List.map_cons, Match.unknown_mk, List.mem_append, List.mem_cons] at hy ⊢; grind
        exact List.mem_append_left _ (hA y hy' hyT)

/-- A scoped feed that keeps some of a hooked feed's matches is hooked. -/
theorem hooked_of_sub {G0 : List Name} {F F' : List Match} (h : Sub F F') (hs : ScopedMatches G0 F)
    (hG : ∀ x ∈ names F', x ∉ G0) (hH : Hooked [] F') : Hooked [] F := by
  rw [← hooked_paths] at hH ⊢
  exact hooked_sublist h.1 hH (scoped_paths hs) (fun y hy hyT => (hG y (by simpa [names_paths] using hy) hyT).elim)
    fun _ => rfl

/-- Each excluding feed of a level, cut at what its condition depends on, keeps
some of the one cut as written. -/
theorem excluding_partner {G0 : List Name} : ∀ (X P ms : List Match), LevelCtx G0 X P [] ms →
    ∀ X', ∀ F ∈ levelFeeds true (fun _ => []) X P [] ms,
      ∃ F' ∈ levelFeeds false (fun _ => []) X' P [] ms, Sub F F' ∧ ScopedMatches G0 F
  | X, P, ms, h, X', F, hF => by
    obtain ⟨Bs, m, post, e, hu, hF⟩ := (mem_levelFeeds_dep _ _ _ _ _).1 hF
    rw [e] at h
    have hm := LevelCtx.steps Bs h hu
    simp only [List.nil_append] at hF hm
    have hne : P ++ (Bs.map (·.2)).flatten ++ level [m] ≠ [] := by simp [level_ne_nil]
    obtain ⟨hist, N, post', en, hw, hF⟩ := (mem_negFeeds_dep _ _ _ hne F).1 hF
    obtain ⟨hok, hE, hQ, hy, hr⟩ := hm.unit en hw
    have hN : N ∈ negativesOf [m] := en ▸ List.mem_append_right _ (.head _)
    have hin : ∀ F', (F' = cutAt false (walkCut (Cut.unit X' (P ++ (Bs.map (·.2)).flatten) (Bs.map (·.1)) m) hist)
        (walkQ (P ++ (Bs.map (·.2)).flatten ++ level [m]) hist) ++ level N ∨ ∃ ns' ∈ negativesOf N,
          F' ∈ levelFeeds false (fun _ => []) (cutAt false (walkCut (Cut.unit X' (P ++ (Bs.map (·.2)).flatten)
            (Bs.map (·.1)) m) hist) (walkQ (P ++ (Bs.map (·.2)).flatten ++ level [m]) hist) ++ level N)
            (walkQ (P ++ (Bs.map (·.2)).flatten ++ level [m]) hist ++ level N) [] ns') →
        F' ∈ levelFeeds false (fun _ => []) X' P [] ms := fun F' hF' =>
      (mem_levelFeeds_dep _ _ _ _ _).2 ⟨Bs, m, post, e, hu, by
        simpa using (mem_negFeeds_dep _ _ _ hne F').2 ⟨hist, N, post', en, hw, hF'⟩⟩
    rcases hF with rfl | ⟨N', hN', hF⟩
    · exact ⟨_, hin _ (.inl rfl), hok.sub.append (Sub.refl _), (hE.append (scopedRooted_level hok.cond hr)).1⟩
    · have : sizeOf N' < sizeOf ms := Nat.lt_of_lt_of_le (Nat.lt_trans (sizeOf_negativesOf _ hN')
        (sizeOf_negativesOf _ hN)) (sizeOf_unit_le (e ▸ List.mem_append_right _ (.head _)))
      obtain ⟨F', hF', hs⟩ := excluding_partner _ _ N' (LevelCtx.restore hok hE hQ hy hr hN') _ F hF
      exact ⟨F', hin _ (.inr ⟨N', hN', hF'⟩), hs⟩
termination_by _ _ ms => sizeOf ms

/-- Each feed of a level and the levels after it, cut at what each condition
depends on, keeps some of one cut as written. -/
theorem walk_partner {G0 : List Name} : ∀ (segs : List (List Match)) (X X' P ms : List Match), LevelCtx G0 X P [] ms →
    (∀ n ∈ segs, RootedMatches n) → Hygiene G0 P [ms ++ segs.flatten] →
    ∀ F ∈ levelFeeds true (segK true (fun P => [P]) segs) X P [] ms,
      ∃ F' ∈ levelFeeds false (segK false (fun P => [P]) segs) X' P [] ms, Sub F F' ∧ ScopedMatches G0 F
  | segs, X, X', P, ms, h, hrs, hy, F, hF => by
    rcases (levelFeeds_mem true _ X P [] ms F).1 hF with hF | ⟨B, hB, hF⟩
    · obtain ⟨F', hF', hs⟩ := excluding_partner X P ms h X' F hF
      exact ⟨F', (levelFeeds_mem false _ X' P [] ms F').2 (.inl hF'), hs⟩
    have hyB := hygiene_comp hy hB
    have hin : ∀ F', F' ∈ segK false (fun P => [P]) segs (P ++ B) →
        F' ∈ levelFeeds false (segK false (fun P => [P]) segs) X' P [] ms :=
      fun F' hF' => (levelFeeds_mem false _ X' P [] ms F').2 (.inr ⟨B, hB, hF'⟩)
    obtain ⟨Bs, e, hu, rfl⟩ := (mem_levelComp ms B).1 hB
    have hB' := LevelCtx.steps (rest := []) Bs (by simpa [e] using h) hu
    match segs, hF, hin with
    | [], hF, hin =>
      rw [segK, List.mem_singleton] at hF
      exact ⟨F, hin F (by rw [hF, segK]; exact List.mem_singleton_self _), Sub.refl _, hF ▸ hB'.feed.1⟩
    | ms' :: segs', hF, hin =>
      rw [List.flatten_cons] at hyB
      obtain ⟨F', hF', hs⟩ := walk_partner segs' _ _ _ ms' (hB'.next hyB (hrs ms' (.head _)))
        (fun n hn => hrs n (.tail _ hn)) hyB F hF
      exact ⟨F', hin F' hF', hs⟩
termination_by segs => segs.length

/-- **No feed of a tier, cut at what each condition depends on, is a
product**: each keeps some of a feed cut as written, scoped, and so is hooked
as that one is (`tierBy_linked`). -/
theorem tierBy_dependent_linked {several forks : Bool} {s : Specification} (hc : s.TierBy several forks)
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d) :
    ∀ f ∈ dependentFeeds s, Linked (level f.matchList) := fun f hf => by
  have hr := tierBy_rooted hc
  refine Hooked.linked ?_
  rw [level, flatten_shape (buildFeedsBy_feedShape true s f hf), hooked_paths]
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hf).1
  obtain ⟨y, hy, hF⟩ := (mem_walk true s F).1 hF
  have hdy := segment_descendant hy
  have hyg := hygiene_top (hwf _ hdy) (hd _ hdy)
  obtain ⟨F', hF', hsub, hsc⟩ := walk_partner y.1 [] [] [] s.matchList (LevelCtx.top hyg (hr _ hdy))
    (rootedMatches_flatten (rootedMatches_append.1 (hr _ hdy)).2) (by simpa using hyg) F hF
  have hF'w := (mem_walk false s F').2 ⟨y, hy, hF'⟩
  obtain ⟨x, hx, hF'x⟩ := (mem_walk_false s F').1 hF'w
  have hdx : (⟨s.given, s.matchList ++ x.1, x.2⟩ : Specification) ∈ s.descendants := List.mem_map_of_mem hx
  exact hooked_of_sub hsub hsc (levelFeeds_rootedOnce (hwf _ hdx) (hd _ hdx) (hr _ hdx) F' hF'x).2.2
    (tierBy_walk_hooked hc F' hF'w)

end JinagaSpec
