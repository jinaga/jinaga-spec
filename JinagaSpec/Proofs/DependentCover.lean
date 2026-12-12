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
and some of its existential conditions, in order. -/
def Sub (R Q : List Match) : Prop := (R.map Match.paths).Sublist (Q.map Match.paths) ∧ (ncs R).Sublist (ncs Q)

theorem Sub.refl (Q : List Match) : Sub Q Q := ⟨.refl _, .refl _⟩

theorem Sub.append {R Q R' Q' : List Match} (h : Sub R Q) (h' : Sub R' Q') : Sub (R ++ R') (Q ++ Q') :=
  ⟨by simpa using h.1.append h'.1, by rw [ncs_append, ncs_append]; exact h.2.append h'.2⟩

theorem Sub.names {R Q : List Match} (h : Sub R Q) : (names R).Sublist (names Q) := by
  have := h.1.map (·.unknown.name)
  rwa [List.map_map, List.map_map, show (fun x : Match => x.unknown.name) ∘ Match.paths = (·.unknown.name) from
    funext fun m => by cases m; rfl] at this

theorem sublist_flatMap {α β : Type} (f : α → List β) {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (l₁.flatMap f).Sublist (l₂.flatMap f) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => rw [List.flatMap_cons]; exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => rw [List.flatMap_cons, List.flatMap_cons]; exact ih.append_left _

/-- A feed that keeps some of another declares only what that one does, as
often. -/
theorem Sub.declared {R Q : List Match} (h : Sub R Q) : Within (declaredMatches R) (declaredMatches Q) := fun x => by
  rw [(declaredMatches_perm' R).count_eq, (declaredMatches_perm' Q).count_eq, List.count_append, List.count_append]
  exact Nat.add_le_add (h.names.count_le x) ((sublist_flatMap _ h.2).count_le x)

/-- Each match is a fact of its type, at which each of its conditions holds. -/
def Sat (G : Graph) (σ : Env) (ms : List Match) : Prop :=
  ∀ m ∈ ms, (∃ f ∈ G, f.type = m.unknown.type ∧ σ m.unknown.name = some f.id) ∧
    ∀ c ∈ m.conditions, holds G σ m.unknown.name c = true

theorem sat_of_eval {G : Graph} {ms : List Match} {S : List Name} {e σ : Env} (hs : ScopedMatches S ms)
    (hnd : (names ms).Nodup) (hS : ∀ x ∈ names ms, x ∉ S) (h : σ ∈ evalMatches G e ms) : Sat G σ ms :=
  have h' := (evalMatches_iff ms S e σ hs hnd hS).1 h
  fun m hm => ⟨h'.typed m hm, (allHold_iff _).1 (h'.hold m hm)⟩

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
  · obtain ⟨m'', hm'', hc''⟩ := List.mem_flatMap.1 (h.2.subset (List.mem_flatMap.2 ⟨_, hm, List.mem_filter.2 ⟨hc', by simp [hp]⟩⟩))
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

/-! ## What the walk hands on is scoped -/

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

theorem scoped_append {S : List Name} {Q F : List Match} (h : ScopedMatches S Q)
    (hF : ScopedMatches (S ++ names Q) F) : ScopedMatches S (Q ++ F) :=
  scopedMatches_append.2 ⟨h, scopedMatches_mono _ _ _ (fun x hx => by
    rw [mem_scopeAfter]; exact (List.mem_append.1 hx).symm) hF⟩

/-- A partial feed after conditions it walks, each scoped after it, is scoped. -/
theorem walkQ_scoped {S : List Name} : ∀ {Q : List Match} (hist : List (List Match × Option (List Match))),
    ScopedMatches S Q → (∀ p ∈ hist, ScopedMatches (S ++ names Q) (level p.1) ∧
      ∀ f, p.2 = some f → ScopedMatches (S ++ names Q) f) → ScopedMatches S (walkQ Q hist)
  | _, [], h, _ => h
  | Q, (ns, st) :: hist, h, hp => by
    have hQ' : ScopedMatches S (Cut.applyState Q (ns, st)) ∧ ∀ x ∈ names Q, x ∈ names (Cut.applyState Q (ns, st)) := by
      cases st with
      | none => exact ⟨scoped_addLast h (hp _ (.head _)).1, fun x hx => by rwa [Cut.applyState, names_addLast]⟩
      | some f => exact ⟨scoped_append h ((hp _ (.head _)).2 f rfl),
          fun x hx => by rw [Cut.applyState, names_append]; exact List.mem_append_left _ hx⟩
    exact walkQ_scoped hist hQ'.1 fun p hp' => by
      have hmono : ∀ x ∈ S ++ names Q, x ∈ S ++ names (Cut.applyState Q (ns, st)) := fun x hx =>
        (List.mem_append.1 hx).elim (List.mem_append_left _) fun hx => List.mem_append_right _ (hQ'.2 x hx)
      exact ⟨scopedMatches_mono _ _ _ hmono (hp p (.tail _ hp')).1, fun f hf =>
        scopedMatches_mono _ _ _ hmono ((hp p (.tail _ hp')).2 f hf)⟩

/-- Blocks each scoped where their unit is make a scoped partial feed. -/
theorem blocks_scoped {T : List Name} : ∀ (Bs : List (Match × List Match)),
    (∀ p ∈ Bs, ∀ T', ScopedMatches T' [p.1] → ScopedMatches T' p.2 ∧ p.1.unknown.name ∈ names p.2) →
    ScopedMatches T (Bs.map (·.1)) → ScopedMatches T (Bs.map (·.2)).flatten
  | [], _, _ => trivial
  | (.mk u cs, B) :: Bs, hu, ⟨hcs, hrest⟩ => by
    obtain ⟨hB, hn⟩ := hu _ (.head _) T ⟨hcs, trivial⟩
    simp only [List.map_cons, List.flatten_cons]
    exact scoped_append hB (blocks_scoped Bs (fun p hp => hu p (.tail _ hp)) (scopedMatches_mono _ _ _ (fun x hx =>
      (List.mem_cons.1 hx).elim (fun e => List.mem_append_right _ (e ▸ hn)) (List.mem_append_left _)) hrest))

mutual
  /-- **What a level hands on is scoped where the level is.** -/
  theorem levelComp_scoped : ∀ (ms B : List Match) (T : List Name), ScopedMatches T ms →
      B ∈ levelComp ms → ScopedMatches T B
    | ms, B, T, hs, hB => by
      obtain ⟨Bs, e, hu, rfl⟩ := (mem_levelComp _ B).1 hB
      refine blocks_scoped Bs (fun p hp T' hT' => ?_) (e ▸ hs)
      have : sizeOf [p.1] ≤ sizeOf ms := sizeOf_unit_le (e ▸ List.mem_map_of_mem hp)
      refine ⟨unitComp_scoped p.1 p.2 T' hT' (hu p hp), (unitComp_within _ _ (hu p hp)).2 _ ?_⟩
      obtain ⟨u, cs⟩ := p.1; exact mem_names_level u cs
  termination_by ms => (sizeOf ms, 1)
  decreasing_by exact Prod.Lex.right' _ this (by omega)

  theorem unitComp_scoped : ∀ (m : Match) (B : List Match) (T : List Name), ScopedMatches T [m] →
      B ∈ unitComp m → ScopedMatches T B
    | m, B, T, hs, hB => by
      obtain ⟨hist, e, hw, rfl⟩ := (mem_negComp _ _ _).1 hB
      refine walkQ_scoped hist (scoped_level hs) fun p hp => ?_
      have hn : p.1 ∈ negativesOf [m] := e ▸ List.mem_map_of_mem hp
      have hsn := scoped_negativesOf hs hn
      refine ⟨scoped_level hsn, fun f hf => ?_⟩
      rcases hw p hp with h | ⟨n, hn', B', hB', h⟩
      · rw [h] at hf; cases hf
      · rw [h] at hf; cases hf
        have : sizeOf n < sizeOf [m] := Nat.lt_trans (sizeOf_negativesOf _ hn') (sizeOf_negativesOf _ hn)
        exact scoped_append (scoped_level hsn) (levelComp_scoped n B' _ (scoped_negativesOf hsn hn') hB')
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

theorem Sub.of_sublist {R Q : List Match} (h : R.Sublist Q) : Sub R Q :=
  ⟨h.map _, sublist_flatMap _ h⟩

theorem names_walkQ (Q : List Match) (S : List (List Match × Option (List Match))) :
    names (walkQ Q S) = names Q ++ names (S.flatMap fragOf) := by
  rw [← names_paths, paths_walkQ, names_append, names_paths, names_paths]

/-- Walking some of the conditions from a feed it keeps keeps a sub-feed. -/
theorem Sub.walkQ {R Q : List Match} (h : Sub R Q) (hR : R ≠ []) (hQ : Q ≠ [])
    {S S' : List (List Match × Option (List Match))} (hS : S'.Sublist S) : Sub (walkQ R S') (walkQ Q S) := by
  rw [Sub, paths_walkQ, paths_walkQ, ncs_walkQ _ hR, ncs_walkQ _ hQ]
  exact ⟨h.1.append ((sublist_flatMap _ hS).map _), h.2.append (sublist_flatMap _ hS)⟩

theorem scoped_head {S : List Name} {m : Match} {post : List Match} (h : ScopedMatches S (m :: post)) :
    ScopedMatches S [m] := (scopedMatches_append (ms1 := [m]) (ms2 := post)).1 h |>.1

/-- A walk of conditions scoped after a scoped feed is scoped. -/
theorem walk_scoped {S : List Name} {Q : List Match} {hist : List (List Match × Option (List Match))}
    (hQ : ScopedMatches S Q) (hw : Walked hist)
    (hn : ∀ p ∈ hist, ScopedMatches (S ++ names Q) p.1) : ScopedMatches S (walkQ Q hist) :=
  walkQ_scoped hist hQ fun p hp => ⟨scoped_level (hn p hp), fun f hf => by
    rcases hw p hp with h | ⟨n, hn', B, hB, h⟩
    · rw [h] at hf; cases hf
    · rw [h] at hf; cases hf
      exact scoped_append (scoped_level (hn p hp)) (levelComp_scoped n B _ (scoped_negativesOf (hn p hp) hn') hB)⟩

theorem block_ok {u : Match} {B : List Match} (hB : B ∈ unitComp u) (T : List Name)
    (h : ScopedMatches T [u]) : ScopedMatches T B ∧ u.unknown.name ∈ names B :=
  ⟨unitComp_scoped u B T h hB, (unitComp_within u B hB).2 _ (by obtain ⟨u, cs⟩ := u; exact mem_names_level u cs)⟩

/-- Where the walk of a level stands, for the dependent cut: the partial feed
is a feed `P0` the level starts from, then the blocks its units before handed
on; the context keeps some of `P0`; both are scoped, and so is the level,
after the context. -/
structure LevelCtx (G0 : List Name) (X P before ms : List Match) : Prop where
  blocks : ∃ (P0 : List Match) (Bs : List (Match × List Match)), P = P0 ++ (Bs.map (·.2)).flatten ∧ before = Bs.map (·.1) ∧ (∀ p ∈ Bs, p.2 ∈ unitComp p.1) ∧
    Sub X P0 ∧ Hygiene G0 P0 [before ++ ms] ∧ ScopedMatches G0 P0
  ctx : ScopedMatches G0 X
  inScope : ScopedMatches (G0 ++ names X) (before ++ ms)

theorem LevelCtx.feed {G0 : List Name} {X P before ms : List Match} (h : LevelCtx G0 X P before ms) :
    ScopedMatches G0 P := by
  obtain ⟨P0, Bs, rfl, rfl, hu, hX, -, hP0⟩ := h.blocks
  exact scoped_append hP0 (blocks_scoped Bs (fun p hp => block_ok (hu p hp))
    (scopedMatches_mono _ _ _ (fun x hx => (List.mem_append.1 hx).elim (List.mem_append_left _)
      fun hx => List.mem_append_right _ (hX.names.subset hx)) (scopedMatches_append.1 h.inScope).1))

theorem LevelCtx.step {G0 : List Name} {X P before : List Match} {m : Match} {post B : List Match}
    (h : LevelCtx G0 X P before (m :: post)) (hB : B ∈ unitComp m) : LevelCtx G0 X (P ++ B) (before ++ [m]) post := by
  obtain ⟨P0, Bs, rfl, rfl, hu, hX, hy, hP0⟩ := h.blocks
  have e : Bs.map (·.1) ++ [m] ++ post = Bs.map (·.1) ++ m :: post := by simp
  refine ⟨⟨P0, Bs ++ [(m, B)], by simp, by simp, fun p hp => ?_, hX, by rwa [e], hP0⟩, h.ctx, by rw [e]; exact h.inScope⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact hu p hp
  · rw [List.mem_singleton.1 hp]; exact hB

theorem hygiene_prefix {G0 : List Name} {P ms L : List Match} (h : Hygiene G0 P [ms ++ L]) : Hygiene G0 P [ms] :=
  h.within (fun x => by simp [declared_append, List.count_append]) fun n hn => by
    rw [List.mem_singleton.1 hn]; exact (scopedMatches_append.1 (h.inScope _ (.head _))).1

theorem LevelCtx.next {G0 : List Name} {X P before ms L : List Match} (h : LevelCtx G0 X P before [])
    (hy : Hygiene G0 P [ms ++ L]) : LevelCtx G0 P P [] ms :=
  ⟨⟨P, [], by simp, rfl, nofun, Sub.refl P, hygiene_prefix hy, h.feed⟩, h.feed,
    (hygiene_prefix hy).inScope _ (.head _)⟩

/-- Where the walk of a specification's matches starts. -/
theorem LevelCtx.top {G0 : List Name} {ms L : List Match} (hy : Hygiene G0 [] [ms ++ L]) :
    LevelCtx G0 [] [] [] ms :=
  ⟨⟨[], [], rfl, rfl, nofun, Sub.refl _, hygiene_prefix hy, trivial⟩, trivial,
    (hygiene_prefix hy).inScope _ (.head _)⟩

theorem LevelCtx.steps {G0 : List Name} {X : List Match} {rest : List Match} :
    ∀ {P before : List Match} (Bs : List (Match × List Match)), LevelCtx G0 X P before (Bs.map (·.1) ++ rest) →
      (∀ p ∈ Bs, p.2 ∈ unitComp p.1) → LevelCtx G0 X (P ++ (Bs.map (·.2)).flatten) (before ++ Bs.map (·.1)) rest
  | _, _, [], h, _ => by simpa using h
  | _, _, (u, B) :: Bs, h, hu => by
    simpa [List.append_assoc] using LevelCtx.steps Bs (h.step (hu _ (.head _))) fun p hp => hu p (.tail _ hp)

theorem mem_declared_neg {ms n : List Match} (hn : n ∈ negativesOf ms) {y : Name} (hy : y ∈ declaredMatches n) :
    y ∈ declaredMatches ms :=
  mem_within (within_level ms) (List.mem_append_right _ (mem_within (within_negative hn) hy))

theorem mem_usedInMatches_iff {x : Name} : ∀ {ms : List Match},
    x ∈ usedInMatches ms ↔ ∃ m ∈ ms, ∃ c ∈ m.conditions, x ∈ usedInCondition c
  | [] => by simp [usedInMatches]
  | .mk u cs :: ms => by simp [usedInMatches, mem_usedInConditions_iff, mem_usedInMatches_iff (ms := ms)]

/-- What the unit's paths and the conditions `ns` use, the seed uses. -/
theorem used_seed {m : Match} {ns : List (List Match)} {x : Name}
    (h : x ∈ usedInMatches (level [m]) ∨ ∃ n ∈ ns, x ∈ usedInMatches n) : x ∈ usedInMatches [Cut.seed m ns] := by
  simp only [Cut.seed, usedInMatches, List.append_nil, mem_usedInConditions_iff, List.mem_append, List.mem_flatMap,
    List.mem_map]
  rcases h with h | ⟨n, hn, h⟩
  · obtain ⟨m', hm', c, hc, hx⟩ := mem_usedInMatches_iff.1 h
    exact ⟨c, .inl ⟨m', hm', hc⟩, hx⟩
  · exact ⟨_, .inr ⟨n, hn, rfl⟩, h⟩

/-- The seed declares only what the unit does, its conditions among the unit's. -/
theorem declared_seed {m : Match} {ns : List (List Match)} (hns : ∀ n ∈ ns, n ∈ negativesOf [m]) {x : Name}
    (h : x ∈ declaredMatches [Cut.seed m ns]) : x ∈ declaredMatches [m] := by
  simp only [Cut.seed, declaredMatches, List.append_nil, List.mem_cons] at h
  rcases h with h | h
  · exact h ▸ name_declared m
  obtain ⟨e, n, hc, hx⟩ := mem_declaredConditions.1 h
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨m', hm', hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨⟨u, cs⟩, -, rfl⟩ := List.mem_map.1 hm'
    simp [Match.paths, Condition.isPath] at hc
  · obtain ⟨n', hn', he⟩ := List.mem_map.1 hc
    cases he; exact mem_declared_neg (hns _ hn') hx

mutual
  /-- Flattening moves conditions, so every label it uses was used. -/
  theorem used_flatten {x : Name} : ∀ ms : List Match, x ∈ usedInMatches (flatten ms) → x ∈ usedInMatches ms
    | [], h => by simp [flatten, flattenMatches, usedInMatches] at h
    | .mk u cs :: rest, h => by
      rw [flatten, flattenMatches_cons] at h
      simp only [usedInMatches, usedInMatches_append, List.mem_append] at h ⊢
      rcases h with h | h | h
      · exact .inl (used_flattenConditions cs (.inl h))
      · exact .inl (used_flattenConditions cs (.inr h))
      · exact .inr (used_flatten rest h)

  theorem used_flattenConditions {x : Name} : ∀ cs : List Condition,
      x ∈ usedInConditions (flattenConditions (fun _ => true) cs).1 ∨
        x ∈ usedInMatches (flattenConditions (fun _ => true) cs).2 → x ∈ usedInConditions cs
    | [], h => by simp [flattenConditions, usedInConditions, usedInMatches] at h
    | c :: cs, h => by
      have ih := used_flattenConditions (x := x) cs
      rw [flattenConditions_cons] at h
      simp only [usedInConditions, List.mem_append]
      cases c with
      | existential e ms =>
        cases e with
        | true =>
          simp only [usedInMatches_append, List.mem_append] at h
          rcases h with h | h | h
          · exact .inr (ih (.inl h))
          · exact .inl (used_flatten ms h)
          · exact .inr (ih (.inr h))
        | false =>
          simp only [usedInConditions, List.mem_append] at h
          exact (h.imp_left fun h => h.imp_right fun h => ih (.inl h)).elim (·.elim .inl .inr) fun h => .inr (ih (.inr h))
      | path =>
        simp only [usedInConditions, List.mem_append] at h
        exact (h.imp_left fun h => h.imp_right fun h => ih (.inl h)).elim (·.elim .inl .inr) fun h => .inr (ih (.inr h))
end

/-- What a level, or one of its negative conditions, uses, the matches use. -/
theorem used_level {ms : List Match} {x : Name}
    (h : x ∈ usedInMatches (level ms) ∨ ∃ n ∈ negativesOf ms, x ∈ usedInMatches n) : x ∈ usedInMatches ms := by
  refine used_flatten ms (mem_usedInMatches_iff.2 ?_)
  rcases h with h | ⟨n, hn, h⟩
  · obtain ⟨k, hk, c, hc, hx⟩ := mem_usedInMatches_iff.1 h
    obtain ⟨⟨u, cs⟩, hk', rfl⟩ := List.mem_map.1 hk
    exact ⟨_, hk', c, (List.mem_filter.1 hc).1, hx⟩
  · obtain ⟨k, hk, hn⟩ := List.mem_flatMap.1 hn
    exact ⟨k, hk, _, Match.mem_negatives.1 hn, h⟩

/-- The seed an excluding feed is cut at (`cutAt`): the unit, or, cut at what
the condition's own paths need, the unit's paths and the conditions `ns`. -/
def Cutting.seedOf : Cutting → Match → List (List Match) → Match
  | .own, m, ns => Cut.seed m ns
  | _, m, _ => m

/-- **An excluding feed is its cut's feed at a seed**: the unit, or the unit's
paths, the condition and the conditions whose states it holds. -/
theorem cutAt_seedOf {dep : Cutting} (hdep : dep ≠ .written) (c : Cut) (Q N : List Match) :
    cutAt dep c Q N = c.feedAt (dep.seedOf c.host (N :: c.held.map (·.2.1))) := by
  cases dep <;> first | exact absurd rfl hdep | rfl

/-- A seed needs more as it holds more conditions. -/
theorem seedOf_needs_mono {dep : Cutting} {m h : Match} {ns ns' : List (List Match)} (hs : ∀ n ∈ ns, n ∈ ns')
    (hn : (dep.seedOf m ns).needs h = true) : (dep.seedOf m ns').needs h = true := by
  cases dep with
  | own =>
    simp only [Cutting.seedOf, Cut.seed, Match.needs, Match.conditions, List.any_eq_true, List.mem_append,
      List.mem_map] at hn ⊢
    obtain ⟨c, hc, hx⟩ := hn
    exact ⟨c, hc.imp_right fun ⟨n, hn, e⟩ => ⟨n, hs n hn, e⟩, hx⟩
  | _ => exact hn

/-- **What a seed needs, its unit needs**, of the matches the unit does not
declare. -/
theorem seedOf_needs {dep : Cutting} {m h : Match} {ns : List (List Match)} (hns : ∀ n ∈ ns, n ∈ negativesOf [m])
    (hd : h.unknown.name ∉ declaredMatches [m]) (hn : (dep.seedOf m ns).needs h = true) : m.needs h = true := by
  cases dep with
  | own =>
    refine needs_of_used (used_level ?_) hd
    simp only [Cutting.seedOf, Cut.seed, Match.needs, Match.conditions, List.any_eq_true, List.mem_append,
      List.contains_iff_mem] at hn
    obtain ⟨c, hc | hc, hx⟩ := hn
    · obtain ⟨k, hk, hc⟩ := List.mem_flatMap.1 hc
      refine .inl (mem_usedInMatches_iff.2 ⟨k, hk, c, hc, ?_⟩)
      cases c with
      | path => simpa [Condition.freeLabels, usedInCondition] using hx
      | existential => exact freeInMatches_used hx
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc
      exact .inr ⟨n, hns n hn, freeInMatches_used hx⟩
  | _ => exact hn

/-- What the unit's paths and the conditions `ns` use, the seed uses. -/
theorem used_seedOf {dep : Cutting} {m : Match} {ns : List (List Match)} (hns : ∀ n ∈ ns, n ∈ negativesOf [m]) {x : Name}
    (h : x ∈ usedInMatches (level [m]) ∨ ∃ n ∈ ns, x ∈ usedInMatches n) : x ∈ usedInMatches [dep.seedOf m ns] := by
  cases dep with
  | own => exact used_seed h
  | _ => exact used_level (h.imp_right fun ⟨n, hn, h⟩ => ⟨n, hns n hn, h⟩)

/-- The seed declares only what the unit does. -/
theorem declared_seedOf {dep : Cutting} {m : Match} {ns : List (List Match)} (hns : ∀ n ∈ ns, n ∈ negativesOf [m])
    {x : Name} (h : x ∈ declaredMatches [dep.seedOf m ns]) : x ∈ declaredMatches [m] := by
  cases dep with
  | own => exact declared_seed hns h
  | _ => exact h

/-! ### The host a cut is taken at -/

theorem hostOf_unknown (dep : Cutting) (before : List Match) (m : Match) : (dep.hostOf before m).unknown = m.unknown := by
  cases dep <;> rfl

theorem declared_withGrants (m : Match) (gs : List Match) : declaredMatches [m.withGrants gs] = declaredMatches [m] := by
  obtain ⟨u, cs⟩ := m
  have : ∀ gs : List Match, declaredConditions (gs.map fun p => .path ⟨[], p.unknown.name, []⟩) = [] := fun gs => by
    induction gs with
    | nil => simp [declaredConditions]
    | cons p gs ih => simpa [declaredConditions] using ih
  simp [Match.withGrants, declaredMatches, declaredConditions_append, this]

theorem used_withGrants {m : Match} {gs : List Match} {x : Name} (h : x ∈ usedInMatches [m]) :
    x ∈ usedInMatches [m.withGrants gs] := by
  obtain ⟨u, cs⟩ := m
  have : ∀ a b : List Condition, x ∈ usedInConditions a → x ∈ usedInConditions (a ++ b) := fun a b h => by
    induction a with
    | nil => simp [usedInConditions] at h
    | cons c a ih => simp only [usedInConditions, List.cons_append, List.mem_append] at h ⊢; exact h.imp_right ih
  simp only [Match.withGrants, usedInMatches, List.append_nil] at h ⊢
  exact this _ _ h

/-- Cut at what each condition depends on or at its own paths, a cut is
taken at its unit. -/
theorem hostOf_plain {dep : Cutting} (hpl : ∀ k, dep ≠ .grant k) (before : List Match) (m : Match) :
    dep.hostOf before m = m := by
  cases dep <;> first | rfl | exact absurd rfl (hpl _)

/-- Cut at what each condition depends on or at its own paths, a cut reads
the matches before its unit as written. -/
theorem hostsOf_plain {dep : Cutting} (hpl : ∀ k, dep ≠ .grant k) (L : List Match) : dep.hostsOf L = L := by
  apply List.ext_getElem <;> simp [Cutting.hostsOf, hostOf_plain hpl]

/-- The seed at the host declares only what the unit does. -/
theorem declared_seedOf_host {dep : Cutting} {before : List Match} {m : Match} {ns : List (List Match)}
    (hns : ∀ n ∈ ns, n ∈ negativesOf [m]) {x : Name} (h : x ∈ declaredMatches [dep.seedOf (dep.hostOf before m) ns]) :
    x ∈ declaredMatches [m] := by
  cases dep with
  | grant k =>
    have h' : x ∈ declaredMatches [m.withGrants (k.grants (before ++ [m]) m)] := h
    rwa [declared_withGrants] at h'
  | _ => exact declared_seedOf hns h

/-- What the unit's paths and the conditions `ns` use, the seed at the host uses. -/
theorem used_seedOf_host {dep : Cutting} {before : List Match} {m : Match} {ns : List (List Match)}
    (hns : ∀ n ∈ ns, n ∈ negativesOf [m]) {x : Name}
    (h : x ∈ usedInMatches (level [m]) ∨ ∃ n ∈ ns, x ∈ usedInMatches n) :
    x ∈ usedInMatches [dep.seedOf (dep.hostOf before m) ns] := by
  cases dep with
  | grant k => exact used_withGrants (used_seedOf (dep := .dependent) hns h)
  | _ => exact used_seedOf hns h

/-- `needed` is monotone in what the match needs. -/
theorem needed_mono {S S' : Match} : ∀ {L : List Match}, (∀ h ∈ L, S.needs h = true → S'.needs h = true) →
    ∀ x ∈ needed S L, x ∈ needed S' L
  | [], _, _, h => h
  | h :: L, hS, x, hx => by
    have ih := needed_mono (L := L) fun y hy => hS y (.tail _ hy)
    change x ∈ (if (S :: needed S L).any (·.needs h) then h :: needed S L else needed S L) at hx
    change x ∈ (if (S' :: needed S' L).any (·.needs h) then h :: needed S' L else needed S' L)
    have hc : (S :: needed S L).any (·.needs h) = true → (S' :: needed S' L).any (·.needs h) = true := by
      simp only [List.any_cons, Bool.or_eq_true, List.any_eq_true]
      exact Or.imp (hS h (.head _)) fun ⟨y, hy, e⟩ => ⟨y, ih y hy, e⟩
    split at hx <;> split
    · exact (List.mem_cons.1 hx).elim (· ▸ .head _) fun hx => .tail _ (ih x hx)
    · exact absurd (hc ‹_›) ‹_›
    · exact .tail _ (ih x hx)
    · exact ih x hx

/-- What a match keeps of those before it, a match that needs more keeps. -/
theorem keep_mono {S S' : Match} {L : List Match} (h : ∀ v ∈ L, S.needs v = true → S'.needs v = true) (y : Match)
    (hy : keep S L y = true) : keep S' L y = true := by
  obtain ⟨v, hv, hx⟩ := mem_declared.1 (List.contains_iff_mem.1 hy)
  exact List.contains_iff_mem.2 (mem_declared.2 ⟨v, needed_mono h v hv, hx⟩)

/-- **The cut of a unit's condition at what a seed needs keeps what the
condition names**: the base the cut has at what `S` needs (`Cut.baseOf`), then
the conditions `kept` walked before the condition, keeps some of the feed so
far, is scoped, and the condition is scoped after it, provided `S` is written
on the unit's label, declares only what the unit does, and uses, of the
labels in scope, every one the unit's level and those conditions name (`hT`). -/
theorem LevelCtx.unitBy {G0 : List Name} {X P before : List Match} {m : Match} {post : List Match}
    (h : LevelCtx G0 X P before (m :: post)) {hist : List (List Match × Option (List Match))} {N : List Match}
    {post' : List (List Match)} (en : negativesOf [m] = hist.map (·.1) ++ N :: post') (hw : Walked hist)
    {S : Match} {kept : List (List Match × Option (List Match))} (hk : kept.Sublist hist)
    (hSn : S.unknown.name = m.unknown.name) (hSd : ∀ x ∈ declaredMatches [S], x ∈ declaredMatches [m])
    (hT : ∀ A : List Name, (∀ x ∈ usedInMatches [S], x ∈ scopeAfter (G0 ++ names X) before → x ∈ A) →
      ScopedMatches A (level [m]) ∧ ∀ n ∈ N :: kept.map (·.1), ScopedMatches (A ++ names (level [m])) n) :
    CutOK G0 (walkQ ((Cut.unit X P before m m).baseOf S) kept) (walkQ (P ++ level [m]) hist) N ∧
      ScopedMatches G0 (walkQ (P ++ level [m]) hist) ∧ Hygiene G0 (walkQ (P ++ level [m]) hist) (N :: post') := by
  have hP := h.feed
  obtain ⟨P0, Bs, rfl, rfl, hu, hX, hy, hP0⟩ := h.blocks
  have hyB := hygiene_units P0 Bs hu hy
  have hyU := hygiene_unit hyB
  have hNin : ∀ p ∈ hist, p.1 ∈ negativesOf [m] := fun p hp => en ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
  have hQ : ScopedMatches G0 (walkQ (P0 ++ (Bs.map (·.2)).flatten ++ level [m]) hist) :=
    walk_scoped (scoped_append hP (scoped_level (scoped_head (hyB.inScope _ (.head _))))) hw
      fun p hp => hyU.inScope _ (hNin p hp)
  have hyQ : Hygiene G0 (walkQ (P0 ++ (Bs.map (·.2)).flatten ++ level [m]) hist) (N :: post') :=
    hygiene_hist _ hist hw (en ▸ hyU)
  -- what the seed needs
  have hdist := distinct_of_hygieneN hy (.head _)
  have hnf := noForward_of_distinct (hy.inScope _ (.head _)) hdist
  have hdn := hdist.1
  rw [declared_append] at hdn
  have hpre := (List.nodup_append.1 hdn).1
  have hnfS : NoForward ([] ++ Bs.map (·.1) ++ S :: []) := by
    have hnf' : NoForward (Bs.map (·.1) ++ m :: post) := by simpa using hnf
    refine List.pairwise_append.2 ⟨(List.pairwise_append.1 hnf').1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.1 hb]
    have := (List.pairwise_append.1 hnf').2.2 a ha m (.head _)
    simpa [Match.needs, hSn] using this
  have hneed := fun z => mem_needed (m := S) (post := []) (Bs.map (·.1)) [] hnfS z
  have hclose : ∀ w, (w = S ∨ w ∈ needed S (Bs.map (·.1))) → ∀ q ∈ Bs.map (·.1), q ∉ needed S (Bs.map (·.1)) →
      q.unknown.name ∉ usedInMatches [w] := by
    intro w hw q hq hqn hused
    have hqd : q.unknown.name ∉ declaredMatches [w] := fun hd => by
      rcases hw with rfl | hw
      · exact (List.nodup_append.1 hdn).2.2 _ (mem_declared.2 ⟨q, hq, name_declared q⟩) _
          (by rw [show m :: post = [m] ++ post from rfl, declared_append]; exact List.mem_append_left _ (hSd _ hd)) rfl
      · exact hqn ((eq_of_nodup_flatMap (declared_flatMap _ ▸ hpre) hq (needed_sub hw) (name_declared q) hd) ▸ hw)
    have hn := needs_of_used hused hqd
    refine hqn ((hneed q).2 ⟨hq, ?_⟩)
    rcases hw with rfl | hw
    · exact .base hn
    · exact .step ((hneed w).1 hw).2 (by simp [needed_sub hw]) hn
  have hkeep : ∀ q ∈ Bs.map (·.1), keep S (Bs.map (·.1)) q = false →
      q ∉ needed S (Bs.map (·.1)) := fun q hq hk hn => by rw [(keep_iff hpre hq).2 hn] at hk; cases hk
  -- the blocks the seed needs are scoped after the context, and the unit's level after them
  obtain ⟨hK, hK2⟩ := kept_scoped (fun u => (declaredMatches (needed S (Bs.map (·.1)))).contains u.unknown.name) Bs
    (G0 ++ names X) (G0 ++ names X) [] (scopedMatches_append.1 h.inScope).1 (fun x hx => .inl hx)
    (fun p hp T hT => block_ok (hu p hp) T hT)
    fun p hp hkp x hx => ⟨List.not_mem_nil, fun q hq hkq e => hclose p.1 (.inr ((keep_iff hpre (List.mem_map_of_mem hp)).1 hkp))
      q.1 (List.mem_map_of_mem hq) (hkeep _ (List.mem_map_of_mem hq) hkq) (e ▸ hx)⟩
  rw [← keep_eq hy hu] at hK hK2
  show CutOK G0 (walkQ (X ++ _ ++ level [m]) _) _ _ ∧ _
  generalize hKd : (P0 ++ (Bs.map (·.2)).flatten).filter
    (fun x => (declaredMatches (needed S (Bs.map (·.1)))).contains x.unknown.name) = K at hK hK2 ⊢
  obtain ⟨hm, hNb⟩ := hT (G0 ++ names X ++ names K) fun x hx hxA =>
    (hK2 x hxA).resolve_right fun h' => h'.elim (fun h => absurd h List.not_mem_nil) fun ⟨q, hq, hkq, e⟩ =>
      hclose S (.inl rfl) q.1 (List.mem_map_of_mem hq) (hkeep _ (List.mem_map_of_mem hq) hkq) (e ▸ hx)
  have hassoc : ∀ x ∈ G0 ++ names X ++ names K, x ∈ G0 ++ names (X ++ K) := fun x hx => by
    simpa only [names_append, List.append_assoc] using hx
  have hB : ScopedMatches G0 (X ++ K ++ level [m]) :=
    scoped_append (scoped_append h.ctx hK) (scopedMatches_mono _ _ _ hassoc hm)
  have hNb' : ∀ n ∈ N :: kept.map (·.1), ScopedMatches (G0 ++ names (X ++ K ++ level [m])) n := fun n hn =>
    scopedMatches_mono _ _ _ (fun x hx => by simpa only [names_append, List.append_assoc] using hx) (hNb n hn)
  have hE := walk_scoped hB (fun p hp => hw p (hk.subset hp)) fun p hp => hNb' _ (.tail _ (List.mem_map_of_mem hp))
  refine ⟨⟨Sub.walkQ ((hX.append (Sub.of_sublist ?_)).append (Sub.refl _)) (by simp [level_ne_nil])
    (by simp [level_ne_nil]) hk, hE, scopedMatches_mono _ _ _ (fun x hx => ?_) (hNb' N (.head _))⟩, hQ, hyQ⟩
  · rw [← hKd, keep_eq hy hu]; exact sublist_flatMap (fun p : Match × List Match => p.2) List.filter_sublist
  · rw [names_walkQ]
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_append_left _ hx)

/-- **The cut of a unit's condition keeps what the condition names**, cut at
what the condition depends on or at what its own paths need: it keeps some of
the feed so far, it is scoped, and the condition is scoped after it. -/
theorem LevelCtx.unit {G0 : List Name} {X P before : List Match} {m : Match} {post : List Match}
    (h : LevelCtx G0 X P before (m :: post)) {hist : List (List Match × Option (List Match))} {N : List Match}
    {post' : List (List Match)} (en : negativesOf [m] = hist.map (·.1) ++ N :: post') (hw : Walked hist)
    {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) :
    CutOK G0 (cutAt dep (walkCut (Cut.unit X P (dep.hostsOf before) m (dep.hostOf before m)) hist) (walkQ (P ++ level [m]) hist) N)
        (walkQ (P ++ level [m]) hist) N ∧
      ScopedMatches G0 (walkQ (P ++ level [m]) hist) ∧ Hygiene G0 (walkQ (P ++ level [m]) hist) (N :: post') := by
  have en' := en
  rw [negativesOf_eq, List.map_eq_append_iff] at en'
  obtain ⟨T1, T2', ht, eT1, eT2⟩ := en'
  obtain ⟨t, T2, rfl, eN, -⟩ := List.map_eq_cons_iff.1 eT2
  obtain ⟨hs1, h1, rfl⟩ := pair_up T1 hist eT1
  have hsub := (List.filter_sublist (p := fun q => t.fst.snd.contains q.fst.fst.fst) (l := hs1)).map
    fun q => (q.fst.snd, q.snd)
  have hm : ScopedMatches (scopeAfter (G0 ++ names X) before) [m] := scoped_head (scopedMatches_append.1 h.inScope).2
  have hNin : ∀ n ∈ N :: ((hs1.filter fun q => t.1.2.contains q.1.1.1).map (·.1.2)), n ∈ negativesOf [m] := by
    intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact en ▸ List.mem_append_right _ (.head _)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hn
      exact en ▸ List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem (f := fun q => (q.fst.snd, q.snd))
        (List.mem_filter.1 hq).1))
  rw [hostsOf_plain hpl, cutAt_seedOf hdep, (unit_kept ht hs1 h1).1, (unit_kept ht hs1 h1).2.1, unit_feedAt ht hs1 h1,
    List.map_map]
  refine h.unitBy en hw hsub (S := dep.seedOf (dep.hostOf before m) _) (by cases dep <;> rfl)
    (fun _ h => declared_seedOf_host hNin h)
    fun A hA => ⟨scopedMatches_shrink _ _ A (scoped_level hm) fun x hx hxs => hA x (used_seedOf_host hNin (.inl hx)) hxs,
      fun n hn => scopedMatches_shrink _ _ _ (scoped_negativesOf hm (hNin n ?_)) fun x hx hxs => ?_⟩
  · simpa [List.map_map, Function.comp_def] using hn
  · rcases List.mem_append.1 hxs with hxs | hxs
    · exact List.mem_append_left _ (hA x (used_seedOf_host hNin (.inr ⟨n, by simpa [List.map_map, Function.comp_def] using hn, hx⟩)) hxs)
    · exact List.mem_append_right _ hxs

/-- A restoration through a condition of a unit's cut starts where the level
context holds. -/
theorem LevelCtx.restore {G0 : List Name} {E Q N : List Match} {post' : List (List Match)}
    (h : CutOK G0 E Q N) (hQ : ScopedMatches G0 Q) (hy : Hygiene G0 Q (N :: post'))
    {N' : List Match} (hN' : N' ∈ negativesOf N) :
    LevelCtx G0 (E ++ level N) (Q ++ level N) [] N' :=
  ⟨⟨Q ++ level N, [], by simp, rfl, nofun, h.sub.append (Sub.refl _), by simpa using hygiene_restore hy hN',
      scoped_append hQ (scoped_level (hy.inScope _ (.head _)))⟩,
    scoped_append h.cut (scoped_level h.cond),
    by simpa [names_append, List.append_assoc] using scoped_negativesOf h.cond hN'⟩

/-- **Cut at what each condition depends on, or at what its own paths need,
each excluding feed covers its condition**, wherever the walk enters a level. -/
theorem cutInv_cut {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) (G0 : List Name) (G : Graph) (env : Env) :
    CutInv dep G0 G env (LevelCtx G0) where
  step := LevelCtx.step
  next := LevelCtx.next
  unit h hist N post' en hw := by
    obtain ⟨hok, hQ, hy⟩ := h.unit en hw hdep hpl
    exact ⟨hok.covers hQ (List.nodup_append.1 hy.nodup).1 fun x hx => hy.ordinary x (List.mem_append_left _ hx),
      fun N' hN' => LevelCtx.restore hok hQ hy hN'⟩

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
some of the one cut as written, and declares each label once, at any depth. -/
theorem excluding_partner {G0 : List Name} {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) :
    ∀ (X P ms : List Match), LevelCtx G0 X P [] ms → Deep G0 P [ms] →
    ∀ X', ∀ F ∈ levelFeeds dep (fun _ => []) X P [] ms,
      ∃ F' ∈ levelFeeds .written (fun _ => []) X' P [] ms, Sub F F' ∧ ScopedMatches G0 F ∧ Deep G0 F []
  | X, P, ms, h, hD, X', F, hF => by
    obtain ⟨Bs, m, post, e, hu, hF⟩ := (mem_levelFeeds_dep _ _ _ _ _).1 hF
    rw [e] at h
    have hm := LevelCtx.steps Bs h hu
    simp only [List.nil_append] at hF hm
    have hne : P ++ (Bs.map (·.2)).flatten ++ level [m] ≠ [] := by simp [level_ne_nil]
    obtain ⟨hist, N, post', en, hw, hF⟩ := (mem_negFeeds_dep _ _ _ hne F).1 hF
    obtain ⟨hok, hQ, hy⟩ := hm.unit en hw hdep hpl
    have hDQ : Deep G0 (walkQ (P ++ (Bs.map (·.2)).flatten ++ level [m]) hist) (N :: post') :=
      deep_hist _ hist hw (en ▸ deep_unit (deep_units P Bs hu (by rwa [e] at hD)))
    have hN : N ∈ negativesOf [m] := en ▸ List.mem_append_right _ (.head _)
    have hin : ∀ F', (F' = cutAt .written (walkCut (Cut.unit X' (P ++ (Bs.map (·.2)).flatten) (Cutting.written.hostsOf (Bs.map (·.1))) m m) hist)
        (walkQ (P ++ (Bs.map (·.2)).flatten ++ level [m]) hist) N ++ level N ∨ ∃ ns' ∈ negativesOf N,
          F' ∈ levelFeeds .written (fun _ => []) (cutAt .written (walkCut (Cut.unit X' (P ++ (Bs.map (·.2)).flatten)
            (Cutting.written.hostsOf (Bs.map (·.1))) m m) hist) (walkQ (P ++ (Bs.map (·.2)).flatten ++ level [m]) hist) N ++ level N)
            (walkQ (P ++ (Bs.map (·.2)).flatten ++ level [m]) hist ++ level N) [] ns') →
        F' ∈ levelFeeds .written (fun _ => []) X' P [] ms := fun F' hF' =>
      (mem_levelFeeds_dep _ _ _ _ _).2 ⟨Bs, m, post, e, hu, by
        simpa [Cutting.hostOf] using (mem_negFeeds_dep _ _ _ hne F').2 ⟨hist, N, post', en, hw, hF'⟩⟩
    rcases hF with rfl | ⟨N', hN', hF⟩
    · have hs := hok.sub.append (Sub.refl (level N))
      exact ⟨_, hin _ (.inl rfl), hs, scoped_append hok.cut (scoped_level hok.cond),
        (deep_excluding hDQ).within (by simpa [cutAt] using hs.declared)⟩
    · have := restore_lt (e ▸ List.mem_append_right _ (.head _)) hN hN'
      obtain ⟨F', hF', hs⟩ := excluding_partner hdep hpl _ _ N' (LevelCtx.restore hok hQ hy hN') (deep_restore hDQ hN') _ F hF
      exact ⟨F', hin _ (.inr ⟨N', hN', hF'⟩), hs⟩
termination_by _ _ ms => sizeOf ms

/-- Each feed of a level and the levels after it, cut at what each condition
depends on, keeps some of one cut as written, and declares each label once, at
any depth. -/
theorem walk_partner {G0 : List Name} {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) :
    ∀ (segs : List (List Match)) (X X' P ms : List Match), LevelCtx G0 X P [] ms →
    Hygiene G0 P [ms ++ segs.flatten] → Deep G0 P [ms ++ segs.flatten] →
    ∀ F ∈ levelFeeds dep (segK dep (fun P => [P]) segs) X P [] ms,
      ∃ F' ∈ levelFeeds .written (segK .written (fun P => [P]) segs) X' P [] ms, Sub F F' ∧ ScopedMatches G0 F ∧ Deep G0 F []
  | segs, X, X', P, ms, h, hy, hD, F, hF => by
    rcases (levelFeeds_mem dep _ X P [] ms F).1 hF with hF | ⟨B, hB, hF⟩
    · obtain ⟨F', hF', hs⟩ := excluding_partner hdep hpl X P ms h (deep_prefix hD) X' F hF
      exact ⟨F', (levelFeeds_mem .written _ X' P [] ms F').2 (.inl hF'), hs⟩
    have hyB := hygiene_comp hy hB
    have hDB := deep_comp hD hB
    have hin : ∀ F', F' ∈ segK .written (fun P => [P]) segs (P ++ B) →
        F' ∈ levelFeeds .written (segK .written (fun P => [P]) segs) X' P [] ms :=
      fun F' hF' => (levelFeeds_mem .written _ X' P [] ms F').2 (.inr ⟨B, hB, hF'⟩)
    obtain ⟨Bs, e, hu, rfl⟩ := (mem_levelComp ms B).1 hB
    have hB' := LevelCtx.steps (rest := []) Bs (by simpa [e] using h) hu
    match segs, hF, hin with
    | [], hF, hin =>
      rw [segK, List.mem_singleton] at hF
      exact ⟨F, hin F (by rw [hF, segK]; exact List.mem_singleton_self _), Sub.refl _, hF ▸ hB'.feed,
        hF ▸ hDB.within (by simp [declaredMatches, Within.refl])⟩
    | ms' :: segs', hF, hin =>
      rw [List.flatten_cons] at hyB hDB
      obtain ⟨F', hF', hs⟩ := walk_partner hdep hpl segs' _ _ _ ms' (hB'.next hyB) hyB hDB F hF
      exact ⟨F', hin F' hF', hs⟩
termination_by segs => segs.length

theorem hasPath_paths (m : Match) : HasPath m.paths ↔ HasPath m := by
  obtain ⟨u, cs⟩ := m; simp [HasPath, Match.paths]

/-- A scoped feed that keeps some of a feed rooted once is rooted once. -/
theorem RootedOnce.of_sub {G0 : List Name} {F F' : List Match} (h : Sub F F') (hs : ScopedMatches G0 F)
    (h' : RootedOnce G0 F') : RootedOnce G0 F :=
  ⟨⟨scoped_paths hs, fun m hm => by
      obtain ⟨m', hm', e⟩ := List.mem_map.1 (h.1.subset (List.mem_map_of_mem hm))
      exact (hasPath_paths m).1 (e ▸ (hasPath_paths m').2 (h'.1.2 m' hm'))⟩,
    h.names.nodup h'.2.1, fun x hx => h'.2.2 x (h.names.subset hx)⟩

/-- **Each feed cut at what its condition depends on, or at what its own
paths need, keeps some of a feed cut as written**, is scoped, and declares
each label once, at any depth, none a given. -/
theorem cut_partner {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) :
    ∀ F ∈ levelFeeds dep (projectionFeeds dep s.projection) [] [] [] s.matchList,
      ∃ F' ∈ levelFeeds .written (projectionFeeds .written s.projection) [] [] [] s.matchList,
        Sub F F' ∧ ScopedMatches (s.given.map (·.name)) F ∧ Deep (s.given.map (·.name)) F [] := fun F hF => by
  obtain ⟨y, hy, hF⟩ := (mem_walk dep s F).1 hF
  have hyg := hygiene_top (hwf _ (segment_descendant hy)) (hd _ (segment_descendant hy))
  obtain ⟨F', hF', hs⟩ := walk_partner hdep hpl y.1 [] [] [] s.matchList (LevelCtx.top hyg) (by simpa using hyg)
    (by simpa using hyg.deep) F hF
  exact ⟨F', (mem_walk .written s F').2 ⟨y, hy, hF'⟩, hs⟩

/-- Cut as written, every feed of a specification is rooted once. -/
theorem walk_rootedOnce {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) :
    ∀ F ∈ levelFeeds .written (projectionFeeds .written s.projection) [] [] [] s.matchList,
      RootedOnce (s.given.map (·.name)) F := fun F hF => by
  obtain ⟨x, hx, hFx⟩ := (mem_walk_false s F).1 hF
  have hdx := mem_descendants hx
  exact levelFeeds_rootedOnce (hwf _ hdx) (hd _ hdx) (hr _ hdx) F hFx

variable {g : Graph} {B : List Fact}

/-- **The dependent cut, or the own-paths cut, covers each descendant**:
under `dependentFeeds_cover`'s hypotheses, givens aside, every descendant has
on `g` the solutions it has on `g ++ B`. -/
theorem cutFeeds_descendants {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    (hf : Fresh g B) {env : Env} (henv : Settled B env)
    (hdel : ∀ id ∈ deliver (buildFeedsBy dep s) (g ++ B) env, Outside B id) :
    ∀ d ∈ s.descendants, ∀ σ, σ ∈ evalMatches g env d.matchList ↔ σ ∈ evalMatches (g ++ B) env d.matchList := by
  have hy0 := segment_descendant (s := s) (by rw [Projection.segments]; exact List.mem_cons_self ..)
  refine feedsBy_descendants hwf hd hf henv (cutInv_cut hdep hpl _ _ _)
    (LevelCtx.top (hygiene_top (hwf _ hy0) (hd _ hy0))) (fun F hF => ?_) hdel
  obtain ⟨F', hF', hsub, hsc, -⟩ := cut_partner hdep hpl hwf hd F hF
  exact (walk_rootedOnce hwf hd hr F' hF').of_sub hsub hsc

/-- The feeds cut at what each condition depends on, or at what its own paths
need, cover the read, under `dependentFeeds_cover`'s hypotheses. -/
theorem cutFeeds_cover {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    (hf : Fresh g B) {env : Env} (henv : Settled B env)
    (hgiv : ∀ l ∈ s.given, g.has env l = true) (hdel : ∀ id ∈ deliver (buildFeedsBy dep s) (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r := by
  have hgivG : ∀ l ∈ s.given, (g ++ B).has env l = true := fun l hl => (has_settled henv l).symm ▸ hgiv l hl
  intro r
  simp only [Specification.Reads, List.all_eq_true.mpr hgiv, List.all_eq_true.mpr hgivG, true_and]
  exact reads_congr _ _ _ (fun x hx => hd _ (mem_descendants hx))
    (fun x hx => cutFeeds_descendants hdep hpl hwf hd hr hf henv hdel _ (mem_descendants hx)) r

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
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r :=
  cutFeeds_cover (by decide) (fun _ h => by cases h) hwf hd hr hf henv hgiv hdel

/-- **The own-paths cut covers the read** (jinaga-spec#165 T16): under
`dependentFeeds_cover`'s hypotheses, for the feeds cut at what each
condition's own paths need (`ownFeeds`). -/
theorem ownFeeds_cover {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    (hf : Fresh g B) {env : Env} (henv : Settled B env)
    (hgiv : ∀ l ∈ s.given, g.has env l = true) (hdel : ∀ id ∈ deliver (ownFeeds s) (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r :=
  cutFeeds_cover (by decide) (fun _ h => by cases h) hwf hd hr hf henv hgiv hdel

/-- **No feed of a tier, cut at what each condition depends on or at what its
own paths need, is a product**: each keeps some of a feed cut as written,
scoped, and so is hooked as that one is (`tierBy_linked`). -/
theorem tierBy_cut_linked {dep : Cutting} (hdep : dep ≠ .written) (hpl : ∀ k, dep ≠ .grant k) {several forks : Bool} {s : Specification}
    (hc : s.TierBy several forks)
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d) :
    ∀ f ∈ buildFeedsBy dep s, Linked (level f.matchList) := fun f hf => by
  refine Hooked.linked ?_
  rw [level, flatten_shape (buildFeedsBy_feedShape dep s f hf), hooked_paths]
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hf).1
  obtain ⟨F', hF', hsub, hsc, -⟩ := cut_partner hdep hpl hwf hd F hF
  exact hooked_of_sub hsub hsc (walk_rootedOnce hwf hd (tierBy_rooted hc) F' hF').2.2 (tierBy_walk_hooked hc F' hF')

/-- **No dependent feed of a tier is a product.** -/
theorem tierBy_dependent_linked {several forks : Bool} {s : Specification} (hc : s.TierBy several forks)
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d) :
    ∀ f ∈ dependentFeeds s, Linked (level f.matchList) := tierBy_cut_linked (by decide) (fun _ h => by cases h) hc hwf hd

/-- **No feed of a tier cut at what each condition's own paths need is a
product** (jinaga-spec#165 T16). -/
theorem tierBy_own_linked {several forks : Bool} {s : Specification} (hc : s.TierBy several forks)
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d) :
    ∀ f ∈ ownFeeds s, Linked (level f.matchList) := tierBy_cut_linked (by decide) (fun _ h => by cases h) hc hwf hd

end JinagaSpec
