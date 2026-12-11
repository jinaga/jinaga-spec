import JinagaSpec.Proofs.DependentUnit

/-!
# The dependent cut does not depend on the writing (jinaga-spec#156)

A level and any writing of it (`Corr RM`: its matches, and at every depth
their conditions and the matches of those, each in any order) hand on related
partial feeds (`levelComp_corr`), and emit, cut at what each condition depends
on, related excluding feeds (`exclusions_corr`): each feed of one has a
partner in the other with the same unknowns and path conditions, and the same
existential conditions, each with its matches written again (`LevelRel id`).
-/
namespace JinagaSpec

/-- Carry data attached to each element of `xs` across to `ys`. -/
theorem Corr.transport {α β γ δ : Type} {r : α → β → Prop} {V : α → γ → Prop} {W : β → δ → Prop}
    {T : γ → δ → Prop} {xs : List α} {ys : List β} (h : Corr r xs ys) :
    ∀ (hs : List (α × γ)), hs.map (·.1) = xs → (∀ p ∈ hs, V p.1 p.2) →
      (∀ x ∈ xs, ∀ y ∈ ys, r x y → ∀ a, V x a → ∃ b, W y b ∧ T a b) →
      ∃ hs' : List (β × δ), hs'.map (·.1) = ys ∧ (∀ p ∈ hs', W p.1 p.2) ∧
        Corr (fun p q => r p.1 q.1 ∧ T p.2 q.2) hs hs' := by
  obtain ⟨zs, rfl, h2, h3⟩ := h
  suffices ∀ (zs : List (α × β)) (hs : List (α × γ)), hs.map (·.1) = zs.map (·.1) → (∀ p ∈ hs, V p.1 p.2) →
      (∀ p ∈ zs, r p.1 p.2) → (∀ p ∈ zs, ∀ a, V p.1 a → ∃ b, W p.2 b ∧ T a b) →
      ∃ hs' : List (β × δ), hs'.map (·.1) = zs.map (·.2) ∧ (∀ p ∈ hs', W p.1 p.2) ∧
        Corr (fun p q => r p.1 q.1 ∧ T p.2 q.2) hs hs' by
    intro hs e hV ht
    obtain ⟨hs', e', hW, hc⟩ := this zs hs e hV h3 fun p hp a hv =>
      ht p.1 (List.mem_map_of_mem hp) p.2 (h2.subset (List.mem_map_of_mem hp)) (h3 p hp) a hv
    obtain ⟨ws, hp, hw⟩ := perm_lift (·.1) h2 hs' e'
    exact ⟨ws, hw, fun p hp' => hW p (hp.subset hp'), hc.perm hp.symm⟩
  intro zs
  induction zs with
  | nil => intro hs e; cases hs with
    | nil => exact fun _ _ _ => ⟨[], rfl, nofun, .nil⟩
    | cons => simp at e
  | cons z zs ih =>
    rintro (_ | ⟨p, hs⟩) e hV hr ht
    · simp at e
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨b, hb, hT⟩ := ht z (.head _) p.2 (e.1 ▸ hV p (.head _))
    obtain ⟨hs', e', hW, hc⟩ := ih hs e.2 (fun q hq => hV q (.tail _ hq)) (fun q hq => hr q (.tail _ hq))
      fun q hq => ht q (.tail _ hq)
    refine ⟨(z.2, b) :: hs', by simp [e'], fun q hq => ?_, .cons ⟨e.1 ▸ hr z (.head _), hT⟩ hc⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hb
    · exact hW q hq

/-- Pick an element for each of a list. -/
theorem choose_list {α β : Type} {R : α → β → Prop} : ∀ {L : List α}, (∀ a ∈ L, ∃ b, R a b) →
    ∃ Bs : List (α × β), Bs.map (·.1) = L ∧ ∀ p ∈ Bs, R p.1 p.2
  | [], _ => ⟨[], rfl, nofun⟩
  | a :: L, h => by
    obtain ⟨b, hb⟩ := h a (.head _)
    obtain ⟨Bs, e, hB⟩ := choose_list fun a' ha' => h a' (.tail _ ha')
    exact ⟨(a, b) :: Bs, by simp [e], fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ hb) (hB p)⟩

/-- Feeds made of related blocks are related. -/
theorem levelRel_blocks {F F' : List Match} {Bl Bl' : List (List Match)} (hF : ∀ x, x ∈ F ↔ ∃ b ∈ Bl, x ∈ b)
    (hF' : ∀ x, x ∈ F' ↔ ∃ b ∈ Bl', x ∈ b) (h : Both (LevelRel id) Bl Bl') : LevelRel id F F' := by
  have hp : ∀ {F : List Match} {Bl : List (List Match)}, (∀ x, x ∈ F ↔ ∃ b ∈ Bl, x ∈ b) →
      ∀ y, y ∈ F.map Match.paths ↔ y ∈ Bl.flatMap (·.map Match.paths) := fun {F Bl} hF y => by
    simp only [List.mem_map, List.mem_flatMap, hF]
    exact ⟨fun ⟨x, ⟨b, hb, hx⟩, e⟩ => ⟨b, hb, x, hx, e⟩, fun ⟨b, hb, x, hx, e⟩ => ⟨x, ⟨b, hb, hx⟩, e⟩⟩
  have hc : ∀ {F : List Match} {Bl : List (List Match)}, (∀ x, x ∈ F ↔ ∃ b ∈ Bl, x ∈ b) →
      ∀ c, c ∈ ncs F ↔ c ∈ Bl.flatMap ncs := fun {F Bl} hF c => by
    simp only [ncs, List.mem_flatMap, hF]
    exact ⟨fun ⟨x, ⟨b, hb, hx⟩, e⟩ => ⟨b, hb, x, hx, e⟩, fun ⟨b, hb, x, hx, e⟩ => ⟨x, ⟨b, hb, hx⟩, e⟩⟩
  rw [levelRel_iff]
  exact ⟨(h.flatMap fun _ _ hr => (levelRel_iff.1 hr).1).congr (hp hF) (hp hF'),
    (h.flatMap fun _ _ hr => (levelRel_iff.1 hr).2).congr (hc hF) (hc hF')⟩

theorem levelRel_flatten {Bl Bl' : List (List Match)} (h : Both (LevelRel id) Bl Bl') :
    LevelRel id Bl.flatten Bl'.flatten :=
  levelRel_blocks (fun _ => List.mem_flatten) (fun _ => List.mem_flatten) h

/-! ## What a level hands on -/

theorem sizeOf_unit_le : ∀ {ms : List Match} {m : Match}, m ∈ ms → sizeOf [m] ≤ sizeOf ms
  | m' :: rest, m, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; cases rest <;> simp <;> omega
    · have := sizeOf_unit_le h; simp at this ⊢; omega

/-- A restoration's level is smaller than the level of the unit it restores. -/
theorem restore_lt {ms N N' : List Match} {m : Match} (hm : m ∈ ms) (hN : N ∈ negativesOf [m])
    (hN' : N' ∈ negativesOf N) : sizeOf N' < sizeOf ms :=
  Nat.lt_of_lt_of_le (negativesOf_lt hN hN') (sizeOf_unit_le hm)

/-- A state of a condition, and its partner's. -/
theorem negatives_corr {ms ms' : List Match} (h : Corr RM ms ms') : Corr (Corr RM) (negativesOf ms) (negativesOf ms') :=
  (corr_flatten h).flatMap fun _ _ hr => hr.negatives

mutual
  /-- **A level written again hands on related partial feeds.** -/
  theorem levelComp_corr : ∀ (ms ms' : List Match), Corr RM ms ms' → ∀ B ∈ levelComp ms, ∃ B' ∈ levelComp ms', LevelRel id B B'
    | ms, ms', h, B, hB => by
      obtain ⟨Bs, e, hu, rfl⟩ := (mem_levelComp ms B).1 hB
      obtain ⟨Bs', e', hu', hc⟩ := h.transport (W := fun m' B' => B' ∈ unitComp m') (T := LevelRel id) Bs e.symm hu
        fun m hm m' _ hr B hB => have : sizeOf [m] < sizeOf ms + 1 := Nat.lt_succ_of_le (sizeOf_unit_le hm)
          unitComp_corr m m' hr B hB
      exact ⟨_, (mem_levelComp ms' _).2 ⟨Bs', e'.symm, hu', rfl⟩,
        levelRel_flatten ((hc.map (s := LevelRel id) fun _ _ h => h.2).both)⟩
  termination_by ms => (sizeOf ms, 1)
  decreasing_by exact Prod.Lex.right' _ (sizeOf_unit_le hm) (by omega)

  theorem unitComp_corr : ∀ (m m' : Match), RM m m' → ∀ B ∈ unitComp m, ∃ B' ∈ unitComp m', LevelRel id B B'
    | m, m', h, B, hB => by
      obtain ⟨hist, e, hw, rfl⟩ := (mem_negComp _ _ _).1 hB
      obtain ⟨hist', e', hw', hc⟩ := (negatives_corr (Corr.cons h .nil)).transport (W := StateOf) (T := StT)
        hist e.symm hw fun ns hns ns' _ hr st hst =>
          have : sizeOf ns < sizeOf [m] := sizeOf_negativesOf _ hns
          state_corr ns ns' hr st hst
      exact ⟨walkQ (level [m']) hist', (mem_negComp _ _ _).2 ⟨hist', e'.symm, hw', rfl⟩,
        walkQ_rel (level_ne_nil m) (level_ne_nil m') (levelRel_of_corr (corr_level (.cons h .nil)))
          (hc.both.mono fun _ _ h => h)⟩
  termination_by m => (sizeOf [m], 0)
  decreasing_by exact Prod.Lex.left _ _ this

  /-- A condition written again can be walked in a related state. -/
  theorem state_corr : ∀ (ns ns' : List Match), Corr RM ns ns' → ∀ st, StateOf ns st → ∃ st', StateOf ns' st' ∧ StT st st'
    | ns, ns', hr, st, hst => by
      rcases hst with rfl | ⟨n, hn', B, hB, rfl⟩
      · exact ⟨none, .inl rfl, .inl ⟨rfl, rfl⟩⟩
      · obtain ⟨n', hn'', hrn⟩ := (negatives_corr hr).both.1 n hn'
        have : sizeOf n < sizeOf ns := sizeOf_negativesOf _ hn'
        obtain ⟨B', hB', hrB⟩ := levelComp_corr n n' hrn B hB
        exact ⟨some (level ns' ++ B'), .inr ⟨n', hn'', B', hB', rfl⟩,
          .inr ⟨_, _, rfl, rfl, (levelRel_of_corr (corr_level hr)).append hrB⟩⟩
  termination_by ns => (sizeOf ns, 2)
  decreasing_by exact Prod.Lex.left _ _ this
end

/-! ## What a walk hands on keeps the walk's hygiene -/

theorem Within.flatMap {α : Type} {f g : α → List Name} : ∀ {L : List α}, (∀ a ∈ L, Within (f a) (g a)) →
    Within (L.flatMap f) (L.flatMap g)
  | [], _ => Within.refl _
  | a :: L, h => by simpa using (h a (.head _)).append (Within.flatMap fun b hb => h b (.tail _ hb))

theorem names_within_declared (F : List Match) : Within (names F) (declaredMatches F) :=
  fun x => (names_sublist F).count_le x

/-- A match with only path conditions declares only its own label. -/
theorem declared_paths : ∀ L : List Match, declaredMatches (L.map Match.paths) = names (L.map Match.paths)
  | [] => by simp [declaredMatches, names]
  | .mk u cs :: L => by
    have : ∀ cs : List Condition, declaredConditions (cs.filter (·.isPath)) = [] := fun cs => by
      induction cs with
      | nil => simp [declaredConditions]
      | cons c cs ih => cases c <;> simp_all [Condition.isPath, declaredConditions]
    simp [Match.paths, declaredMatches, names, this, declared_paths L]

theorem declared_level (ms : List Match) : declaredMatches (level ms) = names (level ms) := declared_paths _

/-- What a state adds declares only labels its condition declares. -/
def StateWithin (p : List Match × Option (List Match)) : Prop :=
  ∀ f, p.2 = some f → Within (declaredMatches f) (declaredMatches p.1)

theorem declared_addLast (ns : List Match) : ∀ Q : List Match,
    Within (declaredMatches (addLast (.existential false ns) Q)) (declaredMatches Q ++ declaredMatches ns)
  | [] => fun x => by simp [addLast, declaredMatches]
  | [.mk u cs] => fun x => by
    simp [addLast, Match.addCondition, declaredMatches, declaredConditions_append, declaredConditions]
  | m :: m' :: Q => fun x => by
    have := declared_addLast ns (m' :: Q) x
    rw [show addLast _ (m :: m' :: Q) = [m] ++ addLast (.existential false ns) (m' :: Q) from rfl,
      show m :: m' :: Q = [m] ++ (m' :: Q) from rfl, declared_append, declared_append]
    simp only [List.count_append] at this ⊢; omega

theorem walkQ_within : ∀ (Q : List Match) (hist : List (List Match × Option (List Match))), (∀ p ∈ hist, StateWithin p) →
    Within (declaredMatches (walkQ Q hist)) (declaredMatches Q ++ hist.flatMap (declaredMatches ·.1)) ∧
      ∀ x ∈ names Q, x ∈ names (walkQ Q hist)
  | Q, [], _ => ⟨by simpa [walkQ] using Within.refl _, fun _ h => by simpa [walkQ] using h⟩
  | Q, (ns, none) :: hist, hw => by
    obtain ⟨h1, h2⟩ := walkQ_within (addLast (.existential false (level ns)) Q) hist fun p hp => hw p (.tail _ hp)
    simp only [walkQ, List.foldl_cons, Cut.applyState, names_addLast] at h1 h2 ⊢
    refine ⟨h1.trans fun x => ?_, h2⟩
    have := declared_addLast (level ns) Q x; have := within_level ns x
    rw [declared_level] at *
    simp only [List.flatMap_cons, List.count_append] at *; omega
  | Q, (ns, some f) :: hist, hw => by
    obtain ⟨h1, h2⟩ := walkQ_within (Q ++ f) hist fun p hp => hw p (.tail _ hp)
    have hf := hw _ (.head _) f rfl
    simp only [walkQ, List.foldl_cons, Cut.applyState, names_append, declared_append] at h1 h2 ⊢
    refine ⟨h1.trans fun x => ?_, fun x hx => h2 x (List.mem_append_left _ hx)⟩
    have := hf x
    simp only [List.flatMap_cons, List.count_append] at this ⊢; omega

theorem state_within {ns n B : List Match} (hn : n ∈ negativesOf ns) (hB : Within (declaredMatches B) (declaredMatches n)) :
    Within (declaredMatches (level ns ++ B)) (declaredMatches ns) := by
  rw [declared_append, declared_level]
  exact (Within.append_left _ (hB.trans (within_negative hn))).trans (within_level ns)

theorem declared_flatMap : ∀ ms : List Match, declaredMatches ms = ms.flatMap fun m => declaredMatches [m]
  | [] => by simp [declaredMatches]
  | m :: ms => by rw [show m :: ms = [m] ++ ms from rfl, declared_append, declared_flatMap ms]; simp

theorem declared_flatten (L : List (List Match)) : declaredMatches L.flatten = L.flatMap declaredMatches := by
  induction L with
  | nil => simp [declaredMatches]
  | cons p L ih => simp [declared_append, ih]

mutual
  /-- What a level hands on declares only labels it declares. -/
  theorem levelComp_within : ∀ (ms B : List Match), B ∈ levelComp ms → Within (declaredMatches B) (declaredMatches ms)
    | ms, B, hB => by
      obtain ⟨Bs, e, hu, rfl⟩ := (mem_levelComp _ B).1 hB
      rw [e, declared_flatten, declared_flatMap, List.flatMap_map, List.flatMap_map]
      exact Within.flatMap fun p hp =>
        have : sizeOf [p.1] ≤ sizeOf ms := sizeOf_unit_le (e ▸ List.mem_map_of_mem hp)
        (unitComp_within p.1 p.2 (hu p hp)).1.trans (within_level _)
  termination_by ms => (sizeOf ms, 1)
  decreasing_by exact Prod.Lex.right' _ this (by omega)

  /-- What a unit hands on declares its level's labels, and labels its
  negative conditions declare. -/
  theorem unitComp_within : ∀ (m : Match) (B : List Match), B ∈ unitComp m →
      Within (declaredMatches B) (names (level [m]) ++ (negativesOf [m]).flatMap declaredMatches) ∧
        ∀ x ∈ names (level [m]), x ∈ names B
    | m, B, hB => by
      obtain ⟨hist, e, hw, rfl⟩ := (mem_negComp _ _ _).1 hB
      have := walkQ_within (level [m]) hist fun p hp f hf => by
        rcases hw p hp with h | ⟨n, hn, B', hB', h⟩
        · rw [h] at hf; cases hf
        · rw [h] at hf; cases hf
          have : sizeOf n < sizeOf [m] := Nat.lt_trans (sizeOf_negativesOf _ hn)
            (sizeOf_negativesOf _ (e ▸ List.mem_map_of_mem hp))
          exact state_within hn (levelComp_within n B' hB')
      rw [e, List.flatMap_map, ← declared_level]; exact ⟨this.1, fun x hx => this.2 x (by rwa [← declared_level])⟩
  termination_by m => (sizeOf [m], 0)
  decreasing_by exact Prod.Lex.left _ _ this
end

/-- The units before `m` handed on keep the walk's hygiene. -/
theorem hygiene_units {G0 : List Name} {rest : List Match} :
    ∀ (P : List Match) (Bs : List (Match × List Match)), (∀ p ∈ Bs, p.2 ∈ unitComp p.1) →
      Hygiene G0 P [Bs.map (·.1) ++ rest] → Hygiene G0 (P ++ (Bs.map (·.2)).flatten) [rest]
  | P, [], _, h => by simpa using h
  | P, (u, B) :: Bs, hu, h => by
    obtain ⟨hw, hg⟩ := unitComp_within u B (hu _ (.head _))
    have h' := hygiene_rest (Q1 := P ++ B) h (by
      rw [names_append, names_append, List.append_assoc]; exact Within.append_left _ ((names_within_declared B).trans hw))
      (fun x hx => by
        rw [names_append] at hx ⊢
        exact (List.mem_append.1 hx).elim (List.mem_append_left _) fun hx => List.mem_append_right _ (hg x hx))
    simpa [List.append_assoc] using hygiene_units (P ++ B) Bs (fun p hp => hu p (.tail _ hp)) h'

/-- The conditions walked keep the walk's hygiene. -/
theorem hygiene_hist {G0 : List Name} {rest : List (List Match)} :
    ∀ (Q : List Match) (hist : List (List Match × Option (List Match))), Walked hist →
      Hygiene G0 Q (hist.map (·.1) ++ rest) → Hygiene G0 (walkQ Q hist) rest
  | Q, [], _, h => by simpa [walkQ] using h
  | Q, (ns, st) :: hist, hw, h => by
    have h' : Hygiene G0 (Cut.applyState Q (ns, st)) (hist.map (·.1) ++ rest) := by
      have h0 : StateOf ns st := hw _ (.head _)
      rcases h0 with rfl | ⟨n, hn, B, hB, rfl⟩
      · exact hygiene_filter h
      · refine hygiene_after_restore h hn ?_ fun x hx => ?_
        · simp only [Cut.applyState, names_append, List.append_assoc]
          exact Within.append_left _ (Within.append_left _ ((names_within_declared B).trans (levelComp_within n B hB)))
        · simp only [Cut.applyState, names_append, List.mem_append]; exact .inl hx
    exact hygiene_hist _ hist (fun p hp => hw p (.tail _ hp)) h'

/-! ## The cut of a unit's condition -/

theorem unitComp_nonempty (m : Match) : ∃ B, B ∈ unitComp m :=
  ⟨_, (mem_negComp _ _ _).2 ⟨(negativesOf [m]).map (·, none), by simp [Function.comp_def], fun p hp => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; exact .inl rfl, rfl⟩⟩

theorem walkCut_eq : ∀ (c : Cut) (hist : List (List Match × Option (List Match))), hist.length ≤ c.holders.length →
    walkCut c hist = ⟨c.base, c.holders.drop hist.length,
      c.states ++ (c.holders.zip hist).map (fun z => (z.1.1, z.2.1, z.2.2)), c.host, c.baseOf⟩
  | c, [], _ => by simp [walkCut]
  | ⟨base, [], states, _, _⟩, _ :: _, hl => by simp at hl
  | ⟨base, h :: H, states, host, baseOf⟩, p :: hist, hl => by
    have ih := walkCut_eq ⟨base, H, states ++ [(h.1, p.1, p.2)], host, baseOf⟩ hist (by simpa using hl)
    simp only [walkCut, List.foldl_cons, Cut.next, List.headD_cons, List.tail_cons] at ih ⊢
    rw [ih]; simp

theorem fold_state : ∀ (b : List Match) (L : List (Name × List Match × Option (List Match))),
    L.foldl Cut.state b = walkQ b (L.map fun s => (s.2.1, s.2.2))
  | _, [] => rfl
  | _, (_, _, none) :: L => fold_state _ L
  | _, (_, _, some _) :: L => fold_state _ L

/-- Pair the conditions walked with their entries. -/
theorem pair_up : ∀ (T1 : List ((Name × List Name) × List Match)) (hist : List (List Match × Option (List Match))),
    T1.map (·.2) = hist.map (·.1) → ∃ hs1 : List (((Name × List Name) × List Match) × Option (List Match)),
      hs1.map (·.1) = T1 ∧ hs1.map (fun q => (q.1.2, q.2)) = hist
  | [], [], _ => ⟨[], rfl, rfl⟩
  | t :: T1, p :: hist, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨hs1, h1, h2⟩ := pair_up T1 hist e.2
    exact ⟨(t, p.2) :: hs1, by simp [h1], by simp [h2, e.1]⟩
  | [], _ :: _, e | _ :: _, [], e => by simp at e

/-- **The states a unit's cut holds at a condition**: those of the conditions
walked before it, on a match it depends on. -/
theorem unit_kept {X P before : List Match} {m : Match} {T1 T2 : List ((Name × List Name) × List Match)}
    {t : (Name × List Name) × List Match} (ht : unitTrips [m] = T1 ++ t :: T2)
    (hs1 : List (((Name × List Name) × List Match) × Option (List Match))) (h1 : hs1.map (·.1) = T1) :
    let c := walkCut (Cut.unit X P before m) (hs1.map fun q => (q.1.2, q.2))
    c.states.filter (fun s => (c.holders.headD ("", [])).2.contains s.1) =
      (hs1.filter fun q => t.1.2.contains q.1.1.1).map (fun q => (q.1.1.1, q.1.2, q.2)) ∧
    c.host = m ∧ c.baseOf = (Cut.unit X P before m).baseOf := by
  have hh : (Cut.unit X P before m).holders = (T1 ++ t :: T2).map (·.1) := by rw [Cut.unit, holdersOf_eq, ht]
  have hs : (Cut.unit X P before m).states = [] := rfl
  have hm : (Cut.unit X P before m).host = m := rfl
  generalize Cut.unit X P before m = c at hh hs hm ⊢
  rw [walkCut_eq _ _ (by rw [hh]; simp [← h1])]
  have hz : ∀ (hs1 : List (((Name × List Name) × List Match) × Option (List Match))) (R : List (Name × List Name)),
      ((hs1.map (·.1.1)) ++ R).zip (hs1.map fun q => (q.1.2, q.2)) = hs1.map fun q => (q.1.1, (q.1.2, q.2)) := by
    intro hs1 R; induction hs1 with
    | nil => simp
    | cons q hs1 ih => simp [ih]
  simp only [hh, hs, hm, List.nil_append, ← h1, List.length_map, List.map_append, List.map_map]
  rw [List.drop_left' (by simp)]
  simp only [List.map_cons, List.headD_cons]
  rw [show (Prod.fst ∘ Prod.fst : _ → Name × List Name) = (·.1.1) from rfl, hz]
  simp [List.filter_map, Function.comp_def]

/-- **The excluding feed at a unit's condition**: the cut's base, then the
state of each condition walked before it on a match it depends on. -/
theorem unit_feed {X P before : List Match} {m : Match} {T1 T2 : List ((Name × List Name) × List Match)}
    {t : (Name × List Name) × List Match} (ht : unitTrips [m] = T1 ++ t :: T2)
    (hs1 : List (((Name × List Name) × List Match) × Option (List Match))) (h1 : hs1.map (·.1) = T1) :
    (walkCut (Cut.unit X P before m) (hs1.map fun q => (q.1.2, q.2))).feed =
      walkQ (Cut.unit X P before m).base ((hs1.filter fun q => t.1.2.contains q.1.1.1).map fun q => (q.1.2, q.2)) := by
  have hb : (walkCut (Cut.unit X P before m) (hs1.map fun q => (q.1.2, q.2))).base = (Cut.unit X P before m).base := by
    rw [walkCut_eq _ _ (by rw [Cut.unit, holdersOf_eq, ht]; simp [← h1])]
  rw [Cut.feed, (unit_kept ht hs1 h1).1, hb, fold_state, List.map_map]; rfl

/-- **The excluding feed at a unit's condition, cut at what its own paths
need**: the base at what the unit's paths, the condition and the conditions
whose states it holds need, then those states. -/
theorem unit_ownFeed {X P before : List Match} {m : Match} {T1 T2 : List ((Name × List Name) × List Match)}
    {t : (Name × List Name) × List Match} (ht : unitTrips [m] = T1 ++ t :: T2)
    (hs1 : List (((Name × List Name) × List Match) × Option (List Match))) (h1 : hs1.map (·.1) = T1) (N : List Match) :
    (walkCut (Cut.unit X P before m) (hs1.map fun q => (q.1.2, q.2))).ownFeed N =
      walkQ ((Cut.unit X P before m).baseOf (Cut.seed m (N :: (hs1.filter fun q => t.1.2.contains q.1.1.1).map (·.1.2))))
        ((hs1.filter fun q => t.1.2.contains q.1.1.1).map fun q => (q.1.2, q.2)) := by
  obtain ⟨hk, hm, hb⟩ := unit_kept (X := X) (P := P) (before := before) ht hs1 h1
  rw [Cut.ownFeed]; simp only [hk, hm, hb, fold_state, List.map_map]; rfl

/-! ## The excluding feeds of a level written again -/

theorem head_of_hyg {G0 : List Name} {P : List Match} {m : Match} {post : List Match} (h : Hygiene G0 P [m :: post]) :
    ScopedMatches (G0 ++ names P) [m] ∧ Distinct (G0 ++ names P) [m] := by
  have hd := distinct_of_hygieneN h (.head _)
  have hsc := h.inScope _ (.head _)
  obtain ⟨u, cs⟩ := m
  rw [Distinct, show Match.mk u cs :: post = [.mk u cs] ++ post from rfl, declared_append] at hd
  exact ⟨⟨hsc.1, trivial⟩, (List.nodup_append.1 hd.1).1, fun x hx => hd.2 x (List.mem_append_left _ hx)⟩

theorem name_declared (u : Match) : u.unknown.name ∈ declaredMatches [u] := by
  obtain ⟨u, cs⟩ := u; simp [declaredMatches]

theorem distinct_prefix {S : List Name} {a b : List Match} (h : Distinct S (a ++ b)) : Distinct S a := by
  rw [Distinct, declared_append] at h
  exact ⟨(List.nodup_append.1 h.1).1, fun x hx => h.2 x (List.mem_append_left _ hx)⟩

/-- Whether the unit `x` needs `y`, of the matches `pre` before it. -/
abbrev keep (x : Match) (pre : List Match) (y : Match) : Bool := (declaredMatches (needed x pre)).contains y.unknown.name

/-- A match before `m` is needed exactly when `m`'s needed matches declare its label. -/
theorem keep_iff {m u : Match} {pre : List Match} (hnd : (declaredMatches pre).Nodup) (hu : u ∈ pre) :
    keep m pre u ↔ u ∈ needed m pre := by
  rw [List.contains_iff_mem, mem_declared]
  refine ⟨fun ⟨v, hv, hx⟩ => ?_, fun h => ⟨u, h, name_declared u⟩⟩
  exact (eq_of_nodup_flatMap (declared_flatMap pre ▸ hnd) hu (needed_sub hv) (name_declared u) hx) ▸ hv

/-- Filtering blocks by a test each block's matches share with its unit keeps
the blocks of the units that pass. -/
theorem filter_blocks (k : Match → Bool) : ∀ Bs : List (Match × List Match), (∀ p ∈ Bs, ∀ x ∈ p.2, k x = k p.1) →
    (Bs.map (·.2)).flatten.filter k = ((Bs.filter (k ·.1)).map (·.2)).flatten
  | [], _ => rfl
  | (u, B) :: Bs, h => by
    simp only [List.map_cons, List.flatten_cons, List.filter_append, List.filter_cons,
      filter_blocks k Bs fun p hp => h p (.tail _ hp)]
    by_cases hk : k u = true
    · rw [List.filter_eq_self.2 fun x hx => (h _ (.head _) x hx).trans hk]; simp [hk]
    · rw [List.filter_eq_nil_iff.2 fun x hx hx' => hk ((h _ (.head _) x hx).symm.trans hx')]; simp [hk]

/-- **What a unit's cut keeps of the partial feed before it**: the blocks the
units it needs handed on, in order. -/
theorem keep_eq {G0 : List Name} {P : List Match} {Bs : List (Match × List Match)} {m x : Match} {post : List Match}
    (h : Hygiene G0 P [Bs.map (·.1) ++ m :: post]) (hu : ∀ p ∈ Bs, p.2 ∈ unitComp p.1) :
    (P ++ (Bs.map (·.2)).flatten).filter (keep x (Bs.map (·.1))) =
      ((Bs.filter fun p => keep x (Bs.map (·.1)) p.1).map (·.2)).flatten := by
  have hn := h.nodup
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, declared_append] at hn
  have hpre := (List.nodup_append.1 (List.nodup_append.1 hn).2.1).1
  rw [List.filter_append, List.filter_eq_nil_iff.2 fun x hx hc => by
    rw [List.contains_iff_mem] at hc
    obtain ⟨v, hv, hxv⟩ := mem_declared.1 hc
    exact (List.nodup_append.1 hn).2.2 _ (List.mem_map_of_mem hx) _
      (List.mem_append_left _ (mem_declared.2 ⟨v, needed_sub hv, hxv⟩)) rfl, List.nil_append]
  refine filter_blocks _ Bs fun p hp x hx => Bool.eq_iff_iff.2 ?_
  have hp1 := List.mem_map_of_mem (f := (·.1)) hp
  have hxp : x.unknown.name ∈ declaredMatches [p.1] :=
    mem_of_count_le (((names_within_declared _).trans (unitComp_within _ _ (hu p hp)).1).trans (within_level _))
      (List.mem_map_of_mem hx)
  rw [keep_iff hpre hp1, List.contains_iff_mem, mem_declared]
  exact ⟨fun ⟨v, hv, hxv⟩ => (eq_of_nodup_flatMap (declared_flatMap _ ▸ hpre) hp1 (needed_sub hv) hxp hxv) ▸ hv,
    fun h => ⟨_, h, hxp⟩⟩

/-- The states of a unit's conditions walked up to `t`, carried to a match it
corresponds to: `t` and those after it unwalked. -/
theorem trips_transport {m m' : Match} {S S' : List Name} (hr : RM m m')
    (hS : ScopedMatches S [m] ∧ Distinct S [m]) (hS' : ScopedMatches S' [m'] ∧ Distinct S' [m'])
    {hs1 : List (Trip × Option (List Match))} {t : Trip} {T2 : List Trip}
    (ht : unitTrips [m] = hs1.map (·.1) ++ t :: T2) (hw : Walked (hs1.map fun q => (q.1.2, q.2))) :
    ∃ hs' : List (Trip × Option (List Match)), hs'.map (·.1) = unitTrips [m'] ∧ (∀ p ∈ hs', StateOf p.1.2 p.2) ∧
      Corr (fun p q => TR p.1 q.1 ∧ StT p.2 q.2) (hs1 ++ (t, none) :: T2.map (·, none)) hs' :=
  (trips_corr (.cons hr .nil) hS.1 hS.2 hS'.1 hS'.2).transport
    (W := fun t' st' => StateOf t'.2 st') (T := StT) (hs1 ++ (t, none) :: T2.map (·, none))
    (by simp [ht, Function.comp_def])
    (fun p hp => by
      rcases List.mem_append.1 hp with hp | hp
      · exact hw _ (List.mem_map_of_mem hp)
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact .inl rfl
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hp; exact .inl rfl)
    fun _ _ _ _ htr st hst => state_corr _ _ htr.2.2 st hst

/-- **A level written again emits related excluding feeds**, cut at what each
condition depends on: each feed of one has a partner in the other. -/
theorem exclusions_corr : ∀ (ms ms' X X' P P' : List Match) (G0 G0' : List Name), Corr RM ms ms' →
    Hygiene G0 P [ms] → Hygiene G0' P' [ms'] → LevelRel id X X' → ∀ F ∈ levelFeeds .dependent (fun _ => []) X P [] ms,
      ∃ F' ∈ levelFeeds .dependent (fun _ => []) X' P' [] ms', LevelRel id F F'
  | ms, ms', X, X', P, P', G0, G0', h, hy, hy', hX, F, hF => by
    obtain ⟨Bs, m, post, e, hu, hF⟩ := (mem_levelFeeds_dep _ _ _ _ _).1 hF
    simp only [List.nil_append] at hF
    have hm : m ∈ ms := e ▸ List.mem_append_right _ (.head _)
    obtain ⟨m', hm', hr⟩ := h.both.1 m hm
    obtain ⟨pre', post', e'⟩ := List.append_of_mem hm'
    have hd := distinct_of_hygieneN hy (.head _); have hd' := distinct_of_hygieneN hy' (.head _)
    have hsc := hy.inScope _ (.head _); have hsc' := hy'.inScope _ (.head _)
    have hf := noForward_of_distinct hsc hd; have hf' := noForward_of_distinct hsc' hd'
    have hn := (names_sublist ms).nodup hd.1; have hn' := (names_sublist ms').nodup hd'.1
    -- what the units before `m'` hand on: a partner for each block before `m`
    have hBn : (Bs.map fun p => p.1.unknown.name).Nodup := by
      rw [e, names, List.map_append] at hn; simpa [List.map_map, Function.comp_def] using (List.nodup_append.1 hn).1
    obtain ⟨Bs', eB', hR⟩ := choose_list (R := fun u' B' => B' ∈ unitComp u' ∧ ∀ p ∈ Bs, RM p.1 u' → LevelRel id p.2 B')
      (L := pre') fun u' _ => by
        by_cases hx : ∃ p ∈ Bs, RM p.1 u'
        · obtain ⟨p, hp, hpu⟩ := hx
          obtain ⟨B', hB', hrB⟩ := unitComp_corr _ _ hpu _ (hu p hp)
          refine ⟨B', hB', fun q hq hqu => ?_⟩
          rw [inj_of_nodup_map hBn hq hp ((hqu.unknown).trans hpu.unknown.symm ▸ rfl)]
          exact hrB
        · obtain ⟨B', hB'⟩ := unitComp_nonempty u'
          exact ⟨B', hB', fun p hp hpu => (hx ⟨p, hp, hpu⟩).elim⟩
    have e'' : ms' = Bs'.map (·.1) ++ m' :: post' := eB' ▸ e'
    have hyB := hygiene_units P Bs hu (e ▸ hy)
    have hyB' := hygiene_units P' Bs' (fun p hp => (hR p hp).1) (e'' ▸ hy')
    -- the walk of `m`'s conditions, and its partner's
    have hQ : P ++ (Bs.map (·.2)).flatten ++ level [m] ≠ [] := by simp [level_ne_nil]
    obtain ⟨hist, ns, npost, en, hw, hF⟩ := (mem_negFeeds_dep _ _ _ hQ F).1 hF
    rw [negativesOf_eq, List.map_eq_append_iff] at en
    obtain ⟨T1, T2', ht, eT1, eT2⟩ := en
    obtain ⟨t, T2, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 eT2
    obtain ⟨hs1, h1, rfl⟩ := pair_up T1 hist eT1
    have hS := head_of_hyg hyB; have hS' := head_of_hyg hyB'
    have hpre := (distinct_prefix (e ▸ hd)).1; have hpre' := (distinct_prefix (e'' ▸ hd')).1
    obtain ⟨hs', ehs', hW', hc⟩ := trips_transport hr hS hS' (h1 ▸ ht) hw
    obtain ⟨q, hq, htq, hst⟩ := hc.both.1 (t, none) (by simp)
    have hq2 : q.2 = none := by rcases hst with ⟨-, h⟩ | ⟨_, _, h, -⟩ <;> simp_all
    obtain ⟨H1, H2, rfl⟩ := List.append_of_mem hq
    have ht' : unitTrips [m'] = H1.map (·.1) ++ q.1 :: H2.map (·.1) := by rw [← ehs']; simp
    have en' : negativesOf [m'] = (H1.map fun q => (q.1.2, q.2)).map (·.1) ++ q.1.2 :: (H2.map (·.1)).map (·.2) := by
      rw [negativesOf_eq, ht']; simp [Function.comp_def]
    have hw' : Walked (H1.map fun q => (q.1.2, q.2)) := fun p hp => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp; exact hW' r (List.mem_append_left _ hr)
    -- the cuts' feeds at `t` and at its partner
    have hcut : LevelRel id ((walkCut (Cut.unit X (P ++ (Bs.map (·.2)).flatten) (Bs.map (·.1)) m)
          (hs1.map fun q => (q.1.2, q.2))).feed ++ level t.2)
        ((walkCut (Cut.unit X' (P' ++ (Bs'.map (·.2)).flatten) (Bs'.map (·.1)) m') (H1.map fun q => (q.1.2, q.2))).feed
          ++ level q.1.2) := by
      refine LevelRel.append ?_ (levelRel_of_corr (corr_level htq.2.2))
      rw [unit_feed ht hs1 h1, unit_feed ht' H1 rfl]
      have hf1 : hs1.filter (fun r => t.1.2.contains r.1.1.1) =
          (hs1 ++ (t, none) :: T2.map (·, none)).filter (fun r => t.1.2.contains r.1.1.1) :=
        (filter_prior (A := hs1) (b := (t, none)) hS.2.1 (by simp [ht, h1, Function.comp_def])).symm
      rw [hf1, ← filter_prior hS'.2.1 ehs']
      refine walkQ_rel (by simp [Cut.unit, level_ne_nil]) (by simp [Cut.unit, level_ne_nil]) ?_
        ((hc.filter fun r r' hrr => by
          rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, hrr.1.1, htq.2.1]).map (s := StRel)
            fun r r' hrr => ⟨hrr.1.2.2, hrr.2⟩).both
      refine (hX.append (levelRel_blocks (fun _ => by rw [keep_eq (e ▸ hy) hu, List.mem_flatten])
        (fun _ => by rw [keep_eq (e'' ▸ hy') fun p hp => (hR p hp).1, List.mem_flatten])
        ⟨fun b hb => ?_, fun b' hb' => ?_⟩)).append (levelRel_of_corr (corr_level (.cons hr .nil)))
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
        obtain ⟨hp, hk⟩ := List.mem_filter.1 hp
        have hneed := (keep_iff hpre (List.mem_map_of_mem hp)).1 hk
        obtain ⟨u', hu', hru⟩ := h.both.1 p.1 (e ▸ List.mem_append_left _ (List.mem_map_of_mem hp))
        have hneed' := needed_corr_imp h hr e e'' hf hf' hn hneed hu' hru
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 (needed_sub hneed')
        exact ⟨p'.2, List.mem_map_of_mem (List.mem_filter.2 ⟨hp', (keep_iff hpre' (List.mem_map_of_mem hp')).2 hneed'⟩),
          (hR p' hp').2 p hp hru⟩
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hb'
        obtain ⟨hp', hk'⟩ := List.mem_filter.1 hp'
        have hneed' := (keep_iff hpre' (List.mem_map_of_mem hp')).1 hk'
        obtain ⟨u, hu, hru⟩ := h.both.2 p'.1 (e'' ▸ List.mem_append_left _ (List.mem_map_of_mem hp'))
        have hneed := needed_corr_imp h.rmSymm (rm_symm _ _ hr) e'' e hf' hf hn' hneed' hu (rm_symm _ _ hru)
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (needed_sub hneed)
        exact ⟨p.2, List.mem_map_of_mem (List.mem_filter.2 ⟨hp, (keep_iff hpre (List.mem_map_of_mem hp)).2 hneed⟩),
          (hR p' hp').2 p hp hru⟩
    rcases hF with rfl | ⟨n, hn, hF⟩
    · exact ⟨_, (mem_levelFeeds_dep _ _ _ _ _).2 ⟨Bs', m', post', e'', fun p hp => (hR p hp).1,
        (mem_negFeeds_dep _ _ _ (by simp [level_ne_nil]) _).2 ⟨_, _, _, by simpa using en', hw', .inl rfl⟩⟩, hcut⟩
    · obtain ⟨n', hn'', hrn⟩ := (negatives_corr htq.2.2).both.1 n hn
      have enm : negativesOf [m] = (hs1.map fun q => (q.1.2, q.2)).map (·.1) ++ t.2 :: T2.map (·.2) := by
        rw [negativesOf_eq, ht, List.map_append, eT1]; rfl
      have hyN := hygiene_restore (hygiene_hist _ _ hw (enm ▸ hygiene_unit hyB)) hn
      have hyN' := hygiene_restore (hygiene_hist _ _ hw' (en' ▸ hygiene_unit hyB')) hn''
      have := restore_lt hm (by rw [enm]; simp) hn
      obtain ⟨F', hF', hrF⟩ := exclusions_corr n n' _ _ _ _ G0 G0' hrn hyN hyN' hcut F hF
      exact ⟨F', (mem_levelFeeds_dep _ _ _ _ _).2 ⟨Bs', m', post', e'', fun p hp => (hR p hp).1,
        (mem_negFeeds_dep _ _ _ (by simp [level_ne_nil]) _).2 ⟨_, _, _, by simpa using en', hw', .inr ⟨n', hn'', hF'⟩⟩⟩, hrF⟩
termination_by ms => sizeOf ms

/-! ## The dependent feeds of a specification written again -/

theorem reorders_corr {ms ms' : List Match} : (∃ l, ReordersMatches ms l ∧ l.Perm ms') ↔ Corr RM ms ms' :=
  (corr_iff_reorders reordersMatches_iff).symm

mutual
  theorem reordersProjection_symm : ∀ p p', ReordersProjection p p' → ReordersProjection p' p
    | .fact _, .fact _, h => by simp only [ReordersProjection] at h ⊢; exact h.symm
    | .composite cs, .composite cs', h => by
      simp only [ReordersProjection] at h ⊢; exact reordersComponents_symm cs cs' h
    | .fact _, .composite _, h | .composite _, .fact _, h => by simp [ReordersProjection] at h

  theorem reordersComponents_symm : ∀ cs cs', ReordersComponents cs cs' → ReordersComponents cs' cs
    | [], [], _ => by simp [ReordersComponents]
    | [], c :: _, h | c :: _, [], h => by cases c <;> simp [ReordersComponents] at h
    | c :: cs, c' :: cs', h => by
      cases c <;> cases c' <;> simp only [ReordersComponents] at h ⊢ <;>
        first
        | exact h.elim
        | exact ⟨h.1.symm, reordersComponents_symm cs cs' h.2⟩
        | exact ⟨h.1.symm, reorders_corr.2 (reorders_corr.1 h.2.1).rmSymm,
            reordersProjection_symm _ _ h.2.2.1, reordersComponents_symm cs cs' h.2.2.2⟩
end

/-- A child specification of a projection written again, and its partner. -/
theorem children_rel : ∀ (cs cs' : List Component), ReordersComponents cs cs' →
    ∀ c ∈ (Projection.composite cs).children, ∃ c' ∈ (Projection.composite cs').children,
      Corr RM c.1 c'.1 ∧ ReordersProjection c.2 c'.2
  | [], [], _, c, hc => by simp [Projection.children] at hc
  | [], c :: _, h, _, _ | c :: _, [], h, _, _ => by cases c <;> simp [ReordersComponents] at h
  | a :: cs, a' :: cs', h, c, hc => by
    have ih : ∀ c ∈ (Projection.composite cs).children, ∃ c' ∈ (Projection.composite (a' :: cs')).children,
        Corr RM c.1 c'.1 ∧ ReordersProjection c.2 c'.2 := fun c hc => by
      have h' : ReordersComponents cs cs' := by
        cases a <;> cases a' <;> simp only [ReordersComponents] at h <;> first | exact h.elim | exact h.2 | exact h.2.2.2
      obtain ⟨c', hc', hr⟩ := children_rel cs cs' h' c hc
      refine ⟨c', ?_, hr⟩
      simp only [Projection.children, List.filterMap_cons] at hc' ⊢; split <;> simp_all
    cases a with
    | specification n ms p =>
      cases a' with
      | specification n' ms' p' =>
        simp only [ReordersComponents] at h
        simp only [Projection.children, List.filterMap_cons, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ⟨(ms', p'), by simp [Projection.children], reorders_corr.1 h.2.1, h.2.2.1⟩
        · exact ih c hc
      | _ => simp [ReordersComponents] at h
    | _ => exact ih c hc

/-- A level's feeds, and its partner's, related when the continuations are. -/
theorem levelFeeds_corr {k k' : List Match → List (List Match)} {ms ms' X X' P P' : List Match} {G0 G0' : List Name}
    (h : Corr RM ms ms') (hy : Hygiene G0 P [ms]) (hy' : Hygiene G0' P' [ms']) (hX : LevelRel id X X')
    (hk : ∀ B ∈ levelComp ms, ∀ B' ∈ levelComp ms', LevelRel id B B' →
      ∀ F ∈ k (P ++ B), ∃ F' ∈ k' (P' ++ B'), LevelRel id F F') :
    ∀ F ∈ levelFeeds .dependent k X P [] ms, ∃ F' ∈ levelFeeds .dependent k' X' P' [] ms', LevelRel id F F' := fun F hF => by
  rcases (levelFeeds_mem .dependent k X P [] ms F).1 hF with hF | ⟨B, hB, hF⟩
  · obtain ⟨F', hF', hr⟩ := exclusions_corr ms ms' X X' P P' G0 G0' h hy hy' hX F hF
    exact ⟨F', (levelFeeds_mem .dependent k' X' P' [] ms' F').2 (.inl hF'), hr⟩
  · obtain ⟨B', hB', hrB⟩ := levelComp_corr ms ms' h B hB
    obtain ⟨F', hF', hr⟩ := hk B hB B' hB' hrB F hF
    exact ⟨F', (levelFeeds_mem .dependent k' X' P' [] ms' F').2 (.inr ⟨B', hB', hF'⟩), hr⟩

theorem hygiene_comp {G0 : List Name} {P ms rest B : List Match} (h : Hygiene G0 P [ms ++ rest]) (hB : B ∈ levelComp ms) :
    Hygiene G0 (P ++ B) [rest] := by
  obtain ⟨Bs, rfl, hu, rfl⟩ := (mem_levelComp ms B).1 hB
  exact hygiene_units P Bs hu h

/-! ## Labels declared at any depth -/

/-- Every label the partial feed and its pending conditions declare, at any
depth (in a filter's level too), is declared once, and none is a given. -/
structure Deep (G0 : List Name) (Q : List Match) (negs : List (List Match)) : Prop where
  nodup : (declaredMatches Q ++ negs.flatMap declaredMatches).Nodup
  ordinary : ∀ x ∈ declaredMatches Q ++ negs.flatMap declaredMatches, x ∉ G0

theorem Deep.within {G0 : List Name} {Q Q' : List Match} {negs negs' : List (List Match)} (h : Deep G0 Q negs)
    (hw : Within (declaredMatches Q' ++ negs'.flatMap declaredMatches) (declaredMatches Q ++ negs.flatMap declaredMatches)) :
    Deep G0 Q' negs' :=
  ⟨nodup_within hw h.nodup, fun x hx => h.ordinary x (mem_within hw hx)⟩

theorem Hygiene.deep {G0 : List Name} {negs : List (List Match)} (h : Hygiene G0 [] negs) : Deep G0 [] negs :=
  ⟨by simpa [names, declaredMatches] using h.nodup, fun x hx => h.ordinary x (by simpa [names, declaredMatches] using hx)⟩

theorem deep_units {G0 : List Name} {rest : List Match} (P : List Match) (Bs : List (Match × List Match))
    (hu : ∀ p ∈ Bs, p.2 ∈ unitComp p.1) (h : Deep G0 P [Bs.map (·.1) ++ rest]) :
    Deep G0 (P ++ (Bs.map (·.2)).flatten) [rest] := h.within fun x => by
  have hb : Within (declaredMatches (Bs.map (·.2)).flatten) (declaredMatches (Bs.map (·.1))) := by
    rw [declared_flatten, declared_flatMap, List.flatMap_map, List.flatMap_map]
    exact Within.flatMap fun p hp => (unitComp_within p.1 p.2 (hu p hp)).1.trans (within_level _)
  have := hb x
  simp only [declared_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append] at *; omega

theorem deep_comp {G0 : List Name} {P ms rest B : List Match} (h : Deep G0 P [ms ++ rest]) (hB : B ∈ levelComp ms) :
    Deep G0 (P ++ B) [rest] := by
  obtain ⟨Bs, rfl, hu, rfl⟩ := (mem_levelComp ms B).1 hB
  exact deep_units P Bs hu h

theorem deep_unit {G0 : List Name} {P : List Match} {m : Match} {rest : List Match} (h : Deep G0 P [m :: rest]) :
    Deep G0 (P ++ level [m]) (negativesOf [m]) := h.within fun x => by
  have := within_level [m] x; have := declared_cons m rest x
  simp only [declared_append, declared_level, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append] at *; omega

theorem deep_hist {G0 : List Name} {rest : List (List Match)} (Q : List Match)
    (hist : List (List Match × Option (List Match))) (hw : Walked hist) (h : Deep G0 Q (hist.map (·.1) ++ rest)) :
    Deep G0 (walkQ Q hist) rest := h.within fun x => by
  have := (walkQ_within Q hist fun p hp f hf => by
    rcases hw p hp with h | ⟨n, hn, B, hB, h⟩
    · rw [h] at hf; cases hf
    · rw [h] at hf; cases hf; exact state_within hn (levelComp_within n B hB)).1 x
  simp only [List.flatMap_append, List.flatMap_map, List.count_append] at *; omega

theorem deep_restore {G0 : List Name} {Q N N' : List Match} {post : List (List Match)} (h : Deep G0 Q (N :: post))
    (hN' : N' ∈ negativesOf N) : Deep G0 (Q ++ level N) [N'] := h.within fun x => by
  have := within_level N x; have := within_negative hN' x
  simp only [declared_append, declared_level, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append] at *; omega

/-- The excluding feed cut as written at a condition binds each label once, at any depth. -/
theorem deep_excluding {G0 : List Name} {Q N : List Match} {post : List (List Match)} (h : Deep G0 Q (N :: post)) :
    Deep G0 (Q ++ level N) [] := h.within fun x => by
  have := within_level N x
  simp only [declared_append, declared_level, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append] at *; omega

theorem deep_prefix {G0 : List Name} {P ms L : List Match} (h : Deep G0 P [ms ++ L]) : Deep G0 P [ms] :=
  h.within fun x => by simp [declared_append, List.count_append]

/-- **A projection written again has related feeds**, after related partial feeds. -/
theorem projectionFeeds_corr : ∀ (p p' : Projection) (P P' : List Match) (G0 G0' : List Name), ReordersProjection p p' →
    LevelRel id P P' → (∀ x ∈ p.paths, Hygiene G0 P [x.1]) → (∀ x ∈ p'.paths, Hygiene G0' P' [x.1]) →
    ∀ F ∈ projectionFeeds .dependent p P, ∃ F' ∈ projectionFeeds .dependent p' P', LevelRel id F F'
  | p, p', P, P', G0, G0', hr, hP, hy, hy', F, hF => by
    rw [projectionFeeds] at hF
    simp only [List.mem_cons, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hF
    rcases hF with rfl | ⟨c, hc, hF⟩
    · exact ⟨P', by rw [projectionFeeds]; exact .head _, hP⟩
    obtain ⟨c', hc', hrc, hrp⟩ : ∃ c' ∈ p'.children, Corr RM c.1 c'.1 ∧ ReordersProjection c.2 c'.2 := by
      cases p <;> cases p' <;> simp only [ReordersProjection] at hr
      · simp [Projection.children] at hc
      all_goals first | exact hr.elim | exact children_rel _ _ hr c hc
    have := Projection.sizeOf_children hc
    have hyc : ∀ y ∈ c.2.paths, Hygiene G0 P [c.1 ++ y.1] := fun y hy0 =>
      hy _ (mem_paths.2 (.inr ⟨c, hc, y, hy0, rfl⟩))
    have hyc' : ∀ y ∈ c'.2.paths, Hygiene G0' P' [c'.1 ++ y.1] := fun y hy0 =>
      hy' _ (mem_paths.2 (.inr ⟨c', hc', y, hy0, rfl⟩))
    obtain ⟨F', hF', hrF⟩ := levelFeeds_corr (k := projectionFeeds .dependent c.2) (k' := projectionFeeds .dependent c'.2) hrc
      (by simpa using hyc _ (mem_paths.2 (.inl rfl))) (by simpa using hyc' _ (mem_paths.2 (.inl rfl))) hP
      (fun B hB B' _ hrB => projectionFeeds_corr c.2 c'.2 (P ++ B) (P' ++ B') G0 G0' hrp (hP.append hrB)
        (fun y hy0 => hygiene_comp (hyc y hy0) hB) (fun y hy0 => hygiene_comp (hyc' y hy0) ‹_›)) F hF
    exact ⟨F', by
      rw [projectionFeeds]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨⟨c', hc'⟩, List.mem_attach _ _, hF'⟩), hrF⟩
termination_by p => sizeOf p

end JinagaSpec
