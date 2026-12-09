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
      have hn := negatives_corr (Corr.cons h .nil)
      obtain ⟨hist', e', hw', hc⟩ := hn.transport (W := StateOf) (T := fun st st' =>
        st = none ∧ st' = none ∨ ∃ f f', st = some f ∧ st' = some f' ∧ LevelRel id f f') hist e.symm hw
        fun ns hns ns' _ hr st hst => by
          rcases hst with rfl | ⟨n, hn', B, hB, rfl⟩
          · exact ⟨none, .inl rfl, .inl ⟨rfl, rfl⟩⟩
          · obtain ⟨n', hn'', hrn⟩ := (negatives_corr hr).both.1 n hn'
            have : sizeOf n < sizeOf [m] := Nat.lt_trans (sizeOf_negativesOf _ hn') (sizeOf_negativesOf _ hns)
            obtain ⟨B', hB', hrB⟩ := levelComp_corr n n' hrn B hB
            exact ⟨some (level ns' ++ B'), .inr ⟨n', hn'', B', hB', rfl⟩,
              .inr ⟨_, _, rfl, rfl, (levelRel_of_corr (corr_level hr)).append hrB⟩⟩
      exact ⟨walkQ (level [m']) hist', (mem_negComp _ _ _).2 ⟨hist', e'.symm, hw', rfl⟩,
        walkQ_rel (level_ne_nil m) (level_ne_nil m') (levelRel_of_corr (corr_level (.cons h .nil)))
          (hc.both.mono fun _ _ h => h)⟩
  termination_by m => (sizeOf [m], 0)
  decreasing_by exact Prod.Lex.left _ _ this
end

/-! ## What a walk hands on keeps the walk's hygiene -/

theorem Within.flatMap {α : Type} {f g : α → List Name} : ∀ {L : List α}, (∀ a ∈ L, Within (f a) (g a)) →
    Within (L.flatMap f) (L.flatMap g)
  | [], _ => Within.refl _
  | a :: L, h => by simpa using (h a (.head _)).append (Within.flatMap fun b hb => h b (.tail _ hb))

/-- What a state adds names only labels its condition declares. -/
def StateWithin (p : List Match × Option (List Match)) : Prop :=
  ∀ f, p.2 = some f → Within (names f) (declaredMatches p.1)

theorem walkQ_within : ∀ (Q : List Match) (hist : List (List Match × Option (List Match))), (∀ p ∈ hist, StateWithin p) →
    Within (names (walkQ Q hist)) (names Q ++ hist.flatMap (declaredMatches ·.1)) ∧ ∀ x ∈ names Q, x ∈ names (walkQ Q hist)
  | Q, [], _ => ⟨by simpa [walkQ] using Within.refl _, fun _ h => by simpa [walkQ] using h⟩
  | Q, (ns, none) :: hist, hw => by
    obtain ⟨h1, h2⟩ := walkQ_within (addLast (.existential false (level ns)) Q) hist fun p hp => hw p (.tail _ hp)
    simp only [walkQ, List.foldl_cons, Cut.applyState, names_addLast] at h1 h2 ⊢
    refine ⟨h1.trans fun x => ?_, h2⟩
    simp only [List.flatMap_cons, List.count_append]; omega
  | Q, (ns, some f) :: hist, hw => by
    obtain ⟨h1, h2⟩ := walkQ_within (Q ++ f) hist fun p hp => hw p (.tail _ hp)
    have hf := hw _ (.head _) f rfl
    simp only [walkQ, List.foldl_cons, Cut.applyState, names_append] at h1 h2 ⊢
    refine ⟨h1.trans fun x => ?_, fun x hx => h2 x (List.mem_append_left _ hx)⟩
    have := hf x
    simp only [List.flatMap_cons, List.count_append] at this ⊢; omega

theorem state_within {ns n B : List Match} (hn : n ∈ negativesOf ns) (hB : Within (names B) (declaredMatches n)) :
    Within (names (level ns ++ B)) (declaredMatches ns) := by
  rw [names_append]
  exact (Within.append_left _ (hB.trans (within_negative hn))).trans (within_level ns)

theorem declared_units (Bs : List (Match × List Match)) :
    declaredMatches (Bs.map (·.1)) = Bs.flatMap fun p => declaredMatches [p.1] := by
  induction Bs with
  | nil => simp [declaredMatches]
  | cons p Bs ih =>
    rw [List.map_cons, show p.1 :: Bs.map (·.1) = [p.1] ++ Bs.map (·.1) from rfl, declared_append, ih]; simp

theorem names_flatten_units (Bs : List (Match × List Match)) :
    names (Bs.map (·.2)).flatten = Bs.flatMap fun p => names p.2 := by
  induction Bs with
  | nil => rfl
  | cons p Bs ih => simp [names_append, ih]

mutual
  /-- What a level hands on names only labels it declares. -/
  theorem levelComp_within : ∀ (ms B : List Match), B ∈ levelComp ms → Within (names B) (declaredMatches ms)
    | ms, B, hB => by
      obtain ⟨Bs, e, hu, rfl⟩ := (mem_levelComp _ B).1 hB
      rw [e, declared_units, names_flatten_units]
      exact Within.flatMap fun p hp =>
        have : sizeOf [p.1] ≤ sizeOf ms := sizeOf_unit_le (e ▸ List.mem_map_of_mem hp)
        (unitComp_within p.1 p.2 (hu p hp)).1.trans (within_level _)
  termination_by ms => (sizeOf ms, 1)
  decreasing_by exact Prod.Lex.right' _ this (by omega)

  /-- What a unit hands on names its level's labels, and labels its negative
  conditions declare. -/
  theorem unitComp_within : ∀ (m : Match) (B : List Match), B ∈ unitComp m →
      Within (names B) (names (level [m]) ++ (negativesOf [m]).flatMap declaredMatches) ∧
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
      rw [e, List.flatMap_map]; exact this
  termination_by m => (sizeOf [m], 0)
  decreasing_by exact Prod.Lex.left _ _ this
end

/-- The units before `m` handed on keep the walk's hygiene. -/
theorem hygiene_units {G0 : List Name} {m : Match} {post : List Match} :
    ∀ (P : List Match) (Bs : List (Match × List Match)), (∀ p ∈ Bs, p.2 ∈ unitComp p.1) →
      Hygiene G0 P [Bs.map (·.1) ++ m :: post] → Hygiene G0 (P ++ (Bs.map (·.2)).flatten) [m :: post]
  | P, [], _, h => by simpa using h
  | P, (u, B) :: Bs, hu, h => by
    obtain ⟨hw, hg⟩ := unitComp_within u B (hu _ (.head _))
    have h' := hygiene_rest (Q1 := P ++ B) h (by rw [names_append, names_append, List.append_assoc]; exact Within.append_left _ hw)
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
          exact Within.append_left _ (Within.append_left _ (levelComp_within n B hB))
        · simp only [Cut.applyState, names_append, List.mem_append]; exact .inl hx
    exact hygiene_hist _ hist (fun p hp => hw p (.tail _ hp)) h'

/-! ## The cut of a unit's condition -/

theorem unitComp_nonempty (m : Match) : ∃ B, B ∈ unitComp m :=
  ⟨_, (mem_negComp _ _ _).2 ⟨(negativesOf [m]).map (·, none), by simp [Function.comp_def], fun p hp => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; exact .inl rfl, rfl⟩⟩

theorem walkCut_eq : ∀ (c : Cut) (hist : List (List Match × Option (List Match))), hist.length ≤ c.holders.length →
    walkCut c hist = ⟨c.base, c.holders.drop hist.length,
      c.states ++ (c.holders.zip hist).map fun z => (z.1.1, z.2.1, z.2.2)⟩
  | c, [], _ => by simp [walkCut]
  | ⟨base, [], states⟩, _ :: _, hl => by simp at hl
  | ⟨base, h :: H, states⟩, p :: hist, hl => by
    have ih := walkCut_eq ⟨base, H, states ++ [(h.1, p.1, p.2)]⟩ hist (by simpa using hl)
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

/-- **The excluding feed at a unit's condition**: the cut's base, then the
state of each condition walked before it on a match it depends on. -/
theorem unit_feed {X P before : List Match} {m : Match} {T1 T2 : List ((Name × List Name) × List Match)}
    {t : (Name × List Name) × List Match} (ht : unitTrips [m] = T1 ++ t :: T2)
    (hs1 : List (((Name × List Name) × List Match) × Option (List Match))) (h1 : hs1.map (·.1) = T1) :
    (walkCut (Cut.unit X P before m) (hs1.map fun q => (q.1.2, q.2))).feed =
      walkQ (Cut.unit X P before m).base ((hs1.filter fun q => t.1.2.contains q.1.1.1).map fun q => (q.1.2, q.2)) := by
  have hh : (Cut.unit X P before m).holders = (T1 ++ t :: T2).map (·.1) := by rw [Cut.unit, holdersOf_eq, ht]
  have hs : (Cut.unit X P before m).states = [] := rfl
  generalize Cut.unit X P before m = c at hh hs ⊢
  rw [walkCut_eq _ _ (by rw [hh]; simp [← h1])]
  have hz : ∀ (hs1 : List (((Name × List Name) × List Match) × Option (List Match))) (R : List (Name × List Name)),
      ((hs1.map (·.1.1)) ++ R).zip (hs1.map fun q => (q.1.2, q.2)) = hs1.map fun q => (q.1.1, (q.1.2, q.2)) := by
    intro hs1 R; induction hs1 with
    | nil => simp
    | cons q hs1 ih => simp [ih]
  simp only [Cut.feed, hh, hs, List.nil_append, ← h1, List.length_map, List.map_append, List.map_map]
  rw [List.drop_left' (by simp)]
  simp only [List.map_cons, List.headD_cons]
  rw [show (Prod.fst ∘ Prod.fst : _ → Name × List Name) = (·.1.1) from rfl, hz, fold_state]
  simp [List.filter_map, Function.comp_def]

end JinagaSpec
