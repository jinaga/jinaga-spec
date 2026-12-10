import JinagaSpec.Proofs.DependentFeeds

/-!
# The dependent cut defers what depends on an excluded entity

`dependentFeeds_defer`: a dependent feed that binds a label of a match that
needs `m`, directly or through others, binds it only where each of `m`'s
negative conditions is unwitnessed or has a witness something tries to cancel.

A unit's block (`unitComp`) holds the state of each of the unit's negative
conditions: a filter, or the condition's level and a level of one of its own.
A tuple at which every match of the block holds (`Sat`) passes each condition
(`passes_of_block`). A dependent feed that binds a label of `x` keeps the block
of every unit `x` needs (`walk_closed`): an excluding feed's cut keeps the
blocks of the units its unit needs, and `needed` is closed under needing.
-/
namespace JinagaSpec

variable {G : Graph}

theorem Sub.trans {R Q T : List Match} (h : Sub R Q) (h' : Sub Q T) : Sub R T := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- The walk keeps what each state adds. -/
theorem sub_frag {Q : List Match} (hQ : Q ≠ []) {S : List (List Match × Option (List Match))} {ns f : List Match}
    (hp : (ns, some f) ∈ S) : Sub f (walkQ Q S) := by
  have hs := List.singleton_sublist.2 hp
  have h1 := sublist_flatMap fragOf hs
  have h2 := sublist_flatMap filtOf hs
  simp only [List.flatMap_singleton, fragOf, filtOf] at h1 h2
  rw [Sub, paths_walkQ, ncs_walkQ _ hQ]
  exact ⟨(h1.map _).trans (List.sublist_append_right _ _), h2.trans (List.sublist_append_right _ _)⟩

/-- What a level hands on keeps the level. -/
theorem sub_levelComp {ms B : List Match} (hB : B ∈ levelComp ms) : Sub (level ms) B := by
  obtain ⟨Bs, rfl, hu, rfl⟩ := (mem_levelComp _ B).1 hB
  clear hB
  induction Bs with
  | nil => simpa [level, flatten, flattenMatches] using Sub.refl ([] : List Match)
  | cons p Bs ih =>
    obtain ⟨hist, -, -, e⟩ := (mem_negComp _ _ _).1 (hu p (.head _))
    have h1 : Sub (level [p.1]) p.2 := e ▸ Sub.walkQ (S' := []) (Sub.refl _) (level_ne_nil _) (level_ne_nil _)
      (List.nil_sublist _)
    have := h1.append (ih fun q hq => hu q (.tail _ hq))
    rwa [← level_append] at this

/-- A filter of a feed holds at each tuple at which the feed's matches hold. -/
theorem Sat.filter {τ : Env} {F L : List Match} (hs : Sat G τ F) (h : Condition.existential false L ∈ ncs F) :
    evalMatches G τ L = [] := by
  obtain ⟨m, hm, hc⟩ := List.mem_flatMap.1 h
  simpa [holds] using (hs m hm).2 _ (List.mem_filter.1 hc).1

/-- **A tuple at which a unit's block holds passes each of the unit's negative
conditions**: the block filters it, or holds its level and a level of one of
its own negative conditions. -/
theorem passes_of_block {τ : Env} {S : List Name} {m : Match} {B : List Match} (hsc : ScopedMatches S [m])
    (hB : B ∈ unitComp m) (hs : Sat G τ B) : ∀ ns ∈ negativesOf [m], Passes G τ ns := by
  obtain ⟨hist, e, hw, rfl⟩ := (mem_negComp _ _ _).1 hB
  intro ns hns
  rw [e] at hns
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hns
  have hn := scoped_negativesOf hsc (e ▸ List.mem_map_of_mem hp)
  rcases hw p hp with h | ⟨n, hn', B', hB', h⟩
  · obtain ⟨ns, st⟩ := p; simp only at h; subst h
    refine .inl (hs.filter ?_)
    rw [ncs_walkQ _ (level_ne_nil m)]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hp, by simp [filtOf]⟩)
  · obtain ⟨ns, st⟩ := p; simp only at h hn hn' ⊢; subst h
    have hf := hs.sub (sub_frag (level_ne_nil m) hp)
    obtain ⟨ρ, hρ, aρ⟩ := eval_of_sat (scoped_level hn) (hf.sub (Sub.of_sublist (List.sublist_append_left _ _)))
      fun _ _ => rfl
    obtain ⟨σ, hσ, -⟩ := eval_of_sat (scoped_level (scoped_negativesOf hn hn'))
      ((hf.sub (Sub.of_sublist (List.sublist_append_right _ _))).sub (sub_levelComp hB'))
      fun x hx => (aρ x hx).symm
    exact .inr ⟨ρ, hρ, n, hn', σ, hσ⟩

/-! ## What an excluding feed binds -/

theorem walkCut_states : ∀ (c : Cut) (hist : List (List Match × Option (List Match))),
    (walkCut c hist).base = c.base ∧
      (walkCut c hist).states.map (fun s => (s.2.1, s.2.2)) = c.states.map (fun s => (s.2.1, s.2.2)) ++ hist
  | c, [] => by simp [walkCut]
  | c, p :: hist => by
    obtain ⟨h1, h2⟩ := walkCut_states (c.next p.1 p.2) hist
    simp only [walkCut, List.foldl_cons] at h1 h2 ⊢
    exact ⟨h1, by rw [h2]; simp [Cut.next]⟩

/-- The cut, after some of a unit's conditions are walked, is its base walked
through some of their states. -/
theorem cut_feed (c : Cut) (hc : c.states = []) (hist : List (List Match × Option (List Match))) :
    ∃ L, (∀ p ∈ L, p ∈ hist) ∧ (walkCut c hist).feed = walkQ c.base L := by
  obtain ⟨h1, h2⟩ := walkCut_states c hist
  rw [hc] at h2
  refine ⟨_, fun p hp => ?_, by rw [Cut.feed, fold_state, h1]⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
  have := List.mem_map_of_mem (f := fun s : Name × List Match × Option (List Match) => (s.2.1, s.2.2))
    (List.mem_filter.1 hs).1
  rwa [h2, List.map_nil, List.nil_append] at this

theorem mem_declared_neg {ms n : List Match} (hn : n ∈ negativesOf ms) {y : Name} (hy : y ∈ declaredMatches n) :
    y ∈ declaredMatches ms :=
  mem_within (within_level ms) (List.mem_append_right _ (mem_within (within_negative hn) hy))

theorem mem_declared_level {ms : List Match} {y : Name} (hy : y ∈ names (level ms)) : y ∈ declaredMatches ms :=
  mem_within (within_level ms) (List.mem_append_left _ hy)

/-- What a walked state adds declares only what its condition declares. -/
theorem frag_declared {p : List Match × Option (List Match)} (hp : StateOf p.1 p.2) {y : Name}
    (hy : y ∈ names (fragOf p)) : y ∈ declaredMatches p.1 := by
  obtain ⟨ns, st⟩ := p
  rcases hp with h | ⟨n, hn, B, hB, h⟩ <;> simp only at h <;> subst h
  · simp [fragOf, names] at hy
  · exact mem_within (state_within hn (levelComp_within n B hB))
      (mem_within (names_within_declared _) (by simpa [fragOf] using hy))

/-- **An excluding feed of a level is its context, then the blocks its unit
needs, then what the unit declares.** -/
theorem excluding_prefix : ∀ (X P before ms F : List Match), F ∈ levelFeeds true (fun _ => []) X P before ms →
    ∃ (Bs : List (Match × List Match)) (z : Match) (post R : List Match), ms = Bs.map (·.1) ++ z :: post ∧
      (∀ p ∈ Bs, p.2 ∈ unitComp p.1) ∧
      F = X ++ (P ++ (Bs.map (·.2)).flatten).filter
        (fun x => (declaredMatches (needed z (before ++ Bs.map (·.1)))).contains x.unknown.name) ++ R ∧
      ∀ y ∈ names R, y ∈ declaredMatches [z]
  | X, P, before, ms, F, hF => by
    obtain ⟨Bs, z, post, e, hu, hF⟩ := (mem_levelFeeds_dep _ _ _ _ _).1 hF
    have hne : P ++ (Bs.map (·.2)).flatten ++ level [z] ≠ [] := by simp [level_ne_nil]
    obtain ⟨hist, N, post', en, hw, hF⟩ := (mem_negFeeds_dep _ _ _ hne F).1 hF
    have hN : N ∈ negativesOf [z] := en ▸ List.mem_append_right _ (.head _)
    obtain ⟨L, hL, hfeed⟩ := cut_feed (Cut.unit X (P ++ (Bs.map (·.2)).flatten) (before ++ Bs.map (·.1)) z) rfl hist
    simp only [cutAt, ite_true, hfeed] at hF
    generalize hK : (P ++ (Bs.map (·.2)).flatten).filter
      (fun x => (declaredMatches (needed z (before ++ Bs.map (·.1)))).contains x.unknown.name) = K
    have hbase : walkQ (Cut.unit X (P ++ (Bs.map (·.2)).flatten) (before ++ Bs.map (·.1)) z).base L =
        X ++ K ++ walkQ (level [z]) L := by
      rw [Cut.unit, ← hK]; exact walkQ_append _ _ (level_ne_nil z)
    rw [hbase] at hF
    have hR : ∀ y ∈ names (walkQ (level [z]) L ++ level N), y ∈ declaredMatches [z] := fun y hy => by
      rw [names_append, names_walkQ] at hy
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact mem_declared_level hy
        · rw [names, List.map_flatMap, List.mem_flatMap] at hy
          obtain ⟨p, hp, hy⟩ := hy
          have hph : p ∈ hist := hL p hp
          exact mem_declared_neg (en ▸ List.mem_append_left _ (List.mem_map_of_mem hph)) (frag_declared (hw p hph) hy)
      · exact mem_declared_neg hN (mem_declared_level hy)
    rcases hF with rfl | ⟨N', hN', hF⟩
    · exact ⟨Bs, z, post, walkQ (level [z]) L ++ level N, e, hu, by rw [← hK]; simp only [List.append_assoc], hR⟩
    have : sizeOf N' < sizeOf ms := Nat.lt_of_lt_of_le (Nat.lt_trans (sizeOf_negativesOf _ hN')
      (sizeOf_negativesOf _ hN)) (sizeOf_unit_le (e ▸ List.mem_append_right _ (.head _)))
    obtain ⟨Bs', z', post'', R', e', -, rfl, hR'⟩ := excluding_prefix _ _ _ _ _ hF
    refine ⟨Bs, z, post, _, e, hu, by rw [← hK]; simp only [List.append_assoc]; rfl, fun y hy => ?_⟩
    have hz' : ∀ y ∈ declaredMatches [z'], y ∈ declaredMatches [z] := fun y hy =>
      mem_declared_neg hN (mem_declared_neg hN' (mem_declared.2 ⟨z', by rw [e']; simp, hy⟩))
    simp only [names_append, List.mem_append, List.nil_append] at hy
    rcases hy with hy | hy | hy | hy
    · exact hR y (by rw [names_append]; exact List.mem_append_left _ hy)
    · exact hR y (by rw [names_append]; exact List.mem_append_right _ hy)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨v, hv, hxv⟩ := mem_declared.1 (List.contains_iff_mem.1 (List.mem_filter.1 hx).2)
      exact mem_declared_neg hN (mem_declared_neg hN' (mem_declared.2 ⟨v, by rw [e']; simp [needed_sub hv], hxv⟩))
    · exact hz' y (hR' y hy)
termination_by _ _ _ ms => sizeOf ms

/-! ## A dependent feed keeps the blocks of what it needs -/

/-- In a list without repeats, what comes before a member is one list. -/
theorem before_unique {α : Type} {x : α} : ∀ {a b a' b' : List α}, (a ++ x :: b).Nodup → a ++ x :: b = a' ++ x :: b' →
    a = a'
  | [], _, [], _, _, _ => rfl
  | [], _, y :: a', _, hn, e => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact absurd (by simp) (List.nodup_cons.1 hn).1
  | y :: a, _, [], _, hn, e => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact absurd (by simp) (List.nodup_cons.1 hn).1
  | y :: a, _, y' :: a', _, hn, e => by
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    rw [before_unique (List.nodup_cons.1 hn).2 e]

theorem ReachIn.trans {L : List Match} {z x m : Match} (h1 : ReachIn L z x) (hx : x ∈ L) (h2 : ReachIn L x m) :
    ReachIn L z m := by
  induction h2 with
  | base h => exact .step h1 hx h
  | step _ hy h ih => exact .step ih hy h

/-- **What the unit or a match it needs needs is before the level, or needed by
the unit.** `D` is the matches, `A` those before the level, `L` the level's
before the unit `z`. -/
theorem needs_closed {D A L post : List Match} {z : Match} (hnd : D.Nodup) (hf : NoForward D)
    (eD : D = A ++ L ++ z :: post) {a b c : List Match} {m x : Match} (e : D = a ++ m :: b ++ x :: c)
    (hm : m ∈ needed x (a ++ m :: b)) (hx : x = z ∨ x ∈ needed z L) : m ∈ A ∨ m ∈ needed z L := by
  have r1 : ReachIn D x m := by
    have := ((mem_needed (a ++ m :: b) [] (by simpa [e] using hf) m).1 hm).2; simpa [e] using this
  have key : ReachIn D z m → m ∈ A ++ L → m ∈ A ∨ m ∈ needed z L := fun hr hmem =>
    (List.mem_append.1 hmem).imp id fun hmL => (mem_needed L A (by simpa [eD] using hf) m).2 ⟨hmL, by simpa [eD] using hr⟩
  have hD : D = (a ++ m :: b) ++ x :: c := by simpa using e
  rcases hx with rfl | hx
  · have := before_unique (hD ▸ hnd) (hD.symm.trans eD)
    exact key (by simpa using r1) (this ▸ by simp)
  · obtain ⟨hxL, r2⟩ := (mem_needed L A (by simpa [eD] using hf) x).1 hx
    obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hxL
    have := before_unique (hD ▸ hnd) (hD.symm.trans (by simpa using eD) : _ = (A ++ L1) ++ x :: (L2 ++ z :: post))
    exact key ((by simpa [eD] using r2 : ReachIn D z x).trans (by simp [hD]) r1) (by
      rcases List.mem_append.1 (this ▸ (by simp : m ∈ a ++ m :: b)) with h | h <;> simp [h])

/-- `F` keeps the block of each match that a match whose labels it binds
needs: what `dependentFeeds_defer` asks of a feed of the matches `D`. -/
def KeepsNeeded (D F : List Match) : Prop :=
  ∀ a m b x c, D = a ++ m :: b ++ x :: c → m ∈ needed x (a ++ m :: b) → (∃ y ∈ names (flatten [x]), y ∈ names F) →
    ∃ B ∈ unitComp m, Sub B F

theorem block_of_comp {A P : List Match} (hP : P ∈ levelComp A) {m : Match} (hm : m ∈ A) :
    ∃ B ∈ unitComp m, Sub B P := by
  obtain ⟨Bs, rfl, hu, rfl⟩ := (mem_levelComp _ P).1 hP
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
  exact ⟨p.2, hu p hp, Sub.of_sublist (List.sublist_flatten_of_mem (List.mem_map_of_mem hp))⟩

theorem levelComp_append {A ms P B : List Match} (hP : P ∈ levelComp A) (hB : B ∈ levelComp ms) :
    P ++ B ∈ levelComp (A ++ ms) := by
  obtain ⟨Bs, rfl, hu, rfl⟩ := (mem_levelComp _ P).1 hP
  obtain ⟨Bs', rfl, hu', rfl⟩ := (mem_levelComp _ B).1 hB
  exact (mem_levelComp _ _).2 ⟨Bs ++ Bs', by simp, fun p hp => (List.mem_append.1 hp).elim (hu p) (hu' p), by simp⟩

theorem names_comp {A P : List Match} (hP : P ∈ levelComp A) {y : Name} (hy : y ∈ names P) : y ∈ declaredMatches A :=
  mem_within (levelComp_within A P hP) (mem_within (names_within_declared P) hy)

/-- **Each dependent feed keeps the block of each match that a match whose
labels it binds needs**, and binds only labels its descendant declares: an
excluding feed is the blocks before the level, those of the units its unit
needs, and what the unit declares (`excluding_prefix`). -/
theorem walk_closed : ∀ (segs : List (List Match)) (A P ms : List Match), P ∈ levelComp A →
    (declaredMatches (A ++ ms ++ segs.flatten)).Nodup → NoForward (A ++ ms ++ segs.flatten) →
    ∀ F ∈ levelFeeds true (segK true (fun P => [P]) segs) P P [] ms,
      (∀ y ∈ names F, y ∈ declaredMatches (A ++ ms ++ segs.flatten)) ∧ KeepsNeeded (A ++ ms ++ segs.flatten) F
  | segs, A, P, ms, hP, hnd, hf, F, hF => by
    have hD : ∀ y, y ∈ declaredMatches (A ++ ms) → y ∈ declaredMatches (A ++ ms ++ segs.flatten) := fun y hy => by
      rw [declared_append]; exact List.mem_append_left _ hy
    rcases (levelFeeds_mem true _ P P [] ms F).1 hF with hF | ⟨B, hB, hF⟩
    · obtain ⟨Bs, z, post, R, e, hu, rfl, hR⟩ := excluding_prefix _ _ _ _ _ hF
      simp only [List.nil_append] at hR ⊢
      generalize hK : (P ++ (Bs.map (·.2)).flatten).filter
        (fun x => (declaredMatches (needed z (Bs.map (·.1)))).contains x.unknown.name) = K
      have hKd : ∀ y ∈ names K, ∃ v ∈ needed z (Bs.map (·.1)), y ∈ declaredMatches [v] := fun y hy => by
        rw [← hK] at hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact mem_declared.1 (List.contains_iff_mem.1 (List.mem_filter.1 hx).2)
      have hzms : ∀ v, v = z ∨ v ∈ needed z (Bs.map (·.1)) → v ∈ ms := fun v hv => by
        rcases hv with rfl | hv
        · simp [e]
        · simp [e, needed_sub hv]
      have hmsD : ∀ v ∈ ms, v ∈ A ++ ms ++ segs.flatten := fun v hv => by simp [hv]
      have hyF : ∀ y ∈ names (P ++ K ++ R), y ∈ declaredMatches A ∨
          ∃ v, (v = z ∨ v ∈ needed z (Bs.map (·.1))) ∧ y ∈ declaredMatches [v] := fun y hy => by
        simp only [names_append, List.mem_append] at hy
        rcases hy with (hy | hy) | hy
        · exact .inl (names_comp hP hy)
        · obtain ⟨v, hv, hy⟩ := hKd y hy; exact .inr ⟨v, .inr hv, hy⟩
        · exact .inr ⟨z, .inl rfl, hR y hy⟩
      refine ⟨fun y hy => ?_, fun a m b x c eD hm ⟨y, hyx, hy⟩ => ?_⟩
      · rcases hyF y hy with hy | ⟨v, hv, hy⟩
        · exact hD y (by rw [declared_append]; exact List.mem_append_left _ hy)
        · exact hD y (by rw [declared_append]; exact List.mem_append_right _ (mem_declared.2 ⟨v, hzms v hv, hy⟩))
      have hnd' : (A ++ ms ++ segs.flatten).Nodup :=
        ((names_sublist _).nodup hnd).of_map _ fun _ _ h e => h (e ▸ rfl)
      have hDx : A ++ ms ++ segs.flatten = (a ++ m :: b) ++ x :: c := by simpa using eD
      have hyx : y ∈ declaredMatches [x] := mem_declared_level (by rwa [names_level])
      have hx : x ∈ A ++ ms ++ segs.flatten := by rw [eD]; simp
      have uniq : ∀ v ∈ A ++ ms ++ segs.flatten, y ∈ declaredMatches [v] → v = x := fun v hv hyv =>
        eq_of_nodup_flatMap (declared_flatMap _ ▸ hnd) hv hx hyv hyx
      have hFK : Sub K (P ++ K ++ R) := Sub.of_sublist ((List.sublist_append_right P K).trans (List.sublist_append_left _ R))
      have hFP : Sub P (P ++ K ++ R) := Sub.of_sublist ((List.sublist_append_left P K).trans (List.sublist_append_left _ R))
      have hmA : m ∈ A ∨ m ∈ needed z (Bs.map (·.1)) := by
        rcases hyF y hy with hy | ⟨v, hv, hyv⟩
        · obtain ⟨v, hv, hyv⟩ := mem_declared.1 hy
          obtain rfl := uniq v (by simp [hv]) hyv
          obtain ⟨A1, A2, rfl⟩ := List.append_of_mem hv
          have := before_unique (hDx ▸ hnd') (hDx.symm.trans (by simp) : (a ++ m :: b) ++ v :: c = A1 ++ v :: (A2 ++ ms ++ segs.flatten))
          exact .inl (by rw [← this]; simp)
        · obtain rfl := uniq v (hmsD v (hzms v hv)) hyv
          exact needs_closed hnd' hf (post := post ++ segs.flatten) (by simp [e]) (by simpa using eD) hm hv
      rcases hmA with hmA | hmA
      · obtain ⟨B, hB, hs⟩ := block_of_comp hP hmA
        exact ⟨B, hB, hs.trans hFP⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (needed_sub hmA)
        refine ⟨p.2, hu p hp, Sub.trans (Sub.of_sublist ?_) hFK⟩
        rw [← hK]
        have hsl : p.2.Sublist (P ++ (Bs.map (·.2)).flatten) :=
          (List.sublist_flatten_of_mem (List.mem_map_of_mem hp)).trans (List.sublist_append_right _ _)
        have hall : ∀ w ∈ p.2, (declaredMatches (needed z (Bs.map (·.1)))).contains w.unknown.name = true :=
          fun w hw => List.contains_iff_mem.2 (mem_declared.2 ⟨p.1, hmA, mem_within (within_level _)
            (mem_within (unitComp_within _ _ (hu p hp)).1 (mem_within (names_within_declared _) (List.mem_map_of_mem hw)))⟩)
        have := hsl.filter (fun x => (declaredMatches (needed z (Bs.map (·.1)))).contains x.unknown.name)
        rwa [List.filter_eq_self.2 hall] at this
    · have hPB := levelComp_append hP hB
      match segs, hF with
      | [], hF =>
        rw [segK, List.mem_singleton] at hF; subst hF
        refine ⟨fun y hy => by simpa using names_comp hPB hy, fun a m b x c e _ _ => ?_⟩
        exact block_of_comp hPB (by simp at e; simp [e])
      | ms' :: segs', hF =>
        have e : A ++ ms ++ (ms' :: segs').flatten = A ++ ms ++ ms' ++ segs'.flatten := by simp
        rw [e] at hnd hf ⊢
        exact walk_closed segs' _ _ ms' hPB hnd hf F hF
termination_by segs => segs.length

/-- **The dependent cut defers what depends on an excluded entity.** Each
dependent feed is a feed of some descendant, binding only labels it declares.
And if it binds a label of a top-level match `x` (with its positive conditions
joined) that needs `m`, directly or through others, each of its tuples passes
each of `m`'s negative conditions, with its positive conditions joined: it is
unwitnessed, or has a witness with a fact of one of its own negative
conditions. So a new client is not sent what depends on an entity excluded by
a fact that nothing has tried to cancel, a child specification's facts
included. A feed may join `m` to a match that does not need it, as the read
does: the positional `feeds_defer` does not hold of this cut
(`docs/findings.md`, `dependent-positional-deferral`). -/
theorem dependentFeeds_defer {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (G : Graph) (env : Env) :
    ∀ f ∈ dependentFeeds s, ∃ d ∈ s.descendants, (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b x c, d.matchList = a ++ m :: b ++ x :: c → m ∈ needed x (a ++ m :: b) →
        (∃ y ∈ names (flatten [x]), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns := by
  intro f hf
  obtain ⟨F, hF, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hf).1
  obtain ⟨y, hy, hFy⟩ := (mem_walk true s F).1 hF
  have hdd := segment_descendant hy
  have hw := hwf _ hdd
  have hdl : (declaredMatches (s.matchList ++ y.1.flatten)).Nodup := hd _ hdd
  have hG : ∀ x ∈ names (s.matchList ++ y.1.flatten), x ∉ s.given.map (·.name) := fun x hx =>
    wellNamed_declared _ _ hw.wellNamed x ((names_sublist _).subset hx)
  have hfw := noForward_of_scoped hw.inScope ((names_sublist _).nodup hdl) hG
  obtain ⟨hnames, hk⟩ := walk_closed y.1 [] [] s.matchList (by simp [levelComp]) (by simpa using hdl)
    (by simpa using hfw) F hFy
  obtain ⟨-, -, -, hsc, hD⟩ := dependent_partner hwf hd F hF
  refine ⟨_, hdd, by simpa [asFeed] using hnames, fun a m b x c e hm hyx τ hτ => ?_⟩
  obtain ⟨B, hB, hsub⟩ := hk a m b x c (by simpa using e) hm hyx
  have hs : Sat G τ F := sat_of_eval hsc (nodup_within (names_within_declared F) (by simpa using hD.nodup))
    (fun x hx => hD.ordinary x (by simpa using mem_within (names_within_declared F) hx)) hτ
  have hm : ScopedMatches (scopeAfter (s.given.map (·.name)) a) (m :: (b ++ x :: c)) := by
    have h0 : ScopedMatches (s.given.map (·.name)) (s.matchList ++ y.1.flatten) := hw.inScope
    rw [show s.matchList ++ y.1.flatten = a ++ m :: (b ++ x :: c) by simpa using e] at h0
    exact (scopedMatches_append.1 h0).2
  exact passes_of_block (scoped_head hm) hB (hs.sub hsub)

/-- `dependentFeeds_defer` of the read renamed first, as a port builds its
feeds: each descendant well formed is enough. -/
theorem dependentFeeds_defer_renamed {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (G : Graph) (env : Env) :
    ∀ f ∈ dependentFeeds (withDistinctLabels s), ∃ d ∈ (withDistinctLabels s).descendants,
      (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b x c, d.matchList = a ++ m :: b ++ x :: c → m ∈ needed x (a ++ m :: b) →
        (∃ y ∈ names (flatten [x]), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns :=
  dependentFeeds_defer (withDistinctLabels_descendants_wellFormed hwf) (withDistinctLabels_distinct s) G env

end JinagaSpec
