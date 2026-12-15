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

`dependentFeeds_defer_hosted`: of a hosted read, each condition's first match
joining the match it is written on (`Hosted`, decided by `isHostedDeep`), with
only the givens bound, the positional statement `feeds_defer` makes of
`buildFeeds`. A feed that binds a label of `m` keeps `m`'s block
(`dependentFeeds_keeps`); one that binds none leaves `m`'s level unbound, so
each of `m`'s conditions has no witness. A tier's read is hosted
(`tierBy_hosted`). Of a read that is not hosted, or with another label bound,
the positional statement can fail of this cut (`dependent-positional-deferral`,
whose archive joins the folder rather than its host;
`dependent-positional-deferral-bound`).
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
    (walkCut c hist).host = c.host ∧ (walkCut c hist).baseOf = c.baseOf ∧
      (walkCut c hist).states.map (fun s => (s.2.1, s.2.2)) = c.states.map (fun s => (s.2.1, s.2.2)) ++ hist
  | c, [] => by simp [walkCut]
  | c, p :: hist => by
    obtain ⟨h0, h1, h2⟩ := walkCut_states (c.next p.1 p.2) hist
    simp only [walkCut, List.foldl_cons] at h0 h1 h2 ⊢
    exact ⟨h0, h1, by rw [h2]; simp [Cut.next]⟩

/-- The cut, after some of a unit's conditions are walked, is its base at a
seed walked through some of their states. -/
theorem cut_feedAt (c : Cut) (hc : c.states = []) (hist : List (List Match × Option (List Match))) (seed : Match) :
    ∃ L, (∀ p ∈ L, p ∈ hist) ∧ (walkCut c hist).feedAt seed = walkQ (c.baseOf seed) L := by
  obtain ⟨-, h1, h2⟩ := walkCut_states c hist
  rw [hc] at h2
  refine ⟨_, fun p hp => ?_, by rw [Cut.feedAt, fold_state, h1]⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
  have := List.mem_map_of_mem (f := fun s : Name × List Match × Option (List Match) => (s.2.1, s.2.2))
    (List.mem_filter.1 hs).1
  rwa [h2, List.map_nil, List.nil_append] at this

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

/-- **An excluding feed of a level is its context, then the blocks its seed
needs, then what the unit declares**, cut at what its condition depends on
(the seed its unit) or at what its own paths need. -/
theorem excluding_prefix {dep : Cutting} (hdep : dep ≠ .written) : ∀ (X P before ms F : List Match),
    F ∈ levelFeeds dep (fun _ => []) X P before ms →
    ∃ (Bs : List (Match × List Match)) (z S : Match) (post R : List Match), ms = Bs.map (·.1) ++ z :: post ∧
      (∀ p ∈ Bs, p.2 ∈ unitComp p.1) ∧ (dep = .dependent → S = z) ∧
      F = X ++ (P ++ (Bs.map (·.2)).flatten).filter (keepBy (needed S (dep.hostsOf (before ++ Bs.map (·.1))))) ++ R ∧
      ∀ y ∈ names R, y ∈ declaredMatches [z]
  | X, P, before, ms, F, hF => by
    obtain ⟨Bs, z, post, e, hu, hF⟩ := (mem_levelFeeds_dep _ _ _ _ _).1 hF
    have hne : P ++ (Bs.map (·.2)).flatten ++ level [z] ≠ [] := by simp [level_ne_nil]
    obtain ⟨hist, N, post', en, hw, hF⟩ := (mem_negFeeds_dep _ _ _ hne F).1 hF
    have hN : N ∈ negativesOf [z] := en ▸ List.mem_append_right _ (.head _)
    rw [cutAt_seedOf hdep, (walkCut_states _ _).1] at hF
    generalize hSd : dep.seedOf _ _ = S at hF
    have hSz : dep = .dependent → S = z := by rintro rfl; exact hSd.symm
    obtain ⟨L, hL, hfeed⟩ := cut_feedAt (Cut.unit dep.purges X (P ++ (Bs.map (·.2)).flatten) (dep.hostsOf (before ++ Bs.map (·.1))) z
      (dep.hostOf (before ++ Bs.map (·.1)) z)) rfl hist S
    rw [hfeed] at hF
    generalize hK : (P ++ (Bs.map (·.2)).flatten).filter (keepBy (needed S (dep.hostsOf (before ++ Bs.map (·.1))))) = K
    have hbase : walkQ ((Cut.unit dep.purges X (P ++ (Bs.map (·.2)).flatten) (dep.hostsOf (before ++ Bs.map (·.1))) z
        (dep.hostOf (before ++ Bs.map (·.1)) z)).baseOf S) L =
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
    · exact ⟨Bs, z, S, post, walkQ (level [z]) L ++ level N, e, hu, hSz, by rw [← hK]; simp only [List.append_assoc], hR⟩
    have := restore_lt (e ▸ List.mem_append_right _ (.head _)) hN hN'
    obtain ⟨Bs', z', S', post'', R', e', -, -, rfl, hR'⟩ := excluding_prefix hdep _ _ _ _ _ hF
    refine ⟨Bs, z, S, post, _, e, hu, hSz, by rw [← hK]; simp only [List.append_assoc]; rfl, fun y hy => ?_⟩
    have hz' : ∀ y ∈ declaredMatches [z'], y ∈ declaredMatches [z] := fun y hy =>
      mem_declared_neg hN (mem_declared_neg hN' (mem_declared.2 ⟨z', by rw [e']; simp, hy⟩))
    simp only [names_append, List.mem_append, List.nil_append] at hy
    rcases hy with hy | hy | hy | hy
    · exact hR y (by rw [names_append]; exact List.mem_append_left _ hy)
    · exact hR y (by rw [names_append]; exact List.mem_append_right _ hy)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨v, hv, hxv⟩ := mem_declared.1 (List.contains_iff_mem.1 (List.mem_filter.1 hx).2)
      have hx' := mem_declared.2 ⟨v, needed_sub hv, hxv⟩
      rw [declared_hostsOf] at hx'
      exact mem_declared_neg hN (mem_declared_neg hN' (by rw [e', declared_append]; exact List.mem_append_left _ hx'))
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

/-- `F` keeps the block of each match `m` before a match `x` whose labels it
binds, when `F` binds a label of `m` itself or, cut at what each condition
depends on, when `x` needs `m`: what `cutFeeds_keeps` asks of a feed of the
matches `D`. -/
def KeepsNeeded (dep : Cutting) (D F : List Match) : Prop :=
  ∀ a m b x c, D = a ++ m :: b ++ x :: c →
    (dep = .dependent ∧ m ∈ needed x (a ++ m :: b) ∨ ∃ y ∈ names (flatten [m]), y ∈ names F) →
    (∃ y ∈ names (flatten [x]), y ∈ names F) → ∃ B ∈ unitComp m, Sub B F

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

/-- **Each feed of a cut keeps the block of each match it binds a label of, and
cut at what each condition depends on, of each match that a match whose labels
it binds needs**, and binds only labels its descendant declares: an excluding
feed is the blocks before the level, those of the units its seed needs, and
what the unit declares (`excluding_prefix`). -/
theorem walk_closed {dep : Cutting} (hdep : dep ≠ .written) : ∀ (segs : List (List Match)) (A P ms : List Match),
    P ∈ levelComp A → (declaredMatches (A ++ ms ++ segs.flatten)).Nodup → NoForward (A ++ ms ++ segs.flatten) →
    ∀ F ∈ levelFeeds dep (segK dep (fun P => [P]) segs) P P [] ms,
      (∀ y ∈ names F, y ∈ declaredMatches (A ++ ms ++ segs.flatten)) ∧ KeepsNeeded dep (A ++ ms ++ segs.flatten) F
  | segs, A, P, ms, hP, hnd, hf, F, hF => by
    have hD : ∀ y, y ∈ declaredMatches (A ++ ms) → y ∈ declaredMatches (A ++ ms ++ segs.flatten) := fun y hy => by
      rw [declared_append]; exact List.mem_append_left _ hy
    rcases (levelFeeds_mem dep _ P P [] ms F).1 hF with hF | ⟨B, hB, hF⟩
    · obtain ⟨Bs, z, S, post, R, e, hu, hSz, rfl, hR⟩ := excluding_prefix hdep _ _ _ _ _ hF
      simp only [List.nil_append] at hR ⊢
      have hdB : (declaredMatches (Bs.map (·.1))).Nodup := by
        have h1 := hnd
        rw [show A ++ ms ++ segs.flatten = A ++ (Bs.map (·.1) ++ (z :: post ++ segs.flatten)) by simp [e],
          declared_append, declared_append] at h1
        exact (List.nodup_append.1 (List.nodup_append.1 h1).2.1).1
      rw [List.filter_congr fun y _ => hosts_keep S hdB y]
      generalize hNd : (Bs.map (·.1)).filter (keepBy (needed S (dep.hostsOf (Bs.map (·.1))))) = Nd
      have hNdsub : ∀ v ∈ Nd, v ∈ Bs.map (·.1) := fun v hv => by rw [← hNd] at hv; exact (List.mem_filter.1 hv).1
      generalize hK : (P ++ (Bs.map (·.2)).flatten).filter (keepBy Nd) = K
      have hKd : ∀ y ∈ names K, ∃ v ∈ Nd, y ∈ declaredMatches [v] := fun y hy => by
        rw [← hK] at hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact mem_declared.1 (List.contains_iff_mem.1 (List.mem_filter.1 hx).2)
      have hzms : ∀ v, v = z ∨ v ∈ Nd → v ∈ ms := fun v hv => by
        rcases hv with rfl | hv
        · simp [e]
        · simp [e, hNdsub v hv]
      have hmsD : ∀ v ∈ ms, v ∈ A ++ ms ++ segs.flatten := fun v hv => by simp [hv]
      have hyF : ∀ y ∈ names (P ++ K ++ R), y ∈ declaredMatches A ∨
          ∃ v, (v = z ∨ v ∈ Nd) ∧ y ∈ declaredMatches [v] := fun y hy => by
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
      have loc : ∀ w ∈ A ++ ms ++ segs.flatten, ∀ y ∈ names (P ++ K ++ R), y ∈ declaredMatches [w] →
          w ∈ A ∨ w = z ∨ w ∈ Nd := fun w hw y hy hyw => by
        have uniq : ∀ v ∈ A ++ ms ++ segs.flatten, y ∈ declaredMatches [v] → v = w := fun v hv hyv =>
          eq_of_nodup_flatMap (declared_flatMap _ ▸ hnd) hv hw hyv hyw
        rcases hyF y hy with hy | ⟨v, hv, hyv⟩
        · obtain ⟨v, hv, hyv⟩ := mem_declared.1 hy
          exact .inl (uniq v (by simp [hv]) hyv ▸ hv)
        · exact .inr (uniq v (hmsD v (hzms v hv)) hyv ▸ hv)
      have hxloc := loc x (by rw [eD]; simp) y hy (mem_declared_level (by rwa [names_level]))
      have before : ∀ L L', A ++ ms ++ segs.flatten = L ++ L' → x ∈ L → m ∈ L := fun L L' eL hx => by
        obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hx
        have := before_unique (hDx ▸ hnd') (hDx.symm.trans (eL.trans (by simp)) :
          (a ++ m :: b) ++ x :: c = L1 ++ x :: (L2 ++ L'))
        rw [← this]; simp
      have hFK : Sub K (P ++ K ++ R) := Sub.of_sublist ((List.sublist_append_right P K).trans (List.sublist_append_left _ R))
      have hFP : Sub P (P ++ K ++ R) := Sub.of_sublist ((List.sublist_append_left P K).trans (List.sublist_append_left _ R))
      have hmA : m ∈ A ∨ m ∈ Nd := by
        rcases hm with ⟨hd, hm⟩ | ⟨y', hy'm, hy'⟩
        · obtain rfl := hSz hd
          rcases hxloc with hx | hx
          · exact .inl (before A (ms ++ segs.flatten) (by simp) hx)
          · have hNd' : ∀ v, v ∈ Nd ↔ v ∈ needed S (Bs.map (·.1)) := fun v => by
              rw [← hNd, hostsOf_plain (fun k h => by rw [h] at hd; cases hd), List.mem_filter]
              exact ⟨fun ⟨hv, hk⟩ => (keep_iff hdB hv).1 hk, fun h => ⟨needed_sub h, (keep_iff hdB (needed_sub h)).2 h⟩⟩
            exact (needs_closed hnd' hf (post := post ++ segs.flatten) (by simp [e]) (by simpa using eD) hm
              (hx.imp_right (hNd' x).1)).imp_right (hNd' m).2
        rcases loc m (by rw [eD]; simp) y' hy' (mem_declared_level (by rwa [names_level])) with h | rfl | h
        · exact .inl h
        · exfalso
          have eZ : A ++ ms ++ segs.flatten = (A ++ Bs.map (·.1)) ++ m :: (post ++ segs.flatten) := by simp [e]
          have hz := (List.nodup_append.1 (eZ ▸ hnd')).2.2
          rcases hxloc with hx | rfl | hx
          · exact hz m (before _ _ eZ (List.mem_append_left _ hx)) m (.head _) rfl
          · exact (List.nodup_append.1 (hDx ▸ hnd')).2.2 x (by simp) x (.head _) rfl
          · exact hz m (before _ _ eZ (List.mem_append_right _ (hNdsub _ hx))) m (.head _) rfl
        · exact .inr h
      rcases hmA with hmA | hmA
      · obtain ⟨B, hB, hs⟩ := block_of_comp hP hmA
        exact ⟨B, hB, hs.trans hFP⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hNdsub _ hmA)
        refine ⟨p.2, hu p hp, Sub.trans (Sub.of_sublist ?_) hFK⟩
        rw [← hK]
        have hsl : p.2.Sublist (P ++ (Bs.map (·.2)).flatten) :=
          (List.sublist_flatten_of_mem (List.mem_map_of_mem hp)).trans (List.sublist_append_right _ _)
        have hall : ∀ w ∈ p.2, keepBy Nd w = true :=
          fun w hw => List.contains_iff_mem.2 (mem_declared.2 ⟨p.1, hmA, mem_within (within_level _)
            (mem_within (unitComp_within _ _ (hu p hp)).1 (mem_within (names_within_declared _) (List.mem_map_of_mem hw)))⟩)
        have := hsl.filter (keepBy Nd)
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
        exact walk_closed hdep segs' _ _ ms' hPB hnd hf F hF
termination_by segs => segs.length

/-- **Each feed of a cut passes the negative conditions of each match whose
block it keeps**: of `m`, if it binds a label of a later top-level match `x`
(with its positive conditions joined), and it binds a label of `m` itself or,
cut at what each condition depends on, `x` needs `m`, directly or through
others. -/
theorem cutFeeds_keeps {dep : Cutting} (hdep : dep ≠ .written) {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d) (G : Graph) (env : Env) :
    ∀ f ∈ buildFeedsBy dep s, ∃ d ∈ s.descendants, (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b x c, d.matchList = a ++ m :: b ++ x :: c →
        (dep = .dependent ∧ m ∈ needed x (a ++ m :: b) ∨ ∃ y ∈ names (flatten [m]), y ∈ names f.matchList) →
        (∃ y ∈ names (flatten [x]), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns := by
  intro f hf
  obtain ⟨F, hF, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hf).1
  obtain ⟨y, hy, hFy⟩ := (mem_walk dep s F).1 hF
  have hdd := segment_descendant hy
  have hw := hwf _ hdd
  have hdl : (declaredMatches (s.matchList ++ y.1.flatten)).Nodup := hd _ hdd
  have hG : ∀ x ∈ names (s.matchList ++ y.1.flatten), x ∉ s.given.map (·.name) := fun x hx =>
    wellNamed_declared _ _ hw.wellNamed x ((names_sublist _).subset hx)
  have hfw := noForward_of_scoped hw.inScope ((names_sublist _).nodup hdl) hG
  obtain ⟨hnames, hk⟩ := walk_closed hdep y.1 [] [] s.matchList (by simp [levelComp]) (by simpa using hdl)
    (by simpa using hfw) F hFy
  obtain ⟨-, -, -, hsc, hD⟩ := cut_partner hdep hwf hd F hF
  refine ⟨_, hdd, by simpa [asFeed] using hnames, fun a m b x c e hm hyx τ hτ => ?_⟩
  obtain ⟨B, hB, hsub⟩ := hk a m b x c (by simpa using e) hm hyx
  have hs : Sat G τ F := sat_of_eval hsc (nodup_within (names_within_declared F) (by simpa using hD.nodup))
    (fun x hx => hD.ordinary x (by simpa using mem_within (names_within_declared F) hx)) hτ
  have hm : ScopedMatches (scopeAfter (s.given.map (·.name)) a) (m :: (b ++ x :: c)) := by
    have h0 : ScopedMatches (s.given.map (·.name)) (s.matchList ++ y.1.flatten) := hw.inScope
    rw [show s.matchList ++ y.1.flatten = a ++ m :: (b ++ x :: c) by simpa using e] at h0
    exact (scopedMatches_append.1 h0).2
  exact passes_of_block (scoped_head hm) hB (hs.sub hsub)

/-- **Each dependent feed passes the negative conditions of each match whose
block it keeps**: of `m`, if it binds a label of a later top-level match `x`
(with its positive conditions joined), and either `x` needs `m`, directly or
through others, or it binds a label of `m` itself. -/
theorem dependentFeeds_keeps {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (G : Graph) (env : Env) :
    ∀ f ∈ dependentFeeds s, ∃ d ∈ s.descendants, (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b x c, d.matchList = a ++ m :: b ++ x :: c →
        (m ∈ needed x (a ++ m :: b) ∨ ∃ y ∈ names (flatten [m]), y ∈ names f.matchList) →
        (∃ y ∈ names (flatten [x]), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns := fun f hf =>
  let ⟨d, hdd, h1, h2⟩ := cutFeeds_keeps (by decide) hwf hd G env f hf
  ⟨d, hdd, h1, fun a m b x c e hm => h2 a m b x c e (hm.imp_left fun hm => ⟨rfl, hm⟩)⟩

/-- **The dependent cut defers what depends on an excluded entity.** Each
dependent feed is a feed of some descendant, binding only labels it declares.
And if it binds a label of a top-level match `x` (with its positive conditions
joined) that needs `m`, directly or through others, each of its tuples passes
each of `m`'s negative conditions, with its positive conditions joined: it is
unwitnessed, or has a witness with a fact of one of its own negative
conditions. So a new client is not sent what depends on an entity excluded by
a fact that nothing has tried to cancel, a child specification's facts
included. A feed may join `m` to a match that does not need it, as the read
does: the positional `feeds_defer` does not hold of this cut for every read
(`docs/findings.md`, `dependent-positional-deferral`); it does of a hosted
read with only the givens bound (`dependentFeeds_defer_hosted`). -/
theorem dependentFeeds_defer {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (G : Graph) (env : Env) :
    ∀ f ∈ dependentFeeds s, ∃ d ∈ s.descendants, (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b x c, d.matchList = a ++ m :: b ++ x :: c → m ∈ needed x (a ++ m :: b) →
        (∃ y ∈ names (flatten [x]), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns := fun f hf =>
  let ⟨d, hdd, h1, h2⟩ := dependentFeeds_keeps hwf hd G env f hf
  ⟨d, hdd, h1, fun a m b x c e hm => h2 a m b x c e (.inl hm)⟩

/-- **The own-paths cut defers what binds an excluded entity** (jinaga-spec#165
T17). Each own feed is a feed of some descendant, binding only labels it
declares. And if it binds a label of a top-level match `m` and of a later
one `x` (each with its positive conditions joined), each of its tuples passes
each of `m`'s negative conditions. Not that it does so whenever `x` needs
`m`, as `dependentFeeds_defer` says of the dependent cut: a unit that needs
`m` only through a negative condition other than the feed's is cut without
`m` (`own-defer-through-a-sibling-condition`). -/
theorem ownFeeds_defer {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (G : Graph) (env : Env) :
    ∀ f ∈ ownFeeds s, ∃ d ∈ s.descendants, (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b x c, d.matchList = a ++ m :: b ++ x :: c → (∃ y ∈ names (flatten [m]), y ∈ names f.matchList) →
        (∃ y ∈ names (flatten [x]), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns := fun f hf =>
  let ⟨d, hdd, h1, h2⟩ := cutFeeds_keeps (by decide) hwf hd G env f hf
  ⟨d, hdd, h1, fun a m b x c e hm => h2 a m b x c e (.inr hm)⟩

/-! ## In a tier, a feed that does not bind a match passes its conditions -/

/-- The first match of `ns` has a path condition joining the label `u`. -/
abbrev JoinsHost (u : Name) (ns : List Match) : Prop :=
  ∃ n rest pc, ns = n :: rest ∧ .path pc ∈ n.conditions ∧ pc.labelRight = u

/-- Each existential condition, at every depth, has a match, and its first
match has a path condition joining the match the condition is written on. -/
inductive Hosted : List Match → Prop
  | nil : Hosted []
  | cons {u cs ms} : (∀ e ns, .existential e ns ∈ cs → Hosted ns) →
      (∀ e ns, .existential e ns ∈ cs → JoinsHost u.name ns) →
      Hosted ms → Hosted (.mk u cs :: ms)

theorem Hosted.of_mem {m : Match} : ∀ {ms : List Match}, Hosted ms → m ∈ ms → Hosted [m]
  | _ :: _, .cons hc hj hr, hm => (List.mem_cons.1 hm).elim (fun e => e ▸ .cons hc hj .nil) (hr.of_mem)

/-- **Every level of a tier is hosted**: a condition's first match joins its
host. -/
theorem LevelBy.hosted {several forks : Bool} {X A ts : List Name} {ms : List Match}
    (h : LevelBy several forks X A ts ms) : Hosted ms := by
  induction h with
  | nil => exact .nil
  | @cons _ _ _ u _ _ _ _ _ _ hne hl _ ihe ihr =>
    refine .cons ihe (fun e ns hm => ?_) ihr
    cases hl e ns hm with
    | nil => exact absurd rfl (hne e _ hm)
    | cons hany =>
      obtain ⟨pc, hpc, ht⟩ := hany
      exact ⟨_, _, pc, rfl, mem_pathsOf.1 hpc, List.mem_singleton.1 ht⟩

/-- **Each negative condition of a hosted level has a first match joining a
match of the level**, positive conditions joined. -/
theorem Hosted.negatives {ms : List Match} (h : Hosted ms) : ∀ ns ∈ negativesOf ms, ∃ x ∈ names (flatten ms),
    ∃ n rest pc, ns = n :: rest ∧ .path pc ∈ n.conditions ∧ pc.labelRight = x := by
  induction h with
  | nil => simp [negativesOf, flatten, flattenMatches]
  | @cons u cs ms _ hj _ ihc ihr =>
    intro ns hns
    rw [negativesOf, flatten_cons_eq] at hns
    rw [flatten_cons_eq]
    simp only [List.flatMap_cons, List.flatMap_append, List.mem_append] at hns
    rcases hns with hns | hns | hns
    · obtain ⟨c, hc, hns⟩ := List.mem_filterMap.1 hns
      rcases c with _ | ⟨_ | _, ns'⟩ <;> simp at hns
      subst hns
      exact ⟨u.name, by simp [names], hj _ _ (List.mem_filter.1 hc).1⟩
    · obtain ⟨n, hn, hns⟩ := List.mem_flatMap.1 hns
      obtain ⟨c, hc, hn⟩ := List.mem_flatMap.1 hn
      rcases c with _ | ⟨_ | _, ns'⟩ <;> simp [liftedOf] at hn
      obtain ⟨x, hx, hj⟩ := ihc true ns' hc ns (List.mem_flatMap.2 ⟨n, hn, hns⟩)
      refine ⟨x, ?_, hj⟩
      simp only [names, List.map_cons, List.map_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      exact .inr (.inl ⟨w, ⟨_, hc, by simpa [liftedOf] using hw⟩, rfl⟩)
    · obtain ⟨x, hx, hj⟩ := ihr ns hns
      refine ⟨x, ?_, hj⟩
      simp only [names, List.map_cons, List.map_append, List.mem_cons, List.mem_append]
      exact .inr (.inr hx)

theorem joinsHost_iff {h : Name} {ms : List Match} : joinsHost h ms = true ↔ JoinsHost h ms := by
  match ms with
  | [] => simp [joinsHost]
  | .mk u cs :: rest =>
    simp only [JoinsHost, joinsHost, List.any_eq_true, List.cons.injEq]
    constructor
    · rintro ⟨c, hc, hj⟩
      cases c with
      | path pc => exact ⟨_, _, pc, ⟨rfl, rfl⟩, hc, by simpa using hj⟩
      | existential => simp at hj
    · rintro ⟨n, _, pc, ⟨rfl, rfl⟩, hc, rfl⟩
      exact ⟨_, hc, by simp⟩

mutual
  /-- **`hostedMatches` decides `Hosted`.** -/
  theorem hostedMatches_iff : ∀ ms : List Match, hostedMatches ms = true ↔ Hosted ms
    | [] => by simp [hostedMatches]; exact .nil
    | .mk u cs :: rest => by
      rw [hostedMatches, Bool.and_eq_true, hostedConditions_iff u.name cs, hostedMatches_iff rest]
      constructor
      · rintro ⟨h, hr⟩
        exact .cons (fun e ns hm => (h e ns hm).1) (fun e ns hm => (h e ns hm).2) hr
      · intro h
        cases h with
        | cons hc hj hr => exact ⟨fun e ns hm => ⟨hc e ns hm, hj e ns hm⟩, hr⟩

  theorem hostedConditions_iff (h : Name) : ∀ cs : List Condition, hostedConditions h cs = true ↔
      ∀ e ns, .existential e ns ∈ cs → Hosted ns ∧ JoinsHost h ns
    | [] => by simp [hostedConditions]
    | .path _ :: cs => by simp [hostedConditions, hostedConditions_iff h cs]
    | .existential e ms :: cs => by
      rw [hostedConditions, Bool.and_eq_true, Bool.and_eq_true, joinsHost_iff, hostedMatches_iff ms,
        hostedConditions_iff h cs]
      constructor
      · rintro ⟨⟨hj, hm⟩, hr⟩ e' ns hmem
        rcases List.mem_cons.1 hmem with he | hmem
        · obtain ⟨rfl, rfl⟩ := Condition.existential.inj he
          exact ⟨hm, hj⟩
        · exact hr e' ns hmem
      · intro hall
        obtain ⟨hm, hj⟩ := hall e ms (.head _)
        exact ⟨⟨hj, hm⟩, fun e' ns hmem => hall e' ns (.tail _ hmem)⟩
end

/-- `Hosted`, match by match. -/
theorem hosted_iff {ms : List Match} :
    Hosted ms ↔ ∀ m ∈ ms, ∀ e ns, .existential e ns ∈ m.conditions → Hosted ns ∧ JoinsHost m.unknown.name ns := by
  rw [← hostedMatches_iff]
  induction ms with
  | nil => simp [hostedMatches]
  | cons m ms ih =>
    obtain ⟨u, cs⟩ := m
    rw [hostedMatches, Bool.and_eq_true, ih, hostedConditions_iff, List.forall_mem_cons]; rfl

theorem hosted_append {a b : List Match} : Hosted (a ++ b) ↔ Hosted a ∧ Hosted b := by
  rw [hosted_iff, hosted_iff, hosted_iff, List.forall_mem_append]

/-- **`isHostedDeep` decides that every descendant is hosted.** -/
theorem isHostedDeep_iff (s : Specification) :
    isHostedDeep s = true ↔ ∀ d ∈ s.descendants, Hosted d.matchList := by
  simp only [isHostedDeep, List.all_eq_true, hostedMatches_iff]

/-- A label of the flattened matches is one of a match's, flattened. -/
theorem mem_names_flatten_split {y : Name} {b : List Match} (h : y ∈ names (flatten b)) :
    ∃ b1 x c, b = b1 ++ x :: c ∧ y ∈ names (flatten [x]) := by
  rw [flatten_eq_flatMap, names, List.mem_map] at h
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨x, hx, hwx⟩ := List.mem_flatMap.1 hw
  obtain ⟨b1, c, rfl⟩ := List.append_of_mem hx
  exact ⟨b1, x, c, rfl, List.mem_map_of_mem hwx⟩

/-- A level whose first match joins a label the tuple leaves unbound has no
solution. -/
theorem evalMatches_level_unbound {τ : Env} {n : Match} {rest : List Match} {pc : PathCondition}
    (hpc : .path pc ∈ n.conditions) (hn : τ pc.labelRight = none) (hne : pc.labelRight ≠ n.unknown.name) :
    evalMatches G τ (level (n :: rest)) = [] := by
  obtain ⟨u, cs⟩ := n
  replace hne : pc.labelRight ≠ u.name := hne
  rw [show Match.mk u cs :: rest = [Match.mk u cs] ++ rest from rfl, level_append, level_single, List.cons_append,
    List.eq_nil_iff_forall_not_mem]
  intro σ hσ
  obtain ⟨f, -, -, hall, -⟩ := mem_evalMatches_cons.1 hσ
  rw [allHold_eq_all, List.all_eq_true] at hall
  have := hall (.path pc) (List.mem_filter.2 ⟨mem_flattenConditions_keep.2 ⟨hpc, rfl⟩, rfl⟩)
  simp [holds, PathCondition.holds, Env.bind, hne, hn] at this

theorem nodup_unit {ms : List Match} {m : Match} (hnd : (declaredMatches ms).Nodup) (hm : m ∈ ms) :
    (declaredMatches [m]).Nodup := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  rw [declared_append, show m :: b = [m] ++ b from rfl, declared_append] at hnd
  exact (List.nodup_append.1 (List.nodup_append.1 hnd).2.1).1

/-- **A cut defers, positionally, a hosted read.** For a read each of whose
existential conditions, at any depth and in every descendant, has a first
match joining the match it is written on (`Hosted`, decided by
`isHostedDeep`), with an environment that binds no label but the givens, each
feed cut at what its condition depends on, or at what its own paths need, is
a feed of some descendant, binding only labels it declares, and if it binds a
label of a top-level match after `m` (with its positive conditions joined),
each of its tuples passes each of `m`'s negative conditions: `feeds_defer`'s
statement. A feed that binds a label of `m` keeps `m`'s block
(`cutFeeds_keeps`); one that does not leaves every match of `m`'s level
unbound, and each condition's first match joins one of them. -/
theorem cutFeeds_defer_hosted {dep : Cutting} (hdep : dep ≠ .written) {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d)
    (hh : ∀ d ∈ s.descendants, Hosted d.matchList) (G : Graph) {env : Env}
    (henv : ∀ x, x ∉ s.given.map (·.name) → env x = none) :
    ∀ f ∈ buildFeedsBy dep s, ∃ d ∈ s.descendants, (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b, d.matchList = a ++ m :: b → (∃ y ∈ names (flatten b), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns := by
  intro f hf
  obtain ⟨d, hdd, h1, h2⟩ := cutFeeds_keeps hdep hwf hd G env f hf
  refine ⟨d, hdd, h1, fun a m b e ⟨y, hyb, hy⟩ τ hτ ns hns => ?_⟩
  obtain ⟨b1, x, c, rfl, hyx⟩ := mem_names_flatten_split hyb
  by_cases hb : ∃ y ∈ names (flatten [m]), y ∈ names f.matchList
  · exact h2 a m b1 x c (by simp [e]) (.inr hb) ⟨y, hyx, hy⟩ τ hτ ns hns
  have hm : m ∈ d.matchList := by simp [e]
  obtain ⟨h, hh, n, rest, pc, rfl, hpc, rfl⟩ := ((hh d hdd).of_mem hm).negatives ns hns
  have hgiv : pc.labelRight ∉ s.given.map (·.name) := by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hdd
    exact wellNamed_declared _ _ (hwf _ hdd).wellNamed _
      (mem_declared.2 ⟨m, hm, mem_declared_level (by rwa [names_level])⟩)
  have hnd : (declaredMatches [m]).Nodup := nodup_unit (hd d hdd) hm
  refine .inl (evalMatches_level_unbound hpc ((evalMatches_frame hτ _ fun hmem => hb ⟨_, hh, hmem⟩).trans
    (henv _ hgiv)) ?_)
  exact (List.nodup_append.1 (nodup_within (within_level [m]) hnd)).2.2 _ (by rwa [names_level]) _
    (List.mem_flatMap.2 ⟨_, hns, by obtain ⟨_, _⟩ := n; simp [declaredMatches]⟩)

/-- **The dependent cut defers, positionally, a hosted read**:
`cutFeeds_defer_hosted` for the dependent cut. -/
theorem dependentFeeds_defer_hosted {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d)
    (hh : ∀ d ∈ s.descendants, Hosted d.matchList) (G : Graph) {env : Env}
    (henv : ∀ x, x ∉ s.given.map (·.name) → env x = none) :
    ∀ f ∈ dependentFeeds s, ∃ d ∈ s.descendants, (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b, d.matchList = a ++ m :: b → (∃ y ∈ names (flatten b), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns :=
  cutFeeds_defer_hosted (by decide) hwf hd hh G henv

/-- **The own-paths cut defers, positionally, a hosted read** (jinaga-spec#165
T17): `cutFeeds_defer_hosted` for the own-paths cut. -/
theorem ownFeeds_defer_hosted {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d)
    (hh : ∀ d ∈ s.descendants, Hosted d.matchList) (G : Graph) {env : Env}
    (henv : ∀ x, x ∉ s.given.map (·.name) → env x = none) :
    ∀ f ∈ ownFeeds s, ∃ d ∈ s.descendants, (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b, d.matchList = a ++ m :: b → (∃ y ∈ names (flatten b), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns :=
  cutFeeds_defer_hosted (by decide) hwf hd hh G henv

/-- **Every descendant of a tier is hosted**, so a tier's read
(`s.TierBy several forks`, decided by `isTierBy`) meets
`dependentFeeds_defer_hosted`'s hypothesis. -/
theorem tierBy_hosted {several forks : Bool} {s : Specification} (ht : s.TierBy several forks) :
    ∀ d ∈ s.descendants, Hosted d.matchList :=
  tierBy_descendants .nil (fun _ _ ha hb => hosted_append.2 ⟨ha, hb⟩) LevelBy.hosted ht

/-- **The dependent cut defers, positionally, a tier's read** from the fourth
to the sixth (`isTierBy`), with only the givens bound. -/
theorem dependentFeeds_defer_tier {several forks : Bool} {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d)
    (ht : s.TierBy several forks) (G : Graph) {env : Env} (henv : ∀ x, x ∉ s.given.map (·.name) → env x = none) :
    ∀ f ∈ dependentFeeds s, ∃ d ∈ s.descendants, (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b, d.matchList = a ++ m :: b → (∃ y ∈ names (flatten b), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns :=
  dependentFeeds_defer_hosted hwf hd (tierBy_hosted ht) G henv

/-- **The own-paths cut defers, positionally, a tier's read** (jinaga-spec#165
T17), with only the givens bound. -/
theorem ownFeeds_defer_tier {several forks : Bool} {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d)
    (ht : s.TierBy several forks) (G : Graph) {env : Env} (henv : ∀ x, x ∉ s.given.map (·.name) → env x = none) :
    ∀ f ∈ ownFeeds s, ∃ d ∈ s.descendants, (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b, d.matchList = a ++ m :: b → (∃ y ∈ names (flatten b), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns :=
  ownFeeds_defer_hosted hwf hd (tierBy_hosted ht) G henv

/-- The environment a caller's facts give the givens binds no other label, as
`dependentFeeds_defer_hosted` asks. -/
theorem bindGivens_none (s : Specification) (facts : List FactId) :
    ∀ x, x ∉ s.given.map (·.name) → s.bindGivens facts x = none := fun x hx => by
  rw [Specification.bindGivens]
  generalize s.given.map (·.name) = gs at hx
  induction gs generalizing facts with
  | nil => rfl
  | cons g gs ih =>
    cases facts with
    | nil => rfl
    | cons f fs =>
      have hxg : (x == g) = false := by simpa using fun (e : x = g) => hx (e ▸ .head _)
      simp only [List.zip_cons_cons, List.lookup, hxg]
      exact ih fs fun h => hx (.tail _ h)

/-- `dependentFeeds_defer_hosted` of the read renamed first, as a port builds
its feeds, hosting checked of the renamed read (`isHostedDeep`). -/
theorem dependentFeeds_defer_hosted_renamed {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hh : ∀ d ∈ (withDistinctLabels s).descendants, Hosted d.matchList)
    (G : Graph) {env : Env} (henv : ∀ x, x ∉ s.given.map (·.name) → env x = none) :
    ∀ f ∈ dependentFeeds (withDistinctLabels s), ∃ d ∈ (withDistinctLabels s).descendants,
      (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b, d.matchList = a ++ m :: b → (∃ y ∈ names (flatten b), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns :=
  dependentFeeds_defer_hosted (withDistinctLabels_descendants_wellFormed hwf) (withDistinctLabels_distinct s) hh G henv

/-- `ownFeeds_defer_hosted` of the read renamed first, as a port builds its
feeds, hosting checked of the renamed read (`isHostedDeep`). -/
theorem ownFeeds_defer_hosted_renamed {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hh : ∀ d ∈ (withDistinctLabels s).descendants, Hosted d.matchList)
    (G : Graph) {env : Env} (henv : ∀ x, x ∉ s.given.map (·.name) → env x = none) :
    ∀ f ∈ ownFeeds (withDistinctLabels s), ∃ d ∈ (withDistinctLabels s).descendants,
      (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b, d.matchList = a ++ m :: b → (∃ y ∈ names (flatten b), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns :=
  ownFeeds_defer_hosted (withDistinctLabels_descendants_wellFormed hwf) (withDistinctLabels_distinct s) hh G henv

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

/-- **The own-paths cut defers what it binds, renamed first**: `ownFeeds_defer`
for the read the port cuts, under its first hypothesis alone. -/
theorem ownFeeds_defer_renamed {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (G : Graph) (env : Env) :
    ∀ f ∈ ownFeeds (withDistinctLabels s), ∃ d ∈ (withDistinctLabels s).descendants,
      (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b x c, d.matchList = a ++ m :: b ++ x :: c → (∃ y ∈ names (flatten [m]), y ∈ names f.matchList) →
        (∃ y ∈ names (flatten [x]), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns :=
  ownFeeds_defer (withDistinctLabels_descendants_wellFormed hwf) (withDistinctLabels_distinct s) G env

end JinagaSpec
