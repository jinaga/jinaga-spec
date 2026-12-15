import JinagaSpec.Proofs.DependentDefer
import JinagaSpec.Proofs.Page

/-!
# A dependent feed's page reads only what the dependent feeds deliver

`feeds_local`, for the feeds cut at what each condition depends on
(`dependentFeeds_local`, `docs/tiers.md` T11). A filter of a feed holds on the
replica as on the replicator when the excluding feed at its condition keeps
only what comes before the filter (`Backs`, `eval_backs`). Every dependent
feed's filters are backed (`excluding_backs`, `walk_backs`), by two closures:
a condition a cut keeps depends on nothing the cut drops (`around_closed`),
and what a needed unit needs is needed (`needed_trans`).
-/
namespace JinagaSpec

/-! ## Every filter of a feed is backed by an excluding feed -/

/-- Each filter of `F`, after `A`, is backed by a feed of `Out`: one that keeps
some of what comes before the filter, then the filter's level. -/
def Backs (Out : List (List Match)) (A F : List Match) : Prop :=
  ∀ Pre u cs1 N cs2 post, F = Pre ++ .mk u (cs1 ++ .existential false N :: cs2) :: post →
    ∃ C, C ++ N ∈ Out ∧ Sub C (A ++ Pre ++ [.mk u cs1])


theorem Backs.mono {Out : List (List Match)} {A A' F : List Match} (h : Backs Out A F) (hA : Sub A A') : Backs Out A' F :=
  fun Pre u cs1 N cs2 post e => let ⟨C, h1, h2⟩ := h Pre u cs1 N cs2 post e
    ⟨C, h1, h2.trans (by simpa only [List.append_assoc] using hA.append (Sub.refl (Pre ++ [.mk u cs1])))⟩

theorem Backs.append {Out : List (List Match)} {A F1 F2 : List Match} (h1 : Backs Out A F1)
    (h2 : Backs Out (A ++ F1) F2) : Backs Out A (F1 ++ F2) := fun Pre u cs1 N cs2 post e => by
  rcases List.append_eq_append_iff.1 e with ⟨a', rfl, e2⟩ | ⟨_ | ⟨y, c'⟩, rfl, e2⟩
  · simpa using h2 a' u cs1 N cs2 post e2
  · simpa using h2 [] u cs1 N cs2 post (by simpa using e2.symm)
  · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 e2
    exact h1 Pre u cs1 N cs2 c' rfl

theorem backs_paths {Out : List (List Match)} {A F : List Match} (h : PathsOnly F) : Backs Out A F :=
  fun Pre u cs1 N cs2 post e => absurd (h (.mk u (cs1 ++ .existential false N :: cs2)) (by rw [e]; simp)
    (.existential false N) (by simp [Match.conditions])) (by simp [Condition.isPath])

theorem Backs.addFilter {Out : List (List Match)} {A Q N : List Match} (hQ : Q ≠ []) (h : Backs Out A Q)
    (hN : ∃ C, C ++ N ∈ Out ∧ Sub C (A ++ Q)) : Backs Out A (addLast (.existential false N) Q) := by
  obtain ⟨Q', ⟨u, cs⟩, rfl⟩ := List.eq_nil_or_concat Q |>.resolve_left hQ
  simp only [List.concat_eq_append] at h hN ⊢
  rw [addLast_append _ _ _ (by simp), show addLast (.existential false N) [Match.mk u cs] =
    [.mk u (cs ++ [.existential false N])] from rfl]
  intro Pre u' cs1 N' cs2 post e
  rcases List.eq_nil_or_concat post with rfl | ⟨post', z, rfl⟩
  · obtain ⟨rfl, e1⟩ := List.append_inj' e rfl
    simp only [List.cons.injEq, Match.mk.injEq, and_true] at e1
    obtain ⟨rfl, e2⟩ := e1
    rcases List.eq_nil_or_concat cs2 with rfl | ⟨cs2', d, rfl⟩
    · obtain ⟨rfl, e3⟩ := List.append_inj' e2 rfl
      cases e3
      simpa using hN
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e2
      exact h _ u cs1 N' cs2' [] (by rw [(List.append_inj' e2 rfl).1])
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
    obtain ⟨rfl, -⟩ := List.append_inj' e rfl
    exact h Pre u' cs1 N' cs2 (post' ++ [.mk u cs]) (by simp)

/-! ## What a condition depends on is closed -/

/-- A step of `needed`'s pass, for `m`. -/
abbrev neededStep (m h : Match) (acc : List Match) : List Match := if (m :: acc).any (·.needs h) then h :: acc else acc

theorem foldr_needed_grows (m : Match) : ∀ (L T : List Match), ∀ x ∈ T, x ∈ L.foldr (neededStep m) T
  | [], _, _, h => h
  | h :: L, T, x, hx => by
    have := foldr_needed_grows m L T x hx
    simp only [List.foldr_cons, neededStep]; split <;> simp [this]

theorem foldr_needed_sub (m : Match) : ∀ (L T : List Match), ∀ x ∈ L.foldr (neededStep m) T, x ∈ T ∨ x ∈ L
  | [], _, _, h => .inl h
  | h :: L, T, x, hx => by
    simp only [List.foldr_cons, neededStep] at hx
    have ih := foldr_needed_sub m L T x
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact .inr (.head _)
      · exact (ih hx).imp_right (.tail _)
    · exact (ih hx).imp_right (.tail _)

theorem foldr_needed_mono {m n : Match} : ∀ (L S T : List Match), (∀ x ∈ S, x ∈ T) → n ∈ T →
    ∀ x ∈ L.foldr (neededStep n) S, x ∈ L.foldr (neededStep m) T
  | [], _, _, h, _ => h
  | h :: L, S, T, hST, hn => by
    have ih := foldr_needed_mono (m := m) L S T hST hn
    have hn' := foldr_needed_grows m L T n hn
    simp only [List.foldr_cons, neededStep]
    split
    · rename_i hc
      have hc' : (m :: L.foldr (neededStep m) T).any (·.needs h) = true := by
        simp only [List.any_cons, Bool.or_eq_true, List.any_eq_true] at hc ⊢
        exact .inr (hc.elim (fun h => ⟨n, hn', h⟩) fun ⟨x, hx, h⟩ => ⟨x, ih x hx, h⟩)
      simp only [hc', ↓reduceIte]
      exact fun x hx => (List.mem_cons.1 hx).elim (· ▸ .head _) fun hx => .tail _ (ih x hx)
    · intro x hx
      have := ih x hx
      split <;> simp [this]

/-- **What a needed match needs is needed.** -/
theorem needed_trans {m n : Match} {L1 L2 : List Match} (hn : n ∈ needed m (L1 ++ n :: L2)) (hn1 : n ∉ L1) :
    ∀ x ∈ needed n L1, x ∈ needed m (L1 ++ n :: L2) := by
  change n ∈ (L1 ++ n :: L2).foldr (neededStep m) [] at hn
  change ∀ x ∈ L1.foldr (neededStep n) [], x ∈ (L1 ++ n :: L2).foldr (neededStep m) []
  rw [List.foldr_append] at hn ⊢
  exact foldr_needed_mono L1 [] _ nofun ((foldr_needed_sub m L1 _ n hn).resolve_right hn1)

theorem declared_mk (u : Label) (cs : List Condition) : declaredMatches [.mk u cs] = u.name :: declaredConditions cs := by
  simp [declaredMatches]

theorem mem_unitPairs {D : List Name} {u : Label} {cs : List Condition} {q : Match × List Name} :
    q ∈ unitPairs D (.mk u cs) ↔ q = (.mk u (cs.filter (!·.isPositive)), D) ∨
      ∃ q' ∈ pairsC cs, q = (q'.1, D ++ [u.name] ++ q'.2) := by
  simp [unitPairs, eq_comm]

/-- An entry of a unit is named for a label the unit declares, and depends on
what the unit needs and labels it declares. -/
theorem unitPairs_mem {D : List Name} {m : Match} (hnd : (declaredMatches [m]).Nodup) {q : Match × List Name}
    (hq : q ∈ unitPairs D m) : q.1.unknown.name ∈ declaredMatches [m] ∧ ∀ x ∈ q.2, x ∈ D ∨ x ∈ declaredMatches [m] := by
  obtain ⟨u, cs⟩ := m
  rw [declared_mk] at hnd ⊢
  have hp := (prec_pairsC cs (List.nodup_cons.1 hnd).2).2
  rcases mem_unitPairs.1 hq with rfl | ⟨q', hq', rfl⟩
  · exact ⟨.head _, fun x hx => .inl hx⟩
  · refine ⟨.tail _ (hp q' hq').1, fun x hx => ?_⟩
    simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl | hx
    · exact .inl hx
    · exact .inr (.head _)
    · exact .inr (.tail _ ((hp q' hq').2 x hx))

mutual
  /-- **A condition's match's own dependencies are among the condition's**:
  an entry whose match another entry depends on depends on nothing that one
  does not (closure (a) of the page). -/
  theorem around_closed : ∀ ms : List Match, (declaredMatches ms).Nodup → ∀ a ∈ pairsM [] ms, ∀ b ∈ pairsM [] ms,
      a.1.unknown.name ∈ b.2 → ∀ x ∈ a.2, x ∈ b.2
    | ms, hnd, a, ha, b, hb, hab, x, hx => by
      have hdf := declared_flatMap ms ▸ hnd
      rw [pairsM_eq [] ms (by simpa using (names_sublist ms).nodup hnd)] at ha hb
      obtain ⟨mi, hmi, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨⟨uk, csk⟩, hmk, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨pre, post, hms⟩ := List.append_of_mem hmk
      have hmk' : Match.mk uk csk ∈ pre ++ .mk uk csk :: post := hms ▸ hmk
      rw [hms] at hnd hdf hmi ha hb
      have hn := (names_sublist _).nodup hnd
      simp only [List.nil_append, before_eq hn] at ha hb
      obtain ⟨hai, haD⟩ := unitPairs_mem (nodup_unit hnd hmi) ha
      have hk := nodup_unit hnd hmk'
      obtain ⟨hbk, hbD⟩ := unitPairs_mem hk hb
      -- an entry's match that the unit needs declares nothing outside what it needs
      have cross : a.1.unknown.name ∈ declaredMatches (needed (.mk uk csk) pre) →
          x ∈ declaredMatches (needed (.mk uk csk) pre) := fun h => by
        obtain ⟨v, hv, hvx⟩ := mem_declared.1 h
        have hvms : v ∈ pre ++ .mk uk csk :: post := List.mem_append_left _ (needed_sub hv)
        obtain rfl := eq_of_nodup_flatMap hdf hvms hmi hvx hai
        obtain ⟨L1, L2, rfl⟩ := List.append_of_mem (needed_sub hv)
        have hL1 : v ∉ L1 := fun h => (List.nodup_append.1 (by simpa [names] using hn :
          (names L1 ++ names (v :: (L2 ++ .mk uk csk :: post))).Nodup)).2.2 _
            (List.mem_map_of_mem (f := (·.unknown.name)) h) _ (List.mem_map_of_mem (.head _)) rfl
        rcases haD x hx with h | h
        · rw [show L1 ++ v :: L2 ++ .mk uk csk :: post = L1 ++ v :: (L2 ++ .mk uk csk :: post) by simp,
            before_eq (by simpa using hn)] at h
          obtain ⟨w, hw, hwx⟩ := mem_declared.1 h
          exact mem_declared.2 ⟨w, needed_trans hv hL1 w hw, hwx⟩
        · exact mem_declared.2 ⟨v, hv, h⟩
      have hDb : ∀ y ∈ declaredMatches (needed (.mk uk csk) pre), y ∈ b.2 := fun y hy => by
        rcases mem_unitPairs.1 hb with rfl | ⟨q, -, rfl⟩ <;> simp [hy]
      by_cases hD : a.1.unknown.name ∈ declaredMatches (needed (.mk uk csk) pre)
      · exact hDb x (cross hD)
      have hak : a.1.unknown.name ∈ declaredMatches [.mk uk csk] := (hbD _ hab).resolve_left hD
      obtain rfl := eq_of_nodup_flatMap hdf hmi hmk' hai hak
      simp only [before_eq hn] at ha
      rw [declared_mk] at hk
      rcases mem_unitPairs.1 hb with rfl | ⟨q, hq, rfl⟩
      · exact absurd hab hD
      rcases mem_unitPairs.1 ha with rfl | ⟨q', hq', rfl⟩
      · exact hDb x hx
      have hp := (prec_pairsC csk (List.nodup_cons.1 hk).2).2
      simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hab hx ⊢
      rcases hab with h | h | h
      · exact absurd h hD
      · exact absurd (h ▸ (hp q' hq').1) (List.nodup_cons.1 hk).1
      rcases hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (around_closedC csk (List.nodup_cons.1 hk).2 q' hq' q hq h x hx))
    termination_by ms => sizeOf ms
    decreasing_by have := List.sizeOf_lt_of_mem hmk; simp at this ⊢; omega

  theorem around_closedC : ∀ cs : List Condition, (declaredConditions cs).Nodup → ∀ a ∈ pairsC cs, ∀ b ∈ pairsC cs,
      a.1.unknown.name ∈ b.2 → ∀ x ∈ a.2, x ∈ b.2
    | [], _, _, ha, _, _, _, _, _ => by simp [pairsC] at ha
    | .path _ :: cs, hnd, a, ha, b, hb, hab, x, hx => by
      rw [pairsC] at ha hb; rw [declaredConditions] at hnd
      exact around_closedC cs hnd a ha b hb hab x hx
    | .existential false ns :: cs, hnd, a, ha, b, hb, hab, x, hx => by
      rw [pairsC] at ha hb; rw [declaredConditions_existential] at hnd
      exact around_closedC cs (List.nodup_append.1 hnd).2.1 a ha b hb hab x hx
    | .existential true ms :: cs, hnd, a, ha, b, hb, hab, x, hx => by
      rw [pairsC] at ha hb; rw [declaredConditions_existential, List.nodup_append] at hnd
      have hm := (prec_pairsM [] ms hnd.1 (by simp [declaredMatches])).2
      have hc := (prec_pairsC cs hnd.2.1).2
      rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
      · exact around_closed ms hnd.1 a ha b hb hab x hx
      · exact absurd rfl (hnd.2.2 _ (hm a ha).1 _ ((hc b hb).2 _ hab))
      · exact absurd rfl (hnd.2.2 _ (((hm b hb).2 _ hab).resolve_left (by simp [declaredMatches])) _ (hc a ha).1)
      · exact around_closedC cs hnd.2.1 a ha b hb hab x hx
    termination_by cs => sizeOf cs
end

/-- Closure (a), of a unit's conditions. -/
theorem trips_closed {m : Match} (hnd : (declaredMatches [m]).Nodup) :
    ∀ t ∈ unitTrips [m], ∀ q ∈ unitTrips [m], q.1.1 ∈ t.1.2 → ∀ y ∈ q.1.2, y ∈ t.1.2 := by
  intro t ht q hq h y hy
  obtain ⟨a, ha, ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨b, hb, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 ht
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq
  exact around_closed [m] hnd b hb a ha h y hy

/-! ## The walk backs each of its filters -/

theorem filter_sublist_filter {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) → (l.filter p).Sublist (l.filter q)
  | [], _ => .slnil
  | a :: l, h => by
    have ih := filter_sublist_filter l fun x hx => h x (.tail _ hx)
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ih
    · exact ih.cons _
    · exact absurd (h a (.head _) hp) (by simp [hq])
    · exact ih.cons_cons _

theorem walkQ_snoc (Q : List Match) (S : List (List Match × Option (List Match))) (p : List Match × Option (List Match)) :
    walkQ Q (S ++ [p]) = Cut.applyState (walkQ Q S) p := by simp [walkQ, List.foldl_append]

/-- What a unit's cut keeps of the feed before it. -/
abbrev Cut.kept (X P before : List Match) (m : Match) : List Match :=
  X ++ P.filter fun x => (declaredMatches (needed m before)).contains x.unknown.name

/-- **What a kept unit's own cut keeps, the cut that keeps it keeps**, at the
hosts of the level: a unit `u` whose label the cut at `S` keeps, and a match
before it that `u`'s own cut keeps. -/
theorem keep_trans_hosts {dep : Cutting} {L L1 L2 : List Match} {S u v : Match} (hL : (declaredMatches L).Nodup)
    (eL : L = L1 ++ u :: L2) (hs : keepBy (needed S (dep.hostsOf L)) u = true)
    (hv : keepBy (needed (dep.hostOf L1 u) (dep.hostsOf L1)) v = true) : keepBy (needed S (dep.hostsOf L)) v = true := by
  have hB := hostsOf_append_cons dep L1 L2 u
  rw [← eL] at hB
  have hdB : (declaredMatches (dep.hostsOf L)).Nodup := by rw [declared_hostsOf]; exact hL
  have huB : dep.hostOf L1 u ∈ dep.hostsOf L := by rw [hB]; simp
  have hun : dep.hostOf L1 u ∈ needed S (dep.hostsOf L) :=
    (keepBy_iff hdB (fun _ => needed_sub) huB).1 (by simpa [keepBy, hostOf_unknown] using hs)
  have hu1 : dep.hostOf L1 u ∉ dep.hostsOf L1 := fun h1 => by
    rw [eL, declared_append] at hL
    have := mem_declared.2 ⟨_, h1, name_declared _⟩
    rw [declared_hostsOf, hostOf_unknown] at this
    exact (List.nodup_append.1 hL).2.2 _ this _ (mem_declared.2 ⟨u, .head _, name_declared u⟩) rfl
  rw [hB] at hun ⊢
  obtain ⟨a, ha, hx⟩ := mem_declared.1 (List.contains_iff_mem.1 hv)
  exact List.contains_iff_mem.2 (mem_declared.2 ⟨a, needed_trans hun hu1 a ha, hx⟩)

section Walk
variable {Out : List (List Match)} {G0 : List Name} {dep : Cutting}

/-- At the start of a level, the context keeps some of the feed the level
starts from. -/
theorem LevelCtx.start {X P ms : List Match} (h : LevelCtx G0 X P [] ms) : Sub X P ∧ Hygiene G0 P [ms] := by
  obtain ⟨P0, Bs0, hP, hb, -, hX, hy, -⟩ := h.blocks
  obtain rfl : Bs0 = [] := List.map_eq_nil_iff.1 hb.symm
  simp only [List.map_nil, List.flatten_nil, List.append_nil] at hP
  exact hP ▸ ⟨hX, by simpa using hy⟩

/-- A match before a unit is not one the unit declares. -/
theorem not_declared_unit {pre post : List Match} {m v : Match} (hnd : (declaredMatches (pre ++ m :: post)).Nodup)
    (hv : v ∈ pre) : v.unknown.name ∉ declaredMatches [m] := fun h => by
  rw [declared_append] at hnd
  exact (List.nodup_append.1 hnd).2.2 _ (mem_declared.2 ⟨v, hv, name_declared v⟩) _
    (by rw [show m :: post = [m] ++ post from rfl, declared_append]; exact List.mem_append_left _ h) rfl

mutual
  /-- **Each filter of a unit's walk is backed after what its cut keeps**: of
  the states of the conditions on matches closed under depending (`keep`),
  each filter has its excluding feed, whose cut keeps what is before it,
  provided the seed `S` the walk is kept at needs what each of those
  excluding feeds' seeds needs. -/
  theorem unit_backs (hdep : dep ≠ .written) {X P before : List Match} {m : Match} {post : List Match}
      (h : LevelCtx G0 X P before (m :: post))
      (hR : ∀ F ∈ negFeeds dep (fun _ => []) (Cut.unit dep.purges X P (dep.hostsOf before) m (dep.hostOf before m)) (P ++ level [m])
        (negativesOf [m]), F ∈ Out)
      (keep : Name → Bool) (hk : ∀ q ∈ guardTrips dep.purges (unitTrips [m]), keep q.1.1 = true → ∀ y ∈ q.1.2, keep y = true) (S : Match) :
      ∀ (hs : List (((Name × List Name) × List Match) × Option (List Match))) (T2 : List ((Name × List Name) × List Match)),
        guardTrips dep.purges (unitTrips [m]) = hs.map (·.1) ++ T2 → Walked (hs.map fun q => (q.1.2, q.2)) →
        (∀ ns : List (List Match), (∀ n ∈ ns, ∃ q ∈ hs, keep q.1.1.1 = true ∧ n = q.1.2) →
          ∀ v ∈ dep.hostsOf before, (dep.seedOf (dep.hostOf before m) ns).needs v = true → S.needs v = true) →
        Backs Out (Cut.kept X P (dep.hostsOf before) S) (walkQ (level [m]) ((hs.filter (keep ·.1.1.1)).map fun q => (q.1.2, q.2))) := by
    suffices ∀ (hs2 hs1 : List (((Name × List Name) × List Match) × Option (List Match)))
        (T2 : List ((Name × List Name) × List Match)), guardTrips dep.purges (unitTrips [m]) = hs1.map (·.1) ++ hs2.map (·.1) ++ T2 →
        Walked ((hs1 ++ hs2).map fun q => (q.1.2, q.2)) →
        (∀ ns : List (List Match), (∀ n ∈ ns, ∃ q ∈ hs1 ++ hs2, keep q.1.1.1 = true ∧ n = q.1.2) →
          ∀ v ∈ dep.hostsOf before, (dep.seedOf (dep.hostOf before m) ns).needs v = true → S.needs v = true) →
        Backs Out (Cut.kept X P (dep.hostsOf before) S) (walkQ (level [m]) ((hs1.filter (keep ·.1.1.1)).map fun q => (q.1.2, q.2))) →
        Backs Out (Cut.kept X P (dep.hostsOf before) S) (walkQ (level [m]) (((hs1 ++ hs2).filter (keep ·.1.1.1)).map fun q => (q.1.2, q.2))) from
      fun hs T2 ht hw hS => this hs [] T2 (by simpa using ht) (by simpa using hw) (by simpa using hS)
        (backs_paths (pathsOnly_paths _))
    intro hs2
    induction hs2 with
    | nil => intro hs1 _ _ _ _ h1; simpa using h1
    | cons q hs2 ih =>
      intro hs T2 ht hw hS ih'
      rw [show hs ++ q :: hs2 = hs ++ [q] ++ hs2 by simp] at hw hS ⊢
      refine ih (hs ++ [q]) T2 (by simpa using ht) hw hS ?_
      have ht' : guardTrips dep.purges (unitTrips [m]) = hs.map (·.1) ++ q.1 :: (hs2.map (·.1) ++ T2) := by simpa using ht
      have hw' : Walked (hs.map fun q => (q.1.2, q.2)) := fun p hp => hw p (by
        simp only [List.map_append]; exact List.mem_append_left _ (List.mem_append_left _ hp))
      rw [List.filter_append]
      cases hkq : keep q.1.1.1
      · simpa [hkq] using ih'
      simp only [List.filter_cons, hkq, ↓reduceIte, List.filter_nil, List.map_append, List.map_cons, List.map_nil,
        walkQ_snoc]
      have en : negativesOf [m] = (hs.map fun q => (q.1.2, q.2)).map (·.1) ++ q.1.2 :: (hs2.map (·.1) ++ T2).map (·.2) := by
        rw [negativesOf_guard dep.purges, ht']; simp
      obtain ⟨hok, hQ, hy⟩ := h.unit en hw' hdep
      have hE := fun F hF => hR F ((mem_negFeeds_dep _ _ _ (by simp [level_ne_nil]) F).2 ⟨_, q.1.2, _, en, hw', hF⟩)
      have hsub : Sub (cutAt dep (walkCut (Cut.unit dep.purges X P (dep.hostsOf before) m (dep.hostOf before m)) (hs.map fun q => (q.1.2, q.2)))
            (walkQ (P ++ level [m]) (hs.map fun q => (q.1.2, q.2))) q.1.2)
          (Cut.kept X P (dep.hostsOf before) S ++ walkQ (level [m]) ((hs.filter (keep ·.1.1.1)).map fun q => (q.1.2, q.2))) := by
        obtain ⟨hkd, hh, -⟩ := unit_kept (X := X) (P := P) (before := dep.hostsOf before) (host := dep.hostOf before m) ht' hs rfl
        rw [cutAt_seedOf hdep, hkd, hh, unit_feedAt ht' hs rfl, show ∀ S', (Cut.unit dep.purges X P (dep.hostsOf before) m (dep.hostOf before m)).baseOf S' =
          Cut.kept X P (dep.hostsOf before) S' ++ level [m] from fun _ => rfl, walkQ_append _ _ (level_ne_nil m)]
        refine (Sub.of_sublist ((List.Sublist.refl X).append (filter_sublist_filter _ fun x _ hc =>
          keep_mono (hS _ fun n hn => ?_) x hc))).append (Sub.walkQ (Sub.refl _) (level_ne_nil m) (level_ne_nil m)
            ((List.Sublist.map _ (filter_sublist_filter _ fun x hx hc => ?_))))
        · simp only [List.map_map, List.mem_cons, List.mem_map, List.mem_filter, Function.comp_def] at hn
          rcases hn with rfl | ⟨r, ⟨hr, hc⟩, rfl⟩
          · exact ⟨q, by simp, hkq, rfl⟩
          · exact ⟨r, by simp [hr], hk q.1 (ht' ▸ by simp) hkq _ (by simpa using hc), rfl⟩
        · exact hk q.1 (ht' ▸ by simp) hkq _ (by simpa using hc)
      rcases hw (q.1.2, q.2) (by simp) with hst | ⟨ns', hns', B', hB', hst⟩
      · rw [hst]
        exact ih'.addFilter (walkQ_ne_nil _ (level_ne_nil m)) ⟨_, hE _ (.inl rfl), hsub⟩
      · rw [hst]
        refine ih'.append ((backs_paths (pathsOnly_paths _)).append ?_)
        have hN : q.1.2 ∈ negativesOf [m] := en ▸ List.mem_append_right _ (.head _)
        obtain ⟨Bs, e, hu, rfl⟩ := (mem_levelComp _ _).1 hB'
        have hL := blocks_backs hdep _ _ ns' (LevelCtx.restore hok hQ hy hns') (fun F hF => hE F (.inr ⟨ns', hns', hF⟩))
          (fun _ => true) Bs [] (by simpa using e) hu (fun _ _ _ _ _ _ _ _ _ => rfl)
        rw [List.filter_eq_self.2 fun _ _ => rfl] at hL
        exact hL.mono (hsub.append (Sub.refl _))
  termination_by 2 * sizeOf [m]
  decreasing_by have := negativesOf_lt hN hns'; omega

  /-- **Each filter of the blocks a level's units hand on is backed after the
  level's context**, of the blocks of any units closed under needing. -/
  theorem blocks_backs (hdep : dep ≠ .written) : ∀ (X P ms : List Match), LevelCtx G0 X P [] ms →
      (∀ F ∈ levelFeeds dep (fun _ => []) X P [] ms, F ∈ Out) →
      ∀ (sel : Match → Bool) (Bs : List (Match × List Match)) (rest : List Match), ms = Bs.map (·.1) ++ rest →
        (∀ p ∈ Bs, p.2 ∈ unitComp p.1) →
        (∀ Bs1 u B Bs2, Bs = Bs1 ++ (u, B) :: Bs2 → sel u = true → ∀ v ∈ Bs1.map (·.1),
          keepBy (needed (dep.hostOf (Bs1.map (·.1)) u) (dep.hostsOf (Bs1.map (·.1)))) v = true → sel v = true) →
        Backs Out X ((Bs.filter (sel ·.1)).map (·.2)).flatten := by
    intro X P ms h hR sel Bs rest e hu hcl
    have hy := h.start.2
    suffices ∀ (Bs2 Bs1 : List (Match × List Match)), Bs = Bs1 ++ Bs2 →
        Backs Out X ((Bs1.filter (sel ·.1)).map (·.2)).flatten →
        Backs Out X (((Bs1 ++ Bs2).filter (sel ·.1)).map (·.2)).flatten from
      this Bs [] rfl (by simpa using backs_paths (Out := Out) (A := X) (F := []) nofun)
    intro Bs2
    induction Bs2 with
    | nil => intro Bs1 _ h1; simpa using h1
    | cons p Bs2 ih =>
      intro Bs1 eB acc
      obtain ⟨u, B⟩ := p
      rw [show Bs1 ++ (u, B) :: Bs2 = Bs1 ++ [(u, B)] ++ Bs2 by simp]
      refine ih _ (by simp [eB]) ?_
      rw [List.filter_append]
      cases hs : sel u
      · simpa [hs] using acc
      simp only [List.filter_cons, hs, ↓reduceIte, List.filter_nil, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
      have hu1 : ∀ p ∈ Bs1, p.2 ∈ unitComp p.1 := fun p hp => hu p (eB ▸ List.mem_append_left _ hp)
      have ems : ms = Bs1.map (·.1) ++ u :: (Bs2.map (·.1) ++ rest) := by simp [e, eB]
      have hm := LevelCtx.steps Bs1 (by rw [ems] at h; exact h) hu1
      simp only [List.nil_append] at hm
      have hyu : Hygiene G0 P [Bs1.map (·.1) ++ u :: (Bs2.map (·.1) ++ rest)] := ems ▸ hy
      have hnd := (List.nodup_append.1 (by simpa [declared_append] using hyu.nodup :
        (names P ++ (declaredMatches (Bs1.map (·.1)) ++ declaredMatches (u :: (Bs2.map (·.1) ++ rest)))).Nodup)).2.1
      obtain ⟨hist, he, hw, hB⟩ := (mem_negComp _ _ _).1 (hu (u, B) (eB ▸ by simp))
      obtain ⟨hs1, h1, h2⟩ := pair_up (guardTrips dep.purges (unitTrips [u])) hist (by rw [← negativesOf_guard]; exact he)
      have hU := unit_backs hdep hm (fun F hF => hR F ((mem_levelFeeds_dep _ _ _ _ _).2
          ⟨Bs1, u, _, ems, hu1, hF⟩)) (fun _ => true) (fun _ _ _ _ _ => rfl) (dep.hostOf (Bs1.map (·.1)) u) hs1 []
        (by simp [h1]) (by rw [h2]; exact hw) fun ns hns v hv => seedOf_host_needs (fun n hn => by
          obtain ⟨q, hq, -, rfl⟩ := hns n hn
          rw [negativesOf_guard dep.purges, ← h1]; exact List.mem_map_of_mem (List.mem_map_of_mem hq))
          (by
            obtain ⟨b, hb, L', rfl, -⟩ := mem_hostsOf hv
            rw [hostOf_unknown]; exact not_declared_unit (by rw [declared_append]; exact hnd) hb)
      have hk1 := hosts_keep (dep := dep) (dep.hostOf (Bs1.map (·.1)) u) (List.nodup_append.1 hnd).1
      rw [List.filter_eq_self.2 fun _ _ => rfl, h2, ← hB, Cut.kept] at hU
      rw [List.filter_congr fun y _ => hk1 y, keepBy_eq hyu hu1 fun v hv => (List.mem_filter.1 hv).1] at hU
      refine acc.append (hU.mono ((Sub.refl X).append (Sub.of_sublist ?_)))
      rw [← List.flatMap_def, ← List.flatMap_def]
      refine sublist_flatMap (fun p : Match × List Match => p.2) (filter_sublist_filter _ fun x hx hc => ?_)
      exact hcl Bs1 u B Bs2 eB hs _ (List.mem_map_of_mem hx) ((hk1 x.1).trans hc)
  termination_by _ _ ms => 2 * sizeOf ms + 1
  decreasing_by have := sizeOf_unit_le (show u ∈ ms by simp [ems]); omega
end

/-- **Each filter of an excluding feed is backed**: its cut keeps the context,
the blocks its seed needs, and of the unit's conditions before it those it
holds the states of, each closed under depending. -/
theorem excluding_backs (hdep : dep ≠ .written) : ∀ (X P ms : List Match), LevelCtx G0 X P [] ms →
    (∀ F ∈ levelFeeds dep (fun _ => []) X P [] ms, F ∈ Out) → Backs Out [] X →
    ∀ F ∈ levelFeeds dep (fun _ => []) X P [] ms, Backs Out [] F
  | X, P, ms, h, hR, hX, F, hF => by
    obtain ⟨Bs, m, post, e, hu, hF'⟩ := (mem_levelFeeds_dep _ _ _ _ _).1 hF
    have hne : P ++ (Bs.map (·.2)).flatten ++ level [m] ≠ [] := by simp [level_ne_nil]
    simp only [List.nil_append] at hF'
    obtain ⟨hist, N, post', en, hw, hF'⟩ := (mem_negFeeds_dep _ _ _ hne F).1 hF'
    have hy := h.start.2
    rw [e] at hy
    have hm := LevelCtx.steps Bs (by rw [e] at h; exact h) hu
    simp only [List.nil_append] at hm
    obtain ⟨hok, hQ, hyQ⟩ := hm.unit en hw hdep
    have hin : ∀ F', (F' ∈ negFeeds dep (fun _ => []) (Cut.unit dep.purges X (P ++ (Bs.map (·.2)).flatten) (dep.hostsOf (Bs.map (·.1))) m
        (dep.hostOf (Bs.map (·.1)) m)) (P ++ (Bs.map (·.2)).flatten ++ level [m]) (negativesOf [m])) → F' ∈ Out := fun F' hF' =>
      hR F' ((mem_levelFeeds_dep _ _ _ _ _).2 ⟨Bs, m, post, e, hu, by simpa using hF'⟩)
    have hnd := (List.nodup_append.1 (by simpa using hy.nodup :
      (names P ++ declaredMatches (Bs.map (·.1) ++ m :: post)).Nodup)).2.1
    have hL := (List.nodup_append.1 (declared_append _ _ ▸ hnd)).1
    -- the excluding feed at `N`
    have hE : Backs Out [] (cutAt dep (walkCut (Cut.unit dep.purges X (P ++ (Bs.map (·.2)).flatten) (dep.hostsOf (Bs.map (·.1))) m
        (dep.hostOf (Bs.map (·.1)) m)) hist)
        (walkQ (P ++ (Bs.map (·.2)).flatten ++ level [m]) hist) N ++ level N) := by
      have en' := en
      rw [negativesOf_guard dep.purges, List.map_eq_append_iff] at en'
      obtain ⟨T1, T2', ht, eT1, eT2⟩ := en'
      obtain ⟨t, T2, rfl, -, -⟩ := List.map_eq_cons_iff.1 eT2
      obtain ⟨hs1, h1, rfl⟩ := pair_up T1 hist eT1
      obtain ⟨hkd, hh, -⟩ := unit_kept (X := X) (P := P ++ (Bs.map (·.2)).flatten) (before := dep.hostsOf (Bs.map (·.1)))
        (host := dep.hostOf (Bs.map (·.1)) m) ht hs1 h1
      rw [cutAt_seedOf hdep, hkd, hh, unit_feedAt ht hs1 h1]
      generalize hS : dep.seedOf (dep.hostOf (Bs.map (·.1)) m) _ = S
      rw [show (Cut.unit dep.purges X (P ++ (Bs.map (·.2)).flatten) (dep.hostsOf (Bs.map (·.1))) m (dep.hostOf (Bs.map (·.1)) m)).baseOf S =
        Cut.kept X (P ++ (Bs.map (·.2)).flatten) (dep.hostsOf (Bs.map (·.1))) S ++ level [m] from rfl,
        walkQ_append _ _ (level_ne_nil m)]
      refine Backs.append (Backs.append (Backs.append hX ?_) ?_) (backs_paths (pathsOnly_paths _))
      · have hk1 := hosts_keep (dep := dep) S hL
        rw [List.filter_congr fun y _ => hk1 y, keepBy_eq hy hu fun v hv => (List.mem_filter.1 hv).1]
        refine blocks_backs hdep X P ms h hR _ Bs (m :: post) e hu fun Bs1 u B Bs2 eB hs v hv hkv => ?_
        rw [← hk1] at hs ⊢
        exact keep_trans_hosts (L2 := Bs2.map (·.1)) hL (by simp [eB]) hs hkv
      · have hmn := nodup_unit (ms := Bs.map (·.1) ++ m :: post) (m := m) hnd (by simp)
        refine unit_backs hdep hm hin (t.1.2.contains ·) (fun q hq hk y hy => List.contains_iff_mem.2
          (guarded_closed dep.purges hmn (trips_closed hmn) t (by rw [ht]; simp) q hq (List.contains_iff_mem.1 hk) y hy)) S hs1 (t :: T2)
          (by rw [ht, ← h1]) hw fun ns hns v _ hv => hS ▸ seedOf_needs_mono (fun n hn => ?_) hv
        obtain ⟨q, hq, hkq, rfl⟩ := hns n hn
        refine .tail _ ?_
        simp only [List.map_map, Function.comp_def]
        exact List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq, hkq⟩, rfl⟩
    rcases hF' with rfl | ⟨N', hN', hF'⟩
    · exact hE
    · have := restore_lt (e ▸ List.mem_append_right _ (.head _)) (en ▸ List.mem_append_right _ (.head _)) hN'
      exact excluding_backs hdep _ _ N' (LevelCtx.restore hok hQ hyQ hN') (fun F hF => hin F
        ((mem_negFeeds_dep _ _ _ hne F).2 ⟨hist, N, post', en, hw, .inr ⟨N', hN', hF⟩⟩)) hE F hF'
termination_by _ _ ms => sizeOf ms

/-- **Each feed of a level and the levels after it has each filter backed.** -/
theorem walk_backs (hdep : dep ≠ .written) : ∀ (segs : List (List Match)) (X P ms : List Match), LevelCtx G0 X P [] ms →
    Hygiene G0 P [ms ++ segs.flatten] →
    (∀ F ∈ levelFeeds dep (segK dep (fun P => [P]) segs) X P [] ms, F ∈ Out) → Backs Out [] X → Backs Out [] P →
    ∀ F ∈ levelFeeds dep (segK dep (fun P => [P]) segs) X P [] ms, Backs Out [] F
  | segs, X, P, ms, h, hy, hR, hX, hP, F, hF => by
    have hR' : ∀ F ∈ levelFeeds dep (fun _ => []) X P [] ms, F ∈ Out :=
      fun F hF => hR F ((levelFeeds_mem dep _ X P [] ms F).2 (.inl hF))
    rcases (levelFeeds_mem dep _ X P [] ms F).1 hF with hF | ⟨B, hB, hF⟩
    · exact excluding_backs hdep X P ms h hR' hX F hF
    have hin : ∀ F', F' ∈ segK dep (fun P => [P]) segs (P ++ B) → F' ∈ Out :=
      fun F' hF' => hR F' ((levelFeeds_mem dep _ X P [] ms F').2 (.inr ⟨B, hB, hF'⟩))
    have hyB := hygiene_comp hy hB
    obtain ⟨Bs, e, hu, rfl⟩ := (mem_levelComp ms _).1 hB
    have hPB : Backs Out [] (P ++ (Bs.map (·.2)).flatten) := by
      have := blocks_backs hdep X P ms h hR' (fun _ => true) Bs [] (by simpa using e) hu (fun _ _ _ _ _ _ _ _ _ => rfl)
      rw [List.filter_eq_self.2 fun _ _ => rfl] at this
      exact hP.append (this.mono h.start.1)
    match segs, hF, hin with
    | [], hF, _ =>
      rw [segK, List.mem_singleton] at hF
      exact hF ▸ hPB
    | ms' :: segs', hF, hin =>
      rw [List.flatten_cons] at hyB
      have hB' := LevelCtx.steps (rest := []) Bs (by simpa [e] using h) hu
      exact walk_backs hdep segs' _ _ ms' (hB'.next hyB) hyB hin hPB hPB F hF
termination_by segs => segs.length

end Walk

section Semantic
variable {g : Graph} {B : List Fact} {env : Env} {Out : List (List Match)} {G0 : List Name}

theorem scoped_prefix {S : List Name} {Pre post : List Match} {u : Label} {cs1 cs2 : List Condition}
    (h : ScopedMatches S (Pre ++ .mk u (cs1 ++ cs2) :: post)) : ScopedMatches S (Pre ++ [.mk u cs1]) := by
  obtain ⟨h1, h2, -⟩ := scopedMatches_append.1 h
  exact scopedMatches_append.2 ⟨h1, (scopedConditions_iff _).2 fun c hc => (scopedConditions_iff _).1 h2 c
    (List.mem_append_left _ hc), trivial⟩

/-- **A feed whose filters are backed reads on the replica what it reads on the
replicator**: a filter's witness on the replicator extends a tuple of the feed
backing it, which binds only facts the replica holds. -/
theorem eval_backs (hf : Fresh g B) (hO : ∀ E ∈ Out, Kept g B env E ∧ ScopedMatches G0 E) :
    ∀ (F Pre : List Match) (e σ : Env), FeedShape F → ScopedMatches G0 (Pre ++ F) → (names (Pre ++ F)).Nodup →
      (∀ x ∈ names (Pre ++ F), x ∉ G0) → Backs Out Pre F → e ∈ evalMatches (g ++ B) env Pre → Settled B e →
      σ ∈ evalMatches g e F → σ ∈ evalMatches (g ++ B) e F
  | [], _, _, _, _, _, _, _, _, _, _, h => h
  | .mk u cs :: rest, Pre, e, σ, hs, hsc, hnd, hord, hb, he, hse, hσ => by
    obtain ⟨f, hfg, ht, hc, hr⟩ := mem_evalMatches_cons.mp hσ
    have hfg' : f ∈ g ++ B := List.mem_append_left _ hfg
    have hsτ := hse.bind (n := u.name) fun b hb => hf.idNew f hfg b hb
    -- each condition, in order, holds on the replicator
    have key : ∀ cs2 cs1, cs = cs1 ++ cs2 → allHold (g ++ B) (e.bind u.name f.id) u.name cs1 = true →
        allHold g (e.bind u.name f.id) u.name cs2 = true → allHold (g ++ B) (e.bind u.name f.id) u.name cs2 = true := by
      intro cs2
      induction cs2 with
      | nil => intros; rfl
      | cons c cs2 ih =>
        intro cs1 hcs h1 h2
        simp only [allHold, Bool.and_eq_true] at h2 ⊢
        have hτ : e.bind u.name f.id ∈ evalMatches (g ++ B) env (Pre ++ [.mk u cs1]) :=
          mem_evalMatches_append.2 ⟨e, he, mem_evalMatches_cons.2 ⟨f, hfg', ht, h1, by simp [evalMatches]⟩⟩
        have hc' : holds (g ++ B) (e.bind u.name f.id) u.name c = true := by
          rcases hs _ (List.mem_cons_self ..) c (by simp [Match.conditions, hcs]) with hp | ⟨N, rfl, hN⟩
          · have := allHold_paths_fresh hf hsτ (u := u.name) (cs := [c]) (by simpa using hp)
            simp only [allHold, Bool.and_true] at this
            exact this ▸ h2.1
          · have h0 : evalMatches g (e.bind u.name f.id) N = [] := by simpa [holds] using h2.1
            suffices evalMatches (g ++ B) (e.bind u.name f.id) N = [] by simp [holds, this]
            refine List.eq_nil_iff_forall_not_mem.2 fun w hw => ?_
            obtain ⟨C, hCO, hC⟩ := hb [] u cs1 N cs2 rest (by simp [hcs])
            have hsc' : ScopedMatches G0 (Pre ++ [.mk u cs1]) := scoped_prefix (cs2 := .existential false N :: cs2)
              (post := rest) (by simpa [hcs] using hsc)
            have hnm : names (Pre ++ [.mk u cs1]) = names Pre ++ [u.name] := by simp [names]
            have hnd' : (names (Pre ++ [.mk u cs1])).Nodup := by
              rw [hnm]; exact (List.sublist_append_left _ _).nodup (by simpa [names] using hnd)
            obtain ⟨ρ, hρ, aρ⟩ := restrict (by simpa using hC) (scopedMatches_append.1 (hO _ hCO).2).1 hsc' hnd'
              (fun x hx => hord x (by rw [hnm] at hx; simp [names] at hx ⊢; exact hx.imp_right .inl)) hτ
            obtain ⟨hK, hscE⟩ := hO _ hCO
            have hscN := (scopedMatches_append.1 hscE).2
            obtain ⟨w', hw', aw⟩ := evalMatches_agree _ N _ _ ρ hscN (fun x hx => aρ x (by
              rw [mem_scopeAfter] at hx; exact List.mem_append.2 hx.symm)) w hw
            have hw'E : w' ∈ evalMatches (g ++ B) env (C ++ N) := mem_evalMatches_append.2 ⟨ρ, hρ, hw'⟩
            have hndN := (List.nodup_append.1 (by simpa [names_append] using hK.1 : (names C ++ names N).Nodup)).2.1
            have hsw : Settled B w := settled_of_on hsτ hw fun x hx id hx' =>
              hK.2 w' hw'E x id (by rw [← aw x (List.mem_append_right _ hx)]; exact hx')
            have := evalMatches_paths_antitone hf hN.shape hndN hsτ hw hsw
            rw [h0] at this; simp at this
        exact ⟨hc', ih (cs1 ++ [c]) (by simp [hcs]) (by rw [allHold_append]; simp [h1, allHold, hc']) h2.2⟩
    refine mem_evalMatches_cons.2 ⟨f, hfg', ht, key cs [] rfl rfl hc, ?_⟩
    exact eval_backs hf hO rest (Pre ++ [.mk u cs]) _ σ (fun m hm => hs m (List.mem_cons_of_mem _ hm))
      (by simpa using hsc) (by simpa using hnd) (by simpa using hord)
      (fun Pre' u' cs1 N cs2 post e' => by
        obtain ⟨C, h1, h2⟩ := hb (.mk u cs :: Pre') u' cs1 N cs2 post (by simp [e'])
        exact ⟨C, h1, by simpa using h2⟩)
      (mem_evalMatches_append.2 ⟨e, he, mem_evalMatches_cons.2 ⟨f, hfg', ht, key cs [] rfl rfl hc, by simp [evalMatches]⟩⟩)
      hsτ hr

end Semantic


variable {g : Graph} {B : List Fact} {env : Env}

/-- **A feed cut at what its condition depends on, or at what its own paths
need, reads only what the feeds of its cut deliver**, for a specification
whose descendants each declare a label once. -/
theorem cutFeeds_local_distinct {dep : Cutting} (hdep : dep ≠ .written) {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    (hf : Fresh g B) (henv : Settled B env) (hdel : ∀ id ∈ deliver (buildFeedsBy dep s) (g ++ B) env, Outside B id) :
    ∀ f ∈ buildFeedsBy dep s, ∀ σ, σ ∈ evalMatches g env f.matchList ↔ σ ∈ evalMatches (g ++ B) env f.matchList := by
  have hroot : ∀ F ∈ levelFeeds dep (projectionFeeds dep s.projection) [] [] [] s.matchList,
      RootedOnce (s.given.map (·.name)) F ∧ ScopedMatches (s.given.map (·.name)) F := fun F hF => by
    obtain ⟨F', hF', hsub, hsc, -⟩ := cut_partner hdep hwf hd F hF
    exact ⟨(walk_rootedOnce hwf hd hr F' hF').of_sub hsub hsc, hsc⟩
  have hall := feedsOf_settled (fun F hF => (hroot F hF).1) hf henv fun f hf id hid => hdel id (List.mem_flatMap.2 ⟨f, hf, hid⟩)
  intro f hfm σ
  have hshape := buildFeedsBy_feedShape dep s f hfm
  obtain ⟨F, hF, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hfm).1
  obtain ⟨⟨-, hnd, hord⟩, hsc⟩ := hroot F hF
  refine ⟨fun h => ?_, fun h => evalMatches_paths_antitone hf hshape hnd henv h (hall F hF σ h)⟩
  obtain ⟨y, hy, hFy⟩ := (mem_walk dep s F).1 hF
  have hyg := hygiene_top (hwf _ (segment_descendant hy)) (hd _ (segment_descendant hy))
  have hb := walk_backs hdep y.1 [] [] s.matchList (LevelCtx.top hyg) (by simpa using hyg)
    (fun F hF => (mem_walk dep s F).2 ⟨y, hy, hF⟩) (backs_paths nofun) (backs_paths nofun) F hFy
  exact eval_backs hf (fun E hE => ⟨⟨(hroot E hE).1.2.1, hall E hE⟩, (hroot E hE).2⟩)
    F [] env σ hshape (by simpa using hsc) (by simpa using hnd) (by simpa using hord) hb (by simp [evalMatches])
    henv h

/-- **A feed of a cut reads only what the feeds of its cut deliver**, of the
read renamed (`withDistinctLabels`), as a port builds them: `feeds_local`,
for the feeds cut at what each condition depends on, or at what its own
paths need. -/
theorem cutFeeds_local {dep : Cutting} (hdep : dep ≠ .written) {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) (hf : Fresh g B) (henv : Settled B env)
    (hdel : ∀ id ∈ deliver (buildFeedsBy dep (withDistinctLabels s)) (g ++ B) env, Outside B id) :
    ∀ f ∈ buildFeedsBy dep (withDistinctLabels s), ∀ σ,
      σ ∈ evalMatches g env f.matchList ↔ σ ∈ evalMatches (g ++ B) env f.matchList :=
  cutFeeds_local_distinct hdep (withDistinctLabels_descendants_wellFormed hwf) (withDistinctLabels_distinct s)
    (withDistinctLabels_rooted hr) hf henv hdel

/-- **A dependent feed reads only what the dependent feeds deliver**, for a
specification whose descendants each declare a label once. -/
theorem dependentFeeds_local_distinct {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    (hf : Fresh g B) (henv : Settled B env) (hdel : ∀ id ∈ deliver (dependentFeeds s) (g ++ B) env, Outside B id) :
    ∀ f ∈ dependentFeeds s, ∀ σ, σ ∈ evalMatches g env f.matchList ↔ σ ∈ evalMatches (g ++ B) env f.matchList :=
  cutFeeds_local_distinct (by decide) hwf hd hr hf henv hdel

/-- **A dependent feed reads only what the dependent feeds deliver.** A replica
`g` that holds every fact the dependent feeds of `s` deliver on the
replicator's graph `g ++ B` finds, for each dependent feed, the solutions the
replicator finds: `feeds_local`, for the feeds cut at what each condition
depends on. The feeds are those of the renamed specification
(`withDistinctLabels`), as a port builds them. -/
theorem dependentFeeds_local {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) (hf : Fresh g B) (henv : Settled B env)
    (hdel : ∀ id ∈ deliver (dependentFeeds (withDistinctLabels s)) (g ++ B) env, Outside B id) :
    ∀ f ∈ dependentFeeds (withDistinctLabels s), ∀ σ,
      σ ∈ evalMatches g env f.matchList ↔ σ ∈ evalMatches (g ++ B) env f.matchList :=
  cutFeeds_local (by decide) hwf hr hf henv hdel

/-- **An own-paths feed reads only what the own-paths feeds deliver**
(jinaga-spec#165 T17): `dependentFeeds_local`, for the feeds cut at what each
condition's own paths need, of the renamed specification. -/
theorem ownFeeds_local {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) (hf : Fresh g B) (henv : Settled B env)
    (hdel : ∀ id ∈ deliver (ownFeeds (withDistinctLabels s)) (g ++ B) env, Outside B id) :
    ∀ f ∈ ownFeeds (withDistinctLabels s), ∀ σ,
      σ ∈ evalMatches g env f.matchList ↔ σ ∈ evalMatches (g ++ B) env f.matchList :=
  cutFeeds_local (by decide) hwf hr hf henv hdel

end JinagaSpec
