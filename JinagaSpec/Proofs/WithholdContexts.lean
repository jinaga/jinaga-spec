import JinagaSpec.Proofs.Withhold

/-!
# The contexts of a read are closed under witnesses

`contexts_witnessClosed`: each guard of a context of a well-formed read with
distinct labels has a witness context (`WitnessClosed`), and each context is
hygienic (`CtxOK`). Neither depends on the cut.
-/
namespace JinagaSpec

theorem needed_sublist {m : Match} : ∀ pre : List Match, (needed m pre).Sublist pre
  | [] => by simp [needed]
  | h :: t => by
    change (if _ then h :: needed m t else needed m t).Sublist _
    split
    · exact (needed_sublist t).cons_cons h
    · exact (needed_sublist t).cons h

theorem needed_cons {m h x : Match} {t : List Match} (hx : x ∈ needed m t) : x ∈ needed m (h :: t) := by
  change x ∈ (if _ then h :: needed m t else needed m t); split <;> simp [hx]

/-- **What a needed match needs is needed.** -/
theorem needed_closed {m v : Match} {a2 : List Match} : ∀ {a1 : List Match}, (a1 ++ v :: a2).Nodup →
    v ∈ needed m (a1 ++ v :: a2) → ∀ x ∈ needed v a1, x ∈ needed m (a1 ++ v :: a2)
  | [], _, _, x, hx => by simp [needed] at hx
  | h :: a1, hnd, hv, x, hx => by
    have hvh : v ≠ h := fun e => (List.nodup_cons.1 hnd).1 (by simp [e])
    have hv' : v ∈ needed m (a1 ++ v :: a2) := by
      change v ∈ (if _ then h :: needed m _ else needed m _) at hv
      split at hv
      · exact (List.mem_cons.1 hv).resolve_left hvh
      · exact hv
    have ih := needed_closed (List.nodup_cons.1 hnd).2 hv'
    change x ∈ (if _ then h :: needed v a1 else needed v a1) at hx
    split at hx
    · rename_i hn
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨y, hy, e⟩ := List.any_eq_true.1 hn
        have hc : ((m :: needed m (a1 ++ v :: a2)).any fun y => y.needs x) = true :=
          List.any_eq_true.2 ⟨y, (List.mem_cons.1 hy).elim (fun e => by rw [e]; exact .tail _ hv')
            fun hy => .tail _ (ih y hy), e⟩
        change x ∈ (if _ then x :: needed m _ else needed m _)
        split
        · exact .head _
        · exact absurd hc ‹_›
      · exact needed_cons (ih x hx)
    · exact needed_cons (ih x hx)

theorem sublist_of_subset_sublist {α : Type} : ∀ {a l1 l2 : List α}, a.Nodup → l1.Sublist a → l2.Sublist a →
    (∀ x ∈ l1, x ∈ l2) → l1.Sublist l2
  | [], _, _, _, h1, _, _ => by rw [List.sublist_nil.1 h1]; exact List.nil_sublist _
  | h :: t, l1, l2, hnd, h1, h2, hs => by
    have ht := (List.nodup_cons.1 hnd)
    cases h1 with
    | cons _ h1 =>
      cases h2 with
      | cons _ h2 => exact sublist_of_subset_sublist ht.2 h1 h2 hs
      | cons_cons _ h2 =>
        exact (sublist_of_subset_sublist ht.2 h1 h2 fun x hx =>
          (List.mem_cons.1 (hs x hx)).resolve_left fun e => ht.1 (e ▸ h1.subset hx)).cons _
    | cons_cons _ h1 =>
      cases h2 with
      | cons _ h2 => exact absurd (h2.subset (hs h (.head _))) ht.1
      | cons_cons _ h2 =>
        exact (sublist_of_subset_sublist ht.2 h1 h2 fun x hx =>
          (List.mem_cons.1 (hs x (.tail _ hx))).resolve_left fun e => ht.1 (e ▸ h1.subset hx)).cons_cons _

theorem needed_unit_sublist {m v : Match} {a1 a2 : List Match} (hnd : (a1 ++ v :: a2).Nodup)
    (hv : v ∈ needed m (a1 ++ v :: a2)) : (needed v a1 ++ [v]).Sublist (needed m (a1 ++ v :: a2)) :=
  sublist_of_subset_sublist hnd (((needed_sublist a1).append (List.Sublist.refl [v])).trans (by simp))
    (needed_sublist _) fun x hx => (List.mem_append.1 hx).elim (needed_closed hnd hv x) fun hx => by
      rw [List.mem_singleton.1 hx]; exact hv

theorem level_sublist {a b : List Match} (h : a.Sublist b) : (level a).Sublist (level b) := by
  induction h with
  | slnil => exact .refl _
  | @cons l1 l2 x _ ih =>
    rw [show x :: l2 = [x] ++ l2 from rfl, level_append]; exact ih.trans (List.sublist_append_right _ _)
  | @cons_cons l1 l2 x _ ih =>
    rw [show x :: l1 = [x] ++ l1 from rfl, show x :: l2 = [x] ++ l2 from rfl, level_append, level_append]
    exact ih.append_left _

theorem negativesOf_sublist {a b : List Match} (h : a.Sublist b) : (negativesOf a).Sublist (negativesOf b) := by
  induction h with
  | slnil => exact .refl _
  | @cons l1 l2 x _ ih =>
    rw [show x :: l2 = [x] ++ l2 from rfl, negativesOf_append]; exact ih.trans (List.sublist_append_right _ _)
  | @cons_cons l1 l2 x _ ih =>
    rw [show x :: l1 = [x] ++ l1 from rfl, show x :: l2 = [x] ++ l2 from rfl, negativesOf_append, negativesOf_append]
    exact ih.append_left _

theorem mem_negativesOf_unit {ns : List Match} : ∀ {L : List Match}, ns ∈ negativesOf L → ∃ v ∈ L, ns ∈ negativesOf [v]
  | [], h => by simp [negativesOf, flatten, flattenMatches] at h
  | x :: L, h => by
    rw [show x :: L = [x] ++ L from rfl, negativesOf_append] at h
    rcases List.mem_append.1 h with h | h
    · exact ⟨x, .head _, h⟩
    · obtain ⟨v, hv, h⟩ := mem_negativesOf_unit h; exact ⟨v, .tail _ hv, h⟩

/-! ## Witness contexts -/

/-- A context after the frame `c0`, `g0`. -/
abbrev framed (c0 : List Match) (g0 : List (List Match)) (p : List Match × List (List Match)) :
    List Match × List (List Match) := (c0 ++ p.1, g0 ++ p.2)

/-- Each guard of the frame has a smaller witness context within it: a
context, then the guard's level, a witness context. -/
def FrameOK (reps ctxs : List (List Match × List (List Match))) (c0 : List Match) (g0 : List (List Match)) : Prop :=
  ∀ ns ∈ g0, ∃ c gs, (c, gs) ∈ ctxs ∧ (∃ gs' ⊆ gs, (c ++ level ns, gs') ∈ reps) ∧ c.Sublist c0 ∧ gs ⊆ g0 ∧
    Smaller (c, gs) (c0, g0)

/-- The witness contexts of a context's guards. -/
abbrev HasWitness (reps ctxs : List (List Match × List (List Match))) (p : List Match × List (List Match)) : Prop :=
  FrameOK reps ctxs p.1 p.2

theorem smaller_append {q : List Match × List (List Match)} {c0 X : List Match} {g0 Y : List (List Match)}
    (h : Smaller q (c0, g0)) : Smaller q (c0 ++ X, g0 ++ Y) := by
  simp only [Smaller, Prod.lex_def, List.length_append] at h ⊢; omega

theorem smaller_of {c c' : List Match} {gs gs' : List (List Match)} (h1 : c.length ≤ c'.length)
    (h2 : gs.length < gs'.length) : Smaller (c, gs) (c', gs') := by
  simp only [Smaller, Prod.lex_def]; omega

/-- A frame stays a frame when it grows. -/
theorem FrameOK.append {reps ctxs : List (List Match × List (List Match))} {c0 X : List Match} {g0 Y : List (List Match)}
    (h : FrameOK reps ctxs c0 g0) : ∀ ns ∈ g0, ∃ c gs, (c, gs) ∈ ctxs ∧ (∃ gs' ⊆ gs, (c ++ level ns, gs') ∈ reps) ∧
      c.Sublist (c0 ++ X) ∧ gs ⊆ g0 ++ Y ∧ Smaller (c, gs) (c0 ++ X, g0 ++ Y) := fun ns hns =>
  let ⟨c, gs, h1, h2, hc, hg, hl⟩ := h ns hns
  ⟨c, gs, h1, h2, hc.trans (List.sublist_append_left _ _), fun _ hn => List.mem_append_left _ (hg hn), smaller_append hl⟩

/-- The witness of a guard of a unit `v` of a level: its plain context, then
the guard's level, sublists of `L` and of its guards, and smaller. -/
theorem unit_witness {v : Match} {a1 L : List Match} (hs : (needed v a1 ++ [v]).Sublist L) {ns : List Match}
    (hns : ns ∈ negativesOf [v]) (c0 : List Match) (g0 : List (List Match)) :
    (c0 ++ level (needed v a1 ++ [v])).Sublist (c0 ++ level L) ∧
      g0 ++ negativesOf (needed v a1) ⊆ g0 ++ negativesOf L ∧
      Smaller (c0 ++ level (needed v a1 ++ [v]), g0 ++ negativesOf (needed v a1)) (c0 ++ level L, g0 ++ negativesOf L) := by
  have hn := negativesOf_sublist hs
  have hl : (negativesOf (needed v a1)).length < (negativesOf (needed v a1 ++ [v])).length := by
    rw [negativesOf_append, List.length_append]; have := List.length_pos_of_mem hns; omega
  refine ⟨(level_sublist hs).append_left _, fun n h => ?_, smaller_of ?_ ?_⟩
  · rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (hn.subset (by rw [negativesOf_append]; exact List.mem_append_left _ h))
  · simpa using (level_sublist hs).length_le
  · simpa using Nat.lt_of_lt_of_le hl hn.length_le

section
variable {reps ctxs : List (List Match × List (List Match))} {c0 : List Match} {g0 : List (List Match)}

/-- The plain context and a witness context of a unit `v` of a level, framed,
are a context and a witness context. -/
theorem unit_ctxs {ms a1 a2 : List Match} {v : Match} (hsub : ∀ p ∈ levelContexts true ms, framed c0 g0 p ∈ ctxs)
    (hrep : ∀ p ∈ levelContexts false ms, framed c0 g0 p ∈ reps)
    (e : ms = a1 ++ v :: a2) {ns : List Match} (hns : ns ∈ negativesOf [v]) :
    (c0 ++ level (needed v a1 ++ [v]), g0 ++ negativesOf (needed v a1)) ∈ ctxs ∧
      (c0 ++ level (needed v a1 ++ [v]) ++ level ns, g0 ++ negativesOf (needed v a1)) ∈ reps := by
  constructor
  · simpa using hsub _ (.tail _ ((mem_contextsIn _ _ _ _).2 ⟨a1, v, a2, e,
      List.mem_map.2 ⟨([], []), by simp [belowOf], rfl⟩⟩))
  · simpa using hrep _ (.tail _ ((mem_contextsIn _ _ _ _).2 ⟨a1, v, a2, e, List.mem_map.2
      ⟨(level ns, []), by simp only [belowOf]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨ns, hns, .head _⟩),
        rfl⟩⟩))

/-- **A framed level adds to the frame what a unit needs**: each guard of a
unit's needed matches has a witness context within them. -/
theorem frameOK_needed {ms a b : List Match} {m : Match} (hnd : ms.Nodup)
    (hsub : ∀ p ∈ levelContexts true ms, framed c0 g0 p ∈ ctxs) (hrep : ∀ p ∈ levelContexts false ms, framed c0 g0 p ∈ reps)
    (h0 : FrameOK reps ctxs c0 g0) (e : ms = a ++ m :: b) :
    FrameOK reps ctxs (c0 ++ level (needed m a)) (g0 ++ negativesOf (needed m a)) := by
  intro ns hns
  rcases List.mem_append.1 hns with hns | hns
  · exact h0.append ns hns
  obtain ⟨v, hv, hnv⟩ := mem_negativesOf_unit hns
  obtain ⟨a1, a2, rfl⟩ := List.append_of_mem (needed_sub hv)
  have hnd' : (a1 ++ v :: a2).Nodup := (e ▸ hnd : (a1 ++ v :: a2 ++ m :: b).Nodup).sublist (by simp)
  obtain ⟨h1, h2⟩ := unit_ctxs hsub hrep (show ms = a1 ++ v :: (a2 ++ m :: b) by simp [e]) hnv
  obtain ⟨hc, hg, hl⟩ := unit_witness (needed_unit_sublist hnd' hv) hnv c0 g0
  exact ⟨_, _, h1, ⟨_, fun _ h => h, h2⟩, hc, hg, hl⟩

/-- A framed level adds itself to the frame: the witnesses of its row. -/
theorem frameOK_level {ms : List Match} (hsub : ∀ p ∈ levelContexts true ms, framed c0 g0 p ∈ ctxs)
    (hrep : ∀ p ∈ levelContexts false ms, framed c0 g0 p ∈ reps)
    (h0 : FrameOK reps ctxs c0 g0) : FrameOK reps ctxs (c0 ++ level ms) (g0 ++ negativesOf ms) := by
  intro ns hns
  rcases List.mem_append.1 hns with hns | hns
  · exact h0.append ns hns
  obtain ⟨v, hv, hnv⟩ := mem_negativesOf_unit hns
  obtain ⟨a1, a2, rfl⟩ := List.append_of_mem hv
  obtain ⟨h1, h2⟩ := unit_ctxs hsub hrep rfl hnv
  obtain ⟨hc, hg, hl⟩ := unit_witness (L := a1 ++ v :: a2)
    (((needed_sublist a1).append (List.Sublist.refl [v])).trans (by simp)) hnv c0 g0
  exact ⟨_, _, h1, ⟨_, fun _ h => h, h2⟩, hc, hg, hl⟩

/-- **Each guard of a framed context has a witness context**, when each guard of
the frame does, at any depth of restoration. -/
theorem framed_closed (H : List Match → Prop)
    (hH : ∀ L, H L → L.Nodup ∧ ∀ m ∈ L, ∀ ns ∈ negativesOf [m], ∀ ns' ∈ negativesOf ns, H ns') :
    ∀ (ms : List Match) (c0 : List Match) (g0 : List (List Match)), H ms →
      (∀ p ∈ levelContexts true ms, framed c0 g0 p ∈ ctxs) → (∀ p ∈ levelContexts false ms, framed c0 g0 p ∈ reps) →
      FrameOK reps ctxs c0 g0 → ∀ p ∈ levelContexts true ms, HasWitness reps ctxs (framed c0 g0 p)
  | ms, c0, g0, hms, hsub, hrep, h0, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact frameOK_level hsub hrep h0
    obtain ⟨a, m, b, e, hp⟩ := (mem_contextsIn _ _ _ _).1 hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    simp only [List.nil_append] at hsub hrep ⊢
    have hf := frameOK_needed (hH ms hms).1 hsub hrep h0 e
    have hlen : (c0 ++ level (needed m a)).length < (c0 ++ (level (needed m a ++ [m]) ++ r.1)).length := by
      simp only [level_append, List.length_append]
      have := List.length_pos_iff.2 (level_ne_nil m); omega
    have hsl : (c0 ++ level (needed m a)).Sublist (c0 ++ (level (needed m a ++ [m]) ++ r.1)) := by
      rw [level_append, List.append_assoc]; exact (List.sublist_append_left _ _).append_left _
    have hg : g0 ++ negativesOf (needed m a) ⊆ g0 ++ (negativesOf (needed m a) ++ r.2) := fun n hn => by
      simp only [List.mem_append] at hn ⊢; rcases hn with h | h <;> simp [h]
    intro ns hns
    simp only at hns ⊢
    rw [← List.append_assoc] at hns
    rcases List.mem_append.1 hns with hns | hns
    · obtain ⟨c, gs, h1, h2, hc, hgs, -⟩ := hf ns hns
      exact ⟨c, gs, h1, h2, hc.trans hsl, fun n hn => hg (hgs hn), Prod.Lex.left _ _ (Nat.lt_of_le_of_lt hc.length_le hlen)⟩
    -- A guard of a restoration below the unit.
    simp only [belowOf, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_map] at hr
    rcases hr with rfl | ⟨ns0, hns0, rfl | ⟨ns', hns', p', hp', rfl⟩⟩
    · simp at hns
    · simp at hns
    have hlt : sizeOf ns' < sizeOf ms := by
      have := sizeOf_negativesOf ns' hns'
      have := sizeOf_negativesOf_unit (rest := b) ns0 hns0
      have := sizeOf_le_append a (m :: b)
      rw [e]; omega
    have hbelow : ∀ plain, ∀ q ∈ levelContexts plain ns', (level (needed m a ++ [m]) ++ (level ns0 ++ q.1),
        negativesOf (needed m a) ++ q.2) ∈ unitCtxs plain a m := fun plain q hq =>
      List.mem_map.2 ⟨(level ns0 ++ q.1, q.2), List.mem_append_right _ (List.mem_flatMap.2 ⟨ns0, hns0,
        List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨ns', hns', List.mem_map.2 ⟨q, hq, rfl⟩⟩)⟩), rfl⟩
    have ih := framed_closed H hH ns' (c0 ++ level (needed m a ++ [m]) ++ level ns0) (g0 ++ negativesOf (needed m a))
      ((hH ms hms).2 m (by simp [e]) ns0 hns0 ns' hns')
      (fun q hq => by
        simpa [framed, List.append_assoc] using hsub _ (.tail _ ((mem_contextsIn _ _ _ _).2 ⟨a, m, b, e, hbelow true q hq⟩)))
      (fun q hq => by
        simpa [framed, List.append_assoc] using hrep _ (.tail _ ((mem_contextsIn _ _ _ _).2 ⟨a, m, b, e, hbelow false q hq⟩)))
      (fun n hn => by
        obtain ⟨c, gs, h1, h2, hc, hgs, hl⟩ := hf n hn
        refine ⟨c, gs, h1, h2, hc.trans ?_, hgs, ?_⟩
        · rw [level_append, List.append_assoc, List.append_assoc]
          exact (List.sublist_append_left _ _).append_left _
        · have := smaller_append (X := level [m] ++ level ns0) (Y := []) hl
          simpa [level_append, List.append_assoc] using this)
      p' hp' ns (by simp [hns])
    simpa [List.append_assoc] using ih
termination_by ms => sizeOf ms

/-- Distinct labels at every depth of restoration. -/
theorem nodup_hered (L : List Match) (h : (declaredMatches L).Nodup) :
    L.Nodup ∧ ∀ m ∈ L, ∀ ns ∈ negativesOf [m], ∀ ns' ∈ negativesOf ns, (declaredMatches ns').Nodup := by
  refine ⟨((names_sublist L).nodup h).of_map _ fun _ _ h e => h (e ▸ rfl), fun m hm ns hns ns' hns' => nodup_within (fun x => ?_) h⟩
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  have h1 := within_negative hns' x; have h2 := within_level ns x; have h3 := within_negative hns x
  have h4 := within_level [m] x; have h5 := declared_cons m b x
  simp only [declared_append, List.count_append] at h2 h4 h5 ⊢; omega

theorem children_closed : ∀ (p : Projection) (E : List Match), (∀ x ∈ p.paths, (declaredMatches (E ++ x.1)).Nodup) →
    (∀ q ∈ childContexts true E p, q ∈ ctxs) → (∀ q ∈ childContexts false E p, q ∈ reps) →
    FrameOK reps ctxs (level E) (negativesOf E) → ∀ q ∈ childContexts true E p, HasWitness reps ctxs q
  | p, E, hp, hsub, hrep, h0, q, hq => by
    rw [childContexts] at hq hsub hrep
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_append] at hq
    obtain ⟨c, hc, hq⟩ := hq
    have hs : ∀ plain, (∀ q ∈ childContexts plain E p, q ∈ (if plain then ctxs else reps)) →
        ∀ r ∈ levelContexts plain c.1, framed (level E) (negativesOf E) r ∈ (if plain then ctxs else reps) :=
      fun plain h r hr => h _ (by
        rw [childContexts]
        exact List.mem_flatMap.2 ⟨⟨c, hc⟩, List.mem_attach _ _, List.mem_append_left _ (List.mem_map_of_mem hr)⟩)
    have hs1 := hs true (by rw [childContexts]; simpa using hsub)
    have hs2 := hs false (by rw [childContexts]; simpa using hrep)
    simp only [↓reduceIte, Bool.false_eq_true] at hs1 hs2
    rcases hq with hq | hq
    · have hc1 : (declaredMatches c.1).Nodup := by
        have := hp (c.1 ++ [], c.2) (mem_paths.2 (.inr ⟨c, hc, ([], c.2), by rw [Projection.paths]; simp, rfl⟩))
        rw [List.append_nil, declared_append] at this; exact (List.nodup_append.1 this).2.1
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      exact framed_closed (fun L => (declaredMatches L).Nodup) nodup_hered c.1 _ _ hc1 hs1 hs2 h0 r hr
    · have hf := frameOK_level hs1 hs2 h0
      rw [← level_append, ← negativesOf_append] at hf
      exact children_closed c.2 (E ++ c.1) (fun x hx => by
          simpa [List.append_assoc] using hp _ (mem_paths.2 (.inr ⟨c, hc, x, hx, rfl⟩)))
        (fun q hq => hsub _ (List.mem_flatMap.2 ⟨⟨c, hc⟩, List.mem_attach _ _, List.mem_append_right _ hq⟩))
        (fun q hq => hrep _ (List.mem_flatMap.2 ⟨⟨c, hc⟩, List.mem_attach _ _, List.mem_append_right _ hq⟩)) hf q hq
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

end

/-- **The contexts of a read with distinct labels at every depth are closed
under witnesses.** -/
theorem contexts_witnessClosed {s : Specification} (hd : ∀ d ∈ s.descendants, DistinctLabels d) :
    WitnessClosed s.reports s.contexts := by
  have h0 : FrameOK s.reports s.contexts [] [] := nofun
  have hs : ∀ p ∈ levelContexts true s.matchList, framed [] [] p ∈ s.contexts := fun p hp =>
    List.mem_append_left _ (by simpa [framed] using hp)
  have hr : ∀ p ∈ levelContexts false s.matchList, framed [] [] p ∈ s.reports := fun p hp =>
    List.mem_append_left _ (by simpa [framed] using hp)
  have hw : ∀ p ∈ s.contexts, HasWitness s.reports s.contexts p := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · have := framed_closed (fun L => (declaredMatches L).Nodup) nodup_hered s.matchList [] [] (by
        have := hd _ (mem_descendants (s := s) (x := ([], s.projection)) (by rw [Projection.paths]; simp))
        simpa [DistinctLabels] using this) hs hr h0 p hp
      simpa [framed] using this
    · have hf := frameOK_level hs hr h0
      simp only [List.nil_append] at hf
      exact children_closed s.projection s.matchList (fun x hx => hd _ (mem_descendants hx))
        (fun q hq => List.mem_append_right _ hq) (fun q hq => List.mem_append_right _ hq) hf p hp
  intro p hp ns hns
  obtain ⟨c, gs, h1, h2, hc, hg, hl⟩ := hw p hp ns hns
  exact ⟨c, gs, h1, h2, fun m hm => hc.subset hm, hg, hl⟩

end JinagaSpec
