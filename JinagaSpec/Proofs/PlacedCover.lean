import JinagaSpec.Proofs.Place
import JinagaSpec.Proofs.CutCover
import JinagaSpec.Proofs.Established
import JinagaSpec.Proofs.Repeated

/-!
# Option B covers the specification (jinaga-spec#156)

`placedFeeds_cover`: the feeds of option B deliver what a replica needs to
read what the replicator reads. Three steps:

* placing keeps what the dependent cut assumes of every path through the
  specification (`pathsOK_place`), so `dependentFeeds_cover` holds of the
  specification placed, which reads what the specification reads
  (`place_correct`);
* a dropped canonical feed delivers what the kept one of its feed key
  delivers (`deliver_of_feedKey`), through the correspondence of one
  established feed to the other (`correspondences_sound`);
* a dropped feed that is not canonical has the matches of the kept one.
-/
namespace JinagaSpec

/-! ## One feed key, the same deliveries -/

/-- **Two canonical feeds of one feed key deliver the same facts.** -/
theorem deliver_of_feedKey {F F' : Specification} (hc : F.canonical = true) (hc' : F'.canonical = true)
    (hk : F.feedKey = F'.feedKey) {G : Graph} {env : Env} {id : FactId} (h : id ∈ (F.tuples G env).flatten) :
    id ∈ (F'.tuples G env).flatten := by
  have hs : F'.SameFeed F := (Specification.feedKey_eq_iff hc' hc).1 hk.symm
  have hγ := hs.correspondences (correspondences_refl hc)
  simp only [Specification.tuples, List.mem_flatten, List.mem_map] at h ⊢
  obtain ⟨_, ⟨σ, hσ, rfl⟩, hid⟩ := h
  obtain ⟨x, hx, hσx⟩ := List.mem_filterMap.mp hid
  obtain ⟨σ', hσ', hcorr, -⟩ := correspondences_sound hγ hσ
  obtain ⟨y, hy, hxy⟩ := hcorr x hx
  have hag : Agree (F'.usedGiven.map (·.name)) (assignment _ env) env := fun n hn =>
    assignment_refl (canonical_spec hc).1 env (hs.2.2.1 ▸ hn)
  obtain ⟨σ'', hσ'', ag⟩ := evalMatches_agree G _ _ _ _ (canonical_spec hc').2.2 hag σ' hσ'
  exact ⟨_, ⟨σ'', hσ'', rfl⟩, List.mem_filterMap.mpr ⟨y, hy, by rw [← ag y (List.mem_append_right _ hy), ← hxy, hσx]⟩⟩

/-- **Option B delivers what the dependent cut of the placed specification
delivers.** -/
theorem deliver_placed {s : Specification} {G : Graph} {env : Env} {id : FactId}
    (h : id ∈ deliver (dependentFeeds s.place) G env) : id ∈ deliver (placedFeeds s) G env := by
  obtain ⟨F, hF, hid⟩ := List.mem_flatMap.mp h
  rcases firstOfKeys_complete (key := Specification.placedKey) (seen := []) hF with h0 | ⟨e, he, hk⟩
  · simp at h0
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  by_cases hcF : F.canonical <;> by_cases hce : e.canonical <;>
    simp only [Specification.placedKey, hcF, hce, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, false_and,
      Bool.false_eq_true, ↓reduceIte] at hk
  · exact deliver_of_feedKey hcF hce hk.1.symm hid
  · rwa [Specification.tuples, hk.2] at *


/-! ## Placing keeps what the dependent cut assumes -/

section Placement

theorem perm_flatMap_congr {α β : Type} {f g : α → List β} (h : ∀ a, (f a).Perm (g a)) :
    ∀ l : List α, (l.flatMap f).Perm (l.flatMap g)
  | [] => .nil
  | a :: l => by simp only [List.flatMap_cons]; exact (h a).append (perm_flatMap_congr h l)

theorem perm_flatMap_append {α β : Type} (f g : α → List β) :
    ∀ l : List α, (l.flatMap fun a => f a ++ g a).Perm (l.flatMap f ++ l.flatMap g)
  | [] => .nil
  | a :: l => by
    simp only [List.flatMap_cons, List.append_assoc]
    exact .append_left _ (((perm_flatMap_append f g l).append_left _).trans (List.perm_append_comm_assoc ..))

/-- Each item of `cs` in the block of its key, the keys below `n` in order:
the items of `cs` of a key below `n`. -/
theorem perm_range_filter {α : Type} (f : α → Nat) (cs : List α) :
    ∀ n, ((List.range n).flatMap fun i => cs.filter (f · == i)).Perm (cs.filter (f · < n))
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ((perm_range_filter f cs n).append_right _).trans ?_
    have := List.filter_append_perm (fun c => decide (f c < n)) (cs.filter (f · < n + 1))
    simp only [List.filter_filter] at this
    have e1 : cs.filter (fun c => decide (f c < n)) = cs.filter (fun c => decide (f c < n) && decide (f c < n + 1)) :=
      List.filter_congr fun c _ => by by_cases h : f c < n <;> simp [h] <;> omega
    have e2 : cs.filter (fun c => f c == n) = cs.filter (fun c => !decide (f c < n) && decide (f c < n + 1)) :=
      List.filter_congr fun c _ => by rw [Bool.eq_iff_iff]; simp; omega
    rw [e1, e2]; exact this

theorem declaredConditions_perm {cs cs' : List Condition} (h : cs.Perm cs') :
    (declaredConditions cs).Perm (declaredConditions cs') := by
  induction h with
  | nil => exact .refl _
  | @cons c l1 l2 _ ih => rw [declaredConditions_cons c l1, declaredConditions_cons c l2]; exact ih.append_left _
  | swap a b l =>
    rw [declaredConditions_cons b (a :: l), declaredConditions_cons a l, declaredConditions_cons a (b :: l),
      declaredConditions_cons b l]
    exact List.perm_append_comm_assoc ..
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem declared_perm_flat : ∀ L : List Match,
    (declaredMatches L).Perm (names L ++ declaredConditions (L.flatMap (·.conditions)))
  | [] => by simp [declaredMatches, names, declaredConditions]
  | .mk u cs :: L => by
    simp only [declaredMatches, names, List.map_cons, List.flatMap_cons, Match.conditions_mk, Match.unknown_mk,
      declaredConditions_append, List.cons_append]
    exact .cons _ (((declared_perm_flat L).append_left _).trans (List.perm_append_comm_assoc ..))

theorem rehost_conditions (L : List Match) :
    ((rehost L).flatMap (·.conditions)).Perm (L.flatMap (·.conditions)) := by
  have hm : ((List.range L.length).flatMap fun i => (movable L).filter (hostOf L · == i)).Perm (movable L) := by
    refine (perm_range_filter _ _ _).trans (.of_eq (List.filter_eq_self.mpr fun c hc => ?_))
    obtain ⟨m, hm, -⟩ := List.mem_flatMap.mp hc
    exact decide_eq_true (hostOf_lt (List.ne_nil_of_mem hm))
  simp only [rehost, List.flatMap_map, Match.conditions_mk]
  refine (perm_flatMap_append (fun x : Match × Nat => x.1.conditions.filter (·.isPath))
    (fun x : Match × Nat => (movable L).filter (hostOf L · == x.2)) _).trans ?_
  rw [← List.flatMap_map Prod.fst (fun m : Match => m.conditions.filter (·.isPath)), ← List.flatMap_map Prod.snd (fun i => (movable L).filter (hostOf L · == i)),
    List.zipIdx_map_fst, List.zipIdx_map_snd, ← List.range_eq_range']
  exact (hm.append_left _).trans ((perm_flatMap_append _ _ L).symm.trans
    (perm_flatMap_congr (fun m => List.filter_append_perm _ _) L))

theorem declared_rehost (L : List Match) : (declaredMatches (rehost L)).Perm (declaredMatches L) :=
  (declared_perm_flat _).trans (by
    rw [names_rehost]; exact ((declaredConditions_perm (rehost_conditions L)).append_left _).trans
      (declared_perm_flat L).symm)

end Placement


section Placement

mutual
  theorem declared_placeIn : ∀ ms : List Match, (declaredMatches (placeIn ms)).Perm (declaredMatches ms)
    | [] => by rw [placeIn]
    | .mk u cs :: rest => by
      rw [placeIn]; simp only [declaredMatches]
      exact .cons _ ((declaredConditions_placeIn cs).append (declared_placeIn rest))

  theorem declaredConditions_placeIn : ∀ cs : List Condition,
      (declaredConditions (placeInConditions cs)).Perm (declaredConditions cs)
    | [] => by rw [placeInConditions]
    | .path _ :: cs => by rw [placeInConditions]; simp only [declaredConditions]; exact declaredConditions_placeIn cs
    | .existential _ ms :: cs => by
      rw [placeInConditions]; simp only [declaredConditions]
      exact ((declared_rehost _).trans (declared_placeIn ms)).append (declaredConditions_placeIn cs)
end

theorem names_placeIn : ∀ ms : List Match, names (placeIn ms) = names ms
  | [] => by rw [placeIn]
  | .mk u _ :: rest => by rw [placeIn]; exact congrArg (u.name :: ·) (names_placeIn rest)

theorem names_placeLevel (ms : List Match) : names (placeLevel ms) = names ms := by
  rw [placeLevel, names_rehost, names_placeIn]

theorem rootedMatches_iff : ∀ L : List Match,
    RootedMatches L ↔ ∀ m ∈ L, (∃ c ∈ m.conditions, c.isPath = true) ∧ RootedConditions m.conditions
  | [] => by simp [RootedMatches]
  | .mk _ _ :: L => by simp [RootedMatches, rootedMatches_iff L, and_assoc]

theorem rooted_rehost {L : List Match} (h : RootedMatches L) : RootedMatches (rehost L) := by
  rw [rootedMatches_iff] at h ⊢
  intro m hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  rw [getElem_rehost]
  have hi' := h _ (List.getElem_mem (by simpa [length_rehost] using hi))
  refine ⟨?_, (rootedConditions_iff _).mpr fun c hc => ?_⟩
  · obtain ⟨c, hc, hp⟩ := hi'.1
    exact ⟨c, List.mem_append_left _ (List.mem_filter.mpr ⟨hc, hp⟩), hp⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact (rootedConditions_iff _).mp hi'.2 c (List.mem_filter.mp hc).1
  · obtain ⟨m', hm', hc'⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
    exact (rootedConditions_iff _).mp (h m' hm').2 c (List.mem_filter.mp hc').1

theorem path_mem_placeIn {pc : PathCondition} : ∀ cs : List Condition, .path pc ∈ cs → .path pc ∈ placeInConditions cs
  | [], h => absurd h List.not_mem_nil
  | .path _ :: cs, h => by
    rw [placeInConditions]
    exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self ..) fun h => List.mem_cons_of_mem _ (path_mem_placeIn cs h)
  | .existential _ _ :: cs, h => by
    rw [placeInConditions]
    exact List.mem_cons_of_mem _ (path_mem_placeIn cs ((List.mem_cons.mp h).resolve_left (by simp)))

mutual
  theorem rooted_placeIn : ∀ ms : List Match, RootedMatches ms → RootedMatches (placeIn ms)
    | [], _ => by rw [placeIn]; trivial
    | .mk _ cs :: rest, h => by
      rw [RootedMatches] at h
      obtain ⟨⟨c, hc, hp⟩, h2, h3⟩ := h
      rw [placeIn, RootedMatches]
      refine ⟨?_, rooted_placeInConditions cs h2, rooted_placeIn rest h3⟩
      cases c with
      | path pc => exact ⟨_, path_mem_placeIn cs hc, rfl⟩
      | existential => simp [Condition.isPath] at hp

  theorem rooted_placeInConditions : ∀ cs : List Condition, RootedConditions cs → RootedConditions (placeInConditions cs)
    | [], _ => by rw [placeInConditions]; trivial
    | .path _ :: cs, h => by rw [RootedConditions] at h; rw [placeInConditions, RootedConditions]; exact rooted_placeInConditions cs h
    | .existential _ ms :: cs, h => by
      rw [RootedConditions] at h
      obtain ⟨h1, h2⟩ := h
      rw [placeInConditions, RootedConditions]; exact ⟨rooted_rehost (rooted_placeIn ms h1), rooted_placeInConditions cs h2⟩
end

/-- What the dependent cut assumes of a path through the specification, and
placing needs: in scope, well named, declaring each label once, rooted. -/
def Placeable (G0 : List Name) (L : List Match) : Prop :=
  ScopedMatches G0 L ∧ WellNamedMatches G0 L ∧ (declaredMatches L).Nodup ∧ RootedMatches L

/-- **Placing one level of a path keeps it placeable.** -/
theorem Placeable.level {G0 : List Name} {P c L : List Match} (h : Placeable G0 (P ++ c ++ L)) :
    Placeable G0 (P ++ placeLevel c ++ L) := by
  obtain ⟨hs, hw, hd, hr⟩ := h
  rw [scopedMatches_append, scopedMatches_append] at hs
  rw [wellNamedMatches_append, wellNamedMatches_append] at hw
  have key : scopeAfter G0 (P ++ placeLevel c) = scopeAfter G0 (P ++ c) := by
    rw [scopeAfter_eq, scopeAfter_eq, names_append, names_append, names_placeLevel]
  obtain ⟨p1, p2, -⟩ := placeIn_spec (G := []) c _ hs.1.2 hw.1.2
  obtain ⟨s1, w1⟩ := rehost_scoped p1 p2
  refine ⟨scopedMatches_append.mpr ⟨scopedMatches_append.mpr ⟨hs.1.1, s1⟩, key ▸ hs.2⟩,
    wellNamedMatches_append.mpr ⟨wellNamedMatches_append.mpr ⟨hw.1.1, w1⟩, key ▸ hw.2⟩, ?_, ?_⟩
  · rw [declared_append, declared_append] at hd ⊢
    exact ((((declared_rehost _).trans (declared_placeIn c)).append_left _).append_right _).nodup_iff.mpr hd
  · obtain ⟨hPc, hL⟩ := rootedMatches_append.mp hr
    obtain ⟨hP, hc⟩ := rootedMatches_append.mp hPc
    exact rootedMatches_append.mpr ⟨rootedMatches_append.mpr ⟨hP, rooted_rehost (rooted_placeIn c hc)⟩, hL⟩

end Placement


section Placement

/-- Each path through a projection placed is one through the projection, each
of its levels placed. -/
theorem placed_paths : ∀ (p : Projection) {x : List Match × Projection}, x ∈ (placeProjection p).paths →
    ∃ y ∈ p.paths, ∀ G0 P L, Placeable G0 (P ++ y.1 ++ L) → Placeable G0 (P ++ x.1 ++ L)
  | p, x, hx => by
    rcases mem_paths.mp hx with rfl | ⟨c, hc, z, hz, rfl⟩
    · exact ⟨([], p), mem_paths.mpr (Or.inl rfl), fun _ _ _ h => h⟩
    rw [children_place] at hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    obtain ⟨y, hy, hyz⟩ := placed_paths c0.2 hz
    refine ⟨(c0.1 ++ y.1, y.2), mem_paths.mpr (Or.inr ⟨c0, hc0, y, hy, rfl⟩), fun G0 P L h => ?_⟩
    have := Placeable.level (P := P) (c := c0.1) (L := y.1 ++ L) (by simpa only [List.append_assoc] using h)
    simpa only [List.append_assoc] using hyz G0 (P ++ placeLevel c0.1) L (by simpa only [List.append_assoc] using this)
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc0

/-- **Placing keeps what the dependent cut assumes** of every path through
the specification (`PathsOK`). -/
theorem pathsOK_place {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) :
    PathsOK (s.place.given.map (·.name)) s.place.matchList s.place.projection := fun x hx => by
  obtain ⟨y, hy, hyx⟩ := placed_paths _ hx
  have hdy : ({ given := s.given, matchList := s.matchList ++ y.1, projection := y.2 } : Specification) ∈
    s.descendants := List.mem_map_of_mem hy
  have h0 : Placeable (s.given.map (·.name)) ([] ++ s.matchList ++ y.1) :=
    ⟨(hwf _ hdy).inScope, (hwf _ hdy).wellNamed, hd _ hdy, hr _ hdy⟩
  have h := hyx _ (placeLevel s.matchList) [] (by simpa using h0.level)
  rw [List.append_nil] at h
  exact ⟨h.1, h.2.2.1, wellNamed_declared _ _ h.2.1, h.2.2.2⟩

end Placement

/-! ## Option B covers the specification -/

/-- **Option B covers the specification.** A replica `g` that holds the givens
and every fact the feeds of option B (`placedFeeds`) deliver on the
replicator's graph `g ++ B` reads what the replicator reads, the results of
its child specifications included, at every depth: `feeds_cover`, for
`placedFeeds`, when each descendant is well formed, declares each label once
and is rooted. -/
theorem placedFeeds_cover {g : Graph} {B : List Fact} {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    (hf : Fresh g B) {env : Env} (henv : Settled B env) (hgiv : ∀ l ∈ s.given, g.has env l = true)
    (hdel : ∀ id ∈ deliver (placedFeeds s) (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r := fun r => by
  rw [← place_correct hwf, ← place_correct hwf]
  exact dependentFeeds_cover (pathsOK_place hwf hd hr) hf henv hgiv (fun id h => hdel id (deliver_placed h)) r

end JinagaSpec
