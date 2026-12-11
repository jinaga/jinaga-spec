import JinagaSpec.Proofs.PlaceGivens
import JinagaSpec.Proofs.DependentDefer

/-!
# The placed form meets what the dependent cut assumes (jinaga-spec#165, T15a)

Reads and rules are to be cut from their form placed onto the givens
(`Specification.placeGivens`), so the theorems of T7 to T13 are applied to
`s.placeGivens`. Their hypotheses on the specification are kept by placement:

* every descendant well formed (`wellFormed_placeGivens_descendants`,
  `Proofs/PlaceGivens.lean`);
* every descendant rooted (`rooted_placeGivens_descendants`);
* apart: every descendant well formed and declaring each label once, the
  givens named once (`Specification.Apart.placeGivens`);
* every descendant hosted (`hosted_placeGivens_descendants`).

Placement only moves existential conditions among the matches of their level,
so each descendant declares what it declared, in another order
(`declared_place_descendants`); lifting adds one gate for each given a
condition goes onto, each labelled with a label the specification does not
name, and puts each lifted condition on one gate when the givens are named
once (`declared_liftGivens_descendants`).
-/
namespace JinagaSpec

/-- What a descendant declares, the specification names. -/
theorem declared_descendant {t d : Specification} (hd : d ∈ t.descendants) :
    ∀ y ∈ declaredInMatches d.matchList, y ∈ t.labels := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  rw [declaredInMatches_append, List.mem_append] at hy
  exact mem_labels.mpr (hy.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr (declaredIn_paths _ hx y h))))

/-- **Placing onto the givens keeps each descendant declaring each label
once**, when the givens are named once. -/
theorem distinct_placeGivens_descendants {s : Specification} (hd : ∀ d ∈ s.descendants, DistinctLabels d)
    (hg : (s.given.map (·.name)).Nodup) : ∀ d ∈ s.placeGivens.descendants, DistinctLabels d := by
  intro d h
  obtain ⟨d', hd', hp⟩ := declared_liftGivens_descendants (t := s.place) hg d h
  obtain ⟨d'', hd'', hp'⟩ := declared_place_descendants d' hd'
  obtain ⟨hnd, hfresh, -⟩ := liftGates_spec s.place
  have h'' := hd d'' hd''
  rw [DistinctLabels, ← declaredInMatches_eq] at h'' ⊢
  refine hp.nodup_iff.mpr (List.nodup_append.mpr ⟨hnd, hp'.nodup_iff.mpr h'', fun x hx y hy e => ?_⟩)
  exact (hfresh x hx).1 (e ▸ declared_descendant hd' y hy)

/-- **Placing onto the givens keeps a read apart.** -/
theorem Specification.Apart.placeGivens {s : Specification} (hs : s.Apart) : s.placeGivens.Apart :=
  ⟨wellFormed_placeGivens_descendants hs.1, distinct_placeGivens_descendants hs.2.1 hs.2.2, hs.2.2⟩

/-! ## Placement keeps a read hosted

A condition of a hosted level names the match it is written on: its first
match has a path condition to it. On a well-formed level that match is the
last of the level the condition names, so `place` leaves the condition where
it is (`hostOf_hosted`), and `liftGivens` lifts none of the top level's
(`liftGivens_hosted`). -/

/-- The first match of `ns` joins the label `u`. -/
abbrev JoinsHost (u : Name) (ns : List Match) : Prop :=
  ∃ n rest pc, ns = n :: rest ∧ .path pc ∈ n.conditions ∧ pc.labelRight = u

theorem hosted_iff : ∀ {ms : List Match},
    Hosted ms ↔ ∀ m ∈ ms, ∀ e ns, .existential e ns ∈ m.conditions → Hosted ns ∧ JoinsHost m.unknown.name ns
  | [] => ⟨fun _ => by simp, fun _ => .nil⟩
  | .mk u cs :: ms => by
    rw [List.forall_mem_cons, ← hosted_iff]
    exact ⟨fun | .cons hc hj hr => ⟨fun e ns h => ⟨hc e ns h, hj e ns h⟩, hr⟩,
      fun ⟨h, hr⟩ => .cons (fun e ns hm => (h e ns hm).1) (fun e ns hm => (h e ns hm).2) hr⟩

/-- A condition whose first match joins a label from outside it names that label. -/
theorem joins_free {u : Name} {e : Bool} {ns : List Match} (h : JoinsHost u ns) (hu : u ∉ names ns) :
    (Condition.existential e ns).freeLabels.contains u = true := by
  obtain ⟨n, rest, pc, rfl, hpc, rfl⟩ := h
  simp only [Condition.freeLabels, List.contains_iff_mem]
  exact mem_freeInMatches.mpr ⟨n, List.mem_cons_self, mem_freeInConditions.mpr (.inl ⟨pc, hpc, rfl, hu⟩)⟩

/-- **A hosted condition of a well-formed level stays on its match.** -/
theorem hostOf_hosted {L : List Match} {S : List Name} (hs : ScopedMatches S L) (hw : WellNamedMatches S L)
    {j : Nat} (hj : j < L.length) {e : Bool} {ns : List Match} (hc : .existential e ns ∈ L[j].conditions)
    (h : JoinsHost L[j].unknown.name ns) : hostOf L (.existential e ns) = j := by
  have hwb : WellNamedMatches _ ns := (wellNamedConditions_iff _).mp ((allAt_iff.mp (wellNamedMatches_allAt.mp hw)) j hj).2.2 _ hc
  have hn := joins_free (e := e) h fun h' => wellNamed_names_notin hwb _ h' List.mem_cons_self
  exact Nat.le_antisymm (hostOf_le fun k hk hn => named_le hs hw hj hc hk hn) (hostOf_ge hj hn)

/-- **Rehosting keeps a well-formed level hosted.** -/
theorem hosted_rehost {L : List Match} {S : List Name} (hs : ScopedMatches S L) (hw : WellNamedMatches S L)
    (h : Hosted L) : Hosted (rehost L) := by
  rw [hosted_iff] at h ⊢
  intro m hm e ns hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  rw [getElem_rehost] at hc ⊢
  rcases List.mem_append.mp hc with hc | hc
  · simp [Condition.isPath] at hc
  · obtain ⟨hc, hh⟩ := List.mem_filter.mp hc
    obtain ⟨m', hm', hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm'
    have hj' := h _ hm' e ns (List.mem_filter.mp hc).1
    obtain rfl : j = i := (hostOf_hosted hs hw hj (List.mem_filter.mp hc).1 hj'.2).symm.trans (by simpa using hh)
    exact hj'

theorem path_placeInConditions {pc : PathCondition} : ∀ {cs : List Condition},
    .path pc ∈ cs → .path pc ∈ placeInConditions cs
  | .path _ :: cs, h => by
    rw [placeInConditions]
    exact (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self) fun h => .tail _ (path_placeInConditions h)
  | .existential _ _ :: cs, h => by
    rw [placeInConditions]
    exact .tail _ (path_placeInConditions ((List.mem_cons.mp h).resolve_left (by simp)))

/-- Placing a condition's level keeps its first match's path conditions. -/
theorem joins_placeLevel {u : Name} {ns : List Match} (h : JoinsHost u ns) : JoinsHost u (placeLevel ns) := by
  obtain ⟨⟨v, cs⟩, rest, pc, rfl, hpc, rfl⟩ := h
  simp only [placeLevel, placeIn, rehost, List.zipIdx_cons, List.map_cons]
  exact ⟨_, _, pc, rfl, List.mem_append_left _ (List.mem_filter.mpr ⟨path_placeInConditions hpc, rfl⟩), rfl⟩

mutual
  /-- **Placing the levels inside a well-formed level keeps it hosted.** -/
  theorem hosted_placeIn : ∀ (ms : List Match) (A : List Name), ScopedMatches A ms → WellNamedMatches A ms →
      Hosted ms → Hosted (placeIn ms)
    | [], _, _, _, _ => by rw [placeIn]; exact .nil
    | .mk u cs :: rest, A, ⟨hs1, hs2⟩, ⟨_, _, hw2, hw3⟩, .cons hc hj hr => by
      rw [placeIn]
      have := hosted_placeInConditions cs u.name A hs1 hw2 fun e ns h => ⟨hc e ns h, hj e ns h⟩
      exact .cons (fun e ns h => (this e ns h).1) (fun e ns h => (this e ns h).2) (hosted_placeIn rest _ hs2 hw3 hr)

  theorem hosted_placeInConditions : ∀ (cs : List Condition) (u : Name) (A : List Name),
      ScopedConditions (u :: A) A cs → WellNamedConditions (u :: A) cs →
      (∀ e ns, .existential e ns ∈ cs → Hosted ns ∧ JoinsHost u ns) →
      ∀ e ns, .existential e ns ∈ placeInConditions cs → Hosted ns ∧ JoinsHost u ns
    | [], _, _, _, _, _ => by rw [placeInConditions]; simp
    | .path _ :: cs, u, A, ⟨_, hs⟩, ⟨_, hw⟩, h => by
      rw [placeInConditions]
      intro e ns hm
      exact hosted_placeInConditions cs u A hs hw (fun e ns hm => h e ns (.tail _ hm)) e ns
        ((List.mem_cons.mp hm).resolve_left (by simp))
    | .existential e' ms :: cs, u, A, ⟨hs1, hs2⟩, ⟨hw1, hw2⟩, h => by
      rw [placeInConditions]
      intro e ns hm
      rcases List.mem_cons.mp hm with hm | hm
      · obtain ⟨rfl, rfl⟩ := Condition.existential.inj hm
        obtain ⟨hh, hj⟩ := h _ ms List.mem_cons_self
        obtain ⟨p1, p2, -⟩ := placeIn_spec (G := []) ms _ hs1 hw1
        exact ⟨hosted_rehost p1 p2 (hosted_placeIn ms _ hs1 hw1 hh), joins_placeLevel hj⟩
      · exact hosted_placeInConditions cs u A hs2 hw2 (fun e ns hm => h e ns (.tail _ hm)) e ns hm
end

/-- **Placing a well-formed level keeps it hosted.** -/
theorem hosted_placeLevel {ms : List Match} {A : List Name} (hs : ScopedMatches A ms) (hw : WellNamedMatches A ms)
    (h : Hosted ms) : Hosted (placeLevel ms) := by
  obtain ⟨p1, p2, -⟩ := placeIn_spec (G := []) ms A hs hw
  exact hosted_rehost p1 p2 (hosted_placeIn ms A hs hw h)

theorem hosted_append {a b : List Match} : Hosted (a ++ b) ↔ Hosted a ∧ Hosted b := by
  rw [hosted_iff, hosted_iff, hosted_iff, List.forall_mem_append]

/-- Placing each of a list of levels keeps them hosted. -/
theorem hosted_placeLevels : ∀ (Ls : List (List Match)) {A : List Name}, ScopedMatches A Ls.flatten →
    WellNamedMatches A Ls.flatten → Hosted Ls.flatten → Hosted (Ls.map placeLevel).flatten
  | [], _, _, _, _ => .nil
  | L :: Ls, A, hs, hw, h => by
    rw [List.flatten_cons, scopedMatches_append] at hs
    rw [List.flatten_cons, wellNamedMatches_append] at hw
    rw [List.flatten_cons, hosted_append] at h
    rw [List.map_cons, List.flatten_cons, hosted_append]
    exact ⟨hosted_placeLevel hs.1 hw.1 h.1, hosted_placeLevels Ls hs.2 hw.2 h.2⟩

/-- **A well-formed specification whose top level is hosted has nothing to
lift onto its givens**: each top-level condition names the match it is on. -/
theorem liftGivens_hosted {t : Specification} (hwf : WellFormed t) (h : Hosted t.matchList) : t.liftGivens = t := by
  have hnone : ∀ m ∈ t.matchList, ∀ c ∈ m.conditions, givenHost t.given t.matchList c = none := fun m hm c hc => by
    cases c with
    | path => rfl
    | existential e ns =>
      have hm' := (hosted_iff.mp h) m hm e ns hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      have hwb : WellNamedMatches _ ns :=
        (wellNamedConditions_iff _).mp ((allAt_iff.mp (wellNamedMatches_allAt.mp hwf.wellNamed)) i hi).2.2 _ hc
      have hn := joins_free (e := e) hm'.2 fun h' => wellNamed_names_notin hwb _ h' List.mem_cons_self
      simp only [givenHost]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (List.any_eq_true.mpr ⟨_, hm, hn⟩))]
  have hlift : (t.matchList.flatMap fun m => m.conditions.filter (givenHost t.given t.matchList · |>.isSome)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun m hm => List.filter_eq_nil_iff.mpr fun c hc => by simp [hnone m hm c hc]
  have hgates : liftGates t = [] := by simp [liftGates, hlift]
  have hkeep : keepConditions (fun c => (givenHost t.given t.matchList c).isNone) t.matchList = t.matchList := by
    rw [keepConditions, List.map_congr_left (g := id) fun m hm => ?_, List.map_id]
    rw [List.filter_eq_self.mpr fun c hc => by simp [hnone m hm c hc]]; cases m; rfl
  have := liftGivens_matchList t
  rw [hgates, hkeep] at this
  change { t with matchList := t.liftGivens.matchList } = t
  rw [this]; rfl

/-- **Placing onto the givens keeps every descendant hosted**, when every
descendant is well formed. -/
theorem hosted_placeGivens_descendants {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (h : ∀ d ∈ s.descendants, Hosted d.matchList) : ∀ d ∈ s.placeGivens.descendants, Hosted d.matchList := by
  have hp : ∀ d ∈ s.place.descendants, Hosted d.matchList := fun d hd => by
    obtain ⟨z, hz, rfl⟩ := descendants_place hd
    have hd := hwf _ (segment_descendant hz)
    exact hosted_placeLevels (s.matchList :: z.1) hd.inScope hd.wellNamed (h _ (segment_descendant hz))
  have h0 := wellFormed_place_descendants hwf _ (mem_descendants (mem_paths.mpr (.inl rfl)))
  have h1 := hp _ (mem_descendants (mem_paths.mpr (.inl rfl)))
  simp only [List.append_nil] at h0 h1
  rw [Specification.placeGivens, liftGivens_hosted h0 h1]
  exact hp

end JinagaSpec
