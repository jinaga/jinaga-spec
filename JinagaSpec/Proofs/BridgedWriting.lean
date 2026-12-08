import JinagaSpec.Proofs.CanonWriting
import JinagaSpec.Proofs.ProductFree

/-!
# Every writing of a read is bridged alike (jinaga-spec#156, fix F)

`Bridged` reads the feeds in canonical order, and a writing's feeds in
canonical order are the read's, renamed legally (`canonFeeds_writing_relabel`).
`Linked` reads only the unknowns of a level and the path conditions among
them, so a renaming that tells the level's labels apart keeps it
(`linked_relabel`). So two writings of one read are both bridged or both not
(`bridged_writing`).
-/
namespace JinagaSpec

/-- A level names no label its matches do not: what `level` keeps of the
matches' conditions is theirs. Shown by renaming: a renaming that fixes
every label of `ms` fixes `ms`, so it fixes `level ms`, and a label of
`level ms` it moves is none of its labels. -/
theorem labelsOf_level (ms : List Match) : ∀ x ∈ labelsOf (level ms), x ∈ labelsOf ms := by
  intro x hx
  refine Classical.byContradiction fun hn => ?_
  let f : Name → Name := fun y => if y = x then x ++ "'" else y
  have hfix : ms.map (relabelMatch f) = ms :=
    relabelMatches_fix fun y hy => ite_eq_right_iff.2 fun (e : y = x) => absurd (e ▸ hy) hn
  have hl : labelsOf (level ms) = (labelsOf (level ms)).map f := by
    rw [← labelsOf_relabel, ← level_relabel, hfix]
  rw [hl] at hx
  obtain ⟨y, -, hy⟩ := List.mem_map.1 hx
  simp only [f] at hy
  split at hy
  · have := congrArg String.length hy; simp at this
  · contradiction

/-- The path conditions of matches renamed are theirs, renamed at both ends. -/
theorem pathEdges_relabel {σ : Name → Name} (ms : List Match) :
    pathEdges (ms.map (relabelMatch σ)) = (pathEdges ms).map fun p => (σ p.1, σ p.2) := by
  have h : ∀ L : List Match, pathEdges L = (unitEdges L).map fun e => (e.1, e.2.labelRight) := fun L => by
    simp only [pathEdges, unitEdges, List.map_flatMap, List.map_filterMap]
    refine flatMap_congr fun m _ => ?_
    congr 1; funext c; cases c <;> rfl
  rw [h, h, unitEdges_relabel, List.map_map, List.map_map]
  rfl

theorem mem_pathEdges {L : List Match} {p : Name × Name} (hp : p ∈ pathEdges L) :
    ∃ m ∈ L, ∃ pc, .path pc ∈ m.conditions ∧ p = (m.unknown.name, pc.labelRight) := by
  simp only [pathEdges, List.mem_flatMap, List.mem_filterMap] at hp
  obtain ⟨m, hm, c, hc, hpc⟩ := hp
  cases c with
  | path pc => cases hpc; exact ⟨m, hm, pc, hc, rfl⟩
  | existential => cases hpc

/-- **Joining reads no name**: matches renamed, by a renaming that tells
their labels apart, are joined exactly when they are. -/
theorem linked_relabel {σ : Name → Name} {L : List Match}
    (hinj : ∀ a ∈ labelsOf L, ∀ b ∈ labelsOf L, σ a = σ b → a = b) :
    Linked (L.map (relabelMatch σ)) ↔ Linked L := by
  have hN : ∀ x ∈ names L, x ∈ labelsOf L := fun x hx => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx; exact (labelsOf_of_mem hm).1
  have hP : ∀ p ∈ pathEdges L, p.2 ∈ labelsOf L := fun p hp => by
    obtain ⟨m, hm, pc, hc, rfl⟩ := mem_pathEdges hp
    exact (labelsOf_of_mem hm).2 _ hc _ (by simp [usedInCondition, declaredInCondition])
  have hE : edgesAmong (L.map (relabelMatch σ)) = (edgesAmong L).map fun p => (σ p.1, σ p.2) := by
    simp only [edgesAmong, pathEdges_relabel, List.filter_map]
    congr 1
    refine List.filter_congr fun p hp => ?_
    simp only [Function.comp_apply, show (L.map (relabelMatch σ)).map (·.unknown.name) = _ from names_relabel L]
    exact contains_relabel hinj hN (hP p hp)
  have hnames : (L.map (relabelMatch σ)).map (·.unknown.name) = (names L).map σ := names_relabel L
  unfold Linked
  rw [hE, hnames]
  constructor
  · intro h Z hZ x hx hzx y hy
    let Z' : Name → Prop := fun y' => ∃ x ∈ names L, σ x = y' ∧ Z x
    have back : ∀ x ∈ names L, Z' (σ x) ↔ Z x := fun x hx =>
      ⟨fun ⟨x', hx', e, hz⟩ => hinj _ (hN _ hx') _ (hN _ hx) e ▸ hz, fun hz => ⟨x, hx, rfl, hz⟩⟩
    have hmem : ∀ p ∈ edgesAmong L, p.1 ∈ names L ∧ p.2 ∈ names L := fun p hp => by
      obtain ⟨hp, h2⟩ := List.mem_filter.1 hp
      obtain ⟨m, hm, _, _, rfl⟩ := mem_pathEdges hp
      exact ⟨List.mem_map_of_mem hm, List.contains_iff_mem.1 h2⟩
    have := h Z' (fun p' hp' => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
      rw [back _ (hmem p hp).1, back _ (hmem p hp).2]; exact hZ p hp)
      (σ x) (List.mem_map_of_mem hx) ((back x hx).2 hzx) (σ y) (List.mem_map_of_mem hy)
    exact (back y hy).1 this
  · intro h Z' hZ' x' hx' hzx y' hy'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hy'
    exact h (Z' ∘ σ) (fun p hp => hZ' _ (List.mem_map_of_mem hp)) x hx hzx y hy

/-- **Every writing of a read is bridged alike** (jinaga-spec#156, fix F):
for two reads whose descendants are well formed and whose givens are named
once, one a writing of the other, one is bridged exactly when the other is.
Its feeds in canonical order are the other's, renamed legally
(`canonFeeds_writing_relabel`), and joining reads no name (`linked_relabel`). -/
theorem bridged_writing {s t : Specification} (hs : ∀ d ∈ s.descendants, WellFormed d)
    (ht : ∀ d ∈ t.descendants, WellFormed d) (hsg : (s.given.map (·.name)).Nodup)
    (htg : (t.given.map (·.name)).Nodup) (h : s.WritingOf t) : Bridged s ↔ Bridged t := by
  obtain ⟨τ, hl, e⟩ := canonFeeds_writing_relabel hs ht hsg htg h
  have hlink : ∀ f ∈ canonFeeds s, Linked (level (f.relabel τ).matchList) ↔ Linked (level f.matchList) :=
    fun f hf => by
      rw [Specification.relabel, relabelMatches_eq, level_relabel]
      refine linked_relabel fun a ha b hb => (hl f hf).inj a ?_ b ?_
      all_goals
        apply List.mem_append_left
        simp only [Specification.labelsIn, List.append_assoc, List.mem_append]
      · have := labelsOf_level _ a ha; simp only [labelsOf, List.mem_append] at this; exact this.elim .inl (.inr ∘ .inl)
      · have := labelsOf_level _ b hb; simp only [labelsOf, List.mem_append] at this; exact this.elim .inl (.inr ∘ .inl)
  simp only [Bridged, e, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun hb f hf => (hlink f hf).2 (hb f hf), fun hb f hf => (hlink f hf).1 (hb f hf)⟩

/-- `isBridged` decides alike for every writing of a read. -/
theorem isBridged_writing {s t : Specification} (hs : ∀ d ∈ s.descendants, WellFormed d)
    (ht : ∀ d ∈ t.descendants, WellFormed d) (hsg : (s.given.map (·.name)).Nodup)
    (htg : (t.given.map (·.name)).Nodup) (h : s.WritingOf t) : isBridged s = isBridged t := by
  rw [Bool.eq_iff_iff, isBridged_iff, isBridged_iff]
  exact bridged_writing hs ht hsg htg h

end JinagaSpec
