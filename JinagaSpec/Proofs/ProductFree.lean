import JinagaSpec.ProductFree
import JinagaSpec.Proofs.FormRewrites

/-!
# Option B's checks decide their conditions (jinaga-spec#156)

`isLinked` decides `Linked`: every unknown is in the first one's class of the
path conditions among them exactly when no union of classes separates two of
them. So `isProductFree` decides `ProductFree`, and `isBridged` `Bridged`.
-/
namespace JinagaSpec

theorem isLinked_iff {ms : List Match} : isLinked ms = true ↔ Linked ms := by
  unfold isLinked Linked
  split
  · rename_i h; simp [h]
  · rename_i x rest h
    rw [h, List.all_eq_true]
    simp only [List.contains_iff_mem]
    constructor
    · intro hall Z hZ a ha hza b hb
      by_cases hzx : Z x
      · exact closure_least hZ hzx b (hall b hb)
      · exact absurd hza (closure_least (Z := (¬Z ·)) (fun p hp => not_congr (hZ p hp)) hzx a (hall a ha))
    · intro hl y hy
      exact hl _ (closure_joined _ x) x (List.mem_cons_self ..) (mem_closure_self _ x) y hy

theorem isProductFree_iff {s : Specification} : isProductFree s = true ↔ ProductFree s := by
  simp [isProductFree, ProductFree, isLinked_iff]

theorem isBridged_iff {s : Specification} : isBridged s = true ↔ Bridged s := by
  simp [isBridged, Bridged, isLinked_iff]

end JinagaSpec
