import JinagaSpec.Proofs.Serve
import JinagaSpec.Proofs.DependentFeeds
import JinagaSpec.Proofs.PlaceGivens

/-!
# T3: a read adds nothing (jinaga-spec#88, #165 T15)

`reads_relevant`: an admitted read of a bound proof reads on any part of the
store that holds every tupled fact and its givens what it reads on the whole
store. The read's feeds are cut from its feed form (`Specification.feedForm`:
placed onto its givens, renamed apart, collapsed), and that form reads what
the specification reads (`placeGivens_reads`, `Specification.collapsed_reads`),
so the dependent cut's cover (`dependentFeeds_cover_renamed`, T8) carries to
the specification as written.
-/
namespace JinagaSpec

/-- **T3, a read adds nothing.** A bound proof the rules let `u` run on the
store `H ++ B` reads on `H` what it reads on the whole store, when `H` holds
its givens, every fact tupled for `u`, and `B` is fresh to `H`: per-feed
permission is enough for facts. With `H` the relevant facts and the givens'
ancestors, in the store's order, the read is a function of them alone. -/
theorem reads_relevant {P : Policy} {p : Proof} {u : Option User} {H B : Graph} (hb : p.bound = true)
    (hd : P.distributes u p (H ++ B) = true) (hf : Fresh H B)
    (henv : Settled B (p.spec.bindGivens p.givens))
    (hgiv : ∀ l ∈ p.spec.given, H.has (p.spec.bindGivens p.givens) l = true)
    (hrel : ∀ x, P.Tupled (H ++ B) u x → Outside B x) :
    ∀ r, p.spec.Reads H (p.spec.bindGivens p.givens) r ↔ p.spec.Reads (H ++ B) (p.spec.bindGivens p.givens) r := by
  intro r
  obtain ⟨-, hwf, -, hr, -⟩ := p.bound_iff.mp hb
  have hwfp := wellFormed_placeGivens_descendants hwf
  have hrp := rooted_placeGivens_descendants hr
  rw [← placeGivens_reads hwf, ← placeGivens_reads hwf, ← Specification.collapsed_reads hwfp,
    ← Specification.collapsed_reads hwfp]
  refine dependentFeeds_cover_renamed (Specification.collapsed_wellFormed hwfp) (Specification.collapsed_rooted hrp) hf
    henv (by rwa [← Specification.feedForm, Specification.feedForm_given]) (fun id hid => hrel id ?_) r
  obtain ⟨f, hf', hid⟩ := List.mem_flatMap.mp hid
  obtain ⟨t, ht, hid⟩ := List.mem_flatten.mp hid
  simp only [Policy.distributes, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Proof.feeds, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hd
  obtain ⟨R, hR, hc⟩ := hd.2 f hf'
  obtain ⟨_, _, γ, hγ, _⟩ := Rule.covers_sound hc
  exact covers_tupled hR hc (tuples_feedProof hb hf' (canonical_of_correspondences hγ).1 ht) hid

end JinagaSpec
