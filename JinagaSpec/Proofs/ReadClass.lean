import JinagaSpec.Proofs.Established
import JinagaSpec.Proofs.Repeated
import JinagaSpec.Proofs.Relabel
import JinagaSpec.EstablishedCases

/-!
# One read, written several ways (jinaga-spec#149)

A read's decisions are functions of its class: two writings of one read are
decided alike. Proved here:

* `Policy.shares_readKeys`, `Policy.distributes_readKeys`: **the decisions
  read only the keys of the read's feeds** (`Specification.readKey`: whether
  a feed is canonical, its givens and its feed key), as a set, and the facts
  bound to the read's givens.
* `buildFeeds_readKeys_legal`: a legal renaming of a read apart keeps the keys
  of its feeds cut as written.
* `undeletedTwice_collapse`: `undeletedTwice` collapses to
  `undeletedDocuments`, renamed.

Since T15 (jinaga-spec#165) a read is cut from its placed, collapsed form at
what each condition depends on (`Specification.feedForm`). That a renaming
keeps the keys of that cut is checked on the feed vectors, not proved: the
equivalence of writings this file once proved (`SameRead`) rested on the
written cut, and was removed with it (`docs/tiers.md`, T15b).
-/

namespace JinagaSpec

/-! ## A read's decisions read only its feeds' keys -/

/-- A specification's correspondences to `w` read only its feed key, once it
is canonical. -/
theorem Specification.correspondences_eq_feedKey (f w : Specification) :
    f.correspondences w = if f.canonical && w.canonical then
      (bijections f.feedKey.1 w.usedGiven).filter fun γ => f.feedKey.2 == (w.form.canon (γ.map (·.2))).2 else [] := by
  rw [Specification.correspondences]
  split
  · exact List.filter_congr fun γ hγ => by rw [(mem_bijections hγ).1]; rfl
  · rfl

theorem Specification.correspondences_readKey {f f' : Specification} (h : f.readKey = f'.readKey) (w : Specification) :
    f.correspondences w = f'.correspondences w := by
  unfold Specification.readKey at h
  rw [Specification.correspondences_eq_feedKey, Specification.correspondences_eq_feedKey]
  cases hf : f.canonical <;> cases hf' : f'.canonical <;> simp_all

/-- **Whether a rule shares a feed reads only its key.** -/
theorem sharesIn_establish_readKey (fs : List Specification) {f f' : Specification} (h : f.readKey = f'.readKey) :
    sharesIn (establish fs) f = sharesIn (establish fs) f' := by
  rw [Bool.eq_iff_iff, sharesIn_establish_iff, sharesIn_establish_iff]
  simp only [Specification.equivalent, Specification.correspondences_readKey h]

theorem Rule.shares_readKey (R : Rule) {f f' : Specification} (h : f.readKey = f'.readKey) :
    R.shares f = R.shares f' :=
  sharesIn_establish_readKey R.feeds h

/-- **Whether a rule covers a feed reads only its key and its facts.** -/
theorem Rule.covers_readKey (R : Rule) {u : Option User} {g : Graph} {q q' : Proof}
    (h : q.spec.readKey = q'.spec.readKey) (hg : q.spec.canonical = true → q.givens = q'.givens) :
    R.covers u q g = R.covers u q' g := by
  rw [Bool.eq_iff_iff, Rule.covers_iff, Rule.covers_iff]
  simp only [← Specification.correspondences_readKey h]
  cases hc : q.spec.canonical
  · simp [Specification.correspondences, hc]
  · have hgiven : q.spec.given = q'.spec.given := by
      unfold Specification.readKey at h; cases hc' : q'.spec.canonical <;> simp_all
    have hb : q.spec.bindGivens = q'.spec.bindGivens := by funext facts n; simp [Specification.bindGivens, hgiven]
    rw [hb, hg hc]

theorem all_congr_keys {α β : Type} {κ : α → β} {l l' : List α} {ok ok' : α → Bool}
    (hk : ∀ k, k ∈ l.map κ ↔ k ∈ l'.map κ) (h : ∀ a ∈ l, ∀ b ∈ l', κ a = κ b → ok a = ok' b) :
    l.all ok = l'.all ok' := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro ha b hb
    obtain ⟨a, ha', e⟩ := List.mem_map.1 ((hk _).2 (List.mem_map_of_mem hb))
    exact h a ha' b hb e ▸ ha a ha'
  · intro hb a ha
    obtain ⟨b, hb', e⟩ := List.mem_map.1 ((hk _).1 (List.mem_map_of_mem ha))
    exact (h a ha b hb' e.symm).symm ▸ hb b hb'

theorem isEmpty_congr_keys {α β : Type} {κ : α → β} {l l' : List α} (hk : ∀ k, k ∈ l.map κ ↔ k ∈ l'.map κ) :
    l.isEmpty = l'.isEmpty := by
  cases l <;> cases l'
  · rfl
  · exact absurd ((hk _).2 (List.mem_map_of_mem (List.mem_cons_self ..))) (by simp)
  · exact absurd ((hk _).1 (List.mem_map_of_mem (List.mem_cons_self ..))) (by simp)
  · rfl

/-- **The shape test reads only the keys of a read's feeds.** -/
theorem Policy.shares_readKeys (P : Policy) {p p' : Proof} (hk : ∀ k, k ∈ p.spec.readKeys ↔ k ∈ p'.spec.readKeys) :
    P.shares p = P.shares p' := by
  simp only [Specification.readKeys] at hk
  simp only [Policy.shares, Proof.feeds, List.isEmpty_map, isEmpty_congr_keys hk, List.all_map]
  congr 1
  exact all_congr_keys hk fun a _ b _ e => congrArg P.rules.any (funext fun R => R.shares_readKey e)

/-- **The fact read's decision reads only the keys of a read's feeds**, and
the facts the read binds to its givens. -/
theorem Policy.distributes_readKeys (P : Policy) {p p' : Proof} (u : Option User) (g : Graph)
    (hg : p.spec.bindGivens p.givens = p'.spec.bindGivens p'.givens)
    (hk : ∀ k, k ∈ p.spec.readKeys ↔ k ∈ p'.spec.readKeys) : P.distributes u p g = P.distributes u p' g := by
  simp only [Specification.readKeys] at hk
  simp only [Policy.distributes, Proof.feeds, List.isEmpty_map, isEmpty_congr_keys hk, List.all_map]
  congr 1
  refine all_congr_keys hk fun a _ b _ e => congrArg P.rules.any (funext fun R => R.covers_readKey e fun hc => ?_)
  have : a.given = b.given := by
    unfold Specification.readKey at e; simp only [Proof.feedProof] at hc; cases hb : b.canonical <;> simp_all
  simp only [Proof.feedProof, Proof.feedGivens, hg, this]

/-- **A legal renaming keeps a feed's key**: whether it is canonical, its
givens and its feed key. -/
theorem Specification.LegalRenaming.readKey {s : Specification} {f : Name → Name} (h : s.LegalRenaming f) :
    (s.relabel f).readKey = s.readKey := by
  obtain ⟨g, hg, hs⟩ := h.inverse
  have hc : (s.relabel f).canonical = s.canonical := by
    cases hc : s.canonical
    · cases ht : (s.relabel f).canonical
      · rfl
      · have := hg.canonical ht; rw [hs] at this; exact absurd this (by simp [hc])
    · exact h.canonical hc
  unfold Specification.readKey
  rw [hc]
  split
  · rename_i hsc
    have hk := s.canon_rewrites hsc (hc ▸ hsc) h.rewrites
    rw [s.usedGiven_rewrites hsc h.rewrites] at hk
    rw [Specification.feedKey, Specification.feedKey, s.usedGiven_rewrites hsc h.rewrites, ← hk]
    rfl
  · rfl

/-! ## Two writings of one read -/

/-- **A read apart**: it and each child specification are well formed and
declare each label once, and its givens are named once. A legal renaming is
one writing of the same read only from a read apart: there renaming apart
(`withDistinctLabels`) changes nothing, and a level's key reads the labels in
scope as distinct. -/
def Specification.Apart (s : Specification) : Prop :=
  (∀ d ∈ s.descendants, WellFormed d) ∧ (∀ d ∈ s.descendants, DistinctLabels d) ∧ (s.given.map (·.name)).Nodup

theorem Specification.isApart_iff (s : Specification) : s.isApart = true ↔ s.Apart := by
  simp [Specification.isApart, Specification.Apart, isWellFormedDeep_iff, isDistinctLabelsDeep_iff, and_assoc]

/-- **A legal renaming of a read apart is apart once it is well formed**: it
keeps the givens, and tells apart the labels each descendant declares. -/
theorem Specification.Apart.relabel {s : Specification} {f : Name → Name} (hs : s.Apart) (h : s.LegalRenaming f)
    (hwf : ∀ d ∈ (s.relabel f).descendants, WellFormed d) : (s.relabel f).Apart := by
  refine ⟨hwf, fun d hd => ?_, hs.2.2⟩
  rw [Specification.descendants_relabel] at hd
  obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
  have hD : ∀ x ∈ declaredMatches d.matchList, x ∈ s.labelsIn ++ s.given.map (·.name) :=
    fun x hx => labels_descendant hd' (List.mem_append_left _ (by rw [declaredInMatches_eq]; exact hx))
  rw [DistinctLabels, Specification.relabel, relabelMatches_eq, declaredMatches_relabel]
  exact nodup_map_of_inj (hs.2.1 d hd') fun a ha b hb => h.2 a (hD a ha) b (hD b hb)

/-- **A legal renaming keeps the keys of the feeds cut as written**, feed for
feed (`buildFeeds`). Not proved of the dependent cut the decisions read
(jinaga-spec#165 T13, T15). -/
theorem buildFeeds_readKeys_legal {s : Specification} {f : Name → Name} (h : s.LegalRenaming f) :
    (buildFeeds (s.relabel f)).map Specification.readKey = (buildFeeds s).map Specification.readKey := by
  rw [buildFeeds_legal h, List.map_map]
  exact List.map_congr_left fun e he => (legal_of_mem_buildFeeds h he).readKey

/-! ## The motivating pair (jinaga-spec#143) -/

open Build in
/-- **`undeletedTwice` collapses to `undeletedDocuments` with `x` named
`x1`**: its two negative conditions have one key, since the second is the
first with `x1` named `x2` (`repeatKey_relabel`). -/
theorem undeletedTwice_collapse : undeletedTwice.collapse = undeletedDocuments.relabel (renamingOf [("x", "x1")]) := by
  let L : List Label := [⟨"d", "Document"⟩, ⟨"g", "Group"⟩]
  let del (x : Name) : Condition := notExists [unknown x "Deleted" [path [role "document" "Document"] "d"]]
  have hk : repeatKey L (del "x2") = repeatKey L (del "x1") := by
    have hL : L.map (relabelLabel (renamingOf [("x1", "x2")])) = L := by decide +kernel
    have hm : Match.beqList (relabelMatches (renamingOf [("x1", "x2")])
        [unknown "x1" "Deleted" [path [role "document" "Document"] "d"]])
        [unknown "x2" "Deleted" [path [role "document" "Document"] "d"]] = true := by decide +kernel
    simp only [del, notExists]
    rw [← Match.eq_of_beqList hm, ← hL]
    exact repeatKey_relabel (D := ["x1", "d", "g"]) (by decide +kernel) ⟨by decide +kernel,
      by unfold Distinct; decide +kernel, isScopedMatches_spec _ _ (by decide +kernel), by decide +kernel⟩
  have hp : ∀ pc, (repeatKey L (del "x1") == repeatKey L (.path pc)) = false := fun _ => by
    simp [repeatKey, del, notExists]
  simp only [notExists, del, unknown, path, role, L] at hk hp
  simp only [Specification.collapse, undeletedTwice, undeletedDocuments, spec, unknown, notExists, path, role, givens,
    fact, collapseMatches_cons, List.map, collapseCondition, firstOfKeys, List.contains_nil, collapseMatches,
    Bool.false_eq_true, ite_false, hk, hp, List.contains_cons, beq_self_eq_true, Bool.or_false, ite_true,
    collapseProjection, Specification.relabel, relabelMatches, relabelConditions, relabelProjection]
  rfl

end JinagaSpec
