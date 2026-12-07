import JinagaSpec.Proofs.Established
import JinagaSpec.Proofs.Repeated
import JinagaSpec.Proofs.Relabel

namespace JinagaSpec

/-! ## A read's decisions read only its feeds' keys -/

/-- **What a read's decisions read of one of its feeds**: nothing of a feed
that is not canonical, which corresponds to no feed; of a canonical one, its
givens and its feed key (`Specification.feedKey`). -/
def Specification.readKey (f : Specification) : Option (List Label × List Label × List Nat) :=
  if f.canonical then some (f.given, f.feedKey) else none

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
theorem Rule.shares_readKey (R : Rule) {f f' : Specification} (h : f.readKey = f'.readKey) :
    R.shares f = R.shares f' := by
  rw [Bool.eq_iff_iff, Rule.shares_iff, Rule.shares_iff]
  simp only [Specification.equivalent, Specification.correspondences_readKey h]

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

/-- The keys of a read's feeds: what its decisions read of them. -/
def Specification.readKeys (s : Specification) : List (Option (List Label × List Label × List Nat)) :=
  s.collapsed.feeds.map Specification.readKey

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

end JinagaSpec
