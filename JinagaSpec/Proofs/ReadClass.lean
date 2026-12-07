import JinagaSpec.Proofs.Established
import JinagaSpec.Proofs.Repeated
import JinagaSpec.Proofs.Relabel
import JinagaSpec.EstablishedCases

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

/-! ## Two writings of one read -/

/-- **A read apart**: it and each child specification are well formed and
declare each label once, and its givens are named once. A legal renaming is
one writing of the same read only between reads apart: there renaming apart
(`withDistinctLabels`) changes nothing, and a level's key reads the labels in
scope as distinct. -/
def Specification.Apart (s : Specification) : Prop :=
  (∀ d ∈ s.descendants, WellFormed d) ∧ (∀ d ∈ s.descendants, DistinctLabels d) ∧ (s.given.map (·.name)).Nodup

/-- `Specification.Apart`, decided (`Specification.isApart_iff`). -/
def Specification.isApart (s : Specification) : Bool :=
  isWellFormedDeep s && isDistinctLabelsDeep s && decide (s.given.map (·.name)).Nodup

theorem Specification.isApart_iff (s : Specification) : s.isApart = true ↔ s.Apart := by
  simp [Specification.isApart, Specification.Apart, isWellFormedDeep_iff, isDistinctLabelsDeep_iff, and_assoc]

/-- **One step between two writings of one read.** Each generator of the
equivalence is one case, with its own proof that the step keeps the keys
of the read's feeds (`ReadStep.readKeys`) and its givens
(`ReadStep.given`). -/
inductive ReadStep : Specification → Specification → Prop
  /-- Its repeated conditions collapsed (jinaga-spec#143). -/
  | collapse {s : Specification} : (∀ d ∈ s.descendants, WellFormed d) → ReadStep s s.collapsed
  /-- Its labels renamed legally, between reads apart (jinaga-spec#149). -/
  | rename {s : Specification} {f : Name → Name} : s.Apart → (s.relabel f).Apart → s.LegalRenaming f →
      ReadStep s (s.relabel f)

/-- **Two writings of one read**: the equivalence `ReadStep` generates. -/
inductive SameRead : Specification → Specification → Prop
  | step {s t : Specification} : ReadStep s t → SameRead s t
  | refl (s : Specification) : SameRead s s
  | symm {s t : Specification} : SameRead s t → SameRead t s
  | trans {s t u : Specification} : SameRead s t → SameRead t u → SameRead s u

/-- What each step keeps, every writing of one read keeps, when it is an
equivalence. -/
theorem SameRead.lift {R : Specification → Specification → Prop} (refl : ∀ s, R s s)
    (symm : ∀ {s t}, R s t → R t s) (trans : ∀ {s t u}, R s t → R t u → R s u)
    (step : ∀ {s t}, ReadStep s t → R s t) {s t : Specification} : SameRead s t → R s t
  | .step h => step h
  | .refl s => refl s
  | .symm h => symm (h.lift refl symm trans step)
  | .trans h h' => trans (h.lift refl symm trans step) (h'.lift refl symm trans step)

/-- **A legal renaming of a read apart renames its feeds**, so keeps their keys. -/
theorem Specification.readKeys_relabel {s : Specification} {f : Name → Name} (hs : s.Apart) (ht : (s.relabel f).Apart)
    (h : s.LegalRenaming f) : (s.relabel f).readKeys = s.readKeys := by
  have hfeeds : ∀ {t : Specification}, t.Apart → t.collapsed.feeds = buildFeeds t.collapse := fun ⟨hwf, hd, _⟩ => by
    rw [Specification.collapsed_eq hwf hd, Specification.feeds,
      withDistinctLabels_eq_self_of_wellFormed (Specification.collapse_wellFormed hwf) (Specification.collapse_distinct hd)]
  have hc := h.collapse hs.1 hs.2.1 hs.2.2
  rw [Specification.readKeys, Specification.readKeys, hfeeds ht, hfeeds hs,
    Specification.collapse_relabel h hs.1 hs.2.1 hs.2.2, buildFeeds_legal hc, List.map_map]
  exact List.map_congr_left fun e he => (legal_of_mem_buildFeeds hc he).readKey

theorem ReadStep.readKeys {s t : Specification} : ReadStep s t → ∀ k, k ∈ s.readKeys ↔ k ∈ t.readKeys
  | .collapse hwf, _ => by
    rw [Specification.readKeys, Specification.readKeys, Specification.collapsed_collapsed hwf]
  | .rename hs ht h, _ => by rw [Specification.readKeys_relabel hs ht h]

theorem ReadStep.given {s t : Specification} : ReadStep s t → s.given = t.given
  | .collapse _ | .rename .. => rfl

theorem SameRead.readKeys {s t : Specification} (h : SameRead s t) : ∀ k, k ∈ s.readKeys ↔ k ∈ t.readKeys :=
  h.lift (fun _ _ => .rfl) (fun h k => (h k).symm) (fun h h' k => (h k).trans (h' k)) ReadStep.readKeys

theorem SameRead.given {s t : Specification} (h : SameRead s t) : s.given = t.given :=
  h.lift (R := fun s t => s.given = t.given) (fun _ => rfl) Eq.symm Eq.trans ReadStep.given

/-- **The shape test gives every writing of one read the same answer.** -/
theorem Policy.shares_sameRead (P : Policy) {p : Proof} {t : Specification} (h : SameRead p.spec t) :
    P.shares { p with spec := t } = P.shares p :=
  (P.shares_readKeys h.readKeys).symm

/-- **The fact read's decision gives every writing of one read the same
answer**, its givens bound to the same facts. -/
theorem Policy.distributes_sameRead (P : Policy) {p : Proof} {t : Specification} (h : SameRead p.spec t)
    (u : Option User) (g : Graph) : P.distributes u { p with spec := t } g = P.distributes u p g := by
  refine (P.distributes_readKeys u g ?_ h.readKeys).symm
  funext n
  simp [Specification.bindGivens, h.given]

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
    exact repeatKey_relabel (D := ["x1", "d", "g"]) (by decide +kernel) (by unfold Distinct; decide +kernel)
      (isScopedMatches_spec _ _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have hp : ∀ pc, (repeatKey L (del "x1") == repeatKey L (.path pc)) = false := fun _ => by
    simp [repeatKey, del, notExists]
  simp only [notExists, del, unknown, path, role, L] at hk hp
  simp only [Specification.collapse, undeletedTwice, undeletedDocuments, spec, unknown, notExists, path, role, givens,
    fact, collapseMatches_cons, List.map, collapseCondition, firstOfKeys, List.contains_nil, collapseMatches,
    Bool.false_eq_true, ite_false, hk, hp, List.contains_cons, beq_self_eq_true, Bool.or_false, ite_true,
    collapseProjection, Specification.relabel, relabelMatches, relabelConditions, relabelProjection]
  rfl

/-- **`undeletedTwice` and `undeletedDocuments` are one read**: collapsed,
the first is the second with `x` named `x1`. -/
theorem undeletedTwice_sameRead : SameRead undeletedTwice undeletedDocuments := by
  have ha : undeletedTwice.isApart = true := by decide +kernel
  have hs : undeletedDocuments.isApart = true := by decide +kernel
  have ht : (undeletedDocuments.relabel (renamingOf [("x", "x1")])).isApart = true := by decide +kernel
  have hl : undeletedDocuments.isLegalRenaming (renamingOf [("x", "x1")]) = true := by decide +kernel
  obtain ⟨hwf, hd, -⟩ := (Specification.isApart_iff _).1 ha
  refine .trans (.step (.collapse hwf)) ?_
  rw [Specification.collapsed_eq hwf hd, undeletedTwice_collapse]
  exact .symm (.step (.rename ((Specification.isApart_iff _).1 hs) ((Specification.isApart_iff _).1 ht)
    (Specification.isLegalRenaming_iff.1 hl)))

/-- Hence the shape test and the fact read's decision give the two the same
answer, under every policy. -/
theorem Policy.shares_undeletedTwice (P : Policy) (givens : List FactId) :
    P.shares ⟨undeletedTwice, givens⟩ = P.shares ⟨undeletedDocuments, givens⟩ :=
  P.shares_sameRead (p := ⟨undeletedDocuments, givens⟩) (.symm undeletedTwice_sameRead)

theorem Policy.distributes_undeletedTwice (P : Policy) (givens : List FactId) (u : Option User) (g : Graph) :
    P.distributes u ⟨undeletedTwice, givens⟩ g = P.distributes u ⟨undeletedDocuments, givens⟩ g :=
  P.distributes_sameRead (p := ⟨undeletedDocuments, givens⟩) (.symm undeletedTwice_sameRead) u g

end JinagaSpec
