import JinagaSpec.Proofs.Serve
import JinagaSpec.Proofs.ContentCache
import JinagaSpec.Proofs.WellFormedCheck

/-!
# A rule's feeds are its writings' (jinaga-spec#104)

A rule's feeds are the feeds of every writing of its share specification, in
an order the scope allows, that connects every feed (`Rule.feeds`,
`Specification.writings`). The writings are enumerated from the
specification's normal form, so two writings of a rule have the same feeds by
construction, and so the same answer from every decision built on them:

* `Rule.feeds_normalize`, and through it `Rule.covers_normalize`,
  `Rule.shares_normalize`, `Rule.assignments_normalize`;
* for a policy whose rules are each written again
  (`{ P with rules := P.rules.map f }`, `f` keeping each rule's normal form
  and user query): `Policy.tupled_rewrite` and `Policy.relevant_rewrite`
  (Relevant(u, G), T1's bound and the complement of T6's `Policy.Hidden`),
  `Policy.distributes_rewrite` (the fact read and the feed endpoint) and
  `Policy.shares_rewrite` (the shape test, `denied_final`).

The hypothesis is that the two share specifications have the same normal form
(`Specification.normalize`): the same matches and conditions, at every level,
in whatever order. It is not `Specification.Indistinguishable`, the content
read's: two specifications with one canonical form may write a path
condition on either of its ends, which changes the orders their scopes allow,
and so the feeds (`docs/findings.md`, "A rule's feeds are its writings'").
Renaming a rule's unknowns is not covered: the normal form sorts by text,
which holds the names.

What a writing gives the theorems that read a rule's feeds:
`Rule.mem_connectedWritings` (each descendant well formed, every match with a
path condition, every feed joined), and `Specification.binds_readsAs` (each
descendant of the rule binds what the writing's binds, once
`Specification.readsAs` has checked their correspondences). The check
`Rule.isConnectable` decides `Rule.Connectable` (`Rule.isConnectable_iff`),
which T6 on the content read assumes (`admits_local`).
-/
namespace JinagaSpec

variable {g : Graph}

mutual
  theorem isRootedMatches_iff : ∀ ms : List Match, isRootedMatches ms = true ↔ RootedMatches ms
    | [] => by simp [isRootedMatches, RootedMatches]
    | .mk _ cs :: rest => by
      simp only [isRootedMatches, RootedMatches, Bool.and_eq_true, List.any_eq_true, isRootedConditions_iff cs,
        isRootedMatches_iff rest, and_assoc]

  theorem isRootedConditions_iff : ∀ cs : List Condition, isRootedConditions cs = true ↔ RootedConditions cs
    | [] => by simp [isRootedConditions, RootedConditions]
    | .path _ :: cs => by simp only [isRootedConditions, RootedConditions, isRootedConditions_iff cs]
    | .existential _ ms :: cs => by
      simp only [isRootedConditions, RootedConditions, Bool.and_eq_true, isRootedMatches_iff ms,
        isRootedConditions_iff cs]
end

/-! ## What a connected writing gives -/

/-- A writing a rule's feeds come from has descendants that are well formed
and give every match a path condition, and every feed of it is joined. -/
theorem Rule.mem_connectedWritings {R : Rule} {W : Specification} (h : W ∈ R.connectedWritings) :
    (∀ d ∈ W.descendants, WellFormed d) ∧ (∀ d ∈ W.descendants, RootedMatches d.matchList) ∧
      ∀ f ∈ W.feeds, isJoined f = true := by
  simp only [Rule.connectedWritings, Specification.writings, List.mem_filter, Specification.isFeedable,
    Bool.and_eq_true, List.all_eq_true, isRootedMatches_iff] at h
  exact ⟨(isWellFormedDeep_iff W).1 h.1.2, h.2.1, h.2.2⟩

theorem Rule.mem_feeds {R : Rule} {f : Specification} : f ∈ R.feeds ↔ ∃ W ∈ R.connectedWritings, f ∈ W.feeds :=
  List.mem_flatMap

/-- **What `Rule.isConnectable` decides.** Some writing of the rule's share
specification in an order its scope allows has every match, at any depth,
with a path condition and every feed joined, and reads as the rule: its
descendants, paired in order with the rule's, pass `isKeyRunnable` alike and
correspond to them as each does to itself. -/
def Rule.Connectable (R : Rule) : Prop :=
  ∃ W ∈ R.share.writings, (∀ d ∈ W.descendants, RootedMatches d.matchList) ∧ (∀ f ∈ W.feeds, isJoined f = true) ∧
    R.share.descendants.length = W.descendants.length ∧
    ∀ p ∈ R.share.descendants.zip W.descendants, p.1.isKeyRunnable = p.2.isKeyRunnable ∧
      p.1.correspondences p.1 = p.1.correspondences p.2 ∧ p.2.correspondences p.2 = p.2.correspondences p.1

theorem Rule.isConnectable_iff {R : Rule} : R.isConnectable = true ↔ R.Connectable := by
  simp only [Rule.isConnectable, Rule.connectedWritings, Specification.isFeedable, Specification.readsAs,
    List.any_eq_true, List.mem_filter, Bool.and_eq_true, List.all_eq_true, isRootedMatches_iff, beq_iff_eq,
    Rule.Connectable, Prod.forall, and_assoc]

/-- The connected writing `Rule.Connectable` names reads as the rule. -/
theorem Rule.Connectable.readsAs {R : Rule} (h : R.Connectable) :
    ∃ W ∈ R.connectedWritings, R.share.readsAs W = true := by
  obtain ⟨W, hW, h⟩ := List.any_eq_true.1 (Rule.isConnectable_iff.2 h)
  exact ⟨W, hW, h⟩

/-- An item of a list has a partner in a list of the same length. -/
theorem exists_mem_zip {α β : Type} {l₁ : List α} {l₂ : List β} (hl : l₁.length = l₂.length) {x : α}
    (hx : x ∈ l₁) : ∃ y, (x, y) ∈ l₁.zip l₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hi2 : i < l₂.length := hl ▸ hi
  have h := List.getElem_mem (l := l₁.zip l₂) (n := i) (by simp; omega)
  rw [List.getElem_zip] at h
  exact ⟨_, h⟩

/-- **A writing that reads as a specification binds what it binds.** Each
canonical descendant of `s` binds the facts its pair in `W` binds, on every
graph and under every assignment. -/
theorem Specification.binds_readsAs {s W : Specification} (h : s.readsAs W = true) {d : Specification}
    (hd : d ∈ s.descendants) (hc : d.canonical = true) :
    ∃ dW ∈ W.descendants, ∀ (g : Graph) (a : Env) (key : FactId), d.Binds g a key ↔ dW.Binds g a key := by
  simp only [Specification.readsAs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨dW, hp⟩ := exists_mem_zip h.1 hd
  obtain ⟨⟨hk, h1⟩, h2⟩ := h.2 _ hp
  refine ⟨dW, (List.of_mem_zip hp).2, fun g a key => ?_⟩
  cases hkb : d.isKeyRunnable
  · simp [Specification.Binds, hkb, ← hk]
  · have hι := h1 ▸ correspondences_refl hc
    have hcW := (canonical_of_correspondences hι).2
    exact ⟨fun hb => hb.of_refl hc hι (hk ▸ hkb), fun hb => hb.of_refl hcW (h2 ▸ correspondences_refl hcW) hkb⟩

/-! ## Two writings of a rule -/

mutual
  theorem normalizeProjection_erase : ∀ p : Projection, normalizeProjection p.erase = (normalizeProjection p).erase
    | .fact _ => rfl
    | .composite cs => by
      simp only [Projection.erase, normalizeProjection, normalizeComponents_erase cs]
  theorem normalizeComponents_erase : ∀ cs : List Component,
      normalizeComponents (Component.eraseList cs) = Component.eraseList (normalizeComponents cs)
    | [] => rfl
    | .specification n ms p :: cs => by
      simp only [Component.eraseList, normalizeComponents, normalizeProjection_erase p, normalizeComponents_erase cs]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
      simp only [Component.eraseList, normalizeComponents, normalizeComponents_erase cs]
end

/-- Two specifications with one normal form have the same writings. -/
theorem Specification.writings_normalize {s t : Specification} (h : s.normalize = t.normalize) :
    s.writings = t.writings := by
  have he : s.erase.normalize = t.erase.normalize := by
    have hg := congrArg Specification.given h
    have hm := congrArg Specification.matchList h
    have hp := congrArg (fun s => (Specification.projection s).erase) h
    simp only [Specification.normalize] at hg hm hp
    simp only [Specification.normalize, Specification.erase, normalizeProjection_erase, hg, hm, hp]
  simp only [Specification.writings, he]

variable {R R' : Rule}

/-- **Two writings of a rule have the same feeds.** -/
theorem Rule.feeds_normalize (hs : R.share.normalize = R'.share.normalize) : R.feeds = R'.feeds := by
  simp only [Rule.feeds, Rule.connectedWritings, Specification.writings_normalize hs]

theorem Rule.userProof_normalize (hs : R.share.normalize = R'.share.normalize) (hu : R.user = R'.user) :
    R.userProof = R'.userProof := by
  have hg : R.share.given = R'.share.given := by simpa [Specification.normalize] using congrArg Specification.given hs
  funext a; simp only [Rule.userProof, hu, hg]

theorem Rule.names_normalize (hs : R.share.normalize = R'.share.normalize) (hu : R.user = R'.user) :
    R.names = R'.names := by
  funext g u a; simp only [Rule.names, hu, Rule.userProof_normalize hs hu]

theorem Rule.Names_normalize (hs : R.share.normalize = R'.share.normalize) (hu : R.user = R'.user) :
    R.Names = R'.Names := by
  funext g u a; simp only [Rule.Names, hu, Rule.userProof_normalize hs hu]

/-- **The assignments a rule tries are the same in every writing of it.** -/
theorem Rule.assignments_normalize (hs : R.share.normalize = R'.share.normalize) :
    R.assignments = R'.assignments := by
  funext f; simp only [Rule.assignments, Rule.feeds_normalize hs]

/-- **Whether a rule covers a feed is the same in every writing of it.** -/
theorem Rule.covers_normalize (hs : R.share.normalize = R'.share.normalize) (hu : R.user = R'.user) :
    R.covers = R'.covers := by
  funext u f g; simp only [Rule.covers, Rule.assignments_normalize hs, Rule.names_normalize hs hu]

/-- **Whether a rule shares a feed is the same in every writing of it.** -/
theorem Rule.shares_normalize (hs : R.share.normalize = R'.share.normalize) : R.shares = R'.shares := by
  funext f; simp only [Rule.shares, Rule.feeds_normalize hs]

/-! ## A policy whose rules are written again -/

variable {P : Policy} {f : Rule → Rule}

/-- **Tupled(u, G) is the same in every writing of the rules.** -/
theorem Policy.tupled_rewrite (hf : ∀ R ∈ P.rules, (f R).share.normalize = R.share.normalize ∧ (f R).user = R.user)
    {u : User} {x : FactId} : ({ P with rules := P.rules.map f } : Policy).Tupled g u x ↔ P.Tupled g u x := by
  simp only [Policy.Tupled, List.mem_map]
  constructor
  · rintro ⟨_, ⟨R, hR, rfl⟩, h⟩
    rw [Rule.Names_normalize (hf R hR).1 (hf R hR).2, Rule.feeds_normalize (hf R hR).1] at h
    exact ⟨R, hR, h⟩
  · rintro ⟨R, hR, h⟩
    refine ⟨f R, ⟨R, hR, rfl⟩, ?_⟩
    rwa [Rule.Names_normalize (hf R hR).1 (hf R hR).2, Rule.feeds_normalize (hf R hR).1]

/-- **Relevant(u, G) is the same in every writing of the rules**: T1's bound,
and the complement of T6's `Policy.Hidden`. -/
theorem Policy.relevant_rewrite (hf : ∀ R ∈ P.rules, (f R).share.normalize = R.share.normalize ∧ (f R).user = R.user)
    {u : User} {x : FactId} : ({ P with rules := P.rules.map f } : Policy).Relevant g u x ↔ P.Relevant g u x := by
  simp only [Policy.Relevant, Policy.tupled_rewrite hf]

/-- **The fact read's and the feed endpoint's decision is the same in every
writing of the rules.** -/
theorem Policy.distributes_rewrite (hf : ∀ R ∈ P.rules, (f R).share.normalize = R.share.normalize ∧ (f R).user = R.user)
    (u : User) (p : Proof) (g : Graph) :
    ({ P with rules := P.rules.map f } : Policy).distributes u p g = P.distributes u p g := by
  simp only [Policy.distributes, List.any_map, Function.comp_def]
  exact congrArg (!p.feeds.isEmpty && ·) (all_congr_mem fun q _ => any_congr_mem fun R hR => by
    rw [Rule.covers_normalize (hf R hR).1 (hf R hR).2])

/-- **The shape test is the same in every writing of the rules.** -/
theorem Policy.shares_rewrite (hf : ∀ R ∈ P.rules, (f R).share.normalize = R.share.normalize) (p : Proof) :
    ({ P with rules := P.rules.map f } : Policy).shares p = P.shares p := by
  simp only [Policy.shares, List.any_map, Function.comp_def]
  exact congrArg (!p.feeds.isEmpty && ·) (all_congr_mem fun q _ => any_congr_mem fun R hR => by
    rw [Rule.shares_normalize (hf R hR)])

end JinagaSpec
