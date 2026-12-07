import JinagaSpec.Proofs.Serve
import JinagaSpec.Proofs.ContentCache
import JinagaSpec.Proofs.WellFormedCheck
import JinagaSpec.Proofs.NormalForm

/-!
# A rule's feeds are its writings' (jinaga-spec#104)

A rule's feeds are the feeds of the writings of its share specification, in
the orders the scope allows whose cuts its feeds need, that connect every
feed (`Rule.writingFeeds`, `Specification.writings`), one of each class kept
as its established feeds (`Rule.established`, jinaga-spec#134). The writings are enumerated from the specification's normal form, its repeated conditions collapsed (jinaga-spec#143, `Rule.writingFeeds_collapse`), so two
writings of a rule have the same feeds by construction, and so the same
answer from every decision built on them:

* `Specification.normalize_rewrites` (`Proofs/NormalForm.lean`): a
  specification written again, its unknowns renamed legally and the matches
  of every level and the conditions of every match in any order, has the same
  normal form;
* `Rule.writingFeeds_normalize`, `Rule.established_normalize` (jinaga-spec#134,
  `Rule.established_rewrites`), and through the established
  feeds `Rule.covers_normalize`, `Rule.shares_normalize`,
  `Rule.assignments_normalize`;
* for a policy whose rules are each written again
  (`{ P with rules := P.rules.map f }`, `f` keeping each rule's normal form
  and user query): `Policy.tupled_rewrite` and `Policy.relevant_rewrite`
  (Relevant(u, G), T1's bound and the complement of T6's `Policy.Hidden`),
  `Policy.distributes_rewrite` (the fact read and the feed endpoint) and
  `Policy.shares_rewrite` (the shape test, `denied_final`).

The hypothesis is that the two share specifications have the same normal form
(`Specification.normalize`), which `Specification.normalize_rewrites` gives
every two writings of a rule. It is not `Specification.Indistinguishable`,
the content read's: two specifications with one canonical form may write a
path condition on either of its ends, which changes the orders their scopes
allow, and so the feeds (`docs/findings.md`, "A rule's feeds are those of
every writing of it").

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

/-! ## What a connected writing gives -/

/-- A writing a rule's feeds come from has descendants that are well formed
and give every match a path condition, and every feed of it is joined. -/
theorem Rule.mem_connectedWritings {R : Rule} {W : Specification} (h : W ∈ R.connectedWritings) :
    (∀ d ∈ W.descendants, WellFormed d) ∧ (∀ d ∈ W.descendants, RootedMatches d.matchList) ∧
      ∀ f ∈ W.writtenFeeds, isJoined f = true := by
  simp only [Rule.connectedWritings, Specification.writings, writingsOf, List.mem_filter, Specification.isFeedable,
    Bool.and_eq_true, List.all_eq_true, isRootedDeep_iff] at h
  exact ⟨(isWellFormedDeep_iff W).1 h.1.2, h.2.1, h.2.2⟩

theorem Rule.mem_writingFeeds {R : Rule} {f : Specification} :
    f ∈ R.writingFeeds ↔ ∃ W ∈ R.connectedWritings, f ∈ W.writtenFeeds :=
  List.mem_flatMap

/-- **What `Rule.isConnectable` decides.** Some writing of the rule's share
specification in an order its scope allows has every match, at any depth,
with a path condition and every feed joined, and reads as the rule: its
descendants, paired in order with the rule's, at each canonical descendant of
the rule pass `isKeyRunnable` alike and correspond to it as each does to
itself. -/
def Rule.Connectable (R : Rule) : Prop :=
  ∃ W ∈ R.share.normalize.collapsed.writings, (∀ d ∈ W.descendants, RootedMatches d.matchList) ∧ (∀ f ∈ W.writtenFeeds, isJoined f = true) ∧
    R.share.descendants.length = W.descendants.length ∧
    ∀ p ∈ R.share.descendants.zip W.descendants, p.1.canonical = true → p.1.isKeyRunnable = p.2.isKeyRunnable ∧
      p.1.correspondences p.1 = p.1.correspondences p.2 ∧ p.2.correspondences p.2 = p.2.correspondences p.1

theorem not_or_eq_true_iff {a b : Bool} : (!a || b) = true ↔ (a = true → b = true) := by cases a <;> simp

theorem Rule.isConnectable_iff {R : Rule} : R.isConnectable = true ↔ R.Connectable := by
  simp only [Rule.isConnectable, Rule.connectedWritings, Specification.isFeedable, Specification.readsAs, not_or_eq_true_iff,
    List.any_eq_true, List.mem_filter, Bool.and_eq_true, List.all_eq_true, isRootedDeep_iff, beq_iff_eq,
    Rule.Connectable, Prod.forall, and_assoc]

/-- The connected writing `Rule.Connectable` names reads as the rule. -/
theorem Rule.Connectable.readsAs {R : Rule} (h : R.Connectable) :
    ∃ W ∈ R.connectedWritings, R.share.readsAs W = true :=
  List.any_eq_true.1 (Rule.isConnectable_iff.2 h)

/-- An item of a list has a partner in a list of the same length. -/
theorem exists_mem_zip {α β : Type} {l₁ : List α} {l₂ : List β} (hl : l₁.length = l₂.length) {x : α}
    (hx : x ∈ l₁) : ∃ y, (x, y) ∈ l₁.zip l₂ := by
  rw [← List.map_fst_zip (l₁ := l₁) (l₂ := l₂) (by omega), List.mem_map] at hx
  obtain ⟨⟨a, b⟩, h, rfl⟩ := hx
  exact ⟨b, h⟩

/-- **A writing that reads as a specification binds what it binds.** Each
canonical descendant of `s` binds the facts its pair in `W` binds, on every
graph and under every assignment. -/
theorem Specification.binds_readsAs {s W : Specification} (h : s.readsAs W = true) {d : Specification}
    (hd : d ∈ s.descendants) (hc : d.canonical = true) :
    ∃ dW ∈ W.descendants, ∀ (g : Graph) (a : Env) (key : FactId), d.Binds g a key ↔ dW.Binds g a key := by
  simp only [Specification.readsAs, not_or_eq_true_iff, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨dW, hp⟩ := exists_mem_zip h.1 hd
  obtain ⟨⟨hk, h1⟩, h2⟩ := h.2 _ hp hc
  refine ⟨dW, (List.of_mem_zip hp).2, fun g a key => ?_⟩
  cases hkb : d.isKeyRunnable
  · simp [Specification.Binds, hkb, ← hk]
  · have hι := h1 ▸ correspondences_refl hc
    have hcW := (canonical_of_correspondences hι).2
    exact ⟨fun hb => hb.of_refl hc hι (hk ▸ hkb), fun hb => hb.of_refl hcW (h2 ▸ correspondences_refl hcW) hkb⟩

/-! ## Two writings of a rule -/

/-- Two specifications with one normal form have the same writings. -/
theorem Specification.writings_normalize {s t : Specification} (h : s.normalize = t.normalize) :
    s.writings = t.writings := by
  simp only [Specification.writings, h]

variable {R R' : Rule}

/-- **Two rules whose normal forms collapse to one normal form have the same
writing feeds**: a rule and the rule with a condition written again, in any
order (jinaga-spec#143). -/
theorem Rule.writingFeeds_collapse (hs : R.share.normalize.collapsed.normalize = R'.share.normalize.collapsed.normalize) :
    R.writingFeeds = R'.writingFeeds := by
  simp only [Rule.writingFeeds, Rule.connectedWritings, Specification.writings_normalize hs]

theorem Rule.writingFeeds_normalize (hs : R.share.normalize = R'.share.normalize) :
    R.writingFeeds = R'.writingFeeds :=
  Rule.writingFeeds_collapse (by rw [hs])

/-- **Two writings of a rule have the same established feeds**, and so the
same answer to every request (jinaga-spec#134). -/
theorem Rule.established_normalize (hs : R.share.normalize = R'.share.normalize) :
    R.established = R'.established := by
  simp only [Rule.established, Rule.writingFeeds_normalize hs]

theorem Rule.userProof_normalize (hs : R.share.normalize = R'.share.normalize) (hu : R.user = R'.user) :
    R.userProof = R'.userProof := by
  have hg : R.share.given = R'.share.given := by
    rw [← R.share.normalize_given, ← R'.share.normalize_given, hs]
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
  funext f; simp only [Rule.assignments, Rule.candidates, Rule.established_normalize hs]

/-- **Whether a rule covers a feed is the same in every writing of it.** -/
theorem Rule.covers_normalize (hs : R.share.normalize = R'.share.normalize) (hu : R.user = R'.user) :
    R.covers = R'.covers := by
  funext u f g; simp only [Rule.covers, Rule.assignments_normalize hs, Rule.names_normalize hs hu]

/-- **Whether a rule shares a feed is the same in every writing of it.** -/
theorem Rule.shares_normalize (hs : R.share.normalize = R'.share.normalize) : R.shares = R'.shares := by
  funext f; simp only [Rule.shares, Rule.candidates, Rule.established_normalize hs]

/-- **A rule written again has the same established feeds**: its unknowns
renamed legally, and the matches of every level and the conditions of every
match in any order. The other theorems of this section follow likewise from
`Specification.normalize_rewrites`. -/
theorem Rule.established_rewrites (h : R.share.Rewrites R'.share) : R.established = R'.established :=
  Rule.established_normalize (Specification.normalize_rewrites h)

/-! ## A policy whose rules are written again -/

variable {P : Policy} {f : Rule → Rule}

/-- **Tupled(u, G) is the same in every writing of the rules.** -/
theorem Policy.tupled_rewrite (hf : ∀ R ∈ P.rules, (f R).share.normalize = R.share.normalize ∧ (f R).user = R.user)
    {u : Option User} {x : FactId} : ({ P with rules := P.rules.map f } : Policy).Tupled g u x ↔ P.Tupled g u x := by
  simp only [Policy.Tupled, List.mem_map]
  constructor
  · rintro ⟨_, ⟨R, hR, rfl⟩, h⟩
    rw [Rule.Names_normalize (hf R hR).1 (hf R hR).2, Rule.writingFeeds_normalize (hf R hR).1] at h
    exact ⟨R, hR, h⟩
  · rintro ⟨R, hR, h⟩
    refine ⟨f R, ⟨R, hR, rfl⟩, ?_⟩
    rwa [Rule.Names_normalize (hf R hR).1 (hf R hR).2, Rule.writingFeeds_normalize (hf R hR).1]

/-- **Relevant(u, G) is the same in every writing of the rules**: T1's bound,
and the complement of T6's `Policy.Hidden`. -/
theorem Policy.relevant_rewrite (hf : ∀ R ∈ P.rules, (f R).share.normalize = R.share.normalize ∧ (f R).user = R.user)
    {u : Option User} {x : FactId} : ({ P with rules := P.rules.map f } : Policy).Relevant g u x ↔ P.Relevant g u x := by
  simp only [Policy.Relevant, Policy.tupled_rewrite hf]

/-- **The fact read's and the feed endpoint's decision is the same in every
writing of the rules.** -/
theorem Policy.distributes_rewrite (hf : ∀ R ∈ P.rules, (f R).share.normalize = R.share.normalize ∧ (f R).user = R.user)
    (u : Option User) (p : Proof) (g : Graph) :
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

/-! ## A repeated condition (jinaga-spec#143)

A rule's writings are those of its share specification's normal form
collapsed (`Rule.connectedWritings`), and a read's feeds those of its
specification renamed apart and collapsed (`Specification.collapsed`,
`Proofs/Repeated.lean`). -/

/-- **What a rule's writings are taken from reads what its normal form
reads** (`Rule.connectedWritings`): its normal form renamed apart and
collapsed, every descendant well formed. -/
theorem Rule.writingSource_readsOf (R : Rule) (h : ∀ d ∈ R.share.normalize.descendants, WellFormed d)
    (g : Graph) (env : Env) : R.share.normalize.collapsed.readsOf g env = R.share.normalize.readsOf g env :=
  Specification.collapsed_readsOf h g env

/-- **The rule side.** Two rules whose normal forms collapse to one normal
form have the same established feeds: among them a rule and the rule with a
condition written again under other labels (`undeletedTwice` and
`undeletedDocuments`), and two rules that repeat a condition in different
orders. Two rules whose repeats are written differently, one of them keeping
a copy the other does not have, are not covered: their established feeds
have the same feed keys on the vectors, which is not proved
(`docs/findings.md`, "A repeated condition is one condition"). -/
theorem Rule.established_collapse (hs : R.share.normalize.collapsed.normalize = R'.share.normalize.collapsed.normalize) :
    R.established = R'.established := by
  simp only [Rule.established, Rule.writingFeeds_collapse hs]

/-- **The shape test does not see the read's repeated conditions**: a read and
its collapsed form are decided alike. -/
theorem Policy.shares_collapse {P : Policy} {p : Proof} (hwf : ∀ d ∈ p.spec.descendants, WellFormed d) :
    P.shares { p with spec := p.spec.collapsed } = P.shares p := by
  simp only [Policy.shares, Proof.feeds_collapsed hwf]

/-- **Nor does the fact read's decision.** -/
theorem Policy.distributes_collapse {P : Policy} {p : Proof} (hwf : ∀ d ∈ p.spec.descendants, WellFormed d)
    (u : Option User) (g : Graph) : P.distributes u { p with spec := p.spec.collapsed } g = P.distributes u p g := by
  simp only [Policy.distributes, Proof.feeds_collapsed hwf]

end JinagaSpec
