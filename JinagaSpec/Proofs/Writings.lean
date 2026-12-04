import JinagaSpec.Proofs.Serve
import JinagaSpec.Proofs.ContentCache
import JinagaSpec.Proofs.WellFormedCheck

/-!
# A rule's feeds are its writings' (jinaga-spec#104)

A rule's feeds are the feeds of the writings of its share specification, in
the orders the scope allows whose cuts its feeds need, that connect every
feed, one of each normal form (`Rule.feeds`, `Specification.writings`). The
writings are enumerated from the specification's normal form, so two
writings of a rule have the same feeds by construction, and so the same
answer from every decision built on them:

* `Specification.normalize_reorders`: every reordering of the matches of
  every level and of the conditions of every match has the same normal form,
  since the normal form sorts by a key no two different items share
  (`matchKey_prefixFree`, `conditionKey_prefixFree`, `mergeSort_key_perm`);
* `Rule.writingFeeds_normalize`, `Rule.feeds_normalize`, and through them
  `Rule.covers_normalize`,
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
and so the feeds (`docs/findings.md`, "A rule's feeds are those of every writing of it").
Renaming a rule's unknowns is not covered: the keys hold the names.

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

theorem Rule.mem_writingFeeds {R : Rule} {f : Specification} :
    f ∈ R.writingFeeds ↔ ∃ W ∈ R.connectedWritings, f ∈ W.feeds :=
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
  simp only [Specification.readsAs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨dW, hp⟩ := exists_mem_zip h.1 hd
  obtain ⟨⟨hk, h1⟩, h2⟩ := h.2 _ hp
  refine ⟨dW, (List.of_mem_zip hp).2, fun g a key => ?_⟩
  cases hkb : d.isKeyRunnable
  · simp [Specification.Binds, hkb, ← hk]
  · have hι := h1 ▸ correspondences_refl hc
    have hcW := (canonical_of_correspondences hι).2
    exact ⟨fun hb => hb.of_refl hc hι (hk ▸ hkb), fun hb => hb.of_refl hcW (h2 ▸ correspondences_refl hcW) hkb⟩

/-! ## The normal form is canonical

The normal form sorts by keys (`matchKey`, `conditionKey`) that no two
different matches or conditions share: each is prefix free, so a key followed
by anything determines the item and what follows. Sorting by such a key gives
one list for every order of the same items, so every reordering has the same
normal form (`Specification.normalize_reorders`). -/

/-- No key is the start of another: two keys followed by anything agree only
for the same item, followed by the same. -/
abbrev PrefixFree {α : Type} (key : α → List Nat) : Prop :=
  ∀ a b r r', key a ++ r = key b ++ r' → a = b ∧ r = r'

theorem listKey_prefixFree {α : Type} {key : α → List Nat} (h : PrefixFree key) : PrefixFree (listKey key)
  | [], [], _, _, hr => ⟨rfl, by simpa [listKey] using hr⟩
  | [], _ :: _, _, _, hr | _ :: _, [], _, _, hr => by simp [listKey] at hr
  | a :: as, b :: bs, r, r', hr => by
    simp only [listKey, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at hr
    have ⟨h1, h2⟩ := h _ _ _ _ hr
    have ⟨h3, h4⟩ := listKey_prefixFree h _ _ _ _ h2
    exact ⟨by rw [h1, h3], h4⟩

theorem nameKey_prefixFree : PrefixFree nameKey := fun a b r r' h => by
  have ⟨e, h'⟩ := listKey_prefixFree (fun a b r r' h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact ⟨by rw [← Char.ofNat_toNat a, h.1, Char.ofNat_toNat], h.2⟩) _ _ _ _ h
  exact ⟨String.ext e, h'⟩

theorem append_prefixFree {α β γ : Type} {f : γ → α} {g : γ → β} {k₁ : α → List Nat} {k₂ : β → List Nat}
    (h₁ : PrefixFree k₁) (h₂ : PrefixFree k₂) (hfg : ∀ a b, f a = f b → g a = g b → a = b) :
    PrefixFree fun c => k₁ (f c) ++ k₂ (g c) := fun a b r r' h => by
  simp only [List.append_assoc] at h
  obtain ⟨h1, h'⟩ := h₁ _ _ _ _ h
  obtain ⟨h2, rfl⟩ := h₂ _ _ _ _ h'
  exact ⟨hfg a b h1 h2, rfl⟩

theorem labelKey_prefixFree : PrefixFree labelKey :=
  append_prefixFree nameKey_prefixFree nameKey_prefixFree fun a b h1 h2 => by cases a; cases b; cases h1; cases h2; rfl

theorem roleKey_prefixFree : PrefixFree roleKey :=
  append_prefixFree nameKey_prefixFree nameKey_prefixFree fun a b h1 h2 => by cases a; cases b; cases h1; cases h2; rfl

theorem pathKey_prefixFree : PrefixFree pathKey := fun ⟨l, n, r⟩ ⟨l', n', r'⟩ (x x' : List Nat) h => by
  simp only [pathKey, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := listKey_prefixFree roleKey_prefixFree _ _ _ _ h
  obtain ⟨rfl, h2⟩ := nameKey_prefixFree _ _ _ _ h1
  obtain ⟨rfl, rfl⟩ := listKey_prefixFree roleKey_prefixFree _ _ _ _ h2
  exact ⟨rfl, rfl⟩

mutual
  theorem conditionKey_prefixFree : PrefixFree conditionKey
    | .path p, .path q, r, r', h => by
      simp only [conditionKey, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := pathKey_prefixFree _ _ _ _ h
      exact ⟨rfl, rfl⟩
    | .path _, .existential .., _, _, h | .existential .., .path _, _, _, h => by simp [conditionKey] at h
    | .existential e ms, .existential e' ms', r, r', h => by
      simp only [conditionKey, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨he, h⟩ := h
      obtain ⟨rfl, rfl⟩ := matchesKey_prefixFree _ _ _ _ h
      cases e <;> cases e' <;> simp_all

  theorem matchKey_prefixFree : PrefixFree matchKey
    | .mk u cs, .mk u' cs', r, r', h => by
      simp only [matchKey, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := labelKey_prefixFree _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := conditionsKey_prefixFree _ _ _ _ h'
      exact ⟨rfl, rfl⟩

  theorem matchesKey_prefixFree : PrefixFree matchesKey
    | [], [], _, _, h => ⟨rfl, by simpa [matchesKey] using h⟩
    | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [matchesKey] at h
    | m :: ms, m' :: ms', r, r', h => by
      simp only [matchesKey, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := matchKey_prefixFree _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := matchesKey_prefixFree _ _ _ _ h'
      exact ⟨rfl, rfl⟩

  theorem conditionsKey_prefixFree : PrefixFree conditionsKey
    | [], [], _, _, h => ⟨rfl, by simpa [conditionsKey] using h⟩
    | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [conditionsKey] at h
    | c :: cs, c' :: cs', r, r', h => by
      simp only [conditionsKey, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := conditionKey_prefixFree _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := conditionsKey_prefixFree _ _ _ _ h'
      exact ⟨rfl, rfl⟩
end

/-- Sorting by a key two items share only if equal gives one list for every
order of the same items. -/
theorem mergeSort_key_perm {α : Type} {key : α → List Nat} (hk : PrefixFree key) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) :
    l₁.mergeSort (fun a b => key a ≤ key b) = l₂.mergeSort (fun a b => key a ≤ key b) := by
  have sorted := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
    (fun _ _ _ h1 h2 => decide_eq_true (List.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by rcases List.le_total (key a) (key b) with h | h <;> simp [h])
  exact List.Perm.eq_of_pairwise
    (fun a b _ _ h1 h2 => (hk a b [] [] (by simpa using List.le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2))).1)
    (sorted _) (sorted _) ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm))

theorem sortMatches_perm {l l' : List Match} (h : l.Perm l') : sortMatches l = sortMatches l' :=
  mergeSort_key_perm matchKey_prefixFree h

theorem sortConditions_perm {l l' : List Condition} (h : l.Perm l') : sortConditions l = sortConditions l' :=
  mergeSort_key_perm conditionKey_prefixFree h

theorem normalizeEach_perm {l l' : List Match} (h : l.Perm l') : (normalizeEach l).Perm (normalizeEach l') := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => cases x; simp only [normalizeEach]; exact .cons _ ih
  | swap x y _ => cases x; cases y; simp only [normalizeEach]; exact .swap ..
  | trans _ _ ih ih' => exact ih.trans ih'

theorem normalizeConditions_perm {l l' : List Condition} (h : l.Perm l') :
    (normalizeConditions l).Perm (normalizeConditions l') := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => cases x <;> simp only [normalizeConditions] <;> exact .cons _ ih
  | swap x y _ => cases x <;> cases y <;> simp only [normalizeConditions] <;> exact .swap ..
  | trans _ _ ih ih' => exact ih.trans ih'

mutual
  theorem normalizeEach_reorders : ∀ ms l, ReordersMatches ms l → normalizeEach ms = normalizeEach l
    | [], [], _ => rfl
    | .mk u cs :: ms, .mk _ cs' :: ms', h => by
      rw [ReordersMatches] at h
      obtain ⟨rfl, ⟨l, hl, hp⟩, h'⟩ := h
      rw [normalizeEach, normalizeEach, normalizeConditions_reorders cs l hl,
        sortConditions_perm (normalizeConditions_perm hp), normalizeEach_reorders ms ms' h']
    | [], _ :: _, h | _ :: _, [], h => by simp [ReordersMatches] at h

  theorem normalizeConditions_reorders : ∀ cs l, ReordersConditions cs l → normalizeConditions cs = normalizeConditions l
    | [], [], _ => rfl
    | .path _ :: cs, .path _ :: cs', h => by
      rw [ReordersConditions] at h
      obtain ⟨rfl, h'⟩ := h
      rw [normalizeConditions, normalizeConditions, normalizeConditions_reorders cs cs' h']
    | .existential _ ms :: cs, .existential _ ms' :: cs', h => by
      rw [ReordersConditions] at h
      obtain ⟨rfl, ⟨l, hl, hp⟩, h'⟩ := h
      rw [normalizeConditions, normalizeConditions, normalizeEach_reorders ms l hl,
        sortMatches_perm (normalizeEach_perm hp), normalizeConditions_reorders cs cs' h']
    | [], _ :: _, h | _ :: _, [], h | .path _ :: _, .existential .. :: _, h
    | .existential .. :: _, .path _ :: _, h => by simp [ReordersConditions] at h
end

mutual
  theorem normalizeProjection_reorders : ∀ p p', ReordersProjection p p' → normalizeProjection p = normalizeProjection p'
    | .fact _, .fact _, rfl => rfl
    | .composite cs, .composite cs', h => by
      rw [normalizeProjection, normalizeProjection, normalizeComponents_reorders cs cs' h]
    | .fact _, .composite _, h | .composite _, .fact _, h => by simp [ReordersProjection] at h

  theorem normalizeComponents_reorders : ∀ cs cs', ReordersComponents cs cs' → normalizeComponents cs = normalizeComponents cs'
    | [], [], _ => rfl
    | .specification _ ms p :: cs, .specification _ ms' p' :: cs', ⟨rfl, ⟨l, hl, hp⟩, hpp, h⟩ => by
      rw [normalizeComponents, normalizeComponents, normalizeEach_reorders ms l hl, sortMatches_perm (normalizeEach_perm hp),
        normalizeProjection_reorders p p' hpp, normalizeComponents_reorders cs cs' h]
    | [], _ :: _, h | _ :: _, [], h => by simp [ReordersComponents] at h
    | .specification .. :: _, .fact .. :: _, h | .specification .. :: _, .field .. :: _, h
    | .specification .. :: _, .hash .. :: _, h => by simp [ReordersComponents] at h
    | .fact .. :: cs, c' :: cs', h | .field .. :: cs, c' :: cs', h | .hash .. :: cs, c' :: cs', h => by
      cases c' <;> simp only [ReordersComponents, reduceCtorEq, false_and] at h <;>
        simp only [normalizeComponents, h.1, normalizeComponents_reorders cs cs' h.2]
end

/-- **The normal form is the same for every reordering**: of the matches of
any level and the conditions of any match. -/
theorem Specification.normalize_reorders {s t : Specification} (h : s.Reorders t) : s.normalize = t.normalize := by
  obtain ⟨hg, ⟨l, hl, hp⟩, hproj⟩ := h
  simp only [Specification.normalize, hg, normalizeEach_reorders _ _ hl, sortMatches_perm (normalizeEach_perm hp),
    normalizeProjection_reorders _ _ hproj]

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
  have he (s : Specification) : s.erase.normalize = s.normalize.erase := by
    simp only [Specification.normalize, Specification.erase, normalizeProjection_erase]
  simp only [Specification.writings, he, h]

variable {R R' : Rule}

theorem Rule.writingFeeds_normalize (hs : R.share.normalize = R'.share.normalize) :
    R.writingFeeds = R'.writingFeeds := by
  simp only [Rule.writingFeeds, Rule.connectedWritings, Specification.writings_normalize hs]

/-- **Two writings of a rule have the same feeds.** -/
theorem Rule.feeds_normalize (hs : R.share.normalize = R'.share.normalize) : R.feeds = R'.feeds := by
  simp only [Rule.feeds, Rule.writingFeeds_normalize hs]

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
    rw [Rule.Names_normalize (hf R hR).1 (hf R hR).2, Rule.writingFeeds_normalize (hf R hR).1] at h
    exact ⟨R, hR, h⟩
  · rintro ⟨R, hR, h⟩
    refine ⟨f R, ⟨R, hR, rfl⟩, ?_⟩
    rwa [Rule.Names_normalize (hf R hR).1 (hf R hR).2, Rule.writingFeeds_normalize (hf R hR).1]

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
