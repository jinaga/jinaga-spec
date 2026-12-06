import JinagaSpec.Content
import JinagaSpec.Proofs.Correspond

/-!
# Established feeds (jinaga-spec#134)

What the established feeds are, and that a request decided against them
admits what the rule's writing feeds admit.

* **The set** (`Rule.established_spec`): every established feed is a
  canonical writing feed; every canonical writing feed is one established
  feed (`Specification.SameFeed`: the same used givens, and equivalent with
  each given paired with itself); and no two established feeds are one.
* **The counts check never refuses an equivalence**
  (`countsAgree_of_correspondence`), and refuses, before any correspondence is
  computed, a feed with more facts than every established feed
  (`Rule.candidates_larger`).
* **Admission** (`Rule.mem_assignments`, `Rule.covers_iff`,
  `Rule.covers_iff_equiv`, `Rule.shares_iff`): the assignments a request
  tries are exactly those of every correspondence, every `γ`, to every
  writing feed. So a rule covers a feed exactly when some writing feed is
  equivalent to it under some bijection `γ` of the givens (`Form.EquivUnder`)
  under whose assignment the rule names the reader.

One established feed relates a requested feed under the same correspondences
as any writing feed of its class (`Specification.SameFeed.correspondences`):
their keys agree inside any order of the givens, so the key comparison of
`Specification.correspondences` composes.
-/
namespace JinagaSpec

/-! ## The first of each key -/

section
variable {β : Type} [BEq β] {key : Specification → β}

theorem mem_of_mem_firstOfKeys : ∀ {seen : List β} {fs : List Specification} {f : Specification},
    f ∈ firstOfKeys key seen fs → f ∈ fs
  | _, [], _, h => by simp [firstOfKeys] at h
  | _, _ :: _, _, h => by
    simp only [firstOfKeys] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_of_mem_firstOfKeys h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_firstOfKeys h)

variable [LawfulBEq β]

/-- Each specification's key is one of `seen`, or one kept has it. -/
theorem firstOfKeys_complete : ∀ {seen : List β} {fs : List Specification} {f : Specification}, f ∈ fs →
    key f ∈ seen ∨ ∃ e ∈ firstOfKeys key seen fs, key e = key f
  | _, [], _, h => by simp at h
  | seen, x :: fs, f, h => by
    simp only [firstOfKeys]
    split
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl (List.contains_iff_mem.1 ‹_›)
      · exact firstOfKeys_complete h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨_, List.mem_cons_self, rfl⟩
      · rcases firstOfKeys_complete (seen := key x :: seen) h with h | ⟨e, he, hk⟩
        · rcases List.mem_cons.1 h with h | h
          · exact .inr ⟨x, List.mem_cons_self, h.symm⟩
          · exact .inl h
        · exact .inr ⟨e, List.mem_cons_of_mem _ he, hk⟩

/-- The keys kept are none of `seen`, and each is kept once. -/
theorem firstOfKeys_distinct : ∀ {seen : List β} {fs : List Specification},
    (∀ e ∈ firstOfKeys key seen fs, key e ∉ seen) ∧ (firstOfKeys key seen fs).Pairwise (key · ≠ key ·)
  | _, [] => by simp [firstOfKeys]
  | seen, x :: fs => by
    simp only [firstOfKeys]
    split
    · exact firstOfKeys_distinct
    · rename_i hx
      have ⟨hn, hp⟩ := firstOfKeys_distinct (seen := key x :: seen) (fs := fs)
      refine ⟨fun e he => ?_, List.pairwise_cons.2 ⟨fun e he h => hn e he (h ▸ List.mem_cons_self), hp⟩⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact fun h => hx (List.contains_iff_mem.2 h)
      · exact fun h => hn e he (List.mem_cons_of_mem _ h)

/-- Two keys that tell the same specifications apart keep the same ones. An
implementation may so compare a hash of the key before the key. -/
theorem firstOfKeys_congr {γ : Type} [BEq γ] [LawfulBEq γ] {key' : Specification → γ}
    (h : ∀ f g, key' f = key' g ↔ key f = key g) :
    ∀ (ss fs : List Specification), firstOfKeys key' (ss.map key') fs = firstOfKeys key (ss.map key) fs
  | _, [] => rfl
  | ss, f :: fs => by
    have hc : (ss.map key').contains (key' f) = (ss.map key).contains (key f) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map, List.mem_map]
      exact exists_congr fun g => and_congr_right fun _ => h g f
    simp only [firstOfKeys, hc]
    split
    · exact firstOfKeys_congr h ss fs
    · exact congrArg (f :: ·) (firstOfKeys_congr h (f :: ss) fs)

end

/-! ## One established feed -/

/-- `e` and `f` are one established feed: both canonical, they use the same
givens, and their forms are equivalent with each given paired with itself. -/
def Specification.SameFeed (e f : Specification) : Prop :=
  e.canonical = true ∧ f.canonical = true ∧ e.usedGiven = f.usedGiven ∧
    Form.EquivUnder ((e.usedGiven.map (·.name)).zip (e.usedGiven.map (·.name))) e.form f.form

/-- Two canonical feeds have one key exactly when they are one established
feed. -/
theorem Specification.feedKey_eq_iff {e f : Specification} (he : e.canonical = true) (hf : f.canonical = true) :
    e.feedKey = f.feedKey ↔ e.SameFeed f := by
  simp only [Specification.feedKey, Prod.mk.injEq, Specification.SameFeed, he, hf, true_and]
  constructor
  · rintro ⟨hu, hk⟩
    refine ⟨hu, ?_⟩
    have := (canonKey_iff he hf (.refl _) (.refl _) (congrArg (List.map (·.type)) hu)).1 hk
    rwa [← hu] at this
  · rintro ⟨hu, h⟩
    refine ⟨hu, (canonKey_iff he hf (.refl _) (.refl _) (congrArg (List.map (·.type)) hu)).2 ?_⟩
    rwa [← hu]

theorem Form.EquivUnder.congr {γ γ' : List (Name × Name)} {F G : Form} (h : ∀ p, p ∈ γ ↔ p ∈ γ') :
    Form.EquivUnder γ F G → Form.EquivUnder γ' F G
  | ⟨lam, h1, h2, hfr, heq⟩ => ⟨lam, h1, h2, fresh_congr h ▸ hfr,
      Form.equiv_congr F G (π := lam ++ γ) (π' := lam ++ γ') (fun p => by simp only [List.mem_append, h]) ▸ heq⟩

/-- **One established feed, the same correspondences.** A feed corresponds
to one established feed under every `γ` under which it corresponds to
another of its class. -/
theorem Specification.SameFeed.correspondences {e f' f : Specification} (hs : e.SameFeed f')
    {γ : List (Name × Name)} (hγ : γ ∈ f.correspondences f') : γ ∈ f.correspondences e := by
  obtain ⟨he, hf', hu, hq⟩ := hs
  unfold Specification.correspondences at hγ ⊢
  split at hγ
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hb, hk⟩ := List.mem_filter.1 hγ
    obtain ⟨o', hp', hty, rfl⟩ := bijections_zip hb
    have hl : (f.usedGiven.map (·.name)).length = (o'.map (·.name)).length := by
      simpa using congrArg List.length hty.symm
    have hsame : (e.form.canon (o'.map (·.name))).2 = (f'.form.canon (o'.map (·.name))).2 :=
      canonKey_complete e f' o' o' he hf' (hu ▸ hp') hp' rfl (hq.congr fun ⟨_, _⟩ => by
        rw [mem_zip_self, mem_zip_self, hu, (hp'.map (·.name)).mem_iff])
    simp only [hc.1, he, Bool.and_self, ↓reduceIte, List.mem_filter, hu]
    rw [List.map_snd_zip (Nat.le_of_eq hl.symm)] at hk ⊢
    exact ⟨hb, by rw [hsame]; exact hk⟩
  · simp at hγ

/-! ## The established set -/

/-- **The established set** (jinaga-spec#134): every established feed is a
canonical writing feed of the rule; every canonical writing feed is one
established feed (`Specification.SameFeed`); and no two established feeds are
one. A writing feed that is not canonical corresponds to no feed. -/
theorem Rule.established_spec (R : Rule) :
    (∀ e ∈ R.established, e ∈ R.writingFeeds ∧ e.canonical = true) ∧
      (∀ f ∈ R.writingFeeds, f.canonical = true → ∃ e ∈ R.established, e.SameFeed f) ∧
      R.established.Pairwise fun e e' => ¬e.SameFeed e' := by
  have hmem : ∀ e ∈ R.established, e ∈ R.writingFeeds ∧ e.canonical = true := fun e he =>
    List.mem_filter.1 (mem_of_mem_firstOfKeys he)
  refine ⟨hmem, fun f hf hc => ?_, ?_⟩
  · rcases firstOfKeys_complete (key := Specification.feedKey) (seen := []) (List.mem_filter.2 ⟨hf, hc⟩) with
      h | ⟨e, he, hk⟩
    · simp at h
    · exact ⟨e, he, (Specification.feedKey_eq_iff (hmem e he).2 hc).1 hk⟩
  · exact (firstOfKeys_distinct (key := Specification.feedKey)).2.imp_of_mem fun he he' hk hs =>
      hk ((Specification.feedKey_eq_iff (hmem _ he).2 (hmem _ he').2).2 hs)

/-! ## The counts check -/

theorem sameUnder_imp {α β : Type} {r s : α → β → Bool} {xs : List α} {ys : List β}
    (h : ∀ x ∈ xs, ∀ y ∈ ys, r x y = true → s x y = true) (hr : sameUnder r xs ys = true) :
    sameUnder s xs ys = true := by
  rw [sameUnder_eq_true] at hr ⊢
  exact ⟨fun x hx => let ⟨y, hy, e⟩ := hr.1 x hx; ⟨y, hy, h x hx y hy e⟩,
    fun y hy => let ⟨x, hx, e⟩ := hr.2 y hy; ⟨x, hx, h x hx y hy e⟩⟩

theorem Form.countsAgree_mk {e e' : Bool} {ns ts ns' ts' : List Label} {es es' : List Edge} {cs cs' : List Form} :
    (Form.mk e ns ts es cs).countsAgree (.mk e' ns' ts' es' cs') = true ↔
      (ns.map (·.type)).Perm (ns'.map (·.type)) ∧ sameUnder rolesRelated es es' = true ∧
        sameUnder Form.countsAgree cs cs' = true := by
  rw [Form.countsAgree]
  simp only [sameUnder, Bool.and_eq_true, List.isPerm_iff, List.all_eq_true, List.any_eq_true, List.mem_attach,
    true_and, Subtype.exists, Subtype.forall, and_assoc, exists_prop, true_implies]

/-- Two forms whose counts agree have as many facts. -/
theorem Form.countsAgree_length {F G : Form} (h : F.countsAgree G = true) : F.nodes.length = G.nodes.length := by
  obtain ⟨_, _, _, _, _⟩ := F
  obtain ⟨_, _, _, _, _⟩ := G
  simpa [Form.nodes] using (Form.countsAgree_mk.1 h).1.length_eq

/-- Forms equivalent under `π`, whose facts have the same types, have counts
that agree. -/
theorem Form.countsAgree_of_equiv : ∀ (F G : Form) {π : List (Name × Name)}, F.equiv π G = true →
    (F.nodes.map (·.type)).Perm (G.nodes.map (·.type)) → F.countsAgree G = true
  | .mk e ns ts es cs, .mk e' ns' ts' es' cs', π, h, hp => by
    obtain ⟨-, -, -, hes, hcs⟩ := Form.equiv_mk.1 h
    refine Form.countsAgree_mk.2 ⟨hp, sameUnder_imp (fun d _ d' _ hd => ?_) hes, sameUnder_imp (fun c hc c' _ hr => ?_) hcs⟩
    · simp only [edgeRelated, rolesRelated, Bool.or_eq_true, Bool.and_eq_true] at hd ⊢
      rcases hd with ⟨⟨⟨_, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨_, h1⟩, h2⟩, h3⟩
      · exact .inl ⟨h2, h3⟩
      · exact .inr ⟨h2, h3⟩
    · obtain ⟨lam, hl, hq⟩ := List.any_eq_true.1 hr
      obtain ⟨ys, hys, hty, -⟩ := bijections_zip hl
      exact Form.countsAgree_of_equiv c c' (Bool.and_eq_true _ _ ▸ hq).2 (hty ▸ hys.map _)
termination_by F => sizeOf F
decreasing_by have := List.sizeOf_lt_of_mem hc; simp; omega

/-- **The counts check never refuses an equivalence**: a feed corresponds
to another only when their counts agree. -/
theorem countsAgree_of_correspondence {f e : Specification} {γ : List (Name × Name)}
    (hγ : γ ∈ f.correspondences e) : f.countsAgree e = true := by
  obtain ⟨hf, he, hb, hq⟩ := mem_correspondences.1 hγ
  obtain ⟨lam, hl, -, heq⟩ := (correspondence_key hf he hb).2.1 ((correspondence_key hf he hb).1.2 hq)
  obtain ⟨ys, hys, hty, -⟩ := bijections_zip hb
  obtain ⟨ns, hns, hnty, -⟩ := bijections_zip hl
  simp only [Specification.countsAgree, Bool.and_eq_true, List.isPerm_iff]
  exact ⟨hty ▸ hys.map _, Form.countsAgree_of_equiv _ _ heq (hnty ▸ hns.map _)⟩

/-- **A feed larger than every established feed is refused by the counts
check**: no established feed is left to compute a correspondence to, so the
rule covers it for no reader. -/
theorem Rule.candidates_larger {R : Rule} {f : Specification}
    (h : ∀ e ∈ R.established, e.form.nodes.length < f.form.nodes.length) : R.candidates f = [] :=
  List.filter_eq_nil_iff.2 fun e he hc => by
    have := Form.countsAgree_length (Bool.and_eq_true _ _ ▸ hc).2
    exact Nat.lt_irrefl _ (this ▸ h e he)

/-! ## Admission -/

/-- **The correspondences a request finds**, to the established feeds the
counts check leaves, are exactly those to every writing feed of the rule. -/
theorem Rule.correspondences_candidates {R : Rule} {f : Specification} {γ : List (Name × Name)} :
    (∃ e ∈ R.candidates f, γ ∈ f.correspondences e) ↔ ∃ f' ∈ R.writingFeeds, γ ∈ f.correspondences f' := by
  constructor
  · rintro ⟨e, he, hγ⟩
    exact ⟨e, ((Rule.established_spec R).1 e (List.mem_filter.1 he).1).1, hγ⟩
  · rintro ⟨f', hf', hγ⟩
    obtain ⟨e, he, hs⟩ := (Rule.established_spec R).2.1 f' hf' (mem_correspondences.1 hγ).2.1
    have hγ' := hs.correspondences hγ
    exact ⟨e, List.mem_filter.2 ⟨he, countsAgree_of_correspondence hγ'⟩, hγ'⟩

/-- **The assignments a request tries** are exactly those of every
correspondence, every `γ`, of the feed to every writing feed of the rule. -/
theorem Rule.mem_assignments {R : Rule} {f : Proof} {a : Env} :
    a ∈ R.assignments f ↔
      ∃ f' ∈ R.writingFeeds, ∃ γ ∈ f.spec.correspondences f', a = assignment γ (f.spec.bindGivens f.givens) := by
  simp only [Rule.assignments, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨e, he, γ, hγ, rfl⟩
    obtain ⟨f', hf', hγ⟩ := Rule.correspondences_candidates.1 ⟨e, he, hγ⟩
    exact ⟨f', hf', γ, hγ, rfl⟩
  · rintro ⟨f', hf', γ, hγ, rfl⟩
    obtain ⟨e, he, hγ⟩ := Rule.correspondences_candidates.2 ⟨f', hf', hγ⟩
    exact ⟨e, he, γ, hγ, rfl⟩

/-- **Admission** (jinaga-spec#134): the rule covers the feed for `u` on `g`
exactly when some writing feed of the rule corresponds to it, under some
`γ`, and the rule names `u` under the assignment `γ` fixes. -/
theorem Rule.covers_iff {R : Rule} {u : Option User} {f : Proof} {g : Graph} :
    R.covers u f g = true ↔ ∃ f' ∈ R.writingFeeds, ∃ γ ∈ f.spec.correspondences f',
      R.names g u (assignment γ (f.spec.bindGivens f.givens)) = true := by
  simp only [Rule.covers, List.any_eq_true, Rule.mem_assignments]
  constructor
  · rintro ⟨_, ⟨f', hf', γ, hγ, rfl⟩, hn⟩; exact ⟨f', hf', γ, hγ, hn⟩
  · rintro ⟨f', hf', γ, hγ, hn⟩; exact ⟨_, ⟨f', hf', γ, hγ, rfl⟩, hn⟩

/-- **Admission, by isomorphism**: the rule covers the feed for `u` on `g`
exactly when some writing feed of the rule and the feed are canonical, and
equivalent (`Form.EquivUnder`) under some bijection `γ` of their used givens
that keeps types, under whose assignment the rule names `u`. -/
theorem Rule.covers_iff_equiv {R : Rule} {u : Option User} {f : Proof} {g : Graph} :
    R.covers u f g = true ↔ ∃ f' ∈ R.writingFeeds, f.spec.canonical = true ∧ f'.canonical = true ∧
      ∃ γ ∈ bijections f.spec.usedGiven f'.usedGiven, Form.EquivUnder γ f.spec.form f'.form ∧
        R.names g u (assignment γ (f.spec.bindGivens f.givens)) = true := by
  simp only [Rule.covers_iff, mem_correspondences]
  constructor
  · rintro ⟨f', hf', γ, ⟨h1, h2, hb, hq⟩, hn⟩; exact ⟨f', hf', h1, h2, γ, hb, hq, hn⟩
  · rintro ⟨f', hf', h1, h2, γ, hb, hq, hn⟩; exact ⟨f', hf', γ, ⟨h1, h2, hb, hq⟩, hn⟩

/-- The shape test: some writing feed of the rule is one with `f`. -/
theorem Rule.shares_iff {R : Rule} {f : Specification} :
    R.shares f = true ↔ ∃ f' ∈ R.writingFeeds, f.equivalent f' = true := by
  simp only [Rule.shares, List.any_eq_true, Specification.equivalent, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨e, he, γ, hγ⟩
    obtain ⟨f', hf', hγ⟩ := Rule.correspondences_candidates.1 ⟨e, he, hγ⟩
    exact ⟨f', hf', γ, hγ⟩
  · rintro ⟨f', hf', γ, hγ⟩
    obtain ⟨e, he, hγ⟩ := Rule.correspondences_candidates.2 ⟨f', hf', hγ⟩
    exact ⟨e, he, γ, hγ⟩

/-- **The distribution check over the established feeds**
(`Policy.distributes`, the fact read and the feed endpoint): the proof has a
feed, and each feed corresponds, under some `γ`, to a writing feed of some
rule that names `u` under the assignment `γ` fixes. Different feeds may be
covered by different rules. -/
theorem Policy.distributes_iff {P : Policy} {u : Option User} {p : Proof} {g : Graph} :
    P.distributes u p g = true ↔ p.feeds ≠ [] ∧ ∀ f ∈ p.feeds, ∃ R ∈ P.rules, ∃ f' ∈ R.writingFeeds,
      ∃ γ ∈ f.spec.correspondences f', R.names g u (assignment γ (f.spec.bindGivens f.givens)) = true := by
  simp only [Policy.distributes, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    List.any_eq_true, Rule.covers_iff]

end JinagaSpec
