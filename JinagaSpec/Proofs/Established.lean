import JinagaSpec.Content
import JinagaSpec.Proofs.Collapse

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
  refine and_congr_right fun hu => ?_
  rw [canonKey_iff he hf (.refl _) (.refl _) (congrArg (List.map (·.type)) hu), ← hu]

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

/-- **The established set of a list of feeds**: each is a canonical feed of
the list; each canonical feed of the list is one of them
(`Specification.SameFeed`); and no two are one. -/
theorem establish_spec (fs : List Specification) :
    (∀ e ∈ establish fs, e ∈ fs ∧ e.canonical = true) ∧
      (∀ f ∈ fs, f.canonical = true → ∃ e ∈ establish fs, e.SameFeed f) ∧
      (establish fs).Pairwise fun e e' => ¬e.SameFeed e' := by
  have hmem : ∀ e ∈ establish fs, e ∈ fs ∧ e.canonical = true := fun e he =>
    List.mem_filter.1 (mem_of_mem_firstOfKeys he)
  refine ⟨hmem, fun f hf hc => ?_, ?_⟩
  · rcases firstOfKeys_complete (key := Specification.feedKey) (seen := []) (List.mem_filter.2 ⟨hf, hc⟩) with
      h | ⟨e, he, hk⟩
    · simp at h
    · exact ⟨e, he, (Specification.feedKey_eq_iff (hmem e he).2 hc).1 hk⟩
  · exact (firstOfKeys_distinct (key := Specification.feedKey)).2.imp_of_mem fun he he' hk hs =>
      hk ((Specification.feedKey_eq_iff (hmem _ he).2 (hmem _ he').2).2 hs)

/-- **The established set** (jinaga-spec#134): every established feed is a
canonical writing feed of the rule; every canonical writing feed is one
established feed (`Specification.SameFeed`); and no two established feeds are
one. A writing feed that is not canonical corresponds to no feed. -/
theorem Rule.established_spec (R : Rule) :
    (∀ e ∈ R.established, e ∈ R.writingFeeds ∧ e.canonical = true) ∧
      (∀ f ∈ R.writingFeeds, f.canonical = true → ∃ e ∈ R.established, e.SameFeed f) ∧
      R.established.Pairwise fun e e' => ¬e.SameFeed e' :=
  establish_spec R.writingFeeds

/-! ## The counts check -/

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

/-! ## The request -/

/-- A canonical specification's form is well formed inside its used givens,
which are named once. -/
theorem Specification.form_setup {f : Specification} (hf : f.canonical = true) :
    f.form.Wf (f.usedGiven.map (·.name)) ∧ (f.usedGiven.map (·.name)).Nodup :=
  ⟨Specification.form_wf hf (.refl _), (canonical_spec hf).1⟩

/-- **The request means what the feed means**: on every graph, the same
solutions. -/
theorem Specification.request_sat {g : Graph} {f : Specification} (hf : f.canonical = true) (σ : Env) :
    f.request.Sat g σ ↔ f.form.Sat g σ :=
  Form.collapse_sat (Specification.form_setup hf).1 (Specification.form_setup hf).2 σ

/-- **Labelling the request finds the feed's correspondences**, all and
only. -/
theorem requestCorrespondences_eq (f e : Specification) : f.requestCorrespondences e = f.correspondences e := by
  unfold Specification.requestCorrespondences Specification.correspondences
  split
  · rename_i hc
    obtain ⟨hF, hU⟩ := Specification.form_setup (Bool.and_eq_true _ _ ▸ hc).1
    refine List.filter_congr fun γ hb => ?_
    rw [(mem_bijections hb).1, Specification.request, Form.collapse_key hF hU hU fun _ => .rfl]
  · rfl

/-- What a correspondence `γ` of `f` to `e` says of the request: it and `e`'s
form are well formed inside `γ`'s two sides, each named once, of one length,
and have one key inside them. -/
theorem request_of_correspondence {f e : Specification} {γ : List (Name × Name)} (hγ : γ ∈ f.correspondences e) :
    f.request.Wf (γ.map (·.1)) ∧ e.form.Wf (γ.map (·.2)) ∧ (γ.map (·.1)).Nodup ∧ (γ.map (·.2)).Nodup ∧
      (γ.map (·.1)).length = (γ.map (·.2)).length ∧ (f.request.canon (γ.map (·.1))).2 = (e.form.canon (γ.map (·.2))).2 ∧
      γ.map (·.1) = f.usedGiven.map (·.name) := by
  rw [← requestCorrespondences_eq] at hγ
  unfold Specification.requestCorrespondences at hγ
  split at hγ
  · rename_i hc
    obtain ⟨hf, he⟩ := Bool.and_eq_true _ _ ▸ hc
    obtain ⟨hb, hk⟩ := List.mem_filter.1 hγ
    obtain ⟨h1, h2⟩ := mem_bijections hb
    obtain ⟨hF, hU⟩ := Specification.form_setup hf
    rw [h1] at hk ⊢
    exact ⟨Form.collapse_wf _ hF, Specification.form_wf he h2, hU, h2.nodup_iff.2 (canonical_spec he).1,
      by rw [← h1]; simp, beq_iff_eq.1 hk, rfl⟩
  · simp at hγ

/-- **The size check never refuses a correspondence**: the request is no
larger than any feed it corresponds to. -/
theorem size_of_correspondence {f e : Specification} {γ : List (Name × Name)} (hγ : γ ∈ f.correspondences e) :
    f.request.size ≤ e.form.size := by
  obtain ⟨-, hG, -, hV, hl, hk, h1⟩ := request_of_correspondence hγ
  have hf := (mem_correspondences.1 hγ).1
  obtain ⟨hF, hU⟩ := Specification.form_setup hf
  rw [h1] at hk hl
  exact Form.collapse_size _ _ hF hU (fun _ => .rfl) hG hU hV hl hk

/-- **The histogram check never refuses a correspondence.** -/
theorem histogramsAgree_of_correspondence {f e : Specification} {γ : List (Name × Name)} (hγ : γ ∈ f.correspondences e) :
    f.histogramsAgree e = true := by
  obtain ⟨hF, hG, hU, hV, hl, hk, -⟩ := request_of_correspondence hγ
  exact List.any_eq_true.2 ⟨γ, (mem_correspondences.1 hγ).2.2.1, beq_iff_eq.2 (Form.histogram_of_key hU hV hl hF hG hk)⟩

/-- **No pre-check refuses a correspondence**: an established feed the
requested feed corresponds to is a candidate. -/
theorem mem_candidatesIn {es : List Specification} {f e : Specification} {γ : List (Name × Name)} (he : e ∈ es)
    (hγ : γ ∈ f.correspondences e) : e ∈ candidatesIn es f :=
  List.mem_filter.2 ⟨he, by
    simp only [countsAgree_of_correspondence hγ, size_of_correspondence hγ, histogramsAgree_of_correspondence hγ,
      decide_true, Bool.and_self]⟩

theorem Rule.mem_candidates {R : Rule} {f e : Specification} {γ : List (Name × Name)} (he : e ∈ R.established)
    (hγ : γ ∈ f.correspondences e) : e ∈ R.candidates f :=
  mem_candidatesIn he hγ

/-- **A feed larger than every established feed is refused by the counts
check**: no established feed is left to compute a correspondence to, so the
rule covers it for no reader. -/
theorem Rule.candidates_larger {R : Rule} {f : Specification}
    (h : ∀ e ∈ R.established, e.form.nodes.length < f.form.nodes.length) : R.candidates f = [] :=
  List.filter_eq_nil_iff.2 fun e he hc => by
    simp only [Bool.and_eq_true] at hc
    exact Nat.lt_irrefl _ (Form.countsAgree_length (Bool.and_eq_true _ _ ▸ hc.1.1).2 ▸ h e he)

/-! ## What a request costs -/

theorem sum_le_length_mul {α : Type} {g : α → Nat} {c : Nat} : ∀ {l : List α}, (∀ x ∈ l, g x ≤ c) →
    (l.map g).sum ≤ l.length * c
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    have := sum_le_length_mul (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- There are at most `|ys|^|xs|` bijections of `xs` onto `ys`. -/
theorem bijections_length : ∀ (xs ys : List Label), (bijections xs ys).length ≤ ys.length ^ xs.length
  | [], [] => by simp [bijections]
  | [], _ :: _ => by simp [bijections]
  | x :: xs, ys => by
    rw [bijections, List.length_flatMap, List.length_cons, Nat.pow_succ, Nat.mul_comm]
    refine Nat.le_trans (sum_le_length_mul (c := ys.length ^ xs.length) fun y _ => ?_)
      (Nat.mul_le_mul_right _ (((eraseDups_sublist _).trans List.filter_sublist).length_le))
    rw [List.length_map]
    exact Nat.le_trans (bijections_length xs _) (Nat.pow_le_pow_left List.length_erase_le _)

/-- **What a request costs is bounded by the policy** (jinaga-spec#134): the
feeds a request is labelled against, its candidates, are some of the rule's
established feeds, and each one passed the counts check, is no smaller than
the request, has as many facts and used givens, and is tried with at most
`k^k` bijections of the givens for its `k` used givens. What is labelled is
so bounded by the policy. Building the request's form comes before these
checks; collapsing it, only after some established feed passes the counts
check (`docs/findings.md`, "Established feeds: the request, collapsed
and bounded", residual cost). -/
theorem Rule.request_cost (R : Rule) (f : Specification) :
    (R.candidates f).Sublist R.established ∧
    ∀ e ∈ R.candidates f, e ∈ R.established ∧ f.countsAgree e = true ∧ f.request.size ≤ e.form.size ∧
      f.request.nodes.length = e.form.nodes.length ∧ f.usedGiven.length = e.usedGiven.length ∧
      (bijections f.usedGiven e.usedGiven).length ≤ e.usedGiven.length ^ e.usedGiven.length := by
  refine ⟨List.filter_sublist, fun e he => ?_⟩
  obtain ⟨he, hc⟩ := List.mem_filter.1 he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hc, hs⟩, -⟩ := hc
  obtain ⟨hg, hf⟩ := Bool.and_eq_true _ _ ▸ hc
  have hl : f.usedGiven.length = e.usedGiven.length := by simpa using (List.isPerm_iff.1 hg).length_eq
  refine ⟨he, hc, hs, ?_, hl, by have := bijections_length f.usedGiven e.usedGiven; rwa [hl] at this⟩
  rw [Specification.request, Form.collapse_nodes]; exact Form.countsAgree_length hf

/-! ## Admission -/

/-- **The correspondences a request finds**, to the established feeds of
`fs` the pre-checks leave, are exactly those to every feed of `fs`. -/
theorem correspondences_candidatesIn {fs : List Specification} {f : Specification} {γ : List (Name × Name)} :
    (∃ e ∈ candidatesIn (establish fs) f, γ ∈ f.correspondences e) ↔ ∃ f' ∈ fs, γ ∈ f.correspondences f' := by
  constructor
  · rintro ⟨e, he, hγ⟩
    exact ⟨e, ((establish_spec fs).1 e (List.mem_filter.1 he).1).1, hγ⟩
  · rintro ⟨f', hf', hγ⟩
    obtain ⟨e, he, hs⟩ := (establish_spec fs).2.1 f' hf' (mem_correspondences.1 hγ).2.1
    have hγ' := hs.correspondences hγ
    exact ⟨e, mem_candidatesIn he hγ', hγ'⟩

/-- `correspondences_candidatesIn` for a rule: those to every writing feed. -/
theorem Rule.correspondences_candidates {R : Rule} {f : Specification} {γ : List (Name × Name)} :
    (∃ e ∈ R.candidates f, γ ∈ f.correspondences e) ↔ ∃ f' ∈ R.writingFeeds, γ ∈ f.correspondences f' :=
  correspondences_candidatesIn

/-- **The assignments a request tries** are exactly those of every
correspondence, every `γ`, of the feed to every writing feed of the rule. -/
theorem Rule.mem_assignments {R : Rule} {f : Proof} {a : Env} :
    a ∈ R.assignments f ↔
      ∃ f' ∈ R.writingFeeds, ∃ γ ∈ f.spec.correspondences f', a = assignment γ (f.spec.bindGivens f.givens) := by
  simp only [Rule.assignments, requestCorrespondences_eq, List.mem_flatMap, List.mem_map]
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

/-- The shape test over the established feeds of `fs`: some feed of `fs` is
one with `f`. -/
theorem sharesIn_establish_iff {fs : List Specification} {f : Specification} :
    sharesIn (establish fs) f = true ↔ ∃ f' ∈ fs, f.equivalent f' = true := by
  simp only [sharesIn, List.any_eq_true, Specification.equivalent, requestCorrespondences_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨e, he, γ, hγ⟩
    obtain ⟨f', hf', hγ⟩ := correspondences_candidatesIn.1 ⟨e, he, hγ⟩
    exact ⟨f', hf', γ, hγ⟩
  · rintro ⟨f', hf', γ, hγ⟩
    obtain ⟨e, he, hγ⟩ := correspondences_candidatesIn.2 ⟨f', hf', hγ⟩
    exact ⟨e, he, γ, hγ⟩

/-- The shape test: some writing feed of the rule is one with `f`. -/
theorem Rule.shares_iff {R : Rule} {f : Specification} :
    R.shares f = true ↔ ∃ f' ∈ R.writingFeeds, f.equivalent f' = true :=
  sharesIn_establish_iff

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
