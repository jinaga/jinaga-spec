import JinagaSpec.Proofs.CanonComplete

/-!
# What the canonical key decides (jinaga-spec#114)

The canonical key (`Form.canon`'s `.2`) decides equivalence, and
`Specification.correspondences` finds every correspondence and no other.

* **The key decides a condition** (`Form.key_iff`): two forms well formed
  inside labels `O` and `O'` of one length, each named once, have one
  canonical key exactly when some bijection of their nodes, new to the
  labels, relates them under the pairing of `O` and `O'` by place, as the
  exhaustive search `Form.equivSearch` asks (`canon_sound` one way,
  `canon_complete` the other).
* **`Form.equiv` is the exhaustive search** (`Form.equiv_eq_search`):
  `Form.equiv` compares the conditions' sets of canonical keys, where the
  search tries every bijection of their nodes; for well-formed forms the two
  agree. Every theorem about the search (`Form.equivSearch_sat`) is so one
  about `Form.equiv`.
* **One key, one form, both ways** (`canonKey_sound`, `canonKey_complete`,
  `canonKey_iff`): for canonical specifications inside orders of their used
  givens, equal keys exactly when the forms are equivalent under the pairing
  of the givens by place.
* **The correspondences are exactly the equivalences** (`mem_correspondences`):
  `γ` is a correspondence of `s` to `t` exactly when both are canonical, `γ` is
  a bijection of their used givens that keeps types, and some bijection of the
  nodes relates the forms under `γ`. So the canonical pairing finds what the
  exhaustive search does (`correspondences_eq_search`), which `check-feeds`
  checked before this was proved.
* **Corresponding solutions** (`correspondences_sound`), moved here from
  `Proofs/Canonical.lean` since it reaches `Form.equiv` through the search.
-/
namespace JinagaSpec

variable {g : Graph}

/-! ## The key decides a form -/

theorem Form.wf_congr {F : Form} {N N' : List Name} (h : ∀ x, x ∈ N ↔ x ∈ N') (hF : F.Wf N) : F.Wf N' :=
  ⟨hF.1, fun l hl hn => hF.2.1 l hl ((h _).2 hn), Form.closed_congr F (fun x => by simp only [List.mem_append, h]) hF.2.2⟩

/-- **One key, one form**, for a form: the pairing of the canonical orders
by place is a bijection of the nodes under which the search relates them. -/
theorem Form.key_sound {F G : Form} {O O' : List Name} (hF : F.Wf O) (hG : G.Wf O') (hlen : O.length = O'.length)
    (hk : (F.canon O).2 = (G.canon O').2) :
    ∃ lam ∈ bijections F.nodes G.nodes, fresh lam (O.zip O') = true ∧ F.equivSearch (lam ++ O.zip O') G = true := by
  obtain ⟨-, hf, hq⟩ := aligned_of_equiv hF hG hk (canon_sound _ _ _ _ hF hG hlen hk)
  exact ⟨_, aligned_mem_bijections hF.1 hG.1 hk, hf, hq⟩

/-- **One form, one key**, for a form: a bijection of the nodes, new to the
labels around them, under which the search relates two forms, gives them one
key. -/
theorem Form.key_complete {F G : Form} {O O' : List Name} {lam : List (Name × Name)} (hnd : O.Nodup) (hnd' : O'.Nodup)
    (hlen : O.length = O'.length) (hF : F.Wf O) (hG : G.Wf O') (h1 : (lam.map (·.1)).Perm (F.nodes.map (·.name)))
    (hfr : fresh lam (O.zip O') = true) (heq : F.equivSearch (lam ++ O.zip O') G = true) :
    (F.canon O).2 = (G.canon O').2 := by
  obtain ⟨hzip, hαinj⟩ := zip_graph hnd hnd' hlen
  obtain ⟨hout, hinj, hgraph⟩ := extendBy_spec (E := F.nodes.map (·.name) ++ O) hαinj
    (fresh_congr hzip ▸ hfr) fun x => by rw [List.mem_append, h1.mem_iff]
  have hmap : O.map (extendBy lam (alignWith O' O)) = O' := by
    rw [List.map_congr_left hout, map_alignWith hnd hlen]
  have := canon_complete _ _ _ _ ⟨hF, by rw [hmap]; exact hG, hinj, by
    rw [Form.equivSearch_congr _ _ (π' := lam ++ O.zip O') fun p => by simp only [hgraph, List.mem_append, hzip]]
    exact heq⟩
  rwa [hmap] at this

/-- **The key decides a form**: one key exactly when the search relates the
forms under some bijection of their nodes. -/
theorem Form.key_iff {F G : Form} {O O' : List Name} (hnd : O.Nodup) (hnd' : O'.Nodup) (hlen : O.length = O'.length)
    (hF : F.Wf O) (hG : G.Wf O') : (F.canon O).2 = (G.canon O').2 ↔
      ∃ lam ∈ bijections F.nodes G.nodes, fresh lam (O.zip O') = true ∧ F.equivSearch (lam ++ O.zip O') G = true :=
  ⟨Form.key_sound hF hG hlen, fun ⟨_, hb, hfr, heq⟩ =>
    Form.key_complete hnd hnd' hlen hF hG ((mem_bijections hb).1 ▸ .refl _) hfr heq⟩

/-- **`Form.equiv` is the exhaustive search** under a correspondence that
pairs labels once on each side, around conditions well formed inside what it
relates: each condition's key in place of the search for a bijection of its
nodes. -/
theorem Form.equiv_eq_search {F G : Form} {π : List (Name × Name)} (hnd : (π.map (·.1)).Nodup)
    (hnd' : (π.map (·.2)).Nodup) (hF : ∀ c ∈ F.conds, c.Wf (π.map (·.1))) (hG : ∀ c ∈ G.conds, c.Wf (π.map (·.2))) :
    F.equiv π G = F.equivSearch π G := by
  obtain ⟨e, ns, ts, es, cs⟩ := F
  obtain ⟨e', ns', ts', es', cs'⟩ := G
  have hπ : (π.map (·.1)).zip (π.map (·.2)) = π := by
    rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
  rw [Bool.eq_iff_iff, Form.equiv_mk, Form.equivSearch_mk, sameUnder_congr (xs := cs) (ys := cs') (r' := fun c c' =>
    (bijections c.nodes c'.nodes).any fun lam => fresh lam π && c.equivSearch (lam ++ π) c') fun c hc c' hc' => by
      rw [Bool.eq_iff_iff, beq_iff_eq, Form.key_iff hnd hnd' (by simp) (hF c hc) (hG c' hc'), hπ]
      simp [List.any_eq_true]]

/-- `Form.equiv_eq_search` for two well-formed forms inside the labels `O`
and `O'` paired by place, under a bijection of their nodes. -/
theorem Form.equiv_eq_search_of_wf {F G : Form} {O O' : List Name} {lam : List (Name × Name)} (hF : F.Wf O)
    (hG : G.Wf O') (hnd : O.Nodup) (hnd' : O'.Nodup) (hlen : O.length = O'.length)
    (h1 : (lam.map (·.1)).Perm (F.nodes.map (·.name))) (h2 : (lam.map (·.2)).Perm (G.nodes.map (·.name))) :
    F.equiv (lam ++ O.zip O') G = F.equivSearch (lam ++ O.zip O') G := by
  obtain ⟨e, ns, ts, es, cs⟩ := F
  obtain ⟨e', ns', ts', es', cs'⟩ := G
  have hm1 : (lam ++ O.zip O').map (·.1) = lam.map (·.1) ++ O := by simp [List.map_fst_zip, hlen]
  have hm2 : (lam ++ O.zip O').map (·.2) = lam.map (·.2) ++ O' := by simp [List.map_snd_zip, hlen]
  refine Form.equiv_eq_search ?_ ?_ (fun c hc => ?_) (fun c hc => ?_)
  · rw [hm1, List.nodup_append]
    exact ⟨h1.nodup_iff.2 hF.1, hnd, fun a ha b hb hab => by
      subst hab; obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (h1.mem_iff.1 ha); exact hF.2.1 l hl hb⟩
  · rw [hm2, List.nodup_append]
    exact ⟨h2.nodup_iff.2 hG.1, hnd', fun a ha b hb hab => by
      subst hab; obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (h2.mem_iff.1 ha); exact hG.2.1 l hl hb⟩
  · obtain ⟨hn, hnew, hcl⟩ := (Form.closed_mk.1 hF.2.2).2.2 c hc
    exact Form.wf_congr (fun x => by rw [hm1, List.mem_append, List.mem_append, h1.mem_iff]) ⟨hn, hnew, hcl⟩
  · obtain ⟨hn, hnew, hcl⟩ := (Form.closed_mk.1 hG.2.2).2.2 c hc
    exact Form.wf_congr (fun x => by rw [hm2, List.mem_append, List.mem_append, h2.mem_iff]) ⟨hn, hnew, hcl⟩

/-- A bijection of labels that keeps types pairs the first list, in order,
with a reordering of the second of the same types. -/
theorem bijections_zip : ∀ {xs ys : List Label} {lam : List (Name × Name)}, lam ∈ bijections xs ys →
    ∃ ys' : List Label, ys'.Perm ys ∧ ys'.map (·.type) = xs.map (·.type) ∧ lam = (xs.map (·.name)).zip (ys'.map (·.name))
  | [], [], lam, h => by simp [bijections] at h; exact ⟨[], .nil, rfl, h⟩
  | [], _ :: _, _, h => by simp [bijections] at h
  | x :: xs, ys, lam, h => by
    simp only [bijections, List.mem_flatMap, List.mem_map, List.mem_eraseDups, List.mem_filter, beq_iff_eq] at h
    obtain ⟨y, ⟨hy, ht⟩, lam', hlam', rfl⟩ := h
    obtain ⟨ys', hp, hty, rfl⟩ := bijections_zip hlam'
    exact ⟨y :: ys', (hp.cons y).trans (List.perm_cons_erase hy).symm, by simp [ht, hty], rfl⟩

/-- `Form.equiv_eq_search` for two canonical specifications' forms, under a
bijection of their used givens and one of their nodes. -/
theorem Specification.equiv_eq_search {s t : Specification} {γ lam : List (Name × Name)} (hs : s.canonical = true)
    (ht : t.canonical = true) (hγ : γ ∈ bijections s.usedGiven t.usedGiven)
    (h1 : (lam.map (·.1)).Perm (s.form.nodes.map (·.name))) (h2 : (lam.map (·.2)).Perm (t.form.nodes.map (·.name))) :
    s.form.equiv (lam ++ γ) t.form = s.form.equivSearch (lam ++ γ) t.form := by
  obtain ⟨o', hp', hty, rfl⟩ := bijections_zip hγ
  have hlen : (s.usedGiven.map (·.name)).length = (o'.map (·.name)).length := by simpa using (congrArg List.length hty).symm
  exact Form.equiv_eq_search_of_wf (Specification.form_wf hs (.refl _)) (Specification.form_wf ht (hp'.map _))
    (canonical_spec hs).1 ((hp'.map _).nodup_iff.2 (canonical_spec ht).1) hlen h1 h2

/-! ## One key, one form, both ways -/

/-- What `CanonKeySound` and `CanonKeyComplete` take of their hypotheses: the
forms well formed inside the orders, each order named once, of one length. -/
theorem canonKey_setup {s t : Specification} {o o' : List Label} (hs : s.canonical = true) (ht : t.canonical = true)
    (hp : o.Perm s.usedGiven) (hp' : o'.Perm t.usedGiven) (hty : o.map (·.type) = o'.map (·.type)) :
    s.form.Wf (o.map (·.name)) ∧ t.form.Wf (o'.map (·.name)) ∧ (o.map (·.name)).Nodup ∧ (o'.map (·.name)).Nodup ∧
      (o.map (·.name)).length = (o'.map (·.name)).length :=
  ⟨Specification.form_wf hs (hp.map _), Specification.form_wf ht (hp'.map _),
    (hp.map _).nodup_iff.2 (canonical_spec hs).1, (hp'.map _).nodup_iff.2 (canonical_spec ht).1,
    by simpa using congrArg List.length hty⟩

/-- **One key, one form** (`CanonKeySound`). -/
theorem canonKey_sound : CanonKeySound := by
  intro s t o o' hs ht hp hp' hty hk
  obtain ⟨hF, hG, hnd, hnd', hlen⟩ := canonKey_setup hs ht hp hp' hty
  obtain ⟨hperm, hf, hq⟩ := aligned_of_equiv hF hG hk (canon_sound _ _ _ _ hF hG hlen hk)
  simp only [alignedEquiv, Bool.and_eq_true, List.isPerm_iff]
  refine ⟨⟨hperm, hf⟩, ?_⟩
  rwa [Form.equiv_eq_search_of_wf hF hG hnd hnd' hlen (by simp [List.map_map, Function.comp_def]) hperm]

/-- **One form, one key** (`CanonKeyComplete`). -/
theorem canonKey_complete : CanonKeyComplete := by
  intro s t o o' hs ht hp hp' hty ⟨lam, h1, h2, hfr, heq⟩
  obtain ⟨hF, hG, hnd, hnd', hlen⟩ := canonKey_setup hs ht hp hp' hty
  rw [Form.equiv_eq_search_of_wf hF hG hnd hnd' hlen h1 h2] at heq
  exact Form.key_complete hnd hnd' hlen hF hG h1 hfr heq

/-- **The key decides equivalence**: two canonical specifications inside
orders of their used givens of the same types have one key exactly when
their forms are equivalent under the pairing of the givens by place. -/
theorem canonKey_iff {s t : Specification} {o o' : List Label} (hs : s.canonical = true) (ht : t.canonical = true)
    (hp : o.Perm s.usedGiven) (hp' : o'.Perm t.usedGiven) (hty : o.map (·.type) = o'.map (·.type)) :
    (s.form.canon (o.map (·.name))).2 = (t.form.canon (o'.map (·.name))).2 ↔
      Form.EquivUnder ((o.map (·.name)).zip (o'.map (·.name))) s.form t.form := by
  refine ⟨fun hk => ?_, canonKey_complete s t o o' hs ht hp hp' hty⟩
  have := canonKey_sound s t o o' hs ht hp hp' hty hk
  simp only [alignedEquiv, Bool.and_eq_true, List.isPerm_iff] at this
  exact ⟨_, by simp [List.map_map, Function.comp_def], this.1.1, this.1.2, this.2⟩

/-! ## The correspondences are exactly the equivalences -/

/-- **The correspondences are exactly the equivalences**: `γ` is a
correspondence of `s` to `t` exactly when both are canonical, `γ` is a
bijection of their used givens that keeps types, and the forms are one under
`γ` and some bijection of their nodes. The canonical pairing misses none. -/
theorem mem_correspondences {s t : Specification} {γ : List (Name × Name)} :
    γ ∈ s.correspondences t ↔ s.canonical = true ∧ t.canonical = true ∧ γ ∈ bijections s.usedGiven t.usedGiven ∧
      Form.EquivUnder γ s.form t.form := by
  simp only [Specification.correspondences]
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    simp only [hc.1, hc.2, List.mem_filter, Bool.and_eq_true, List.isPerm_iff, true_and]
    refine and_congr_right fun hγ => ⟨fun ⟨⟨hp, hf⟩, hq⟩ => ⟨_, by simp [List.map_map, Function.comp_def], hp, hf, hq⟩,
      fun hE => ?_⟩
    obtain ⟨o', hp', hty, rfl⟩ := bijections_zip hγ
    obtain ⟨-, -, -, -, hlen⟩ := canonKey_setup hc.1 hc.2 (.refl _) hp' hty.symm
    have := canonKey_sound s t _ o' hc.1 hc.2 (.refl _) hp' hty.symm
      ((canonKey_iff hc.1 hc.2 (.refl _) hp' hty.symm).2 hE)
    simp only [alignedEquiv, Bool.and_eq_true, List.isPerm_iff] at this
    rwa [List.map_fst_zip (Nat.le_of_eq hlen), List.map_snd_zip (Nat.le_of_eq hlen.symm)]
  · rename_i hc
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨h1, h2, -⟩
    simp [h1, h2] at hc

/-- The correspondences as the exhaustive search finds them: each bijection
of the used givens under which some bijection of the nodes makes the forms
equivalent (`Form.equivSearch`). What `Specification.correspondences` found
before canonical labelling (jinaga-spec#114). -/
def Specification.correspondencesSearch (s t : Specification) : List (List (Name × Name)) :=
  if s.canonical && t.canonical then
    (bijections s.usedGiven t.usedGiven).filter fun γ =>
      (bijections s.form.nodes t.form.nodes).any fun lam => fresh lam γ && s.form.equivSearch (lam ++ γ) t.form
  else []

/-- **The canonical pairing finds what the exhaustive search does**, in the
same order. -/
theorem correspondences_eq_search (s t : Specification) : s.correspondences t = s.correspondencesSearch t := by
  rw [Specification.correspondences, Specification.correspondencesSearch]
  by_cases hc : (s.canonical && t.canonical) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true] at hc
    refine List.filter_congr fun γ hγ => ?_
    have hm := (mem_correspondences (s := s) (t := t) (γ := γ))
    simp only [Specification.correspondences, hc.1, hc.2, Bool.and_self, ↓reduceIte, List.mem_filter] at hm
    rw [Bool.eq_iff_iff, List.any_eq_true]
    refine (and_iff_right hγ).symm.trans (hm.trans ?_)
    simp only [hγ, true_and]
    obtain ⟨o', hp', hty, rfl⟩ := bijections_zip hγ
    obtain ⟨hF, hG, hnd, hnd', hlen⟩ := canonKey_setup hc.1 hc.2 (.refl _) hp' hty.symm
    rw [← canonKey_iff hc.1 hc.2 (.refl _) hp' hty.symm, Form.key_iff hnd hnd' hlen hF hG]
    simp only [Bool.and_eq_true]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-! ## Corresponding solutions -/

/-- **Corresponding solutions.** If `γ` is a correspondence of `s` to `t`,
every solution of `s`'s matches from `env` has a solution of `t`'s matches
from the facts `γ` gives `t`'s givens, which binds every fact `s` binds to an
unknown to an unknown of its own; and the solution of `s` is one on every
graph on which that solution of `t` is one. So whatever keeps `t`'s solutions
from one graph to another keeps `s`'s. -/
theorem correspondences_sound {s t : Specification} {γ : List (Name × Name)} (hγ : γ ∈ s.correspondences t)
    {env σ : Env} (hσ : σ ∈ evalMatches g env s.matchList) :
    ∃ σ' ∈ evalMatches g (assignment γ env) t.matchList,
      (∀ x ∈ names s.matchList, ∃ y ∈ names t.matchList, σ x = σ' y) ∧
      ∀ g' : Graph, σ' ∈ evalMatches g' (assignment γ env) t.matchList → σ ∈ evalMatches g' env s.matchList := by
  obtain ⟨hcs, hct, hγb, lam, h1, h2, hfr, heq⟩ := mem_correspondences.1 hγ
  have hc : s.canonical = true ∧ t.canonical = true := ⟨hcs, hct⟩
  rw [Specification.equiv_eq_search hcs hct hγb h1 h2] at heq
  have hγnd : (γ.map (·.2)).Nodup := by
    obtain ⟨-, h⟩ := mem_bijections hγb
    exact h.nodup_iff.mpr (canonical_spec hc.2).1
  obtain ⟨hnd1, hnd2, hfr⟩ := fresh_iff.mp hfr
  obtain ⟨-, hds, hss⟩ := canonical_spec hc.1
  obtain ⟨-, hdt, hst⟩ := canonical_spec hc.2
  have hs := (level_ok s.matchList true id s.usedGiven env env hds hss (fun z hz => hz) fun _ _ => rfl).1 σ hσ
  generalize hτs : (fun z => if z ∈ (levelForm true id s.usedGiven s.matchList).nodes.map (·.name) then σ z else env z) = τs at hs
  obtain ⟨τt, hτt, hp⟩ := extend (σ := env) (σ' := assignment γ env) (τ := τs) hnd2 hfr (assignment_pair hγnd env)
    (fun z hz => by rw [← hτs]; simp only [Specification.form] at h1; have hz : _ ∉ _ := fun h => hz (h1.mem_iff.2 h); simp [hz])
  have hsat := (Form.equivSearch_sat _ _ _ τs τt heq hp).mp hs.1
  have hlt := level_ok (g := g) t.matchList true id t.usedGiven (assignment γ env) (assignment γ env) hdt hst
    (fun z hz => hz) fun _ _ => rfl
  have ht := hlt.2 τt hsat fun z hz => hτt z fun h => hz (h2.mem_iff.mp h)
  -- `τt` binds each node as the solution read from it does, so that solution's form on any graph is `τt`'s.
  have hτ : (fun z => if z ∈ (levelForm true id t.usedGiven t.matchList).nodes.map (·.name) then
      (fun z => if z ∈ names t.matchList then τt (levelRep id t.usedGiven t.matchList z) else assignment γ env z) z
      else assignment γ env z) = τt := funext fun r => by
    split
    · rename_i hr
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      obtain ⟨m, hm, -, rfl⟩ := mem_levelFacts.mp (by rw [levelForm] at hl; exact hl)
      have hrn := levelNodes_names (by rw [levelForm] at hr; exact hr)
      have hmn : m.unknown.name ∈ names t.matchList := List.mem_map_of_mem hm
      have := (hlt.1 _ ht).2 m.unknown.name (List.mem_append_right _ hmn)
      simp only [hmn, hr, hrn, ite_true] at this ⊢
      exact this.symm
    · exact (hτt r fun h => ‹¬_› (h2.mem_iff.mp h)).symm
  refine ⟨_, ht, fun x hx => ?_, fun g' ht' => ?_⟩
  rotate_left
  · have hsat' := ((level_ok (g := g') t.matchList true id t.usedGiven (assignment γ env) (assignment γ env) hdt hst
      (fun z hz => hz) fun _ _ => rfl).1 _ ht').1
    rw [hτ] at hsat'
    have := (level_ok (g := g') s.matchList true id s.usedGiven env env hds hss (fun z hz => hz) fun _ _ => rfl).2 τs
      ((Form.equivSearch_sat _ _ _ τs τt heq hp).mpr hsat') fun z hz => by rw [← hτs]; simp [hz]
    rwa [show (fun z => if z ∈ names s.matchList then τs (levelRep id s.usedGiven s.matchList z) else env z) = σ from
      funext fun z => by
        split
        · exact (hs.2 z (List.mem_append_right _ ‹_›)).symm
        · exact (evalMatches_frame hσ z ‹_›).symm] at this
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
  rw [hs.2 _ (List.mem_append_right _ hx)]
  have hl := levelFacts_mem (rep := id) (outer := s.usedGiven) hm
  obtain ⟨-, hns, hts, -, -⟩ := Form.equivSearch_mk.mp (by simp only [Specification.form] at heq; rw [levelForm, levelForm] at heq; exact heq)
  have hrel : ∀ l' ∈ levelFacts id t.usedGiven t.matchList true ++ levelFacts id t.usedGiven t.matchList false,
      (levelRep id s.usedGiven s.matchList m.unknown.name, l'.name) ∈ lam ++ γ →
      ∃ y ∈ names t.matchList, τs (levelRep id s.usedGiven s.matchList m.unknown.name) =
        (fun z => if z ∈ names t.matchList then τt (levelRep id t.usedGiven t.matchList z) else assignment γ env z) y := by
    intro l' hl' hr
    have : ∃ b, l' ∈ levelFacts id t.usedGiven t.matchList b := by
      rcases List.mem_append.mp hl' with h | h
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    obtain ⟨b, hb⟩ := this
    obtain ⟨m', hm', -, rfl⟩ := mem_levelFacts.mp hb
    have hmn : m'.unknown.name ∈ names t.matchList := List.mem_map_of_mem hm'
    exact ⟨m'.unknown.name, hmn, by simp [hmn, hp _ hr]⟩
  simp only [sameUnder, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, labelRelated, related,
    List.contains_iff_mem] at hns hts
  cases hb : isLocalIn s.matchList (levelTarget s.usedGiven s.matchList m.unknown.name) <;> rw [hb] at hl
  · obtain ⟨l', hl', hr, -⟩ := hts.1 _ hl
    exact hrel l' (List.mem_append_right _ hl') hr
  · obtain ⟨l', hl', hr, -⟩ := hns.1 _ hl
    exact hrel l' (List.mem_append_left _ hl') hr
end JinagaSpec
