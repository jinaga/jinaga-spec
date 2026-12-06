import JinagaSpec.Proofs.CanonComplete

/-!
# What the canonical key decides (jinaga-spec#114)

The canonical key (`Form.canon`'s `.2`) decides equivalence
(`Form.equiv`, `CanonKey.lean`), so `Specification.correspondences`,
which compares only keys, finds every correspondence and no other.

* **The key decides a form** (`Form.key_iff`): two forms well formed inside
  labels `O` and `O'` of one length, each named once, have one canonical key
  exactly when some bijection of their nodes, new to the labels, makes them
  one form under it and the pairing of `O` and `O'` by place (`canon_sound`
  one way, `canon_complete` the other).
* **One key, one form, both ways** (`canonKey_sound`, `canonKey_complete`,
  `canonKey_iff`): the same, for canonical specifications inside orders of
  their used givens.
* **The correspondences are exactly the equivalences**
  (`mem_correspondences`): `γ` is a correspondence of `s` to `t` exactly when
  both are canonical, `γ` is a bijection of their used givens that keeps
  types, and the forms are equivalent under `γ`. So comparing keys finds what
  trying every bijection of the nodes with `Form.equiv` does, in the same
  order (`correspondences_eq_search`), and `mem_correspondences_search` says
  so in `Form.equiv`'s terms.
* **Corresponding solutions** (`correspondences_sound`).
-/
namespace JinagaSpec

variable {g : Graph}

/-! ## The key decides a form -/

/-- **One key, one form**, for a form: the pairing of the canonical orders
by place is a bijection of the nodes under which `Form.equiv` relates them. -/
theorem Form.key_sound {F G : Form} {O O' : List Name} (hF : F.Wf O) (hG : G.Wf O') (hlen : O.length = O'.length)
    (hk : (F.canon O).2 = (G.canon O').2) :
    ∃ lam ∈ bijections F.nodes G.nodes, fresh lam (O.zip O') = true ∧ F.equiv (lam ++ O.zip O') G = true := by
  obtain ⟨-, hf, hq⟩ := aligned_of_equiv hF hG hk (canon_sound _ _ _ _ _ _ hF hG hlen hk)
  exact ⟨_, aligned_mem_bijections hF.1 hG.1 hk, hf, hq⟩

/-- A bijection of the nodes, new to the labels around them, under which
`Form.equiv` relates two forms is a renaming of the first onto the second
(`Form.Corr`) that sends `O` to `O'` and each node as the bijection does. -/
theorem Form.corr_of_equiv {F G : Form} {O O' : List Name} {lam : List (Name × Name)}
    (hnd : O.Nodup) (hnd' : O'.Nodup) (hlen : O.length = O'.length) (hF : F.Wf O) (hG : G.Wf O')
    (h1 : (lam.map (·.1)).Perm (F.nodes.map (·.name))) (hfr : fresh lam (O.zip O') = true)
    (heq : F.equiv (lam ++ O.zip O') G = true) :
    ∃ ρ, Form.Corr O ρ F G ∧ O.map ρ = O' ∧ ∀ q ∈ lam, ρ q.1 = q.2 := by
  have hzip := zip_eq_graph hnd hlen
  obtain ⟨hout, hinj, hgraph⟩ := extendBy_spec (E := F.nodes.map (·.name) ++ O)
    (fun _ ha _ hb => alignWith_injOn hnd hnd' hlen ha hb)
    (fresh_congr hzip ▸ hfr) fun x => by rw [List.mem_append, h1.mem_iff]
  have hmap : O.map (extendBy lam (alignWith O' O)) = O' := by
    rw [List.map_congr_left hout, map_alignWith hnd hlen]
  refine ⟨_, ⟨hF, by rw [hmap]; exact hG, hinj, by
    rw [Form.equiv_congr _ _ (π' := lam ++ O.zip O') fun p => by simp only [hgraph, List.mem_append, hzip]]
    exact heq⟩, hmap, fun q hq => extendBy_of_mem (fresh_iff.1 hfr).1 hq⟩

/-- **One form, one key**, for a form: a bijection of the nodes, new to the
labels around them, that keeps the nodes' colours and under which
`Form.equiv` relates two forms, gives them one key. -/
theorem Form.key_complete {F G : Form} {O O' : List Name} {lam : List (Name × Name)} {col col' : Name → List Nat}
    (hnd : O.Nodup) (hnd' : O'.Nodup) (hlen : O.length = O'.length) (hF : F.Wf O) (hG : G.Wf O')
    (h1 : (lam.map (·.1)).Perm (F.nodes.map (·.name))) (hfr : fresh lam (O.zip O') = true)
    (heq : F.equiv (lam ++ O.zip O') G = true) (hcol : ∀ q ∈ lam, col' q.2 = col q.1) :
    (F.canon O col).2 = (G.canon O' col').2 := by
  obtain ⟨ρ, hc, hmap, hρ⟩ := Form.corr_of_equiv hnd hnd' hlen hF hG h1 hfr heq
  have := canon_complete _ _ _ _ col col' hc fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (h1.mem_iff.2 hx)
    rw [hρ q hq, hcol q hq]
  rwa [hmap] at this

/-- **The key decides a form**: one key exactly when `Form.equiv` relates the
forms under some bijection of their nodes. -/
theorem Form.key_iff {F G : Form} {O O' : List Name} (hnd : O.Nodup) (hnd' : O'.Nodup) (hlen : O.length = O'.length)
    (hF : F.Wf O) (hG : G.Wf O') : (F.canon O).2 = (G.canon O').2 ↔
      ∃ lam ∈ bijections F.nodes G.nodes, fresh lam (O.zip O') = true ∧ F.equiv (lam ++ O.zip O') G = true :=
  ⟨Form.key_sound hF hG hlen, fun ⟨_, hb, hfr, heq⟩ =>
    Form.key_complete hnd hnd' hlen hF hG ((mem_bijections hb).1 ▸ .refl _) hfr heq fun _ _ => rfl⟩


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
  obtain ⟨hF, hG, -, -, hlen⟩ := canonKey_setup hs ht hp hp' hty
  obtain ⟨lam, hb, hfr, heq⟩ := Form.key_sound hF hG hlen hk
  exact ⟨lam, ((mem_bijections hb).1 ▸ .refl _), (mem_bijections hb).2, hfr, heq⟩

/-- **One form, one key** (`CanonKeyComplete`). -/
theorem canonKey_complete : CanonKeyComplete := by
  intro s t o o' hs ht hp hp' hty ⟨lam, h1, _, hfr, heq⟩
  obtain ⟨hF, hG, hnd, hnd', hlen⟩ := canonKey_setup hs ht hp hp' hty
  exact Form.key_complete hnd hnd' hlen hF hG h1 hfr heq fun _ _ => rfl

/-- **The key decides equivalence**: two canonical specifications inside
orders of their used givens of the same types have one key exactly when
their forms are equivalent under the pairing of the givens by place. -/
theorem canonKey_iff {s t : Specification} {o o' : List Label} (hs : s.canonical = true) (ht : t.canonical = true)
    (hp : o.Perm s.usedGiven) (hp' : o'.Perm t.usedGiven) (hty : o.map (·.type) = o'.map (·.type)) :
    (s.form.canon (o.map (·.name))).2 = (t.form.canon (o'.map (·.name))).2 ↔
      Form.EquivUnder ((o.map (·.name)).zip (o'.map (·.name))) s.form t.form :=
  ⟨canonKey_sound s t o o' hs ht hp hp' hty, canonKey_complete s t o o' hs ht hp hp' hty⟩

/-! ## The correspondences are exactly the equivalences -/

/-- The test `Specification.correspondences` applies to a bijection `γ` of
two canonical specifications' used givens: one key exactly when the forms
are equivalent under `γ`, and exactly when some bijection of their nodes
in `bijections` relates them under `γ` (`Form.equiv`). -/
theorem correspondence_key {s t : Specification} {γ : List (Name × Name)} (hs : s.canonical = true)
    (ht : t.canonical = true) (hγ : γ ∈ bijections s.usedGiven t.usedGiven) :
    ((s.form.canon (γ.map (·.1))).2 = (t.form.canon (γ.map (·.2))).2 ↔ Form.EquivUnder γ s.form t.form) ∧
      ((s.form.canon (γ.map (·.1))).2 = (t.form.canon (γ.map (·.2))).2 ↔
        ∃ lam ∈ bijections s.form.nodes t.form.nodes, fresh lam γ = true ∧ s.form.equiv (lam ++ γ) t.form = true) := by
  obtain ⟨o', hp', hty, rfl⟩ := bijections_zip hγ
  obtain ⟨hF, hG, hnd, hnd', hlen⟩ := canonKey_setup hs ht (.refl _) hp' hty.symm
  rw [List.map_fst_zip (Nat.le_of_eq hlen), List.map_snd_zip (Nat.le_of_eq hlen.symm)]
  exact ⟨canonKey_iff hs ht (.refl _) hp' hty.symm, Form.key_iff hnd hnd' hlen hF hG⟩

/-- **The correspondences are exactly the equivalences**: `γ` is a
correspondence of `s` to `t` exactly when both are canonical, `γ` is a
bijection of their used givens that keeps types, and the forms are one under
`γ` and some bijection of their nodes. Comparing keys misses none. -/
theorem mem_correspondences {s t : Specification} {γ : List (Name × Name)} :
    γ ∈ s.correspondences t ↔ s.canonical = true ∧ t.canonical = true ∧ γ ∈ bijections s.usedGiven t.usedGiven ∧
      Form.EquivUnder γ s.form t.form := by
  rw [Specification.correspondences]
  by_cases hc : (s.canonical && t.canonical) = true
  · simp only [Bool.and_eq_true] at hc
    simp only [hc.1, hc.2, Bool.and_self, ↓reduceIte, List.mem_filter, beq_iff_eq, true_and]
    exact and_congr_right fun hγ => (correspondence_key hc.1 hc.2 hγ).1
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨h1, h2, -⟩
    simp [h1, h2] at hc

/-- The correspondences as trying every bijection of the nodes finds them: each bijection
of the used givens under which some bijection of the nodes makes the forms
equivalent (`Form.equiv`). What `Specification.correspondences` found
before canonical labelling (jinaga-spec#114). -/
def Specification.correspondencesSearch (s t : Specification) : List (List (Name × Name)) :=
  if s.canonical && t.canonical then
    (bijections s.usedGiven t.usedGiven).filter fun γ =>
      (bijections s.form.nodes t.form.nodes).any fun lam => fresh lam γ && s.form.equiv (lam ++ γ) t.form
  else []

/-- **Comparing keys finds what trying every bijection of the nodes does**,
in the same order. -/
theorem correspondences_eq_search (s t : Specification) : s.correspondences t = s.correspondencesSearch t := by
  rw [Specification.correspondences, Specification.correspondencesSearch]
  by_cases hc : (s.canonical && t.canonical) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true] at hc
    refine List.filter_congr fun γ hγ => ?_
    rw [Bool.eq_iff_iff, beq_iff_eq, (correspondence_key hc.1 hc.2 hγ).2, List.any_eq_true]
    simp only [Bool.and_eq_true]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- `mem_correspondences` in `Form.equiv`'s terms: some bijection of the
nodes, in `bijections` and new to `γ`, under which the forms are one. -/
theorem mem_correspondences_search {s t : Specification} {γ : List (Name × Name)} :
    γ ∈ s.correspondences t ↔ s.canonical = true ∧ t.canonical = true ∧ γ ∈ bijections s.usedGiven t.usedGiven ∧
      ∃ lam ∈ bijections s.form.nodes t.form.nodes, fresh lam γ = true ∧ s.form.equiv (lam ++ γ) t.form = true := by
  rw [correspondences_eq_search, Specification.correspondencesSearch]
  by_cases hc : (s.canonical && t.canonical) = true
  · simp only [Bool.and_eq_true] at hc
    simp [hc.1, hc.2]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨h1, h2, -⟩
    simp [h1, h2] at hc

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
  have hγnd : (γ.map (·.2)).Nodup := by
    obtain ⟨-, h⟩ := mem_bijections hγb
    exact h.nodup_iff.mpr (canonical_spec hct).1
  obtain ⟨hnd1, hnd2, hfr⟩ := fresh_iff.mp hfr
  obtain ⟨-, hds, hss⟩ := canonical_spec hcs
  obtain ⟨-, hdt, hst⟩ := canonical_spec hct
  have hs := (level_ok s.matchList true id s.usedGiven env env hds hss (fun z hz => hz) fun _ _ => rfl).1 σ hσ
  generalize hτs : (fun z => if z ∈ (levelForm true id s.usedGiven s.matchList).nodes.map (·.name) then σ z else env z) = τs at hs
  obtain ⟨τt, hτt, hp⟩ := extend (σ := env) (σ' := assignment γ env) (τ := τs) hnd2 hfr (assignment_pair hγnd env)
    (fun z hz => by rw [← hτs]; simp only [Specification.form] at h1; have hz : _ ∉ _ := fun h => hz (h1.mem_iff.2 h); simp [hz])
  have hsat := (Form.equiv_sat _ _ _ τs τt heq hp).mp hs.1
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
      ((Form.equiv_sat _ _ _ τs τt heq hp).mpr hsat') fun z hz => by rw [← hτs]; simp [hz]
    rwa [show (fun z => if z ∈ names s.matchList then τs (levelRep id s.usedGiven s.matchList z) else env z) = σ from
      funext fun z => by
        split
        · exact (hs.2 z (List.mem_append_right _ ‹_›)).symm
        · exact (evalMatches_frame hσ z ‹_›).symm] at this
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
  rw [hs.2 _ (List.mem_append_right _ hx)]
  have hl := levelFacts_mem (rep := id) (outer := s.usedGiven) hm
  obtain ⟨-, hns, hts, -, -⟩ := Form.equiv_mk.mp (by simp only [Specification.form] at heq; rw [levelForm, levelForm] at heq; exact heq)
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
  simp only [sameUnder_eq_true, labelRelated, related, Bool.and_eq_true, List.contains_iff_mem] at hns hts
  cases hb : isLocalIn s.matchList (levelTarget s.usedGiven s.matchList m.unknown.name) <;> rw [hb] at hl
  · obtain ⟨l', hl', hr, -⟩ := hts.1 _ hl
    exact hrel l' (List.mem_append_right _ hl') hr
  · obtain ⟨l', hl', hr, -⟩ := hns.1 _ hl
    exact hrel l' (List.mem_append_left _ hl') hr
end JinagaSpec
