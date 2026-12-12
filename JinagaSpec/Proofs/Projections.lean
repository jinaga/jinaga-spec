import JinagaSpec.Proofs.Serve
import JinagaSpec.Proofs.ContentHold
import JinagaSpec.Proofs.PlaceGivens
import JinagaSpec.Proofs.FeedFormTracks

/-!
# Projection independence (jinaga-spec#88, T5)

Fact, field and hash projections only decide what the application sees. So
changing them, in the proof or in a rule's share specification, changes no
decision: `Specification.erase` drops them at every depth and keeps the child
specifications, and two specifications that differ only in them have the same
erasure.

* `feeds_erase`: a specification's feeds are its erasure's. So whether a rule
  covers a feed and the fact read's distribution check
  (`distributes_erase`, for a read whose descendants are well formed, `hwf`,
  under a policy whose rules are all cuttable, `hR`, as `Proof.bound` and a
  loaded policy give), and the feed endpoint's answer (`feed_erase`), do
  not depend on them.
* `admits_erase`, `admits_rules_erase`: neither does the content decision,
  which reads each descendant only through its givens and matches
  (`Specification.key`, `descendants_erase`).
* `reactive_erase`, `reactive_rules_erase`: nor whether a read is held.
* `read_erase`: two bound proofs whose specifications have the same erasure,
  run with the same givens, get the same answer from the content read.

What T5 does not cover:

* A rule's user query projects the user, so its projection is not one of
  these: changing it changes who is named.
* `Proof.bound` (RR-1) reads the projection, as every endpoint that takes a
  specification does: a projection that names a label out of scope is a 400.
  `read_erase` assumes both proofs bound, and `feed_erase` that both feeds
  are bound or neither is.
* The fact read (`FactRead.lean`) keeps `Specification.projectsOutputs`, a
  structural test on the projection that decides what the read may return
  (jinaga-spec#88 keeps it as the sufficient test for T3). Its decision
  depends on the proof's projection by design: projecting a given is refused
  where projecting an unknown is not. So T5 holds of the fact read's
  distribution check (`Policy.distributes`), not of its whole decision.
-/
namespace JinagaSpec

theorem children_eraseList : ∀ cs : List Component,
    (Projection.composite (Component.eraseList cs)).children =
      (Projection.composite cs).children.map fun c => (c.1, c.2.erase)
  | [] => rfl
  | .specification n ms p :: cs => by
    simp only [Component.eraseList, Projection.children, List.filterMap_cons, List.map_cons]
    have := children_eraseList cs; simp only [Projection.children] at this; rw [this]
  | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
    simp only [Component.eraseList, Projection.children, List.filterMap_cons]
    have := children_eraseList cs; simp only [Projection.children] at this; rw [this]

theorem Projection.children_erase (p : Projection) : p.erase.children = p.children.map fun c => (c.1, c.2.erase) := by
  cases p with
  | fact => rfl
  | composite cs => rw [Projection.erase]; exact children_eraseList cs

theorem Projection.paths_erase : ∀ p : Projection, p.erase.paths.map (·.1) = p.paths.map (·.1)
  | p => by
    rw [Projection.paths, Projection.paths]
    simp only [List.map_cons, List.map_flatMap, List.map_map]
    congr 1
    let G : List Match × Projection → List (List Match) := fun c => c.2.paths.map fun x => c.1 ++ x.1
    refine (flatMap_attach_val G).trans (Eq.trans ?_ (flatMap_attach_val G).symm)
    rw [Projection.children_erase, List.flatMap_map]
    refine flatMap_congr fun c hc => ?_
    have := Projection.paths_erase c.2
    simp only [G]
    have h := congrArg (List.map (c.1 ++ ·)) this
    simpa only [List.map_map, Function.comp_def] using h
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

mutual
  theorem renameProjection_erase (ρ : Name → Name) (d : List Name) : ∀ (t : List Name) (p : Projection),
      renameProjection ρ d t p.erase = ((renameProjection ρ d t p).1, (renameProjection ρ d t p).2.erase)
    | t, .fact l => by simp [Projection.erase, renameProjection, renameComponents]
    | t, .composite cs => by
      simp only [Projection.erase, renameProjection, renameComponents_erase ρ d t cs]
  theorem renameComponents_erase (ρ : Name → Name) (d : List Name) : ∀ (t : List Name) (cs : List Component),
      renameComponents ρ d t (Component.eraseList cs) =
        ((renameComponents ρ d t cs).1, Component.eraseList (renameComponents ρ d t cs).2)
    | t, [] => by simp [Component.eraseList, renameComponents]
    | t, .specification n ms p :: cs => by
      simp only [Component.eraseList, renameComponents, renameComponent, renameProjection_erase, renameComponents_erase]
    | t, .fact .. :: cs | t, .field .. :: cs | t, .hash .. :: cs => by
      simp only [Component.eraseList, renameComponents, renameComponent, renameComponents_erase]
end

theorem Projection.projectionFeeds_erase (dep : Cutting) :
    ∀ (p : Projection) (P : List Match), projectionFeeds dep p.erase P = projectionFeeds dep p P
  | p, P => by
    rw [projectionFeeds, projectionFeeds]
    congr 1
    let G : List Match × Projection → List (List Match) := fun c => levelFeeds dep (projectionFeeds dep c.2) P P [] c.1
    refine (flatMap_attach_val (fun c : List Match × Projection => levelFeeds dep (projectionFeeds dep c.2) P P [] c.1)).trans
      (Eq.trans ?_ (flatMap_attach_val G).symm)
    rw [Projection.children_erase, List.flatMap_map]
    refine flatMap_congr fun c hc => ?_
    exact congrArg (levelFeeds dep · P P [] c.1) (funext (Projection.projectionFeeds_erase dep c.2))
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

theorem Specification.descendants_erase (s : Specification) :
    s.erase.descendants.map (fun d => (d.given, d.matchList)) = s.descendants.map fun d => (d.given, d.matchList) := by
  have h := congrArg (List.map fun m => (s.given, s.matchList ++ m)) s.projection.paths_erase
  simpa only [Specification.descendants, Specification.erase, List.map_map, Function.comp_def] using h

theorem Specification.labelsOf_erase (s : Specification) : s.erase.labelsOf = s.labelsOf := by
  have h := congrArg (List.flatMap fun x : List Label × List Match => declaredMatches x.2) s.descendants_erase
  simp only [List.flatMap_map] at h
  simp only [Specification.labelsOf, h]
  rfl

theorem withDistinctLabels_erase (s : Specification) : withDistinctLabels s.erase = (withDistinctLabels s).erase := by
  simp only [withDistinctLabels, Specification.labelsOf_erase]
  simp only [Specification.erase, renameProjection_erase]

mutual
  theorem collapseProjection_erase (L : List Label) :
      ∀ p : Projection, collapseProjection L p.erase = (collapseProjection L p).erase
    | .fact _ => rfl
    | .composite cs => by simp only [Projection.erase, collapseProjection, collapseComponents_erase L cs]
  theorem collapseComponents_erase (L : List Label) :
      ∀ cs : List Component, collapseComponents L (Component.eraseList cs) = Component.eraseList (collapseComponents L cs)
    | [] => rfl
    | .specification n ms p :: cs => by
      simp only [Component.eraseList, collapseComponents, collapseProjection_erase, collapseComponents_erase L cs]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
      simp only [Component.eraseList, collapseComponents, collapseComponents_erase L cs]
end

theorem Specification.collapse_erase (s : Specification) : s.erase.collapse = s.collapse.erase := by
  simp only [Specification.collapse, Specification.erase, collapseProjection_erase]

theorem Specification.collapsed_erase (s : Specification) : s.erase.collapsed = s.collapsed.erase := by
  rw [Specification.collapsed, Specification.collapsed, withDistinctLabels_erase, Specification.collapse_erase]

/-- Feeds, any cut, ignore fact, field and hash projections. -/
theorem buildFeedsBy_erase (dep : Cutting) (s : Specification) : buildFeedsBy dep s.erase = buildFeedsBy dep s := by
  have h := funext (Projection.projectionFeeds_erase dep s.projection)
  simp only [buildFeedsBy, Specification.erase, h]; rfl

theorem Specification.grantCtx_erase (s : Specification) : s.erase.grantCtx = s.grantCtx := rfl

theorem Specification.feeds_erase (s : Specification) : s.erase.feeds = s.feeds := by
  simp only [Specification.feeds, withDistinctLabels_erase, buildFeedsBy_erase, Specification.grantCtx_erase]

theorem grantPairs_erase (s : Specification) : grantPairs s.erase = grantPairs s := by
  have hg := funext (Projection.projectionFeeds_erase (.grant s.grantCtx) s.projection)
  have hd := funext (Projection.projectionFeeds_erase .dependent s.projection)
  have e : s.erase.grantCtx = s.grantCtx := rfl
  unfold grantPairs; rw [e]; simp only [Specification.erase, hg, hd]

theorem Specification.servedFeeds_erase (s : Specification) : s.erase.servedFeeds = s.servedFeeds := by
  simp only [Specification.servedFeeds, withDistinctLabels_erase, grantPairs_erase]


/-! ## The content decision reads a descendant through its givens and matches -/

/-- What the content decision reads of a descendant: its givens and matches. -/
def Specification.key (d : Specification) : List Label × List Match := (d.given, d.matchList)

/-- Lists that agree under `k` agree under functions that agree wherever `k`
does. -/
theorem map_key {α κ β : Type} {k : α → κ} {F G : α → β} (hF : ∀ a b, k a = k b → F a = G b) :
    ∀ {L1 L2 : List α}, L1.map k = L2.map k → L1.map F = L2.map G
  | [], [], _ => rfl
  | a :: L1, b :: L2, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨hF a b h.1, map_key hF h.2⟩

theorem Specification.descendants_key (s : Specification) :
    s.erase.descendants.map Specification.key = s.descendants.map Specification.key :=
  s.descendants_erase

/-- The correspondences of two specifications read only their keys. -/
theorem correspondences_key {s s' t t' : Specification} (hs : s.key = s'.key) (ht : t.key = t'.key) :
    s.correspondences t = s'.correspondences t' := by
  obtain ⟨_, _, _⟩ := s; obtain ⟨_, _, _⟩ := s'; obtain ⟨_, _, _⟩ := t; obtain ⟨_, _, _⟩ := t'
  simp only [Specification.key, Prod.mk.injEq] at hs ht
  obtain ⟨rfl, rfl⟩ := hs; obtain ⟨rfl, rfl⟩ := ht
  rfl

theorem keyProof_key {d d' : Specification} (h : d.key = d'.key) (a : Env) : d.keyProof a = d'.keyProof a := by
  obtain ⟨_, _, _⟩ := d; obtain ⟨_, _, _⟩ := d'
  simp only [Specification.key, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- The ways a rule matches a proof, each read through its rule descendant's
key, depend on the two specifications only through their descendants' keys. -/
theorem contentMatches_key {R R' : Rule} {p p' : Proof} (hg : p.givens = p'.givens)
    (hp : p.spec.descendants.map Specification.key = p'.spec.descendants.map Specification.key)
    (hR : R.share.descendants.map Specification.key = R'.share.descendants.map Specification.key) :
    (R.contentMatches p).map (fun x => (x.1.key, x.2)) = (R'.contentMatches p').map (fun x => (x.1.key, x.2)) := by
  simp only [Rule.contentMatches, List.map_flatMap, List.map_map, ← hg]
  simp only [List.flatMap_def]
  refine congrArg List.flatten (map_key (fun d d' hd => ?_) hp)
  refine congrArg List.flatten (map_key (fun e e' he => ?_) hR)
  simp only [correspondences_key hd he, Function.comp_def, he]
  obtain ⟨_, _, _⟩ := d; obtain ⟨_, _, _⟩ := d'
  simp only [Specification.key, Prod.mk.injEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  rfl


/-- A descendant with the key `k`, projecting nothing. -/
def Specification.ofKey (k : List Label × List Match) : Specification :=
  { given := k.1, matchList := k.2, projection := .composite [] }

theorem any_contentMatches_key {R R' : Rule} {p p' : Proof}
    (h : (R.contentMatches p).map (fun x => (x.1.key, x.2)) = (R'.contentMatches p').map (fun x => (x.1.key, x.2)))
    (F : (List Label × List Match) × Env → Bool) :
    (R.contentMatches p).any (fun x => F (x.1.key, x.2)) = (R'.contentMatches p').any (fun x => F (x.1.key, x.2)) := by
  simpa [List.any_map, Function.comp_def] using congrArg (List.any · F) h

/-- Two rules with the same givens and user query, and descendants of the same
keys, decide the same for proofs whose descendants have the same keys. -/
theorem decisions_key {R R' : Rule} (hu : R.user = R'.user) (hgv : R.share.given = R'.share.given)
    {p p' : Proof} (hg : p.givens = p'.givens)
    (hp : p.spec.descendants.map Specification.key = p'.spec.descendants.map Specification.key)
    (hR : R.share.descendants.map Specification.key = R'.share.descendants.map Specification.key) :
    R.returns g u key p = R'.returns g u key p' ∧
      ((R.contentMatches p).any fun x => R.names g u x.2) = ((R'.contentMatches p').any fun x => R'.names g u x.2) ∧
      (R.contentMatches p).isEmpty = (R'.contentMatches p').isEmpty := by
  have h := contentMatches_key hg hp hR
  have hn : R.names = R'.names := by funext g u a; simp only [Rule.names, Rule.userProof, hu, hgv]
  have hk : ∀ x : Specification × Env, x.1.keyProof x.2 = (Specification.ofKey x.1.key).keyProof x.2 :=
    fun x => keyProof_key rfl x.2
  refine ⟨?_, ?_, ?_⟩
  · simp only [Rule.returns, hk, ← hn]
    exact any_contentMatches_key h fun x =>
      R.names g u x.2 && ((Specification.ofKey x.1).isKeyRunnable && ((Specification.ofKey x.1).keyProof x.2).any _)
  · rw [← hn]; exact any_contentMatches_key h fun x => R.names g u x.2
  · simpa using congrArg List.isEmpty h

/-- The rule with its share specification's fact, field and hash projections
dropped. Its user query is kept: it projects the user. -/
def Rule.erase (R : Rule) : Rule := { R with share := R.share.erase }

theorem Projection.labels_erase : ∀ p : Projection, p.erase.labels = []
  | .fact _ => rfl
  | .composite cs => by
    rw [Projection.erase]
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      cases c <;> simp_all [Component.eraseList, Projection.labels, Component.labels]

theorem Projection.labels_erase_paths : ∀ (p : Projection), ∀ y ∈ p.erase.paths, y.2.labels = []
  | p, y, hy => by
    rcases mem_paths.1 hy with rfl | ⟨c, hc, z, hz, rfl⟩
    · exact Projection.labels_erase p
    · rw [Projection.children_erase] at hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
      exact Projection.labels_erase_paths c0.2 z hz
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc0

/-- Each descendant of `s` with its projections erased is one of `s`'s, its
given and matches unchanged and its projection naming no label. -/
theorem Specification.descendants_erase_shape (s : Specification) :
    ∀ d ∈ s.erase.descendants, ∃ d0 ∈ s.descendants, d.given = d0.given ∧ d.matchList = d0.matchList ∧
      d.projection.labels = [] := fun d hd => by
  obtain ⟨d0, hd0, e⟩ := List.mem_map.1 (s.descendants_erase ▸ List.mem_map_of_mem (f := fun d : Specification => (d.given, d.matchList)) hd)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd
  exact ⟨d0, hd0, (Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm, Projection.labels_erase_paths _ y hy⟩

/-- Erasing projections keeps every descendant well formed. -/
theorem Specification.wellFormed_erase {s : Specification} (hs : ∀ d ∈ s.descendants, WellFormed d) :
    ∀ d ∈ s.erase.descendants, WellFormed d := fun d hd' => by
  obtain ⟨d0, hd0, hg, hm, hl⟩ := s.descendants_erase_shape d hd'
  have w := hs d0 hd0
  exact ⟨hg ▸ w.givensOrdinary, hg ▸ hm ▸ w.inScope, hg ▸ hm ▸ w.wellNamed, fun x hx => by simp [hl] at hx⟩

/-- Erasing projections keeps every descendant well formed, as the check reads it. -/
theorem isWellFormedDeep_erase {s : Specification} (h : isWellFormedDeep s = true) : isWellFormedDeep s.erase = true :=
  (isWellFormedDeep_iff _).2 (Specification.wellFormed_erase ((isWellFormedDeep_iff _).1 h))

/-- Erasing projections keeps the matches of every descendant. -/
theorem isRootedDeep_erase (s : Specification) : isRootedDeep s.erase = isRootedDeep s := by
  have h := congrArg (List.map Prod.snd) s.descendants_erase
  have e : ∀ l : List Specification, (l.all fun x => isRootedMatches x.matchList) = (l.map (·.matchList)).all isRootedMatches :=
    fun l => by simp [List.all_map, Function.comp_def]
  simp only [List.map_map, Function.comp_def] at h
  simp only [isRootedDeep, e, h]

/-! ## Placement and erasure -/

mutual
  theorem placeProjection_erase : ∀ p : Projection, placeProjection p.erase = (placeProjection p).erase
    | .fact _ => rfl
    | .composite cs => by simp only [Projection.erase, placeProjection, placeComponents_erase cs]
  theorem placeComponents_erase :
      ∀ cs : List Component, placeComponents (Component.eraseList cs) = Component.eraseList (placeComponents cs)
    | [] => rfl
    | .specification n ms p :: cs => by
      simp only [Component.eraseList, placeComponents, placeProjection_erase p, placeComponents_erase cs]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
      simp only [Component.eraseList, placeComponents, placeComponents_erase cs]
end

theorem Specification.place_erase (s : Specification) : s.erase.place = s.place.erase := by
  simp only [Specification.place, Specification.erase, placeProjection_erase]

/-- The first `k` labels free of `used` read only which labels `used` holds. -/
theorem freshLabels_congr {u u' : List Name} (h : ∀ x, x ∈ u ↔ x ∈ u') (k : Nat) : freshLabels u k = freshLabels u' k := by
  have ext : ∀ (v : List Name) (j : Nat), ((givenCandidates (v.length + k + j)).filter (!v.contains ·)).take k =
      freshLabels v k := fun v j => by
    have hc : givenCandidates (v.length + k + j) =
        givenCandidates (v.length + k) ++ (List.range j).map fun i => s!"given{v.length + k + i + 2}" := by
      simp [givenCandidates, List.range_add, List.map_map, Function.comp_def]
    have hl : k ≤ ((givenCandidates (v.length + k)).filter (!v.contains ·)).length := by
      have := length_freshLabels v k
      simp only [freshLabels, List.length_take] at this
      omega
    rw [hc, List.filter_append, List.take_append_of_le_length hl]; rfl
  have hp : (fun x => !u.contains x) = fun x => !u'.contains x := funext fun x =>
    congrArg (!·) (Bool.eq_iff_iff.2 (by simp only [List.contains_iff_mem]; exact h x))
  rw [← ext u u'.length, ← ext u' u.length, hp, show u.length + k + u'.length = u'.length + k + u.length by omega]

theorem mem_allLabelsList {y : Name} : ∀ {cs : List Component}, y ∈ Component.allLabelsList cs ↔ ∃ c ∈ cs, y ∈ c.allLabels
  | [] => by rw [Component.allLabelsList]; simp
  | c :: cs => by rw [Component.allLabelsList]; simp [mem_allLabelsList (cs := cs)]

theorem mem_eraseList {n : Name} {ms : List Match} {q : Projection} : ∀ {cs : List Component},
    .specification n ms q ∈ cs → .specification n ms q.erase ∈ Component.eraseList cs
  | [], h => absurd h List.not_mem_nil
  | c :: cs, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · simp [Component.eraseList]
    · cases c <;> simp [Component.eraseList, mem_eraseList h']

/-- Every label a projection names is named by its erasure or projected
along one of its paths. -/
theorem allLabels_projected : ∀ (p : Projection) {y : Name}, y ∈ p.allLabels →
    y ∈ p.erase.allLabels ∨ ∃ x ∈ p.paths, y ∈ x.2.labels
  | .fact l, y, h => .inr ⟨([], .fact l), mem_paths.mpr (.inl rfl), by simpa [Projection.allLabels, Projection.labels] using h⟩
  | .composite cs, y, h => by
    obtain ⟨c, hc, hy⟩ := mem_allLabelsList.mp h
    have hin : ∀ {n ms q}, Component.specification n ms q ∈ cs → y ∈ declaredInMatches ms ∨ y ∈ usedInMatches ms ∨
        y ∈ q.erase.allLabels → y ∈ (Projection.composite cs).erase.allLabels := fun hc' h' => by
      simp only [Projection.erase, Projection.allLabels]
      exact mem_allLabelsList.mpr ⟨_, mem_eraseList hc', by simpa [Component.allLabels] using h'⟩
    cases c with
    | specification n ms q =>
      simp only [Component.allLabels, List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact .inl (hin hc (.inl hy))
      · exact .inl (hin hc (.inr (.inl hy)))
      · have hch : (ms, q) ∈ (Projection.composite cs).children := by
          simp only [Projection.children, List.mem_filterMap]; exact ⟨_, hc, rfl⟩
        rcases allLabels_projected q hy with h' | ⟨x, hx, hl⟩
        · exact .inl (hin hc (.inr (.inr h')))
        · exact .inr ⟨_, mem_paths.mpr (.inr ⟨_, hch, x, hx, rfl⟩), hl⟩
    | _ =>
      exact .inr ⟨([], _), mem_paths.mpr (.inl rfl), by
        simp only [Projection.labels, List.mem_flatMap]; exact ⟨_, hc, by simpa [Component.labels, Component.allLabels] using hy⟩⟩
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hch

/-- **Erasing projections keeps the labels a placed specification names**,
when its placed form's descendants are well formed: a projected label is in
scope, so a given, a match of the level or a match on its path. -/
theorem Specification.labels_erase {t : Specification} (hwf : ∀ d ∈ t.liftGivens.descendants, WellFormed d) (y : Name) :
    y ∈ t.erase.labels ↔ y ∈ t.labels := by
  simp only [mem_labels, Specification.erase]
  refine ⟨fun h => h.imp_right (Or.imp_right (Or.imp_right (allLabels_erase _ y))), fun h => ?_⟩
  rcases h with h | h | h | hy
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  rcases allLabels_projected _ hy with h | ⟨x, hx, hl⟩
  · exact .inr (.inr (.inr h))
  have hd : (⟨t.given, t.liftGivens.matchList ++ x.1, x.2⟩ : Specification) ∈ t.liftGivens.descendants :=
    mem_descendants hx
  rcases (hwf _ hd).projected y hl with h | h
  · exact .inl h
  simp only [List.map_append, List.mem_append] at h
  rcases h with h | h
  · have hfresh := (liftGates_spec t).2.1
    have hy' := mem_labels.mpr (.inr (.inr (.inr hy)))
    rw [liftGivens_matchList, List.map_append, List.mem_append] at h
    change y ∈ names _ ∨ y ∈ names _ at h
    rw [names_gatesOf, relabelMatches_eq, names_relabel, names_keepConditions] at h
    rcases h with h | h
    · exact absurd hy' (hfresh y h).1
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    rcases gateLabel_cases z (gateLinks (liftGates t)) with e | e
    · rw [e]; exact .inr (.inl (declaredInMatches_eq _ ▸ names_sub_declared hz))
    · refine absurd hy' (hfresh _ ?_).1
      simpa [gateLinks] using e
  · have hm : x.1 ∈ t.projection.erase.paths.map (·.1) := by
      rw [Projection.paths_erase]; exact List.mem_map_of_mem hx
    obtain ⟨x', hx', he⟩ := List.mem_map.mp hm
    exact .inr (.inr (.inr (allLabels_path _ hx' (.inl (he ▸ declaredInMatches_eq _ ▸ names_sub_declared h)))))

/-- **Placement commutes with erasing projections**, for a specification
whose descendants are well formed. -/
theorem Specification.placeGivens_erase {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d) :
    s.erase.placeGivens = s.placeGivens.erase := by
  have hl := freshLabels_congr (Specification.labels_erase (wellFormed_placeGivens_descendants hwf))
  simp only [Specification.placeGivens, Specification.place_erase, Specification.liftGivens, hl]
  rfl

/-- A rule's established feeds are its erasure's, for a rule whose share
specification can be cut (`Rule.isCuttable`), as the loader asks
(`Policy.cuttable_of_isValid`). -/
theorem Rule.established_erase {R : Rule} (hp : R.isCuttable = true) : R.erase.established = R.established := by
  simp only [Rule.isCuttable, Bool.and_eq_true] at hp
  have he := Specification.placeGivens_erase ((isWellFormedDeep_iff _).1 hp.1)
  have hp' : (isWellFormedDeep R.share.erase && isRootedDeep R.share.erase) = true := by
    rw [isRootedDeep_erase, isWellFormedDeep_erase hp.1, hp.2]; rfl
  simp only [Rule.established, Rule.feeds, Rule.isCuttable, Rule.erase, hp.1, hp.2, hp', Bool.and_self, ite_true]
  simp only [Specification.feedForm, he, Specification.collapsed_erase, Specification.servedFeeds_erase]

/-- `decisions_key` for a proof and its erasure. -/
theorem decisions_proof_erase (R : Rule) (p : Proof) (g : Graph) (u : Option User) (key : FactId) :
    R.returns g u key { p with spec := p.spec.erase } = R.returns g u key p ∧
      ((R.contentMatches { p with spec := p.spec.erase }).any fun x => R.names g u x.2) = ((R.contentMatches p).any fun x => R.names g u x.2) ∧
      (R.contentMatches { p with spec := p.spec.erase }).isEmpty = (R.contentMatches p).isEmpty :=
  decisions_key rfl rfl rfl p.spec.descendants_key rfl

/-- `decisions_key` for a rule and its erasure. -/
theorem decisions_rule_erase (R : Rule) (p : Proof) (g : Graph) (u : Option User) (key : FactId) :
    R.erase.returns g u key p = R.returns g u key p ∧
      ((R.erase.contentMatches p).any fun x => R.erase.names g u x.2) = ((R.contentMatches p).any fun x => R.names g u x.2) ∧
      (R.erase.contentMatches p).isEmpty = (R.contentMatches p).isEmpty :=
  decisions_key (R := R.erase) (R' := R) rfl rfl rfl rfl R.share.descendants_key

/-- **T5, content.** Changing the proof's fact, field and hash projections
changes no content decision. -/
theorem admits_erase {P : Policy} (g : Graph) (u : Option User) (key : FactId) (p : Proof) :
    P.admits g u key { p with spec := p.spec.erase } = P.admits g u key p :=
  any_congr_mem fun R _ => (decisions_proof_erase R p g u key).1

/-- Nor whether some rule's share specification matches the proof. -/
theorem matches_erase {P : Policy} (p : Proof) :
    P.matches { p with spec := p.spec.erase } = P.matches p :=
  any_congr_mem fun R _ => by rw [(decisions_proof_erase R p [] none 0).2.2]

/-- Nor whether some rule with a user query does. -/
theorem matchesNamed_erase {P : Policy} (p : Proof) :
    P.matchesNamed { p with spec := p.spec.erase } = P.matchesNamed p :=
  any_congr_mem fun R _ => by rw [(decisions_proof_erase R p [] none 0).2.2]

/-- **T5, content, for the rules.** Nor does changing the fact, field and hash
projections of the rules' share specifications. -/
theorem admits_rules_erase {P : Policy} (g : Graph) (u : Option User) (key : FactId) (p : Proof) :
    ({ P with rules := P.rules.map Rule.erase } : Policy).admits g u key p = P.admits g u key p := by
  simp only [Policy.admits, List.any_map, Function.comp_def]
  exact any_congr_mem fun R _ => (decisions_rule_erase R p g u key).1

/-- **T5, the hold.** Whether a read is Reactive does not depend on the
proof's fact, field and hash projections, or the rules'. -/
theorem reactive_erase {P : Policy} (u : Option User) (p : Proof) (g : Graph) :
    P.reactive u { p with spec := p.spec.erase } g = P.reactive u p g ∧
      ({ P with rules := P.rules.map Rule.erase } : Policy).reactive u p g = P.reactive u p g := by
  simp only [Policy.reactive, Policy.matches, Policy.names, List.any_map, Function.comp_def]
  constructor
  · rw [any_congr_mem fun R _ => congrArg (!·) (decisions_proof_erase R p g u 0).2.2,
      any_congr_mem fun R _ => (decisions_proof_erase R p g u 0).2.1]
  · rw [any_congr_mem fun R _ => congrArg (!·) (decisions_rule_erase R p g u 0).2.2,
      any_congr_mem fun R _ => (decisions_rule_erase R p g u 0).2.1]

/-- **T5, feeds.** Whether a rule covers a feed, and so the fact read's
distribution check, does not depend on the fact, field and hash projections of
the proof or of the rules' share specifications, for a proof whose
descendants are well formed, as a bound proof's are, and rules that can be
cut, as the loader asks. -/
theorem distributes_erase {P : Policy} (u : Option User) (p : Proof) (g : Graph)
    (hwf : ∀ d ∈ p.spec.descendants, WellFormed d) (hR : ∀ R ∈ P.rules, R.isCuttable = true) :
    P.distributes u { p with spec := p.spec.erase } g = P.distributes u p g ∧
      ({ P with rules := P.rules.map Rule.erase } : Policy).distributes u p g = P.distributes u p g := by
  refine ⟨?_, ?_⟩
  · have hf : ({ p with spec := p.spec.erase } : Proof).feeds = p.feeds := by
      simp only [Proof.feeds, Specification.feedForm, Specification.placeGivens_erase hwf, Specification.collapsed_erase,
        Specification.feeds_erase]; rfl
    simp only [Policy.distributes, hf]
  · simp only [Policy.distributes, List.any_map, Function.comp_def]
    congr 1
    refine all_congr_mem fun f _ => any_congr_mem fun R hR' => ?_
    simp only [Rule.covers, Rule.assignments, Rule.candidates, Rule.established_erase (hR R hR')]
    rfl

/-- **T5, the feed endpoint.** A feed request whose specification differs
only in fact, field and hash projections gets the same answer, when both
are bound or neither is (`Proof.bound` reads the projection: 400 for one
that names a label out of scope). -/
theorem feed_erase {P : Policy} (r : Replicator) (user : Option User) (f : Proof)
    (hb : ({ f with spec := f.spec.erase } : Proof).bound = f.bound) :
    r.feed P user { f with spec := f.spec.erase } = r.feed P user f := by
  simp only [Replicator.feed, Rule.covers, Rule.assignments, hb]; rfl

/-- **T5, the content read.** Two bound proofs whose specifications differ
only in fact, field and hash projections, run with the same givens, get the
same answer. -/
theorem read_erase {P : Policy} {r : Replicator} {p p' : Proof} (hb : p.bound = true) (hb' : p'.bound = true)
    (he : p.spec.erase = p'.spec.erase) (hg : p.givens = p'.givens) (user : Option User) (key : FactId) :
    r.read P user key p = r.read P user key p' := by
  have : P.admits r.store user key p = P.admits r.store user key p' := by
    rw [← admits_erase, ← admits_erase (p := p'), he, hg]
  have hm : P.matches p = P.matches p' := by rw [← matches_erase, ← matches_erase (p := p'), he, hg]
  have hn : P.matchesNamed p = P.matchesNamed p' := by
    rw [← matchesNamed_erase, ← matchesNamed_erase (p := p'), he, hg]
  simp only [Replicator.read_bound hb, Replicator.read_bound hb', this, hm, hn]

end JinagaSpec
