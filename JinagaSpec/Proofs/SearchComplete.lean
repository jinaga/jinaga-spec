import JinagaSpec.Proofs.SearchFragment
import JinagaSpec.Proofs.Serve
import JinagaSpec.Proofs.ContentCache

/-!
# SearchComplete (jinaga-spec#116, S4)

The search is complete in the fragment (`flatSearch_complete`), so the
dispatch is the definition (`Rule.correspondencesOf_eq`). See
`Proofs/Membership.lean` for the whole proof.
-/
namespace JinagaSpec

/-! ## Names in the fragment -/

theorem sublist_flatMap_of_mem {α β : Type} {f : α → List β} {a : α} : ∀ {l : List α}, a ∈ l → (f a).Sublist (l.flatMap f)
  | _ :: l, .head _ => by simp
  | b :: l, .tail _ h => by simpa using (sublist_flatMap_of_mem h).trans (List.sublist_append_right (f b) _)

theorem declaredConditions_paths : ∀ {cs : List Condition}, (∀ d ∈ cs, ∃ pc, d = .path pc) → declaredConditions cs = []
  | [], _ => by simp [declaredConditions]
  | .path _ :: cs, h => by rw [declaredConditions]; exact declaredConditions_paths fun d hd => h d (List.mem_cons_of_mem _ hd)
  | .existential .. :: _, h => by obtain ⟨_, he⟩ := h _ (List.mem_cons_self ..); cases he

/-- The labels a flat match's negative conditions declare, in order. -/
theorem negatives_names : ∀ {u : Label} {cs : List Condition}, (∀ c ∈ cs, c.isFlat u.name = true) →
    (Match.mk u cs).negatives.flatten.map (·.unknown.name) = declaredConditions cs
  | _, [], _ => by simp [Match.negatives, declaredConditions]
  | u, .path _ :: cs, h => by
    have ih := negatives_names (u := u) (cs := cs) fun d hd => h d (List.mem_cons_of_mem _ hd)
    simp only [Match.negatives] at ih
    simpa [Match.negatives, declaredConditions] using ih
  | u, .existential e ns :: cs, h => by
    have ih := negatives_names (u := u) (cs := cs) fun d hd => h d (List.mem_cons_of_mem _ hd)
    obtain ⟨rfl, ⟨tu, tcs⟩, rfl, ht⟩ := isFlat_existential (h _ (List.mem_cons_self ..))
    have hp : declaredConditions tcs = [] :=
      declaredConditions_paths fun d hd => let ⟨pc, he, _⟩ := ht d hd; ⟨pc, he⟩
    simp only [Match.negatives] at ih
    simp [Match.negatives, declaredConditions, declaredMatches, hp, ih]

/-- The fragment's matches at any depth are what it declares, in order. -/
theorem flatSites_names : ∀ {ms : List Match}, (∀ m ∈ ms, FlatAt m) →
    (flatSites ms).map (·.1.unknown.name) = declaredMatches ms
  | [], _ => by simp [flatSites, declaredMatches]
  | ⟨u, cs⟩ :: ms, h => by
    have h1 : (Match.mk u cs).negatives.flatten.map (·.unknown.name) = declaredConditions cs :=
      negatives_names (h _ (List.mem_cons_self ..))
    have h2 := flatSites_names (ms := ms) fun m hm => h m (List.mem_cons_of_mem _ hm)
    simp only [flatSites, List.flatMap_cons, List.map_cons, List.map_append, List.map_map, Function.comp_def,
      declaredMatches, List.cons_append] at h2 ⊢
    rw [h1, h2]; rfl

theorem mem_flatSites {ms : List Match} {s : Match × Option Name} :
    s ∈ flatSites ms ↔ ∃ m ∈ ms, s = (m, none) ∨ ∃ t ∈ m.negatives.flatten, s = (t, some m.unknown.name) := by
  simp only [flatSites, List.mem_flatMap, List.mem_cons, List.mem_map]
  constructor
  · rintro ⟨m, hm, h | ⟨t, ht, rfl⟩⟩
    · exact ⟨m, hm, .inl h⟩
    · exact ⟨m, hm, .inr ⟨t, ht, rfl⟩⟩
  · rintro ⟨m, hm, h | ⟨t, ht, rfl⟩⟩
    · exact ⟨m, hm, .inl h⟩
    · exact ⟨m, hm, .inr ⟨t, ht, rfl⟩⟩

/-! ## Reading an equivalence -/

theorem equiv_parts {π : List (Name × Name)} {F G : Form} (h : F.equiv π G = true) :
    (∀ e ∈ F.edges, ∃ e' ∈ G.edges, edgeRelated π e e' = true) ∧
    ∀ c ∈ G.conds, ∃ d ∈ F.conds, ((bijections d.nodes c.nodes).any fun lam => fresh lam π && d.equiv (lam ++ π) c) = true := by
  obtain ⟨e, ns, ts, es, cs⟩ := F
  obtain ⟨e', ns', ts', es', cs'⟩ := G
  rw [Form.equiv_mk] at h
  obtain ⟨-, -, -, h4, h5⟩ := h
  simp only [sameUnder, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h4 h5
  exact ⟨h4.1, fun c hc => let ⟨d, hd, lam, hl, h1, h2⟩ := h5.2 c hc
    ⟨d, hd, List.any_eq_true.2 ⟨lam, hl, by simp [h1, h2]⟩⟩⟩

/-! ## The search reaches a correspondence's bijection -/

/-- **The search reaches the bijection `lam` of a correspondence**: if every
node `lam` maps lands on a match of the fragment, and every edge of the
feed's form is one of the fragment's under `lam` and `γ`, the search meets
the verdict of `lam`. -/
theorem flatSearch_of_lam {n f : Specification} {γ lam : List (Name × Name)} {N : List Label}
    (hlam : lam ∈ bijections f.form.nodes N) (hfr : fresh lam γ = true) (hγk : (γ.map (·.1)).Nodup)
    (hN : ∀ y ∈ N, ∃ s ∈ (flatSites n.matchList).map (·.1), s.unknown = y)
    (hedge : ∀ e ∈ f.form.edges, ∃ e' ∈ pathEdges ((flatSites n.matchList).map (·.1)), edgeRelated (lam ++ γ) e e' = true)
    (hv : ((flatCut (flatSites n.matchList) (lam.map (·.2))).bind fun c => flatCheck n f γ lam
      (flatPlan (levelKey n.matchList) (lam.map (·.2)) c (flatKeep (flatSites n.matchList) f.form (lam ++ γ) c))) ≠ none) :
    flatSearch n f γ ≠ none := by
  simp only [fresh, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at hfr
  obtain ⟨⟨hk1, hk2⟩, hdis⟩ := hfr
  have hkeys := (mem_bijections hlam).1
  have hπ : ((lam ++ γ).map (·.1)).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hk1, hγk, fun a ha b hb hab => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    exact (hdis p hp q hq).1 hab
  have hrel : ∀ {a b}, related (lam ++ γ) a b = true → (lam ++ γ).lookup a = some b := fun h =>
    lookup_eq_some hπ (List.elem_iff.1 h)
  have hnodes : (f.form.nodes.map (·.name)).Nodup := hkeys ▸ hk1
  -- A node's image under `lam`.
  have himg : ∀ x ∈ f.form.nodes, ∃ y ∈ N, (x.name, y.name) ∈ lam ∧ x.type = y.type := fun x hx => by
    obtain ⟨q, hq, hq1⟩ := List.mem_map.1 (hkeys ▸ List.mem_map_of_mem hx : x.name ∈ lam.map (·.1))
    obtain ⟨x', hx', y, hy, rfl, ht⟩ := mem_bijections_typed hlam q hq
    have : x' = x := inj_of_nodup_map hnodes hx' hx hq1
    subst this
    exact ⟨y, hy, hq, ht⟩
  have hlook : ∀ x ∈ f.form.nodes, ∀ y : Label, (x.name, y.name) ∈ lam → (lam ++ γ).lookup x.name = some y.name :=
    fun x _ y h => lookup_eq_some hπ (List.mem_append_left _ h)
  unfold flatSearch
  refine embedNodes_complete (σ := fun y => List.lookup y (lam ++ γ)) (fun a pc he a' b' ha hb => ?_) (fun φ hφ => ?_) _ γ ?_ (fun y => ?_)
    (fun x hx => ?_) (fun x hx x' hx' he => ?_)
  · obtain ⟨⟨c, pc'⟩, he', hr⟩ := hedge _ he
    simp only [edgeRelated, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
    simp only [edgeIn, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    refine ⟨(c, pc'), he', ?_⟩
    obtain ⟨rl, lr, rr⟩ := pc'
    rcases hr with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · rw [hrel h1] at ha; rw [hrel h2] at hb
      cases ha; cases hb
      exact .inl ⟨rfl, by simp_all⟩
    · rw [hrel h1] at ha; rw [hrel h2] at hb
      cases ha; cases hb
      exact .inr ⟨⟨⟨rfl, rfl⟩, h4.symm⟩, h3.symm⟩
  · unfold flatVerdict
    have : (f.form.nodes.map fun x => (x.name, (List.lookup x.name φ).getD x.name)) = lam := by
      conv => rhs; rw [← map_lookup_self hk1]
      rw [hkeys, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      obtain ⟨y, -, hy, -⟩ := himg x hx
      simp [hφ, hlook x hx y hy, lookup_eq_some hk1 hy]
    simpa only [this] using hv
  · exact (nodeOrder_perm _ _ _).map _ |>.nodup_iff.2 hnodes
  · have hm : y ∈ (nodeOrder f.form.edges f.form.nodes.length [] f.form.nodes).map (·.name) ↔ y ∈ lam.map (·.1) := by
      rw [((nodeOrder_perm _ _ _).map _).mem_iff, hkeys]
    rw [List.lookup_append]
    by_cases hy : y ∈ lam.map (·.1)
    · simp only [hm, hy, ↓reduceIte]
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hy
      exact lookup_none fun hc => by
        obtain ⟨⟨c, d⟩, hcd, he⟩ := List.mem_map.1 hc
        exact (hdis _ hab _ hcd).1 he.symm
    · simp only [hm, hy, ↓reduceIte, lookup_none hy, Option.none_or]
  · obtain ⟨y, hy, hxy, ht⟩ := himg x (((nodeOrder_perm _ _ _).mem_iff).1 hx)
    obtain ⟨s, hs, rfl⟩ := hN y hy
    refine ⟨s, hs, ht.symm, lookup_eq_some hπ (List.mem_append_left _ hxy), fun p hp hpe => ?_⟩
    exact (hdis _ hxy _ hp).2 hpe.symm
  · have hx := ((nodeOrder_perm _ _ _).mem_iff).1 hx
    have hx' := ((nodeOrder_perm _ _ _).mem_iff).1 hx'
    obtain ⟨y, -, hxy, -⟩ := himg x hx
    obtain ⟨y', -, hxy', -⟩ := himg x' hx'
    rw [hlook x hx y hxy, hlook x' hx' y' hxy'] at he
    exact congrArg Prod.fst (inj_of_nodup_map hk2 hxy hxy' (Option.some.inj he))

/-- The search reaches a correspondence to a feed each of whose matches is
a match of the fragment with its path conditions. -/
theorem flatSearch_of_sites {n f : Specification} {G : List Label} {Q : List Match} {γ lam : List (Name × Name)}
    (hQflat : ∀ q ∈ Q, FlatAt q)
    (hsite : ∀ q ∈ Q, ∃ s ∈ (flatSites n.matchList).map (·.1), s.unknown = q.unknown ∧
      ∀ pc, Condition.path pc ∈ q.conditions → Condition.path pc ∈ s.conditions)
    (hcf : f.canonical = true) (hγ : γ ∈ bijections f.usedGiven (asFeed G Q).usedGiven)
    (hlam : lam ∈ bijections f.form.nodes (asFeed G Q).form.nodes) (hfr : fresh lam γ = true)
    (heq : f.form.equiv (lam ++ γ) (asFeed G Q).form = true)
    (hv : ((flatCut (flatSites n.matchList) (lam.map (·.2))).bind fun c => flatCheck n f γ lam
      (flatPlan (levelKey n.matchList) (lam.map (·.2)) c (flatKeep (flatSites n.matchList) f.form (lam ++ γ) c))) ≠ none) :
    flatSearch n f γ ≠ none := by
  have hr : ∀ m ∈ Q, ∀ pc, Condition.path pc ∈ m.conditions → pc.hasRoles = true :=
    fun m hm pc hpc => isFlat_path (hQflat m hm _ hpc)
  obtain ⟨hn', -, he', -⟩ := levelForm_noEq (e := true) (outer := (asFeed G Q).usedGiven) (equalities_nil hr) hr
  refine flatSearch_of_lam hlam hfr ?_ (fun y hy => ?_) (fun e he => ?_) hv
  · rw [(mem_bijections hγ).1]; exact (canonical_spec hcf).1
  · obtain ⟨q, hq, rfl⟩ := (hn' y).1 hy
    obtain ⟨s, hs, hu, -⟩ := hsite q hq
    exact ⟨s, hs, hu⟩
  · obtain ⟨e', he'm, hrel⟩ := (equiv_parts heq).1 e he
    obtain ⟨q, hq, pc, hpc, rfl⟩ := (he' e').1 he'm
    obtain ⟨s, hs, hu, hp⟩ := hsite q hq
    refine ⟨(s.unknown.name, pc), ?_, by rw [hu]; exact hrel⟩
    simp only [pathEdges, List.mem_flatMap, List.mem_filterMap]
    exact ⟨s, hs, .path pc, hp pc hpc, rfl⟩

/-! ## The check meets a covering feed -/

/-- **The check finds a feed that covers one that corresponds**: if every
writing the plan gives that the check covers has a partial feed covering
`Q`, the verdict is not none. -/
theorem flatCheck_of_covers {n f : Specification} {W : Specification} {Q : List Match} {γ lam : List (Name × Name)}
    {p : Plan} (hn : n.isSearchFragment = true) (hW : W ∈ writingsOf n)
    (hQn : ∀ q ∈ Q, q.unknown.name ∉ n.given.map (·.name))
    (hQt : traversesSuccessors (asFeed W.given Q) = true) (hcf : f.canonical = true)
    (hcf' : (asFeed W.given Q).canonical = true) (hγ : γ ∈ bijections f.usedGiven (asFeed W.given Q).usedGiven)
    (hlam : lam ∈ bijections f.form.nodes (asFeed W.given Q).form.nodes) (hfr : fresh lam γ = true)
    (heq : f.form.equiv (lam ++ γ) (asFeed W.given Q).form = true)
    (hcov : ∀ W', writeSpec p n = some W' → W' ∈ writingsOf n → ∃ Q' ∈ levelFeeds (fun P => [P]) [] W'.matchList,
      FlatCovers f.form (lam ++ γ) Q Q' ∧ ∀ q ∈ Q', q.unknown.name ∉ n.given.map (·.name)) :
    flatCheck n f γ lam p ≠ none := by
  have hWg := (writing_fragment hn hW).1
  unfold flatCheck
  split
  · simp
  · rename_i W' hW'
    split
    · rename_i hg
      simp only [Bool.and_eq_true, List.all_eq_true] at hg
      have hW'm := writeSpec_mem hW' hg.1.1
      obtain ⟨Q', hQ', hc, hQ'n⟩ := hcov W' hW' hW'm
      have hW'g := (writing_fragment hn hW'm).1
      have hf'' : asFeed W'.given Q' ∈ W'.feeds :=
        (mem_feeds_of_writing hn hW'm).2 ⟨Q', hQ', hc.traverses hQt, rfl⟩
      have hG : ∀ q ∈ Q ++ Q', ∀ l ∈ W.given, q.unknown.name ≠ l.name := fun q hq l hl he => by
        rcases List.mem_append.1 hq with hq | hq
        · exact hQn q hq (he ▸ hWg ▸ List.mem_map_of_mem hl)
        · exact hQ'n q hq (he ▸ hWg ▸ List.mem_map_of_mem hl)
      have hcu := correspondsUnder_of_covers hc hG hcf hcf' (by rw [hWg, ← hW'g]; exact hg.2 _ hf'') hγ hlam hfr heq
      rw [hWg, ← hW'g] at hcu
      have hany : (W'.feeds.any fun f' => f.correspondsUnder f' γ lam) = true := List.any_eq_true.2 ⟨_, hf'', hcu⟩
      simp [hany]
    · simp

/-! ## Pieces of a stopping feed -/

theorem eq_singleton_of_nodup {α : Type} {l : List α} {e : α} (hl : l.Nodup) (he : e ∈ l) (h : ∀ y ∈ l, y = e) :
    l = [e] := by
  match l, hl with
  | [], _ => cases he
  | [y], _ => rw [h y (List.mem_singleton_self _)]
  | y :: z :: l, hl =>
    have := List.nodup_cons.1 hl
    exact absurd (h z (by simp) ▸ h y (by simp) ▸ List.mem_cons_self ..) this.1

theorem FlatAt.negative {q : Match} (h : FlatAt q) {ns : List Match} (hns : ns ∈ q.negatives) :
    ∃ x, ns = [x] ∧ ∀ d ∈ x.conditions, ∃ pc, d = .path pc ∧ pc.hasRoles = true ∧ pc.labelRight = q.unknown.name :=
  (isFlat_existential (h _ (Match.mem_negatives.1 hns))).2

theorem paths_self {x : Match} (hx : ∀ d ∈ x.conditions, d.isPath = true) : x.paths = x := by
  obtain ⟨u, cs⟩ := x
  have hx : ∀ d ∈ cs, d.isPath = true := hx
  simp [Match.paths, List.filter_eq_self.2 hx]

/-- **A feed that stops at a negative condition**: the matches before, as
walked; the match, filtered by the negative conditions before the one it
stops at; and that one's match. -/
theorem stopFeed_eq {pre : List Match} {m x : Match} {a : List (List Match)} (hx : ∀ d ∈ x.conditions, d.isPath = true) :
    addFilters a (walked [] pre ++ [m.paths]) ++ level [x] =
      pre.map walkedMatch ++ [.mk m.unknown (m.conditions.filter (·.isPath) ++ a.map filterOf), x] := by
  rw [level_single (PathNegative.noPositive hx), paths_self hx, addFilters_append_single, walked_eq]
  obtain ⟨u, cs⟩ := m
  simp [Match.paths]

/-- A flat match's negative conditions' keys are the labels they declare. -/
theorem keys_flat : ∀ {u : Name} {cs : List Condition}, (∀ c ∈ cs, c.isFlat u = true) →
    (cs.filter (!·.isPath)).map (·.key) = (declaredConditions cs).map some
  | _, [], _ => by simp [declaredConditions]
  | u, .path _ :: cs, h => by
    simpa [Condition.isPath, declaredConditions] using keys_flat (u := u) (cs := cs) fun c hc => h c (List.mem_cons_of_mem _ hc)
  | u, .existential e ns :: cs, h => by
    have ih := keys_flat (u := u) (cs := cs) fun c hc => h c (List.mem_cons_of_mem _ hc)
    obtain ⟨rfl, ⟨tu, tcs⟩, rfl, ht⟩ := isFlat_existential (h _ (List.mem_cons_self ..))
    have hp : declaredConditions tcs = [] :=
      declaredConditions_paths fun d hd => let ⟨pc, he, _⟩ := ht d hd; ⟨pc, he⟩
    rw [List.filter_cons_of_pos (by rfl), List.map_cons, ih, declaredConditions, declaredMatches, hp, declaredMatches]
    rfl

/-- The negative conditions of a match written with its path conditions,
then `a`, then the cut `[x]`, then `b`. -/
theorem negatives_cut {u : Label} {cs a b : List Condition} {x : Match} :
    (Match.mk u (cs.filter (·.isPath) ++ (a ++ .existential false [x] :: b))).negatives =
      (Match.mk u a).negatives ++ [x] :: (Match.mk u b).negatives := by
  have : (Match.mk u (cs.filter (·.isPath))).negatives = [] := by
    simp only [Match.negatives, List.filterMap_eq_nil_iff, List.mem_filter]
    rintro (_ | _) ⟨-, h⟩ <;> simp_all [Condition.isPath]
  simp only [Match.negatives, List.filterMap_append, List.filterMap_cons] at this ⊢
  rw [this, List.nil_append]

/-- A match is its unknown and its conditions. -/
theorem Match.eta (m : Match) : Match.mk m.unknown m.conditions = m := by cases m; rfl

/-- A negative condition of a flat feed's match is accounted for by a
condition of any form equivalent to the feed's. -/
theorem keep_of_feed {F : Form} {π : List (Name × Name)} {G : List Label} {Q : List Match} (hQ : ∀ q ∈ Q, FlatAt q)
    (heq : F.equiv π (asFeed G Q).form = true) {q t : Match} (hq : q ∈ Q) (ht : .existential false [t] ∈ q.conditions) :
    F.conds.any (fun d => (bijections d.nodes (levelForm false id [] [t]).nodes).any
      fun lam => fresh lam π && d.equiv (lam ++ π) (levelForm false id [] [t])) = true := by
  have hr : ∀ m ∈ Q, ∀ pc, Condition.path pc ∈ m.conditions → pc.hasRoles = true := fun m hm pc hpc =>
    isFlat_path (hQ m hm _ hpc)
  obtain ⟨-, -, -, hc⟩ := levelForm_noEq (e := true) (outer := (asFeed G Q).usedGiven) (equalities_nil hr) hr
  obtain ⟨d, hd, h⟩ := (equiv_parts heq).2 _ ((hc _).2 ⟨q, hq, false, [t], ht, rfl⟩)
  rw [levelForm_flat_outer (outer' := []) (hQ q hq _ ht)] at h
  exact List.any_eq_true.2 ⟨d, hd, h⟩

/-! ## The fragment's matches -/

theorem top_mem_sites {ms : List Match} (m : Match) (hm : m ∈ ms) : (m, none) ∈ flatSites ms :=
  mem_flatSites.2 ⟨m, hm, .inl rfl⟩

/-- What a bijection onto a flat feed's form touches: the feed's unknowns. -/
theorem touched_iff {xs G : List Label} {Q : List Match} {lam : List (Name × Name)}
    (hlam : lam ∈ bijections xs (asFeed G Q).form.nodes) (hQf : ∀ q ∈ Q, FlatAt q) (y : Name) :
    y ∈ lam.map (·.2) ↔ ∃ q ∈ Q, y = q.unknown.name := by
  have hr : ∀ m ∈ Q, ∀ pc, Condition.path pc ∈ m.conditions → pc.hasRoles = true := fun m hm pc hpc =>
    isFlat_path (hQf m hm _ hpc)
  rw [(mem_bijections hlam).2.mem_iff]
  have := (levelForm_noEq (e := true) (outer := (asFeed G Q).usedGiven) (equalities_nil hr) hr).1
  simp only [List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩; obtain ⟨q, hq, rfl⟩ := (this l).1 hl; exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q.unknown, (this _).2 ⟨q, hq, rfl⟩, rfl⟩

section
variable {n : Specification} (hn : n.isSearchFragment = true)
include hn

/-- The fragment's matches, at any depth, have distinct labels, none a given's. -/
theorem sites_nodup : ((flatSites n.matchList).map (·.1.unknown.name)).Nodup := by
  obtain ⟨hflat, -, hnd, -⟩ := isSearchFragment_iff.1 hn
  rw [flatSites_names hflat]; exact hnd

theorem sites_inj {s s' : Match × Option Name} (hs : s ∈ flatSites n.matchList) (hs' : s' ∈ flatSites n.matchList)
    (he : s.1.unknown.name = s'.1.unknown.name) : s = s' :=
  inj_of_nodup_map (sites_nodup hn) hs hs' he

theorem sites_given (s : Match × Option Name) (hs : s ∈ flatSites n.matchList) :
    s.1.unknown.name ∉ n.given.map (·.name) := by
  obtain ⟨hflat, -, -, hng⟩ := isSearchFragment_iff.1 hn
  exact hng _ (flatSites_names hflat ▸ List.mem_map_of_mem hs)

theorem fragment_same {m m' : Match} (hm : m ∈ n.matchList) (hm' : m' ∈ n.matchList)
    (he : m.unknown.name = m'.unknown.name) : m = m' :=
  congrArg Prod.fst (sites_inj hn (top_mem_sites _ hm) (top_mem_sites _ hm') he)

/-- Each match of a writing is the fragment's with its unknown, its conditions alike. -/
theorem writing_to {W : Specification} (hW : W ∈ writingsOf n) (q : Match) (hq : q ∈ W.matchList) :
    ∃ m ∈ n.matchList, q.unknown = m.unknown ∧ ∀ c, c ∈ q.conditions ↔ c ∈ m.conditions :=
  let ⟨m, hm, hu, hp⟩ := (writing_fragment hn hW).2.2.2.2.1 q hq; ⟨m, hm, hu, fun _ => hp.mem_iff⟩

theorem writing_from {W : Specification} (hW : W ∈ writingsOf n) (m : Match) (hm : m ∈ n.matchList) :
    ∃ q ∈ W.matchList, q.unknown = m.unknown ∧ ∀ c, c ∈ q.conditions ↔ c ∈ m.conditions :=
  let ⟨q, hq, hu, hp⟩ := (writing_fragment hn hW).2.2.2.2.2 m hm; ⟨q, hq, hu, fun _ => hp.mem_iff⟩

/-- A match that is one of the fragment's, its conditions alike, is flat. -/
theorem flatAt_of_alike {q : Match} :
    (∃ m ∈ n.matchList, q.unknown = m.unknown ∧ ∀ c, c ∈ q.conditions ↔ c ∈ m.conditions) → FlatAt q :=
  fun ⟨m, hm, hu, hc⟩ c h => by rw [hu]; exact (isSearchFragment_iff.1 hn).1 m hm c ((hc c).1 h)

theorem writing_flatAt {W : Specification} (hW : W ∈ writingsOf n) (q : Match) (hq : q ∈ W.matchList) : FlatAt q :=
  flatAt_of_alike hn (writing_to hn hW q hq)

theorem walked_alike {W : Specification} (hW : W ∈ writingsOf n) (q : Match) (hq : q ∈ W.matchList.map walkedMatch) :
    ∃ m ∈ n.matchList, q.unknown = m.unknown ∧ ∀ c, c ∈ q.conditions ↔ c ∈ m.conditions := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  obtain ⟨m, hm, hu, hc⟩ := writing_to hn hW p hp
  exact ⟨m, hm, hu, fun c => (mem_walkedMatch (writing_flatAt hn hW p hp)).trans (hc c)⟩

end

/-! ## Completeness -/

/-- **The search is complete on a feed that stops at a negative condition**
`[x]` of `m`: the matches before `m` walked, `m` filtered by the negative
conditions `a`, then `x`. -/
theorem flatSearch_stop {n f W : Specification} {γ lam : List (Name × Name)} {pre post Q : List Match} {m : Match}
    {a b : List (List Match)} {ns : List Match} (hn : n.isSearchFragment = true) (hW : W ∈ writingsOf n)
    (hms : W.matchList = pre ++ m :: post) (hab : m.negatives = a ++ ns :: b)
    (hQe : Q = addFilters a (walked [] pre ++ [m.paths]) ++ level ns) (hQt : traversesSuccessors (asFeed W.given Q) = true)
    (hcf : f.canonical = true) (hcf' : (asFeed W.given Q).canonical = true)
    (hγb : γ ∈ bijections f.usedGiven (asFeed W.given Q).usedGiven)
    (hlam : lam ∈ bijections f.form.nodes (asFeed W.given Q).form.nodes) (hfr : fresh lam γ = true)
    (heq : f.form.equiv (lam ++ γ) (asFeed W.given Q).form = true) : flatSearch n f γ ≠ none := by
  subst hQe
  obtain ⟨hflat, -, hnd, -⟩ := isSearchFragment_iff.1 hn
  obtain ⟨-, -, -, hWdecl, -, -⟩ := writing_fragment hn hW
  have hmW : m ∈ W.matchList := by rw [hms]; simp
  have hmf := writing_flatAt hn hW m hmW
  have hns : ns ∈ m.negatives := by rw [hab]; simp
  obtain ⟨x, rfl, hx⟩ := hmf.negative hns
  have hxp : ∀ d ∈ x.conditions, d.isPath = true := fun d hd => by obtain ⟨pc, rfl, -⟩ := hx d hd; rfl
  have hxf : FlatAt x := fun d hd => by obtain ⟨pc, rfl, hr, -⟩ := hx d hd; exact hr
  have ha : ∀ ns ∈ a, ns ∈ m.negatives := fun ns h => by rw [hab]; exact List.mem_append_left _ h
  rw [stopFeed_eq hxp] at hQt hcf' hγb hlam heq
  generalize hmc : Match.mk m.unknown (m.conditions.filter (·.isPath) ++ a.map filterOf) = mc at hQt hcf' hγb hlam heq
  have hmcc : ∀ c, c ∈ mc.conditions ↔ c ∈ m.conditions ∧ (c.isPath = true ∨ ∃ ns ∈ a, c = .existential false ns) :=
    fun c => by subst hmc; exact mem_cutConditions hmf ha
  have hmcu : mc.unknown = m.unknown := by subst hmc; rfl
  obtain ⟨m0, hm0, hu0, hc0⟩ := writing_to hn hW m hmW
  have hpre : ∀ p ∈ pre, walkedMatch p ∈ W.matchList.map walkedMatch := fun p hp => by
    rw [hms]; exact List.mem_map_of_mem (List.mem_append_left _ hp)
  -- `W`'s matches have distinct names, and so do `m`'s negative conditions.
  have hWnd : (declaredMatches W.matchList).Nodup := hWdecl.nodup_iff.2 hnd
  have hdeclOf : ∀ {ms : List Match} {m : Match}, (declaredMatches ms).Nodup → m ∈ ms →
      (declaredConditions m.conditions).Nodup := fun {ms m} hd hm => by
    have h : (m.unknown.name :: declaredConditions m.conditions).Sublist (declaredMatches ms) := by
      rw [declaredMatches_eq]; exact sublist_flatMap_of_mem (f := fun m : Match => m.unknown.name :: declaredConditions m.conditions) hm
    exact (List.nodup_cons.1 (hd.sublist h)).2
  have hmpre : ∀ p ∈ pre, p.unknown.name ≠ m.unknown.name := fun p hp he => by
    have h := (names_sublist W.matchList).nodup hWnd
    simp only [names, hms, List.map_append, List.map_cons, List.nodup_append] at h
    exact h.2.2 _ (List.mem_map_of_mem hp) _ (List.mem_cons_self ..) he
  have htx : ∀ ns ∈ a, ∀ t ∈ ns, t ≠ x := fun ns hns' t ht he => by
    have h := hdeclOf hWnd hmW
    rw [← negatives_names hmf, Match.eta, hab] at h
    simp only [List.flatten_append, List.flatten_cons, List.map_append, List.nodup_append] at h
    exact h.2.2 _ (List.mem_map_of_mem (List.mem_flatten.2 ⟨ns, hns', ht⟩)) _ (by simp [he]) rfl
  have hsiteOf : ∀ t, [t] ∈ m0.negatives → (t, some m0.unknown.name) ∈ flatSites n.matchList := fun t ht =>
    mem_flatSites.2 ⟨m0, hm0, .inr ⟨t, List.mem_flatten.2 ⟨[t], ht, List.mem_singleton_self _⟩, rfl⟩⟩
  have hx0 : [x] ∈ m0.negatives := Match.mem_negatives.2 ((hc0 _).1 (Match.mem_negatives.1 hns))
  have hxs := hsiteOf x hx0
  -- Each match of the feed is one of the fragment's, with its path conditions.
  have hsite : ∀ q ∈ pre.map walkedMatch ++ [mc, x], ∃ s ∈ (flatSites n.matchList).map (·.1),
      s.unknown = q.unknown ∧ ∀ pc, Condition.path pc ∈ q.conditions → Condition.path pc ∈ s.conditions := by
    intro q hq
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with ⟨p, hp, rfl⟩ | hq | hq <;> try subst q
    · obtain ⟨mp, hmp, hu, hc⟩ := walked_alike hn hW _ (hpre p hp)
      exact ⟨mp, List.mem_map.2 ⟨_, top_mem_sites mp hmp, rfl⟩, hu.symm, fun pc h => (hc _).1 h⟩
    · exact ⟨m0, List.mem_map.2 ⟨_, top_mem_sites m0 hm0, rfl⟩, by rw [hmcu, hu0], fun pc h => (hc0 _).1 ((hmcc _).1 h).1⟩
    · exact ⟨x, List.mem_map.2 ⟨_, hxs, rfl⟩, rfl, fun _ h => h⟩
  have hQf : ∀ q ∈ pre.map walkedMatch ++ [mc, x], FlatAt q := by
    intro q hq
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with ⟨p, hp, rfl⟩ | hq | hq <;> try subst q
    · exact flatAt_of_alike hn (walked_alike hn hW _ (hpre p hp))
    · intro c hc; rw [hmcu]; exact hmf c ((hmcc c).1 hc).1
    · exact hxf
  refine flatSearch_of_sites hQf hsite hcf hγb hlam hfr heq ?_
  -- The search cuts at `x`, the one negative site the bijection touches.
  have hsnd' : (flatSites n.matchList).Nodup :=
    List.Pairwise.of_map _ (fun _ _ hne he => hne (congrArg (·.1.unknown.name) he)) (sites_nodup hn)
  have hcut : flatCut (flatSites n.matchList) (lam.map (·.2)) = some (some (m0.unknown.name, x.unknown.name)) := by
    have hxin : (x, some m0.unknown.name) ∈ (flatSites n.matchList).filter
        fun (m, o) => o.isSome && (lam.map (·.2)).contains m.unknown.name := by
      refine List.mem_filter.2 ⟨hxs, ?_⟩
      simp only [Option.isSome_some, Bool.true_and, List.contains_iff_mem]
      exact (touched_iff hlam hQf _).2 ⟨x, by simp, rfl⟩
    have honly : ∀ s ∈ (flatSites n.matchList).filter
        (fun (m, o) => o.isSome && (lam.map (·.2)).contains m.unknown.name), s = (x, some m0.unknown.name) := by
      rintro ⟨s1, s2⟩ hs
      obtain ⟨hs, hsel⟩ := List.mem_filter.1 hs
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hsel
      obtain ⟨q, hq, hqn⟩ := (touched_iff hlam hQf _).1 hsel.2
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with ⟨p, hp, rfl⟩ | hq | hq <;> try subst q
      · obtain ⟨mp, hmp, hu, -⟩ := walked_alike hn hW _ (hpre p hp)
        obtain ⟨-, rfl⟩ := Prod.mk.inj (sites_inj hn hs (top_mem_sites _ hmp) (by rw [hqn, hu]))
        simp at hsel
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (sites_inj hn hs (top_mem_sites _ hm0) (by rw [hqn, hmcu, hu0]))
        simp at hsel
      · exact sites_inj hn hs hxs hqn
    unfold flatCut
    rw [eq_singleton_of_nodup (hsnd'.filter _) hxin honly]
  rw [hcut, Option.bind_some]
  generalize hK : flatKeep (flatSites n.matchList) f.form (lam ++ γ) (some (m0.unknown.name, x.unknown.name)) = K
  generalize hp : flatPlan (levelKey n.matchList) (lam.map (·.2)) (some (m0.unknown.name, x.unknown.name)) K = p
  have hpL : p.levelCuts = (levelKey n.matchList).toList.map (·, m0.unknown.name) := by rw [← hp]; rfl
  have hpM : p.matchesBefore = lam.map (·.2) := by rw [← hp]; rfl
  have hpC : p.condCuts = [(m0.unknown.name, x.unknown.name)] := by rw [← hp]; rfl
  have hpB : p.condsBefore = K := by rw [← hp]; rfl
  -- What `K` keeps: the negative conditions of `m0` other than `x` the form accounts for.
  have hKt : ∀ t, [t] ∈ m0.negatives → (t.unknown.name ∈ K ↔ t ≠ x ∧ f.form.conds.any (fun d =>
      (bijections d.nodes (levelForm false id [] [t]).nodes).any fun lam' => fresh lam' (lam ++ γ) &&
        d.equiv (lam' ++ (lam ++ γ)) (levelForm false id [] [t])) = true) := fun t ht => by
    have hts := hsiteOf t ht
    rw [← hK]
    simp only [flatKeep, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨⟨t', o'⟩, ⟨hs, hsel⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (sites_inj hn hs hts he)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hsel
      exact ⟨fun h => hsel.1.2 (by rw [h]), hsel.2⟩
    · rintro ⟨hne, hF⟩
      refine ⟨_, ⟨hts, ?_⟩, rfl⟩
      simp only [beq_self_eq_true, Bool.true_and, hF, Bool.and_true, bne_iff_ne, ne_eq]
      exact fun he => hne (congrArg Prod.fst (sites_inj hn hts hxs he))
  refine flatCheck_of_covers hn hW (fun q hq => ?_) hQt hcf hcf' hγb hlam hfr heq fun W' hW' hW'm => ?_
  · obtain ⟨s, hs, hu, -⟩ := hsite q hq
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    rw [← hu]; exact sites_given hn s' hs'
  -- The writing the plan gives cuts the level at `m0`, and `m0` at `x`.
  have hWl : writeLevel p n.matchList = some W'.matchList := by
    obtain ⟨ms', hms', h⟩ := Option.bind_eq_some_iff.1 hW'
    obtain ⟨q', -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hms'
  obtain ⟨c, hc, hcm⟩ := List.getElem_of_mem hm0
  obtain ⟨k, hk⟩ : ∃ k, levelKey n.matchList = some k := by
    cases h : n.matchList with
    | nil => rw [h] at hm0; cases hm0
    | cons y ys => exact ⟨_, rfl⟩
  obtain ⟨A, w, B, hW'eq, hwu, hwc, hA⟩ := writeLevel_cut ((names_sublist _).nodup hnd) hc
    (by
      rw [hcm, Match.cuts, negativesOf_single (flatAt_flatMatch (hflat m0 hm0)).1]
      cases h : m0.negatives with
      | nil => rw [h] at hx0; cases hx0
      | cons => rfl)
    (by rw [hk, hpL, hk, hcm]; simp) hWl
  rw [hcm] at hwu hwc hA
  rw [hpM] at hA
  obtain ⟨a', b', hwcs, ha'⟩ := writeConditions_cut (flatAt_flatCondition (hflat m0 hm0))
    ((hc0 _).1 (Match.mem_negatives.1 hns)) rfl rfl
    (by rw [keys_flat (hflat m0 hm0)]; exact List.Pairwise.map _ (fun _ _ h he => h (Option.some.inj he)) (hdeclOf hnd hm0))
    (by rw [hpC]; simp [List.lookup]) hwc
  rw [hpB] at ha'
  have hAW : ∀ y ∈ A, walkedMatch y ∈ W'.matchList.map walkedMatch := fun y hy => by
    rw [hW'eq]; exact List.mem_map_of_mem (List.mem_append_left _ hy)
  have hwW' : w ∈ W'.matchList := by rw [hW'eq]; simp
  have hwf := writing_flatAt hn hW'm w hwW'
  have hcw : ∀ c, c ∈ w.conditions ↔ c ∈ m0.conditions := by
    obtain ⟨m'', hm'', hu, hc⟩ := writing_to hn hW'm w hwW'
    rw [fragment_same hn hm0 hm'' (by rw [← hwu, hu])]; exact hc
  have hneg : w.negatives = (Match.mk w.unknown a').negatives ++ [x] :: (Match.mk w.unknown b').negatives := by
    have := negatives_cut (u := w.unknown) (cs := m0.conditions) (a := a') (b := b') (x := x)
    rw [← hwcs, Match.eta] at this; exact this
  have haN : ∀ ns ∈ (Match.mk w.unknown a').negatives, ns ∈ w.negatives := fun ns h => by
    rw [hneg]; exact List.mem_append_left _ h
  refine ⟨_, (mem_levelFeeds fun q hq => flatAt_flatMatch (writing_flatAt hn hW'm q hq)).2
    (.inl ⟨A, w, B, _, [x], _, hW'eq, hneg, rfl⟩), ?_⟩
  rw [stopFeed_eq hxp]
  generalize hwc' : Match.mk w.unknown (w.conditions.filter (·.isPath) ++
    (Match.mk w.unknown a').negatives.map filterOf) = wc
  have hwcc : ∀ c, c ∈ wc.conditions ↔ c ∈ w.conditions ∧
      (c.isPath = true ∨ ∃ ns ∈ (Match.mk w.unknown a').negatives, c = .existential false ns) :=
    fun c => by subst hwc'; exact mem_cutConditions hwf haN
  have hwcu : wc.unknown = w.unknown := by subst hwc'; rfl
  have hsite' : ∀ q ∈ A.map walkedMatch ++ [wc, x], ∃ s ∈ flatSites n.matchList, s.1.unknown = q.unknown := by
    intro q hq
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with ⟨y, hy, rfl⟩ | hq | hq <;> try subst q
    · obtain ⟨my, hmy, hu, -⟩ := walked_alike hn hW'm _ (hAW y hy)
      exact ⟨_, top_mem_sites my hmy, hu.symm⟩
    · exact ⟨_, top_mem_sites m0 hm0, by rw [hwcu, hwu]⟩
    · exact ⟨_, hxs, rfl⟩
  refine ⟨⟨hQf, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩, fun q hq => ?_⟩
  · -- The covering feed is flat.
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with ⟨y, hy, rfl⟩ | hq | hq <;> try subst q
    · exact flatAt_of_alike hn (walked_alike hn hW'm _ (hAW y hy))
    · intro c hc; rw [hwcu]; exact hwf c ((hwcc c).1 hc).1
    · exact hxf
  · -- Each match of the feed is covered.
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with ⟨p, hp, rfl⟩ | hq | hq <;> try subst q
    · obtain ⟨mp, hmp, hu, hcp⟩ := walked_alike hn hW _ (hpre p hp)
      have hne : mp.unknown.name ≠ m0.unknown.name := fun he => hmpre p hp (by
        rw [show p.unknown = mp.unknown from hu, he, hu0])
      have htm : (lam.map (·.2)).contains mp.unknown.name = true :=
        List.contains_iff_mem.2 ((touched_iff hlam hQf _).2 ⟨walkedMatch p, List.mem_append_left _ (List.mem_map_of_mem hp), by rw [hu]⟩)
      obtain ⟨y, hy, hyu⟩ := List.mem_map.1 ((hA _).2 ⟨mp, hmp, rfl, hne, htm⟩)
      obtain ⟨my, hmy, hu', hcy⟩ := walked_alike hn hW'm _ (hAW y hy)
      have : my = mp := fragment_same hn hmy hmp (by rw [← hu', show (walkedMatch y).unknown = y.unknown from rfl, hyu])
      subst this
      exact ⟨walkedMatch y, List.mem_append_left _ (List.mem_map_of_mem hy), hyu.trans hu.symm, fun c h => (hcy c).2 ((hcp c).1 h)⟩
    · refine ⟨wc, by simp, by rw [hwcu, hwu, hmcu, hu0], fun c h => ?_⟩
      obtain ⟨hcm, hp | ⟨ns, hns', rfl⟩⟩ := (hmcc c).1 h
      · exact (hwcc c).2 ⟨(hcw c).2 ((hc0 c).1 hcm), .inl hp⟩
      · obtain ⟨t, rfl, -⟩ := hmf.negative (ha ns hns')
        have htx' := htx _ hns' t (List.mem_singleton_self _)
        refine (hwcc _).2 ⟨(hcw _).2 ((hc0 _).1 hcm), .inr ⟨[t], Match.mem_negatives.2 ((ha' _).2 ⟨(hc0 _).1 hcm, rfl,
          fun he => htx' (by cases he; rfl), ?_⟩), rfl⟩⟩
        simp only [Condition.key, levelKey, List.head?_cons, Option.map_some, Option.any_some, List.contains_iff_mem]
        exact (hKt t (Match.mem_negatives.2 ((hc0 _).1 hcm))).2 ⟨htx', keep_of_feed hQf heq (q := mc) (by simp) h⟩
    · exact ⟨x, by simp, rfl, fun _ h => h⟩
  · -- Each match of the covering feed is covered back, up to what `K` keeps.
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with ⟨y, hy, rfl⟩ | hq | hq <;> try subst q
    · obtain ⟨my, hmy, hu', hcy⟩ := walked_alike hn hW'm _ (hAW y hy)
      obtain ⟨m', hm', hu, hne, htm⟩ := (hA y.unknown).1 (List.mem_map_of_mem hy)
      have : my = m' := fragment_same hn hmy hm' (by rw [← hu', ← hu]; rfl)
      subst this
      obtain ⟨q, hq, hqn⟩ := (touched_iff hlam hQf _).1 (List.contains_iff_mem.1 htm)
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with ⟨p, hp, rfl⟩ | hq | hq <;> try subst q
      · obtain ⟨mp, hmp, hup, hcp⟩ := walked_alike hn hW _ (hpre p hp)
        have : mp = my := fragment_same hn hmp hmy (by rw [← hup, hqn])
        subst this
        exact ⟨walkedMatch p, List.mem_append_left _ (List.mem_map_of_mem hp), hup.trans hu'.symm, fun c h => .inl ((hcp c).2 ((hcy c).1 h))⟩
      · exact absurd (by rw [hqn, hmcu, hu0]) hne
      · obtain ⟨-, h⟩ := Prod.mk.inj (sites_inj hn (top_mem_sites _ hmy) hxs hqn); cases h
    · refine ⟨mc, by simp, by rw [hwcu, hwu, hmcu, hu0], fun c h => ?_⟩
      obtain ⟨hcm, hp | ⟨ns, hns', rfl⟩⟩ := (hwcc c).1 h
      · exact .inl ((hmcc c).2 ⟨(hc0 c).2 ((hcw c).1 hcm), .inl hp⟩)
      · obtain ⟨hn0, -, -, hkeep⟩ := (ha' _).1 (Match.mem_negatives.1 hns')
        obtain ⟨-, t, rfl, -⟩ := isFlat_existential (hflat m0 hm0 _ hn0)
        simp only [Condition.key, levelKey, List.head?_cons, Option.map_some, Option.any_some,
          List.contains_iff_mem] at hkeep
        exact .inr ⟨t, rfl, ((hKt t (Match.mem_negatives.2 hn0)).1 hkeep).2⟩
    · exact ⟨x, by simp, rfl, fun _ h => .inl h⟩
  · obtain ⟨s, hs, hu⟩ := hsite' q hq
    rw [← hu]; exact sites_given hn s hs

/-- **The search is complete in the fragment**: when some feed of a
connected writing corresponds to `f` under `γ`, the search does not say
none. -/
theorem flatSearch_complete {n f f' : Specification} {γ : List (Name × Name)} (hn : n.isSearchFragment = true)
    (hf' : f' ∈ writingFeedsOf n) (hγ : γ ∈ f.correspondences f') : flatSearch n f γ ≠ none := by
  obtain ⟨W, hWm, hf'W⟩ := List.mem_flatMap.1 hf'
  have hW := (List.mem_filter.1 hWm).1
  obtain ⟨Q, hQ, hQt, rfl⟩ := (mem_feeds_of_writing hn hW).1 hf'W
  obtain ⟨hcf, hcf'⟩ := canonical_of_correspondences hγ
  simp only [Specification.correspondences, hcf, hcf', Bool.and_self, ↓reduceIte, List.mem_filter, List.any_eq_true,
    Bool.and_eq_true] at hγ
  obtain ⟨hγb, lam, hlam, hfr, heq⟩ := hγ
  rcases (mem_levelFeeds fun q hq => flatAt_flatMatch (writing_flatAt hn hW q hq)).1 hQ with
    ⟨pre, m, post, a, ns, b, hms, hab, rfl⟩ | hk
  · exact flatSearch_stop hn hW hms hab rfl hQt hcf hcf' hγb hlam hfr heq
  · -- The feed stops at no negative condition: it walks every match.
    have hQe : Q = W.matchList.map walkedMatch := by simpa [walked_eq] using hk
    subst hQe
    have hQs := walked_alike hn hW
    have hQf : ∀ q ∈ W.matchList.map walkedMatch, FlatAt q := fun q hq => flatAt_of_alike hn (hQs q hq)
    refine flatSearch_of_sites hQf (fun q hq => ?_) hcf hγb hlam hfr heq ?_
    · obtain ⟨m, hm, hu, hc⟩ := hQs q hq
      exact ⟨m, List.mem_map.2 ⟨_, top_mem_sites m hm, rfl⟩, hu.symm, fun pc hpc => (hc _).1 hpc⟩
    · have hcut : flatCut (flatSites n.matchList) (lam.map (·.2)) = some none := by
        unfold flatCut
        rw [List.filter_eq_nil_iff.2 fun s hs hsel => ?_]
        obtain ⟨m', hm', h | ⟨t, ht, rfl⟩⟩ := mem_flatSites.1 hs
        · subst h; simp at hsel
        · simp only [Option.isSome_some, Bool.true_and, List.contains_iff_mem] at hsel
          obtain ⟨q, hq, hqn⟩ := (touched_iff hlam hQf _).1 hsel
          obtain ⟨m, hm, hu, -⟩ := hQs q hq
          have := sites_inj hn hs (top_mem_sites m hm) (by simp [hqn, hu])
          simp at this
      rw [hcut, Option.bind_some]
      refine flatCheck_of_covers hn hW (fun q hq => ?_) hQt hcf hcf' hγb hlam hfr heq
        fun W' _ hW' => ⟨W'.matchList.map walkedMatch, ?_, ?_, fun q hq => ?_⟩
      · obtain ⟨m, hm, hu, -⟩ := hQs q hq; rw [hu]; exact sites_given hn _ (top_mem_sites m hm)
      · exact (mem_levelFeeds fun q hq => flatAt_flatMatch (writing_flatAt hn hW' q hq)).2 (.inr (by simp [walked_eq]))
      · have hQs' := walked_alike hn hW'
        refine ⟨hQf, fun q hq => flatAt_of_alike hn (hQs' q hq), fun q hq => ?_, fun q' hq' => ?_⟩
        · obtain ⟨m, hm, hu, hc⟩ := hQs q hq
          obtain ⟨p', hp', hu', hc'⟩ := writing_from hn hW' m hm
          refine ⟨walkedMatch p', List.mem_map_of_mem hp', ?_, fun c h =>
            (mem_walkedMatch (writing_flatAt hn hW' p' hp')).2 ((hc' c).2 ((hc c).1 h))⟩
          show p'.unknown = q.unknown; rw [hu, hu']
        · obtain ⟨m, hm, hu, hc⟩ := hQs' q' hq'
          obtain ⟨p, hp, hu', hc'⟩ := writing_from hn hW m hm
          refine ⟨walkedMatch p, List.mem_map_of_mem hp, ?_, fun c h =>
            .inl ((mem_walkedMatch (writing_flatAt hn hW p hp)).2 ((hc' c).2 ((hc c).1 h)))⟩
          show p.unknown = q'.unknown; rw [hu, hu']
      · obtain ⟨m, hm, hu, -⟩ := walked_alike hn hW' q hq; rw [hu]; exact sites_given hn _ (top_mem_sites m hm)

/-! ## Deciding -/

/-- **In the fragment the search decides what the definition does.** -/
theorem flatCorresponds_iff {n f : Specification} {γ : List (Name × Name)} (hn : n.isSearchFragment = true) :
    n.flatCorresponds f γ = (writingFeedsOf n).any fun f' => (f.correspondences f').contains γ := by
  unfold Specification.flatCorresponds
  by_cases hd : ((writingFeedsOf n).any fun f' => (f.correspondences f').contains γ) = true
  · obtain ⟨f', hf', hc⟩ := List.any_eq_true.1 hd
    have hc := List.elem_iff.1 hc
    rw [hd, (canonical_of_correspondences hc).1, Bool.true_and]
    split
    · rfl
    · rfl
    · exact absurd ‹_› (flatSearch_complete hn hf' hc)
  · rw [Bool.not_eq_true] at hd
    rw [hd]
    split
    · obtain ⟨f', hf', hc⟩ := flatSearch_found ‹_›
      exact absurd (List.any_eq_true.2 ⟨f', hf', List.elem_iff.2 hc⟩) (by rw [hd]; simp)
    · exact Bool.and_false _
    · exact Bool.and_false _

/-- **The dispatch is the definition**: the correspondences
`Rule.correspondencesOf` finds, by the search for a rule in the fragment and
by the definition otherwise, are the definition's. -/
theorem Rule.correspondencesOf_eq (R : Rule) (f : Specification) :
    R.correspondencesOf f = R.writingCorrespondences f := by
  unfold Rule.correspondencesOf Rule.writingCorrespondences
  refine congrArg (List.filter · _) (funext fun γ => ?_)
  split
  · exact flatCorresponds_iff ‹_›
  · rfl

/-! ## For a rule -/

variable {R R' : Rule} {u : Option User} {g : Graph}

/-- **The correspondences found for a rule are the definition's**: the maps
of the feed's givens into the normal form's under which the feed corresponds
to a feed of a connected writing. -/
theorem Rule.mem_correspondencesOf {f : Specification} {γ : List (Name × Name)} :
    γ ∈ R.correspondencesOf f ↔ γ ∈ injections f.usedGiven R.share.normalize.given ∧
      ∃ f' ∈ R.writingFeeds, γ ∈ f.correspondences f' := by
  rw [Rule.correspondencesOf_eq, Rule.writingCorrespondences, List.mem_filter, List.any_eq_true]
  simp only [List.elem_iff]
  rfl

/-- **The search covers exactly what the definition covers over every
writing feed** (`Rule.writingFeeds`, not `Rule.feeds`). -/
theorem Rule.searchCovers_iff {f : Proof} : R.searchCovers u f g = true ↔
    ∃ γ ∈ injections f.spec.usedGiven R.share.normalize.given, (∃ f' ∈ R.writingFeeds, γ ∈ f.spec.correspondences f') ∧
      R.names g u (assignment γ (f.spec.bindGivens f.givens)) = true := by
  simp only [Rule.searchCovers, Rule.searchAssignments, List.any_map, List.any_eq_true, Function.comp_def,
    Rule.mem_correspondencesOf, and_assoc]

/-- **The search shares exactly what the definition shares over every
writing feed.** -/
theorem Rule.searchShares_iff {f : Specification} : R.searchShares f = true ↔
    ∃ γ ∈ injections f.usedGiven R.share.normalize.given, ∃ f' ∈ R.writingFeeds, γ ∈ f.correspondences f' := by
  simp only [Rule.searchShares, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff_exists_mem,
    Rule.mem_correspondencesOf]

theorem Rule.searchShares_sound {f : Specification} (h : R.searchShares f = true) :
    ∃ f' ∈ R.writingFeeds, f.equivalent f' = true :=
  let ⟨_, _, f', hf', hc⟩ := Rule.searchShares_iff.1 h
  ⟨f', hf', by simpa [Specification.equivalent] using List.ne_nil_of_mem hc⟩

/-- **T1 for the search: a feed it covers has its facts tupled.** -/
theorem searchCovers_tupled {P : Policy} (hR : R ∈ P.rules) {f : Proof} (hc : R.searchCovers u f g = true)
    {t : List FactId} (ht : t ∈ f.spec.tuples g (f.spec.bindGivens f.givens)) {x : FactId} (hx : x ∈ t) :
    P.Tupled g u x :=
  let ⟨_, _, ⟨_, hf', hγ⟩, hn⟩ := Rule.searchCovers_iff.1 hc
  tupled_of_corresponds hR hf' hγ (Rule.names_sound hn) ht hx

/-- The search reads only the rule's normal form, so it is the same for
every writing of the rule. -/
theorem Rule.correspondencesOf_normalize (hs : R.share.normalize = R'.share.normalize) :
    R.correspondencesOf = R'.correspondencesOf := by
  funext f; simp only [Rule.correspondencesOf, hs]

theorem Rule.searchCovers_normalize (hs : R.share.normalize = R'.share.normalize) (hu : R.user = R'.user) :
    R.searchCovers = R'.searchCovers := by
  funext u f g
  simp only [Rule.searchCovers, Rule.searchAssignments, Rule.correspondencesOf_normalize hs, Rule.names_normalize hs hu]

/-- **The search's decision is the same in every writing of the rules**
(`Policy.distributes_rewrite`, for the search). -/
theorem Policy.searchDistributes_rewrite {P : Policy} {f : Rule → Rule}
    (hf : ∀ R ∈ P.rules, (f R).share.normalize = R.share.normalize ∧ (f R).user = R.user) (u : Option User) (p : Proof)
    (g : Graph) : ({ P with rules := P.rules.map f } : Policy).searchDistributes u p g = P.searchDistributes u p g := by
  simp only [Policy.searchDistributes, List.any_map, Function.comp_def]
  exact congrArg (!p.feeds.isEmpty && ·) (all_congr_mem fun q _ => any_congr_mem fun R hR => by
    rw [Rule.searchCovers_normalize (hf R hR).1 (hf R hR).2])

end JinagaSpec
