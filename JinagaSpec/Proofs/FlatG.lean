import JinagaSpec.Proofs.FlatF

namespace JinagaSpec

/-! ## The fragment -/

/-- **What `Specification.isSearchFragment` checks.** -/
theorem isSearchFragment_iff {n : Specification} : n.isSearchFragment = true ↔
    (∀ m ∈ n.matchList, ∀ c ∈ m.conditions, c.isFlat m.unknown.name = true) ∧ n.projection.children = [] ∧
      (declaredMatches n.matchList).Nodup ∧ ∀ x ∈ declaredMatches n.matchList, x ∉ n.given.map (·.name) := by
  simp only [Specification.isSearchFragment, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff,
    decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, List.contains_iff_mem]
  simp only [and_assoc]

/-! ## A flat feed, match by match -/

/-- A match whose conditions are those of the fragment. -/
def FlatAt (q : Match) : Prop := ∀ c ∈ q.conditions, c.isFlat q.unknown.name = true

theorem flatAt_flatCondition {q : Match} (h : FlatAt q) : ∀ c ∈ q.conditions, FlatCondition c := fun c hc => by
  have := h c hc
  cases c with
  | path => exact .inl rfl
  | existential e ns =>
    obtain ⟨rfl, t, rfl, ht⟩ := isFlat_existential this
    exact .inr ⟨t, rfl, fun d hd => by obtain ⟨pc, rfl, -⟩ := ht d hd; rfl⟩

theorem flatAt_flatMatch {q : Match} (h : FlatAt q) : FlatMatch q := by
  have hc := flatAt_flatCondition h
  refine ⟨fun ms hms => ?_, fun ns hns => ?_⟩
  · rcases hc _ hms with h0 | ⟨x, h0, -⟩
    · cases h0
    · cases h0
  · obtain ⟨u, cs⟩ := q
    simp only [Match.negatives, List.mem_filterMap] at hns
    obtain ⟨c, hc', he⟩ := hns
    rcases hc c hc' with h0 | ⟨x, rfl, hx⟩
    · cases c <;> simp_all [Condition.isPath]
    · cases he; exact ⟨x, rfl, hx⟩

theorem mem_negatives {q : Match} {ns : List Match} : ns ∈ q.negatives ↔ .existential false ns ∈ q.conditions := by
  obtain ⟨u, cs⟩ := q
  simp only [Match.negatives, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, he⟩
    match c, he with
    | .existential false _, rfl => exact hc
  · intro h; exact ⟨_, h, rfl⟩

theorem filterOf_flat {q : Match} (h : FlatAt q) {ns : List Match} (hns : ns ∈ q.negatives) :
    filterOf ns = .existential false ns := by
  obtain ⟨x, rfl, hx⟩ := (flatAt_flatMatch h).2 ns hns
  rw [filterOf, level_single (PathNegative.noPositive hx)]
  obtain ⟨u, cs⟩ := x
  have hx' : ∀ c ∈ cs, c.isPath = true := hx
  simp only [Match.paths, List.filter_eq_self.2 hx']

theorem addLast_append_single (c : Condition) : ∀ (Q : List Match) (q : Match),
    addLast c (Q ++ [q]) = Q ++ [q.addCondition c]
  | [], _ => rfl
  | [_], _ => rfl
  | p :: p' :: Q, q => by
    rw [List.cons_append, List.cons_append, addLast, ← List.cons_append, addLast_append_single c (p' :: Q) q]; rfl

theorem addFilters_append_single : ∀ (negs : List (List Match)) (Q : List Match) (q : Match),
    addFilters negs (Q ++ [q]) = Q ++ [.mk q.unknown (q.conditions ++ negs.map filterOf)]
  | [], Q, ⟨u, cs⟩ => by simp [addFilters]
  | ns :: negs, Q, ⟨u, cs⟩ => by
    rw [show addFilters (ns :: negs) (Q ++ [.mk u cs]) = addFilters negs (addLast (filterOf ns) (Q ++ [.mk u cs]))
      from rfl, addLast_append_single, Match.addCondition, addFilters_append_single]
    simp

/-- A match as a feed walks it: its path conditions, then each of its negative
conditions as a filter. -/
def walkedMatch (q : Match) : Match := .mk q.unknown (q.conditions.filter (·.isPath) ++ q.negatives.map filterOf)

theorem walked_eq : ∀ (P ms : List Match), walked P ms = P ++ ms.map walkedMatch
  | P, [] => by simp [walked]
  | P, ⟨u, cs⟩ :: ms => by
    rw [walked, addFilters_append_single, walked_eq]
    simp [walkedMatch, Match.paths]

/-- The conditions of a flat match's filtered prefix: its path conditions and
the negative conditions `a`. -/
theorem mem_cutConditions {q : Match} (h : FlatAt q) {a : List (List Match)} (ha : ∀ ns ∈ a, ns ∈ q.negatives)
    {c : Condition} : c ∈ q.conditions.filter (·.isPath) ++ a.map filterOf ↔
      c ∈ q.conditions ∧ (c.isPath = true ∨ ∃ ns ∈ a, c = .existential false ns) := by
  simp only [List.mem_append, List.mem_filter, List.mem_map]
  constructor
  · rintro (⟨hc, hp⟩ | ⟨ns, hns, rfl⟩)
    · exact ⟨hc, .inl hp⟩
    · rw [filterOf_flat h (ha ns hns)]
      exact ⟨mem_negatives.1 (ha ns hns), .inr ⟨ns, hns, rfl⟩⟩
  · rintro ⟨hc, hp | ⟨ns, hns, rfl⟩⟩
    · exact .inl ⟨hc, hp⟩
    · exact .inr ⟨ns, hns, filterOf_flat h (ha ns hns)⟩

theorem mem_walkedMatch {q : Match} (h : FlatAt q) {c : Condition} : c ∈ (walkedMatch q).conditions ↔ c ∈ q.conditions := by
  rw [walkedMatch, Match.conditions, mem_cutConditions h fun _ => id]
  refine ⟨And.left, fun hc => ⟨hc, ?_⟩⟩
  cases c with
  | path => exact .inl rfl
  | existential e ns =>
    obtain ⟨rfl, -⟩ := isFlat_existential (h _ hc)
    exact .inr ⟨ns, mem_negatives.2 hc, rfl⟩

/-! ## The feeds of a writing of the fragment -/

theorem componentWritings_noChildren : ∀ {cs : List Component},
    (cs.filterMap fun | .specification _ ms p => some (ms, p) | .fact .. | .field .. | .hash .. => none) = [] →
    componentWritings cs = [cs]
  | [], _ => by simp [componentWritings]
  | .specification .. :: _, h => by simp at h
  | .fact .. :: cs, h | .field .. :: cs, h | .hash .. :: cs, h => by
    simp [componentWritings, componentWritings_noChildren (by simpa using h)]

theorem children_of_projectionWriting {p p' : Projection} (h : p.children = []) (hp : p' ∈ projectionWritings p) :
    p' = p := by
  cases p with
  | fact l => simpa [projectionWritings] using hp
  | composite cs =>
    rw [projectionWritings, componentWritings_noChildren h] at hp
    simpa using hp

theorem projectionFeeds_noChildren {p : Projection} (h : p.children = []) (P : List Match) : projectionFeeds p P = [P] := by
  rw [projectionFeeds]; simp [h]

theorem declaredMatches_eq : ∀ ms : List Match,
    declaredMatches ms = ms.flatMap fun m => m.unknown.name :: declaredConditions m.conditions
  | [] => by simp [declaredMatches]
  | ⟨_, _⟩ :: ms => by simp [declaredMatches, declaredMatches_eq ms]

theorem declaredConditions_eq : ∀ cs : List Condition, declaredConditions cs = cs.flatMap fun
    | .path _ => []
    | .existential _ ms => declaredMatches ms
  | [] => by simp [declaredConditions]
  | .path _ :: cs => by simp [declaredConditions, declaredConditions_eq cs]
  | .existential _ _ :: cs => by simp [declaredConditions, declaredConditions_eq cs]

theorem Pointwise.flatMap_perm {α β γ : Type} {R : α → β → Prop} {f : α → List γ} {g : β → List γ}
    (hfg : ∀ a b, R a b → (f a).Perm (g b)) : ∀ {l : List α} {l' : List β}, Pointwise R l l' → (l.flatMap f).Perm (l'.flatMap g)
  | _, _, .nil => .nil
  | _, _, .cons h t => by simpa using (hfg _ _ h).append (Pointwise.flatMap_perm hfg t)

/-- What a writing of the fragment keeps. -/
theorem writing_fragment {n W : Specification} (hn : n.isSearchFragment = true) (hW : W ∈ writingsOf n) :
    W.given = n.given ∧ W.projection = n.projection ∧ isWellFormedDeep W = true ∧
      (declaredMatches W.matchList).Perm (declaredMatches n.matchList) ∧
      (∀ q ∈ W.matchList, ∃ m ∈ n.matchList, q.unknown = m.unknown ∧ q.conditions.Perm m.conditions) ∧
      ∀ m ∈ n.matchList, ∃ q ∈ W.matchList, q.unknown = m.unknown ∧ q.conditions.Perm m.conditions := by
  obtain ⟨hflat, hch, -, -⟩ := isSearchFragment_iff.1 hn
  obtain ⟨hg, hp, hwf, msP, hperm, hpw⟩ := writing_flat (fun m hm => flatAt_flatCondition (hflat m hm)) hW
  refine ⟨hg, children_of_projectionWriting hch hp, hwf, ?_, fun q hq => ?_, fun m hm => ?_⟩
  · rw [declaredMatches_eq, declaredMatches_eq]
    refine (hpw.flatMap_perm fun w m ⟨hu, hc⟩ => ?_).trans (hperm.flatMap_right _)
    rw [hu, declaredConditions_eq, declaredConditions_eq]
    exact (hc.flatMap_right _).cons _
  · obtain ⟨m, hm, hr⟩ := hpw.exists_mem.1 q hq
    exact ⟨m, hperm.subset hm, hr⟩
  · obtain ⟨q, hq, hr⟩ := hpw.exists_mem.2 m (hperm.symm.subset hm)
    exact ⟨q, hq, hr⟩

/-- **The feeds of a writing of the fragment**: each of the partial feeds of
its level, as a feed of its givens, that walks a successor edge. -/
theorem mem_feeds_of_writing {n W f : Specification} (hn : n.isSearchFragment = true) (hW : W ∈ writingsOf n) :
    f ∈ W.feeds ↔ ∃ Q ∈ levelFeeds (fun P => [P]) [] W.matchList,
      traversesSuccessors (asFeed W.given Q) = true ∧ f = asFeed W.given Q := by
  obtain ⟨-, hch, hnd, -⟩ := isSearchFragment_iff.1 hn
  obtain ⟨-, hp, hwf, hdecl, -, -⟩ := writing_fragment hn hW
  have hpaths : W.projection.paths = [([], W.projection)] := by
    rw [Projection.paths, hp]; simp [hch]
  have hself : withDistinctLabels W = W := by
    refine withDistinctLabels_eq_self_of_wellFormed ((isWellFormedDeep_iff W).1 hwf) fun d hd => ?_
    simp only [Specification.descendants, hpaths, List.map_cons, List.map_nil, List.mem_singleton] at hd
    subst hd
    simpa [DistinctLabels] using hdecl.nodup_iff.2 hnd
  have hfeeds : levelFeeds (projectionFeeds W.projection) [] W.matchList = levelFeeds (fun P => [P]) [] W.matchList := by
    rw [hp]; exact congrArg (levelFeeds · [] W.matchList) (funext (projectionFeeds_noChildren hch))
  rw [Specification.feeds, hself, buildFeeds, hfeeds, feedsOf]
  simp only [List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨Q, hQ, rfl⟩, ht⟩; exact ⟨Q, hQ, ht, rfl⟩
  · rintro ⟨Q, hQ, ht, rfl⟩; exact ⟨⟨Q, hQ, rfl⟩, ht⟩

/-! ## The givens a flat feed uses -/

theorem freeIn_toOwner {u x : Name} : ∀ {inner : List Name} {cs : List Condition},
    (∀ d ∈ cs, ∃ pc, d = .path pc ∧ pc.labelRight = u) → x ∈ freeInConditions inner cs → x = u
  | _, [], _, h => by simp [freeInConditions] at h
  | inner, .path pc :: cs, hcs, h => by
    obtain ⟨pc', he, hu⟩ := hcs _ (List.mem_cons_self ..)
    cases he
    rw [freeInConditions, List.mem_append] at h
    rcases h with h | h
    · split at h
      · cases h
      · rw [List.mem_singleton.1 h, hu]
    · exact freeIn_toOwner (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) h
  | _, .existential .. :: _, hcs, _ => by
    obtain ⟨_, he, -⟩ := hcs _ (List.mem_cons_self ..); cases he

theorem mem_freeInConditions_flat {u x : Name} (hux : u ≠ x) : ∀ {cs : List Condition},
    (∀ c ∈ cs, c.isFlat u = true) → (x ∈ freeInConditions [] cs ↔ ∃ pc, .path pc ∈ cs ∧ pc.labelRight = x)
  | [], _ => by simp [freeInConditions]
  | .path pc :: cs, h => by
    rw [freeInConditions, List.mem_append, mem_freeInConditions_flat hux fun c hc => h c (List.mem_cons_of_mem _ hc)]
    simp [eq_comm]
  | .existential e ns :: cs, h => by
    rw [freeInConditions, List.mem_append, mem_freeInConditions_flat hux fun c hc => h c (List.mem_cons_of_mem _ hc)]
    obtain ⟨rfl, t, rfl, ht⟩ := isFlat_existential (h _ (List.mem_cons_self ..))
    have : x ∉ freeInMatches ([] ++ [t].map (·.unknown.name)) [t] := fun hx => by
      obtain ⟨tu, tcs⟩ := t
      rw [freeInMatches, freeInMatches, List.append_nil] at hx
      exact hux (freeIn_toOwner (fun d hd => let ⟨pc, he, _, hu⟩ := ht d hd; ⟨pc, he, hu⟩) hx).symm
    simp only [this, false_or, List.mem_cons, reduceCtorEq]

theorem mem_freeInMatches_flat {x : Name} : ∀ {Q : List Match}, (∀ q ∈ Q, FlatAt q) → (∀ q ∈ Q, q.unknown.name ≠ x) →
    (x ∈ freeInMatches [] Q ↔ ∃ q ∈ Q, ∃ pc, .path pc ∈ q.conditions ∧ pc.labelRight = x)
  | [], _, _ => by simp [freeInMatches]
  | ⟨u, cs⟩ :: Q, hQ, hx => by
    rw [freeInMatches, List.mem_append, mem_freeInConditions_flat (cs := cs) (hx _ (List.mem_cons_self ..)) (hQ _ (List.mem_cons_self ..)),
      mem_freeInMatches_flat (fun q hq => hQ q (List.mem_cons_of_mem _ hq)) (fun q hq => hx q (List.mem_cons_of_mem _ hq))]
    simp

/-- The path conditions of two lists of matches name the same labels. -/
def SamePathLabels (Q Q' : List Match) : Prop :=
  ∀ x, (∃ q ∈ Q, ∃ pc, .path pc ∈ q.conditions ∧ pc.labelRight = x) ↔ (∃ q ∈ Q', ∃ pc, .path pc ∈ q.conditions ∧ pc.labelRight = x)

theorem usedGivens_eq {G : List Label} {Q Q' : List Match} (hQ : ∀ q ∈ Q, FlatAt q) (hQ' : ∀ q ∈ Q', FlatAt q)
    (hG : ∀ q ∈ Q ++ Q', ∀ l ∈ G, q.unknown.name ≠ l.name) (h : SamePathLabels Q Q') : usedGivens G Q = usedGivens G Q' := by
  unfold usedGivens
  refine List.filter_congr fun l hl => ?_
  have e1 := mem_freeInMatches_flat hQ fun q hq => hG q (List.mem_append_left _ hq) l hl
  have e2 := mem_freeInMatches_flat hQ' fun q hq => hG q (List.mem_append_right _ hq) l hl
  apply Bool.eq_iff_iff.2
  rw [List.contains_iff_mem, List.contains_iff_mem, e1, e2]
  exact h l.name

/-! ## A feed that covers another corresponds where it does -/

/-- The matches of `Q'` cover those of `Q`, up to negative conditions the
form `F` accounts for under `π`. -/
structure FlatCovers (F : Form) (π : List (Name × Name)) (Q Q' : List Match) : Prop where
  flat : ∀ q ∈ Q, FlatAt q
  flat' : ∀ q ∈ Q', FlatAt q
  to : ∀ q ∈ Q, ∃ q' ∈ Q', q'.unknown = q.unknown ∧ ∀ c ∈ q.conditions, c ∈ q'.conditions
  back : ∀ q' ∈ Q', ∃ q ∈ Q, q.unknown = q'.unknown ∧ ∀ c ∈ q'.conditions, c ∈ q.conditions ∨
    ∃ t, c = .existential false [t] ∧ F.conds.any (fun d => (bijections d.nodes (levelForm false id [] [t]).nodes).any
      fun lam => fresh lam π && d.equiv (lam ++ π) (levelForm false id [] [t])) = true

theorem FlatCovers.samePathLabels {F π Q Q'} (h : FlatCovers F π Q Q') : SamePathLabels Q Q' := fun x => by
  constructor
  · rintro ⟨q, hq, pc, hpc, rfl⟩
    obtain ⟨q', hq', -, hc⟩ := h.to q hq
    exact ⟨q', hq', pc, hc _ hpc, rfl⟩
  · rintro ⟨q', hq', pc, hpc, rfl⟩
    obtain ⟨q, hq, -, hc⟩ := h.back q' hq'
    rcases hc _ hpc with hc | ⟨t, ht, -⟩
    · exact ⟨q, hq, pc, hc, rfl⟩
    · cases ht

theorem FlatCovers.traverses {F π Q Q'} (h : FlatCovers F π Q Q') {G G' : List Label}
    (ht : traversesSuccessors (asFeed G Q) = true) : traversesSuccessors (asFeed G' Q') = true := by
  simp only [traversesSuccessors, asFeed, List.any_eq_true] at ht ⊢
  obtain ⟨q, hq, c, hc, hp⟩ := ht
  obtain ⟨q', hq', -, hcs⟩ := h.to q hq
  exact ⟨q', hq', c, hcs c hc, hp⟩

theorem FlatCovers.unknowns {F π Q Q'} (h : FlatCovers F π Q Q') (l : Label) :
    (∃ q ∈ Q, l = q.unknown) ↔ ∃ q ∈ Q', l = q.unknown := by
  constructor
  · rintro ⟨q, hq, rfl⟩; obtain ⟨q', hq', hu, -⟩ := h.to q hq; exact ⟨q', hq', hu.symm⟩
  · rintro ⟨q', hq', rfl⟩; obtain ⟨q, hq, hu, -⟩ := h.back q' hq'; exact ⟨q, hq, hu.symm⟩

/-- **A feed that covers one that corresponds corresponds**, under the same
correspondence and bijection of nodes. -/
theorem correspondsUnder_of_covers {f : Specification} {G : List Label} {Q Q' : List Match}
    {γ lam : List (Name × Name)} (hcov : FlatCovers f.form (lam ++ γ) Q Q')
    (hG : ∀ q ∈ Q ++ Q', ∀ l ∈ G, q.unknown.name ≠ l.name)
    (hc : f.canonical = true) (hc0 : (asFeed G Q).canonical = true) (hc' : (asFeed G Q').canonical = true)
    (hγ : γ ∈ bijections f.usedGiven (asFeed G Q).usedGiven) (hlam : lam ∈ bijections f.form.nodes (asFeed G Q).form.nodes)
    (hfr : fresh lam γ = true) (heq : f.form.equiv (lam ++ γ) (asFeed G Q).form = true) :
    f.correspondsUnder (asFeed G Q') γ lam = true := by
  have hsub : ∀ q ∈ Q ++ Q', ∀ l ∈ usedGivens G Q', q.unknown.name ≠ l.name :=
    fun q hq l hl => hG q hq l (List.mem_filter.1 hl).1
  have hU : (asFeed G Q).usedGiven = (asFeed G Q').usedGiven := by
    simp only [Specification.usedGiven, asFeed]
    rw [usedGivens_eq hcov.flat hcov.flat' hG hcov.samePathLabels,
      usedGivens_eq hcov.flat hcov.flat' hsub hcov.samePathLabels]
  have hnodes : ∀ (Q : List Match), (asFeed G Q).canonical = true → (asFeed G Q).form.nodes.Nodup := fun Q h => by
    have := levelNodes_nodup (rep := id) (canonical_spec h).2.1
    rw [Specification.form, levelForm]
    exact List.Pairwise.of_map (·.name) (fun _ _ hn he => hn (congrArg (·.name) he)) this
  have hr : ∀ (Q : List Match), (∀ q ∈ Q, FlatAt q) → ∀ m ∈ Q, ∀ pc, Condition.path pc ∈ m.conditions →
      pc.hasRoles = true := fun Q hQ m hm pc hpc => isFlat_path (hQ m hm _ hpc)
  have hperm : (asFeed G Q).form.nodes.Perm (asFeed G Q').form.nodes := by
    refine (List.perm_ext_iff_of_nodup (hnodes Q hc0) (hnodes Q' hc')).2 fun l => ?_
    simp only [Specification.form, asFeed]
    rw [(levelForm_noEq (equalities_nil (hr Q hcov.flat)) (hr Q hcov.flat)).1,
      (levelForm_noEq (equalities_nil (hr Q' hcov.flat')) (hr Q' hcov.flat')).1]
    exact hcov.unknowns l
  have := equiv_of_cover hcov.flat hcov.flat' hcov.to hcov.back (G := (asFeed G Q).usedGiven) heq
  rw [hU] at this
  rw [Specification.correspondsUnder, hc, hc', hfr, isBijection_of_mem (hU ▸ hγ),
    isBijection_of_mem (bijections_perm hlam hperm)]
  exact this

end JinagaSpec
