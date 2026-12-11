import JinagaSpec.PlaceGivens
import JinagaSpec.Proofs.Place
import JinagaSpec.Proofs.GivenConditions
import JinagaSpec.Proofs.ContentCache

/-!
# Placement onto the givens reads what the specification reads (T14)

`placeGivens_read`: on a graph that holds each fact once, the placed
specification reads the same rows, in the same order and with the same
multiplicity; `placeGivens_mem_read`: the same set of rows on any graph.
`placeGivens_readsOf` and `placeGivens_reads`: the same, with child
specifications, when every descendant is well formed. That every descendant
of the placed specification is well formed is not proved here
(`wellFormed_place`, `Proofs/Place.lean`, gives the top level of `place`).

`place` keeps the list of solutions (`evalMatches_placeLevel`,
`Proofs/Place.lean`), and a condition that names only givens is a test of
the givens (`evalMatches_strip`). A gate has one solution for each copy of
its given's fact while its conditions hold, binding only its fresh label
(`evalMatches_gate`), and binding a label no match names changes nothing they
read (`evalMatches_bind_fresh`). So the gates repeat the whole list of
solutions `n` times (`evalMatches_liftGivens`), once when the graph holds
each fact once. A replica's store holds each fact once
(`Replicator.run_nodup`), so on every store a history builds the placed read
is the read as written, as a list (`Replicator.placeGivens_read`,
`Replicator.placeGivens_readsOf`). On a graph that holds a fact twice, which
no history builds, only the sets are kept (`doubledGiven` in
`CheckFeeds.lean`).
-/
namespace JinagaSpec

variable {G : Graph}

/-! ## Binding a label no match names -/

section Fresh
variable {x : Name} (v : FactId)

mutual
  /-- **Binding a label the matches never name, nor declare, binds it in each
  solution and changes nothing else.** -/
  theorem evalMatches_bind_fresh : ∀ (ms : List Match) (env : Env),
      x ∉ usedInMatches ms → x ∉ declaredInMatches ms →
      evalMatches G (env.bind x v) ms = (evalMatches G env ms).map (·.bind x v)
    | [], _, _, _ => by simp [evalMatches]
    | .mk u cs :: rest, env, hu, hd => by
      simp only [usedInMatches, declaredInMatches, List.mem_append, List.mem_cons, not_or] at hu hd
      simp only [evalMatches, List.map_flatMap]
      refine flatMap_congr fun f _ => ?_
      rw [Env.bind_comm hd.1.1 v f.id, allHold_bind_fresh cs _ u.name hd.1.1 hu.1 hd.1.2]
      split
      · exact evalMatches_bind_fresh rest _ hu.2 hd.2
      · rfl

  theorem allHold_bind_fresh : ∀ (cs : List Condition) (env : Env) (u : Name), x ≠ u →
      x ∉ usedInConditions cs → x ∉ declaredInConditions cs →
      allHold G (env.bind x v) u cs = allHold G env u cs
    | [], _, _, _, _, _ => rfl
    | c :: cs, env, u, hxu, hu, hd => by
      simp only [usedInConditions, declaredInConditions, List.mem_append, not_or] at hu hd
      simp only [allHold, holds_bind_fresh c env u hxu hu.1 hd.1, allHold_bind_fresh cs env u hxu hu.2 hd.2]

  theorem holds_bind_fresh : ∀ (c : Condition) (env : Env) (u : Name), x ≠ u →
      x ∉ usedInCondition c → x ∉ declaredInCondition c → holds G (env.bind x v) u c = holds G env u c
    | .path pc, env, u, hxu, hu, _ => by
      simp only [usedInCondition, List.mem_singleton] at hu
      simp [holds, PathCondition.holds, Env.bind, Ne.symm hxu, Ne.symm hu]
    | .existential e ms, env, _, _, hu, hd => by
      simp only [holds, evalMatches_bind_fresh ms env hu hd, List.isEmpty_map]
end

/-- A child specification's matches and projection name only labels its parent's projection names. -/
theorem allLabels_child {p : Projection} {c : List Match × Projection} (hc : c ∈ p.children) {y : Name}
    (h : y ∈ declaredInMatches c.1 ∨ y ∈ usedInMatches c.1 ∨ y ∈ c.2.allLabels) : y ∈ p.allLabels := by
  cases p with
  | fact => simp [Projection.children] at hc
  | composite cs =>
    simp only [Projection.children, Projection.allLabels] at hc ⊢
    induction cs with
    | nil => simp at hc
    | cons d cs ih =>
      simp only [Component.allLabelsList, List.mem_append]
      cases d with
      | specification n ms q =>
        simp only [List.filterMap_cons, List.mem_cons] at hc
        rcases hc with rfl | hc
        · simp only [Component.allLabels, List.mem_append]; exact .inl (by rcases h with h | h | h <;> simp [h])
        · exact .inr (ih hc)
      | _ => exact .inr (ih (by simpa using hc))

/-- **Binding a label the projection never names changes none of its results**, at any depth. -/
theorem resultsAt_bind_fresh : ∀ (p : Projection) (σ : Env), x ∉ p.allLabels →
    p.resultsAt G (σ.bind x v) = p.resultsAt G σ
  | p, σ, hx => by
    rw [resultsAt_eq, resultsAt_eq]
    congr 1
    · exact List.map_congr_left fun l hl => by
        simp only [Env.bind, ite_eq_right_iff]; intro h; exact absurd (h ▸ Projection.labels_sub_allLabels _ l hl) hx
    · refine List.map_congr_left fun c hc => ?_
      rw [evalMatches_bind_fresh v c.1 σ (fun h => hx (allLabels_child hc (.inr (.inl h))))
        (fun h => hx (allLabels_child hc (.inl h))), List.map_map]
      exact List.map_congr_left fun τ _ => resultsAt_bind_fresh c.2 τ fun h => hx (allLabels_child hc (.inr (.inr h)))
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

end Fresh

/-! ## A condition that names only givens tests the givens -/

/-- An existential condition reads the same on two environments that agree on
a scope it is in. -/
theorem holds_existential_agree {S : List Name} {e : Bool} {cms : List Match} (hs : ScopedMatches S cms)
    {σ τ : Env} (hag : Agree S σ τ) (u v : Name) :
    holds G σ u (.existential e cms) = holds G τ v (.existential e cms) := by
  have h1 := evalMatches_agree G cms S σ τ hs hag
  have h2 := evalMatches_agree G cms S τ σ hs hag.symm
  have : (evalMatches G σ cms).isEmpty = (evalMatches G τ cms).isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem,
      List.eq_nil_iff_forall_not_mem]
    exact ⟨fun h a ha => let ⟨b, hb, _⟩ := h2 a ha; h b hb, fun h a ha => let ⟨b, hb, _⟩ := h1 a ha; h b hb⟩
  simp [holds, this]

/-- The level with only the conditions `p` keeps on each match. -/
def keepConditions (p : Condition → Bool) (L : List Match) : List Match :=
  L.map fun m => .mk m.unknown (m.conditions.filter p)

theorem keepConditions_scoped (p : Condition → Bool) :
    ∀ {L : List Match} {S : List Name}, ScopedMatches S L → WellNamedMatches S L →
      ScopedMatches S (keepConditions p L) ∧ WellNamedMatches S (keepConditions p L)
  | [], _, _, _ => ⟨trivial, trivial⟩
  | .mk u cs :: rest, S, ⟨h1, h2⟩, ⟨w0, w1, w2, w3⟩ => by
    obtain ⟨r1, r2⟩ := keepConditions_scoped p h2 w3
    refine ⟨⟨(scopedConditions_iff _).mpr fun c hc => (scopedConditions_iff _).mp h1 c (List.mem_filter.mp hc).1, r1⟩,
      ⟨w0, w1, (wellNamedConditions_iff _).mpr fun c hc => (wellNamedConditions_iff _).mp w2 c (List.mem_filter.mp hc).1, r2⟩⟩

/-- **Conditions that name no match of a level, only its scope `S`, test the
scope**: the level reads its solutions without them while they hold, and none
otherwise. `p` keeps the others, and every path condition. -/
theorem evalMatches_strip {L : List Match} {S : List Name} (hs : ScopedMatches S L) (hw : WellNamedMatches S L)
    (p : Condition → Bool) (hp : ∀ c, c.isPath → p c)
    (hfree : ∀ c ∈ movable L, p c = false → ∀ m ∈ L, c.freeLabels.contains m.unknown.name = false)
    (env : Env) :
    evalMatches G env L = if ((movable L).filter (!p ·)).all (holds G env "") then
      evalMatches G env (keepConditions p L) else [] := by
  obtain ⟨hs', hw'⟩ := keepConditions_scoped p hs hw
  have hpaths : (keepConditions p L).map Match.paths = L.map Match.paths := by
    simp only [keepConditions, List.map_map]
    refine List.map_congr_left fun m _ => ?_
    obtain ⟨u, cs⟩ := m
    simp only [Function.comp, Match.paths, Match.unknown_mk, Match.conditions_mk, List.filter_filter]
    congr 2; funext c; cases h : c.isPath <;> simp [h, hp c]
  have hmov : ∀ c, c ∈ movable (keepConditions p L) ↔ c ∈ (movable L).filter p := fun c => by
    simp only [movable, keepConditions, List.mem_flatMap, List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, hc, hnp⟩
      obtain ⟨hc, hpc⟩ := List.mem_filter.mp hc
      exact ⟨⟨m, hm, hc, hnp⟩, hpc⟩
    · rintro ⟨⟨m, hm, hc, hnp⟩, hpc⟩; exact ⟨_, ⟨m, hm, rfl⟩, List.mem_filter.mpr ⟨hc, hpc⟩, hnp⟩
  -- At a solution of the paths, a dropped condition reads what it reads at `env`.
  have hsi := allAt_iff.mp (scopedMatches_allAt.mp hs)
  have hwi := allAt_iff.mp (wellNamedMatches_allAt.mp hw)
  have hconst : ∀ σ ∈ evalMatches G env (L.map Match.paths), ∀ c ∈ (movable L).filter (!p ·),
      holds G σ "" c = holds G env "" c := by
    intro σ hσ c hc
    obtain ⟨hc, hpc⟩ := List.mem_filter.mp hc
    obtain ⟨m, hm, hcm⟩ := List.mem_flatMap.mp hc
    obtain ⟨hcm, hnp⟩ := List.mem_filter.mp hcm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    cases c with
    | path => simp [Condition.isPath] at hnp
    | existential e b =>
      have hsb : ScopedMatches _ b := (scopedConditions_iff _).mp (hsi j hj) _ hcm
      have hwb : WellNamedMatches _ b := (wellNamedConditions_iff _).mp (hwi j hj).2.2 _ hcm
      have hS : ScopedMatches S b := scopedMatches_restrict b _ S (b.map (·.unknown.name)) hsb hwb fun x hx h => by
        rcases h with h | h
        · rcases (mem_inner hj).mp hx with hS | ⟨k, hk, -, rfl⟩
          · exact hS
          · have := hfree _ hc (by simpa using hpc) _ (List.getElem_mem hk)
            simp [Condition.freeLabels, h] at this
        · exact absurd hx (wellNamed_names_notin hwb x h)
      refine holds_existential_agree hS (fun x hx => ?_) "" ""
      exact evalMatches_frame hσ x fun h => wellNamed_names_notin hw x (by rw [← names, names_paths] at h; exact h) hx
  rw [evalMatches_paths_filter _ S env hs hw, evalMatches_paths_filter _ S env hs' hw', hpaths]
  have hsplit : ∀ σ, (movable L).all (holds G σ "") =
      (((movable L).filter p).all (holds G σ "") && ((movable L).filter (!p ·)).all (holds G σ "")) :=
    fun σ => all_filter_split _ p _
  rw [List.filter_congr fun σ hσ => by
    rw [hsplit σ, all_congr_mem (hconst σ hσ), ← all_congr_iff (holds G σ "") hmov]]
  cases ((movable L).filter (!p ·)).all (holds G env "") <;> simp

/-! ## A gate tests the givens -/

/-- An existential condition reads the same with a label it never names bound. -/
theorem holds_existential_bind_fresh {x : Name} {c : Condition} (hc : c.isPath = false)
    (hu : x ∉ usedInCondition c) (hd : x ∉ declaredInCondition c) (env : Env) (v : FactId) (u u' : Name) :
    holds G (env.bind x v) u c = holds G env u' c := by
  cases c with
  | path => simp [Condition.isPath] at hc
  | existential e ms => simp [holds, evalMatches_bind_fresh v ms env hu hd]

/-- `n` copies of `X`, one after another. -/
theorem flatMap_eq_replicate {α β : Type} {X : List β} : ∀ {L : List α} {F : α → List β}, (∀ a ∈ L, F a = X) →
    L.flatMap F = (List.replicate L.length X).flatten
  | [], _, _ => rfl
  | a :: L, F, h => by
    rw [List.flatMap_cons, h a List.mem_cons_self, flatMap_eq_replicate fun b hb => h b (.tail _ hb)]; rfl

theorem flatten_replicate_flatten {α : Type} (X : List α) (m n : Nat) :
    (List.replicate m (List.replicate n X).flatten).flatten = (List.replicate (m * n) X).flatten := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm, ← List.replicate_append_replicate,
      List.flatten_append]

theorem mem_flatten_replicate {α : Type} {X : List α} {n : Nat} (hn : 0 < n) {a : α} :
    a ∈ (List.replicate n X).flatten ↔ a ∈ X := by
  simp only [List.mem_flatten, List.mem_replicate]
  exact ⟨fun ⟨_, ⟨_, h⟩, ha⟩ => h ▸ ha, fun ha => ⟨X, ⟨by omega, rfl⟩, ha⟩⟩

/-- **A gate repeats its solutions while its conditions hold, and has none
otherwise**: once for each copy of the given's fact the graph holds, so once
on a graph that holds each fact once. It binds only its own label, to the
given's fact. -/
theorem evalMatches_gate {x : Name} {l : Label} {cs : List Condition} {rest : List Match} {env : Env}
    {id : FactId} (hid : env l.name = some id) {f : Fact} (hf : G.factOf id = some f)
    (hft : f.type = l.type) (hxl : x ≠ l.name) (hcs : ∀ c ∈ cs, c.isPath = false)
    (hxc : x ∉ usedInConditions cs) (hxcd : x ∉ declaredInConditions cs)
    (hxr : x ∉ usedInMatches rest) (hxrd : x ∉ declaredInMatches rest) :
    ∃ n, 0 < n ∧ ((G.map (·.id)).Nodup → n = 1) ∧ evalMatches G env (gateMatch x l cs :: rest) =
      if cs.all (holds G env "") then (List.replicate n ((evalMatches G env rest).map (·.bind x id))).flatten else [] := by
  have hfid : f.id = id := by simpa using List.find?_some hf
  have hc : ∀ v, allHold G (env.bind x v) x cs = cs.all (holds G env "") := fun v => by
    rw [allHold_eq_all]
    refine all_congr_mem fun c hc => holds_existential_bind_fresh (hcs c hc)
      (fun h => hxc (mem_usedInConditions hc x h)) (fun h => hxcd (mem_declaredInConditions_iff.mpr ⟨_, hc, h⟩)) env v x ""
  have hp : ∀ f' : Fact, PathCondition.holds G (env.bind x f'.id) x ⟨[], l.name, []⟩ = decide (f'.id = id) := fun f' => by
    simp [PathCondition.holds, Env.bind, Ne.symm hxl, hid, Graph.walk]
  -- The copies of the given's fact: the facts of its type with its id.
  let K := (G.filter (·.type == l.type)).filter (fun a : Fact => decide (a.id = id))
  have hmem : f ∈ K := by simp [K, Graph.mem_of_factOf_eq_some hf, hft, hfid]
  refine ⟨K.length, List.length_pos_of_mem hmem, fun hG => ?_, ?_⟩
  · have hsub : K.map (·.id) ⊆ [id] := fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      simpa using (List.mem_filter.mp hb).2
    have := (hG.sublist (List.Sublist.map _ ((List.filter_sublist).trans List.filter_sublist))).length_le_of_subset hsub
    rw [List.length_map] at this
    exact Nat.le_antisymm this (List.length_pos_of_mem hmem)
  simp only [gateMatch, evalMatches, allHold, holds, hc, hp, evalMatches_bind_fresh _ rest env hxr hxrd]
  cases cs.all (holds G env "")
  · simp
  · simp only [Bool.and_true, flatMap_ite_filter, ite_true]
    exact flatMap_eq_replicate fun a ha => by simp [(by simpa using (List.mem_filter.mp ha).2 : a.id = id)]
where
  flatMap_ite_filter {α β : Type} (L : List α) (q : α → Bool) (F : α → List β) :
      L.flatMap (fun a => if q a = true then F a else []) = (L.filter q).flatMap F := by
    induction L with
    | nil => rfl
    | cons a L ih => cases h : q a <;> simp [h, ih]

/-- Bind each label to its fact, the first outermost. -/
def bindAll : List (Name × FactId) → Env → Env
  | [], σ => σ
  | (x, v) :: bs, σ => (bindAll bs σ).bind x v

theorem bindAll_off : ∀ (bs : List (Name × FactId)) (σ : Env) (y : Name), y ∉ bs.map (·.1) → bindAll bs σ y = σ y
  | [], _, _, _ => rfl
  | (x, v) :: bs, σ, y, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [bindAll, Env.bind, h.1, bindAll_off bs σ y h.2]

theorem resultsAt_bindAll : ∀ (bs : List (Name × FactId)) (σ : Env) (p : Projection),
    (∀ y ∈ bs.map (·.1), y ∉ p.allLabels) → p.resultsAt G (bindAll bs σ) = p.resultsAt G σ
  | [], _, _, _ => rfl
  | (x, v) :: bs, σ, p, h => by
    rw [bindAll, resultsAt_bind_fresh v p _ (h x (.head _)), resultsAt_bindAll bs σ p fun y hy => h y (.tail _ hy)]

theorem declaredInMatches_append (a b : List Match) :
    declaredInMatches (a ++ b) = declaredInMatches a ++ declaredInMatches b := by
  induction a with
  | nil => rfl
  | cons m a ih => obtain ⟨u, cs⟩ := m; simp [declaredInMatches, ih]

theorem usedInMatches_append (a b : List Match) : usedInMatches (a ++ b) = usedInMatches a ++ usedInMatches b := by
  induction a with
  | nil => rfl
  | cons m a ih => obtain ⟨u, cs⟩ := m; simp [usedInMatches, ih]

/-- The gates of `gs`: each label, the given it is bound to, and its conditions. -/
def gatesOf (gs : List (Name × Label × List Condition)) : List Match := gs.map fun (x, l, cs) => gateMatch x l cs

theorem mem_declaredInMatches_gatesOf {y : Name} : ∀ {gs : List (Name × Label × List Condition)},
    y ∈ declaredInMatches (gatesOf gs) ↔ ∃ g ∈ gs, y = g.1 ∨ y ∈ declaredInConditions g.2.2
  | [] => by simp [gatesOf, declaredInMatches]
  | (x, l, cs) :: gs => by
    have := mem_declaredInMatches_gatesOf (y := y) (gs := gs)
    simp only [gatesOf, gateMatch] at this
    simp [gatesOf, gateMatch, declaredInMatches, declaredInConditions, declaredInCondition, this, or_assoc]

theorem mem_usedInMatches_gatesOf {y : Name} : ∀ {gs : List (Name × Label × List Condition)},
    y ∈ usedInMatches (gatesOf gs) ↔ ∃ g ∈ gs, y = g.2.1.name ∨ y ∈ usedInConditions g.2.2
  | [] => by simp [gatesOf, usedInMatches]
  | (x, l, cs) :: gs => by
    have := mem_usedInMatches_gatesOf (y := y) (gs := gs)
    simp only [gatesOf, gateMatch] at this
    simp [gatesOf, gateMatch, usedInMatches, usedInConditions, usedInCondition, this, or_assoc]

/-- **Gates test the givens**: while all their conditions hold, the matches
after them read their solutions, each with the gates' labels bound, `n`
times over, and once on a graph that holds each fact once; otherwise nothing.
The gates' labels are new: named nowhere but by the gates, each once. -/
theorem evalMatches_gates {env : Env} : ∀ (gs : List (Name × Label × List Condition))
    (rest : List Match), (∀ g ∈ gs, G.has env g.2.1) → (gs.map (·.1)).Nodup →
    (∀ g ∈ gs, ∀ c ∈ g.2.2, c.isPath = false) →
    (∀ x ∈ gs.map (·.1), x ∉ usedInMatches (gatesOf gs) ∧ x ∉ usedInMatches rest ∧ x ∉ declaredInMatches rest ∧
      ∀ g ∈ gs, x ∉ declaredInConditions g.2.2) →
    ∃ (bs : List (Name × FactId)) (n : Nat), bs.map (·.1) = gs.map (·.1) ∧ 0 < n ∧ ((G.map (·.id)).Nodup → n = 1) ∧
      evalMatches G env (gatesOf gs ++ rest) =
        if (gs.flatMap (·.2.2)).all (holds G env "") then
          (List.replicate n ((evalMatches G env rest).map (bindAll bs))).flatten else []
  | [], rest, _, _, _, _ => ⟨[], 1, rfl, Nat.one_pos, fun _ => rfl, by simp [gatesOf, bindAll]⟩
  | (x, l, cs) :: gs, rest, hhas, hnd, hp, hfresh => by
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hnd hfresh hhas hp
    obtain ⟨bs, n, hbs, hn, hn1, ih⟩ := evalMatches_gates gs rest hhas.2 hnd.2 hp.2 fun y hy => by
      obtain ⟨h1, h2, h3, h4⟩ := hfresh.2 y hy
      refine ⟨fun h => h1 (mem_usedInMatches_gatesOf.mpr ?_), h2, h3, h4.2⟩
      obtain ⟨g, hg, h⟩ := mem_usedInMatches_gatesOf.mp h
      exact ⟨g, List.mem_cons_of_mem _ hg, h⟩
    obtain ⟨h1, h2, h3, h4⟩ := hfresh.1
    have hu : ∀ g ∈ (x, l, cs) :: gs, x ≠ g.2.1.name ∧ x ∉ usedInConditions g.2.2 := fun g hg =>
      ⟨fun h => h1 (mem_usedInMatches_gatesOf.mpr ⟨g, hg, Or.inl h⟩),
        fun h => h1 (mem_usedInMatches_gatesOf.mpr ⟨g, hg, Or.inr h⟩)⟩
    obtain ⟨id, hid⟩ : ∃ id, env l.name = some id := by cases h : env l.name <;> simp_all [Graph.has]
    obtain ⟨f, hf, hft⟩ : ∃ f, G.factOf id = some f ∧ f.type = l.type := by
      have hl := hhas.1
      simp only [Graph.has, hid] at hl
      cases h : G.factOf id <;> simp_all
    have hxu : x ∉ usedInMatches (gatesOf gs ++ rest) := by
      rw [usedInMatches_append, List.mem_append, not_or, mem_usedInMatches_gatesOf]
      exact ⟨fun ⟨g, hg, h⟩ => h.elim (hu g (List.mem_cons_of_mem _ hg)).1 (hu g (List.mem_cons_of_mem _ hg)).2, h2⟩
    have hxd : x ∉ declaredInMatches (gatesOf gs ++ rest) := by
      rw [declaredInMatches_append, List.mem_append, not_or, mem_declaredInMatches_gatesOf]
      refine ⟨fun ⟨g, hg, h⟩ => h.elim (fun e => hnd.1 (e ▸ List.mem_map_of_mem hg)) (h4.2 g hg), h3⟩
    obtain ⟨m, hm, hm1, he⟩ :=
      evalMatches_gate hid hf hft (hu _ List.mem_cons_self).1 hp.1 (hu _ List.mem_cons_self).2 h4.1 hxu hxd
    refine ⟨(x, id) :: bs, m * n, by simp [hbs], Nat.mul_pos hm hn, fun hG => by rw [hm1 hG, hn1 hG], ?_⟩
    simp only [gatesOf, List.map_cons, List.cons_append] at he ih ⊢
    rw [he, ih, List.flatMap_cons, List.all_append, ← flatten_replicate_flatten]
    cases cs.all (holds G env "") <;> cases (gs.flatMap (·.2.2)).all (holds G env "") <;>
      simp [bindAll, Function.comp_def, List.map_flatten]

/-! ## Lifting the conditions on the givens keeps the rows -/

theorem mem_labels {s : Specification} {y : Name} : y ∈ s.labels ↔ y ∈ s.given.map (·.name) ∨
    y ∈ declaredInMatches s.matchList ∨ y ∈ usedInMatches s.matchList ∨ y ∈ s.projection.allLabels := by
  have h0 : s.given.flatMap (fun _ => ([] : List Condition)) = [] := by induction s.given <;> simp [*]
  simp [Specification.labels, ConditionedSpecification.labels, ConditionedSpecification.ofSpecification,
    ConditionedSpecification.conditions, List.flatMap_map, h0, declaredInConditions, usedInConditions]

/-- What a condition of a level names or declares, the level does. -/
theorem labels_of_condition {y : Name} {c : Condition} : ∀ {L : List Match}, (∃ m ∈ L, c ∈ m.conditions) →
    (y ∈ usedInCondition c → y ∈ usedInMatches L) ∧ (y ∈ declaredInCondition c → y ∈ declaredInMatches L)
  | [], ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | .mk u cs :: rest, ⟨m, hm, hc⟩ => by
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [Match.conditions_mk] at hc
      exact ⟨fun h => by simp [usedInMatches, mem_usedInConditions hc y h],
        fun h => by simp [declaredInMatches, mem_declaredInConditions_iff.mpr ⟨_, hc, h⟩]⟩
    · have := labels_of_condition (y := y) (L := rest) ⟨m, hm, hc⟩
      exact ⟨fun h => by simp [usedInMatches, this.1 h], fun h => by simp [declaredInMatches, this.2 h]⟩

theorem labels_keepConditions {p : Condition → Bool} {y : Name} : ∀ {L : List Match},
    (y ∈ usedInMatches (keepConditions p L) → y ∈ usedInMatches L) ∧
      (y ∈ declaredInMatches (keepConditions p L) → y ∈ declaredInMatches L)
  | [] => ⟨id, id⟩
  | .mk u cs :: rest => by
    have ih := labels_keepConditions (p := p) (y := y) (L := rest)
    simp only [keepConditions, List.map_cons, Match.unknown_mk, Match.conditions_mk] at ih ⊢
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [usedInMatches, List.mem_append, mem_usedInConditions_iff] at h ⊢
      exact h.imp (fun ⟨c, hc, h⟩ => ⟨c, (List.mem_filter.mp hc).1, h⟩) ih.1
    · simp only [declaredInMatches, List.mem_cons, List.mem_append, mem_declaredInConditions_iff] at h ⊢
      exact h.imp (Or.imp id fun ⟨c, hc, h⟩ => ⟨c, (List.mem_filter.mp hc).1, h⟩) ih.2

theorem givenHost_some {given : List Label} {ms : List Match} {c : Condition} {l : Label}
    (h : givenHost given ms c = some l) :
    l ∈ given ∧ c.isPath = false ∧ ∀ m ∈ ms, c.freeLabels.contains m.unknown.name = false := by
  cases c with
  | path => simp [givenHost] at h
  | existential e b =>
    simp only [givenHost] at h
    split at h
    · simp at h
    · rename_i hn
      refine ⟨?_, rfl, fun m hm => by simpa using fun h' => hn (List.any_eq_true.mpr ⟨m, hm, h'⟩)⟩
      have := List.mem_of_mem_head? h
      simp only [usedGivens, List.mem_filter] at this
      exact this.1.1

@[simp] theorem liftGivens_given (t : Specification) : t.liftGivens.given = t.given := rfl
@[simp] theorem liftGivens_projection (t : Specification) : t.liftGivens.projection = t.projection := rfl

/-- **Lifting the conditions on the givens binds each gate's fresh label in
each solution, and repeats the solutions once for each copy of the givens'
facts**: `n` times, and once on a graph that holds each fact once. -/
theorem evalMatches_liftGivens {t : Specification} (hwf : WellFormed t) (env : Env)
    (hall : t.given.all (G.has env) = true) : ∃ (bs : List (Name × FactId)) (n : Nat), (∀ y ∈ bs.map (·.1), y ∉ t.labels) ∧
      0 < n ∧ ((G.map (·.id)).Nodup → n = 1) ∧
      evalMatches G env t.liftGivens.matchList = (List.replicate n ((evalMatches G env t.matchList).map (bindAll bs))).flatten := by
  let L := t.matchList
  let host := givenHost t.given L
  let p := fun c => (host c).isNone
  let lifted := L.flatMap fun m => m.conditions.filter (host · |>.isSome)
  let onto := t.given.filter fun l => lifted.any (host · == some l)
  let xs := freshLabels t.labels onto.length
  let gs := (onto.zip xs).map fun (l, x) => (x, l, lifted.filter (host · == some l))
  have hlen : xs.length = onto.length := length_freshLabels _ _
  have hxs : gs.map (·.1) = xs := by
    simp only [gs, List.map_map]; exact List.map_snd_zip (by omega)
  have hfresh : ∀ x ∈ xs, x ∉ t.labels := fun _ h => freshLabels_fresh h
  have hlifted : ∀ c ∈ lifted, (∃ m ∈ L, c ∈ m.conditions) ∧ ∃ l, host c = some l := fun c hc => by
    obtain ⟨m, hm, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨hc, hs⟩ := List.mem_filter.mp hc
    exact ⟨⟨m, hm, hc⟩, Option.isSome_iff_exists.mp hs⟩
  have hgs : ∀ g ∈ gs, g.2.1 ∈ onto ∧ ∀ c ∈ g.2.2, c ∈ lifted ∧ host c = some g.2.1 := fun g hg => by
    obtain ⟨⟨l, x⟩, hlx, rfl⟩ := List.mem_map.mp hg
    exact ⟨(List.of_mem_zip hlx).1, fun c hc => by simpa using List.mem_filter.mp hc⟩
  have hmatch : t.liftGivens.matchList = gatesOf gs ++ keepConditions p L := by
    simp only [Specification.liftGivens, gatesOf, keepConditions, gs, List.map_map]; rfl
  have hstrip := evalMatches_strip (G := G) hwf.inScope hwf.wellNamed p
    (fun c hc => by cases c <;> simp_all [p, host, givenHost, Condition.isPath])
    (fun c _ hpc m hm => by
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (by simpa [p] using hpc)
      exact (givenHost_some hl).2.2 m hm) env
  obtain ⟨bs, n, hbs, hn, hn1, hg⟩ := evalMatches_gates gs (keepConditions p L)
    (fun g hg => List.all_eq_true.mp hall _ (List.mem_filter.mp (hgs g hg).1).1)
    (hxs ▸ freshLabels_nodup _ _)
    (fun g hg c hc => (givenHost_some ((hgs g hg).2 c hc).2).2.1)
    (fun x hx => by
      rw [hxs] at hx
      have hx := hfresh x hx
      simp only [mem_labels, not_or] at hx
      have hc : ∀ g ∈ gs, ∀ c ∈ g.2.2, x ∉ usedInCondition c ∧ x ∉ declaredInCondition c := fun g hg c hc =>
        have h := labels_of_condition (y := x) ((hlifted c ((hgs g hg).2 c hc).1).1)
        ⟨fun h' => hx.2.2.1 (h.1 h'), fun h' => hx.2.1 (h.2 h')⟩
      refine ⟨fun h => ?_, fun h => hx.2.2.1 (labels_keepConditions.1 h),
        fun h => hx.2.1 (labels_keepConditions.2 h), fun g hg h => ?_⟩
      · obtain ⟨g, hg, h | h⟩ := mem_usedInMatches_gatesOf.mp h
        · exact hx.1 (h ▸ List.mem_map_of_mem (List.mem_filter.mp (hgs g hg).1).1)
        · obtain ⟨c, hc', h⟩ := mem_usedInConditions_iff.mp h
          exact (hc g hg c hc').1 h
      · obtain ⟨c, hc', h⟩ := mem_declaredInConditions_iff.mp h
        exact (hc g hg c hc').2 h)
  refine ⟨bs, n, fun y h => hfresh y (by rwa [hbs, hxs] at h), hn, hn1, ?_⟩
  have hall' : (gs.flatMap (·.2.2)).all (holds G env "") = ((movable L).filter (!p ·)).all (holds G env "") := by
    refine all_congr_iff _ fun c => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp h
      obtain ⟨hc, hh⟩ := (hgs g hg).2 c hc
      obtain ⟨m, hm, hcm⟩ := (hlifted c hc).1
      refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨m, hm, List.mem_filter.mpr ⟨hcm, ?_⟩⟩, by simp [p, hh]⟩
      simp [(givenHost_some hh).2.1]
    · obtain ⟨hc, hpc⟩ := List.mem_filter.mp h
      obtain ⟨l, hl⟩ : ∃ l, host c = some l := Option.isSome_iff_exists.mp (by simpa [p] using hpc)
      obtain ⟨m, hm, hcm⟩ := List.mem_flatMap.mp hc
      have hcl : c ∈ lifted := List.mem_flatMap.mpr ⟨m, hm, List.mem_filter.mpr ⟨(List.mem_filter.mp hcm).1, by simp [hl]⟩⟩
      have hlo : l ∈ onto := List.mem_filter.mpr ⟨(givenHost_some hl).1, List.any_eq_true.mpr ⟨c, hcl, by simp [hl]⟩⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hlo
      refine List.mem_flatMap.mpr ⟨(xs[i]'(by omega), onto[i], lifted.filter (host · == some onto[i])),
        List.mem_map.mpr ⟨(onto[i], xs[i]'(by omega)), ?_, rfl⟩, List.mem_filter.mpr ⟨hcl, by simp [hl]⟩⟩
      have := List.getElem_mem (l := onto.zip xs) (n := i) (by simp only [List.length_zip]; omega)
      rwa [List.getElem_zip] at this
  rw [hmatch, hg, hstrip, hall']
  cases ((movable L).filter (!p ·)).all (holds G env "")
  · simp
  · rfl

/-- **Lifting the conditions on the givens repeats the rows** of a
well-formed specification, `n` times over: once on a graph that holds each
fact once. -/
theorem liftGivens_read {t : Specification} (hwf : WellFormed t) (env : Env) :
    ∃ n, 0 < n ∧ ((G.map (·.id)).Nodup → n = 1) ∧ t.liftGivens.read G env = (List.replicate n (t.read G env)).flatten := by
  simp only [Specification.read, Specification.evaluate, liftGivens_given, liftGivens_projection]
  by_cases hall : t.given.all (G.has env) = true
  · obtain ⟨bs, n, hfresh, hn, hn1, he⟩ := evalMatches_liftGivens hwf env hall
    refine ⟨n, hn, hn1, ?_⟩
    simp only [hall, ite_true, he, List.map_flatten, List.map_replicate, List.map_map]
    congr 2
    exact List.map_congr_left fun σ _ => List.map_congr_left fun y hy => bindAll_off bs σ y fun h =>
      hfresh y h (mem_labels.mpr (Or.inr (Or.inr (Or.inr (Projection.labels_sub_allLabels _ y hy)))))
  · exact ⟨1, Nat.one_pos, fun _ => rfl, by simp [hall]⟩

/-- **The specification placed onto its givens reads its rows**, in the same
order and as often, when it is well formed, on a graph that holds each fact
once (`Specification.placeGivens`). -/
theorem placeGivens_read {s : Specification} (hwf : WellFormed s) (hG : (G.map (·.id)).Nodup) (env : Env) :
    s.placeGivens.read G env = s.read G env := by
  obtain ⟨n, -, hn1, he⟩ := liftGivens_read (wellFormed_place hwf) (G := G) env
  rw [Specification.placeGivens, he, hn1 hG, place_read hwf]
  simp

/-- **The specification placed onto its givens reads its rows, as a set**,
when it is well formed, on any graph. A graph that holds a fact twice can
change how often. -/
theorem placeGivens_mem_read {s : Specification} (hwf : WellFormed s) (env : Env) (r : List (Option FactId)) :
    r ∈ s.placeGivens.read G env ↔ r ∈ s.read G env := by
  obtain ⟨n, hn, -, he⟩ := liftGivens_read (wellFormed_place hwf) (G := G) env
  rw [Specification.placeGivens, he, mem_flatten_replicate hn, place_read hwf]

/-! ## With child specifications -/

/-- **Lifting the conditions on the givens repeats the results**, child
specifications included, `n` times over: once on a graph that holds each
fact once. -/
theorem liftGivens_readsOf {t : Specification} (hwf : WellFormed t) (env : Env) :
    ∃ n, 0 < n ∧ ((G.map (·.id)).Nodup → n = 1) ∧
      t.liftGivens.readsOf G env = (List.replicate n (t.readsOf G env)).flatten := by
  simp only [Specification.readsOf, Projection.resultsOf, liftGivens_given, liftGivens_projection]
  by_cases hall : t.given.all (G.has env) = true
  · obtain ⟨bs, n, hfresh, hn, hn1, he⟩ := evalMatches_liftGivens hwf env hall
    refine ⟨n, hn, hn1, ?_⟩
    simp only [hall, ite_true, he, List.map_flatten, List.map_replicate, List.map_map]
    congr 2
    exact List.map_congr_left fun σ _ => resultsAt_bindAll bs σ _ fun y hy h =>
      hfresh y hy (mem_labels.mpr (.inr (.inr (.inr h))))
  · exact ⟨1, Nat.one_pos, fun _ => rfl, by simp [hall]⟩

/-- **The specification placed onto its givens reads its results**, child
specifications included, in the same order and as often, when every
descendant is well formed, on a graph that holds each fact once. -/
theorem placeGivens_readsOf {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d)
    (hG : (G.map (·.id)).Nodup) (env : Env) : s.placeGivens.readsOf G env = s.readsOf G env := by
  have h0 := h _ (mem_descendants (mem_paths.mpr (.inl rfl)))
  simp only [List.append_nil] at h0
  obtain ⟨n, -, hn1, he⟩ := liftGivens_readsOf (wellFormed_place h0) (G := G) env
  rw [Specification.placeGivens, he, hn1 hG, place_readsOf h]
  simp

/-- **The specification placed onto its givens reads its results, as
sets**, child specifications included, when every descendant is well formed,
on any graph. -/
theorem placeGivens_reads {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d)
    (env : Env) (r : Result) : s.placeGivens.Reads G env r ↔ s.Reads G env r := by
  have h0 := h _ (mem_descendants (mem_paths.mpr (.inl rfl)))
  simp only [List.append_nil] at h0
  obtain ⟨n, hn, -, he⟩ := liftGivens_readsOf (wellFormed_place h0) (G := G) env
  simp only [reads_iff_readsOf, Specification.placeGivens, he, mem_flatten_replicate hn, place_readsOf h]

/-- **On a replica's store, the placed read is the read as written**, the
same rows in the same order and as often, after any history: the store holds
each fact once (`Replicator.run_nodup`). -/
theorem Replicator.placeGivens_read {s : Specification} (hwf : WellFormed s) (P : Policy) (evs : List Event)
    (env : Env) : s.placeGivens.read (Replicator.run P evs).store env = s.read (Replicator.run P evs).store env :=
  JinagaSpec.placeGivens_read hwf (Replicator.run_nodup P evs) env

/-- The same for results with child specifications, when every descendant is
well formed. -/
theorem Replicator.placeGivens_readsOf {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d) (P : Policy)
    (evs : List Event) (env : Env) :
    s.placeGivens.readsOf (Replicator.run P evs).store env = s.readsOf (Replicator.run P evs).store env :=
  JinagaSpec.placeGivens_readsOf h (Replicator.run_nodup P evs) env

end JinagaSpec
