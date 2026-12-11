import JinagaSpec.PlaceGivens
import JinagaSpec.Proofs.Place
import JinagaSpec.Proofs.GivenConditions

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

/-- **An existential condition of a level that names none of its matches is in
the level's own scope `S`**, and well named there. -/
theorem condition_scoped {L : List Match} {S : List Name} (hs : ScopedMatches S L) (hw : WellNamedMatches S L)
    {m : Match} (hm : m ∈ L) {e : Bool} {b : List Match} (hc : .existential e b ∈ m.conditions)
    (hfree : ∀ m ∈ L, (Condition.existential e b).freeLabels.contains m.unknown.name = false) :
    ScopedMatches S b ∧ WellNamedMatches S b := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  have hsb : ScopedMatches _ b := (scopedConditions_iff _).mp ((allAt_iff.mp (scopedMatches_allAt.mp hs)) j hj) _ hc
  have hwb : WellNamedMatches _ b :=
    (wellNamedConditions_iff _).mp ((allAt_iff.mp (wellNamedMatches_allAt.mp hw)) j hj).2.2 _ hc
  refine ⟨scopedMatches_restrict b _ S (b.map (·.unknown.name)) hsb hwb fun x hx h => ?_,
    wellNamedMatches_antitone b _ S (fun x hx => (mem_inner hj).mpr (.inl hx)) hwb⟩
  rcases h with h | h
  · rcases (mem_inner hj).mp hx with hS | ⟨k, hk, -, rfl⟩
    · exact hS
    · have := hfree _ (List.getElem_mem hk); simp [Condition.freeLabels, h] at this
  · exact absurd hx (wellNamed_names_notin hwb x h)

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
  have hconst : ∀ σ ∈ evalMatches G env (L.map Match.paths), ∀ c ∈ (movable L).filter (!p ·),
      holds G σ "" c = holds G env "" c := by
    intro σ hσ c hc
    obtain ⟨hc, hpc⟩ := List.mem_filter.mp hc
    obtain ⟨m, hm, hcm⟩ := List.mem_flatMap.mp hc
    obtain ⟨hcm, hnp⟩ := List.mem_filter.mp hcm
    cases c with
    | path => simp [Condition.isPath] at hnp
    | existential e b =>
      refine holds_existential_agree (condition_scoped hs hw hm hcm (hfree _ hc (by simpa using hpc))).1
        (fun x hx => ?_) "" ""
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

/-! ## Naming each gate where the matches named its given -/

theorem evalMatches_append_eq (gr : Graph) : ∀ (env : Env) (ms1 ms2 : List Match),
    evalMatches gr env (ms1 ++ ms2) = (evalMatches gr env ms1).flatMap fun e => evalMatches gr e ms2
  | env, [], ms2 => by simp [evalMatches]
  | env, .mk u cs :: ms1, ms2 => by
    simp only [List.cons_append, evalMatches, List.flatMap_assoc]
    refine congrArg (fun F => List.flatMap F _) (funext fun f => ?_)
    split <;> simp [evalMatches_append_eq gr _ ms1 ms2]

/-- After the gates, each gate is bound to its given's fact. -/
theorem gates_bound {gr : Graph} : ∀ {env e : Env} (gs : List (Name × Label × List Condition)),
    (∀ g ∈ gs, ∀ h ∈ gs, g.1 ≠ h.2.1.name) → (gs.map (·.1)).Nodup →
    e ∈ evalMatches gr env (gatesOf gs) → ∀ g ∈ gs, e g.1 = e g.2.1.name
  | _, _, [], _, _, _ => by simp
  | env, e, (x, l, cs) :: gs, hxl, hnd, he => by
    obtain ⟨f, -, -, hc, he⟩ := mem_evalMatches_cons.mp (by simpa [gatesOf, gateMatch] using he)
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hp : (env.bind x f.id) x = (env.bind x f.id) l.name :=
      holds_identity (by simpa [allHold, holds] using (Bool.and_eq_true _ _ ▸ hc).1)
    have hnames : ∀ y, (y = x ∨ y = l.name) → y ∉ (gatesOf gs).map (·.unknown.name) := fun y hy hy' => by
      simp only [gatesOf, gateMatch, List.map_map, Function.comp_def, List.mem_map] at hy'
      obtain ⟨h, hh, rfl⟩ := hy'
      rcases hy with e1 | e1
      · exact hnd.1 (List.mem_map.2 ⟨h, hh, e1⟩)
      · exact hxl h (.tail _ hh) (x, l, cs) (.head _) e1
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · rw [evalMatches_frame he _ (hnames _ (.inl rfl)), evalMatches_frame he _ (hnames _ (.inr rfl))]; exact hp
    · exact gates_bound gs (fun a ha b hb => hxl a (.tail _ ha) b (.tail _ hb)) hnd.2 he g hg

/-- The pairs `(given, gate)` of gates. -/
def gateLinks (gs : List (Name × Label × List Condition)) : List (Label × Name) := gs.map fun g => (g.2.1, g.1)

theorem gateLabel_bound {e : Env} : ∀ {links : List (Label × Name)}, (∀ p ∈ links, e p.2 = e p.1.name) →
    ∀ y, e (gateLabel links y) = e y
  | [], _, _ => rfl
  | (l, x) :: links, h, y => by
    simp only [gateLabel]; split
    · subst_vars; exact h _ (.head _)
    · exact gateLabel_bound (fun p hp => h p (.tail _ hp)) y

theorem gateLabel_moves {S : List Name} : ∀ {links : List (Label × Name)}, (∀ p ∈ links, p.1.name ∈ S ∧ p.2 ∈ S) →
    MovesIn (gateLabel links) S
  | [], _ => fun _ h => absurd rfl h
  | (l, x) :: links, h => fun y hy => by
    simp only [gateLabel] at hy ⊢; split
    · subst_vars; exact h _ (.head _)
    · split at hy
      · contradiction
      · exact gateLabel_moves (fun p hp => h p (.tail _ hp)) y hy

theorem gateLabel_off {y : Name} : ∀ {links : List (Label × Name)}, (∀ p ∈ links, p.1.name ≠ y) → gateLabel links y = y
  | [], _ => rfl
  | (l, x) :: links, h => by
    simp only [gateLabel]; rw [if_neg fun e => h _ (.head _) e.symm]; exact gateLabel_off fun p hp => h p (.tail _ hp)

theorem gateLabel_nil : gateLabel [] = id := rfl

/-- Naming the gates leaves a label, or names a gate. -/
theorem gateLabel_cases (y : Name) : ∀ links : List (Label × Name),
    gateLabel links y = y ∨ gateLabel links y ∈ links.map (·.2)
  | [] => .inl rfl
  | (l, x) :: links => by
    simp only [gateLabel]; split
    · exact .inr (.head _)
    · exact (gateLabel_cases y links).imp_right (.tail _)

mutual
  /-- **Renaming labels a list of matches does not declare keeps it well named.** -/
  theorem wellNamedMatches_relabel {f : Name → Name} : ∀ (S : List Name) (ms : List Match),
      WellNamedMatches S ms → (∀ y ∈ declaredInMatches ms, f y = y) → WellNamedMatches S (relabelMatches f ms)
    | _, [], _, _ => by simp only [relabelMatches]; trivial
    | S, .mk u cs :: rest, ⟨h1, h2, h3, h4⟩, hf => by
      have hu : f u.name = u.name := hf _ (by simp [declaredInMatches])
      simp only [relabelMatches, hu]
      exact ⟨h1, h2, wellNamedConditions_relabel _ cs h3 fun y hy => hf y (by simp [declaredInMatches, hy]),
        wellNamedMatches_relabel _ rest h4 fun y hy => hf y (by simp [declaredInMatches, hy])⟩

  theorem wellNamedConditions_relabel {f : Name → Name} : ∀ (S : List Name) (cs : List Condition),
      WellNamedConditions S cs → (∀ y ∈ declaredInConditions cs, f y = y) →
        WellNamedConditions S (relabelConditions f cs)
    | _, [], _, _ => by simp only [relabelConditions]; trivial
    | S, .path _ :: cs, ⟨_, h⟩, hf => by
      simp only [relabelConditions]
      exact ⟨trivial, wellNamedConditions_relabel S cs h fun y hy => hf y (by simp [declaredInConditions, declaredInCondition, hy])⟩
    | S, .existential _ ms :: cs, ⟨h1, h2⟩, hf => by
      simp only [relabelConditions]
      exact ⟨wellNamedMatches_relabel S ms h1 fun y hy => hf y (by simp [declaredInConditions, declaredInCondition, hy]),
        wellNamedConditions_relabel S cs h2 fun y hy => hf y (by simp [declaredInConditions, hy])⟩
end

mutual
  /-- Renaming keeps every match rooted. -/
  theorem rootedMatches_relabel {f : Name → Name} : ∀ ms : List Match, RootedMatches ms → RootedMatches (relabelMatches f ms)
    | [], _ => by simp only [relabelMatches]; trivial
    | .mk _ cs :: rest, h => by
      simp only [RootedMatches] at h
      obtain ⟨⟨c, hc, hp⟩, h2, h3⟩ := h
      simp only [relabelMatches, RootedMatches]
      refine ⟨⟨relabelCondition f c, ?_, by rwa [isPath_relabel]⟩, rootedConditions_relabel cs h2, rootedMatches_relabel rest h3⟩
      rw [relabelConditions_eq]; exact List.mem_map_of_mem hc

  theorem rootedConditions_relabel {f : Name → Name} : ∀ cs : List Condition, RootedConditions cs →
      RootedConditions (relabelConditions f cs)
    | [], _ => by simp only [relabelConditions]; trivial
    | .path _ :: cs, h => by
      simp only [relabelConditions, RootedConditions] at h ⊢; exact rootedConditions_relabel (f := f) cs h
    | .existential _ ms :: cs, h => by
      simp only [RootedConditions] at h
      obtain ⟨h1, h2⟩ := h
      simp only [relabelConditions, RootedConditions]; exact ⟨rootedMatches_relabel ms h1, rootedConditions_relabel cs h2⟩
end

/-- **Naming each gate where the matches after the gates named its given
changes no solution.** -/
theorem evalMatches_gates_relabel {gr : Graph} {env : Env} {gs : List (Name × Label × List Condition)}
    {S : List Name} {L X : List Match} (hxl : ∀ g ∈ gs, ∀ h ∈ gs, g.1 ≠ h.2.1.name) (hnd : (gs.map (·.1)).Nodup)
    (hS : ∀ g ∈ gs, g.2.1.name ∈ S ∧ g.1 ∈ S) (hw : WellNamedMatches S L) :
    evalMatches gr env (gatesOf gs ++ (relabelMatches (gateLabel (gateLinks gs)) L ++ X)) =
      evalMatches gr env (gatesOf gs ++ (L ++ X)) := by
  rw [evalMatches_append_eq, evalMatches_append_eq]
  refine flatMap_congr fun e he => ?_
  have hb := gates_bound gs hxl hnd he
  rw [evalMatches_append_eq, evalMatches_append_eq, evalMatches_subst gr _ S L e hw
    (gateLabel_moves fun p hp => by obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp; exact hS g hg)
    (gateLabel_bound fun p hp => by obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp; exact hb g hg)]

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
    l ∈ given ∧ c.isPath = false ∧ (∀ m ∈ ms, c.freeLabels.contains m.unknown.name = false) ∧
      l.name ∈ freeInMatches [] (ms.map Match.paths) := by
  cases c with
  | path => simp [givenHost] at h
  | existential e b =>
    simp only [givenHost] at h
    split at h
    · simp at h
    · rename_i hn
      have := List.mem_of_mem_head? h
      simp only [usedGivens, List.mem_filter, List.contains_iff_mem] at this
      exact ⟨this.1.1, rfl, fun m hm => by simpa using fun h' => hn (List.any_eq_true.mpr ⟨m, hm, h'⟩), this.1.2⟩

@[simp] theorem liftGivens_given (t : Specification) : t.liftGivens.given = t.given := rfl
@[simp] theorem liftGivens_projection (t : Specification) : t.liftGivens.projection = t.projection := rfl

/-- Placement adds no given. -/
theorem Specification.placeGivens_given (s : Specification) : s.placeGivens.given = s.given := by
  simp [Specification.placeGivens, Specification.place, Specification.liftGivens]

/-- The gates `Specification.liftGivens` adds, before the matches: each
label, the given it is bound to, and its conditions. -/
def liftGates (t : Specification) : List (Name × Label × List Condition) :=
  let host := givenHost t.given t.matchList
  let lifted := t.matchList.flatMap fun m => m.conditions.filter (host · |>.isSome)
  let onto := t.given.filter fun l => lifted.any (host · == some l)
  (onto.zip (freshLabels t.labels onto.length)).map fun (l, x) => (x, l, lifted.filter (host · == some l))

/-- Lifting the conditions on the givens: the gates, then the matches with
the conditions that stay. -/
theorem liftGivens_matchList (t : Specification) : t.liftGivens.matchList =
    gatesOf (liftGates t) ++ relabelMatches (gateLabel (gateLinks (liftGates t)))
      (keepConditions (fun c => (givenHost t.given t.matchList c).isNone) t.matchList) := by
  simp only [Specification.liftGivens, liftGates, gatesOf, gateLinks, keepConditions, List.map_map]
  congr 3
  conv => lhs; rw [← List.map_id (List.zip _ _)]
  rfl

/-- The conditions the gates hold: the level's that `givenHost` lifts, each on
the gate of its given, and the gates' labels new and ordinary. Each lifted
condition is held once when the givens are named once. -/
theorem liftGates_spec (t : Specification) :
    ((liftGates t).map (·.1)).Nodup ∧ (∀ x ∈ (liftGates t).map (·.1), x ∉ t.labels ∧ isReserved x = false) ∧
    (∀ g ∈ liftGates t, g.2.1 ∈ t.given ∧ ∀ c ∈ g.2.2,
      (∃ m ∈ t.matchList, c ∈ m.conditions) ∧ givenHost t.given t.matchList c = some g.2.1) ∧
    (∀ c, c ∈ (liftGates t).flatMap (·.2.2) ↔
      c ∈ (movable t.matchList).filter fun c => (givenHost t.given t.matchList c).isSome) ∧
    ((t.given.map (·.name)).Nodup → ((liftGates t).flatMap (·.2.2)).Perm
      ((movable t.matchList).filter fun c => (givenHost t.given t.matchList c).isSome)) := by
  let host := givenHost t.given t.matchList
  let lifted := t.matchList.flatMap fun m => m.conditions.filter (host · |>.isSome)
  let onto := t.given.filter fun l => lifted.any (host · == some l)
  let xs := freshLabels t.labels onto.length
  have hzip : (onto.zip xs).map (·.1) = onto := List.map_fst_zip (by simp [xs, length_freshLabels])
  have hxs : (liftGates t).map (·.1) = xs := by
    simp only [liftGates, List.map_map]; exact List.map_snd_zip (by simp [length_freshLabels])
  have hflat : (liftGates t).flatMap (·.2.2) = (onto.map some).flatMap fun b => lifted.filter (host · == b) := by
    rw [List.flatMap_map, ← hzip, List.flatMap_map]; simp only [liftGates, List.flatMap_map]; rfl
  have hlifted : lifted = (movable t.matchList).filter fun c => (host c).isSome := by
    simp only [lifted, movable, List.filter_flatMap, List.filter_filter]
    refine flatMap_congr fun m _ => List.filter_congr fun c _ => ?_
    cases h : host c with
    | none => simp
    | some l => simp [(givenHost_some h).2.1]
  have honto : ∀ c ∈ lifted, host c ∈ onto.map some := fun c hc => by
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (by rw [hlifted] at hc; exact (List.mem_filter.mp hc).2)
    exact hl ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨(givenHost_some hl).1, List.any_eq_true.mpr ⟨c, hc, by simp [hl]⟩⟩)
  refine ⟨hxs ▸ freshLabels_nodup _ _, fun x hx => ⟨freshLabels_fresh (hxs ▸ hx), freshLabels_ordinary (hxs ▸ hx)⟩,
    fun g hg => ?_, fun c => ?_, fun hg => ?_⟩
  · obtain ⟨⟨l, x⟩, hlx, rfl⟩ := List.mem_map.mp hg
    refine ⟨(List.mem_filter.mp (List.of_mem_zip hlx).1).1, fun c hc => ?_⟩
    obtain ⟨hc, hh⟩ := List.mem_filter.mp hc
    obtain ⟨m, hm, hc⟩ := List.mem_flatMap.mp hc
    exact ⟨⟨m, hm, (List.mem_filter.mp hc).1⟩, by simpa using hh⟩
  · rw [hflat, ← hlifted]
    simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq]
    exact ⟨fun ⟨_, _, hc, _⟩ => hc, fun hc => ⟨_, honto c hc, hc, rfl⟩⟩
  · rw [hflat, ← hlifted]
    have hon : onto.Nodup := (List.Pairwise.of_map (R := (· ≠ ·)) Label.name (fun _ _ h e => h (congrArg _ e)) hg).filter _
    exact perm_flatMap_filter host (List.Pairwise.map some (fun _ _ h e => h (Option.some.inj e)) hon) honto

/-- **Lifting the conditions on the givens binds each gate's fresh label in
each solution, and repeats the solutions once for each copy of the givens'
facts**: `n` times, and once on a graph that holds each fact once. -/
theorem evalMatches_liftGivens {t : Specification} (hwf : WellFormed t) (env : Env)
    (hall : ∀ l ∈ t.given, l.name ∈ freeInMatches [] (t.matchList.map Match.paths) → G.has env l = true) : ∃ (bs : List (Name × FactId)) (n : Nat), (∀ y ∈ bs.map (·.1), y ∉ t.labels) ∧
      0 < n ∧ ((G.map (·.id)).Nodup → n = 1) ∧
      evalMatches G env t.liftGivens.matchList = (List.replicate n ((evalMatches G env t.matchList).map (bindAll bs))).flatten := by
  let p := fun c => (givenHost t.given t.matchList c).isNone
  obtain ⟨hnd, hfresh, hgs, hmem, -⟩ := liftGates_spec t
  have hstrip := evalMatches_strip (G := G) hwf.inScope hwf.wellNamed p
    (fun c hc => by cases c <;> simp_all [p, givenHost, Condition.isPath])
    (fun c _ hpc m hm => by
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (by simpa [p] using hpc)
      exact (givenHost_some hl).2.2.1 m hm) env
  obtain ⟨bs, n, hbs, hn, hn1, hg⟩ := evalMatches_gates (liftGates t) (keepConditions p t.matchList)
    (fun g hg => by
      simp only [liftGates, List.mem_map] at hg
      obtain ⟨⟨l, x⟩, hlx, rfl⟩ := hg
      obtain ⟨hl, hany⟩ := List.mem_filter.mp (List.of_mem_zip hlx).1
      obtain ⟨c, -, hh⟩ := List.any_eq_true.mp hany
      exact hall l hl (givenHost_some (beq_iff_eq.mp hh)).2.2.2) hnd
    (fun g hg c hc => (givenHost_some ((hgs g hg).2 c hc).2).2.1)
    (fun x hx => by
      have hx := (hfresh x hx).1
      simp only [mem_labels, not_or] at hx
      have hc : ∀ g ∈ liftGates t, ∀ c ∈ g.2.2, x ∉ usedInCondition c ∧ x ∉ declaredInCondition c := fun g hg c hc =>
        have h := labels_of_condition (y := x) ((hgs g hg).2 c hc).1
        ⟨fun h' => hx.2.2.1 (h.1 h'), fun h' => hx.2.1 (h.2 h')⟩
      refine ⟨fun h => ?_, fun h => hx.2.2.1 (labels_keepConditions.1 h),
        fun h => hx.2.1 (labels_keepConditions.2 h), fun g hg h => ?_⟩
      · obtain ⟨g, hg, h | h⟩ := mem_usedInMatches_gatesOf.mp h
        · exact hx.1 (h ▸ List.mem_map_of_mem (hgs g hg).1)
        · obtain ⟨c, hc', h⟩ := mem_usedInConditions_iff.mp h
          exact (hc g hg c hc').1 h
      · obtain ⟨c, hc', h⟩ := mem_declaredInConditions_iff.mp h
        exact (hc g hg c hc').2 h)
  refine ⟨bs, n, fun y h => (hfresh y (hbs ▸ h)).1, hn, hn1, ?_⟩
  have hkw := (keepConditions_scoped p hwf.inScope hwf.wellNamed).2
  have hrel := evalMatches_gates_relabel (gr := G) (env := env) (X := [])
    (S := t.given.map (·.name) ++ (liftGates t).map (·.1))
    (fun g hg h _ he => (hfresh g.1 (List.mem_map_of_mem hg)).1
      (mem_labels.2 (.inl (he ▸ List.mem_map_of_mem (hgs h ‹_›).1)))) hnd
    (fun g hg => ⟨List.mem_append_left _ (List.mem_map_of_mem (hgs g hg).1),
      List.mem_append_right _ (List.mem_map_of_mem hg)⟩)
    (wellNamedMatches_widen _ _ _ (fun x hx => by
      rcases List.mem_append.1 hx with h | h
      · exact .inl h
      · exact .inr fun hd => (hfresh x h).1 (mem_labels.2 (.inr (.inl (labels_keepConditions.2 hd))))) hkw)
  simp only [List.append_nil] at hrel
  rw [liftGivens_matchList, hrel, hg, hstrip, all_congr_iff (l' := (movable t.matchList).filter (!p ·)) _
    fun c => (hmem c).trans (by simp [p])]
  cases ((movable t.matchList).filter (!p ·)).all (holds G env "")
  · simp
  · rfl

/-- **Lifting the conditions on the givens repeats the rows** of a
well-formed specification, `n` times over: once on a graph that holds each
fact once. -/
theorem liftGivens_read {t : Specification} (hwf : WellFormed t) (env : Env) :
    ∃ n, 0 < n ∧ ((G.map (·.id)).Nodup → n = 1) ∧ t.liftGivens.read G env = (List.replicate n (t.read G env)).flatten := by
  simp only [Specification.read, Specification.evaluate, liftGivens_given, liftGivens_projection]
  by_cases hall : t.given.all (G.has env) = true
  · obtain ⟨bs, n, hfresh, hn, hn1, he⟩ := evalMatches_liftGivens hwf env fun l hl _ => List.all_eq_true.mp hall l hl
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
  · obtain ⟨bs, n, hfresh, hn, hn1, he⟩ := evalMatches_liftGivens hwf env fun l hl _ => List.all_eq_true.mp hall l hl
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

/-! ## Placing onto the givens keeps every descendant well formed -/

theorem names_keepConditions (p : Condition → Bool) (L : List Match) : names (keepConditions p L) = names L := by
  simp [keepConditions, names]

theorem names_gatesOf (gs : List (Name × Label × List Condition)) : names (gatesOf gs) = gs.map (·.1) := by
  simp [gatesOf, gateMatch, names]

/-- A renaming that fixes what a level declares keeps what it declares. -/
theorem declaredIn_relabel_fixed {f : Name → Name} {L : List Match} (h : ∀ y ∈ declaredInMatches L, f y = y) :
    declaredInMatches (relabelMatches f L) = declaredInMatches L := by
  rw [declaredInMatches_relabel]; exact (List.map_congr_left h).trans (List.map_id _)

/-- A renaming that fixes what a level declares keeps its matches' names. -/
theorem names_relabel_fixed {f : Name → Name} {L : List Match} (h : ∀ y ∈ declaredInMatches L, f y = y) :
    names (relabelMatches f L) = names L := by
  rw [relabelMatches_eq, names_relabel]
  exact (List.map_congr_left fun y hy => h y (by rw [declaredInMatches_eq]; exact (names_sublist L).subset hy)).trans
    (List.map_id _)

/-- **Naming the gates fixes what the level keeps declares**, when no given
is declared there. -/
theorem gateLabel_fixes {t : Specification} (p : Condition → Bool)
    (h : ∀ l ∈ t.given, l.name ∉ declaredInMatches t.matchList) :
    ∀ y ∈ declaredInMatches (keepConditions p t.matchList), gateLabel (gateLinks (liftGates t)) y = y :=
  fun y hy => gateLabel_off fun q hq => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
    exact fun e => h _ ((liftGates_spec t).2.2.1 g hg).1 (e ▸ labels_keepConditions.2 hy)

theorem given_not_declared {t : Specification} (h : WellNamedMatches (t.given.map (·.name)) t.matchList) :
    ∀ l ∈ t.given, l.name ∉ declaredInMatches t.matchList := fun l hl hd =>
  wellNamed_declared _ _ h _ (by rw [← declaredInMatches_eq]; exact hd) (List.mem_map_of_mem hl)

/-- What the matches of a path to a child specification declare, the projection names. -/
theorem declaredIn_paths : ∀ (p : Projection) {x : List Match × Projection}, x ∈ p.paths →
    ∀ y ∈ declaredInMatches x.1, y ∈ p.allLabels
  | p, x, hx, y, hy => by
    rcases mem_paths.mp hx with rfl | ⟨c, hc, z, hz, rfl⟩
    · simp [declaredInMatches] at hy
    · rw [declaredInMatches_append, List.mem_append] at hy
      exact allLabels_child hc (hy.imp_right fun hy => .inr (declaredIn_paths c.2 hz y hy))
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

/-- **Gates are in scope and well named**: each bound to a label in scope,
labelled anew with an ordinary label, its conditions in scope and well named
there, none declaring a gate's label. -/
theorem gates_scoped : ∀ (gs : List (Name × Label × List Condition)) {A : List Name},
    (∀ g ∈ gs, g.2.1.name ∈ A ∧ g.1 ∉ A ∧ isReserved g.1 = false ∧ ScopedConditions A A g.2.2 ∧
      WellNamedConditions A g.2.2 ∧ ∀ y ∈ gs.map (·.1), y ∉ declaredInConditions g.2.2) →
    (gs.map (·.1)).Nodup → ScopedMatches A (gatesOf gs) ∧ WellNamedMatches A (gatesOf gs)
  | [], _, _, _ => ⟨trivial, trivial⟩
  | (x, l, cs) :: gs, A, h, hnd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h hnd
    obtain ⟨⟨hl, hx, hr, hs, hw, hd⟩, h⟩ := h
    have sub : ∀ y ∈ A, y ∈ x :: A := fun _ => List.mem_cons_of_mem _
    have widen : ∀ {cs}, x ∉ declaredInConditions cs → WellNamedConditions A cs → WellNamedConditions (x :: A) cs :=
      fun hx' => wellNamedConditions_widen _ A _ fun y hy => (List.mem_cons.mp hy).elim (fun e => .inr (e ▸ hx')) .inl
    obtain ⟨r1, r2⟩ := gates_scoped gs (A := x :: A) (fun g hg => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h g hg
      exact ⟨sub _ h1, fun e => (List.mem_cons.mp e).elim (fun e => hnd.1 (e ▸ List.mem_map_of_mem hg)) h2, h3,
        scopedConditions_mono _ _ _ _ _ sub sub h4, widen h6.1 h5, h6.2⟩) hnd.2
    exact ⟨⟨⟨hl, scopedConditions_mono _ _ _ _ _ sub (fun _ => id) hs⟩, r1⟩, hx, hr, ⟨trivial, widen hd.1 hw⟩, r2⟩

/-- **Lifting the conditions on the givens keeps every descendant well formed.** -/
theorem wellFormed_liftGivens_descendants {t : Specification} (h : ∀ d ∈ t.descendants, WellFormed d) :
    ∀ d ∈ t.liftGivens.descendants, WellFormed d := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have h0 := h _ (mem_descendants (mem_paths.mpr (.inl rfl)))
  simp only [List.append_nil] at h0
  have hd := h _ (mem_descendants hx)
  obtain ⟨hnd, hfresh, hgs, -, -⟩ := liftGates_spec t
  -- What the lifted conditions and the rest declare, the specification names.
  have hlab : ∀ y, y ∈ (liftGates t).map (·.1) → y ∉ t.labels := fun y hy => (hfresh y hy).1
  obtain ⟨g1, g2⟩ := gates_scoped (liftGates t) (A := t.given.map (·.name)) (fun g hg => by
    obtain ⟨hl, hc⟩ := hgs g hg
    have hb : ∀ c ∈ g.2.2, ScopedCondition (t.given.map (·.name)) (t.given.map (·.name)) c ∧
        WellNamedCondition (t.given.map (·.name)) c := fun c hc' => by
      obtain ⟨⟨m, hm, hcm⟩, hh⟩ := hc c hc'
      obtain ⟨-, hp, hfree, -⟩ := givenHost_some hh
      cases c with
      | path => simp [Condition.isPath] at hp
      | existential e b => exact condition_scoped h0.inScope h0.wellNamed hm hcm hfree
    refine ⟨List.mem_map_of_mem hl, fun e => hlab g.1 (List.mem_map_of_mem hg) (mem_labels.mpr (.inl e)),
      (hfresh g.1 (List.mem_map_of_mem hg)).2, (scopedConditions_iff _).mpr fun c hc => (hb c hc).1,
      (wellNamedConditions_iff _).mpr fun c hc => (hb c hc).2, fun y hy hy' => hlab y hy (mem_labels.mpr ?_)⟩
    obtain ⟨c, hc', hy'⟩ := mem_declaredInConditions_iff.mp hy'
    exact .inr (.inl ((labels_of_condition (hc c hc').1).2 hy'))) hnd
  let p := fun c => (givenHost t.given t.matchList c).isNone
  have hL := scopedMatches_append.mp hd.inScope
  have hLw := wellNamedMatches_append.mp hd.wellNamed
  obtain ⟨k1, k2⟩ := keepConditions_scoped p hL.1 hLw.1
  let f := gateLabel (gateLinks (liftGates t))
  have hfix := gateLabel_fixes p (given_not_declared h0.wellNamed)
  have hkn : names (relabelMatches f (keepConditions p t.matchList)) = names t.matchList := by
    rw [names_relabel_fixed hfix, names_keepConditions]
  have ha : scopeAfter (t.given.map (·.name)) (relabelMatches f (keepConditions p t.matchList)) =
      scopeAfter (t.given.map (·.name)) t.matchList := by
    rw [scopeAfter_eq, scopeAfter_eq, hkn]
  have hm : (t.liftGivens.matchList ++ x.1).map (·.unknown.name) = (liftGates t).map (·.1) ++ names (t.matchList ++ x.1) := by
    rw [liftGivens_matchList, ← names, names_append, names_append, names_gatesOf, hkn, names_append, List.append_assoc]
  have hsub : ∀ y ∈ t.given.map (·.name), y ∈ scopeAfter (t.given.map (·.name)) (gatesOf (liftGates t)) :=
    fun y hy => by rw [scopeAfter_eq]; exact List.mem_append_right _ hy
  refine ⟨hd.givensOrdinary, ?_, ?_, fun y hy => (hd.projected y hy).imp_right fun h => by rw [hm]; exact List.mem_append_right _ h⟩
  · rw [liftGivens_matchList, List.append_assoc, scopedMatches_append, scopedMatches_append]
    refine ⟨g1, scopedMatches_mono _ _ _ (fun y hy => ?_) (scopedMatches_relabel (f := f) k1),
      scopedMatches_mono _ _ _ (fun y hy => ?_) (ha ▸ hL.2)⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      by_cases e : f z = z
      · show f z ∈ _; rw [e]; exact hsub z hz
      · refine (gateLabel_moves (S := scopeAfter (t.given.map (·.name)) (gatesOf (liftGates t))) (fun q hq => ?_) z e).2
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
        refine ⟨hsub _ (List.mem_map_of_mem ((hgs g hg).1)), ?_⟩
        rw [scopeAfter_eq, names_gatesOf]; exact List.mem_append_left _ (List.mem_reverse.2 (List.mem_map_of_mem hg))
    · simp only [scopeAfter_eq, names_relabel_fixed hfix, liftGivens_given, List.mem_append] at hy ⊢
      exact hy.imp_right .inr
  · rw [liftGivens_matchList, List.append_assoc, wellNamedMatches_append]
    refine ⟨g2, wellNamedMatches_widen _ _ _ (fun y hy => ?_) (wellNamedMatches_append.mpr
      ⟨wellNamedMatches_relabel _ _ k2 hfix, ha ▸ hLw.2⟩)⟩
    rw [scopeAfter_eq, List.mem_append, List.mem_reverse, names_gatesOf] at hy
    refine hy.symm.imp id fun hy hy' => hlab y hy (mem_labels.mpr (.inr ?_))
    rw [declaredInMatches_append, List.mem_append, declaredIn_relabel_fixed hfix] at hy'
    exact hy'.elim (fun h => .inl (labels_keepConditions.2 h)) fun h => .inr (.inr (declaredIn_paths _ hx y h))

/-- **Placing onto the givens keeps every descendant well formed.** -/
theorem wellFormed_placeGivens_descendants {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d) :
    ∀ d ∈ s.placeGivens.descendants, WellFormed d :=
  wellFormed_liftGivens_descendants (wellFormed_place_descendants h)

/-! ## Placing onto the givens keeps what is declared, and the path conditions -/

theorem movable_gatesOf (gs : List (Name × Label × List Condition)) (h : ∀ g ∈ gs, ∀ c ∈ g.2.2, c.isPath = false) :
    movable (gatesOf gs) = gs.flatMap (·.2.2) := by
  simp only [movable, gatesOf, gateMatch, List.flatMap_map]
  refine flatMap_congr fun g hg => ?_
  rw [Match.conditions_mk, List.filter_cons_of_neg (by simp [Condition.isPath]), List.filter_eq_self.mpr]
  exact fun c hc => by simp [h g hg c hc]

theorem movable_keepConditions (p : Condition → Bool) (L : List Match) :
    movable (keepConditions p L) = (movable L).filter p := by
  simp only [movable, keepConditions, List.flatMap_map, List.filter_flatMap, List.filter_filter, Match.conditions_mk,
    Bool.and_comm]

/-- **Lifting the conditions on the givens declares the gates' labels, and
what the level declared**, when the givens are named once: each lifted
condition goes onto one gate. -/
theorem declared_liftGivens {t : Specification} (hg : (t.given.map (·.name)).Nodup)
    (hw : WellNamedMatches (t.given.map (·.name)) t.matchList) :
    (declaredInMatches t.liftGivens.matchList).Perm ((liftGates t).map (·.1) ++ declaredInMatches t.matchList) := by
  obtain ⟨-, -, hgs, -, hperm⟩ := liftGates_spec t
  let p := fun c => (givenHost t.given t.matchList c).isNone
  have hmov : (movable (gatesOf (liftGates t) ++ keepConditions p t.matchList)).Perm (movable t.matchList) := by
    rw [movable, List.flatMap_append, ← movable, ← movable,
      movable_gatesOf _ fun g hg c hc => (givenHost_some ((hgs g hg).2 c hc).2).2.1, movable_keepConditions]
    have e : (fun c => (givenHost t.given t.matchList c).isSome) = fun c => !p c :=
      funext fun c => by simp only [p]; cases givenHost t.given t.matchList c <;> rfl
    have := hperm hg
    rw [e] at this
    exact (this.append_right _).trans (List.perm_append_comm.trans (List.filter_append_perm p _))
  rw [liftGivens_matchList, declaredInMatches_append, declaredIn_relabel_fixed (gateLabel_fixes p (given_not_declared hw)),
    ← declaredInMatches_append]
  refine (declaredIn_perm _).trans ?_
  rw [names_append, names_gatesOf, names_keepConditions, List.append_assoc]
  exact (((declaredInConditions_perm hmov).append_left _).trans (declaredIn_perm _).symm).append_left _

/-- **Lifting the conditions on the givens keeps every match rooted**: each
gate has its path condition to the given, each match keeps its own, and a
lifted condition's matches are those it had. -/
theorem rooted_liftGivens {t : Specification} (h : RootedMatches t.matchList) : RootedMatches t.liftGivens.matchList := by
  obtain ⟨-, -, hgs, -, -⟩ := liftGates_spec t
  rw [rootedMatches_iff] at h
  have hc : ∀ m ∈ t.matchList, ∀ e b, .existential e b ∈ m.conditions → RootedMatches b := fun m hm =>
    (rootedConditions_existentials _).1 (h m hm).2
  rw [liftGivens_matchList, rootedMatches_append]
  refine ⟨(rootedMatches_iff _).2 fun m hm => ?_, rootedMatches_relabel _ ((rootedMatches_iff _).2 fun m hm => ?_)⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    refine ⟨⟨_, List.mem_cons_self, rfl⟩, (rootedConditions_existentials _).2 fun e b hb => ?_⟩
    rcases List.mem_cons.mp hb with hb | hb
    · cases hb
    · obtain ⟨⟨m', hm', hcm⟩, -⟩ := (hgs g hg).2 _ hb
      exact hc m' hm' e b hcm
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    obtain ⟨⟨c, hcm, hp⟩, -⟩ := h m' hm'
    refine ⟨⟨c, List.mem_filter.mpr ⟨hcm, ?_⟩, hp⟩, (rootedConditions_existentials _).2 fun e b hb =>
      hc m' hm' e b (List.mem_filter.mp hb).1⟩
    cases c with
    | path => simp [givenHost]
    | existential => simp [Condition.isPath] at hp

/-- **Lifting the conditions on the givens keeps every descendant rooted.** -/
theorem rooted_liftGivens_descendants {t : Specification} (h : ∀ d ∈ t.descendants, RootedMatches d.matchList) :
    ∀ d ∈ t.liftGivens.descendants, RootedMatches d.matchList := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have h0 := h _ (mem_descendants (mem_paths.mpr (.inl rfl)))
  simp only [List.append_nil] at h0
  exact rootedMatches_append.mpr ⟨rooted_liftGivens h0, (rootedMatches_append.mp (h _ (mem_descendants hx))).2⟩

/-- **Placing onto the givens keeps every descendant rooted.** -/
theorem rooted_placeGivens_descendants {s : Specification} (h : ∀ d ∈ s.descendants, RootedMatches d.matchList) :
    ∀ d ∈ s.placeGivens.descendants, RootedMatches d.matchList :=
  rooted_liftGivens_descendants (rooted_place_descendants h)

/-- **Lifting the conditions on the givens declares, in each descendant, the
gates' labels and what the descendant declared**, when the givens are named
once. -/
theorem declared_liftGivens_descendants {t : Specification} (hg : (t.given.map (·.name)).Nodup)
    (hw : WellNamedMatches (t.given.map (·.name)) t.matchList) :
    ∀ d ∈ t.liftGivens.descendants, ∃ d' ∈ t.descendants,
      (declaredInMatches d.matchList).Perm ((liftGates t).map (·.1) ++ declaredInMatches d'.matchList) := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  refine ⟨_, mem_descendants hx, ?_⟩
  simp only [declaredInMatches_append, ← List.append_assoc]
  exact (declared_liftGivens hg hw).append_right _

end JinagaSpec
