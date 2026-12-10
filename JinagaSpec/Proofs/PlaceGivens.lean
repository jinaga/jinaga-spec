import JinagaSpec.PlaceGivens
import JinagaSpec.Proofs.Place
import JinagaSpec.Proofs.GivenConditions

/-!
# Placement onto the givens reads what the specification reads (T14)

`placeGivens_read`: on a graph that holds each fact once, the placed
specification reads the same rows, in the same order and with the same
multiplicity. `placeGivens_readsOf`: with child specifications, the same
results, as lists, when every descendant is well formed; `placeGivens_reads`
as sets. That every descendant of the placed specification is well formed is
not proved here (`wellFormed_place` gives the top level of `place`).

A level reads as its path conditions, filtered by its existential conditions
at each solution (`evalMatches_paths_filter`): an existential condition's
truth does not read the match it is written on (`holds_host`), and at a
solution of the whole level it reads what it read where it was written, since
the matches after it bind no label in its scope. So moving existential
conditions among a level's matches keeps the list of solutions, not only the
set (`evalMatches_rehost`), and a condition that names only givens is a test
of the givens (`evalMatches_strip`). A gate has one solution while its
conditions hold, binding only its fresh label (`evalMatches_gate`), and
binding a label no match names changes nothing they read
(`evalMatches_bind_fresh`).
-/
namespace JinagaSpec

variable {G : Graph}

/-! ## A level is its path conditions, filtered -/

theorem all_filter_split {α : Type} (p q : α → Bool) (l : List α) :
    l.all p = ((l.filter q).all p && (l.filter (!q ·)).all p) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter]
  refine ⟨fun h => ⟨fun x hx => h x hx.1, fun x hx => h x hx.1⟩, fun ⟨h1, h2⟩ x hx => ?_⟩
  cases hq : q x
  · exact h2 x ⟨hx, by simp [hq]⟩
  · exact h1 x ⟨hx, hq⟩

theorem movable_cons (u : Label) (cs : List Condition) (L : List Match) :
    movable (.mk u cs :: L) = cs.filter (!·.isPath) ++ movable L := by simp [movable]

/-- **A level reads as its path conditions, filtered by its existential
conditions** at each solution, read at any host. -/
theorem evalMatches_paths_filter : ∀ (L : List Match) (S : List Name) (env : Env),
    ScopedMatches S L → WellNamedMatches S L →
    evalMatches G env L = (evalMatches G env (L.map Match.paths)).filter fun σ => (movable L).all (holds G σ "")
  | [], _, env, _, _ => by simp [evalMatches, movable]
  | .mk u cs :: rest, S, env, ⟨hcs, hrest⟩, ⟨_, _, _, hwr⟩ => by
    simp only [evalMatches, List.map_cons, Match.paths, List.filter_flatMap, movable_cons, List.all_append]
    refine flatMap_congr fun f _ => ?_
    let e := env.bind u.name f.id
    -- At a solution of the rest, each condition of `u` reads what it reads at `e`.
    have hconst : ∀ σ ∈ evalMatches G e (rest.map Match.paths),
        (cs.filter (!·.isPath)).all (holds G σ "") = (cs.filter (!·.isPath)).all (holds G e u.name) := by
      intro σ hσ
      have hag : Agree (u.name :: S) e σ := fun x hx => (evalMatches_frame hσ x fun h =>
        wellNamed_names_notin hwr x (by rw [← names, names_paths] at h; exact h) hx).symm
      refine all_congr_mem fun c hc => ?_
      obtain ⟨hc, hp⟩ := List.mem_filter.mp hc
      rw [holds_host (by simpa using hp) σ "" u.name,
        holds_agree G c u.name S e σ ((scopedConditions_iff _).mp hcs c hc) hag]
    rw [allHold_split' cs, evalMatches_paths_filter rest (u.name :: S) e hrest hwr]
    cases allHold G e u.name (cs.filter (·.isPath)) with
    | false => simp
    | true =>
      have hf := List.filter_congr (p := fun σ => (cs.filter (!·.isPath)).all (holds G σ "") && (movable rest).all (holds G σ ""))
        (q := fun σ => (cs.filter (!·.isPath)).all (holds G e u.name) && (movable rest).all (holds G σ ""))
        fun σ hσ => by rw [hconst σ hσ]
      simp only [Bool.true_and, ite_true]; rw [hf]
      cases (cs.filter (!·.isPath)).all (holds G e u.name) <;> simp
where
  allHold_split' {σ : Env} {u : Name} (cs : List Condition) :
      allHold G σ u cs = (allHold G σ u (cs.filter (·.isPath)) && (cs.filter (!·.isPath)).all (holds G σ u)) := by
    rw [allHold_eq_all, allHold_eq_all, all_filter_split _ Condition.isPath]

theorem all_congr_iff {α : Type} {l l' : List α} (p : α → Bool) (h : ∀ a, a ∈ l ↔ a ∈ l') : l.all p = l'.all p := by
  simp only [List.all_eq, h]

/-! ## Rehosting keeps the list of solutions -/

theorem paths_rehost (L : List Match) : (rehost L).map Match.paths = L.map Match.paths :=
  List.ext_getElem (by simp [length_rehost]) fun i h _ => by
    have h0 : ((movable L).filter (hostOf L · == i)).filter (·.isPath) = [] :=
      List.filter_eq_nil_iff.mpr fun c hc => by
        obtain ⟨m, -, hc⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
        simpa using (List.mem_filter.mp hc).2
    simp only [List.getElem_map, getElem_rehost, Match.paths,
      List.filter_append, h0, List.append_nil, List.filter_filter, Bool.and_self]
    split; rename_i h; simp [h]

theorem mem_movable_rehost {L : List Match} {c : Condition} : c ∈ movable (rehost L) ↔ c ∈ movable L := by
  constructor
  · intro h
    obtain ⟨m, hm, hc⟩ := List.mem_flatMap.mp h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨hc, hp⟩ := List.mem_filter.mp hc
    rw [getElem_rehost] at hc
    rcases List.mem_append.mp hc with hc | hc
    · simp [(List.mem_filter.mp hc).2] at hp
    · exact (List.mem_filter.mp hc).1
  · intro h
    have hl : hostOf L c < (rehost L).length := by
      rw [length_rehost]; exact hostOf_lt (by rintro rfl; simp [movable] at h)
    refine List.mem_flatMap.mpr ⟨_, List.getElem_mem hl, List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [getElem_rehost]; exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simp⟩)
    · obtain ⟨m, -, hc⟩ := List.mem_flatMap.mp h; exact (List.mem_filter.mp hc).2

/-- **Rehosting keeps the list of solutions** of a level in scope and well
named: the same solutions, in the same order, as often. -/
theorem evalMatches_rehost {L : List Match} {S : List Name} (hs : ScopedMatches S L) (hw : WellNamedMatches S L)
    (env : Env) : evalMatches G env (rehost L) = evalMatches G env L := by
  obtain ⟨hs', hw'⟩ := rehost_scoped hs hw
  rw [evalMatches_paths_filter _ S env hs' hw', evalMatches_paths_filter _ S env hs hw, paths_rehost]
  exact List.filter_congr fun σ _ => all_congr_iff _ fun _ => mem_movable_rehost

/-- **A level placed has the list of solutions of the level** (`placeLevel`). -/
theorem evalMatches_placeLevel {ms : List Match} {A : List Name} (hs : ScopedMatches A ms) (hw : WellNamedMatches A ms)
    (env : Env) : evalMatches G env (placeLevel ms) = evalMatches G env ms := by
  obtain ⟨p1, p2, p3⟩ := placeIn_spec (G := G) ms A hs hw
  rw [placeLevel, evalMatches_rehost p1 p2, p3]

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

theorem mem_declaredInConditions {c : Condition} :
    ∀ {cs : List Condition}, c ∈ cs → ∀ x ∈ declaredInCondition c, x ∈ declaredInConditions cs
  | _ :: _, .head _, _, hx => by simp [declaredInConditions, hx]
  | _ :: _, .tail _ h, _, hx => by simp [declaredInConditions, mem_declaredInConditions h _ hx]

/-- A label no match of a level names or declares, no condition of it does. -/
theorem fresh_conditions {x : Name} {m : Match} : ∀ {ms : List Match}, m ∈ ms →
    x ∉ usedInMatches ms → x ∉ declaredInMatches ms → x ∉ usedInConditions m.conditions ∧ x ∉ declaredInConditions m.conditions
  | [], h, _, _ => absurd h List.not_mem_nil
  | .mk _ _ :: _, h, hu, hd => by
    simp only [usedInMatches, declaredInMatches, List.mem_append, List.mem_cons, not_or] at hu hd
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hu.1, hd.1.2⟩
    · exact fresh_conditions h hu.2 hd.2

/-- An existential condition reads the same with a label it never names bound. -/
theorem holds_existential_bind_fresh {x : Name} {c : Condition} (hc : c.isPath = false)
    (hu : x ∉ usedInCondition c) (hd : x ∉ declaredInCondition c) (env : Env) (v : FactId) (u u' : Name) :
    holds G (env.bind x v) u c = holds G env u' c := by
  cases c with
  | path => simp [Condition.isPath] at hc
  | existential e ms => simp [holds, evalMatches_bind_fresh v ms env hu hd]

/-- **A gate has one solution while its conditions hold, and none
otherwise**, on a graph that holds each fact once and its given: it binds
only its own label, to the given's fact. -/
theorem evalMatches_gate {x : Name} {l : Label} {cs : List Condition} {rest : List Match} {env : Env}
    (hG : (G.map (·.id)).Nodup) {id : FactId} (hid : env l.name = some id) {f : Fact} (hf : G.factOf id = some f)
    (hft : f.type = l.type) (hxl : x ≠ l.name) (hcs : ∀ c ∈ cs, c.isPath = false)
    (hxc : x ∉ usedInConditions cs) (hxcd : x ∉ declaredInConditions cs)
    (hxr : x ∉ usedInMatches rest) (hxrd : x ∉ declaredInMatches rest) :
    evalMatches G env (gateMatch x l cs :: rest) =
      if cs.all (holds G env "") then (evalMatches G env rest).map (·.bind x id) else [] := by
  have hfid : f.id = id := by simpa using List.find?_some hf
  have hfG := Graph.mem_of_factOf_eq_some hf
  have hc : ∀ v, allHold G (env.bind x v) x cs = cs.all (holds G env "") := fun v => by
    rw [allHold_eq_all]
    refine all_congr_mem fun c hc => holds_existential_bind_fresh (hcs c hc)
      (fun h => hxc (mem_usedInConditions hc x h)) (fun h => hxcd (mem_declaredInConditions hc x h)) env v x ""
  have hp : ∀ f' : Fact, PathCondition.holds G (env.bind x f'.id) x ⟨[], l.name, []⟩ = decide (f'.id = id) := fun f' => by
    simp [PathCondition.holds, Env.bind, Ne.symm hxl, hid, Graph.walk]
  -- The facts of the given's type with its id: the given's fact, once.
  have hone : (G.filter (·.type == l.type)).filter (fun a : Fact => decide (a.id = id)) = [f] := by
    have hsub : ((G.filter (·.type == l.type)).filter (fun a : Fact => decide (a.id = id))).map (·.id) ⊆ [id] := fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      simpa using (List.mem_filter.mp hb).2
    have hnd : (((G.filter (·.type == l.type)).filter (fun a : Fact => decide (a.id = id))).map (·.id)).Nodup :=
      hG.sublist (List.Sublist.map _ ((List.filter_sublist).trans List.filter_sublist))
    have hlen := hnd.length_le_of_subset hsub
    have hmem : f ∈ (G.filter (·.type == l.type)).filter (fun a : Fact => decide (a.id = id)) := by simp [hfG, hft, hfid]
    generalize (G.filter (·.type == l.type)).filter (fun a : Fact => decide (a.id = id)) = L at hmem hlen
    match L, hmem, hlen with
    | [], hm, _ => exact absurd hm List.not_mem_nil
    | [_], hm, _ => rw [List.mem_singleton.mp hm]
    | _ :: _ :: _, _, hl => simp at hl
  simp only [gateMatch, evalMatches, allHold, holds, hc, hp, evalMatches_bind_fresh _ rest env hxr hxrd]
  cases cs.all (holds G env "")
  · simp
  · simp only [Bool.and_true, flatMap_ite_filter, hone, ite_true]
    simp [hfid]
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
after them read their solutions, each with the gates' labels bound; otherwise
nothing. The gates' labels are new: named nowhere but by the gates, each once. -/
theorem evalMatches_gates (hG : (G.map (·.id)).Nodup) {env : Env} : ∀ (gs : List (Name × Label × List Condition))
    (rest : List Match), (∀ g ∈ gs, G.has env g.2.1) → (gs.map (·.1)).Nodup →
    (∀ g ∈ gs, ∀ c ∈ g.2.2, c.isPath = false) →
    (∀ x ∈ gs.map (·.1), x ∉ usedInMatches (gatesOf gs) ∧ x ∉ usedInMatches rest ∧ x ∉ declaredInMatches rest ∧
      ∀ g ∈ gs, x ∉ declaredInConditions g.2.2) →
    ∃ bs : List (Name × FactId), bs.map (·.1) = gs.map (·.1) ∧
      evalMatches G env (gatesOf gs ++ rest) =
        if (gs.flatMap (·.2.2)).all (holds G env "") then (evalMatches G env rest).map (bindAll bs) else []
  | [], rest, _, _, _, _ => ⟨[], rfl, by simp [gatesOf, bindAll]⟩
  | (x, l, cs) :: gs, rest, hhas, hnd, hp, hfresh => by
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hnd hfresh hhas hp
    obtain ⟨bs, hbs, ih⟩ := evalMatches_gates hG gs rest hhas.2 hnd.2 hp.2 fun y hy => by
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
    refine ⟨(x, id) :: bs, by simp [hbs], ?_⟩
    have := evalMatches_gate hG hid hf hft (hu _ List.mem_cons_self).1 hp.1 (hu _ List.mem_cons_self).2 h4.1 hxu hxd
    simp only [gatesOf, List.map_cons, List.cons_append] at this ih ⊢
    rw [this, ih, List.flatMap_cons, List.all_append]
    cases cs.all (holds G env "") <;> cases (gs.flatMap (·.2.2)).all (holds G env "") <;>
      simp [bindAll, Function.comp_def]

/-! ## The gates' labels -/

theorem freshLabels_fresh {used : List Name} {k : Nat} {x : Name} (h : x ∈ freshLabels used k) : x ∉ used := by
  simpa using (List.mem_filter.mp (List.mem_of_mem_take h)).2

theorem freshLabels_nodup (used : List Name) (k : Nat) : (freshLabels used k).Nodup :=
  ((List.take_sublist _ _).trans List.filter_sublist).nodup (givenCandidates_nodup _)

theorem length_filter_add {α : Type} (f : α → Bool) (l : List α) :
    (l.filter f).length + (l.filter (!f ·)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h] <;> omega

/-- There are `k` fresh labels: at most `used.length` of the
`used.length + k + 1` candidates are used. -/
theorem length_freshLabels (used : List Name) (k : Nat) : (freshLabels used k).length = k := by
  have hnd := givenCandidates_nodup (used.length + k)
  have h1 := (hnd.sublist List.filter_sublist).length_le_of_subset (l₂ := used)
    (l₁ := (("given" :: (List.range (used.length + k)).map fun i => s!"given{i + 2}").filter fun x => !!used.contains x))
    fun x hx => by simpa using (List.mem_filter.mp hx).2
  have h2 := length_filter_add (fun x => !used.contains x) ("given" :: (List.range (used.length + k)).map fun i => s!"given{i + 2}")
  simp only [freshLabels, List.length_take]
  simp only [Bool.not_not, List.length_cons, List.length_map, List.length_range] at h1 h2
  omega

/-! ## Lifting the conditions on the givens keeps the rows -/

theorem mem_labels {s : Specification} {y : Name} : y ∈ s.labels ↔ y ∈ s.given.map (·.name) ∨
    y ∈ declaredInMatches s.matchList ∨ y ∈ usedInMatches s.matchList ∨ y ∈ s.projection.allLabels := by
  have h0 : s.given.flatMap (fun _ => ([] : List Condition)) = [] := by induction s.given <;> simp [*]
  simp [Specification.labels, ConditionedSpecification.labels, ConditionedSpecification.ofSpecification,
    ConditionedSpecification.conditions, List.flatMap_map, h0, declaredInConditions, usedInConditions]

theorem mem_usedInConditions_iff {y : Name} : ∀ {cs : List Condition}, y ∈ usedInConditions cs ↔ ∃ c ∈ cs, y ∈ usedInCondition c
  | [] => by simp [usedInConditions]
  | _ :: _ => by simp [usedInConditions, mem_usedInConditions_iff]

theorem mem_declaredInConditions_iff {y : Name} :
    ∀ {cs : List Condition}, y ∈ declaredInConditions cs ↔ ∃ c ∈ cs, y ∈ declaredInCondition c
  | [] => by simp [declaredInConditions]
  | _ :: _ => by simp [declaredInConditions, mem_declaredInConditions_iff]

/-- What a condition of a level names or declares, the level does. -/
theorem labels_of_condition {y : Name} {c : Condition} : ∀ {L : List Match}, (∃ m ∈ L, c ∈ m.conditions) →
    (y ∈ usedInCondition c → y ∈ usedInMatches L) ∧ (y ∈ declaredInCondition c → y ∈ declaredInMatches L)
  | [], ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | .mk u cs :: rest, ⟨m, hm, hc⟩ => by
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [Match.conditions_mk] at hc
      exact ⟨fun h => by simp [usedInMatches, mem_usedInConditions hc y h],
        fun h => by simp [declaredInMatches, mem_declaredInConditions hc y h]⟩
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
each solution, and changes nothing else**, while the givens are facts of a
graph that holds each fact once. -/
theorem evalMatches_liftGivens {t : Specification} (hwf : WellFormed t) (hG : (G.map (·.id)).Nodup) (env : Env)
    (hall : t.given.all (G.has env) = true) : ∃ bs : List (Name × FactId), (∀ y ∈ bs.map (·.1), y ∉ t.labels) ∧
      evalMatches G env t.liftGivens.matchList = (evalMatches G env t.matchList).map (bindAll bs) := by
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
  obtain ⟨bs, hbs, hg⟩ := evalMatches_gates hG gs (keepConditions p L)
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
  refine ⟨bs, fun y h => hfresh y (by rwa [hbs, hxs] at h), ?_⟩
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
  cases ((movable L).filter (!p ·)).all (holds G env "") <;> rfl

/-- **Lifting the conditions on the givens keeps the rows** of a
well-formed specification, in order and as often, on a graph that holds each
fact once. -/
theorem liftGivens_read {t : Specification} (hwf : WellFormed t) (hG : (G.map (·.id)).Nodup) (env : Env) :
    t.liftGivens.read G env = t.read G env := by
  simp only [Specification.read, Specification.evaluate, liftGivens_given, liftGivens_projection]
  by_cases hall : t.given.all (G.has env) = true
  · obtain ⟨bs, hfresh, he⟩ := evalMatches_liftGivens hwf hG env hall
    simp only [hall, ite_true, he, List.map_map]
    exact List.map_congr_left fun σ _ => List.map_congr_left fun y hy => bindAll_off bs σ y fun h =>
      hfresh y h (mem_labels.mpr (Or.inr (Or.inr (Or.inr (Projection.labels_sub_allLabels _ y hy)))))
  · simp [hall]

/-! ## Placing keeps the rows and well-formedness -/

theorem names_placeIn : ∀ ms : List Match, names (placeIn ms) = names ms
  | [] => by rw [placeIn]
  | .mk u cs :: rest => by
    have := names_placeIn rest
    rw [placeIn]; simp only [names, List.map_cons, Match.unknown_mk] at this ⊢; rw [this]

theorem names_placeLevel (ms : List Match) : names (placeLevel ms) = names ms := by
  rw [placeLevel, names_rehost, names_placeIn]

/-- **Placing keeps a well-formed specification well formed**, at its top level. -/
theorem wellFormed_place {s : Specification} (hwf : WellFormed s) : WellFormed s.place := by
  obtain ⟨p1, p2, -⟩ := placeIn_spec (G := []) s.matchList _ hwf.inScope hwf.wellNamed
  obtain ⟨q1, q2⟩ := rehost_scoped p1 p2
  refine ⟨hwf.givensOrdinary, q1, q2, fun x hx => ?_⟩
  simp only [Specification.place, labels_place] at hx ⊢
  have : x ∈ names (placeLevel s.matchList) ↔ x ∈ names s.matchList := by rw [names_placeLevel]
  simpa [names] using (hwf.projected x hx).imp id this.mpr

/-- **Placing keeps the rows** of a well-formed specification, in order and as often. -/
theorem place_read {s : Specification} (hwf : WellFormed s) (env : Env) : s.place.read G env = s.read G env := by
  simp only [Specification.read, Specification.evaluate, Specification.place, labels_place,
    evalMatches_placeLevel hwf.inScope hwf.wellNamed]

/-- **The specification placed onto its givens reads its rows**, in the same
order and as often, when it is well formed, on a graph that holds each fact
once (`Specification.placeGivens`). -/
theorem placeGivens_read {s : Specification} (hwf : WellFormed s) (hG : (G.map (·.id)).Nodup) (env : Env) :
    s.placeGivens.read G env = s.read G env := by
  rw [Specification.placeGivens, liftGivens_read (wellFormed_place hwf) hG, place_read hwf]

/-! ## With child specifications -/

/-- **Placing keeps the results of every child specification**, when each
path's matches are in scope and well named after the parent's. -/
theorem placeProjection_resultsAt {A : List Name} : ∀ (p : Projection) (ms : List Match),
    (∀ x ∈ p.paths, ScopedMatches A (ms ++ x.1) ∧ WellNamedMatches A (ms ++ x.1)) →
      ∀ σ, (placeProjection p).resultsAt G σ = p.resultsAt G σ
  | p, ms, h, σ => by
    rw [resultsAt_eq, resultsAt_eq, labels_place, children_place, List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    have hc' := fun y (hy : y ∈ c.2.paths) => h _ (mem_paths.mpr (.inr ⟨c, hc, y, hy, rfl⟩))
    obtain ⟨hs, hw⟩ := hc' _ (mem_paths.mpr (.inl rfl))
    simp only [List.append_nil] at hs hw
    simp only [Function.comp_apply]
    rw [evalMatches_placeLevel (scopedMatches_append.mp hs).2 (wellNamedMatches_append.mp hw).2]
    exact List.map_congr_left fun τ _ => placeProjection_resultsAt c.2 (ms ++ c.1)
      (fun y hy => by rw [List.append_assoc]; exact hc' y hy) τ
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

/-- **Placing keeps the results**, child specifications included, in order
and as often, when every descendant is well formed. -/
theorem place_readsOf {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d) (env : Env) :
    s.place.readsOf G env = s.readsOf G env := by
  have hp : ∀ x ∈ s.projection.paths, ScopedMatches (s.given.map (·.name)) (s.matchList ++ x.1) ∧
      WellNamedMatches (s.given.map (·.name)) (s.matchList ++ x.1) := fun x hx =>
    have hd := h _ (mem_descendants hx); ⟨hd.inScope, hd.wellNamed⟩
  have h0 := h _ (mem_descendants (mem_paths.mpr (.inl rfl)))
  simp only [List.append_nil] at h0
  simp only [Specification.readsOf, Specification.place, Projection.resultsOf,
    evalMatches_placeLevel h0.inScope h0.wellNamed]
  split
  · exact List.map_congr_left fun σ _ => placeProjection_resultsAt _ _ hp σ
  · rfl

/-- **Lifting the conditions on the givens keeps the results**, child
specifications included, in order and as often. -/
theorem liftGivens_readsOf {t : Specification} (hwf : WellFormed t) (hG : (G.map (·.id)).Nodup) (env : Env) :
    t.liftGivens.readsOf G env = t.readsOf G env := by
  simp only [Specification.readsOf, Projection.resultsOf, liftGivens_given, liftGivens_projection]
  by_cases hall : t.given.all (G.has env) = true
  · obtain ⟨bs, hfresh, he⟩ := evalMatches_liftGivens hwf hG env hall
    simp only [hall, ite_true, he, List.map_map]
    exact List.map_congr_left fun σ _ => resultsAt_bindAll bs σ _ fun y hy h =>
      hfresh y hy (mem_labels.mpr (.inr (.inr (.inr h))))
  · simp [hall]

/-- **The specification placed onto its givens reads its results**, child
specifications included, in the same order and as often, when every
descendant is well formed, on a graph that holds each fact once. -/
theorem placeGivens_readsOf {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d)
    (hG : (G.map (·.id)).Nodup) (env : Env) : s.placeGivens.readsOf G env = s.readsOf G env := by
  have h0 := h _ (mem_descendants (mem_paths.mpr (.inl rfl)))
  simp only [List.append_nil] at h0
  rw [Specification.placeGivens, liftGivens_readsOf (wellFormed_place h0) hG, place_readsOf h]

theorem placeGivens_reads {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d)
    (hG : (G.map (·.id)).Nodup) (env : Env) (r : Result) : s.placeGivens.Reads G env r ↔ s.Reads G env r := by
  rw [reads_iff_readsOf, reads_iff_readsOf, placeGivens_readsOf h hG]

end JinagaSpec
