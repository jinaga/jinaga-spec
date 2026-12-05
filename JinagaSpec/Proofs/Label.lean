import JinagaSpec.Label

/-!
# Canonical labelling: proofs (jinaga-spec#114)

Two facts make the procedure of `Label.lean` canonical, whatever graph it
runs on.

* **Refinement reads no name** (`CGraph.colours_map`): a graph whose names are
  another's under an injective renaming, with the same colours and labels,
  has the renamed colours. So the target cells correspond
  (`targetCell_map`), and so do the leaves (`Chosen.map`).
* **Pruning loses no key** (`explore_complete`): every leaf the unpruned
  search reaches (`Chosen`) has its key among those the search finds
  (`explore_sound`), provided two leaves of equal key below two names of a
  target cell make the second name's leaves keys of the first's
  (`AutPrunes`), which an automorphism taking one leaf to the other gives.
  So the canonical leaf has the least key of every leaf
  (`canonicalLeaf_least`), and two searches whose leaves have the same keys
  have the same canonical key (`canonicalLeaf_congr`).
-/
namespace JinagaSpec

/-! ## Lists -/

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => by simpa using (List.mem_filter.1 (List.mem_eraseDups.1 hm)).2, nodup_eraseDups n _ ?_⟩
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)

theorem List.nodup_eraseDups' {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup :=
  nodup_eraseDups _ l (Nat.le_refl _)

/-- A list without duplicates mapped by a function injective on it. -/
theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α} (h : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2 fun x hx y hy => hinj x (.tail _ hx) y (.tail _ hy)⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    exact h.1 (hinj b (.tail _ hb) a (.head _) he ▸ hb)

/-- Two lists without duplicates, the second's items those of the first
renamed by a function injective on it: the second is the first renamed, in
another order. -/
theorem perm_map_of_image {α β : Type} {f : α → β} {l : List α} {l' : List β} (h : l.Nodup) (h' : l'.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (hmem : ∀ y, y ∈ l' ↔ ∃ x ∈ l, f x = y) :
    l'.Perm (l.map f) :=
  (List.perm_ext_iff_of_nodup h' (nodup_map_of_inj h hinj)).2 fun y => by simp [hmem]

/-- Sorting keys gives one list for every order of them. -/
theorem sortKeys_perm {l l' : List (List Nat)} (h : l.Perm l') : sortKeys l = sortKeys l' := by
  have sorted := List.pairwise_mergeSort (le := fun a b : List Nat => decide (a ≤ b))
    (fun _ _ _ h1 h2 => decide_eq_true (List.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by rcases List.le_total a b with h | h <;> simp [h])
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => List.le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2))
    (sorted _) (sorted _) ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm))

/-! ## Tables -/

/-- The table of `f` on `xs`. -/
abbrev tableOf (xs : List Name) (f : Name → Nat) : List (Name × Nat) := xs.map fun x => (x, f x)

theorem lookup_tableOf {xs : List Name} {f : Name → Nat} {y : Name} :
    lookup (tableOf xs f) y = if y ∈ xs then f y else 0 := by
  unfold lookup
  split
  · rename_i h
    cases hf : (tableOf xs f).find? (·.1 == y) with
    | none => exact absurd (List.find?_eq_none.1 hf (y, f y) (List.mem_map.2 ⟨y, h, rfl⟩)) (by simp)
    | some p =>
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
      have := List.find?_some hf
      simp only [beq_iff_eq] at this
      simp [this]
  · rename_i h
    rw [List.find?_eq_none.2 fun p hp he => h (by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      simp only [beq_iff_eq] at he
      exact he ▸ hx)]
    rfl

/-- Each name's rank among `xs` by `k`. -/
abbrev rankFn (xs : List Name) (k : Name → List Nat) (x : Name) : Nat := xs.countP fun y => decide (k y < k x)

theorem rankBy_tableOf (xs : List Name) (k : Name → List Nat) :
    rankBy (xs.map fun x => (x, k x)) = tableOf xs (rankFn xs k) := by
  simp only [rankBy, List.map_map, List.countP_map]
  rfl

/-! ## Refinement reads no name -/

/-- `G'` is `G` with its names renamed by `ρ`, injective on `D`, which holds
the nodes and the ends of the edges: the same colours and the same labels. -/
structure CGraph.Renamed (G G' : CGraph) (ρ : Name → Name) (D : List Name) : Prop where
  inj : ∀ a ∈ D, ∀ b ∈ D, ρ a = ρ b → a = b
  nodes_sub : ∀ x ∈ G.nodes, x ∈ D
  nodup : G.nodes.Nodup
  nodup' : G'.nodes.Nodup
  nodes : ∀ y, y ∈ G'.nodes ↔ ∃ x ∈ G.nodes, ρ x = y
  colour : ∀ x ∈ G.nodes, G'.colour (ρ x) = G.colour x
  ends : ∀ e ∈ G.edges, e.1 ∈ D ∧ e.2.2 ∈ D
  edges : ∀ e, e ∈ G'.edges ↔ ∃ e₀ ∈ G.edges, (ρ e₀.1, e₀.2.1, ρ e₀.2.2) = e

namespace CGraph.Renamed

variable {G G' : CGraph} {ρ : Name → Name} {D : List Name} (h : G.Renamed G' ρ D)
include h

theorem perm : G'.nodes.Perm (G.nodes.map ρ) :=
  perm_map_of_image h.nodup h.nodup' (fun a ha b hb => h.inj a (h.nodes_sub a ha) b (h.nodes_sub b hb)) h.nodes

theorem mem_iff {x : Name} (hx : x ∈ D) : ρ x ∈ G'.nodes ↔ x ∈ G.nodes :=
  ⟨fun hm => by
    obtain ⟨y, hy, he⟩ := (h.nodes _).1 hm
    exact h.inj y (h.nodes_sub y hy) x hx he ▸ hy, fun hm => (h.nodes _).2 ⟨x, hm, rfl⟩⟩

/-- Tables that agree under `ρ` on the nodes look up alike on `D`. -/
theorem lookup {f f' : Name → Nat} (hf : ∀ x ∈ G.nodes, f' (ρ x) = f x) {x : Name} (hx : x ∈ D) :
    JinagaSpec.lookup (tableOf G'.nodes f') (ρ x) = JinagaSpec.lookup (tableOf G.nodes f) x := by
  simp only [lookup_tableOf, h.mem_iff hx]
  split
  · exact hf x ‹_›
  · rfl

theorem rank {k k' : Name → List Nat} (hk : ∀ x ∈ G.nodes, k' (ρ x) = k x) :
    ∀ x ∈ G.nodes, rankFn G'.nodes k' (ρ x) = rankFn G.nodes k x := fun x hx => by
  rw [rankFn, rankFn, h.perm.countP_eq, List.countP_map, hk x hx]
  exact List.countP_congr fun y hy => by simp [hk y hy]

theorem colourCount {f f' : Name → Nat} (hf : ∀ x ∈ G.nodes, f' (ρ x) = f x) :
    JinagaSpec.colourCount (tableOf G'.nodes f') = JinagaSpec.colourCount (tableOf G.nodes f) := by
  simp only [JinagaSpec.colourCount, List.length_map, h.perm.length_eq]
  refine List.countP_congr fun i _ => ?_
  simp only [List.any_map, List.any_eq_true, Function.comp_def, beq_iff_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (h.nodes y).1 hy
    exact ⟨x, hx, (hf x hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨ρ x, (h.nodes _).2 ⟨x, hx, rfl⟩, hf x hx⟩

theorem signature {f f' : Name → Nat} (hf : ∀ x ∈ G.nodes, f' (ρ x) = f x) {x : Name} (hx : x ∈ D) :
    G'.signature (tableOf G'.nodes f') (ρ x) = G.signature (tableOf G.nodes f) x := by
  let ρ3 : Name × List Nat × Name → Name × List Nat × Name := fun e => (ρ e.1, e.2.1, ρ e.2.2)
  have hE : ((G'.edges.filter (·.1 == ρ x)).eraseDups).Perm (((G.edges.filter (·.1 == x)).eraseDups).map ρ3) := by
    refine perm_map_of_image (List.nodup_eraseDups' _) (List.nodup_eraseDups' _) (fun a ha b hb e => ?_) fun e => ?_
    · have ha := (List.mem_filter.1 (List.mem_eraseDups.1 ha)).1
      have hb := (List.mem_filter.1 (List.mem_eraseDups.1 hb)).1
      simp only [ρ3, Prod.mk.injEq] at e
      have e1 := h.inj _ (h.ends a ha).1 _ (h.ends b hb).1 e.1
      have e2 := h.inj _ (h.ends a ha).2 _ (h.ends b hb).2 e.2.2
      exact Prod.ext e1 (Prod.ext e.2.1 e2)
    · simp only [List.mem_eraseDups, List.mem_filter, h.edges, beq_iff_eq]
      constructor
      · rintro ⟨⟨e₀, he₀, rfl⟩, he⟩
        exact ⟨e₀, ⟨he₀, h.inj _ (h.ends e₀ he₀).1 _ hx he⟩, rfl⟩
      · rintro ⟨e₀, ⟨he₀, rfl⟩, rfl⟩
        exact ⟨⟨e₀, he₀, rfl⟩, rfl⟩
  have hl := h.lookup hf hx
  simp only [CGraph.signature, hl, List.cons.injEq, true_and]
  rw [sortKeys_perm ((hE.map _).trans (by rw [List.map_map]))]
  congr 2
  refine List.map_congr_left fun e he => ?_
  have he := (List.mem_filter.1 (List.mem_eraseDups.1 he)).1
  simp only [Function.comp_def, ρ3, h.lookup hf (h.ends e he).2]

theorem refineFrom : ∀ (n : Nat) {f f' : Name → Nat}, (∀ x ∈ G.nodes, f' (ρ x) = f x) →
    ∃ g g' : Name → Nat, G'.refineFrom n (tableOf G'.nodes f') = tableOf G'.nodes g' ∧
      G.refineFrom n (tableOf G.nodes f) = tableOf G.nodes g ∧ ∀ x ∈ G.nodes, g' (ρ x) = g x
  | 0, f, f', hf => ⟨f, f', rfl, rfl, hf⟩
  | n + 1, f, f', hf => by
    have hr := h.rank fun x hx => h.signature hf (h.nodes_sub x hx)
    simp only [CGraph.refineFrom, rankBy_tableOf, h.colourCount hf, h.colourCount hr]
    split
    · exact ⟨f, f', rfl, rfl, hf⟩
    · exact refineFrom n hr

/-- **Refinement reads no name**: the renamed graph's colours are the
graph's, renamed. -/
theorem colours {x : Name} (hx : x ∈ D) : JinagaSpec.lookup G'.colours (ρ x) = JinagaSpec.lookup G.colours x := by
  obtain ⟨g, g', h1, h2, hg⟩ := h.refineFrom G.nodes.length (h.rank h.colour)
  simp only [CGraph.colours, rankBy_tableOf, h.perm.length_eq, List.length_map]
  rw [h1, h2]
  exact h.lookup hg hx

end CGraph.Renamed

/-! ## The target cell -/

theorem mem_targetCell {c : List (Name × Nat)} {r : List Name} {u : Name} :
    u ∈ targetCell c r ↔ u ∈ r ∧ ∀ v ∈ r, cellKey c r u ≤ cellKey c r v := by
  simp only [targetCell, List.mem_map, List.mem_filter, List.all_map, List.all_eq_true, Function.comp_def,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hmin⟩, rfl⟩
    exact ⟨hw, hmin⟩
  · rintro ⟨hu, hmin⟩
    exact ⟨_, ⟨⟨u, hu, rfl⟩, hmin⟩, rfl⟩

/-- The item `minByKey` finds is one of them, and its key is the least. -/
theorem minByKey_spec {α : Type} (key : α → List Nat) :
    ∀ (x : α) (l : List α), minByKey key x l ∈ x :: l ∧ ∀ y ∈ x :: l, key (minByKey key x l) ≤ key y
  | x, [] => ⟨.head _, fun y hy => by rw [List.mem_singleton.1 hy]; exact List.le_refl _⟩
  | x, y :: ys => by
    obtain ⟨hm, hle⟩ := minByKey_spec key (if key x ≤ key y then x else y) ys
    rw [minByKey]
    have hxy : key (if key x ≤ key y then x else y) ≤ key x ∧ key (if key x ≤ key y then x else y) ≤ key y := by
      split
      · exact ⟨List.le_refl _, ‹_›⟩
      · exact ⟨List.le_of_lt (List.not_le.1 ‹_›), List.le_refl _⟩
    refine ⟨?_, fun z hz => ?_⟩
    · rcases List.mem_cons.1 hm with h | h
      · rw [h]; split <;> simp
      · exact .tail _ (.tail _ h)
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact List.le_trans (hle _ (.head _)) hxy.1
      rcases List.mem_cons.1 hz with rfl | hz
      · exact List.le_trans (hle _ (.head _)) hxy.2
      · exact hle z (.tail _ hz)

theorem targetCell_ne_nil {c : List (Name × Nat)} {r : List Name} (hr : r ≠ []) : targetCell c r ≠ [] := by
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hr
  obtain ⟨hm, hle⟩ := minByKey_spec (cellKey c (a :: rest)) a rest
  exact List.ne_nil_of_mem (mem_targetCell.2 ⟨hm, hle⟩)

/-- **The target cell reads no name**: names renamed by `ρ`, injective on `D`,
and colours that agree under it, have the renamed target cell. -/
theorem targetCell_map {c c' : List (Name × Nat)} {r r' : List Name} {ρ : Name → Name} {D : List Name}
    (hinj : ∀ a ∈ D, ∀ b ∈ D, ρ a = ρ b → a = b) (hc : ∀ x ∈ D, lookup c' (ρ x) = lookup c x)
    (hrD : ∀ x ∈ r, x ∈ D) (hnd : r.Nodup) (hnd' : r'.Nodup) (hr : ∀ y, y ∈ r' ↔ ∃ x ∈ r, ρ x = y)
    {u : Name} (hu : u ∈ D) : ρ u ∈ targetCell c' r' ↔ u ∈ targetCell c r := by
  have hp := perm_map_of_image hnd hnd' (fun a ha b hb => hinj a (hrD a ha) b (hrD b hb)) hr
  have hk : ∀ x ∈ D, cellKey c' r' (ρ x) = cellKey c r x := fun x hx => by
    simp only [cellKey, hp.countP_eq, List.countP_map, hc x hx, Function.comp_def]
    rw [List.countP_congr (q := fun y => lookup c y == lookup c x) fun y hy => by rw [hc y (hrD y hy)]]
  simp only [mem_targetCell, hr]
  constructor
  · rintro ⟨⟨x, hx, he⟩, hmin⟩
    obtain rfl := hinj x (hrD x hx) u hu he
    exact ⟨hx, fun v hv => by simpa [hk x hu, hk v (hrD v hv)] using hmin (ρ v) ⟨v, hv, rfl⟩⟩
  · rintro ⟨hx, hmin⟩
    exact ⟨⟨u, hx, rfl⟩, fun v ⟨w, hw, he⟩ => by rw [← he, hk u hu, hk w (hrD w hw)]; exact hmin w hw⟩

/-! ## The search -/

/-- What the search without pruning reaches: an order of `r` after `p` that
takes, each time, a name of the target cell. -/
inductive Chosen (cell : List Name → List Name → List Name) : List Name → List Name → List Name → Prop
  | done (p : List Name) : Chosen cell p [] p
  | next {p r o : List Name} {u : Name} : u ∈ cell p r → Chosen cell (p ++ [u]) (r.filter (· != u)) o →
      Chosen cell p r o

theorem length_filter_ne {r : List Name} {u : Name} {n : Nat} (hu : u ∈ r) (h : r.length ≤ n + 1) :
    (r.filter (· != u)).length ≤ n := by
  have := (List.length_filter_lt_length_iff_exists (p := (· != u))).2 ⟨u, hu, by simp⟩
  omega

section Search

variable {cell : List Name → List Name → List Name}
  (hsub : ∀ p r u, u ∈ cell p r → u ∈ r) (hne : ∀ p r, r ≠ [] → cell p r ≠ [])

include hsub hne in
theorem Chosen.exists : ∀ (n : Nat) (p r : List Name), r.length ≤ n → ∃ o, Chosen cell p r o
  | _, p, [], _ => ⟨p, .done p⟩
  | 0, _, _ :: _, h => by simp at h
  | n + 1, p, a :: rest, h => by
    obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil (hne p (a :: rest) (List.cons_ne_nil _ _))
    have hm : u ∈ cell p (a :: rest) := hu ▸ .head _
    obtain ⟨o, ho⟩ := Chosen.exists n (p ++ [u]) _ (length_filter_ne (hsub _ _ _ hm) h)
    exact ⟨o, .next hm ho⟩

include hsub hne in
/-- The first leaf is reached. -/
theorem firstLeaf_chosen : ∀ (n : Nat) (p r : List Name), r.length ≤ n → Chosen cell p r (firstLeaf cell n p r)
  | n, p, [], _ => by cases n <;> exact .done p
  | 0, _, _ :: _, h => by simp at h
  | n + 1, p, a :: rest, h => by
    simp only [firstLeaf]
    split
    · rename_i u us hu
      have hm : u ∈ cell p (a :: rest) := hu ▸ .head _
      exact .next hm (firstLeaf_chosen n _ _ (length_filter_ne (hsub _ _ _ hm) h))
    · exact absurd ‹_› (hne _ _ (List.cons_ne_nil _ _))

end Search

/-- Every leaf the search finds is reached, with its key. -/
theorem explore_sound {cell : List Name → List Name → List Name} {key : List Name → List Nat} :
    ∀ (n : Nat) {p r : List Name} {e : List Name × List Nat}, e ∈ explore cell key n p r →
      Chosen cell p r e.1 ∧ e.2 = key e.1
  | n, p, [], e, h => by
    rw [show explore cell key n p [] = [(p, key p)] by cases n <;> rfl, List.mem_singleton] at h
    subst h
    exact ⟨.done p, rfl⟩
  | 0, _, _ :: _, _, h => by simp [explore] at h
  | n + 1, p, a :: rest, e, h => by
    simp only [explore] at h
    -- What the fold keeps is found below a name of the target cell.
    suffices ∀ (L found : List (List Name × List Nat)) (cs : List Name), (∀ u ∈ cs, u ∈ cell p (a :: rest)) →
        (∀ e ∈ found, Chosen cell p (a :: rest) e.1 ∧ e.2 = key e.1) →
        ∀ e ∈ cs.foldl (fun found u =>
          if found.isEmpty then explore cell key n (p ++ [u]) ((a :: rest).filter (· != u)) else
          let k := key (firstLeaf cell n (p ++ [u]) ((a :: rest).filter (· != u)))
          if found.any (·.2 == k) then found else found ++ explore cell key n (p ++ [u]) ((a :: rest).filter (· != u)))
          found, Chosen cell p (a :: rest) e.1 ∧ e.2 = key e.1 from
      this [] [] _ (fun _ => id) (by simp) e h
    intro _ found cs
    induction cs generalizing found with
    | nil => exact fun _ h => h
    | cons u us ih =>
      intro hcs hf
      refine ih _ (fun v hv => hcs v (.tail _ hv)) fun e he => ?_
      have below : e ∈ explore cell key n (p ++ [u]) ((a :: rest).filter (· != u)) →
          Chosen cell p (a :: rest) e.1 ∧ e.2 = key e.1 := fun he =>
        let ⟨hc, hk⟩ := explore_sound n he
        ⟨.next (hcs u (.head _)) hc, hk⟩
      simp only at he
      split at he
      · exact below he
      · split at he
        · exact hf e he
        · rcases List.mem_append.1 he with he | he
          · exact hf e he
          · exact below he

/-- What pruning needs: below any two names `w` and `u` of a target cell, two
leaves of equal key make every key below `u` one below `w`. An automorphism
that keeps `p` and takes the leaf below `u` to the one below `w` gives it. -/
def AutPrunes (cell : List Name → List Name → List Name) (key : List Name → List Nat)
    (Inv : List Name → List Name → Prop) : Prop :=
  ∀ p r u w o₁ o₂, Inv p r → u ∈ cell p r → w ∈ cell p r →
    Chosen cell (p ++ [w]) (r.filter (· != w)) o₁ → Chosen cell (p ++ [u]) (r.filter (· != u)) o₂ → key o₁ = key o₂ →
    ∀ o, Chosen cell (p ++ [u]) (r.filter (· != u)) o → ∃ o', Chosen cell (p ++ [w]) (r.filter (· != w)) o' ∧ key o' = key o

/-- **Pruning loses no key**: every leaf the search without pruning reaches
has its key among those the search finds. -/
theorem explore_complete {cell : List Name → List Name → List Name} {key : List Name → List Nat}
    {Inv : List Name → List Name → Prop} (hsub : ∀ p r u, u ∈ cell p r → u ∈ r)
    (hne : ∀ p r, r ≠ [] → cell p r ≠ [])
    (hinv : ∀ p r u, Inv p r → u ∈ cell p r → Inv (p ++ [u]) (r.filter (· != u)))
    (haut : AutPrunes cell key Inv) :
    ∀ (n : Nat) {p r o : List Name}, r.length ≤ n → Inv p r → Chosen cell p r o →
      ∃ e ∈ explore cell key n p r, e.2 = key o
  | n, p, [], o, _, _, h => by
    cases h with
    | done => exact ⟨(p, key p), by cases n <;> simp [explore], rfl⟩
    | next hu => exact absurd (hsub _ _ _ hu) List.not_mem_nil
  | 0, _, _ :: _, _, h, _, _ => by simp at h
  | n + 1, p, a :: rest, o, hn, hI, h => by
    have hlen : ∀ u, u ∈ cell p (a :: rest) → ((a :: rest).filter (· != u)).length ≤ n :=
      fun u hu => length_filter_ne (hsub _ _ _ hu) hn
    -- Each name of the cell the fold has passed has its keys among what it found.
    suffices ∀ (cs : List Name) (found : List (List Name × List Nat)) (done : List Name),
        (∀ u ∈ cs ++ done, u ∈ cell p (a :: rest)) →
        (∀ w ∈ done, ∀ o, Chosen cell (p ++ [w]) ((a :: rest).filter (· != w)) o → ∃ e ∈ found, e.2 = key o) →
        (∀ e ∈ found, ∃ w ∈ done, Chosen cell (p ++ [w]) ((a :: rest).filter (· != w)) e.1 ∧ e.2 = key e.1) →
        ∀ w ∈ cs ++ done, ∀ o, Chosen cell (p ++ [w]) ((a :: rest).filter (· != w)) o →
          ∃ e ∈ cs.foldl (fun found u =>
            if found.isEmpty then explore cell key n (p ++ [u]) ((a :: rest).filter (· != u)) else
            let k := key (firstLeaf cell n (p ++ [u]) ((a :: rest).filter (· != u)))
            if found.any (·.2 == k) then found else found ++ explore cell key n (p ++ [u]) ((a :: rest).filter (· != u)))
            found, e.2 = key o by
      cases h with
      | next hu hc =>
        exact this _ [] [] (by simp) (by simp) (by simp) _ (by simp [hu]) _ hc
    intro cs
    induction cs with
    | nil => exact fun found done _ hcov _ w hw o ho => hcov w (by simpa using hw) o ho
    | cons u us ih =>
      intro found done hcell hcov hsnd
      have hu : u ∈ cell p (a :: rest) := hcell u (.head _)
      have below : ∀ o, Chosen cell (p ++ [u]) ((a :: rest).filter (· != u)) o →
          ∃ e ∈ explore cell key n (p ++ [u]) ((a :: rest).filter (· != u)), e.2 = key o :=
        fun o ho => explore_complete hsub hne hinv haut n (hlen u hu) (hinv _ _ _ hI hu) ho
      have hsound : ∀ e ∈ explore cell key n (p ++ [u]) ((a :: rest).filter (· != u)),
          Chosen cell (p ++ [u]) ((a :: rest).filter (· != u)) e.1 ∧ e.2 = key e.1 :=
        fun e he => explore_sound n he
      intro w hw o ho
      have hw' : w ∈ us ++ (done ++ [u]) := by
        rcases List.mem_append.1 hw with hw | hw
        · rcases List.mem_cons.1 hw with rfl | hw
          · simp
          · simp [hw]
        · simp [hw]
      rw [List.foldl_cons]
      refine ih _ (done ++ [u]) (fun v hv => hcell v ?_) ?_ ?_ w hw' o ho
      · simp only [List.mem_append, List.mem_cons] at hv ⊢
        rcases hv with h | h | h | h
        · exact .inl (.inr h)
        · exact .inr h
        · exact .inl (.inl h)
        · exact absurd h List.not_mem_nil
      · intro v hv o' ho'
        dsimp only
        rcases List.mem_append.1 hv with hv | hv
        · -- `v` was passed before: what it found is still there.
          obtain ⟨e, he, hk⟩ := hcov v hv o' ho'
          refine ⟨e, ?_, hk⟩
          split
          · rename_i hnil
            exact absurd he (by simp [List.isEmpty_iff.1 hnil])
          · split
            · exact he
            · exact List.mem_append_left _ he
        · obtain rfl := List.mem_singleton.1 hv
          split
          · exact below o' ho'
          · rename_i hnil
            split
            · -- Pruned: the first leaf below `v` has the key of a leaf found below some `w'`.
              rename_i hany
              obtain ⟨e, he, hk⟩ := List.any_eq_true.1 hany
              obtain ⟨w', hw', hc', hk'⟩ := hsnd e he
              have hfl := firstLeaf_chosen hsub hne n (p ++ [v]) ((a :: rest).filter (· != v)) (hlen v hu)
              obtain ⟨o'', hc'', hk''⟩ := haut p (a :: rest) v w' e.1 _ hI hu (hcell w' (by simp [hw']))
                hc' hfl (hk'.symm.trans (eq_of_beq hk)) o' ho'
              obtain ⟨e', he', hke'⟩ := hcov w' hw' o'' hc''
              exact ⟨e', he', hke'.trans hk''⟩
            · obtain ⟨e, he, hk⟩ := below o' ho'
              exact ⟨e, List.mem_append_right _ he, hk⟩
      · intro e he
        dsimp only at he
        split at he
        · obtain ⟨hc, hk⟩ := hsound e he
          exact ⟨u, by simp, hc, hk⟩
        · split at he
          · obtain ⟨v, hv, h⟩ := hsnd e he
            exact ⟨v, List.mem_append_left _ hv, h⟩
          · rcases List.mem_append.1 he with he | he
            · obtain ⟨v, hv, h⟩ := hsnd e he
              exact ⟨v, List.mem_append_left _ hv, h⟩
            · obtain ⟨hc, hk⟩ := hsound e he
              exact ⟨u, by simp, hc, hk⟩

/-- **The canonical leaf** has the least key of every leaf the search without
pruning reaches. -/
theorem canonicalLeaf_least {cell : List Name → List Name → List Name} {key : List Name → List Nat}
    {Inv : List Name → List Name → Prop} (hsub : ∀ p r u, u ∈ cell p r → u ∈ r)
    (hne : ∀ p r, r ≠ [] → cell p r ≠ [])
    (hinv : ∀ p r u, Inv p r → u ∈ cell p r → Inv (p ++ [u]) (r.filter (· != u)))
    (haut : AutPrunes cell key Inv) {U : List Name} (hI : Inv [] U) :
    ∃ o, canonicalLeaf cell key U = some (o, key o) ∧ Chosen cell [] U o ∧ ∀ o', Chosen cell [] U o' → key o ≤ key o' := by
  obtain ⟨o₀, h₀⟩ := Chosen.exists hsub hne _ [] U (Nat.le_refl _)
  obtain ⟨e₀, he₀, -⟩ := explore_complete hsub hne hinv haut _ (Nat.le_refl _) hI h₀
  unfold canonicalLeaf
  split
  · rename_i h; rw [h] at he₀; exact absurd he₀ List.not_mem_nil
  · rename_i l ls h
    obtain ⟨hm, hle⟩ := minByKey_spec (·.2) l ls
    obtain ⟨hc, hk⟩ := explore_sound _ (h ▸ hm)
    refine ⟨_, by rw [← hk], hc, fun o' ho' => ?_⟩
    obtain ⟨e, he, hke⟩ := explore_complete hsub hne hinv haut _ (Nat.le_refl _) hI ho'
    exact hk ▸ hke ▸ hle e (h ▸ he)

theorem perm_cons_filter {r : List Name} {u : Name} (hnd : r.Nodup) (hu : u ∈ r) :
    (u :: r.filter (· != u)).Perm r :=
  (List.perm_ext_iff_of_nodup (List.nodup_cons.2 ⟨by simp, hnd.filter _⟩) hnd).2 fun x => by
    by_cases h : x = u <;> simp [h, hu]

/-- A leaf is `p` followed by an order of `r`. -/
theorem Chosen.shape {cell : List Name → List Name → List Name} (hsub : ∀ p r u, u ∈ cell p r → u ∈ r)
    {p r o : List Name} (h : Chosen cell p r o) (hnd : r.Nodup) : ∃ q, o = p ++ q ∧ q.Perm r := by
  induction h with
  | done p => exact ⟨[], by simp, .refl _⟩
  | @next p r o u hu _ ih =>
    obtain ⟨q, rfl, hq⟩ := ih (hnd.filter _)
    exact ⟨u :: q, by simp, (hq.cons u).trans (perm_cons_filter hnd (hsub _ _ _ hu))⟩

section Transfer

variable {cell cell' : List Name → List Name → List Name} {ρ : Name → Name} {D : List Name}
  (hinj : ∀ a ∈ D, ∀ b ∈ D, ρ a = ρ b → a = b)
  (hcell : ∀ p r r', (∀ x ∈ p, x ∈ D) → (∀ x ∈ r, x ∈ D) → r.Nodup → r'.Nodup →
    (∀ y, y ∈ r' ↔ ∃ x ∈ r, ρ x = y) → ∀ u ∈ D, (ρ u ∈ cell' (p.map ρ) r' ↔ u ∈ cell p r))

include hinj in
theorem mem_filter_image {r r' : List Name} (hr : ∀ x ∈ r, x ∈ D) (hr' : ∀ x, x ∈ r' ↔ ∃ y ∈ r, ρ y = x)
    {u : Name} (hu : u ∈ D) : ∀ x, x ∈ r'.filter (· != ρ u) ↔ ∃ y ∈ r.filter (· != u), ρ y = x := by
  intro x
  simp only [List.mem_filter, hr', bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hne⟩
    exact ⟨y, ⟨hy, fun h => hne (h ▸ rfl)⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, fun h => hne (hinj _ (hr y hy) _ hu h)⟩

include hinj hcell in
/-- A leaf of `cell` is, renamed, a leaf of `cell'`. -/
theorem Chosen.map (hsub : ∀ p r u, u ∈ cell p r → u ∈ r) {p r o : List Name} (h : Chosen cell p r o)
    (hp : ∀ x ∈ p, x ∈ D) (hr : ∀ x ∈ r, x ∈ D) (hnd : r.Nodup) {r' : List Name} (hnd' : r'.Nodup)
    (hr' : ∀ x, x ∈ r' ↔ ∃ y ∈ r, ρ y = x) : Chosen cell' (p.map ρ) r' (o.map ρ) := by
  induction h generalizing r' with
  | done p =>
    obtain rfl : r' = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using (hr' x).1 hx
    exact .done _
  | @next p r o u hu _ ih =>
    have huD := hr u (hsub _ _ _ hu)
    have := ih (fun x hx => (List.mem_append.1 hx).elim (hp x) fun h => List.mem_singleton.1 h ▸ huD)
      (fun x hx => hr x (List.mem_filter.1 hx).1) (hnd.filter _) (hnd'.filter _) (mem_filter_image hinj hr hr' huD)
    exact .next ((hcell p r r' hp hr hnd hnd' hr' u huD).2 hu) (by simpa using this)

include hinj hcell in
/-- A leaf of `cell'` from a renamed node is a leaf of `cell`, renamed. -/
theorem Chosen.unmap (hsub' : ∀ p r u, u ∈ cell' p r → u ∈ r) {p' r' o' : List Name} (h : Chosen cell' p' r' o') :
    ∀ {p r : List Name}, p' = p.map ρ → (∀ x ∈ p, x ∈ D) → (∀ x ∈ r, x ∈ D) → r.Nodup → r'.Nodup →
      (∀ x, x ∈ r' ↔ ∃ y ∈ r, ρ y = x) → ∃ o, o' = o.map ρ ∧ Chosen cell p r o := by
  induction h with
  | done p' =>
    intro p r hp _ _ _ _ hr'
    obtain rfl : r = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy => by simpa using (hr' _).2 ⟨y, hy, rfl⟩
    exact ⟨p, hp, .done p⟩
  | @next p' r' o' u' hu' _ ih =>
    intro p r hp hpD hr hnd hnd' hr'
    obtain ⟨u, hu, rfl⟩ := (hr' u').1 (hsub' _ _ _ hu')
    obtain ⟨o, rfl, ho⟩ := ih (p := p ++ [u]) (by simp [hp])
      (fun x hx => (List.mem_append.1 hx).elim (hpD x) fun h => List.mem_singleton.1 h ▸ hr u hu)
      (fun x hx => hr x (List.mem_filter.1 hx).1) (hnd.filter _) (hnd'.filter _) (mem_filter_image hinj hr hr' (hr u hu))
    exact ⟨o, rfl, .next ((hcell p r r' hpD hr hnd hnd' hr' u (hr u hu)).1 (hp ▸ hu')) ho⟩

end Transfer

end JinagaSpec
