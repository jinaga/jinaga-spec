import JinagaSpec.Label

/-!
# Canonical labelling: proofs (jinaga-spec#114)

Two facts make the procedure of `Label.lean` canonical, whatever graph it
runs on.

* **Refinement reads no name** (`CGraph.Renamed.colours`): a graph whose
  names are another's under an injective renaming, with the same colours and
  labels, has the renamed colours and the same invariant
  (`CGraph.Renamed.invariant`). So the target cells correspond
  (`targetCell_map`), and so do the leaves (`Chosen.map`) and their traces.
* **Pruning loses no least key** (`search_spec`): invariant pruning cuts only
  nodes every leaf below which is worse than the best so far
  (`tracePre_prune`), and automorphism pruning skips only names whose leaves
  have the keys of a name searched (`AutPrunes`, which an automorphism taking
  one first leaf to the other gives). So the canonical leaf is reached and
  has the least key of every leaf the search without pruning reaches
  (`canonicalLeaf_least`).

Without `AutPrunes`, the search still returns a leaf with its key
(`canonicalLeaf_found`): what `canonKey_sound` reads of a form's canonical
order. And a leaf's key parses: its trace ends itself, so two keys agree on
what follows their traces (`fullKey_split`).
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

/-- No key is the start of another: two keys followed by anything agree only
for the same item, followed by the same. -/
abbrev PrefixFree {α : Type} (key : α → List Nat) : Prop :=
  ∀ a b r r', key a ++ r = key b ++ r' → a = b ∧ r = r'

/-- Two lists of keys, each key ending itself against every key of the other,
written out alike: the same keys, and the same after. -/
theorem listKey_split {α β : Type} {k : α → List Nat} {k' : β → List Nat} :
    ∀ {xs : List α} {ys : List β} {r r' : List Nat},
      (∀ a ∈ xs, ∀ b ∈ ys, ∀ r r', k a ++ r = k' b ++ r' → k a = k' b ∧ r = r') →
      listKey k xs ++ r = listKey k' ys ++ r' → xs.map k = ys.map k' ∧ r = r'
  | [], [], _, _, _, h => ⟨rfl, by simpa [listKey] using h⟩
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [listKey] at h
  | a :: as, b :: bs, r, r', hk, h => by
    simp only [listKey, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := hk a (.head _) b (.head _) _ _ h
    obtain ⟨h3, h4⟩ := listKey_split (fun a ha b hb => hk a (.tail _ ha) b (.tail _ hb)) h2
    exact ⟨by simp [h1, h3], h4⟩

theorem listKey_prefixFree {α : Type} {key : α → List Nat} (h : PrefixFree key) : PrefixFree (listKey key) :=
  fun _ _ _ _ e =>
    let ⟨hm, hr⟩ := listKey_split (fun x _ y _ r r' e => let ⟨h1, h2⟩ := h x y r r' e; ⟨h1 ▸ rfl, h2⟩) e
    ⟨(List.map_inj_right fun x y e => (h x y [] [] (by simpa using e)).1).1 hm, hr⟩

/-- Sorting by a key puts the keys in order. -/
theorem mergeSort_key_sorted {α : Type} (key : α → List Nat) (l : List α) :
    (l.mergeSort (fun a b => key a ≤ key b)).Pairwise (fun a b => key a ≤ key b) :=
  (List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
    (fun _ _ _ h1 h2 => decide_eq_true (List.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by rcases List.le_total (key a) (key b) with h | h <;> simp [h]) l).imp of_decide_eq_true

/-- Sorting by a key two items share only if equal gives one list for every
order of the same items. -/
theorem mergeSort_inj_on_perm {α : Type} {key : α → List Nat} {l₁ l₂ : List α}
    (hk : ∀ a ∈ l₁, ∀ b ∈ l₁, key a = key b → a = b) (h : l₁.Perm l₂) :
    l₁.mergeSort (fun a b => key a ≤ key b) = l₂.mergeSort (fun a b => key a ≤ key b) :=
  List.Perm.eq_of_pairwise (fun a b ha hb h1 h2 => hk a ((List.mergeSort_perm _ _).subset ha) b
      (h.symm.subset ((List.mergeSort_perm _ _).subset hb)) (List.le_antisymm h1 h2))
    (mergeSort_key_sorted key _) (mergeSort_key_sorted key _)
    ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm))

theorem mergeSort_inj_perm {α : Type} {key : α → List Nat} (hk : ∀ a b, key a = key b → a = b) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) :
    l₁.mergeSort (fun a b => key a ≤ key b) = l₂.mergeSort (fun a b => key a ≤ key b) :=
  mergeSort_inj_on_perm (fun a _ b _ => hk a b) h

/-- Sorting keys gives one list for every order of them. -/
theorem sortKeys_perm {l l' : List (List Nat)} (h : l.Perm l') : sortKeys l = sortKeys l' :=
  mergeSort_inj_perm (key := id) (fun _ _ => id) h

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

theorem indexIn_map {ρ : Name → Name} {D : List Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, ρ a = ρ b → a = b) {x : Name}
    (hx : x ∈ D) : ∀ {o : List Name}, (∀ y ∈ o, y ∈ D) → indexIn (ρ x) (o.map ρ) = indexIn x o
  | [], _ => rfl
  | y :: ys, ho => by
    have hyx : (ρ y == ρ x) = (y == x) := by
      by_cases e : y = x
      · subst e; simp
      · rw [beq_false_of_ne e, beq_false_of_ne fun h => e (hinj _ (ho y (.head _)) _ hx h)]
    simp only [List.map_cons, indexIn, hyx, indexIn_map hinj hx fun z hz => ho z (.tail _ hz)]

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

/-- **The invariant reads no name**: the renamed graph's is the graph's. -/
theorem invariant : G'.invariant = G.invariant := by
  obtain ⟨g, g', h1, h2, hg⟩ := h.refineFrom G.nodes.length (h.rank h.colour)
  have e1 : G'.colours = tableOf G'.nodes g' := by
    simp only [CGraph.colours, rankBy_tableOf]; rw [h.perm.length_eq, List.length_map]; exact h1
  have e2 : G.colours = tableOf G.nodes g := by simp only [CGraph.colours, rankBy_tableOf]; exact h2
  simp only [CGraph.invariant, e1, e2]
  rw [sortKeys_perm ((h.perm.map _).trans (by rw [List.map_map]))]
  congr 2
  exact List.map_congr_left fun x hx => h.signature hg (h.nodes_sub x hx)

/-- **Individualizing reads no name**: the renamed graph with the renamed
names individualized is the graph with the names individualized, renamed. -/
theorem individualize {p : List Name} (hp : ∀ x ∈ p, x ∈ D) :
    (G.individualize p).Renamed (G'.individualize (p.map ρ)) ρ D :=
  { h with colour := fun x hx => by simp only [CGraph.individualize, indexIn_map h.inj (h.nodes_sub x hx) hp, h.colour x hx] }

/-- **The invariant of a node reads no name**. -/
theorem inv {p : List Name} (hp : ∀ x ∈ p, x ∈ D) : G'.inv (p.map ρ) = G.inv p := (h.individualize hp).invariant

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

/-- **The target cell of a node reads no name**. -/
theorem CGraph.Renamed.cell {G G' : CGraph} {ρ : Name → Name} {D : List Name} (h : G.Renamed G' ρ D)
    {p r r' : List Name} (hp : ∀ x ∈ p, x ∈ D) (hr : ∀ x ∈ r, x ∈ D) (hnd : r.Nodup) (hnd' : r'.Nodup)
    (hr' : ∀ y, y ∈ r' ↔ ∃ x ∈ r, ρ x = y) {u : Name} (hu : u ∈ D) : ρ u ∈ G'.cell (p.map ρ) r' ↔ u ∈ G.cell p r :=
  targetCell_map h.inj (fun _ hx => (h.individualize hp).colours hx) hr hnd hnd' hr' hu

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

theorem mem_byInvariant {inv : List Name → List Nat} {p cs : List Name} {u : Name} :
    u ∈ byInvariant inv p cs ↔ u ∈ cs := by simp [byInvariant, List.mem_mergeSort]

include hsub hne in
/-- The first leaf is reached. -/
theorem firstLeaf_chosen (inv : List Name → List Nat) :
    ∀ (n : Nat) (p r : List Name), r.length ≤ n → Chosen cell p r (firstLeaf cell inv n p r)
  | n, p, [], _ => by cases n <;> exact .done p
  | 0, _, _ :: _, h => by simp at h
  | n + 1, p, a :: rest, h => by
    simp only [firstLeaf]
    split
    · rename_i u us hu
      have hm : u ∈ cell p (a :: rest) := mem_byInvariant.1 (hu ▸ List.mem_cons_self : u ∈ byInvariant inv p (cell p (a :: rest)))
      exact .next hm (firstLeaf_chosen inv n _ _ (length_filter_ne (hsub _ _ _ hm) h))
    · rename_i hu
      obtain ⟨u, hm⟩ := List.exists_mem_of_ne_nil _ (hne p (a :: rest) (List.cons_ne_nil _ _))
      exact absurd (hu ▸ mem_byInvariant.2 hm : u ∈ ([] : List Name)) List.not_mem_nil

end Search

/-! ## Leaf keys -/

theorem tracePre_snoc (inv : List Name → List Nat) (p : List Name) (u : Name) :
    tracePre inv (p ++ [u]) = tracePre inv p ++ 1 :: inv (p ++ [u]) := by
  simp only [tracePre, List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.flatMap_append, List.map_singleton, List.flatMap_singleton, List.take_length]
  rw [List.map_congr_left fun i hi => List.take_append_of_le_length (l₂ := [u])
    (Nat.le_of_lt (List.mem_range.1 hi))]
  simp [List.take_of_length_le]

/-- A leaf's trace starts with the trace of every node above it. -/
theorem Chosen.tracePre {cell : List Name → List Name → List Name} (inv : List Name → List Nat) {p r o : List Name}
    (h : Chosen cell p r o) : ∃ x, tracePre inv o = tracePre inv p ++ x := by
  induction h with
  | done => exact ⟨[], by simp⟩
  | next _ _ ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨_, by rw [hx, tracePre_snoc, List.append_assoc]⟩

/-- **Invariant pruning is sound**: a key less than a node's trace is less than
the key of every leaf below it. -/
theorem tracePre_prune {cell : List Name → List Name → List Name} {inv key : List Name → List Nat}
    {p r o : List Name} {k : List Nat} (h : Chosen cell p r o) (hk : k < tracePre inv p) : k < fullKey inv key o := by
  obtain ⟨x, hx⟩ := h.tracePre inv
  rw [fullKey, hx, List.append_assoc]
  exact Std.lt_of_lt_of_le hk List.le_append_left

/-- A trace, `0`, then anything, is the list key of the invariants, then
anything. -/
theorem flatMap_listKey {α : Type} (k : α → List Nat) (qs : List α) (x : List Nat) :
    qs.flatMap (fun q => 1 :: k q) ++ 0 :: x = listKey k qs ++ x := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [listKey, ← ih]

/-- A trace, `0`, then anything, against another: when the invariants end
themselves, the two agree on what follows the traces. -/
theorem fullKey_split {inv inv' key key' : List Name → List Nat}
    (hinv : ∀ a b r r', inv a ++ r = inv' b ++ r' → r = r') {o o' : List Name} {r r' : List Nat}
    (h : fullKey inv key o ++ r = fullKey inv' key' o' ++ r') : key o ++ r = key' o' ++ r' := by
  simp only [fullKey, tracePre, List.append_assoc, flatMap_listKey] at h
  exact (listKey_split (fun a _ b _ r r' h => have e := hinv a b r r' h;
    ⟨List.append_cancel_right (e ▸ h), e⟩) h).2

/-- Leaves whose traces end themselves: two keys equal only if the leaves' own
keys are. -/
theorem fullKey_key {inv key : List Name → List Nat} (hinv : ∀ a b r r', inv a ++ r = inv b ++ r' → r = r')
    {o o' : List Name} (h : fullKey inv key o = fullKey inv key o') : key o = key o' := by
  simpa using fullKey_split (key := key) (key' := key) (o := o) (o' := o') (r := []) (r' := []) hinv (by rw [h])

/-- A path renamed has the trace of the path, when each node renamed has the
node's invariant. -/
theorem tracePre_map {inv inv' : List Name → List Nat} {ρ : Name → Name} {o : List Name}
    (h : ∀ i, inv' ((o.take i).map ρ) = inv (o.take i)) : tracePre inv' (o.map ρ) = tracePre inv o := by
  simp only [tracePre, List.length_map, List.flatMap_map, ← List.map_take, h]

/-- An invariant ends itself: whatever follows two invariants, they agree on it. -/
theorem CGraph.inv_delim (G G' : CGraph) (p p' : List Name) (r r' : List Nat) (h : G.inv p ++ r = G'.inv p' ++ r') :
    r = r' :=
  (listKey_prefixFree (listKey_prefixFree fun a b r r' h => by simpa using h) _ _ _ _ h).2

/-! ## The best so far -/

/-- The best so far has a key at most `k`. -/
def Below (b : Best) (k : List Nat) : Prop := ∃ o kb, b = some (o, kb) ∧ kb ≤ k

theorem below_improve (b : Best) (o : List Name) (k : List Nat) : Below (improve b o k) k := by
  unfold improve
  split
  · split
    · exact ⟨_, _, rfl, ‹_›⟩
    · exact ⟨_, _, rfl, List.le_refl _⟩
  · exact ⟨_, _, rfl, List.le_refl _⟩

theorem Below.improve {b : Best} {k' : List Nat} (h : Below b k') (o : List Name) (k : List Nat) :
    Below (JinagaSpec.improve b o k) k' := by
  obtain ⟨ob, kb, rfl, hle⟩ := h
  simp only [JinagaSpec.improve]
  split
  · exact ⟨_, _, rfl, hle⟩
  · exact ⟨_, _, rfl, List.le_trans (List.le_of_lt (List.not_le.1 ‹_›)) hle⟩

theorem improve_cases (b : Best) (o : List Name) (k : List Nat) : improve b o k = b ∨ improve b o k = some (o, k) := by
  unfold improve
  split
  · split
    · exact .inl rfl
    · exact .inr rfl
  · exact .inr rfl

/-! ## The search -/

/-- What automorphism pruning needs: below any two names `w` and `u` of a
target cell, two leaves of equal key make every key (`fk`) below `u` one below
`w`. An automorphism that keeps `p` and takes the leaf below `u` to the one
below `w` gives it. -/
def AutPrunes (cell : List Name → List Name → List Name) (fk key : List Name → List Nat)
    (Inv : List Name → List Name → Prop) : Prop :=
  ∀ p r u w o₁ o₂, Inv p r → u ∈ cell p r → w ∈ cell p r →
    Chosen cell (p ++ [w]) (r.filter (· != w)) o₁ → Chosen cell (p ++ [u]) (r.filter (· != u)) o₂ → key o₁ = key o₂ →
    ∀ o, Chosen cell (p ++ [u]) (r.filter (· != u)) o → ∃ o', Chosen cell (p ++ [w]) (r.filter (· != w)) o' ∧ fk o' = fk o

/-- **The search finds the least key**: what it returns is the best so far or
a leaf below the node, never worse than the best so far, and no worse than
any leaf below the node the search without pruning reaches. -/
theorem search_spec {cell : List Name → List Name → List Name} {inv key : List Name → List Nat}
    {Inv : List Name → List Name → Prop} (hsub : ∀ p r u, u ∈ cell p r → u ∈ r)
    (hne : ∀ p r, r ≠ [] → cell p r ≠ [])
    (hinv : ∀ p r u, Inv p r → u ∈ cell p r → Inv (p ++ [u]) (r.filter (· != u)))
    (haut : AutPrunes cell (fullKey inv key) key Inv) :
    ∀ (n : Nat) {p r : List Name} (b : Best), r.length ≤ n → Inv p r →
      (search cell inv key n p r (tracePre inv p) b = b ∨
        ∃ o, Chosen cell p r o ∧ search cell inv key n p r (tracePre inv p) b = some (o, fullKey inv key o)) ∧
      (∀ k, Below b k → Below (search cell inv key n p r (tracePre inv p) b) k) ∧
      ∀ o, Chosen cell p r o → Below (search cell inv key n p r (tracePre inv p) b) (fullKey inv key o)
  | n, p, [], b, _, _ => by
    rw [show search cell inv key n p [] (tracePre inv p) b = improve b p (fullKey inv key p) by cases n <;> rfl]
    refine ⟨(improve_cases _ _ _).imp_right fun h => ⟨p, .done p, h⟩, fun k hk => hk.improve _ _, fun o ho => ?_⟩
    cases ho with
    | done => exact below_improve _ _ _
    | next hu => exact absurd (hsub _ _ _ hu) List.not_mem_nil
  | 0, _, _ :: _, _, h, _ => by simp at h
  | n + 1, p, a :: rest, b, hn, hI => by
    simp only [search]
    -- What the fold keeps, over the names of the cell it has passed (`done`).
    suffices ∀ (cs done : List Name) (st : Best × List (List Nat)), (∀ u ∈ cs ++ done, u ∈ cell p (a :: rest)) →
        (st.1 = b ∨ ∃ o, Chosen cell p (a :: rest) o ∧ st.1 = some (o, fullKey inv key o)) →
        (∀ k, Below b k → Below st.1 k) →
        (∀ w ∈ done, ∀ o, Chosen cell (p ++ [w]) ((a :: rest).filter (· != w)) o → Below st.1 (fullKey inv key o)) →
        (∀ k ∈ st.2, ∃ w ∈ done, key (firstLeaf cell inv n (p ++ [w]) ((a :: rest).filter (· != w))) = k) →
        ((cs.foldl (searchStep cell inv key n (fun p r t b => search cell inv key n p r t b) p (a :: rest)
          (tracePre inv p)) st).1 = b ∨ ∃ o, Chosen cell p (a :: rest) o ∧ (cs.foldl (searchStep cell inv key n (fun p r t b => search cell inv key n p r t b) p (a :: rest)
          (tracePre inv p)) st).1 = some (o, fullKey inv key o)) ∧
        (∀ k, Below b k → Below (cs.foldl (searchStep cell inv key n (fun p r t b => search cell inv key n p r t b) p (a :: rest)
          (tracePre inv p)) st).1 k) ∧
        ∀ w ∈ cs ++ done, ∀ o, Chosen cell (p ++ [w]) ((a :: rest).filter (· != w)) o →
          Below (cs.foldl (searchStep cell inv key n (fun p r t b => search cell inv key n p r t b) p (a :: rest)
          (tracePre inv p)) st).1 (fullKey inv key o) by
      obtain ⟨hA, hB, hC⟩ := this (byInvariant inv p (cell p (a :: rest))) [] (b, [])
        (fun u hu => mem_byInvariant.1 (by simpa using hu)) (.inl rfl) (fun _ => id) (by simp) (by simp)
      refine ⟨hA, hB, fun o ho => ?_⟩
      cases ho with
      | next hu hc => exact hC _ (by simpa using mem_byInvariant.2 hu) _ hc
    intro cs
    induction cs with
    | nil => exact fun _ st _ hA hB hC _ => ⟨hA, hB, fun w hw => hC w (by simpa using hw)⟩
    | cons u us ih =>
      intro done st hcell hA hB hC hD
      have hu : u ∈ cell p (a :: rest) := hcell u (.head _)
      have hlen : ((a :: rest).filter (· != u)).length ≤ n := length_filter_ne (hsub _ _ _ hu) hn
      have hcell' : ∀ v ∈ us ++ (done ++ [u]), v ∈ cell p (a :: rest) := fun v hv => hcell v (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
        rcases hv with h | h | h
        · exact .inl (.inr h)
        · exact .inr h
        · exact .inl (.inl h))
      have hw' : ∀ w ∈ u :: us ++ done, w ∈ us ++ (done ++ [u]) := fun w hw => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with (h | h) | h
        · exact .inr (.inr h)
        · exact .inl h
        · exact .inr (.inl h)
      have hfirst := fun w (hw : w ∈ cell p (a :: rest)) =>
        firstLeaf_chosen hsub hne inv n (p ++ [w]) _ (length_filter_ne (hsub _ _ _ hw) hn)
      rw [List.foldl_cons]
      by_cases hb : beats st.1 (tracePre inv p ++ 1 :: inv (p ++ [u]))
      · -- Cut: the best so far beats the trace of the node below `u`.
        have hs : searchStep cell inv key n (fun p r t b => search cell inv key n p r t b) p (a :: rest) (tracePre inv p) st u = st := by simp only [searchStep, hb, ↓reduceIte]
        rw [hs]
        obtain ⟨hA', hB', hC'⟩ := ih (done ++ [u]) st hcell' hA hB (fun v hv o ho => by
          rcases List.mem_append.1 hv with hv | hv
          · exact hC v hv o ho
          · obtain rfl := List.mem_singleton.1 hv
            unfold beats at hb
            split at hb
            · rw [← tracePre_snoc] at hb
              exact ⟨_, _, ‹_›, List.le_of_lt (tracePre_prune ho (of_decide_eq_true hb))⟩
            · exact absurd hb Bool.false_ne_true) (fun k hk => (hD k hk).imp fun w ⟨hw, h⟩ => ⟨List.mem_append_left _ hw, h⟩)
        exact ⟨hA', hB', fun w hw => hC' w (hw' w hw)⟩
      by_cases hk : st.2.contains (key (firstLeaf cell inv n (p ++ [u]) ((a :: rest).filter (· != u))))
      · -- Skipped: the first leaf below `u` has the key of the first leaf below a `w` searched.
        have hs : searchStep cell inv key n (fun p r t b => search cell inv key n p r t b) p (a :: rest) (tracePre inv p) st u = st := by simp only [searchStep, hb, hk, ↓reduceIte, Bool.false_eq_true]
        rw [hs]
        obtain ⟨w, hw, hkw⟩ := hD _ (List.contains_iff_mem.1 hk)
        have hwc := hcell w (by simp [hw])
        obtain ⟨hA', hB', hC'⟩ := ih (done ++ [u]) st hcell' hA hB (fun v hv o ho => by
          rcases List.mem_append.1 hv with hv | hv
          · exact hC v hv o ho
          · obtain rfl := List.mem_singleton.1 hv
            obtain ⟨o', ho', he⟩ := haut p (a :: rest) v w _ _ hI hu hwc (hfirst w hwc) (hfirst v hu) hkw o ho
            exact he ▸ hC w hw o' ho') (fun k hk => (hD k hk).imp fun w ⟨hw, h⟩ => ⟨List.mem_append_left _ hw, h⟩)
        exact ⟨hA', hB', fun w hw => hC' w (hw' w hw)⟩
      · -- Searched below `u`.
        have hs : searchStep cell inv key n (fun p r t b => search cell inv key n p r t b) p (a :: rest) (tracePre inv p) st u =
            (search cell inv key n (p ++ [u]) ((a :: rest).filter (· != u)) (tracePre inv (p ++ [u])) st.1,
              st.2 ++ [key (firstLeaf cell inv n (p ++ [u]) ((a :: rest).filter (· != u)))]) := by
          simp only [searchStep, hb, hk, ↓reduceIte, tracePre_snoc, Bool.false_eq_true]
        rw [hs]
        obtain ⟨sA, sB, sC⟩ := search_spec hsub hne hinv haut n st.1 hlen (hinv _ _ _ hI hu)
        obtain ⟨hA', hB', hC'⟩ := ih (done ++ [u])
          (search cell inv key n (p ++ [u]) ((a :: rest).filter (· != u)) (tracePre inv (p ++ [u])) st.1,
            st.2 ++ [key (firstLeaf cell inv n (p ++ [u]) ((a :: rest).filter (· != u)))]) hcell'
          (sA.elim (fun h => by rw [h]; exact hA) fun ⟨o, ho, h⟩ => .inr ⟨o, .next hu ho, h⟩)
          (fun k hk => sB k (hB k hk))
          (fun v hv o ho => by
            rcases List.mem_append.1 hv with hv | hv
            · exact sB _ (hC v hv o ho)
            · obtain rfl := List.mem_singleton.1 hv
              exact sC o ho)
          (fun k hk => by
            rcases List.mem_append.1 hk with hk | hk
            · obtain ⟨w, hw, h⟩ := hD k hk
              exact ⟨w, List.mem_append_left _ hw, h⟩
            · exact ⟨u, by simp, (List.mem_singleton.1 hk).symm⟩)
        exact ⟨hA', hB', fun w hw => hC' w (hw' w hw)⟩

/-- **The canonical leaf** is reached, and has the least key of every leaf the
search without pruning reaches. -/
theorem canonicalLeaf_least {cell : List Name → List Name → List Name} {inv key : List Name → List Nat}
    {Inv : List Name → List Name → Prop} (hsub : ∀ p r u, u ∈ cell p r → u ∈ r)
    (hne : ∀ p r, r ≠ [] → cell p r ≠ [])
    (hinv : ∀ p r u, Inv p r → u ∈ cell p r → Inv (p ++ [u]) (r.filter (· != u)))
    (haut : AutPrunes cell (fullKey inv key) key Inv) {U : List Name} (hI : Inv [] U) :
    ∃ o, canonicalLeaf cell inv key U = some (o, fullKey inv key o) ∧ Chosen cell [] U o ∧
      ∀ o', Chosen cell [] U o' → fullKey inv key o ≤ fullKey inv key o' := by
  obtain ⟨o₀, h₀⟩ := Chosen.exists hsub hne _ [] U (Nat.le_refl _)
  obtain ⟨hA, -, hC⟩ := search_spec hsub hne hinv haut _ none (Nat.le_refl _) hI
  unfold canonicalLeaf
  rcases hA with h | ⟨o, hc, ho⟩
  · obtain ⟨_, _, hb, -⟩ := hC o₀ h₀
    rw [h] at hb
    cases hb
  · refine ⟨o, ho, hc, fun o' ho' => ?_⟩
    obtain ⟨_, _, hb, hle⟩ := hC o' ho'
    rw [ho] at hb
    cases hb
    exact hle

/-- **The search finds a leaf**, with no hypothesis on pruning: what it returns
is the best so far or a leaf below the node with its key, and it returns some
leaf. -/
theorem search_found {cell : List Name → List Name → List Name} {inv key : List Name → List Nat}
    (hsub : ∀ p r u, u ∈ cell p r → u ∈ r) (hne : ∀ p r, r ≠ [] → cell p r ≠ []) :
    ∀ (n : Nat) {p r : List Name} (b : Best), r.length ≤ n →
      (search cell inv key n p r (tracePre inv p) b = b ∨
        ∃ o, Chosen cell p r o ∧ search cell inv key n p r (tracePre inv p) b = some (o, fullKey inv key o)) ∧
      (search cell inv key n p r (tracePre inv p) b).isSome
  | n, p, [], b, _ => by
    rw [show search cell inv key n p [] (tracePre inv p) b = improve b p (fullKey inv key p) by cases n <;> rfl]
    refine ⟨(improve_cases _ _ _).imp_right fun h => ⟨p, .done p, h⟩, ?_⟩
    rcases improve_cases b p (fullKey inv key p) with h | h <;> rw [h]
    · unfold improve at h; split at h <;> simp_all
    · rfl
  | 0, _, _ :: _, _, h => by simp at h
  | n + 1, p, a :: rest, b, hn => by
    simp only [search]
    let step := searchStep cell inv key n (fun p r t b => search cell inv key n p r t b) p (a :: rest) (tracePre inv p)
    -- What each step keeps: the best so far or a leaf below the node.
    let A (st : Best × List (List Nat)) : Prop :=
      st.1 = b ∨ ∃ o, Chosen cell p (a :: rest) o ∧ st.1 = some (o, fullKey inv key o)
    have hstep : ∀ st u, u ∈ cell p (a :: rest) → A st → (st.1.isSome ∨ st = (none, [])) →
        A (step st u) ∧ (step st u).1.isSome := by
      intro st u hu hA hS
      have hlen := length_filter_ne (hsub _ _ _ hu) hn
      by_cases hb : beats st.1 (tracePre inv p ++ 1 :: inv (p ++ [u]))
      · have hs : step st u = st := by simp only [step, searchStep, hb, ↓reduceIte]
        rw [hs]
        refine ⟨hA, hS.resolve_right fun h => ?_⟩
        rw [h] at hb; exact absurd hb (by simp [beats])
      by_cases hk : st.2.contains (key (firstLeaf cell inv n (p ++ [u]) ((a :: rest).filter (· != u))))
      · have hs : step st u = st := by simp only [step, searchStep, hb, hk, ↓reduceIte, Bool.false_eq_true]
        rw [hs]
        refine ⟨hA, hS.resolve_right fun h => ?_⟩
        rw [h] at hk; exact absurd hk (by simp)
      · have hs : (step st u).1 = search cell inv key n (p ++ [u]) ((a :: rest).filter (· != u))
            (tracePre inv (p ++ [u])) st.1 := by
          simp only [step, searchStep, hb, hk, ↓reduceIte, tracePre_snoc, Bool.false_eq_true]
        obtain ⟨sA, sS⟩ := search_found hsub hne n st.1 hlen
        refine ⟨?_, hs ▸ sS⟩
        show (step st u).1 = b ∨ _
        rw [hs]
        exact sA.elim (fun h => by rw [h]; exact hA) fun ⟨o, ho, h⟩ => .inr ⟨o, .next hu ho, h⟩
    have hfold : ∀ (cs : List Name) (st : Best × List (List Nat)), (∀ u ∈ cs, u ∈ cell p (a :: rest)) →
        A st → st.1.isSome → A (cs.foldl step st) ∧ (cs.foldl step st).1.isSome := by
      intro cs
      induction cs with
      | nil => exact fun st _ hA hS => ⟨hA, hS⟩
      | cons u us ih =>
        intro st hc hA hS
        obtain ⟨hA', hS'⟩ := hstep st u (hc u (.head _)) hA (.inl hS)
        exact ih _ (fun v hv => hc v (.tail _ hv)) hA' hS'
    obtain ⟨u, us, hcs⟩ := List.exists_cons_of_ne_nil (show byInvariant inv p (cell p (a :: rest)) ≠ [] from by
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hne p (a :: rest) (List.cons_ne_nil _ _))
      exact List.ne_nil_of_mem (mem_byInvariant.2 hv))
    have hc : ∀ v ∈ u :: us, v ∈ cell p (a :: rest) := fun v hv => mem_byInvariant.1 (hcs ▸ hv)
    rw [hcs, List.foldl_cons]
    by_cases hb : b.isSome
    · obtain ⟨hA', hS'⟩ := hstep (b, []) u (hc u (.head _)) (.inl rfl) (.inl hb)
      exact hfold us _ (fun v hv => hc v (.tail _ hv)) hA' hS'
    · obtain ⟨hA', hS'⟩ := hstep (b, []) u (hc u (.head _)) (.inl rfl)
        (.inr (by cases b <;> simp_all))
      exact hfold us _ (fun v hv => hc v (.tail _ hv)) hA' hS'

/-- **The canonical leaf is found**, with no hypothesis on pruning: a leaf
reached from nothing individualized, with its key. -/
theorem canonicalLeaf_found {cell : List Name → List Name → List Name} {inv key : List Name → List Nat}
    (hsub : ∀ p r u, u ∈ cell p r → u ∈ r) (hne : ∀ p r, r ≠ [] → cell p r ≠ []) (U : List Name) :
    ∃ o, canonicalLeaf cell inv key U = some (o, fullKey inv key o) ∧ Chosen cell [] U o := by
  obtain ⟨hA, hS⟩ := search_found (inv := inv) (key := key) hsub hne U.length (p := []) (r := U) none (Nat.le_refl _)
  rcases hA with h | ⟨o, ho, h⟩
  · rw [h] at hS; exact absurd hS (by simp)
  · exact ⟨o, h, ho⟩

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
