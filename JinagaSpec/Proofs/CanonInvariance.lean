import JinagaSpec.Proofs.Relabel
import JinagaSpec.Proofs.CanonOrder

/-!
# The canonical order reads a level as every writing of it is alike (jinaga-spec#156)

Toward "every writing of a read has feeds of the same keys": the steps of the
canonical order (`CanonOrder.lean`) that read a level, each shown to read
only what every writing of the level shares.

* The cheapest joins (`dists`) read each unit's path conditions as a
  multiset, from its side (`pathsAt`): `dists_congr`.
* The greedy order (`greedy`, `pickNext`) reads the units by name, when the
  key tells them apart: `greedy_congr`.
* So a level's order (`orderedNames`) is the same for two levels of the same
  units, alike in their path conditions from each unit's side and in how
  often their existential conditions name each unit, when the labelling
  tells their units apart: `orderedNames_congr`.
* `arrange` places the conditions alike on two levels of the same matches in
  the same order, alike in their path conditions from each match's side and
  in their existential conditions (`arrange_congr`): a match's path
  conditions are those at it whose other end is not placed after it
  (`homed_perm`), sorted by a key that tells them apart when their ends are
  in the context (`pathSortKey_inj`).

The writings: `Specification.WritingOf`, decided by `isWritingOf`
(`Specification.isWritingOf_iff`).

* **A level in canonical order at every depth** (`canonLevel`) is the same
  for two levels of one view (`levelView`: spread at every depth and
  sorted, as `WritingOf` reads them), in one context, when each is in scope
  of the context, declares each label once and none of the context, and the
  labelling tells its labels apart (`LevelOk`): `canonLevel_congr`. The
  view gives each label's path conditions from its side (`view_paths`) and
  the existential conditions spread and sorted (`view_existentials`); the
  levels inside are alike by induction, and the sort key of a level's
  existential conditions tells them apart (`condSortKey_inj`).

Not yet proved: that the labelling is alike up to the spread's symmetries,
and so that every writing of a specification has feeds of the same keys.
-/

namespace JinagaSpec

/-! ## Lists equal up to a map -/

/-- Two lists alike under `φ` and `φ'` are alike under any `g` and `g'` that
read only them. -/
theorem perm_map_of_perm_map {α α' β γ : Type} {φ : α → β} {φ' : α' → β} {g : α → γ} {g' : α' → γ} :
    ∀ {l : List α} {l' : List α'}, (l.map φ).Perm (l'.map φ') → (∀ a ∈ l, ∀ b ∈ l', φ a = φ' b → g a = g' b) →
      (l.map g).Perm (l'.map g')
  | [], l', h, _ => by
    have := h.length_eq; cases l' <;> simp_all
  | a :: t, l', h, hg => by
    obtain ⟨b, hb, e⟩ := List.mem_map.1 (h.subset (List.mem_cons_self ..))
    obtain ⟨s, u, rfl⟩ := List.append_of_mem hb
    have h2 : (t.map φ).Perm ((s ++ u).map φ') := by
      have := h.trans (List.perm_middle.map φ')
      rw [List.map_cons, List.map_cons, e] at this
      exact this.cons_inv
    have ih := perm_map_of_perm_map h2 fun x hx y hy => hg x (List.mem_cons_of_mem _ hx) y (by
      rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy))
    rw [List.map_cons, hg a (List.mem_cons_self ..) b hb e.symm]
    exact ((ih.cons _).trans (List.perm_middle.map g').symm)

/-- And so, filtered by predicates that read only them. -/
theorem perm_filter_map {α α' β : Type} {φ : α → β} {φ' : α' → β} {p : α → Bool} {p' : α' → Bool}
    {l : List α} {l' : List α'} (h : (l.map φ).Perm (l'.map φ'))
    (hp : ∀ a ∈ l, ∀ b ∈ l', φ a = φ' b → p a = p' b) :
    ((l.filter p).map φ).Perm ((l'.filter p').map φ') := by
  have e : ∀ {α : Type} (l : List α) (p : α → Bool) (φ : α → β),
      (l.filter p).map φ = (l.map fun a => if p a then some (φ a) else none).filterMap id := by
    intro α l p φ; induction l with
    | nil => rfl
    | cons a l ih => cases hpa : p a <;> simp [hpa, ih]
  rw [e, e]
  exact (perm_map_of_perm_map h fun a ha b hb e => by rw [hp a ha b hb e, e]).filterMap id

/-- **Counted through filters**: two lists whose items under `φ`, filtered by
each `R i` of `I`, are alike, and each of whose items some `R i` of `I` keeps, are alike
under `φ`. -/
theorem perm_map_of_filters {α β ι : Type} {φ : α → β} {R : ι → β → Bool} {I : List ι} {C C' : List α}
    (hcover : ∀ c ∈ C ++ C', ∃ i ∈ I, R i (φ c) = true)
    (h : ∀ i ∈ I, ((C.filter fun c => R i (φ c)).map φ).Perm ((C'.filter fun c => R i (φ c)).map φ)) :
    (C.map φ).Perm (C'.map φ) := by
  classical
  rw [List.perm_iff_count]
  intro b
  by_cases hb : ∃ c ∈ C ++ C', φ c = b
  · obtain ⟨c, hc, rfl⟩ := hb
    obtain ⟨i, hiI, hi⟩ := hcover c hc
    have key : ∀ l : List α, (l.map φ).count (φ c) = ((l.filter fun c => R i (φ c)).map φ).count (φ c) := fun l => by
      simp only [List.count, List.countP_map, List.countP_filter]
      exact List.countP_congr fun a _ => by
        simp only [Function.comp, beq_iff_eq, Bool.and_eq_true]
        exact ⟨fun e => ⟨e, e ▸ hi⟩, fun ⟨e, _⟩ => e⟩
    rw [key C, key C']
    exact List.perm_iff_count.1 (h i hiI) _
  · have hn : ∀ l : List α, l ⊆ C ++ C' → (l.map φ).count b = 0 := fun l hl =>
      List.count_eq_zero.2 fun hm => by
        obtain ⟨c, hc, e⟩ := List.mem_map.1 hm
        exact hb ⟨c, hl hc, e⟩
    rw [hn C fun _ h => List.mem_append_left _ h, hn C' fun _ h => List.mem_append_right _ h]


/-! ## The cheapest join reads each node's path conditions as a set -/

theorem minCost_some (a b : Cost) :
    minCost (some a) (some b) = some (if b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 < a.2) then b else a) := by
  simp only [minCost, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  split <;> rfl

theorem minCost_none (x : Option Cost) : minCost x none = x := by cases x <;> rfl

theorem minCost_comm : ∀ x y : Option Cost, minCost x y = minCost y x
  | none, none | none, some _ | some _, none => rfl
  | some a, some b => by
    rw [minCost_some, minCost_some]
    congr 1
    split <;> split <;> first | rfl | exact Prod.ext (by omega) (by omega)

theorem minCost_assoc : ∀ x y z : Option Cost, minCost (minCost x y) z = minCost x (minCost y z)
  | none, _, _ => rfl
  | some _, none, _ => rfl
  | some a, some b, none => by
    show minCost _ none = minCost (some a) (some b)
    rw [minCost_none]
  | some a, some b, some c => by
    rw [minCost_some, minCost_some, minCost_some, minCost_some]
    congr 1
    repeat' split
    all_goals first | rfl | exact Prod.ext (by omega) (by omega) | omega

/-- Folding the least cost reads the costs as a multiset. -/
theorem foldl_minCost_perm {l l' : List (Option Cost)} (h : l.Perm l') (a : Option Cost) :
    l.foldl minCost a = l'.foldl minCost a :=
  h.foldl_eq' (fun x _ y _ z => by rw [minCost_assoc, minCost_comm x, ← minCost_assoc]) a

theorem foldl_minCost_pair {α : Type} (u v : α → Option Cost) : ∀ (l : List α) (a : Option Cost),
    l.foldl (fun acc e => minCost acc (minCost (u e) (v e))) a = (l.map u ++ l.map v).foldl minCost a := by
  intro l a
  have : ∀ (l : List α) a, l.foldl (fun acc e => minCost acc (minCost (u e) (v e))) a =
      (l.flatMap fun e => [u e, v e]).foldl minCost a := by
    intro l; induction l with
    | nil => intro a; rfl
    | cons e l ih =>
      intro a
      rw [List.foldl_cons, List.flatMap_cons, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, minCost_assoc]
  rw [this]
  refine foldl_minCost_perm ?_ a
  induction l with
  | nil => exact .refl _
  | cons e l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    exact .cons _ ((ih.cons _).trans List.perm_middle.symm)

theorem foldl_minCost_filter {α : Type} (p : α → Bool) (f : α → Option Cost) : ∀ (l : List α) (a : Option Cost),
    (l.map fun e => if p e then f e else none).foldl minCost a = ((l.filter p).map f).foldl minCost a
  | [], _ => rfl
  | e :: l, a => by
    simp only [List.map_cons, List.foldl_cons, List.filter_cons]
    cases p e <;> simp [minCost_none, foldl_minCost_filter p f l]

/-- The path conditions at `x`, each from `x`'s side: those written on it,
and those written on another match that reach it, reversed. What the
specification spread writes on `x` (`spreadStep`). -/
def pathsAt (es : List Edge) (x : Name) : List PathCondition :=
  (es.filter (·.1 == x)).map (·.2) ++ (es.filter (·.2.labelRight == x)).map (·.reverse.2)

/-- What a path condition from `x`'s side costs `x`, from the cost `d` of its other end. -/
def stepCost (d : Name → Option Cost) (pc : PathCondition) : Option Cost :=
  (d pc.labelRight).map fun c => (c.1 + (if pc.rolesLeft.isEmpty then 0 else 1), c.2 + (pc.rolesLeft.length + pc.rolesRight.length))

theorem relaxCost_eq (es : List Edge) (d : Name → Option Cost) (x : Name) :
    relaxCost es d x = ((pathsAt es x).map (stepCost d)).foldl minCost (d x) := by
  have h : relaxCost es d x = es.foldl (fun acc e => minCost acc (minCost
      ((fun e : Edge => if e.1 == x then stepCost d e.2 else none) e)
      ((fun e : Edge => if e.2.labelRight == x then stepCost d e.reverse.2 else none) e))) (d x) := by
    unfold relaxCost
    congr 1
    funext acc e
    obtain ⟨a, pc⟩ := e
    simp only [stepCost, Edge.reverse, Nat.add_comm pc.rolesRight.length]
    rfl
  rw [h, foldl_minCost_pair, List.foldl_append, foldl_minCost_filter, foldl_minCost_filter, pathsAt,
    List.map_append, List.foldl_append, List.map_map, List.map_map]
  rfl

theorem foldl_minCost_zero : ∀ l : List (Option Cost), l.foldl minCost (some (0, 0)) = some (0, 0)
  | [] => rfl
  | none :: l => foldl_minCost_zero l
  | some b :: l => by
    rw [List.foldl_cons, minCost_some, ite_eq_right (by omega)]
    exact foldl_minCost_zero l

theorem costOf_map (nodes : List Name) (h : Name → Option Cost) (x : Name) :
    costOf nodes (nodes.map h) x = if x ∈ nodes then h x else none := by
  unfold costOf
  split
  · rename_i i hi
    have hx := getElem?_indexIn hi
    rw [ite_eq_left (List.mem_of_getElem? hx), List.getD_eq_getElem?_getD, List.getElem?_map, hx]
    rfl
  · rename_i hi
    rw [ite_eq_right fun hx => by obtain ⟨i, h⟩ := mem_iff_indexIn.1 hx; simp_all]

/-- The costs after `k` rounds, as a function of the node. -/
def costIter (ctx units : List Name) (es : List Edge) : Nat → Name → Option Cost
  | 0 => fun x => if x ∈ ctx ++ units then (if ctx.contains x then some (0, 0) else none) else none
  | k + 1 => fun x => if x ∈ ctx ++ units then relaxCost es (costIter ctx units es k) x else none

theorem costOf_dists (ctx units : List Name) (es : List Edge) :
    costOf (ctx ++ units) (dists ctx units es) = costIter ctx units es units.length := by
  unfold dists
  generalize units.length = n
  induction n with
  | zero => funext x; exact costOf_map _ _ x
  | succ k ih =>
    funext x
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, costOf_map, ih]
    rfl

theorem costIter_ctx {ctx units : List Name} {es : List Edge} {x : Name} (hx : x ∈ ctx) :
    ∀ k, costIter ctx units es k x = some (0, 0)
  | 0 => by simp [costIter, hx]
  | k + 1 => by
    simp only [costIter, ite_eq_left (List.mem_append_left _ hx)]
    rw [relaxCost_eq, costIter_ctx hx k, foldl_minCost_zero]

/-- **The cheapest joins read each unit's path conditions as a multiset**,
from its side (`pathsAt`). -/
theorem dists_congr {ctx U U' : List Name} {es es' : List Edge} (hU : ∀ x, x ∈ U ↔ x ∈ U')
    (hl : U.length = U'.length) (hP : ∀ x ∈ U, (pathsAt es x).Perm (pathsAt es' x)) :
    costOf (ctx ++ U) (dists ctx U es) = costOf (ctx ++ U') (dists ctx U' es') := by
  rw [costOf_dists, costOf_dists, hl]
  generalize U'.length = n
  have hm : ∀ x, x ∈ ctx ++ U ↔ x ∈ ctx ++ U' := fun x => by simp [hU]
  induction n with
  | zero => funext x; simp only [costIter, hm]
  | succ k ih =>
    funext x
    by_cases hc : x ∈ ctx
    · rw [costIter_ctx hc, costIter_ctx hc]
    simp only [costIter, ← hm]
    split
    · rename_i hx
      have hxU : x ∈ U := (List.mem_append.1 hx).resolve_left hc
      rw [relaxCost_eq, relaxCost_eq, ih]
      exact foldl_minCost_perm ((hP x hxU).map _) _
    · rfl


/-! ## The greedy order reads the units by name -/

/-- Of the items of a list, the one of least key, when the key tells its items
apart, is the same in every order of the list. -/
theorem least_unique {α : Type} {K : α → List Nat} {S : List α} {a b : α}
    (hK : ∀ x ∈ S, ∀ y ∈ S, K x = K y → x = y) (ha : a ∈ S) (hb : b ∈ S)
    (hla : ∀ y ∈ S, K a ≤ K y) (hlb : ∀ y ∈ S, K b ≤ K y) : a = b :=
  hK a ha b hb (List.le_antisymm (hla b hb) (hlb a ha))

/-- **`pickNext` reads the units by name**: two systems of indices that name
the same units, read the same through the names, pick the same unit. -/
theorem pickNext_congr {J J' : Nat → Nat → Bool} {T T' : Nat → Bool} {K K' : Nat → List Nat}
    {f f' : Nat → Name} {JN : Name → Name → Bool} {TN : Name → Bool} {KN : Name → List Nat}
    {placed placed' rest rest' : List Nat}
    (hJ : ∀ i ∈ rest, ∀ j ∈ placed, J i j = JN (f i) (f j)) (hJ' : ∀ i ∈ rest', ∀ j ∈ placed', J' i j = JN (f' i) (f' j))
    (hT : ∀ i ∈ rest, T i = TN (f i)) (hT' : ∀ i ∈ rest', T' i = TN (f' i))
    (hK : ∀ i ∈ rest, K i = KN (f i)) (hK' : ∀ i ∈ rest', K' i = KN (f' i))
    (hinj : ∀ x ∈ rest.map f, ∀ y ∈ rest.map f, KN x = KN y → x = y)
    (hp : placed.map f = placed'.map f') (hr : (rest.map f).Perm (rest'.map f')) (hne : rest ≠ []) :
    f (pickNext J T K placed rest) = f' (pickNext J' T' K' placed' rest') := by
  have hne' : rest' ≠ [] := fun h => hne (by simpa [h] using hr.length_eq)
  have hany : ∀ u ∈ rest, ∀ u' ∈ rest', f u = f' u' → placed.any (J u) = placed'.any (J' u') := fun u hu u' hu' e => by
    have : ∀ (P R : List Nat) (g : Nat → Name) (J : Nat → Nat → Bool), (∀ i ∈ R, ∀ j ∈ P, J i j = JN (g i) (g j)) →
        ∀ u ∈ R, P.any (J u) = (P.map g).any (JN (g u)) := fun P R g J h u hu => by
      rw [List.any_map, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      exact ⟨fun ⟨j, hj, e⟩ => ⟨j, hj, by rw [Function.comp_apply, ← h u hu j hj]; exact e⟩,
        fun ⟨j, hj, e⟩ => ⟨j, hj, by rw [h u hu j hj]; exact e⟩⟩
    rw [this placed rest f J hJ u hu, this placed' rest' f' J' hJ' u' hu', hp, e]
  have hc1 := perm_filter_map (p := fun u => placed.any (J u)) (p' := fun u => placed'.any (J' u)) hr
    fun a ha b hb e => hany a ha b hb e
  have hc2 := perm_filter_map (p := fun u => T u || placed.any (J u)) (p' := fun u => T' u || placed'.any (J' u)) hr
    fun a ha b hb e => by simp only [hT a ha, hT' b hb, e, hany a ha b hb e]
  have hemp : ∀ {l l' : List Nat}, (l.map f).Perm (l'.map f') → l.isEmpty = l'.isEmpty := by
    intro l l' h
    have := h.length_eq; simp only [List.length_map] at this
    cases l <;> cases l' <;> simp_all
  have hCC : ((pickCands J T placed rest).map f).Perm ((pickCands J' T' placed' rest').map f') := by
    dsimp only [pickCands]
    rw [hemp hc1, hemp hc2]
    split
    · exact hc1
    · split
      · exact hc2
      · exact hr
  have hsub := pickCands_sub J T placed rest
  have hsub' := pickCands_sub J' T' placed' rest'
  obtain ⟨hm, hl⟩ := pickNext_least (K := K) (placed := placed) hne
  obtain ⟨hm', hl'⟩ := pickNext_least (K := K') (placed := placed') hne'
  refine least_unique (K := KN) (fun x hx y hy => hinj x (List.map_subset _ hsub hx) y
      (List.map_subset _ hsub hy)) (List.mem_map_of_mem hm) (hCC.symm.subset (List.mem_map_of_mem hm')) ?_ ?_
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [← hK _ (hsub hm), ← hK _ (hsub hz)]; exact hl z hz
  · intro y hy
    obtain ⟨z, hz, e⟩ := List.mem_map.1 (hCC.subset hy)
    rw [← e, ← hK' _ (hsub' hm'), ← hK' _ (hsub' hz)]; exact hl' z hz


theorem greedy_nil {J : Nat → Nat → Bool} {T : Nat → Bool} {K : Nat → List Nat} :
    ∀ (n : Nat) (placed : List Nat), greedy J T K n placed [] = placed
  | 0, _ => List.append_nil _
  | _ + 1, _ => rfl

/-- **The greedy order reads the units by name** (`pickNext_congr`). -/
theorem greedy_congr {J J' : Nat → Nat → Bool} {T T' : Nat → Bool} {K K' : Nat → List Nat}
    {f f' : Nat → Name} {JN : Name → Name → Bool} {TN : Name → Bool} {KN : Name → List Nat} :
    ∀ (n n' : Nat) (placed placed' rest rest' : List Nat), rest.length ≤ n → rest'.length ≤ n' →
      (∀ i ∈ rest, ∀ j ∈ placed ++ rest, J i j = JN (f i) (f j)) →
      (∀ i ∈ rest', ∀ j ∈ placed' ++ rest', J' i j = JN (f' i) (f' j)) →
      (∀ i ∈ rest, T i = TN (f i)) → (∀ i ∈ rest', T' i = TN (f' i)) →
      (∀ i ∈ rest, K i = KN (f i)) → (∀ i ∈ rest', K' i = KN (f' i)) →
      (∀ x ∈ rest.map f, ∀ y ∈ rest.map f, KN x = KN y → x = y) → (rest.map f).Nodup →
      placed.map f = placed'.map f' → (rest.map f).Perm (rest'.map f') →
      (greedy J T K n placed rest).map f = (greedy J' T' K' n' placed' rest').map f'
  | n, n', placed, placed', [], rest', _, _, _, _, _, _, _, _, _, _, hp, hr => by
    have : rest' = [] := by simpa using hr.length_eq.symm
    subst this
    rw [greedy_nil, greedy_nil, hp]
  | 0, _, _, _, _ :: _, _, hn, _, _, _, _, _, _, _, _, _, _, _ => absurd hn (by simp)
  | _, 0, _, _, _ :: _, rest', _, hn', _, _, _, _, _, _, _, _, _, hr => by
    cases rest' with
    | nil => simp at hr
    | cons => exact absurd hn' (by simp)
  | n + 1, n' + 1, placed, placed', r :: rs, rest', hn, hn', hJ, hJ', hT, hT', hK, hK', hinj, hnd, hp, hr => by
    obtain ⟨r', rs', rfl⟩ : ∃ r' rs', rest' = r' :: rs' := by
      cases rest' with
      | nil => simp at hr
      | cons r' rs' => exact ⟨r', rs', rfl⟩
    rw [greedy, greedy]
    have hx := pickNext_congr (K := K) (K' := K') (placed := placed) (placed' := placed')
      (fun i hi j hj => hJ i hi j (List.mem_append_left _ hj)) (fun i hi j hj => hJ' i hi j (List.mem_append_left _ hj))
      hT hT' hK hK' hinj hp hr (List.cons_ne_nil r rs)
    have hm := pickNext_mem (joined := J) (toCtx := T) (key := K) (placed := placed) (List.cons_ne_nil r rs)
    have hm' := pickNext_mem (joined := J') (toCtx := T') (key := K') (placed := placed') (List.cons_ne_nil r' rs')
    generalize pickNext J T K placed (r :: rs) = x at hx hm ⊢
    generalize pickNext J' T' K' placed' (r' :: rs') = x' at hx hm' ⊢
    have he : ((r :: rs).map f).Perm (f x :: ((r :: rs).erase x).map f) :=
      (List.perm_cons_erase hm).map f
    have he' : ((r' :: rs').map f').Perm (f' x' :: ((r' :: rs').erase x').map f') :=
      (List.perm_cons_erase hm').map f'
    have hs : ((r :: rs).erase x) ⊆ r :: rs := List.erase_subset
    have hs' : ((r' :: rs').erase x') ⊆ r' :: rs' := List.erase_subset
    have hpr : ∀ (P R : List Nat) (y : Nat), y ∈ R → P ++ [y] ++ R.erase y ⊆ P ++ R := fun P R y hy z hz => by
      simp only [List.mem_append, List.mem_singleton] at hz ⊢
      rcases hz with (h | rfl) | h
      · exact .inl h
      · exact .inr hy
      · exact .inr (List.erase_subset h)
    refine greedy_congr n n' _ _ _ _ ?_ ?_ (fun i hi j hj => hJ i (hs hi) j (hpr _ _ _ hm hj))
      (fun i hi j hj => hJ' i (hs' hi) j (hpr _ _ _ hm' hj)) (fun i hi => hT i (hs hi)) (fun i hi => hT' i (hs' hi))
      (fun i hi => hK i (hs hi)) (fun i hi => hK' i (hs' hi))
      (fun a ha b hb => hinj a (List.map_subset _ hs ha) b (List.map_subset _ hs hb)) (he.nodup_iff.1 hnd).of_cons
      (by rw [List.map_append, List.map_append, hp, List.map_singleton, List.map_singleton, hx]) ?_
    · rw [List.length_erase_of_mem hm]; simpa using hn
    · rw [List.length_erase_of_mem hm']; simpa using hn'
    · have := (he.symm.trans hr).trans he'
      rw [hx] at this
      exact this.cons_inv


/-! ## A level's order reads its path conditions from each unit's side -/

theorem joins_pathsAt (es : List Edge) (x y : Name) : joins es x y = (pathsAt es x).any (·.labelRight == y) := by
  rw [Bool.eq_iff_iff]
  simp only [joins, pathsAt, List.any_eq_true, List.mem_append, List.mem_map, List.mem_filter, Prod.exists,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨a, pc, h, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨pc, .inl ⟨a, pc, ⟨h, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨_, .inr ⟨a, pc, ⟨h, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨q, (⟨a, pc, ⟨h, rfl⟩, rfl⟩ | ⟨a, pc, ⟨h, rfl⟩, rfl⟩), rfl⟩
    · exact ⟨a, pc, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨a, pc, h, .inr ⟨rfl, rfl⟩⟩


theorem toCtx_pathsAt {es : List Edge} {ctx : List Name} (hw : ∀ e ∈ es, e.1 ∉ ctx) (x : Name) :
    (es.any fun (a, pc) => a == x && ctx.contains pc.labelRight) = (pathsAt es x).any (ctx.contains ·.labelRight) := by
  rw [Bool.eq_iff_iff]
  simp only [pathsAt, List.any_eq_true, List.mem_append, List.mem_map, List.mem_filter, Prod.exists,
    Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨a, pc, h, rfl, hc⟩
    exact ⟨pc, .inl ⟨a, pc, ⟨h, rfl⟩, rfl⟩, hc⟩
  · rintro ⟨q, (⟨a, pc, ⟨h, rfl⟩, rfl⟩ | ⟨a, pc, ⟨h, _⟩, rfl⟩), hc⟩
    · exact ⟨a, pc, h, rfl, hc⟩
    · exact absurd hc (hw _ h)

/-- Items of a list whose images under `g` are distinct are told apart by `g`. -/
theorem eq_of_nodup_map {α β : Type} {g : α → β} :
    ∀ {L : List α}, (L.map g).Nodup → ∀ {a b : α}, a ∈ L → b ∈ L → g a = g b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | c :: L, hnd, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with rfl | ha2 <;> rcases List.mem_cons.1 hb with rfl | hb2
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hb2) hnd.1
    · exact absurd (e.symm ▸ List.mem_map_of_mem ha2) hnd.1
    · exact eq_of_nodup_map hnd.2 ha2 hb2 e

/-- The type of the match of `ms` labelled `y`, as `endKey` reads it. -/
abbrev typeIn (ms : List Match) (y : Name) : Name :=
  ((ms.find? (·.unknown.name == y)).map (·.unknown.type)).getD ""

theorem typeIn_mem {ms : List Match} (hnd : (ms.map (·.unknown.name)).Nodup) {m : Match} (hm : m ∈ ms) :
    typeIn ms m.unknown.name = m.unknown.type := by
  cases h : ms.find? (·.unknown.name == m.unknown.name) with
  | none => exact absurd (List.find?_eq_none.1 h m hm) (by simp)
  | some m' =>
    have e := eq_of_nodup_map hnd (List.mem_of_find?_eq_some h) hm (by simpa using List.find?_some h)
    simp [typeIn, h, e]

theorem typeIn_congr {ms ms' : List Match} (hu : (ms.map (·.unknown)).Perm (ms'.map (·.unknown)))
    (hnd : (ms.map (·.unknown.name)).Nodup) (y : Name) : typeIn ms y = typeIn ms' y := by
  have hn : ∀ ms : List Match, ms.map (·.unknown.name) = (ms.map (·.unknown)).map (·.name) := fun ms => by
    simp [Function.comp_def]
  have hnd' : (ms'.map (·.unknown.name)).Nodup := by rw [hn] at hnd ⊢; exact (hu.map _).nodup_iff.1 hnd
  by_cases hy : ∃ m ∈ ms, m.unknown.name = y
  · obtain ⟨m, hm, rfl⟩ := hy
    obtain ⟨m', hm', e⟩ := List.mem_map.1 (hu.subset (List.mem_map_of_mem (f := (·.unknown)) hm))
    rw [typeIn_mem hnd hm, ← e, typeIn_mem hnd' hm']
  · have hy' : ¬ ∃ m ∈ ms', m.unknown.name = y := fun ⟨m', hm', e⟩ => by
      obtain ⟨m, hm, e'⟩ := List.mem_map.1 (hu.symm.subset (List.mem_map_of_mem (f := (·.unknown)) hm'))
      exact hy ⟨m, hm, by rw [e', e]⟩
    have hnone : ∀ ms : List Match, (¬ ∃ m ∈ ms, m.unknown.name = y) → typeIn ms y = "" := fun ms h => by
      rw [typeIn, List.find?_eq_none.2 fun m hm e => h ⟨m, hm, by simpa using e⟩]; rfl
    rw [hnone ms hy, hnone ms' hy']

theorem flatMap_append_perm {α β : Type} (A B : α → List β) :
    ∀ l : List α, (l.flatMap fun a => A a ++ B a).Perm (l.flatMap A ++ l.flatMap B)
  | [] => .refl _
  | a :: l => by
    simp only [List.flatMap_cons, List.append_assoc]
    exact .append_left _ (((flatMap_append_perm A B l).append_left _).trans (List.perm_append_comm_assoc _ _ _))

/-- The key of a path condition from a unit's side. -/
abbrev sideKey (ctx : List Name) (ms : List Match) (pc : PathCondition) : List Nat :=
  listKey roleKey pc.rolesLeft ++ endKey ctx ms pc.labelRight ++ listKey roleKey pc.rolesRight

theorem edgeKeys_perm (ctx : List Name) (ms : List Match) (x : Name) :
    (edgeKeys ctx ms x).Perm ((pathsAt (unitEdges ms) x).map (sideKey ctx ms)) := by
  refine (flatMap_append_perm _ _ _).trans ?_
  simp only [pathsAt, List.map_append, List.map_map]
  refine .append (.of_eq ?_) (.of_eq ?_)
  all_goals
    induction unitEdges ms with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨a, pc⟩ := e
      simp only [List.flatMap_cons, List.filter_cons]
      split <;> simp_all [Edge.reverse]


theorem map_getD_range {α β : Type} (L : List α) (g : α → β) (d : β) :
    (List.range L.length).map ((L.map g).getD · d) = L.map g :=
  List.ext_getElem (by simp) fun i h _ => by simp only [List.length_map, List.length_range] at h; simp [h]

theorem permuteBy_map {α β : Type} (g : α → β) (d : β) {L : List α} :
    ∀ {idx : List Nat}, (∀ i ∈ idx, i < L.length) → (permuteBy idx L).map g = idx.map ((L.map g).getD · d)
  | [], _ => rfl
  | i :: idx, h => by
    have hi := h i (List.mem_cons_self ..)
    have ih := permuteBy_map g d (idx := idx) fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [permuteBy, List.filterMap_cons, List.getElem?_eq_getElem hi, List.map_cons] at ih ⊢
    rw [ih]; simp [hi]

theorem orderedNames_eq (rank : Name → Nat) (ctx : List Name) (ms : List Match) :
    orderedNames rank ctx ms = (levelOrder rank ctx ms).map ((ms.map (·.unknown.name)).getD · "") :=
  permuteBy_map _ _ fun _ hi => List.mem_range.1 ((levelOrder_perm rank ctx ms).subset hi)

theorem unitKey_unknown {rank : Name → Nat} {ctx : List Name} {ms : List Match} {d : Name → Option Cost}
    {m m' : Match} (h : m.unknown = m'.unknown) : unitKey rank ctx ms d m = unitKey rank ctx ms d m' := by
  simp only [unitKey, structKey, h]

theorem unitKey_congr {rank : Name → Nat} {ctx : List Name} {ms ms' : List Match} {d d' : Name → Option Cost}
    (u : Label) (hd : d u.name = d' u.name)
    (hN : ∀ e, naming (existentials ms) e u.name = naming (existentials ms') e u.name)
    (hl : (existentials ms).length = (existentials ms').length)
    (hE : sortKeys (edgeKeys ctx ms u.name) = sortKeys (edgeKeys ctx ms' u.name)) :
    unitKey rank ctx ms d (.mk u []) = unitKey rank ctx ms' d' (.mk u []) := by
  simp only [unitKey, structKey, Match.unknown, hl, hd, hN, hE]

theorem last_eq_of_append_eq {A B : List Nat} {a b : Nat} (h : A ++ [a] = B ++ [b]) : a = b := by
  simpa using congrArg List.getLast? h

/-- **A level's order reads its matches' path conditions from each unit's
side**, and its existential conditions only by what they name: two levels
of the same units (`hu`, labelled apart, apart from the context), whose path
conditions are alike from each label's side, and whose existential
conditions name each unit as often, have the same order, when the labelling
tells their units apart. -/
theorem orderedNames_congr {rank : Name → Nat} {ctx : List Name} {ms ms' : List Match}
    (hu : (ms.map (·.unknown)).Perm (ms'.map (·.unknown))) (hnd : (ms.map (·.unknown.name)).Nodup)
    (hctx : ∀ m ∈ ms, m.unknown.name ∉ ctx)
    (hP : ∀ x ∈ ms.map (·.unknown.name), (pathsAt (unitEdges ms) x).Perm (pathsAt (unitEdges ms') x))
    (hN : ∀ e x, naming (existentials ms) e x = naming (existentials ms') e x)
    (hl : (existentials ms).length = (existentials ms').length)
    (hrank : ∀ x ∈ ms.map (·.unknown.name), ∀ y ∈ ms.map (·.unknown.name), rank x = rank y → x = y) :
    orderedNames rank ctx ms = orderedNames rank ctx ms' := by
  have hn : ∀ ms : List Match, ms.map (·.unknown.name) = (ms.map (·.unknown)).map (·.name) := fun ms => by
    simp [Function.comp_def]
  have hU : (ms.map (·.unknown.name)).Perm (ms'.map (·.unknown.name)) := by rw [hn, hn]; exact hu.map _
  have hnd' := hU.nodup_iff.1 hnd
  have hw : ∀ ms : List Match, (∀ m ∈ ms, m.unknown.name ∉ ctx) → ∀ e ∈ unitEdges ms, e.1 ∉ ctx := by
    rintro ms h ⟨a, pc⟩ he
    obtain ⟨m, hm, rfl, _⟩ := mem_unitEdges.1 he
    exact h m hm
  have hctx' : ∀ m ∈ ms', m.unknown.name ∉ ctx := fun m hm =>
    have ⟨m₀, hm₀, e⟩ := List.mem_map.1 (hU.symm.subset (List.mem_map_of_mem hm))
    e ▸ hctx m₀ hm₀
  have hd := dists_congr (ctx := ctx) (fun x => hU.mem_iff) hU.length_eq hP
  have hE : ∀ x ∈ ms.map (·.unknown.name), sortKeys (edgeKeys ctx ms x) = sortKeys (edgeKeys ctx ms' x) := fun x hx => by
    have he : endKey ctx ms = endKey ctx ms' := funext fun y => by
      unfold endKey; split; · rfl
      · exact congrArg (1 :: nameKey ·) (typeIn_congr hu hnd y)
    refine sortKeys_perm ((edgeKeys_perm ctx ms x).trans ?_ |>.trans (edgeKeys_perm ctx ms' x).symm)
    rw [show sideKey ctx ms = sideKey ctx ms' from funext fun pc => by unfold sideKey; rw [he]]
    exact (hP x hx).map _
  have hf : ∀ (L : List Match), ∀ i ∈ List.range L.length, (L.map (·.unknown.name)).getD i "" ∈ L.map (·.unknown.name) :=
    fun L i hi => by
      have hi' : i < (L.map (·.unknown.name)).length := by simpa using List.mem_range.1 hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact List.getElem_mem _
  rw [orderedNames_eq, orderedNames_eq]
  unfold levelOrder
  dsimp only
  refine greedy_congr (JN := joins (unitEdges ms))
    (TN := fun x => (pathsAt (unitEdges ms) x).any (ctx.contains ·.labelRight))
    (KN := fun y => unitKey rank ctx ms (costOf (ctx ++ ms.map (·.unknown.name))
      (dists ctx (ms.map (·.unknown.name)) (unitEdges ms))) (.mk ⟨y, typeIn ms y⟩ []))
    _ _ _ _ _ _ (Nat.le_of_eq List.length_range) (Nat.le_of_eq List.length_range) (fun _ _ _ _ => rfl) ?_
    (fun _ _ => toCtx_pathsAt (hw ms hctx) _) ?_ ?_ ?_ ?_ ?_ rfl ?_
  · intro i hi j _; rw [joins_pathsAt, joins_pathsAt, (hP _ (hU.mem_iff.2 (hf _ i hi))).any_eq]
  · intro i hi; rw [toCtx_pathsAt (hw ms' hctx'), (hP _ (hU.mem_iff.2 (hf _ i hi))).any_eq]
  · intro i hi
    have hi := List.mem_range.1 hi
    simp only [List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_map, Option.map_some,
      Option.getD_some]
    exact unitKey_unknown (by rw [typeIn_mem hnd (List.getElem_mem hi)]; rfl)
  · intro i hi
    have hi := List.mem_range.1 hi
    simp only [List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_map, Option.map_some,
      Option.getD_some]
    rw [unitKey_unknown (m' := .mk ⟨ms'[i].unknown.name, typeIn ms ms'[i].unknown.name⟩ [])
      (by rw [typeIn_congr hu hnd, typeIn_mem hnd' (List.getElem_mem hi)]; rfl)]
    exact (unitKey_congr _ (congrFun hd _).symm (fun e => (hN e _).symm) hl.symm
      (hE _ (hU.mem_iff.2 (List.mem_map_of_mem (List.getElem_mem hi)))).symm)
  · rw [map_getD_range]
    intro x hx y hy e
    exact hrank x hx y hy (last_eq_of_append_eq e)
  · rw [map_getD_range]; exact hnd
  · rw [map_getD_range, map_getD_range]; exact hU


/-! ## Writings -/

mutual
  theorem spreadProjection_erase : ∀ p : Projection, (spreadProjection p.erase).erase = spreadProjection p.erase
    | .fact _ => rfl
    | .composite cs => by
      simp only [Projection.erase, spreadProjection, spreadComponents_erase cs]
  theorem spreadComponents_erase : ∀ cs : List Component,
      Component.eraseList (spreadComponents (Component.eraseList cs)) = spreadComponents (Component.eraseList cs)
    | [] => rfl
    | .specification n ms p :: cs => by
      simp only [Component.eraseList, spreadComponents, spreadProjection_erase p, spreadComponents_erase cs]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
      simp only [Component.eraseList, spreadComponents_erase cs]
end

/-- The spread drops what `erase` drops. -/
theorem spreadSpec_erase (s : Specification) : (spreadSpec s).erase = spreadSpec s := by
  simp only [spreadSpec, Specification.erase, spreadProjection_erase]

/-- An erased specification is renamed legally and reordered to its least
named one. -/
theorem Specification.rewrites_leastNamed {a : Specification} (ha : a.erase = a) :
    ∃ σ, a.LegalRenaming σ ∧ (a.relabel σ).Reorders a.leastNamed ∧ a.leastNamed.given = a.given := by
  have h := a.rewrites_normalize
  have hg := a.normalize_given
  rw [Specification.normalize, ha] at h hg
  obtain ⟨σ, hσ, hr⟩ := h
  exact ⟨σ, hσ, hr, hg⟩

/-- **`isWritingOf` decides `WritingOf`.** -/
theorem Specification.isWritingOf_iff {s t : Specification} : s.isWritingOf t = true ↔ s.WritingOf t := by
  have ha := spreadSpec_erase s
  have hb := spreadSpec_erase t
  rw [Specification.isWritingOf, Specification.WritingOf, beq_iff_eq, Specification.normalize, Specification.normalize, ha, hb]
  refine ⟨fun h => ?_, fun ⟨ρ, hρ, h⟩ => congrArg specKey (Specification.leastNamed_corr hρ h).symm⟩
  have hN := specKey_inj h
  generalize spreadSpec s = a, spreadSpec t = b at ha hb hN ⊢
  obtain ⟨σ, hσ, hra, hga⟩ := Specification.rewrites_leastNamed ha
  obtain ⟨τ, hτ, hrb, hgb⟩ := Specification.rewrites_leastNamed hb
  obtain ⟨g, hg, hgτ⟩ := Specification.LegalRenaming.inverse hτ
  have hs : (a.relabel σ).sorted = (b.relabel τ).sorted := by
    rw [Specification.sorted_reorders hra, Specification.sorted_reorders hrb, hN]
  have hgiv : a.given = b.given := by rw [← hga, ← hgb, hN]
  -- What `σ` takes a label or given of `a` to is one of `b` renamed by `τ`.
  have hdom : ∀ x ∈ a.labelsIn ++ a.given.map (·.name),
      σ x ∈ (b.relabel τ).labelsIn ++ (b.relabel τ).given.map (·.name) := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · have h1 : σ x ∈ (a.relabel σ).labelsIn := by
        rw [Specification.labelsIn_relabel]; exact List.mem_map_of_mem hx
      have h2 := (Specification.labelsIn_reorders hra _).1 h1
      rw [hN] at h2
      exact List.mem_append_left _ ((Specification.labelsIn_reorders hrb _).2 h2)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      rw [hσ.1 l hl]
      exact List.mem_append_right _ (List.mem_map_of_mem (f := (·.name)) (show l ∈ b.given from hgiv ▸ hl))
  refine ⟨fun x => g (σ x), ⟨fun l hl => ?_, fun x hx y hy e => hσ.2 x hx y hy (hg.2 _ (hdom x hx) _ (hdom y hy) e)⟩, ?_⟩
  · show g (σ l.name) = l.name
    rw [hσ.1 l hl]; exact hg.1 l (show l ∈ b.given from hgiv ▸ hl)
  · rw [← Specification.relabel_relabel (f := σ) (g := g) fun _ _ => rfl, Specification.sorted_relabel_congr hs g, hgτ]


/-! ## `arrange` places the conditions alike -/

/-- Whether a path condition's other end is a match of `L` placed after the
`i`th. -/
abbrev laterIn (L : List Match) (i : Nat) (pc : PathCondition) : Bool :=
  (indexIn pc.labelRight (names L)).any (i < ·)

theorem filter_map_eq_flatMap {α β : Type} (p : α → Bool) (f : α → β) (l : List α) :
    (l.filter p).map f = l.flatMap fun a => if p a then [f a] else [] := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

theorem filterMap_eq_flatMap {α β : Type} (f : α → Option β) (l : List α) :
    l.filterMap f = l.flatMap fun a => (f a).toList := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih]

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (.head _), flatMap_congr_mem fun b hb => h b (.tail _ hb)]

/-- **The path conditions `homed` places on a match** are those at it, from
its side, whose other end is not placed after it. -/
theorem homed_perm {L : List Match} (hnd : (names L).Nodup)
    (hself : ∀ e ∈ unitEdges L, e.2.labelRight ≠ e.1) {i : Nat} (hi : i < L.length) :
    (homed L i).Perm ((pathsAt (unitEdges L) L[i].unknown.name).filter fun pc => !laterIn L i pc) := by
  have hx : indexIn L[i].unknown.name (names L) = some i := indexIn_names hnd hi
  simp only [pathsAt, List.filter_append, homed]
  rw [filter_map_eq_flatMap, filter_map_eq_flatMap, List.filter_flatMap, List.filter_flatMap]
  refine List.Perm.trans ?_ (flatMap_append_perm _ _ _)
  rw [filterMap_eq_flatMap]
  refine .of_eq (flatMap_congr_mem fun e he => ?_)
  obtain ⟨a, pc⟩ := e
  obtain ⟨m, hm, rfl, -⟩ := mem_unitEdges.1 he
  have hne := hself _ he
  obtain ⟨ia, hia⟩ := mem_iff_indexIn.1 (List.mem_map_of_mem (f := (·.unknown.name)) hm)
  have hidx : ∀ {y : Name} {j : Nat}, indexIn y (names L) = some j → (y == L[i].unknown.name) = (j == i) :=
    fun {y j} hy => by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact ⟨fun e => Option.some.inj (hy.symm.trans (e ▸ hx)), fun e => by
        subst e; exact Option.some.inj ((getElem?_indexIn hy).symm.trans (getElem?_indexIn hx))⟩
  simp only [names] at hia hidx
  simp only [laterIn, names, Edge.reverse, hia, hidx hia]
  cases hb : indexIn pc.labelRight (L.map (·.unknown.name)) with
  | none =>
    have : (pc.labelRight == L[i].unknown.name) = false := by
      rw [Bool.eq_false_iff]; intro e; rw [beq_iff_eq] at e; rw [e] at hb; simp [names] at hx; rw [hx] at hb; cases hb
    by_cases h1 : ia = i <;> simp [h1, this, hb]
  | some ib =>
    have hab : ia ≠ ib := fun e => hne (by
      subst e; exact Option.some.inj ((getElem?_indexIn hb).symm.trans (getElem?_indexIn hia)))
    simp only [hidx hb]
    by_cases h1 : ia = i <;> by_cases h2 : ib = i <;> by_cases h3 : ia < ib <;> simp [h1, h2, h3, hb, hia, List.filter_cons]
    all_goals first | omega | (by_cases h4 : i < ib <;> simp [h4] <;> omega) | (by_cases h4 : ia < i <;> simp [h4] <;> omega)


/-- `pathSortKey` tells apart the path conditions whose other end is in the context. -/
theorem pathSortKey_inj {ctx : List Name} {a b : PathCondition} (ha : a.labelRight ∈ ctx) (hb : b.labelRight ∈ ctx)
    (h : pathSortKey ctx a = pathSortKey ctx b) : a = b := by
  obtain ⟨i, hi⟩ := mem_iff_indexIn.1 ha
  obtain ⟨j, hj⟩ := mem_iff_indexIn.1 hb
  simp only [pathSortKey, hi, hj, Option.getD_some, List.cons_append, List.cons.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hr := Option.some.inj ((getElem?_indexIn hi).symm.trans (getElem?_indexIn hj))
  have hk := listKey_prefixFree roleKey_prefixFree
  obtain ⟨h1, h2⟩ := hk _ _ _ _ h
  obtain ⟨h3, -⟩ := hk _ _ [] [] (by simpa using h2)
  clear h h2
  cases a; cases b
  simp only [PathCondition.mk.injEq] at h1 h3 hr ⊢
  exact ⟨h1, hr, h3⟩

theorem hostOf_names : ∀ {L L' : List Match}, names L = names L' → ∀ c, hostOf L c = hostOf L' c
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [names] at h
  | m :: L, m' :: L', h, c => by
    simp only [names, List.map_cons, List.cons.injEq] at h
    have ih := hostOf_names (L := L) (L' := L') h.2 c
    have hany : ∀ M : List Match, (M.any fun x => c.freeLabels.contains x.unknown.name) = (M.map (·.unknown.name)).any c.freeLabels.contains :=
      fun M => by rw [List.any_map]; rfl
    rw [hostOf, hostOf, hany L, hany L', h.2, ih]

/-- **`arrange` places the conditions alike** on two levels of the same
matches in the same order, alike in their path conditions from each match's
side and in their existential conditions, when no path condition joins a
match to itself, every path condition's other end and every match is in the
context, and the conditions' sort key tells the existential conditions apart. -/
theorem arrange_congr {rank : Name → Nat} {ctx : List Name} {L L' : List Match}
    (hu : L.map (·.unknown) = L'.map (·.unknown)) (hnd : (names L).Nodup)
    (hself : ∀ e ∈ unitEdges L ++ unitEdges L', e.2.labelRight ≠ e.1)
    (hscope : ∀ e ∈ unitEdges L ++ unitEdges L', e.2.labelRight ∈ ctx)
    (hnames : ∀ m ∈ L, m.unknown.name ∈ ctx)
    (hP : ∀ x ∈ names L, (pathsAt (unitEdges L) x).Perm (pathsAt (unitEdges L') x))
    (hE : (existentials L).Perm (existentials L'))
    (hK : ∀ a ∈ existentials L, ∀ b ∈ existentials L, condSortKey rank ctx a = condSortKey rank ctx b → a = b) :
    arrange rank ctx L = arrange rank ctx L' := by
  have hn : names L = names L' := by
    have := congrArg (List.map (·.name)) hu
    simpa [names, Function.comp_def] using this
  have hlen : L.length = L'.length := by simpa using congrArg List.length hu
  have hnd' : (names L').Nodup := hn ▸ hnd
  have hlater : laterIn L = laterIn L' := by funext i pc; simp only [laterIn, hn]
  -- Every path condition at a match of `L`, from its side, ends in the context.
  have hin : ∀ x, ∀ pc ∈ pathsAt (unitEdges L) x, pc.labelRight ∈ ctx := fun x pc h => by
    simp only [pathsAt, List.mem_append, List.mem_map, List.mem_filter] at h
    rcases h with ⟨e, ⟨he, -⟩, rfl⟩ | ⟨⟨a, q⟩, ⟨he, -⟩, rfl⟩
    · exact hscope e (List.mem_append_left _ he)
    · obtain ⟨m, hm, rfl, -⟩ := mem_unitEdges.1 he
      exact hnames m hm
  unfold arrange
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  have hi : i < L.length := by simpa using h1
  have hi' : i < L'.length := hlen ▸ hi
  have hui : L[i].unknown = L'[i].unknown := by
    have := congrArg (·[i]?) hu; simpa [hi, hi'] using this
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hui]
  congr 2
  · congr 1
    refine mergeSort_inj_on_perm (fun a ha b hb => pathSortKey_inj ?_ ?_) ?_
    · exact hin _ a ((homed_perm hnd (fun e he => hself e (List.mem_append_left _ he)) hi).subset ha  |> fun h => (List.mem_filter.1 h).1)
    · exact hin _ b ((homed_perm hnd (fun e he => hself e (List.mem_append_left _ he)) hi).subset hb  |> fun h => (List.mem_filter.1 h).1)
    refine (homed_perm hnd (fun e he => hself e (List.mem_append_left _ he)) hi).trans ?_
    refine List.Perm.trans ?_ (homed_perm hnd' (fun e he => hself e (List.mem_append_right _ he)) hi').symm
    have hx : L'[i].unknown.name = L[i].unknown.name := by rw [hui]
    rw [hx, ← hlater]
    exact (hP _ (List.mem_map_of_mem (List.getElem_mem hi))).filter _
  · refine mergeSort_inj_on_perm (fun a ha b hb => hK a (List.mem_filter.1 ha).1 b (List.mem_filter.1 hb).1) ?_
    rw [show (fun c => hostOf L c == i) = (fun c => hostOf L' c == i) from funext fun c => by rw [hostOf_names hn]]
    exact hE.filter _


/-! ## What a condition names is the same spread and sorted -/

mutual
  theorem freeInMatches_inner {inner inner' : List Name} (h : ∀ y, y ∈ inner ↔ y ∈ inner') :
      ∀ ms : List Match, freeInMatches inner ms = freeInMatches inner' ms
    | [] => by simp [freeInMatches]
    | .mk _ cs :: rest => by
      simp only [freeInMatches, freeInConditions_inner h cs, freeInMatches_inner h rest]
  theorem freeInConditions_inner {inner inner' : List Name} (h : ∀ y, y ∈ inner ↔ y ∈ inner') :
      ∀ cs : List Condition, freeInConditions inner cs = freeInConditions inner' cs
    | [] => by simp [freeInConditions]
    | .path pc :: cs => by
      have : inner.contains pc.labelRight = inner'.contains pc.labelRight := by
        rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact h _
      simp only [freeInConditions, this, freeInConditions_inner h cs]
    | .existential _ ns :: cs => by
      simp only [freeInConditions, freeInConditions_inner h cs,
        freeInMatches_inner (inner := inner ++ ns.map (·.unknown.name)) (inner' := inner' ++ ns.map (·.unknown.name))
          (fun y => by simp only [List.mem_append, h y]) ns]
end

theorem freeInMatches_perm {inner : List Name} {ms ms' : List Match} (h : ms.Perm ms') (x : Name) :
    x ∈ freeInMatches inner ms ↔ x ∈ freeInMatches inner ms' := by
  simp only [mem_freeInMatches]; exact ⟨fun ⟨m, hm, hx⟩ => ⟨m, h.subset hm, hx⟩, fun ⟨m, hm, hx⟩ => ⟨m, h.symm.subset hm, hx⟩⟩

theorem freeInConditions_perm {inner : List Name} {cs cs' : List Condition} (h : cs.Perm cs') (x : Name) :
    x ∈ freeInConditions inner cs ↔ x ∈ freeInConditions inner cs' := by
  simp only [mem_freeInConditions]
  constructor <;> rintro (⟨pc, hc, h1⟩ | ⟨e, ns, hc, h1⟩)
  · exact .inl ⟨pc, h.subset hc, h1⟩
  · exact .inr ⟨e, ns, h.subset hc, h1⟩
  · exact .inl ⟨pc, h.symm.subset hc, h1⟩
  · exact .inr ⟨e, ns, h.symm.subset hc, h1⟩


theorem sortMatches_perm_self (l : List Match) : (sortMatches l).Perm l := List.mergeSort_perm _ _
theorem sortConditions_perm_self (l : List Condition) : (sortConditions l).Perm l := List.mergeSort_perm _ _

theorem unknowns_normalizeEach : ∀ ms : List Match, (normalizeEach ms).map (·.unknown) = ms.map (·.unknown)
  | [] => by simp [normalizeEach]
  | .mk _ _ :: rest => by simp [normalizeEach, unknowns_normalizeEach rest]

theorem names_view (ms : List Match) :
    ∀ y, y ∈ (sortMatches (normalizeEach ms)).map (·.unknown.name) ↔ y ∈ ms.map (·.unknown.name) := fun y => by
  have h := congrArg (List.map (·.name)) (unknowns_normalizeEach ms)
  simp only [List.map_map, Function.comp_def] at h
  rw [((sortMatches_perm_self _).map _).mem_iff, h]

mutual
  theorem freeIn_normalizeEach : ∀ (inner : List Name) (ms : List Match) (x : Name),
      x ∈ freeInMatches inner (normalizeEach ms) ↔ x ∈ freeInMatches inner ms
    | _, [], _ => by simp [normalizeEach]
    | inner, .mk u cs :: rest, x => by
      simp only [normalizeEach, freeInMatches, List.mem_append]
      rw [freeInConditions_perm (sortConditions_perm_self _) x, freeIn_normalizeConditions inner cs x,
        freeIn_normalizeEach inner rest x]
  theorem freeIn_normalizeConditions : ∀ (inner : List Name) (cs : List Condition) (x : Name),
      x ∈ freeInConditions inner (normalizeConditions cs) ↔ x ∈ freeInConditions inner cs
    | _, [], _ => by simp [normalizeConditions]
    | inner, .path pc :: cs, x => by
      simp only [normalizeConditions, freeInConditions, List.mem_append, freeIn_normalizeConditions inner cs x]
    | inner, .existential e ns :: cs, x => by
      simp only [normalizeConditions, freeInConditions, List.mem_append, freeIn_normalizeConditions inner cs x]
      rw [freeInMatches_inner (inner' := inner ++ ns.map (·.unknown.name)) (fun y => by
          simp only [List.mem_append, names_view ns y]),
        freeInMatches_perm (sortMatches_perm_self _) x, freeIn_normalizeEach _ ns x]
end


theorem mem_existentials {L : List Match} {c : Condition} : c ∈ existentials L ↔ ∃ m ∈ L, c ∈ m.conditions ∧ c.isPath = false := by
  simp [existentials]

theorem mem_spreadStep {L : List Match} {m' : Match} :
    m' ∈ spreadStep L ↔ ∃ m ∈ L, m' = .mk m.unknown (m.conditions.filter (·.isPath) ++
      ((unitEdges L).filter fun (_, pc) => pc.labelRight == m.unknown.name).map (fun (a, pc) => .path ⟨pc.rolesRight, a, pc.rolesLeft⟩) ++
      (existentials L).filter fun c => c.freeLabels.contains m.unknown.name || !(L.map (·.unknown.name)).any c.freeLabels.contains) := by
  simp only [spreadStep, List.mem_map]
  exact ⟨fun ⟨m, hm, e⟩ => ⟨m, hm, e.symm⟩, fun ⟨m, hm, e⟩ => ⟨m, hm, e.symm⟩⟩

/-- **The spread names what the level names**: a path condition it adds
ends at a match of the level, and each existential condition is kept, on
some match. -/
theorem freeIn_spreadStep {inner : List Name} {L : List Match} (hL : ∀ m ∈ L, m.unknown.name ∈ inner) (x : Name) :
    x ∈ freeInMatches inner (spreadStep L) ↔ x ∈ freeInMatches inner L := by
  rw [mem_freeInMatches, mem_freeInMatches]
  simp only [mem_freeInConditions]
  constructor
  · rintro ⟨m', hm', h⟩
    obtain ⟨m, hm, rfl⟩ := mem_spreadStep.1 hm'
    simp only [Match.conditions, List.mem_append, List.mem_filter, List.mem_map] at h
    rcases h with ⟨pc, hpc, rfl, hx⟩ | ⟨e, ns, hc, hx⟩
    · rcases hpc with (⟨hc, -⟩ | ⟨⟨a, q⟩, ⟨he, -⟩, hq⟩) | ⟨hc, -⟩
      · exact ⟨m, hm, .inl ⟨pc, hc, rfl, hx⟩⟩
      · obtain ⟨m0, hm0, rfl, -⟩ := mem_unitEdges.1 he
        cases hq
        exact absurd (hL m0 hm0) hx
      · obtain ⟨_, -, -, hp⟩ := mem_existentials.1 hc
        cases hp
    · rcases hc with (⟨hc, hp⟩ | ⟨_, -, hq⟩) | ⟨hc, -⟩
      · simp [Condition.isPath] at hp
      · cases hq
      · obtain ⟨m0, hm0, hc0, -⟩ := mem_existentials.1 hc
        exact ⟨m0, hm0, .inr ⟨e, ns, hc0, hx⟩⟩
  · rintro ⟨m, hm, h⟩
    rcases h with ⟨pc, hc, rfl, hx⟩ | ⟨e, ns, hc, hx⟩
    · refine ⟨_, mem_spreadStep.2 ⟨m, hm, rfl⟩, .inl ⟨pc, ?_, rfl, hx⟩⟩
      simp only [Match.conditions, List.mem_append, List.mem_filter]
      exact .inl (.inl ⟨hc, rfl⟩)
    · have hex : Condition.existential e ns ∈ existentials L := mem_existentials.2 ⟨m, hm, hc, rfl⟩
      by_cases hy : ∃ y ∈ L, (Condition.existential e ns).freeLabels.contains y.unknown.name = true
      · obtain ⟨y, hy, hn⟩ := hy
        refine ⟨_, mem_spreadStep.2 ⟨y, hy, rfl⟩, .inr ⟨e, ns, ?_, hx⟩⟩
        simp only [Match.conditions, List.mem_append, List.mem_filter]
        exact .inr ⟨hex, by rw [hn, Bool.true_or]⟩
      · refine ⟨_, mem_spreadStep.2 ⟨m, hm, rfl⟩, .inr ⟨e, ns, ?_, hx⟩⟩
        simp only [Match.conditions, List.mem_append, List.mem_filter]
        refine .inr ⟨hex, ?_⟩
        simp only [List.any_map, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false]
        exact .inr fun y hyL h => hy ⟨y, hyL, h⟩

/-- An existential condition spread at every depth. -/
def spreadCond : Condition → Condition
  | .path pc => .path pc
  | .existential e ns => .existential e (spreadStep (spreadIn ns))

theorem spreadConds_eq : ∀ cs : List Condition, spreadConds cs = cs.map spreadCond
  | [] => by simp [spreadConds]
  | .path _ :: cs => by simp [spreadConds, spreadCond, spreadConds_eq cs]
  | .existential .. :: cs => by simp [spreadConds, spreadCond, spreadConds_eq cs]

theorem spreadIn_eq : ∀ ms : List Match, spreadIn ms = ms.map fun m => .mk m.unknown (m.conditions.map spreadCond)
  | [] => by simp [spreadIn]
  | .mk _ cs :: rest => by simp [spreadIn, spreadConds_eq, spreadIn_eq rest, Match.unknown, Match.conditions]

theorem unknowns_spreadStep (L : List Match) : (spreadStep L).map (·.unknown) = L.map (·.unknown) := by
  simp [spreadStep, Function.comp_def, Match.unknown]

theorem unknowns_spreadIn (ms : List Match) : (spreadIn ms).map (·.unknown) = ms.map (·.unknown) := by
  simp [spreadIn_eq, Function.comp_def, Match.unknown]

theorem names_spread (ms : List Match) :
    (spreadStep (spreadIn ms)).map (·.unknown.name) = ms.map (·.unknown.name) := by
  have h := congrArg (List.map (·.name)) ((unknowns_spreadStep _).trans (unknowns_spreadIn ms))
  simpa only [List.map_map, Function.comp_def] using h

mutual
  theorem freeIn_spreadIn : ∀ (inner : List Name) (ms : List Match) (x : Name),
      x ∈ freeInMatches inner (spreadIn ms) ↔ x ∈ freeInMatches inner ms
    | _, [], _ => by simp [spreadIn]
    | inner, .mk u cs :: rest, x => by
      simp only [spreadIn, freeInMatches, List.mem_append, freeIn_spreadConds inner cs x, freeIn_spreadIn inner rest x]
  theorem freeIn_spreadConds : ∀ (inner : List Name) (cs : List Condition) (x : Name),
      x ∈ freeInConditions inner (spreadConds cs) ↔ x ∈ freeInConditions inner cs
    | _, [], _ => by simp [spreadConds]
    | inner, .path pc :: cs, x => by
      simp only [spreadConds, freeInConditions, List.mem_append, freeIn_spreadConds inner cs x]
    | inner, .existential e ns :: cs, x => by
      simp only [spreadConds, freeInConditions, List.mem_append, freeIn_spreadConds inner cs x, names_spread]
      have hn : (spreadIn ns).map (·.unknown.name) = ns.map (·.unknown.name) := by
        have := congrArg (List.map (·.name)) (unknowns_spreadIn ns)
        simpa only [List.map_map, Function.comp_def] using this
      rw [freeIn_spreadStep (fun m hm => List.mem_append_right _ (hn ▸ List.mem_map_of_mem hm)), freeIn_spreadIn _ ns x]
end


/-! ## A level's conditions, mapped -/

/-- The matches, each with its conditions mapped by `g`. -/
abbrev mapConds (g : Condition → Condition) (ms : List Match) : List Match :=
  ms.map fun m => .mk m.unknown (m.conditions.map g)

/-- A map of conditions that keeps each path condition and each existential
condition existential. -/
def KeepsPaths (g : Condition → Condition) : Prop :=
  (∀ pc, g (.path pc) = .path pc) ∧ ∀ e ns, (g (.existential e ns)).isPath = false

theorem KeepsPaths.isPath {g : Condition → Condition} (hg : KeepsPaths g) : ∀ c, (g c).isPath = c.isPath
  | .path pc => by rw [hg.1]
  | .existential e ns => hg.2 e ns

/-- The path conditions among the conditions. -/
def pathsOf (cs : List Condition) : List PathCondition :=
  cs.filterMap fun | .path pc => some pc | .existential .. => none

theorem pathsOf_map {g : Condition → Condition} (hg : KeepsPaths g) (cs : List Condition) :
    pathsOf (cs.map g) = pathsOf cs := by
  simp only [pathsOf, List.filterMap_map]
  congr 1; funext c
  cases c with
  | path pc => simp [hg.1]
  | existential e ns =>
    have := hg.2 e ns
    simp only [Function.comp]
    revert this; cases g (.existential e ns) <;> simp [Condition.isPath]

theorem unitEdges_eq (ms : List Match) :
    unitEdges ms = ms.flatMap fun m => (pathsOf m.conditions).map (m.unknown.name, ·) := by
  simp only [unitEdges, pathsOf]
  refine flatMap_congr_mem fun m _ => ?_
  induction m.conditions with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [ih]

theorem unitEdges_mapConds {g : Condition → Condition} (hg : KeepsPaths g) (ms : List Match) :
    unitEdges (mapConds g ms) = unitEdges ms := by
  rw [unitEdges_eq, unitEdges_eq, List.flatMap_map]
  exact flatMap_congr_mem fun m _ => by simp only [Match.conditions, Match.unknown, pathsOf_map hg]

theorem existentials_mapConds {g : Condition → Condition} (hg : KeepsPaths g) (ms : List Match) :
    existentials (mapConds g ms) = (existentials ms).map g := by
  simp only [existentials, List.flatMap_map, List.map_flatMap]
  exact flatMap_congr_mem fun m _ => by
    simp only [Match.conditions, List.filter_map]
    congr 1; exact List.filter_congr fun c _ => by simp [hg.isPath]

theorem names_mapConds (g : Condition → Condition) (ms : List Match) :
    (mapConds g ms).map (·.unknown.name) = names ms := by
  simp [names, Function.comp_def]

theorem unknowns_mapConds (g : Condition → Condition) (ms : List Match) :
    (mapConds g ms).map (·.unknown) = ms.map (·.unknown) := by
  simp [Function.comp_def]

/-! ## Sorting, spreading and the canonical order, as maps of conditions -/

/-- An existential condition's matches in normal form, sorted. -/
def normCond : Condition → Condition
  | .path pc => .path pc
  | .existential e ns => .existential e (sortMatches (normalizeEach ns))

theorem normalizeConditions_eq : ∀ cs : List Condition, normalizeConditions cs = cs.map normCond
  | [] => by simp [normalizeConditions]
  | .path _ :: cs => by simp [normalizeConditions, normCond, normalizeConditions_eq cs]
  | .existential .. :: cs => by simp [normalizeConditions, normCond, normalizeConditions_eq cs]

theorem normalizeEach_eq : ∀ ms : List Match,
    normalizeEach ms = ms.map fun m => .mk m.unknown (sortConditions (m.conditions.map normCond))
  | [] => by simp [normalizeEach]
  | .mk _ cs :: rest => by simp [normalizeEach, normalizeConditions_eq, normalizeEach_eq rest]

/-- An existential condition's level in canonical order. -/
def canonCond (rank : Name → Nat) (ctx : List Name) : Condition → Condition
  | .path pc => .path pc
  | .existential e ns => .existential e (canonLevel rank ctx ns)

theorem canonConds_eq (rank : Name → Nat) (ctx : List Name) :
    ∀ cs : List Condition, canonConds rank ctx cs = cs.map (canonCond rank ctx)
  | [] => by simp [canonConds]
  | .path _ :: cs => by simp [canonConds, canonCond, canonConds_eq rank ctx cs]
  | .existential .. :: cs => by simp [canonConds, canonCond, canonLevel, canonConds_eq rank ctx cs]

theorem canonIn_eq (rank : Name → Nat) (ctx : List Name) :
    ∀ ms : List Match, canonIn rank ctx ms = mapConds (canonCond rank ctx) ms
  | [] => by simp [canonIn]
  | .mk _ cs :: rest => by simp [canonIn, canonConds_eq, canonIn_eq rank ctx rest]

theorem keeps_normCond : KeepsPaths normCond := ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem keeps_spreadCond : KeepsPaths spreadCond := ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem keeps_canonCond (rank : Name → Nat) (ctx : List Name) : KeepsPaths (canonCond rank ctx) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-! ## What every writing of a level shares -/

/-- **What every writing of a level shares**: its matches spread at every
depth (`spreadStep`) and sorted, as `Specification.WritingOf` reads them. -/
def levelView (ms : List Match) : List Match := sortMatches (normalizeEach (spreadStep (spreadIn ms)))

/-- A condition spread and sorted at every depth: an existential condition
becomes its level's `levelView`. -/
abbrev viewCond (c : Condition) : Condition := normCond (spreadCond c)

/-- A match of a level spread (`spreadStep`). -/
abbrev stepAt (L : List Match) (m : Match) : Match :=
  .mk m.unknown (m.conditions.filter (·.isPath) ++
    ((unitEdges L).filter fun (_, pc) => pc.labelRight == m.unknown.name).map (fun (a, pc) => .path ⟨pc.rolesRight, a, pc.rolesLeft⟩) ++
    (existentials L).filter fun c => c.freeLabels.contains m.unknown.name || !(L.map (·.unknown.name)).any c.freeLabels.contains)

/-- A level's match, spread and sorted: its conditions, before sorting. -/
abbrev viewConds (ms : List Match) (m : Match) : List Condition :=
  (stepAt (mapConds spreadCond ms) (.mk m.unknown (m.conditions.map spreadCond))).conditions.map normCond

theorem normalizeEach_spread (ms : List Match) :
    normalizeEach (spreadStep (spreadIn ms)) = ms.map fun m => .mk m.unknown (sortConditions (viewConds ms m)) := by
  rw [normalizeEach_eq, spreadStep, spreadIn_eq, List.map_map, List.map_map]
  rfl

theorem view_perm {ms ms' : List Match} (hv : levelView ms = levelView ms') :
    (normalizeEach (spreadStep (spreadIn ms))).Perm (normalizeEach (spreadStep (spreadIn ms'))) := by
  refine (sortMatches_perm_self _).symm.trans ?_
  unfold levelView at hv; rw [hv]; exact sortMatches_perm_self _

theorem view_unknowns {ms ms' : List Match} (hv : levelView ms = levelView ms') :
    (ms.map (·.unknown)).Perm (ms'.map (·.unknown)) := by
  have h := (view_perm hv).map (·.unknown)
  rw [normalizeEach_spread, normalizeEach_spread, List.map_map, List.map_map] at h
  exact h

/-- **The match of a label is spread and sorted alike** in two levels of one view. -/
theorem view_match {ms ms' : List Match} (hv : levelView ms = levelView ms') (hnd' : (names ms').Nodup)
    {m m' : Match} (hm : m ∈ ms) (hm' : m' ∈ ms') (hx : m.unknown.name = m'.unknown.name) :
    (viewConds ms m).Perm (viewConds ms' m') := by
  have h := view_perm hv
  rw [normalizeEach_spread, normalizeEach_spread] at h
  have hnd : ((ms'.map fun m => Match.mk m.unknown (sortConditions (viewConds ms' m))).map (·.unknown.name)).Nodup := by
    simpa [names, Function.comp_def] using hnd'
  have e := eq_of_nodup_map hnd (h.subset (List.mem_map_of_mem hm)) (List.mem_map_of_mem hm') hx
  simp only [Match.mk.injEq] at e
  exact (sortConditions_perm_self _).symm.trans (by rw [e.2]; exact sortConditions_perm_self _)


/-! ## What a level's view says of it -/

theorem contains_iff {l : List Name} {l' : List Name} (h : ∀ y, y ∈ l ↔ y ∈ l') (y : Name) :
    l.contains y = l'.contains y := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact h y

/-- A condition names the same labels sorted (`normCond`). -/
theorem freeLabels_normCond : ∀ (c : Condition) (y : Name), y ∈ (normCond c).freeLabels ↔ y ∈ c.freeLabels
  | .path _, _ => .rfl
  | .existential _ ns, y => by
    simp only [normCond, Condition.freeLabels]
    rw [freeInMatches_inner (inner' := ns.map (·.unknown.name)) (names_view ns),
      freeInMatches_perm (sortMatches_perm_self _) y, freeIn_normalizeEach]

/-- A condition names the same labels spread (`spreadCond`). -/
theorem freeLabels_spreadCond : ∀ (c : Condition) (y : Name), y ∈ (spreadCond c).freeLabels ↔ y ∈ c.freeLabels
  | .path _, _ => .rfl
  | .existential _ ns, y => by
    have hn : (spreadIn ns).map (·.unknown.name) = ns.map (·.unknown.name) := by
      have := congrArg (List.map (·.name)) (unknowns_spreadIn ns)
      simpa only [List.map_map, Function.comp_def] using this
    simp only [spreadCond, Condition.freeLabels, names_spread]
    rw [freeIn_spreadStep (fun m hm => by rw [← hn]; exact List.mem_map_of_mem hm), freeIn_spreadIn]

theorem contains_viewCond (c : Condition) (y : Name) :
    (viewCond c).freeLabels.contains y = c.freeLabels.contains y :=
  contains_iff (fun y => (freeLabels_normCond _ y).trans (freeLabels_spreadCond c y)) y

theorem contains_spreadCond (c : Condition) :
    (spreadCond c).freeLabels.contains = (viewCond c).freeLabels.contains := funext fun y => by
  rw [contains_viewCond]; exact contains_iff (freeLabels_spreadCond c) y

/-- Two lists of conditions alike under `viewCond` name each label as often. -/
theorem naming_view {C C' : List Condition} (h : (C.map viewCond).Perm (C'.map viewCond)) (e : Bool) (x : Name) :
    naming C e x = naming C' e x := by
  have hp : ∀ C : List Condition, naming C e x = naming (C.map viewCond) e x := fun C => by
    unfold naming; rw [List.countP_map]
    refine List.countP_congr fun c _ => ?_
    cases c with
    | path => exact .rfl
    | existential e' ns =>
      show (e' == e && (Condition.existential e' ns).freeLabels.contains x) = true ↔
        (e' == e && (viewCond (.existential e' ns)).freeLabels.contains x) = true
      rw [contains_viewCond]
  rw [hp C, hp C']; exact h.countP_eq _

theorem pathsOf_map_path {α : Type} (k : α → PathCondition) (l : List α) :
    pathsOf (l.map fun a => .path (k a)) = l.map k := by
  induction l <;> simp_all [pathsOf]

theorem pathsOf_append (a b : List Condition) : pathsOf (a ++ b) = pathsOf a ++ pathsOf b := List.filterMap_append

theorem pathsOf_filter (cs : List Condition) : pathsOf (cs.filter (·.isPath)) = pathsOf cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp_all [pathsOf, Condition.isPath]

theorem pathsOf_nil_of {cs : List Condition} (h : ∀ c ∈ cs, c.isPath = false) : pathsOf cs = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | path => simp [Condition.isPath] at h
    | existential => simp [pathsOf] at ih ⊢; exact ih fun c hc => h c (.tail _ hc)

/-- What a level writes on a match is what it writes from it. -/
theorem own_paths : ∀ {ms : List Match}, (names ms).Nodup → ∀ {m : Match}, m ∈ ms →
    ((unitEdges ms).filter (·.1 == m.unknown.name)).map (·.2) = pathsOf m.conditions
  | [], _, _, h => absurd h List.not_mem_nil
  | m0 :: rest, hnd, m, hm => by
    rw [names, List.map_cons, List.nodup_cons] at hnd
    rw [unitEdges_eq, List.flatMap_cons, ← unitEdges_eq, List.filter_append, List.map_append]
    rcases List.mem_cons.1 hm with rfl | hm
    · have h2 : (unitEdges rest).filter (·.1 == m.unknown.name) = [] := List.filter_eq_nil_iff.2 fun ⟨a, pc⟩ he => by
        obtain ⟨m1, hm1, rfl, -⟩ := mem_unitEdges.1 he
        simp only [beq_iff_eq]; intro e; exact hnd.1 (e ▸ List.mem_map_of_mem hm1)
      rw [h2, List.filter_eq_self.2 (by simp)]; simp [Function.comp_def]
    · have hne : m0.unknown.name ≠ m.unknown.name := fun e => hnd.1 (e ▸ List.mem_map_of_mem hm)
      rw [List.filter_eq_nil_iff.2 (by simp [hne]), own_paths hnd.2 hm]; simp

theorem existentials_isPath {L : List Match} : ∀ c ∈ existentials L, c.isPath = false := fun _ h => by
  obtain ⟨_, -, -, h⟩ := mem_existentials.1 h; exact h

/-- **A level's path conditions at a label**, from its side, are its view's. -/
theorem pathsAt_view {ms : List Match} (hnd : (names ms).Nodup) {m : Match} (hm : m ∈ ms) :
    pathsAt (unitEdges ms) m.unknown.name = pathsOf (viewConds ms m) := by
  rw [viewConds, pathsOf_map keeps_normCond]
  simp only [Match.conditions_mk, Match.unknown_mk]
  rw [pathsOf_append, pathsOf_append, pathsOf_filter,
    pathsOf_map keeps_spreadCond, pathsOf_nil_of fun c hc => existentials_isPath c (List.mem_filter.1 hc).1,
    List.append_nil, unitEdges_mapConds keeps_spreadCond, pathsAt, own_paths hnd hm, pathsOf_map_path]
  rfl

theorem names_perm_view {ms ms' : List Match} (hv : levelView ms = levelView ms') : (names ms).Perm (names ms') := by
  simpa [names, List.map_map, Function.comp_def] using (view_unknowns hv).map (·.name)

/-- **Two levels of one view have alike path conditions at each label.** -/
theorem view_paths {ms ms' : List Match} (hv : levelView ms = levelView ms') (hnd : (names ms).Nodup)
    (hnd' : (names ms').Nodup) : ∀ x ∈ names ms, (pathsAt (unitEdges ms) x).Perm (pathsAt (unitEdges ms') x) := by
  intro x hx
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
  obtain ⟨m', hm', e⟩ := List.mem_map.1 ((names_perm_view hv).subset hx)
  rw [pathsAt_view hnd hm, ← e, pathsAt_view hnd' hm']
  exact (view_match hv hnd' hm hm' e.symm).filterMap _

/-- The existential conditions spread on a match (`spreadStep`): those that
name it or name no match of the level. -/
abbrev spreadsTo (U : List Name) (x : Name) (b : Condition) : Bool :=
  b.freeLabels.contains x || !U.any b.freeLabels.contains

theorem existentials_view (ms : List Match) (m : Match) :
    (viewConds ms m).filter (!·.isPath) =
      ((existentials ms).filter fun c => spreadsTo (names ms) m.unknown.name (viewCond c)).map viewCond := by
  rw [viewConds, List.filter_map]
  have hk : ((fun c : Condition => !c.isPath) ∘ normCond) = fun c => !c.isPath := funext fun c => by
    simp [keeps_normCond.isPath]
  simp only [Match.conditions_mk, Match.unknown_mk]
  rw [hk, List.filter_append, List.filter_append, List.filter_eq_nil_iff.2 (fun c hc => by simp [(List.mem_filter.1 hc).2]),
    List.filter_eq_nil_iff.2 (fun c hc => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; simp [Condition.isPath]),
    List.filter_eq_self.2 (fun c hc => by simp [existentials_isPath c (List.mem_filter.1 hc).1]),
    List.nil_append, List.nil_append, existentials_mapConds keeps_spreadCond, List.filter_map, List.map_map, List.map_map]
  congr 1
  refine List.filter_congr fun c _ => ?_
  simp only [Function.comp, spreadsTo, contains_spreadCond, congrFun (contains_spreadCond c), names]
  rfl


/-- **Two levels of one view have alike existential conditions**, spread and
sorted: each is spread on the matches it names, so each match's view counts
them. -/
theorem view_existentials {ms ms' : List Match} (hv : levelView ms = levelView ms') (hnd' : (names ms').Nodup) :
    ((existentials ms).map viewCond).Perm ((existentials ms').map viewCond) := by
  have hU := names_perm_view hv
  have hR : spreadsTo (names ms') = spreadsTo (names ms) := funext fun x => funext fun b => by
    simp only [spreadsTo, hU.any_eq]
  refine perm_map_of_filters (R := spreadsTo (names ms)) (I := names ms) (fun c hc => ?_) fun x hx => ?_
  · obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∈ names ms := by
      rcases List.mem_append.1 hc with h | h
      · obtain ⟨m, hm, -⟩ := mem_existentials.1 h
        exact ⟨_, List.mem_map_of_mem hm⟩
      · obtain ⟨m, hm, -⟩ := mem_existentials.1 h
        exact ⟨_, hU.symm.subset (List.mem_map_of_mem hm)⟩
    by_cases h : (names ms).any (viewCond c).freeLabels.contains
    · obtain ⟨x, hx, hcx⟩ := List.any_eq_true.1 h
      exact ⟨x, hx, by simp only [spreadsTo, hcx, Bool.true_or]⟩
    · exact ⟨x0, hx0, by simp [spreadsTo, h]⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    obtain ⟨m', hm', e⟩ := List.mem_map.1 (hU.subset hx)
    have h2 := existentials_view ms' m'
    rw [e, hR] at h2
    rw [← existentials_view, ← h2]
    exact (view_match hv hnd' hm hm' e.symm).filter _

/-! ## Scope -/

/-- A level in scope joins each match only to its context and to another match. -/
theorem unitEdges_scoped : ∀ {A : List Name} {ms : List Match}, ScopedMatches A ms → (names ms).Nodup →
    (∀ x ∈ names ms, x ∉ A) → ∀ e ∈ unitEdges ms, e.2.labelRight ∈ A ++ names ms ∧ e.2.labelRight ≠ e.1
  | _, [], _, _, _, e, he => by simp [unitEdges] at he
  | A, .mk u cs :: rest, hs, hnd, hA, ⟨a, pc⟩, he => by
    obtain ⟨h1, h2⟩ : ScopedConditions (u.name :: A) A cs ∧ ScopedMatches (u.name :: A) rest := hs
    simp only [names, List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hnd hA
    obtain ⟨m, hm, rfl, hc⟩ := mem_unitEdges.1 he
    rcases List.mem_cons.1 hm with rfl | hm
    · have h : pc.labelRight ∈ A := scopedConditions_mem h1 hc
      refine ⟨List.mem_append_left _ h, fun e => hA.1 ?_⟩
      simp only [Match.unknown_mk] at e ⊢; rw [← e]; exact h
    · have ih := unitEdges_scoped h2 hnd.2 (fun x hx h => by
          rcases List.mem_cons.1 h with rfl | h
          · exact hnd.1 hx
          · exact hA.2 x hx h) (m.unknown.name, pc) (mem_unitEdges.2 ⟨m, hm, rfl, hc⟩)
      refine ⟨?_, ih.2⟩
      simp only [names, List.map_cons, List.mem_append, List.mem_cons] at ih ⊢
      rcases ih.1 with (h | h) | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

/-- An existential condition of a level in scope is in scope of the level's
context and matches. -/
theorem existentials_scoped : ∀ {A : List Name} {ms : List Match}, ScopedMatches A ms →
    ∀ {e : Bool} {ns : List Match}, Condition.existential e ns ∈ existentials ms → ScopedMatches (A ++ names ms) ns
  | _, [], _, _, _, h => by simp [existentials] at h
  | A, .mk u cs :: rest, hs, e, ns, h => by
    obtain ⟨h1, h2⟩ : ScopedConditions (u.name :: A) A cs ∧ ScopedMatches (u.name :: A) rest := hs
    obtain ⟨m, hm, hc, -⟩ := mem_existentials.1 h
    rcases List.mem_cons.1 hm with rfl | hm
    · refine scopedMatches_mono ns _ _ (fun x hx => ?_) (scopedConditions_mem h1 hc)
      simp only [names, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with h | h
      · exact .inr (.inl h)
      · exact .inl h
    · refine scopedMatches_mono ns _ _ (fun x hx => ?_) (existentials_scoped h2 (mem_existentials.2 ⟨m, hm, hc, rfl⟩))
      simp only [names, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with (h | h) | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

/-! ## Labels declared once -/

theorem nodup_flatMap_of_mem {α β : Type} {f : α → List β} : ∀ {l : List α}, (l.flatMap f).Nodup →
    ∀ {a : α}, a ∈ l → (f a).Nodup
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, h, _, ha => by
    rw [List.flatMap_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact (List.nodup_append.1 h).1
    · exact nodup_flatMap_of_mem (List.nodup_append.1 h).2.1 ha

theorem flatMap_apart {α β : Type} {f : α → List β} : ∀ {l : List α}, (l.flatMap f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → ∀ y ∈ f a, y ∉ f b
  | [], _, _, _, h, _, _, _, _, _ => absurd h List.not_mem_nil
  | _ :: _, h, a, b, ha, hb, hne, y, hya, hyb => by
    rw [List.flatMap_cons] at h
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact hne rfl
    · exact h3 y hya y (List.mem_flatMap.2 ⟨b, hb', hyb⟩) rfl
    · exact h3 y hyb y (List.mem_flatMap.2 ⟨a, ha', hya⟩) rfl
    · exact flatMap_apart h2 ha' hb' hne y hya hyb

theorem declared_existential {e : Bool} {ns : List Match} :
    declaredConditions [.existential e ns] = declaredMatches ns := by
  simp [declaredConditions]

/-- What the existential conditions of a level declare, each declared once. -/
theorem declared_existentials_nodup {ms : List Match} (hd : (declaredMatches ms).Nodup) :
    ((existentials ms).flatMap fun c => declaredConditions [c]).Nodup :=
  (List.nodup_append.1 ((declaredMatches_perm' ms).nodup_iff.1 hd)).2.1

theorem declared_of_existential {ms : List Match} {c : Condition} (hc : c ∈ existentials ms) {x : Name}
    (hx : x ∈ declaredConditions [c]) : x ∈ declaredMatches ms :=
  (declaredMatches_perm' ms).symm.subset (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, hx⟩))

/-! ## The levels `canonLevel` reads alike -/

/-- **A level as the canonical order reads it**: in scope of its context
(`ctx`), declaring each label once and none of the context, its labels told
apart by `rank`. Every level of a specification that is well formed and
declares each label once is, at every depth, with the givens as context and
`rank` the labelling. -/
def LevelOk (rank : Name → Nat) (ctx : List Name) (ms : List Match) : Prop :=
  ScopedMatches ctx ms ∧ (declaredMatches ms).Nodup ∧ (∀ x ∈ declaredMatches ms, x ∉ ctx) ∧
    ∀ x ∈ declaredMatches ms, ∀ y ∈ declaredMatches ms, rank x = rank y → x = y

/-- The level of an existential condition of a level as `canonLevel` reads
it is, in its context. -/
theorem LevelOk.inner {rank : Name → Nat} {ctx : List Name} {ms : List Match} (h : LevelOk rank ctx ms)
    {e : Bool} {ns : List Match} (hc : Condition.existential e ns ∈ existentials ms) :
    LevelOk rank (ctx ++ orderedNames rank ctx ms) ns := by
  obtain ⟨hs, hd, hctx, hr⟩ := h
  have hsub : ∀ x ∈ declaredMatches ns, x ∈ declaredMatches ms := fun x hx =>
    declared_of_existential hc (declared_existential ▸ hx)
  obtain ⟨m, hm, hcm, -⟩ := mem_existentials.1 hc
  refine ⟨scopedMatches_mono ns _ _ (fun x hx => ?_) (existentials_scoped hs hc),
    declared_existential ▸ nodup_flatMap_of_mem (declared_existentials_nodup hd) hc,
    fun x hx => inner_ctx hd hctx m hm x ?_, fun x hx y hy => hr x (hsub x hx) y (hsub y hy)⟩
  · rcases List.mem_append.1 hx with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ ((orderedNames_perm rank ctx ms).mem_iff.2 h)
  · rw [declaredConditions_eq_flatMap]
    exact List.mem_flatMap.2 ⟨_, hcm, declared_existential ▸ hx⟩

theorem sizeOf_existential {ms : List Match} {e : Bool} {ns : List Match}
    (h : Condition.existential e ns ∈ existentials ms) : sizeOf ns < sizeOf ms := by
  obtain ⟨m, hm, hc, -⟩ := mem_existentials.1 h
  have h1 := List.sizeOf_lt_of_mem hm
  have h2 := List.sizeOf_lt_of_mem hc
  cases m with
  | mk u cs =>
    simp only [Match.conditions_mk] at h2
    simp only [Match.mk.sizeOf_spec, Condition.existential.sizeOf_spec] at h1 h2
    omega

/-- **The sort key of a level's existential conditions, in canonical order,
tells them apart**: two of them of one key are one, since the first match of
each is a label only it declares. -/
theorem condSortKey_inj {rank : Name → Nat} {ctx C : List Name} {ms : List Match} (hd : (declaredMatches ms).Nodup)
    (hr : ∀ x ∈ declaredMatches ms, ∀ y ∈ declaredMatches ms, rank x = rank y → x = y) :
    ∀ a ∈ (existentials ms).map (canonCond rank C), ∀ b ∈ (existentials ms).map (canonCond rank C),
      condSortKey rank ctx a = condSortKey rank ctx b → a = b := by
  have hhead : ∀ (e : Bool) (ns : List Match), Condition.existential e ns ∈ existentials ms → ∀ (k : Match) (ks : List Match),
      canonLevel rank C ns = k :: ks → k.unknown.name ∈ declaredConditions [.existential e ns] := fun e ns hc k ks hk => by
    have : k.unknown.name ∈ names (canonLevel rank C ns) := by rw [hk]; exact List.mem_cons_self ..
    rw [names_canonLevel] at this
    exact declared_existential ▸ (names_sublist _).subset ((orderedNames_perm rank C _).subset this)
  intro a ha b hb h
  obtain ⟨c1, hc1, rfl⟩ := List.mem_map.1 ha
  obtain ⟨c2, hc2, rfl⟩ := List.mem_map.1 hb
  cases c1 with
  | path => exact absurd (existentials_isPath _ hc1) (by simp [Condition.isPath])
  | existential e1 ns1 =>
  cases c2 with
  | path => exact absurd (existentials_isPath _ hc2) (by simp [Condition.isPath])
  | existential e2 ns2 =>
  simp only [canonCond, condSortKey] at h ⊢
  cases hK1 : canonLevel rank C ns1 with
  | nil =>
    cases hK2 : canonLevel rank C ns2 with
    | nil => rw [hK1, hK2] at h; cases e1 <;> cases e2 <;> simp_all
    | cons => rw [hK1, hK2] at h; simp [listKey] at h
  | cons k1 ks1 =>
    cases hK2 : canonLevel rank C ns2 with
    | nil => rw [hK1, hK2] at h; simp [listKey] at h
    | cons k2 ks2 =>
      rw [hK1, hK2] at h
      have hk := last_eq_of_append_eq h
      simp only [List.head?, Option.map_some, Option.getD_some] at hk
      have d1 := hhead _ _ hc1 _ _ hK1
      have d2 := hhead _ _ hc2 _ _ hK2
      have e := hr _ (declared_of_existential hc1 d1) _ (declared_of_existential hc2 d2) hk
      by_cases hc : Condition.existential e1 ns1 = .existential e2 ns2
      · obtain ⟨rfl, rfl⟩ := Condition.existential.inj hc
        rw [← hK1, ← hK2]
      · exact absurd (e ▸ d2) (flatMap_apart (declared_existentials_nodup hd) hc1 hc2 hc _ d1)

theorem eq_of_perm_names {U U' : List Label} (hp : U.Perm U') (hn : U.map (·.name) = U'.map (·.name))
    (hnd : (U.map (·.name)).Nodup) : U = U' :=
  List.ext_getElem hp.length_eq fun i h1 h2 => by
    refine eq_of_nodup_map (hn ▸ hnd) (hp.subset (List.getElem_mem h1)) (List.getElem_mem h2) ?_
    have := congrArg (·[i]?) hn; simpa [h1, h2] using this

theorem unitEdges_perm {L Q : List Match} (h : L.Perm Q) : (unitEdges L).Perm (unitEdges Q) := h.flatMap_right _
theorem existentials_perm {L Q : List Match} (h : L.Perm Q) : (existentials L).Perm (existentials Q) := h.flatMap_right _

theorem pathsAt_perm {es es' : List Edge} (h : es.Perm es') (x : Name) : (pathsAt es x).Perm (pathsAt es' x) :=
  ((h.filter _).map _).append ((h.filter _).map _)

theorem names_permuted (rank : Name → Nat) (ctx : List Name) (g : Condition → Condition) (ms : List Match) :
    names (permuteBy (levelOrder rank ctx ms) (mapConds g ms)) = orderedNames rank ctx ms := by
  rw [names, map_permuteBy, names_mapConds, orderedNames, map_permuteBy]; rfl

theorem canonLevel_congr_lt {rank : Name → Nat} : ∀ (n : Nat) {ctx : List Name} {ms ms' : List Match},
    sizeOf ms < n → LevelOk rank ctx ms → LevelOk rank ctx ms' → levelView ms = levelView ms' →
    canonLevel rank ctx ms = canonLevel rank ctx ms'
  | 0, _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, ctx, ms, ms', hn, hok, hok', hv => by
    have ⟨hs, hd, hc, hr⟩ := hok
    have ⟨hs', hd', hc', hr'⟩ := hok'
    have hnd : (names ms).Nodup := (names_sublist ms).nodup hd
    have hnd' : (names ms').Nodup := (names_sublist ms').nodup hd'
    have hsub : ∀ {ms : List Match}, ∀ x ∈ names ms, x ∈ declaredMatches ms := fun x hx => (names_sublist _).subset hx
    have hE := view_existentials hv hnd'
    have hO : orderedNames rank ctx ms = orderedNames rank ctx ms' :=
      orderedNames_congr (view_unknowns hv) hnd (fun m hm h => hc _ (hsub _ (List.mem_map_of_mem hm)) h)
        (view_paths hv hnd hnd') (naming_view hE) (by simpa using hE.length_eq)
        (fun x hx y hy => hr x (hsub x hx) y (hsub y hy))
    unfold canonLevel levelStep
    rw [← hO, canonIn_eq, canonIn_eq]
    have hin : ∀ {ms : List Match}, ∀ x ∈ names ms, x ∈ ctx ++ orderedNames rank ctx ms := fun x hx =>
      List.mem_append_right _ ((orderedNames_perm rank ctx _).mem_iff.2 hx)
    have hscope : ∀ {ms : List Match}, ScopedMatches ctx ms → (declaredMatches ms).Nodup → (∀ x ∈ declaredMatches ms, x ∉ ctx) →
        ∀ e ∈ unitEdges ms, e.2.labelRight ∈ ctx ++ orderedNames rank ctx ms ∧ e.2.labelRight ≠ e.1 :=
      fun hs hd hc e he => by
        have := unitEdges_scoped hs ((names_sublist _).nodup hd) (fun x hx => hc x (hsub x hx)) e he
        refine ⟨?_, this.2⟩
        rcases List.mem_append.1 this.1 with h | h
        · exact List.mem_append_left _ h
        · exact hin _ h
    have hsc := hscope hs hd hc
    have hsc' := hscope hs' hd' hc'
    rw [← hO] at hsc'
    generalize hC : ctx ++ orderedNames rank ctx ms = C at hsc hsc' ⊢
    have hL : ∀ {ms : List Match}, (permuteBy (levelOrder rank ctx ms) (mapConds (canonCond rank C) ms)).Perm
        (mapConds (canonCond rank C) ms) := permuteBy_perm (by simpa using levelOrder_perm rank ctx _)
    have hEL : ∀ {ms : List Match}, (existentials (permuteBy (levelOrder rank ctx ms) (mapConds (canonCond rank C) ms))).Perm
        ((existentials ms).map (canonCond rank C)) := by
      intro ms; rw [← existentials_mapConds (keeps_canonCond rank C)]; exact existentials_perm hL
    have hUE : ∀ {ms : List Match}, ∀ e ∈ unitEdges (permuteBy (levelOrder rank ctx ms) (mapConds (canonCond rank C) ms)),
        e ∈ unitEdges ms := fun e he => by
      rw [← unitEdges_mapConds (keeps_canonCond rank C)]; exact (unitEdges_perm hL).subset he
    have hon : ∀ x ∈ orderedNames rank ctx ms, x ∈ C := fun x hx => hC ▸ List.mem_append_right _ hx
    refine arrange_congr ?_ ?_ (fun e he => ?_) (fun e he => ?_) (fun m hm => ?_) (fun x hx => ?_) ?_ ?_
    · refine eq_of_perm_names ?_ ?_ ?_
      · have h1 := (hL (ms := ms)).map (·.unknown)
        have h2 := (hL (ms := ms')).map (·.unknown)
        rw [unknowns_mapConds] at h1 h2
        exact h1.trans ((view_unknowns hv).trans h2.symm)
      · rw [List.map_map, List.map_map]
        exact (names_permuted rank ctx _ ms).trans (hO.trans (names_permuted rank ctx _ ms').symm)
      · rw [List.map_map]
        exact (names_permuted rank ctx _ ms ▸ (orderedNames_perm rank ctx ms).nodup_iff.2 hnd :)
    · rw [names_permuted]; exact (orderedNames_perm rank ctx ms).nodup_iff.2 hnd
    · rcases List.mem_append.1 he with he | he
      · exact (hsc e (hUE e he)).2
      · exact (hsc' e (hUE e he)).2
    · rcases List.mem_append.1 he with he | he
      · exact (hsc e (hUE e he)).1
      · exact (hsc' e (hUE e he)).1
    · rw [← names_permuted rank ctx (canonCond rank C) ms] at hon
      exact hon _ (List.mem_map_of_mem hm)
    · rw [names_permuted] at hx
      refine (pathsAt_perm ?_ x).trans ((view_paths hv hnd hnd' x ((orderedNames_perm rank ctx ms).subset hx)).trans
        (pathsAt_perm ?_ x).symm)
      · rw [← unitEdges_mapConds (keeps_canonCond rank C) ms]; exact unitEdges_perm hL
      · rw [← unitEdges_mapConds (keeps_canonCond rank C) ms']; exact unitEdges_perm hL
    · refine hEL.trans ((perm_map_of_perm_map hE fun a ha b hb hab => ?_).trans hEL.symm)
      cases a with
      | path => exact absurd (existentials_isPath _ ha) (by simp [Condition.isPath])
      | existential e ns =>
      cases b with
      | path => exact absurd (existentials_isPath _ hb) (by simp [Condition.isPath])
      | existential e' ns' =>
      obtain ⟨rfl, hvn⟩ : e = e' ∧ levelView ns = levelView ns' := by
        simpa [viewCond, normCond, spreadCond, levelView] using hab
      have h1 := LevelOk.inner hok ha
      have h2 := LevelOk.inner hok' hb
      rw [← hO, hC] at h2
      rw [hC] at h1
      simp only [canonCond, canonLevel_congr_lt n (Nat.lt_of_lt_of_le (sizeOf_existential ha) (Nat.le_of_lt_succ hn)) h1 h2 hvn]
    · exact fun a ha b hb => condSortKey_inj hd hr a (hEL.subset ha) b (hEL.subset hb)

/-- **Two writings of a level have one canonical order** (jinaga-spec#156),
at every depth, conditions placed: two levels of one view (`levelView`: the
matches of each level in any order, each path condition on either end, each
existential condition on any match it names), as the canonical order reads
them (`LevelOk`), in one context, put in canonical order are one. -/
theorem canonLevel_congr {rank : Name → Nat} {ctx : List Name} {ms ms' : List Match}
    (hok : LevelOk rank ctx ms) (hok' : LevelOk rank ctx ms') (hv : levelView ms = levelView ms') :
    canonLevel rank ctx ms = canonLevel rank ctx ms' :=
  canonLevel_congr_lt _ (Nat.lt_succ_self _) hok hok' hv

end JinagaSpec
