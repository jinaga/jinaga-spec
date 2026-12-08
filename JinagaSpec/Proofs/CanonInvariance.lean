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

Not yet proved: that the order at every depth is alike (`canonLevel`), and that every writing of a
specification has feeds of the same keys.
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
each `R i`, are alike, and each of whose items some `R i` keeps, are alike
under `φ`. -/
theorem perm_map_of_filters {α β ι : Type} {φ : α → β} {R : ι → β → Bool} {C C' : List α}
    (hcover : ∀ c ∈ C ++ C', ∃ i, R i (φ c) = true)
    (h : ∀ i, ((C.filter fun c => R i (φ c)).map φ).Perm ((C'.filter fun c => R i (φ c)).map φ)) :
    (C.map φ).Perm (C'.map φ) := by
  classical
  rw [List.perm_iff_count]
  intro b
  by_cases hb : ∃ c ∈ C ++ C', φ c = b
  · obtain ⟨c, hc, rfl⟩ := hb
    obtain ⟨i, hi⟩ := hcover c hc
    have key : ∀ l : List α, (l.map φ).count (φ c) = ((l.filter fun c => R i (φ c)).map φ).count (φ c) := fun l => by
      simp only [List.count, List.countP_map, List.countP_filter]
      exact List.countP_congr fun a _ => by
        simp only [Function.comp, beq_iff_eq, Bool.and_eq_true]
        exact ⟨fun e => ⟨e, e ▸ hi⟩, fun ⟨e, _⟩ => e⟩
    rw [key C, key C']
    exact List.perm_iff_count.1 (h i) _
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
    (hJ : ∀ i j, J i j = JN (f i) (f j)) (hJ' : ∀ i j, J' i j = JN (f' i) (f' j))
    (hT : ∀ i, T i = TN (f i)) (hT' : ∀ i, T' i = TN (f' i))
    {placed placed' rest rest' : List Nat}
    (hK : ∀ i ∈ rest, K i = KN (f i)) (hK' : ∀ i ∈ rest', K' i = KN (f' i))
    (hinj : ∀ x ∈ rest.map f, ∀ y ∈ rest.map f, KN x = KN y → x = y)
    (hp : placed.map f = placed'.map f') (hr : (rest.map f).Perm (rest'.map f')) (hne : rest ≠ []) :
    f (pickNext J T K placed rest) = f' (pickNext J' T' K' placed' rest') := by
  have hne' : rest' ≠ [] := fun h => hne (by simpa [h] using hr.length_eq)
  have hany : ∀ u u', f u = f' u' → placed.any (J u) = placed'.any (J' u') := fun u u' e => by
    have : ∀ (P : List Nat) (g : Nat → Name) (J : Nat → Nat → Bool), (∀ i j, J i j = JN (g i) (g j)) →
        ∀ u, P.any (J u) = (P.map g).any (JN (g u)) := fun P g J h u => by
      simp only [List.any_map]; exact congrArg _ (funext fun j => h u j)
    rw [this placed f J hJ, this placed' f' J' hJ', hp, e]
  have hc1 := perm_filter_map (p := fun u => placed.any (J u)) (p' := fun u => placed'.any (J' u)) hr
    fun a _ b _ e => hany a b e
  have hc2 := perm_filter_map (p := fun u => T u || placed.any (J u)) (p' := fun u => T' u || placed'.any (J' u)) hr
    fun a _ b _ e => by simp only [hT, hT', e, hany a b e]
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
    {f f' : Nat → Name} {JN : Name → Name → Bool} {TN : Name → Bool} {KN : Name → List Nat}
    (hJ : ∀ i j, J i j = JN (f i) (f j)) (hJ' : ∀ i j, J' i j = JN (f' i) (f' j))
    (hT : ∀ i, T i = TN (f i)) (hT' : ∀ i, T' i = TN (f' i)) :
    ∀ (n n' : Nat) (placed placed' rest rest' : List Nat), rest.length ≤ n → rest'.length ≤ n' →
      (∀ i ∈ rest, K i = KN (f i)) → (∀ i ∈ rest', K' i = KN (f' i)) →
      (∀ x ∈ rest.map f, ∀ y ∈ rest.map f, KN x = KN y → x = y) → (rest.map f).Nodup →
      placed.map f = placed'.map f' → (rest.map f).Perm (rest'.map f') →
      (greedy J T K n placed rest).map f = (greedy J' T' K' n' placed' rest').map f'
  | n, n', placed, placed', [], rest', _, _, _, _, _, _, hp, hr => by
    have : rest' = [] := by simpa using hr.length_eq.symm
    subst this
    rw [greedy_nil, greedy_nil, hp]
  | 0, _, _, _, _ :: _, _, hn, _, _, _, _, _, _, _ => absurd hn (by simp)
  | _, 0, _, _, _ :: _, rest', _, hn', _, _, _, _, _, hr => by
    cases rest' with
    | nil => simp at hr
    | cons => exact absurd hn' (by simp)
  | n + 1, n' + 1, placed, placed', r :: rs, rest', hn, hn', hK, hK', hinj, hnd, hp, hr => by
    obtain ⟨r', rs', rfl⟩ : ∃ r' rs', rest' = r' :: rs' := by
      cases rest' with
      | nil => simp at hr
      | cons r' rs' => exact ⟨r', rs', rfl⟩
    rw [greedy, greedy]
    have hx := pickNext_congr (K := K) (K' := K') (placed := placed) (placed' := placed') hJ hJ' hT hT' hK hK'
      hinj hp hr (List.cons_ne_nil r rs)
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
    refine greedy_congr hJ hJ' hT hT' n n' _ _ _ _ ?_ ?_ (fun i hi => hK i (hs hi)) (fun i hi => hK' i (hs' hi))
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
    (hP : ∀ x, (pathsAt (unitEdges ms) x).Perm (pathsAt (unitEdges ms') x))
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
  have hd := dists_congr (ctx := ctx) (fun x => hU.mem_iff) hU.length_eq fun x _ => hP x
  have hE : ∀ x, sortKeys (edgeKeys ctx ms x) = sortKeys (edgeKeys ctx ms' x) := fun x => by
    have he : endKey ctx ms = endKey ctx ms' := funext fun y => by
      unfold endKey; split; · rfl
      · exact congrArg (1 :: nameKey ·) (typeIn_congr hu hnd y)
    refine sortKeys_perm ((edgeKeys_perm ctx ms x).trans ?_ |>.trans (edgeKeys_perm ctx ms' x).symm)
    rw [show sideKey ctx ms = sideKey ctx ms' from funext fun pc => by unfold sideKey; rw [he]]
    exact (hP x).map _
  rw [orderedNames_eq, orderedNames_eq]
  unfold levelOrder
  dsimp only
  refine greedy_congr (JN := joins (unitEdges ms))
    (TN := fun x => (pathsAt (unitEdges ms) x).any (ctx.contains ·.labelRight))
    (KN := fun y => unitKey rank ctx ms (costOf (ctx ++ ms.map (·.unknown.name))
      (dists ctx (ms.map (·.unknown.name)) (unitEdges ms))) (.mk ⟨y, typeIn ms y⟩ []))
    (fun _ _ => rfl) ?_ ?_ ?_ _ _ _ _ _ _ (Nat.le_of_eq List.length_range) (Nat.le_of_eq List.length_range) ?_ ?_ ?_ ?_ rfl ?_
  · intro i j; rw [joins_pathsAt, joins_pathsAt, (hP _).any_eq]
  · intro i; exact toCtx_pathsAt (hw ms hctx) _
  · intro i; rw [toCtx_pathsAt (hw ms' hctx'), (hP _).any_eq]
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
    exact (unitKey_congr _ (congrFun hd _).symm (fun e => (hN e _).symm) hl.symm (hE _).symm)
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
    (hP : ∀ x, (pathsAt (unitEdges L) x).Perm (pathsAt (unitEdges L') x))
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
    exact (hP _).filter _
  · refine mergeSort_inj_on_perm (fun a ha b hb => hK a (List.mem_filter.1 ha).1 b (List.mem_filter.1 hb).1) ?_
    rw [show (fun c => hostOf L c == i) = (fun c => hostOf L' c == i) from funext fun c => by rw [hostOf_names hn]]
    exact hE.filter _

end JinagaSpec
