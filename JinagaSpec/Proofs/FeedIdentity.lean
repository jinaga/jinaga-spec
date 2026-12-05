import JinagaSpec.FeedIdentity
import JinagaSpec.Proofs.Canonical
import JinagaSpec.Proofs.NormalForm

/-!
# One key, one feed (jinaga-spec#115)

`Feed.key_eq_iff`: two canonical feeds have one key exactly when they are one
form with the same start facts under a correspondence of their givens
(`Feed.Corresponds`), given the two halves of the canonical key's iff
(`CanonKeySound`, `CanonKeyComplete`, `CanonKey.lean`). Its parts:

* **One key, one correspondence.** The key is the key of some ordering
  (`leastKey_mem`), and the key is prefix free (`entryKey_prefixFree`), so two
  equal keys give the same types and start facts in the two orderings and one
  canonical key of the forms inside them, which `CanonKeySound` turns into one
  form under the orderings' pairing (`Form.equivUnder_of_alignedEquiv`).
* **One correspondence, one key.** Pair the givens as the correspondence does
  (`Z`). Every ordering of either feed's givens comes from a reordering of
  the pairs (`exists_perm_map`), whose other halves order the other feed's
  givens with the same types and start facts (`typeAndStart_halves`), and the
  forms are one under the reordered pairing as under the first, since a
  correspondence is read as a set (`Form.equivUnder_congr`). So the two
  feeds' keys of corresponding orderings agree (`Feed.keyIn_transport`), and
  so do the least of them (`leastKey_congr`). This half needs only
  `CanonKeyComplete`.
-/
namespace JinagaSpec

/-! ## Orderings and the least key -/

theorem mem_orderings {α : Type} [DecidableEq α] : ∀ {l p : List α}, p ∈ orderings l ↔ p.Perm l
  | [], p => by simp [orderings]
  | x :: xs, p => by
    rw [orderings]
    simp only [List.mem_flatMap, List.mem_attach, true_and, List.mem_map, Subtype.exists]
    constructor
    · rintro ⟨y, hy, q, hq, rfl⟩
      exact ((mem_orderings.1 hq).cons y).trans (List.perm_cons_erase hy).symm
    · intro h
      match p, h with
      | [], h => exact absurd h.length_eq (by simp)
      | y :: q, h =>
        have hy : y ∈ x :: xs := h.subset (.head _)
        exact ⟨y, hy, q, mem_orderings.2 (h.trans (List.perm_cons_erase hy)).cons_inv, rfl⟩
termination_by l => l.length
decreasing_by all_goals (rw [List.length_erase_of_mem ‹_›]; simp)

/-- A reordering of a list's image is the image of a reordering. -/
theorem exists_perm_map {α β : Type} [DecidableEq α] {φ : α → β} :
    ∀ {q : List β} {l : List α}, q.Perm (l.map φ) → ∃ p : List α, p.Perm l ∧ p.map φ = q
  | [], l, h => ⟨[], by simpa using h.symm, rfl⟩
  | y :: q, l, h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (h.subset (.head _))
    have h' : q.Perm ((l.erase x).map φ) := (h.trans (by simpa using (List.perm_cons_erase hx).map φ)).cons_inv
    obtain ⟨p, hp, rfl⟩ := exists_perm_map h'
    exact ⟨x :: p, (hp.cons x).trans (List.perm_cons_erase hx).symm, rfl⟩

theorem sortedBy_map {α β : Type} (key : β → List Nat) (φ : α → β) :
    ∀ l : List α, sortedBy key (l.map φ) = sortedBy (fun a => key (φ a)) l
  | [] | [_] => rfl
  | _ :: b :: r => by simp only [List.map_cons, sortedBy, ← sortedBy_map key φ (b :: r)]

theorem sortedBy_iff_pairwise {α : Type} {key : α → List Nat} :
    ∀ {l : List α}, sortedBy key l = true ↔ l.Pairwise (fun a b => key a ≤ key b)
  | [] | [_] => by simp [sortedBy]
  | a :: b :: r => by
    simp only [sortedBy, Bool.and_eq_true, decide_eq_true_eq, sortedBy_iff_pairwise (l := b :: r)]
    refine ⟨fun ⟨hab, h⟩ => List.Pairwise.cons (fun c hc => ?_) h,
      fun h => ⟨List.rel_of_pairwise_cons h (.head _), h.of_cons⟩⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hab
    · exact List.le_trans hab (List.rel_of_pairwise_cons h hc)

/-- A list in which no item without `P` comes before one with it is its items
with `P` followed by the rest. -/
theorem eq_filter_append {α : Type} (P : α → Bool) :
    ∀ {p : List α}, p.Pairwise (fun a b => P b = true → P a = true) → p = p.filter P ++ p.filter (!P ·)
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.pairwise_cons] at h
    by_cases hx : P x = true
    · simp only [List.filter_cons, hx, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, List.cons_append]
      exact congrArg (x :: ·) (eq_filter_append P h.2)
    · have h1 : xs.filter P = [] := List.filter_eq_nil_iff.2 fun b hb hPb => hx (h.1 b hb hPb)
      have h2 : xs.filter (!P ·) = xs := List.filter_eq_self.2 fun b hb => by
        simpa using fun hPb => hx (h.1 b hb hPb)
      simp [hx, h1, h2]

/-- **The orderings built directly are the sorted ones.** -/
theorem mem_sortedOrderings {α : Type} [DecidableEq α] (key : α → List Nat) :
    ∀ {l p : List α}, p ∈ sortedOrderings key l ↔ p.Perm l ∧ sortedBy key p = true
  | [], p => by
    simp only [sortedOrderings, List.mem_singleton, List.perm_nil]
    exact ⟨fun h => ⟨h, h ▸ rfl⟩, (·.1)⟩
  | x :: xs, p => by
    have hmin := (minByKey_spec key x xs).2
    rw [sortedOrderings]
    simp only [List.mem_flatMap, List.mem_map, mem_orderings, sortedBy_iff_pairwise]
    constructor
    · rintro ⟨o, ho, q, hq, rfl⟩
      obtain ⟨hq, hs⟩ := (mem_sortedOrderings key).1 hq
      have hk : ∀ a ∈ o, key a = key (minByKey key x xs) := fun a ha => by
        simpa using (List.mem_filter.1 (ho.subset ha)).2
      refine ⟨(ho.append hq).trans (List.filter_append_perm _ _), List.pairwise_append.2
        ⟨List.pairwise_of_forall_mem_list fun a ha b hb => by rw [hk a ha, hk b hb]; exact List.le_refl _,
          sortedBy_iff_pairwise.1 hs, fun a ha b hb => ?_⟩⟩
      rw [hk a ha]
      exact hmin b (List.mem_filter.1 (hq.subset hb)).1
    · rintro ⟨hp, hs⟩
      have hsplit := eq_filter_append (key · == key (minByKey key x xs)) (hs.imp_of_mem fun {a _} ha _ hab hb => by
        simp only [beq_iff_eq] at hb ⊢
        exact List.le_antisymm (hb ▸ hab) (hmin a (hp.subset ha)))
      exact ⟨_, hp.filter _, _, (mem_sortedOrderings key).2 ⟨hp.filter _,
        sortedBy_iff_pairwise.2 (hs.sublist List.filter_sublist)⟩, hsplit.symm⟩
termination_by l => l.length
decreasing_by all_goals (simp_wf; exact length_rest_lt key x xs)

theorem Feed.mem_candidates {f : Feed} {p : List (Label × FactRef)} :
    p ∈ f.candidates ↔ p.Perm f.used ∧ sortedBy (fun e => entryKey (typeAndStart e)) p = true :=
  mem_sortedOrderings _

/-- Some ordering lists the givens by type and start fact: sorting them so. -/
theorem Feed.candidates_ne_nil (f : Feed) : f.candidates ≠ [] := by
  let k (e : Label × FactRef) := entryKey (typeAndStart e)
  let le (a b : Label × FactRef) : Bool := decide (k a ≤ k b)
  have hs := List.pairwise_mergeSort (le := le)
    (fun _ _ _ h1 h2 => decide_eq_true (List.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by rcases List.le_total (k a) (k b) with h | h <;> simp [le, h]) f.used
  exact List.ne_nil_of_mem (Feed.mem_candidates.2 ⟨List.mergeSort_perm _ _,
    sortedBy_iff_pairwise.2 (hs.imp fun h => of_decide_eq_true h)⟩)

theorem leastKey_mem : ∀ {L : List (List Nat)}, L ≠ [] → leastKey L ∈ L
  | k :: ks, _ => (minByKey_spec id k ks).1

/-- Two lists of keys with the same members have the same least. -/
theorem leastKey_congr {L L' : List (List Nat)} (h : ∀ k, k ∈ L ↔ k ∈ L') : leastKey L = leastKey L' :=
  match L, L', h with
  | [], [], _ => rfl
  | [], k :: _, h | k :: _, [], h => by simpa using h k
  | k :: ks, k' :: ks', h => by
    obtain ⟨m, hm⟩ := minByKey_spec id k ks
    obtain ⟨m', hm'⟩ := minByKey_spec id k' ks'
    exact List.le_antisymm (hm _ ((h _).2 m')) (hm' _ ((h _).1 m))

theorem refKey_prefixFree : PrefixFree refKey :=
  append_prefixFree nameKey_prefixFree nameKey_prefixFree fun a b h1 h2 => by cases a; cases b; cases h1; cases h2; rfl

theorem entryKey_prefixFree : PrefixFree entryKey :=
  append_prefixFree nameKey_prefixFree refKey_prefixFree fun _ _ h1 h2 => Prod.ext h1 h2

theorem Feed.used_map (f : Feed) : f.used.map (·.1) = f.spec.usedGiven := by
  simp [Feed.used, Feed.spec, Specification.usedGiven, usedGivens, List.filter_map, Function.comp_def]

/-! ## A correspondence is read as a set -/

theorem sameUnder_congr {α β : Type} {r r' : α → β → Bool} {xs : List α} {ys : List β}
    (h : ∀ x ∈ xs, ∀ y ∈ ys, r x y = r' x y) : sameUnder r xs ys = sameUnder r' xs ys := by
  apply Bool.eq_iff_iff.2
  simp only [sameUnder, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => let ⟨y, hy, e⟩ := h1 x hx; ⟨y, hy, h x hx y hy ▸ e⟩,
      fun y hy => let ⟨x, hx, e⟩ := h2 y hy; ⟨x, hx, h x hx y hy ▸ e⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => let ⟨y, hy, e⟩ := h1 x hx; ⟨y, hy, (h x hx y hy).symm ▸ e⟩,
      fun y hy => let ⟨x, hx, e⟩ := h2 y hy; ⟨x, hx, (h x hx y hy).symm ▸ e⟩⟩

/-- `Form.equiv` reads its correspondence as a set. -/
theorem Form.equiv_congr {π π' : List (Name × Name)} (h : ∀ x, x ∈ π ↔ x ∈ π') :
    ∀ F G : Form, F.equiv π G = F.equiv π' G
  | .mk e ns ts es cs, .mk e' ns' ts' es' cs' => by
    have hr : ∀ a b, related π a b = related π' a b := fun a b =>
      Bool.eq_iff_iff.2 (by simp only [related, List.contains_iff_mem, h])
    have hf : ∀ lam, fresh lam π = fresh lam π' := fun lam => Bool.eq_iff_iff.2 (by simp only [fresh_iff, h])
    have hl : labelRelated π = labelRelated π' := by funext l l'; simp only [labelRelated, hr]
    have he : edgeRelated π = edgeRelated π' := by funext x y; simp only [edgeRelated, hr]
    rw [Bool.eq_iff_iff, Form.equiv_mk, Form.equiv_mk, hl, he,
      sameUnder_congr (xs := cs) (ys := cs') (r' := fun c c' => (bijections c.nodes c'.nodes).any fun lam => fresh lam π' && c.equiv (lam ++ π') c')
        fun c hc c' _ => by
          congr 1; funext lam
          rw [hf, Form.equiv_congr (π := lam ++ π) (π' := lam ++ π') (by simp [h]) c c']]
termination_by F => sizeOf F
decreasing_by (have := List.sizeOf_lt_of_mem hc; simp; omega)

theorem Form.equivUnder_congr {γ γ' : List (Name × Name)} (h : γ.Perm γ') {F G : Form} :
    Form.EquivUnder γ F G → Form.EquivUnder γ' F G := fun ⟨lam, h1, h2, hf, he⟩ =>
  ⟨lam, h1, h2, by simpa only [fresh_iff, h.mem_iff] using hf,
    by rwa [← Form.equiv_congr (π := lam ++ γ) fun x => by simp [h.mem_iff]]⟩

/-! ## One correspondence, one key -/

/-- The names of a pair of givens. -/
def pairNames (z : (Label × FactRef) × (Label × FactRef)) : Name × Name := (z.1.1.name, z.2.1.name)

theorem zip_pairNames (Z : List ((Label × FactRef) × (Label × FactRef))) :
    (((Z.map Prod.fst).map (·.1)).map (·.name)).zip (((Z.map Prod.snd).map (·.1)).map (·.name)) = Z.map pairNames := by
  simp only [List.map_map, List.zip_map']; rfl

/-- Two lists of givens with the same types and start facts place by place
pair givens of the same type and start fact. -/
theorem typeAndStart_halves : ∀ {p q : List (Label × FactRef)}, p.map typeAndStart = q.map typeAndStart →
    ∀ z ∈ p.zip q, typeAndStart z.1 = typeAndStart z.2
  | [], _, _, _, hz => by simp at hz
  | _ :: _, [], h, _, _ => by simp at h
  | _ :: _, _ :: _, h, z, hz => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h.1
    · exact typeAndStart_halves h.2 z hz

theorem types_of_typeAndStart {p q : List (Label × FactRef)} (h : p.map typeAndStart = q.map typeAndStart) :
    (p.map (·.1)).map (·.type) = (q.map (·.1)).map (·.type) := by
  simpa [typeAndStart, List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) h

/-- The pairing `Specification.correspondences` tries, when it passes, is a
correspondence. -/
theorem Form.equivUnder_of_alignedEquiv {F G : Form} {o o' : List Name} (h : alignedEquiv F G o o' = true) :
    Form.EquivUnder (o.zip o') F G := by
  simp only [alignedEquiv, Bool.and_eq_true] at h
  exact ⟨_, by simp [List.map_map, Function.comp_def], List.isPerm_iff.1 h.1.1, h.1.2, h.2⟩

/-- Two orderings that pair the givens as a correspondence `Z` of the two
feeds does, reordered, give the two feeds one key. -/
theorem Feed.keyIn_transport (hC : CanonKeyComplete) {f g : Feed} (hf : f.spec.canonical = true)
    (hg : g.spec.canonical = true) {Z Z' : List ((Label × FactRef) × (Label × FactRef))}
    (h1 : (Z.map Prod.fst).Perm f.used) (h2 : (Z.map Prod.snd).Perm g.used)
    (hZ : ∀ z ∈ Z, typeAndStart z.1 = typeAndStart z.2)
    (hE : Form.EquivUnder (Z.map pairNames) f.spec.form g.spec.form) (hZ' : Z'.Perm Z) :
    f.keyIn (Z'.map Prod.fst) = g.keyIn (Z'.map Prod.snd) := by
  have ht : (Z'.map Prod.fst).map typeAndStart = (Z'.map Prod.snd).map typeAndStart := by
    simp only [List.map_map]
    exact List.map_congr_left fun z hz => hZ z (hZ'.subset hz)
  have hp : ((Z'.map Prod.fst).map (·.1)).Perm f.spec.usedGiven := f.used_map ▸ ((hZ'.map _).trans h1).map _
  have hq : ((Z'.map Prod.snd).map (·.1)).Perm g.spec.usedGiven := g.used_map ▸ ((hZ'.map _).trans h2).map _
  have hc := hC _ _ _ _ hf hg hp hq (types_of_typeAndStart ht) (Form.equivUnder_congr (zip_pairNames Z' ▸ (hZ'.map pairNames).symm) hE)
  simp only [Feed.keyIn, ht, List.map_map, Function.comp_def] at hc ⊢
  rw [hc]

/-! ## One key, one correspondence -/

/-- **One key, one feed**: two canonical feeds have one key exactly when they
are one form with the same start facts under a correspondence of their
givens, given the canonical key's iff. -/
theorem Feed.key_eq_iff (hS : CanonKeySound) (hC : CanonKeyComplete) {f g : Feed} (hf : f.spec.canonical = true)
    (hg : g.spec.canonical = true) : f.key = g.key ↔ f.Corresponds g := by
  constructor
  · intro h
    obtain ⟨p, hp, hpk⟩ := List.mem_map.1 (leastKey_mem fun h => f.candidates_ne_nil (List.map_eq_nil_iff.1 h))
    obtain ⟨q, hq, hqk⟩ := List.mem_map.1 (leastKey_mem fun h => g.candidates_ne_nil (List.map_eq_nil_iff.1 h))
    have hp := (Feed.mem_candidates.1 hp).1
    have hq := (Feed.mem_candidates.1 hq).1
    obtain ⟨ht, hc⟩ := listKey_prefixFree entryKey_prefixFree _ _ _ _ (hpk.trans (h.trans hqk.symm))
    refine ⟨p, q, hp, hq, ht, ?_⟩
    have := hS _ _ _ _ hf hg (f.used_map ▸ hp.map _) (g.used_map ▸ hq.map _) (types_of_typeAndStart ht)
      (by simpa [List.map_map, Function.comp_def] using hc)
    simpa [List.map_map, Function.comp_def] using Form.equivUnder_of_alignedEquiv this
  · rintro ⟨p, q, hp, hq, ht, hE⟩
    have hlen : p.length = q.length := by simpa using congrArg List.length ht
    let Z := p.zip q
    have h1 : Z.map Prod.fst = p := List.map_fst_zip (Nat.le_of_eq hlen)
    have h2 : Z.map Prod.snd = q := List.map_snd_zip (Nat.le_of_eq hlen.symm)
    have hZE : Form.EquivUnder (Z.map pairNames) f.spec.form g.spec.form := by
      rw [← zip_pairNames, h1, h2]; simpa [List.map_map, Function.comp_def] using hE
    have T := fun {Z'} => Feed.keyIn_transport hC hf hg (by rw [h1]; exact hp) (by rw [h2]; exact hq) (typeAndStart_halves ht) hZE (Z' := Z')
    have hs : ∀ Z' : List ((Label × FactRef) × (Label × FactRef)), Z'.Perm Z →
        (sortedBy (fun e => entryKey (typeAndStart e)) (Z'.map Prod.fst) =
          sortedBy (fun e => entryKey (typeAndStart e)) (Z'.map Prod.snd)) := fun Z' hZ' => by
      rw [← sortedBy_map entryKey typeAndStart, ← sortedBy_map entryKey typeAndStart]
      congr 1
      simp only [List.map_map]
      exact List.map_congr_left fun z hz => typeAndStart_halves ht z (hZ'.subset hz)
    refine leastKey_congr fun k => ?_
    simp only [List.mem_map, Feed.mem_candidates]
    constructor
    · rintro ⟨p', ⟨hp', hs'⟩, rfl⟩
      obtain ⟨Z', hZ', rfl⟩ := exists_perm_map (φ := Prod.fst) (h1 ▸ hp'.trans hp.symm)
      exact ⟨_, ⟨(hZ'.map _).trans (h2 ▸ hq), hs Z' hZ' ▸ hs'⟩, (T hZ').symm⟩
    · rintro ⟨q', ⟨hq', hs'⟩, rfl⟩
      obtain ⟨Z', hZ', rfl⟩ := exists_perm_map (φ := Prod.snd) (h2 ▸ hq'.trans hq.symm)
      exact ⟨_, ⟨(hZ'.map _).trans (h1 ▸ hp), (hs Z' hZ').symm ▸ hs'⟩, T hZ'⟩

/-! ## The text -/

theorem toDigits_inj {x y : Nat} (h : Nat.toDigits 10 x = Nat.toDigits 10 y) : x = y :=
  Nat.repr_injective (String.ext (by simpa [Nat.toList_repr] using h))

/-- Numbers written in decimal and joined by commas can be read back. -/
theorem intercalate_digits_inj {a b : List Nat}
    (h : [','].intercalate (a.map (Nat.toDigits 10)) = [','].intercalate (b.map (Nat.toDigits 10))) : a = b := by
  have hc : ∀ l : List Nat, ∀ d ∈ l.map (Nat.toDigits 10), ',' ∉ d := fun l d hd => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hd
    exact fun h => by simpa using Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  match a, b with
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => cases ‹List Nat› <;> simp [List.intercalate_cons_of_ne_nil, Nat.toDigits_ne_nil] at h
  | x :: xs, y :: ys =>
    have := congrArg (List.splitOn ',') h
    rw [List.splitOn_intercalate _ (hc _) (by simp), List.splitOn_intercalate _ (hc _) (by simp)] at this
    exact List.map_inj_right (fun _ _ => toDigits_inj) |>.1 this

/-- **The text determines the key.** -/
theorem keyText_inj {a b : List Nat} (h : keyText a = keyText b) : a = b := by
  have h := congrArg String.toList h
  simp only [keyText, String.toList_append, String.toList_intercalate, List.map_map, Function.comp_def,
    Nat.toString_eq_ofList_toDigits, String.toList_ofList] at h
  exact intercalate_digits_inj (by simpa using h)

/-- **One text, one feed**: the bytes the identity hashes are the same for two
canonical feeds exactly when they are one form with the same start facts
under a correspondence of their givens, given the canonical key's iff. -/
theorem Feed.text_eq_iff (hS : CanonKeySound) (hC : CanonKeyComplete) {f g : Feed} (hf : f.spec.canonical = true)
    (hg : g.spec.canonical = true) : f.text = g.text ↔ f.Corresponds g :=
  ⟨fun h => (Feed.key_eq_iff hS hC hf hg).1 (keyText_inj h), fun h => congrArg keyText ((Feed.key_eq_iff hS hC hf hg).2 h)⟩

end JinagaSpec
