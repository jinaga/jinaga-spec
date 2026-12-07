import JinagaSpec.Proofs.Correspond
import JinagaSpec.Established

/-!
# The request, collapsed (jinaga-spec#134, phase 2)

A requested feed is labelled after it is collapsed (`Form.collapse`): each
repeated typed fact, path condition and condition dropped, innermost first.

* **The same meaning** (`Form.collapse_equiv`, `Form.collapse_sat`): the
  collapsed form is equivalent to the form with every label paired with
  itself, so it has the same solutions on every graph.
* **The same key** (`Form.collapse_key`): inside any order of the labels
  around it. So the correspondences found by labelling the request are the
  feed's (`requestCorrespondences_eq`, `Proofs/Established.lean`).
* **No larger than what it corresponds to** (`Form.collapse_size`): a
  collapsed form of one key with another form is no larger than it, so the
  size check never refuses a correspondence.
* **The histogram** (`Form.histogram_of_key`): two forms of one key have one
  colour-refinement histogram, so the histogram check never refuses one
  either.
-/
namespace JinagaSpec

/-! ## The first of each key -/

section
variable {α β : Type} [BEq β] {key : α → β}

theorem firstOfKeys_sublist : ∀ {seen : List β} {fs : List α}, (firstOfKeys key seen fs).Sublist fs
  | _, [] => by simp [firstOfKeys]
  | seen, f :: fs => by
    simp only [firstOfKeys]
    split
    · exact firstOfKeys_sublist.cons _
    · exact firstOfKeys_sublist.cons_cons _

theorem mem_of_mem_firstOfKeys {seen : List β} {fs : List α} {f : α} (h : f ∈ firstOfKeys key seen fs) : f ∈ fs :=
  firstOfKeys_sublist.subset h

variable [LawfulBEq β]

/-- Each item's key is one of `seen`, or one kept has it. -/
theorem firstOfKeys_complete : ∀ {seen : List β} {fs : List α} {f : α}, f ∈ fs →
    key f ∈ seen ∨ ∃ e ∈ firstOfKeys key seen fs, key e = key f
  | _, [], _, h => by simp at h
  | seen, x :: fs, f, h => by
    simp only [firstOfKeys]
    split
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl (List.contains_iff_mem.1 ‹_›)
      · exact firstOfKeys_complete h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨_, List.mem_cons_self, rfl⟩
      · rcases firstOfKeys_complete (seen := key x :: seen) h with h | ⟨e, he, hk⟩
        · rcases List.mem_cons.1 h with h | h
          · exact .inr ⟨x, List.mem_cons_self, h.symm⟩
          · exact .inl h
        · exact .inr ⟨e, List.mem_cons_of_mem _ he, hk⟩

/-- The keys kept are none of `seen`, and each is kept once. -/
theorem firstOfKeys_distinct : ∀ {seen : List β} {fs : List α},
    (∀ e ∈ firstOfKeys key seen fs, key e ∉ seen) ∧ (firstOfKeys key seen fs).Pairwise (key · ≠ key ·)
  | _, [] => by simp [firstOfKeys]
  | seen, x :: fs => by
    simp only [firstOfKeys]
    split
    · exact firstOfKeys_distinct
    · rename_i hx
      have ⟨hn, hp⟩ := firstOfKeys_distinct (seen := key x :: seen) (fs := fs)
      refine ⟨fun e he => ?_, List.pairwise_cons.2 ⟨fun e he h => hn e he (h ▸ List.mem_cons_self), hp⟩⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact fun h => hx (List.contains_iff_mem.2 h)
      · exact fun h => hn e he (List.mem_cons_of_mem _ h)

/-- Keeping the first of each key keeps every item `P` holds of, when items
of one key are alike for `P`. -/
theorem all_firstOfKeys {P : α → Bool} {fs : List α} (h : ∀ a ∈ fs, ∀ b ∈ fs, key a = key b → P a = P b) :
    (firstOfKeys key [] fs).all P = fs.all P := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine ⟨fun hk f hf => ?_, fun hf f hk => hf f (mem_of_mem_firstOfKeys hk)⟩
  obtain hs | ⟨e, he, hek⟩ := firstOfKeys_complete (key := key) (seen := []) hf
  · simp at hs
  · rw [← h e (mem_of_mem_firstOfKeys he) f hf hek]; exact hk e he

/-- With no two keys alike, and none of `seen`, every item is kept. -/
theorem firstOfKeys_of_distinct :
    ∀ {seen : List β} {fs : List α}, fs.Pairwise (key · ≠ key ·) → (∀ f ∈ fs, key f ∉ seen) → firstOfKeys key seen fs = fs
  | _, [], _, _ => rfl
  | seen, f :: fs, hp, hs => by
    rw [List.pairwise_cons] at hp
    simp only [firstOfKeys, List.contains_iff_mem, hs f List.mem_cons_self, ite_false]
    exact congrArg _ (firstOfKeys_of_distinct hp.2 fun x hx hm => (List.mem_cons.1 hm).elim
      (fun e => hp.1 x hx e.symm) (hs x (List.mem_cons_of_mem _ hx)))

/-- Two keys that tell the same items apart keep the same ones. An
implementation may so compare a hash of the key before the key. -/
theorem firstOfKeys_congr {γ : Type} [BEq γ] [LawfulBEq γ] {key' : α → γ}
    (h : ∀ f g, key' f = key' g ↔ key f = key g) :
    ∀ (ss fs : List α), firstOfKeys key' (ss.map key') fs = firstOfKeys key (ss.map key) fs
  | _, [] => rfl
  | ss, f :: fs => by
    have hc : (ss.map key').contains (key' f) = (ss.map key).contains (key f) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map, List.mem_map]
      exact exists_congr fun g => and_congr_right fun _ => h g f
    simp only [firstOfKeys, hc]
    split
    · exact firstOfKeys_congr h ss fs
    · exact congrArg (f :: ·) (firstOfKeys_congr h (f :: ss) fs)

end

/-! ## Collapsing -/

theorem Form.collapse_mk {O : List Name} {e : Bool} {ns ts : List Label} {es : List Edge} {cs : List Form} :
    (Form.mk e ns ts es cs).collapse O = .mk e ns ts.eraseDups (firstOfKeys (formEdgeKey (formNum O (ns.map (·.name)))) [] es)
      (firstOfKeys (fun c => (c.canon (ns.map (·.name) ++ O)).2) [] (cs.map (Form.collapse (ns.map (·.name) ++ O)))) := by
  rw [Form.collapse]; simp

theorem Form.collapse_nodes (O : List Name) : ∀ F : Form, (F.collapse O).nodes = F.nodes
  | .mk .. => by rw [Form.collapse_mk]; rfl

theorem zip_self_congr {N N' : List Name} (hm : ∀ x, x ∈ N ↔ x ∈ N') (p : Name × Name) : p ∈ N.zip N ↔ p ∈ N'.zip N' := by
  obtain ⟨x, y⟩ := p; rw [mem_zip_self, mem_zip_self, hm]

theorem zip_append_self (a b : List Name) (p : Name × Name) : p ∈ (a ++ b).zip (a ++ b) ↔ p ∈ a.zip a ++ b.zip b := by
  obtain ⟨x, y⟩ := p
  simp only [List.mem_append, mem_zip_self]
  constructor
  · rintro ⟨h | h, rfl⟩ <;> simp [h]
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩) <;> simp [h]

/-- A form well formed inside `O`, collapsed, is too. -/
theorem Form.collapse_wf : ∀ (F : Form) {O : List Name}, F.Wf O → (F.collapse O).Wf O
  | .mk e ns ts es cs, O, ⟨hnd, hout, hcl⟩ => by
    rw [Form.collapse_mk]
    obtain ⟨h1, h2, h3⟩ := Form.closed_mk.1 hcl
    refine ⟨hnd, hout, Form.closed_mk.2 ⟨fun l hl => h1 l ?_, fun d hd => h2 d (mem_of_mem_firstOfKeys hd), fun c hc => ?_⟩⟩
    · simpa only [List.mem_append, List.mem_eraseDups] using hl
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 (mem_of_mem_firstOfKeys hc)
      exact Form.collapse_wf c0 (h3 c0 hc0)
termination_by F => sizeOf F
decreasing_by have := List.sizeOf_lt_of_mem hc0; simp; omega

/-- The identity on a form's nodes, as pairs: new to the labels around it. -/
theorem fresh_self {F : Form} {O : List Name} (hF : F.Wf O) :
    fresh ((F.nodes.map (·.name)).zip (F.nodes.map (·.name))) (O.zip O) = true :=
  fresh_iff.2 ⟨by rw [List.map_fst_zip (Nat.le_refl _)]; exact hF.1, by rw [List.map_snd_zip (Nat.le_refl _)]; exact hF.1,
    fun p hp q hq => by
      obtain ⟨x, y⟩ := p; obtain ⟨a, b⟩ := q
      obtain ⟨hx, rfl⟩ := mem_zip_self.1 hp
      obtain ⟨ha, rfl⟩ := mem_zip_self.1 hq
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      exact ⟨fun e => hF.2.1 l hl (by simp only at e; exact e ▸ ha), fun e => hF.2.1 l hl (by simp only at e; exact e ▸ ha)⟩⟩

/-- A form equivalent to `F` with each label around it and each node paired
with itself has `F`'s key inside any order of the labels around it. -/
theorem Form.key_of_equiv_self {F G : Form} {O O' : List Name} (hO' : O'.Nodup) (hm : ∀ x, x ∈ O ↔ x ∈ O')
    (hG : G.Wf O) (hF : F.Wf O) (hn : G.nodes = F.nodes)
    (h : G.equiv ((F.dom O).zip (F.dom O)) F = true) : (G.canon O').2 = (F.canon O').2 := by
  have hF' := hF.congr hm
  refine Form.key_complete hO' hO' rfl (hG.congr hm) hF' (by rw [List.map_fst_zip (Nat.le_refl _), hn])
    (fresh_self hF') ?_ fun _ _ => rfl
  rwa [Form.equiv_congr _ _ (π' := (F.dom O).zip (F.dom O)) fun p => by
    rw [zip_append_self, List.mem_append, List.mem_append, zip_self_congr hm]]

theorem labelRelated_self {N : List Name} {l : Label} (h : l.name ∈ N) : labelRelated (N.zip N) l l = true :=
  labelRelated_iff.2 ⟨mem_zip_self.2 ⟨h, rfl⟩, rfl⟩

theorem edgeRelated_self {N : List Name} {d : Edge} (h : d.1 ∈ N ∧ d.2.labelRight ∈ N) : edgeRelated (N.zip N) d d = true := by
  simp [edgeRelated, related, mem_zip_self, h]

/-- The labels around a form's conditions, its nodes in a canonical order
after the labels around it, are named once. -/
theorem nodup_outer {F : Form} {P o : List Name} (hP : P.Nodup) (hF : F.Wf P) (ho : o.Perm (F.nodes.map (·.name))) :
    (P ++ o).Nodup :=
  List.nodup_append.2 ⟨hP, ho.nodup_iff.2 hF.1, fun a ha b hb e => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (ho.mem_iff.1 hb); exact hF.2.1 l hl (e ▸ ha)⟩

/-- **The collapsed form means what the form means**: they are equivalent,
each label around them and each node paired with itself. -/
theorem Form.collapse_equiv : ∀ (F : Form) {O : List Name}, F.Wf O → O.Nodup →
    (F.collapse O).equiv ((F.dom O).zip (F.dom O)) F = true
  | .mk e ns ts es cs, O, hF, hO => by
    have hN : (ns.map (·.name) ++ O).Nodup := List.perm_append_comm.nodup_iff.1 (nodup_outer hO hF (.refl _))
    obtain ⟨h1, h2, h3⟩ := Form.closed_mk.1 (hF.2.2 : Form.Closed (ns.map (·.name) ++ O) _)
    have hequiv : ∀ c ∈ cs, (c.collapse (ns.map (·.name) ++ O)).equiv
        ((c.dom (ns.map (·.name) ++ O)).zip (c.dom (ns.map (·.name) ++ O))) c = true := fun c hm =>
      Form.collapse_equiv c (h3 c hm) hN
    rw [Form.collapse_mk, Form.equiv_mk]
    simp only [sameUnder_eq_true]
    refine ⟨trivial, ⟨fun l hl => ⟨l, hl, labelRelated_self (by simpa using h1 l (List.mem_append_left _ hl))⟩,
      fun l hl => ⟨l, hl, labelRelated_self (by simpa using h1 l (List.mem_append_left _ hl))⟩⟩,
      ⟨fun l hl => ⟨l, List.mem_eraseDups.1 hl, labelRelated_self (h1 l (List.mem_append_right _ (List.mem_eraseDups.1 hl)))⟩,
      fun l hl => ⟨l, List.mem_eraseDups.2 hl, labelRelated_self (h1 l (List.mem_append_right _ hl))⟩⟩,
      ⟨fun d hd => ⟨d, mem_of_mem_firstOfKeys hd, edgeRelated_self (h2 d (mem_of_mem_firstOfKeys hd))⟩, fun d hd => ?_⟩,
      ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
    · rcases firstOfKeys_complete (key := formEdgeKey (formNum O (ns.map (·.name)))) (seen := []) hd with h | ⟨d', hd', hk⟩
      · simp at h
      · have h2' := h2 d' (mem_of_mem_firstOfKeys hd')
        refine ⟨d', hd', ?_⟩
        rw [edgeRelated_congr (zip_append_self _ _)]
        exact edgeRelated_of_key hk (.inl (by simpa [or_comm] using h2'))
    · obtain ⟨c0, hm, rfl⟩ := List.mem_map.1 (mem_of_mem_firstOfKeys hc)
      refine ⟨c0, hm, List.any_eq_true.2 ⟨(c0.nodes.map (·.name)).zip (c0.nodes.map (·.name)), by
        rw [Form.collapse_nodes, List.zip_map']; exact self_mem_bijections _, ?_⟩⟩
      rw [Bool.and_eq_true]
      refine ⟨fresh_self (h3 c0 hm), ?_⟩
      rw [Form.equiv_congr _ _ (π' := (c0.dom (ns.map (·.name) ++ O)).zip (c0.dom (ns.map (·.name) ++ O)))
        fun p => by rw [zip_append_self, List.mem_append, List.mem_append]; rfl]
      exact hequiv c0 hm
    · rcases firstOfKeys_complete (key := fun c => (c.canon (ns.map (·.name) ++ O)).2) (seen := [])
        (List.mem_map_of_mem (f := Form.collapse (ns.map (·.name) ++ O)) hc) with h | ⟨k, hk, hkey⟩
      · simp at h
      · obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 (mem_of_mem_firstOfKeys hk)
        refine ⟨_, hk, List.any_eq_true.2 ?_⟩
        rw [Form.key_of_equiv_self hN (fun _ => .rfl) (Form.collapse_wf c (h3 c hc)) (h3 c hc) (Form.collapse_nodes _ _)
          (hequiv c hc)] at hkey
        obtain ⟨lam, hb, hfr, heq⟩ := Form.key_sound (Form.collapse_wf k0 (h3 k0 hk0)) (h3 c hc) rfl hkey
        exact ⟨lam, hb, by rw [hfr, Bool.true_and]; exact heq⟩
termination_by F => sizeOf F
decreasing_by have := List.sizeOf_lt_of_mem hm; simp; omega

/-- **The collapsed form has the form's key**, inside any order of the labels
around it. -/
theorem Form.collapse_key {F : Form} {O O' : List Name} (hF : F.Wf O) (hO : O.Nodup) (hO' : O'.Nodup)
    (hm : ∀ x, x ∈ O ↔ x ∈ O') : ((F.collapse O).canon O').2 = (F.canon O').2 :=
  Form.key_of_equiv_self hO' hm (Form.collapse_wf F hF) hF (Form.collapse_nodes _ _) (Form.collapse_equiv F hF hO)

/-- **The collapsed form has the form's solutions**, on every graph. -/
theorem Form.collapse_sat {g : Graph} {F : Form} {O : List Name} (hF : F.Wf O) (hO : O.Nodup) (σ : Env) :
    (F.collapse O).Sat g σ ↔ F.Sat g σ :=
  Form.equiv_sat _ _ _ σ σ (Form.collapse_equiv F hF hO) fun p hp => by
    obtain ⟨x, y⟩ := p; obtain ⟨-, rfl⟩ := mem_zip_self.1 hp; rfl

/-! ## The size of a collapsed form -/

theorem Form.size_mk {e : Bool} {ns ts : List Label} {es : List Edge} {cs : List Form} :
    (Form.mk e ns ts es cs).size = 1 + ns.length + ts.length + es.length + (cs.map Form.size).sum := by
  rw [Form.size]; simp

theorem sum_ones {α : Type} (xs : List α) : (xs.map fun _ => 1).sum = xs.length := by
  induction xs <;> simp_all [Nat.add_comm]

/-- Items of distinct keys, each with an item of the other list of its key
and no less weight, weigh no more than the other list. -/
theorem sum_le_of_keys {α β κ : Type} {k : α → κ} {k' : β → κ} {w : α → Nat} {v : β → Nat} :
    ∀ {xs : List α} {ys : List β}, (xs.map k).Nodup → (∀ x ∈ xs, ∃ y ∈ ys, k' y = k x ∧ w x ≤ v y) →
      (xs.map w).sum ≤ (ys.map v).sum
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, h => by
    obtain ⟨y, hy, hk, hw⟩ := h x List.mem_cons_self
    obtain ⟨as, bs, rfl⟩ := List.append_of_mem hy
    rw [List.map_cons, List.nodup_cons] at hnd
    have := sum_le_of_keys (ys := as ++ bs) hnd.2 fun x' hx' => by
      obtain ⟨y', hy', hk', hw'⟩ := h x' (List.mem_cons_of_mem _ hx')
      refine ⟨y', ?_, hk', hw'⟩
      rcases List.mem_append.1 hy' with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.1 h with rfl | h
        · exact absurd (hk ▸ hk' ▸ List.mem_map_of_mem hx') hnd.1
        · exact List.mem_append_right _ h
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at this ⊢
    omega

/-- A correspondence pairing each label with itself relates only an edge to
one of the same key. -/
theorem formEdgeKey_of_related {π : List (Name × Name)} (hπ : ∀ p ∈ π, p.2 = p.1) {d d' : Edge}
    (h : edgeRelated π d d' = true) (num : Name → List Nat) : formEdgeKey num d' = formEdgeKey num d := by
  simp only [edgeRelated, related, List.contains_iff_mem, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  apply formEdgeKey_eq
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact .inl ⟨congrArg num (hπ _ h1), congrArg num (hπ _ h2), h3.symm, h4.symm⟩
  · exact .inr ⟨congrArg num (hπ _ h2), congrArg num (hπ _ h1), h4.symm, h3.symm⟩

theorem eq_of_mem_zips {o P : List Name} {p : Name × Name} (h : p ∈ o.zip o ++ P.zip P) : p.2 = p.1 := by
  obtain ⟨x, y⟩ := p
  rcases List.mem_append.1 h with h | h <;> exact (mem_zip_self.1 h).2

/-- One key inside the labels `N` is one key inside any order of them. -/
theorem Form.key_congr {c c' : Form} {N N' : List Name} (hN' : N'.Nodup) (hm : ∀ x, x ∈ N ↔ x ∈ N')
    (hc : c.Wf N) (hc' : c'.Wf N) (h : (c.canon N).2 = (c'.canon N).2) : (c.canon N').2 = (c'.canon N').2 := by
  obtain ⟨lam, hb, hfr, heq⟩ := Form.key_sound hc hc' rfl h
  exact Form.key_complete hN' hN' rfl (hc.congr hm) (hc'.congr hm) ((mem_bijections hb).1 ▸ .refl _)
    (fresh_congr (zip_self_congr hm) ▸ hfr)
    (by rwa [Form.equiv_congr _ _ (π' := lam ++ N.zip N) fun p => by rw [List.mem_append, List.mem_append, zip_self_congr hm]])
    fun _ _ => rfl

/-- **A collapsed form is no larger than any form of its key**: of its typed
facts, path conditions and conditions, no two have one key, and each has one
of the other's. -/
theorem Form.collapse_size : ∀ (F G : Form) {O P P' : List Name}, F.Wf O → O.Nodup → (∀ x, x ∈ O ↔ x ∈ P) →
    G.Wf P' → P.Nodup → P'.Nodup → P.length = P'.length → ((F.collapse O).canon P).2 = (G.canon P').2 →
    (F.collapse O).size ≤ G.size
  | .mk e ns ts es cs, .mk e' ns' ts' es' cs', O, P, P', hF, hO, hm, hG, hP, hP', hl, hk => by
    have hC := (Form.collapse_wf _ hF).congr hm
    have hN : (ns.map (·.name) ++ O).Nodup := List.perm_append_comm.nodup_iff.1 (nodup_outer hO hF (.refl _))
    rw [Form.collapse_mk] at hk hC ⊢
    obtain ⟨h1, h2, h3⟩ := Form.closed_mk.1 (hF.2.2 : Form.Closed (ns.map (·.name) ++ O) _)
    obtain ⟨-, -, h3'⟩ := Form.closed_mk.1 (hG.2.2 : Form.Closed (ns'.map (·.name) ++ P') _)
    have ho := Form.canon_perm P _ noColour hC.1
    have ho' := Form.canon_perm P' _ noColour hG.1
    obtain ⟨-, hnk, hT, hE, hK⟩ := leaf_parse (canon_leafKey hk)
    generalize (Form.canon P _ noColour).1 = o at ho hnk hT hE hK
    generalize (Form.canon P' _ noColour).1 = o' at ho' hnk hT hE hK
    have hlo : o.length = o'.length := by simpa using congrArg List.length hnk
    have hNo : ∀ x, x ∈ ns.map (·.name) ++ O ↔ x ∈ P ++ o := fun x => by
      rw [List.mem_append, List.mem_append, hm, ho.mem_iff, or_comm]; rfl
    have hPo := nodup_outer hP hC ho
    have hP'o := nodup_outer hP' hG ho'
    have hin : ∀ x, x ∈ ns.map (·.name) ++ O → x ∈ o ∨ x ∈ P := fun x hx => (List.mem_append.1 ((hNo x).1 hx)).symm
    have hts : ts.eraseDups.length ≤ ts'.length := by
      rw [← sum_ones, ← sum_ones]
      refine sum_le_of_keys (k := fun l => formNum P o l.name ++ nameKey l.type)
        (k' := fun l => formNum P' o' l.name ++ nameKey l.type)
        (nodup_map_of_inj (List.nodup_eraseDups' _) fun a ha b hb hab => ?_) fun x hx => ?_
      · obtain ⟨hn, ht⟩ := formNum_split hab
        have := eq_of_mem_zips (formNum_rel hn (hin _ (h1 a (List.mem_append_right _ (List.mem_eraseDups.1 ha)))))
        obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b
        simp only at this ht
        rw [this, nameKey_inj ht]
      · obtain ⟨y, hy, he⟩ := List.mem_map.1 ((hT _).1 (List.mem_map_of_mem hx))
        exact ⟨y, hy, he, Nat.le_refl _⟩
    have hes : (firstOfKeys (formEdgeKey (formNum O (ns.map (·.name)))) [] es).length ≤ es'.length := by
      have hnd : ((firstOfKeys (formEdgeKey (formNum O (ns.map (·.name)))) [] es).map (formEdgeKey (formNum P o))).Nodup :=
        List.pairwise_map.2 ((firstOfKeys_distinct (key := formEdgeKey (formNum O (ns.map (·.name)))) (seen := [])
          (fs := es)).2.imp_of_mem fun ha _ hne heq => hne (by
            have hends := h2 _ (mem_of_mem_firstOfKeys ha)
            exact (formEdgeKey_of_related (fun _ => eq_of_mem_zips)
              (edgeRelated_of_key heq (.inl ⟨hin _ hends.1, hin _ hends.2⟩)) _).symm))
      rw [← sum_ones, ← sum_ones]
      exact sum_le_of_keys (k' := formEdgeKey (formNum P' o')) hnd fun x hx => by
        obtain ⟨y, hy, he⟩ := List.mem_map.1 ((hE _).1 (List.mem_map_of_mem hx))
        exact ⟨y, hy, he, Nat.le_refl _⟩
    have hwf : ∀ c ∈ firstOfKeys (fun c => (c.canon (ns.map (·.name) ++ O)).2) [] (cs.map (Form.collapse (ns.map (·.name) ++ O))),
        c.Wf (ns.map (·.name) ++ O) := fun c hc => by
      obtain ⟨c0, hm, rfl⟩ := List.mem_map.1 (mem_of_mem_firstOfKeys hc)
      exact Form.collapse_wf c0 (h3 c0 hm)
    have hcs := sum_le_of_keys (w := Form.size) (v := Form.size) (k := fun c => (c.canon (P ++ o)).2) (k' := fun c => (c.canon (P' ++ o')).2) (ys := cs')
      (List.pairwise_map.2 ((firstOfKeys_distinct (key := fun c => (c.canon (ns.map (·.name) ++ O)).2) (seen := [])
        (fs := cs.map (Form.collapse (ns.map (·.name) ++ O)))).2.imp_of_mem fun ha hb hne heq =>
        hne (Form.key_congr hN (fun x => (hNo x).symm) ((hwf _ ha).congr hNo) ((hwf _ hb).congr hNo) heq)))
      fun c hc => by
        obtain ⟨c', hc', he⟩ := List.mem_map.1 ((hK _).1 (List.mem_map_of_mem hc))
        obtain ⟨c0, hm, rfl⟩ := List.mem_map.1 (mem_of_mem_firstOfKeys hc)
        refine ⟨c', hc', he, Form.collapse_size c0 c' (h3 c0 hm) hN hNo (Form.Wf.congr (fun x => ?_) (h3' c' hc' : c'.Wf (ns'.map (·.name) ++ P'))) hPo hP'o
          (by simp [hl, hlo]) he.symm⟩
        rw [List.mem_append, List.mem_append, ho'.mem_iff, or_comm]
    have hns : ns.length = ns'.length := by simpa [Form.nodes] using ho.length_eq.symm.trans (hlo.trans ho'.length_eq)
    rw [Form.size_mk, Form.size_mk]
    omega
termination_by F => sizeOf F
decreasing_by have := List.sizeOf_lt_of_mem hm; simp; omega

/-! ## The histogram -/

/-- **Two forms of one key have one histogram**: the bijection of their
nodes the key gives renames the graph of one onto the other's
(`Form.Corr.graph`), and the invariant reads no name. -/
theorem Form.histogram_of_key {F G : Form} {O O' : List Name} (hnd : O.Nodup) (hnd' : O'.Nodup)
    (hlen : O.length = O'.length) (hF : F.Wf O) (hG : G.Wf O') (hk : (F.canon O).2 = (G.canon O').2) :
    F.histogram O = G.histogram O' := by
  obtain ⟨lam, hb, hfr, heq⟩ := Form.key_sound hF hG hlen hk
  obtain ⟨ρ, hc, hmap, -⟩ := Form.corr_of_equiv hnd hnd' hlen hF hG ((mem_bijections hb).1 ▸ .refl _) hfr heq
  obtain ⟨_, _, _, _, _⟩ := F
  obtain ⟨_, _, _, _, _⟩ := G
  have := (hc.graph (col := noColour) (col' := noColour) fun _ _ => rfl).invariant
  rw [hmap] at this
  exact this.symm

end JinagaSpec
