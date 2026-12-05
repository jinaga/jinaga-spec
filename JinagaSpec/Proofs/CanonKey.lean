import JinagaSpec.CanonKey
import JinagaSpec.Proofs.Canonical

/-!
# A form's canonical key decides equivalence (jinaga-spec#114)

`CanonKey.lean` states the two halves; this file proves the first.

* **The key parses** (`canonKey_split`): a form's canonical key ends itself,
  and two equal keys have equal flags, equal node types in their canonical
  orders, and the same typed facts, edges and conditions' keys, each written
  under its canonical order (`levelKey_split`).
* **One key, one form** (`canon_sound`, then `canonKey_sound`): two forms of
  one key are equivalent under the pairing of their canonical orders, and of
  the labels around them place by place. The pairing of each condition's nodes
  by canonical place is a bijection new to the labels around it
  (`aligned_mem_bijections`, `aligned_of_equiv`), so the induction goes down
  through `Form.equiv`'s search for one. It holds for whichever leaf the search
  returns: it reads only that the canonical order is a leaf
  (`Form.canon_eq`, from `canonicalLeaf_found`), not that it is the least, and
  so needs no hypothesis on pruning.

`CanonKeyComplete`, the other half, is not proved here. It needs the least
leaf's key to be the same for two equivalent forms: that the search, with its
orbit pruning, reaches a leaf of the least key (`canonicalLeaf_least` needs
`AutPrunes`), and that a correspondence carries one form's leaves onto the
other's with their keys. For a specification's own graph this is
`Specification.autPrunes` and `Specification.fullKey_corr`; for a form it needs
`formGraph` renamed under a correspondence (whose edges agree as a
`sameUnder` relation, not as a permutation), `levelKey` and each condition's
key unchanged under the renaming, and `Chosen.map` for the form's cells.
-/
namespace JinagaSpec

/-! ## Keys that end themselves -/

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

/-- How a level's key writes a label ends itself. -/
theorem formNum_split {O o O' o' : List Name} {x x' : Name} {r r' : List Nat}
    (h : formNum O o x ++ r = formNum O' o' x' ++ r') : formNum O o x = formNum O' o' x' ∧ r = r' := by
  unfold formNum at h ⊢
  cases h1 : indexIn x o <;> cases h2 : indexIn x' o' <;> cases h3 : indexIn x O <;> cases h4 : indexIn x' O' <;>
    simp only [h1, h2, h3, h4, List.cons_append, List.nil_append, List.cons.injEq, reduceCtorEq, false_and,
      true_and] at h ⊢ <;>
    first
    | (obtain ⟨rfl, rfl⟩ := nameKey_prefixFree _ _ _ _ h; exact ⟨rfl, rfl⟩)
    | simp_all

/-- An edge written from one end, by `num`: its two labels and its roles. -/
def edgeShape (num : Name → List Nat) (a : Name) (L R : List Role) (b : Name) : List Nat :=
  listKey id [num a, listKey roleKey L, listKey roleKey R, num b]

theorem formEdgeKey_cases (num : Name → List Nat) (e : Edge) :
    formEdgeKey num e = edgeShape num e.1 e.2.rolesLeft e.2.rolesRight e.2.labelRight ∨
      formEdgeKey num e = edgeShape num e.2.labelRight e.2.rolesRight e.2.rolesLeft e.1 := by
  simp only [formEdgeKey, edgeShape]
  split
  · exact .inl rfl
  · exact .inr rfl

theorem edgeShape_split {O o O' o' : List Name} {a b a' b' : Name} {L R L' R' : List Role} {r r' : List Nat}
    (h : edgeShape (formNum O o) a L R b ++ r = edgeShape (formNum O' o') a' L' R' b' ++ r') :
    formNum O o a = formNum O' o' a' ∧ L = L' ∧ R = R' ∧ formNum O o b = formNum O' o' b' ∧ r = r' := by
  simp only [edgeShape, listKey, id, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq,
    true_and] at h
  obtain ⟨h1, h⟩ := formNum_split h
  simp only [List.cons.injEq, true_and] at h
  obtain ⟨h2, h⟩ := listKey_prefixFree roleKey_prefixFree _ _ _ _ h
  simp only [List.cons.injEq, true_and] at h
  obtain ⟨h3, h⟩ := listKey_prefixFree roleKey_prefixFree _ _ _ _ h
  simp only [List.cons.injEq, true_and] at h
  obtain ⟨h4, h⟩ := formNum_split h
  simp only [List.cons.injEq, true_and] at h
  exact ⟨h1, h2, h3, h4, h⟩

theorem formEdgeKey_split {O o O' o' : List Name} {e e' : Edge} {r r' : List Nat}
    (h : formEdgeKey (formNum O o) e ++ r = formEdgeKey (formNum O' o') e' ++ r') :
    formEdgeKey (formNum O o) e = formEdgeKey (formNum O' o') e' ∧ r = r' := by
  rcases formEdgeKey_cases (formNum O o) e with h1 | h1 <;>
    rcases formEdgeKey_cases (formNum O' o') e' with h2 | h2 <;> rw [h1, h2] at h ⊢ <;>
    · obtain ⟨ha, hL, hR, hb, hr⟩ := edgeShape_split h
      exact ⟨by simp only [edgeShape, ha, hL, hR, hb], hr⟩

/-- A set of keys, each ending itself against every key of the other set,
written out alike: the same keys, and the same after. -/
theorem setKey_split {ks ks' : List (List Nat)} {r r' : List Nat}
    (hk : ∀ a ∈ ks, ∀ b ∈ ks', ∀ r r', a ++ r = b ++ r' → a = b ∧ r = r') (h : setKey ks ++ r = setKey ks' ++ r') :
    (∀ k, k ∈ ks ↔ k ∈ ks') ∧ r = r' := by
  have hm : ∀ {k : List Nat} {ks : List (List Nat)}, k ∈ (sortKeys ks).eraseDups ↔ k ∈ ks := by
    intro k ks; simp [sortKeys, List.mem_eraseDups, List.mem_mergeSort]
  obtain ⟨h1, h2⟩ := listKey_split (k := id) (k' := id) (fun a ha b hb => hk a (hm.1 ha) b (hm.1 hb)) h
  simp only [List.map_id] at h1
  exact ⟨fun k => by rw [← hm, h1, hm], h2⟩

theorem nameKey_inj {a b : Name} (h : nameKey a = nameKey b) : a = b :=
  (nameKey_prefixFree a b [] [] (by simpa using h)).1

/-- **A level's key parses**: two equal, the conditions' keys each ending
itself, have one flag, the same node types in order, and the same typed
facts', edges' and conditions' keys. -/
theorem levelKey_split {O o O' o' : List Name} {e e' : Bool} {ns ns' ts ts' : List Label} {es es' : List Edge}
    {ks ks' : List (List Nat)} {r r' : List Nat}
    (hks : ∀ a ∈ ks, ∀ b ∈ ks', ∀ r r', a ++ r = b ++ r' → a = b ∧ r = r')
    (h : levelKey O o e ns ts es ks ++ r = levelKey O' o' e' ns' ts' es' ks' ++ r') :
    e = e' ∧ o.map (nodeType ns) = o'.map (nodeType ns') ∧
      (∀ k, k ∈ ts.map (fun l => formNum O o l.name ++ nameKey l.type) ↔
        k ∈ ts'.map (fun l => formNum O' o' l.name ++ nameKey l.type)) ∧
      (∀ k, k ∈ es.map (formEdgeKey (formNum O o)) ↔ k ∈ es'.map (formEdgeKey (formNum O' o'))) ∧
      (∀ k, k ∈ ks ↔ k ∈ ks') ∧ r = r' := by
  simp only [levelKey, List.cons_append, List.append_assoc, List.cons.injEq] at h
  obtain ⟨he, h⟩ := h
  obtain ⟨h1, h⟩ := listKey_split (k := fun x => nameKey (nodeType ns x)) (k' := fun x => nameKey (nodeType ns' x))
    (fun a _ b _ r r' h => by obtain ⟨e, rfl⟩ := nameKey_prefixFree _ _ _ _ h; exact ⟨by rw [e], rfl⟩) h
  obtain ⟨h2, h⟩ := setKey_split (fun a ha b hb r r' h => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨l', -, rfl⟩ := List.mem_map.1 hb
    simp only [List.append_assoc] at h
    obtain ⟨h1, h⟩ := formNum_split h
    obtain ⟨h2, rfl⟩ := nameKey_prefixFree _ _ _ _ h
    exact ⟨by rw [h1, h2], rfl⟩) h
  obtain ⟨h3, h⟩ := setKey_split (fun a ha b hb r r' h => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨d', -, rfl⟩ := List.mem_map.1 hb
    exact formEdgeKey_split h) h
  obtain ⟨h4, h⟩ := setKey_split hks h
  refine ⟨by cases e <;> cases e' <;> simp_all, ?_, h2, h3, h4, h⟩
  have : (o.map (nodeType ns)).map nameKey = (o'.map (nodeType ns')).map nameKey := by
    simpa only [List.map_map, Function.comp_def] using h1
  exact (List.map_inj_right fun _ _ => nameKey_inj).1 this

/-- The target cell of a form's search inside the labels `O`. -/
abbrev Form.cell (O : List Name) (F : Form) (p r : List Name) : List Name := targetCell (formGraph O F p).colours r

/-- The invariant of a node of a form's search. -/
abbrev Form.inv (O : List Name) (F : Form) (p : List Name) : List Nat := (formGraph O F p).invariant

/-- The key of a leaf of a form's search: its level's key, each condition's
its canonical key inside `O` and the leaf. -/
def Form.leafKey (O : List Name) : Form → List Name → List Nat
  | .mk e ns ts es cs, o => levelKey O o e ns ts es (cs.map fun c => (c.canon (O ++ o)).2)

theorem formCell_sub (O : List Name) (F : Form) : ∀ p r u, u ∈ F.cell O p r → u ∈ r :=
  fun _ _ _ h => (mem_targetCell.1 h).1

theorem formCell_ne (O : List Name) (F : Form) : ∀ p r, r ≠ [] → F.cell O p r ≠ [] :=
  fun _ _ h => targetCell_ne_nil h

/-- A form's canonical order and key are those of `canonicalLeaf` on its search. -/
theorem Form.canon_search (O : List Name) (F : Form) :
    F.canon O = (canonicalLeaf (F.cell O) (F.inv O) (F.leafKey O) (F.nodes.map (·.name))).getD
      (F.nodes.map (·.name), F.leafKey O (F.nodes.map (·.name))) := by
  obtain ⟨e, ns, ts, es, cs⟩ := F
  rw [Form.canon]
  simp only [Form.nodes, List.map_attach_eq_pmap, List.pmap_eq_map]
  split <;> rename_i h <;> rw [show canonicalLeaf (Form.cell O (.mk e ns ts es cs)) (Form.inv O (.mk e ns ts es cs))
    (Form.leafKey O (.mk e ns ts es cs)) (ns.map (·.name)) = _ from h] <;> rfl

/-- **A form's canonical order and key**: its canonical order is a leaf of
its search, and its key is that leaf's (`fullKey`). -/
theorem Form.canon_eq (O : List Name) (F : Form) :
    ∃ o, Chosen (F.cell O) [] (F.nodes.map (·.name)) o ∧ F.canon O = (o, fullKey (F.inv O) (F.leafKey O) o) := by
  obtain ⟨o, h, ho⟩ := canonicalLeaf_found (inv := F.inv O) (key := F.leafKey O) (formCell_sub O F)
    (formCell_ne O F) (F.nodes.map (·.name))
  exact ⟨o, ho, by rw [Form.canon_search, h]; rfl⟩

/-- Two canonical keys alike: the canonical orders' leaf keys are alike. -/
theorem canon_leafKey {F G : Form} {O O' : List Name} (h : (F.canon O).2 = (G.canon O').2) :
    F.leafKey O (F.canon O).1 = G.leafKey O' (G.canon O').1 := by
  obtain ⟨o, -, hF⟩ := Form.canon_eq O F
  obtain ⟨o', -, hG⟩ := Form.canon_eq O' G
  rw [hF, hG] at h ⊢
  simpa using fullKey_split (r := []) (r' := []) (fun a b r r' => CGraph.invariant_delim _ _ r r')
    (by simpa using h)

/-- **A canonical key ends itself**. -/
theorem canonKey_split : ∀ (F G : Form) (O O' : List Name) (r r' : List Nat),
    (F.canon O).2 ++ r = (G.canon O').2 ++ r' → r = r'
  | .mk e ns ts es cs, .mk e' ns' ts' es' cs', O, O', r, r', h => by
    obtain ⟨o, -, hF⟩ := Form.canon_eq O (.mk e ns ts es cs)
    obtain ⟨o', -, hG⟩ := Form.canon_eq O' (.mk e' ns' ts' es' cs')
    rw [hF, hG] at h
    have h := fullKey_split (fun a b r r' => CGraph.invariant_delim _ _ r r') h
    refine (levelKey_split (fun a ha b hb r r' h => ?_) h).2.2.2.2.2
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 hb
    have := canonKey_split c c' _ _ r r' h
    exact ⟨List.append_cancel_right (this ▸ h), this⟩
termination_by F => sizeOf F
decreasing_by have := List.sizeOf_lt_of_mem hc; simp; omega

/-- **A leaf's key parses**: two leaves of one key have one flag, the same
node types in order, and the same typed facts', edges' and conditions' keys. -/
theorem leaf_parse {e e' : Bool} {ns ns' ts ts' : List Label} {es es' : List Edge} {cs cs' : List Form}
    {O O' o o' : List Name} (h : Form.leafKey O (.mk e ns ts es cs) o = Form.leafKey O' (.mk e' ns' ts' es' cs') o') :
    e = e' ∧ o.map (nodeType ns) = o'.map (nodeType ns') ∧
      (∀ k, k ∈ ts.map (fun l => formNum O o l.name ++ nameKey l.type) ↔
        k ∈ ts'.map (fun l => formNum O' o' l.name ++ nameKey l.type)) ∧
      (∀ k, k ∈ es.map (formEdgeKey (formNum O o)) ↔ k ∈ es'.map (formEdgeKey (formNum O' o'))) ∧
      (∀ k, k ∈ cs.map (fun c => (c.canon (O ++ o)).2) ↔ k ∈ cs'.map (fun c => (c.canon (O' ++ o')).2)) := by
  obtain ⟨he, ht, hT, hE, hK, -⟩ := levelKey_split (r := []) (r' := [])
      (ks := cs.map fun c => (c.canon (O ++ o)).2) (ks' := cs'.map fun c => (c.canon (O' ++ o')).2)
      (fun a ha b hb r r' h => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 hb
    have := canonKey_split c c' _ _ r r' h
    exact ⟨List.append_cancel_right (this ▸ h), this⟩) (by simpa [Form.leafKey] using h)
  exact ⟨he, ht, hT, hE, hK⟩

/-! ## Pairs by place -/

theorem alignWith_cons (a b : Name) (as bs : List Name) (x : Name) :
    alignWith (b :: bs) (a :: as) x = if a = x then b else alignWith bs as x := by
  simp only [alignWith, indexIn]
  by_cases h : a = x
  · simp [h]
  · simp only [beq_iff_eq, h, ↓reduceIte]
    cases indexIn x as <;> simp

/-- Two names at one place of two lists are paired by their zip. -/
theorem zip_of_indexIn {x x' : Name} : ∀ {o o' : List Name} {i : Nat},
    indexIn x o = some i → indexIn x' o' = some i → (x, x') ∈ o.zip o'
  | [], _, _, h, _ => by simp [indexIn] at h
  | _ :: _, [], _, _, h => by simp [indexIn] at h
  | a :: as, b :: bs, i, h, h' => by
    simp only [indexIn, beq_iff_eq] at h h'
    split at h <;> split at h'
    · subst_vars; exact .head _
    · obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 h'; simp at h
    · obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp at h'
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨k, hk, e⟩ := Option.map_eq_some_iff.1 h'
      obtain rfl : k = j := by omega
      exact .tail _ (zip_of_indexIn hj hk)

theorem mem_zip_swap {a b : Name} : ∀ {l l' : List Name}, (a, b) ∈ l.zip l' → (b, a) ∈ l'.zip l
  | [], _, h | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .head _
    · exact .tail _ (mem_zip_swap h)

/-- In an order without repetition, the zip pairs each name with the one its
place aligns it with. -/
theorem mem_zip_iff_align : ∀ {o o' : List Name}, o.Nodup → o.length = o'.length →
    ∀ x y, (x, y) ∈ o.zip o' ↔ x ∈ o ∧ y = alignWith o' o x
  | [], [], _, _, _, _ => by simp
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by simp at h
  | a :: as, b :: bs, hnd, hl, x, y => by
    rw [List.zip_cons_cons, List.mem_cons, mem_zip_iff_align (List.nodup_cons.1 hnd).2 (by simpa using hl),
      alignWith_cons, List.mem_cons]
    by_cases h : a = x
    · subst h
      simp only [↓reduceIte, Prod.mk.injEq, true_and, true_or]
      exact ⟨fun h => h.elim id fun ⟨h', _⟩ => absurd h' (List.nodup_cons.1 hnd).1, .inl⟩
    · simp only [h, ↓reduceIte, Prod.mk.injEq, false_and, false_or, Ne.symm h]

/-- How a level's key writes a label in scope says where it is: two labels
written alike are at one place of the nodes' orders or of the outer labels. -/
theorem formNum_rel {O o O' o' : List Name} {x x' : Name} (h : formNum O o x = formNum O' o' x')
    (hx : x ∈ o ∨ x ∈ O) : (x, x') ∈ o.zip o' ++ O.zip O' := by
  unfold formNum at h
  cases h1 : indexIn x o <;> cases h2 : indexIn x' o' <;> cases h3 : indexIn x O <;> cases h4 : indexIn x' O' <;>
    simp only [h1, h2, h3, h4, List.cons.injEq, reduceCtorEq, false_and, true_and, and_true] at h
  all_goals first
    | exact List.mem_append_left _ (zip_of_indexIn h1 (h ▸ h2))
    | exact List.mem_append_right _ (zip_of_indexIn h3 (h ▸ h4))
    | (exfalso; rcases hx with hx | hx
       · obtain ⟨i, hi⟩ := mem_iff_indexIn.1 hx; simp_all
       · obtain ⟨i, hi⟩ := mem_iff_indexIn.1 hx; simp_all)
    | skip

/-- The same, from the other side. -/
theorem formNum_rel' {O o O' o' : List Name} {x x' : Name} (h : formNum O o x = formNum O' o' x')
    (hx : x' ∈ o' ∨ x' ∈ O') : (x, x') ∈ o.zip o' ++ O.zip O' := by
  rcases List.mem_append.1 (formNum_rel h.symm hx) with h | h
  · exact List.mem_append_left _ (mem_zip_swap h)
  · exact List.mem_append_right _ (mem_zip_swap h)

/-! ## Equivalence reads only which pairs a correspondence holds -/

theorem sameUnder_congr {α β : Type} {r r' : α → β → Bool} {xs : List α} {ys : List β}
    (h : ∀ x ∈ xs, ∀ y ∈ ys, r x y = r' x y) : sameUnder r xs ys = sameUnder r' xs ys := by
  rw [Bool.eq_iff_iff]
  simp only [sameUnder, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => let ⟨y, hy, e⟩ := h1 x hx; ⟨y, hy, h x hx y hy ▸ e⟩,
      fun y hy => let ⟨x, hx, e⟩ := h2 y hy; ⟨x, hx, h x hx y hy ▸ e⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => let ⟨y, hy, e⟩ := h1 x hx; ⟨y, hy, (h x hx y hy).symm ▸ e⟩,
      fun y hy => let ⟨x, hx, e⟩ := h2 y hy; ⟨x, hx, (h x hx y hy).symm ▸ e⟩⟩

theorem fresh_congr {lam π π' : List (Name × Name)} (h : ∀ p, p ∈ π ↔ p ∈ π') : fresh lam π = fresh lam π' := by
  rw [Bool.eq_iff_iff, fresh_iff, fresh_iff]; simp only [h]

/-- Two correspondences that hold the same pairs relate the same forms. -/
theorem Form.equiv_congr : ∀ (F G : Form) {π π' : List (Name × Name)}, (∀ p, p ∈ π ↔ p ∈ π') →
    F.equiv π G = F.equiv π' G
  | .mk e ns ts es cs, .mk e' ns' ts' es' cs', π, π', h => by
    have hr : ∀ a b, related π a b = related π' a b := fun a b => by
      rw [related, related, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, h]
    have hl : labelRelated π = labelRelated π' := by funext l l'; simp only [labelRelated, hr]
    have he : edgeRelated π = edgeRelated π' := by funext d d'; simp only [edgeRelated, hr]
    have hc : ∀ c ∈ cs, ∀ c' ∈ cs',
        ((bijections c.nodes c'.nodes).any fun lam => fresh lam π && c.equiv (lam ++ π) c') =
          ((bijections c.nodes c'.nodes).any fun lam => fresh lam π' && c.equiv (lam ++ π') c') := by
      intro c hc c' _
      congr 1; funext lam
      rw [fresh_congr h, Form.equiv_congr c c' (π := lam ++ π) (π' := lam ++ π') fun p => by simp only [List.mem_append, h]]
    rw [Bool.eq_iff_iff, Form.equiv_mk, Form.equiv_mk, hl, he, sameUnder_congr hc]
termination_by F => sizeOf F
decreasing_by have := List.sizeOf_lt_of_mem hc; simp; omega

/-- Closedness reads only which names `N` holds. -/
theorem Form.closed_congr : ∀ (F : Form) {N N' : List Name}, (∀ x, x ∈ N ↔ x ∈ N') → F.Closed N → F.Closed N'
  | .mk e ns ts es cs, N, N', h, hc => by
    obtain ⟨hl, he, hcs⟩ := Form.closed_mk.1 hc
    refine Form.closed_mk.2 ⟨fun l hl' => (h _).1 (hl l hl'), fun d hd => ⟨(h _).1 (he d hd).1, (h _).1 (he d hd).2⟩,
      fun c hc' => ?_⟩
    obtain ⟨hnd, hnew, hcl⟩ := hcs c hc'
    exact ⟨hnd, fun l hl' hN => hnew l hl' ((h _).2 hN),
      Form.closed_congr c (fun x => by simp only [List.mem_append, h]) hcl⟩
termination_by F => sizeOf F
decreasing_by have := List.sizeOf_lt_of_mem hc'; simp; omega

/-! ## Bijections -/

/-- A map of `xs`'s names onto `ys`'s, keeping types and taking no two names
to one, is one of the bijections. -/
theorem map_mem_bijections (f : Name → Name) : ∀ {xs ys : List Label}, (xs.map (·.name)).Nodup →
    (ys.map (·.name)).Nodup →
    ys.length = xs.length → (∀ a ∈ xs, ∀ b ∈ xs, f a.name = f b.name → a = b) →
    (∀ x ∈ xs, ∃ y ∈ ys, y.name = f x.name ∧ y.type = x.type) →
    xs.map (fun l => (l.name, f l.name)) ∈ bijections xs ys
  | [], [], _, _, _, _, _ => by simp [bijections]
  | [], _ :: _, _, _, h, _, _ => by simp at h
  | x :: xs, ys, hxs, hnd, hl, hinj, hy => by
    obtain ⟨y, hy0, hyn, hyt⟩ := hy x (.head _)
    simp only [bijections, List.map_cons, List.mem_flatMap, List.mem_map, List.mem_eraseDups, List.mem_filter]
    refine ⟨y, ⟨hy0, by simp [hyt]⟩, _, map_mem_bijections f (List.nodup_cons.1 (by simpa using hxs)).2 ?_ ?_
      (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))
      (fun z hz => ?_), by rw [hyn]⟩
    · exact (List.Sublist.map _ (List.erase_sublist)).nodup hnd
    · rw [List.length_erase_of_mem hy0]; simp [hl]
    · obtain ⟨y', hy', hyn', hyt'⟩ := hy z (.tail _ hz)
      refine ⟨y', (List.mem_erase_of_ne fun e => ?_).2 hy', hyn', hyt'⟩
      subst e
      have := hinj z (.tail _ hz) x (.head _) (hyn'.symm.trans hyn)
      subst this
      exact (List.nodup_cons.1 (by simpa using hxs)).1 (List.mem_map_of_mem hz)

/-! ## One key, one form -/

theorem nodeType_of_mem {ns : List Label} (hnd : (ns.map (·.name)).Nodup) {l : Label} (hl : l ∈ ns) :
    nodeType ns l.name = l.type := by
  unfold nodeType
  cases hf : ns.find? (·.name == l.name) with
  | none => exact absurd (List.find?_eq_none.1 hf l hl) (by simp)
  | some l₀ =>
    have h₀ := List.mem_of_find?_eq_some hf
    have hn : l₀.name = l.name := by simpa using List.find?_some hf
    simp [inj_of_nodup_map hnd h₀ hl hn]

theorem zip_map_eq {f g : Name → Name} : ∀ {o o' : List Name}, o.map f = o'.map g →
    ∀ {x y : Name}, (x, y) ∈ o.zip o' → f x = g y
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h => by simp at h
  | a :: as, b :: bs, h, x, y, hm => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hm with hm | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm; exact h.1
    · exact zip_map_eq h.2 hm

/-- An order aligned onto another of its length, without repetition, is that
other order. -/
theorem map_alignWith : ∀ {o o' : List Name}, o.Nodup → o.length = o'.length → o.map (alignWith o' o) = o'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h
  | a :: as, b :: bs, hnd, hl => by
    rw [List.map_cons, alignWith_cons, ite_eq_left rfl, List.map_congr_left (g := alignWith bs as) fun x hx =>
      (alignWith_cons ..).trans (ite_eq_right fun e : a = x => (List.nodup_cons.1 hnd).1 (e ▸ hx))]
    congr 1
    exact map_alignWith (List.nodup_cons.1 hnd).2 (by simpa using hl)

/-- Nodes paired by their places in two orders of them: the pairs are the
orders' zip, and they take the first nodes onto the second. -/
theorem aligned_pairs {ns ns' : List Label} {o o' : List Name} (hp : o.Perm (ns.map (·.name)))
    (hp' : o'.Perm (ns'.map (·.name))) (hnd : (ns.map (·.name)).Nodup) (hl : o.length = o'.length) :
    (∀ p, p ∈ ns.map (fun l => (l.name, alignWith o' o l.name)) ↔ p ∈ o.zip o') ∧
      ((ns.map (fun l => (l.name, alignWith o' o l.name))).map (·.2)).Perm (ns'.map (·.name)) := by
  have hno := hp.nodup_iff.2 hnd
  refine ⟨fun ⟨x, y⟩ => ?_, ?_⟩
  · rw [mem_zip_iff_align hno hl, hp.mem_iff]
    simp only [List.mem_map, Prod.mk.injEq]
    exact ⟨fun ⟨l, hl, e1, e2⟩ => ⟨⟨l, hl, e1⟩, e1 ▸ e2.symm⟩, fun ⟨⟨l, hl, e1⟩, e2⟩ => ⟨l, hl, e1, e1 ▸ e2.symm⟩⟩
  · have : (ns.map (fun l => (l.name, alignWith o' o l.name))).map (·.2) = (ns.map (·.name)).map (alignWith o' o) := by
      simp [List.map_map, Function.comp_def]
    rw [this]
    exact ((hp.symm.map _).trans (by rw [map_alignWith hno hl])).trans hp'

/-- A form whose nodes are named once, none of them a label of `O`, and which
is closed over its nodes and `O`: the forms a canonical key is taken of. -/
def Form.Wf (O : List Name) (F : Form) : Prop :=
  (F.nodes.map (·.name)).Nodup ∧ (∀ l ∈ F.nodes, l.name ∉ O) ∧ F.Closed (F.nodes.map (·.name) ++ O)

theorem Form.canon_perm (O : List Name) (F : Form) (hnd : (F.nodes.map (·.name)).Nodup) :
    (F.canon O).1.Perm (F.nodes.map (·.name)) := by
  obtain ⟨o, ho, h⟩ := Form.canon_eq O F
  rw [h]
  exact ho.perm (formCell_sub _ _) (List.Perm.refl _) hnd

/-- Two leaves of one key pair each node of the first, by place, with a node
of the second of its type. -/
theorem leaf_types {F G : Form} {O O' o o' : List Name} (hnd : (F.nodes.map (·.name)).Nodup)
    (hnd' : (G.nodes.map (·.name)).Nodup) (hp : o.Perm (F.nodes.map (·.name))) (hp' : o'.Perm (G.nodes.map (·.name)))
    (h : F.leafKey O o = G.leafKey O' o') :
    o.length = o'.length ∧ ∀ l ∈ F.nodes, ∃ l' ∈ G.nodes, (l.name, l'.name) ∈ o.zip o' ∧ l.type = l'.type := by
  obtain ⟨e, ns, ts, es, cs⟩ := F
  obtain ⟨e', ns', ts', es', cs'⟩ := G
  obtain ⟨-, ht, -⟩ := leaf_parse h
  have hl : o.length = o'.length := by simpa using congrArg List.length ht
  refine ⟨hl, fun l hlm => ?_⟩
  have hz := (mem_zip_iff_align (hp.nodup_iff.2 hnd) hl _ _).2 ⟨hp.mem_iff.2 (List.mem_map_of_mem hlm), rfl⟩
  obtain ⟨l', hl', he⟩ := List.mem_map.1 (hp'.mem_iff.1 (List.of_mem_zip hz).2)
  refine ⟨l', hl', he ▸ hz, ?_⟩
  exact (nodeType_of_mem hnd hlm).symm.trans ((zip_map_eq ht (he ▸ hz)).trans (nodeType_of_mem hnd' hl'))

/-- An edge keyed alike under two numberings, its ends or the other's in
scope, is related by the pairs the numberings give. -/
theorem edgeRelated_of_key {O o O' o' : List Name} {d d' : Edge}
    (h : formEdgeKey (formNum O o) d = formEdgeKey (formNum O' o') d')
    (hs : ((d.1 ∈ o ∨ d.1 ∈ O) ∧ (d.2.labelRight ∈ o ∨ d.2.labelRight ∈ O)) ∨
      ((d'.1 ∈ o' ∨ d'.1 ∈ O') ∧ (d'.2.labelRight ∈ o' ∨ d'.2.labelRight ∈ O'))) :
    edgeRelated (o.zip o' ++ O.zip O') d d' = true := by
  have rel : ∀ {x x'}, formNum O o x = formNum O' o' x' → (x = d.1 ∨ x = d.2.labelRight) →
      (x' = d'.1 ∨ x' = d'.2.labelRight) → related (o.zip o' ++ O.zip O') x x' = true := by
    intro x x' hx h1 h2
    rw [related, List.contains_iff_mem]
    rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact formNum_rel hx (h1.elim (· ▸ h3) (· ▸ h4))
    · exact formNum_rel' hx (h2.elim (· ▸ h3) (· ▸ h4))
  rcases formEdgeKey_cases (formNum O o) d with h1 | h1 <;>
    rcases formEdgeKey_cases (formNum O' o') d' with h2 | h2 <;> rw [h1, h2] at h <;>
    obtain ⟨ha, hL, hR, hb, -⟩ := edgeShape_split (r := []) (r' := [])
      (by simp only [List.append_nil]; exact h)
  · simp [edgeRelated, rel ha (.inl rfl) (.inl rfl), rel hb (.inr rfl) (.inr rfl), hL, hR]
  · simp [edgeRelated, rel ha (.inl rfl) (.inr rfl), rel hb (.inr rfl) (.inl rfl), hL, hR]
  · simp [edgeRelated, rel ha (.inr rfl) (.inl rfl), rel hb (.inl rfl) (.inr rfl), hL, hR]
  · simp [edgeRelated, rel ha (.inr rfl) (.inr rfl), rel hb (.inl rfl) (.inl rfl), hL, hR]

theorem sameUnder_of {α β : Type} {r : α → β → Bool} {xs : List α} {ys : List β}
    (h1 : ∀ x ∈ xs, ∃ y ∈ ys, r x y = true) (h2 : ∀ y ∈ ys, ∃ x ∈ xs, r x y = true) : sameUnder r xs ys = true := by
  simp only [sameUnder, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  exact ⟨h1, h2⟩

theorem labelRelated_iff {π : List (Name × Name)} {l l' : Label} :
    labelRelated π l l' = true ↔ (l.name, l'.name) ∈ π ∧ l.type = l'.type := by
  simp [labelRelated, related]

/-- Two canonical orders of one key pair each node with one of its type. -/
theorem canon_types {F G : Form} {O O' : List Name} (hnd : (F.nodes.map (·.name)).Nodup)
    (hnd' : (G.nodes.map (·.name)).Nodup) (h : (F.canon O).2 = (G.canon O').2) :
    (F.canon O).1.length = (G.canon O').1.length ∧
      ∀ l ∈ F.nodes, ∃ l' ∈ G.nodes, (l.name, l'.name) ∈ (F.canon O).1.zip (G.canon O').1 ∧ l.type = l'.type :=
  leaf_types hnd hnd' (F.canon_perm O hnd) (G.canon_perm O' hnd') (canon_leafKey h)

/-- A condition of a form well formed inside `O`, the form's nodes `N` in the
order `o`, is well formed inside `O ++ o`. -/
theorem Form.wf_cond {O o N : List Name} {c : Form} (hp : ∀ x, x ∈ o ↔ x ∈ N)
    (h : (c.nodes.map (·.name)).Nodup ∧ (∀ l ∈ c.nodes, l.name ∉ N ++ O) ∧ c.Closed (c.nodes.map (·.name) ++ (N ++ O))) :
    c.Wf (O ++ o) := by
  have hm : ∀ x, x ∈ N ++ O ↔ x ∈ O ++ o := fun x => by simp only [List.mem_append, hp]; exact or_comm
  exact ⟨h.1, fun l hl hO => h.2.1 l hl ((hm _).2 hO),
    Form.closed_congr c (fun x => by simp only [List.mem_append] at hm ⊢; rw [hm]) h.2.2⟩

/-- **The pairing by canonical places**: if the canonical orders, paired by
place, relate two well-formed forms of one key, so do the nodes of the first
paired with their places' nodes of the second (`alignedEquiv`'s pairing),
which is a bijection of the nodes, new to the labels around them. -/
theorem aligned_of_equiv {F G : Form} {O O' : List Name} (hF : F.Wf O) (hG : G.Wf O')
    (hk : (F.canon O).2 = (G.canon O').2)
    (h : F.equiv ((F.canon O).1.zip (G.canon O').1 ++ O.zip O') G = true) :
    let lam := F.nodes.map fun l => (l.name, alignWith (G.canon O').1 (F.canon O).1 l.name)
    (lam.map (·.2)).Perm (G.nodes.map (·.name)) ∧ fresh lam (O.zip O') = true ∧
      F.equiv (lam ++ O.zip O') G = true := by
  intro lam
  have hp := F.canon_perm O hF.1
  have hp' := G.canon_perm O' hG.1
  obtain ⟨hmem, hperm⟩ := aligned_pairs hp hp' hF.1 (canon_types hF.1 hG.1 hk).1
  refine ⟨hperm, fresh_iff.2 ⟨by simpa [lam, List.map_map, Function.comp_def] using hF.1,
    hperm.nodup_iff.2 hG.1, fun p hpl q hq => ?_⟩,
    by rwa [Form.equiv_congr F G (π' := (F.canon O).1.zip (G.canon O').1 ++ O.zip O') fun p => by
      simp only [List.mem_append]; exact or_congr_left (hmem p)]⟩
  obtain ⟨h1, h2⟩ := List.of_mem_zip ((hmem p).1 hpl)
  obtain ⟨l, hl, e1⟩ := List.mem_map.1 (hp.mem_iff.1 h1)
  obtain ⟨l', hl', e2⟩ := List.mem_map.1 (hp'.mem_iff.1 h2)
  obtain ⟨q1, q2⟩ := List.of_mem_zip hq
  exact ⟨fun e => hF.2.1 l hl (by rw [e1, e]; exact q1), fun e => hG.2.1 l' hl' (by rw [e2, e]; exact q2)⟩

/-- The pairing by canonical places is one of the bijections of the nodes. -/
theorem aligned_mem_bijections {F G : Form} {O O' : List Name} (hnd : (F.nodes.map (·.name)).Nodup)
    (hnd' : (G.nodes.map (·.name)).Nodup) (hk : (F.canon O).2 = (G.canon O').2) :
    F.nodes.map (fun l => (l.name, alignWith (G.canon O').1 (F.canon O).1 l.name)) ∈ bijections F.nodes G.nodes := by
  have hp := F.canon_perm O hnd
  obtain ⟨hl, hty⟩ := canon_types hnd hnd' hk
  have hperm := (aligned_pairs hp (G.canon_perm O' hnd') hnd hl).2
  simp only [List.map_map, Function.comp_def] at hperm
  refine map_mem_bijections _ hnd hnd' (by simpa using hperm.length_eq.symm)
    (fun a ha b hb hab => inj_of_nodup_map (hperm.nodup_iff.2 hnd') ha hb hab) fun x hx => ?_
  obtain ⟨l', hl', hz, hty⟩ := hty x hx
  exact ⟨l', hl', ((mem_zip_iff_align (hp.nodup_iff.2 hnd) hl _ _).1 hz).2, hty.symm⟩

/-- **One leaf key, one form**, for the forms around which `O` and `O'` are
the labels, paired by place: two leaves of one key, paired by place too,
relate them. -/
theorem leaf_sound : ∀ (F G : Form) (O O' o o' : List Name), F.Wf O → G.Wf O' → O.length = O'.length →
    o.Perm (F.nodes.map (·.name)) → o'.Perm (G.nodes.map (·.name)) → F.leafKey O o = G.leafKey O' o' →
    F.equiv (o.zip o' ++ O.zip O') G = true
  | .mk e ns ts es cs, .mk e' ns' ts' es' cs', O, O', o, o', ⟨hnd, _, hcl⟩, ⟨hnd', _, hcl'⟩, hlO, hp, hp', h => by
    obtain ⟨hl, hty⟩ := leaf_types hnd hnd' hp hp' h
    obtain ⟨-, hty'⟩ := leaf_types hnd' hnd hp' hp h.symm
    obtain ⟨he, -, hT, hE, hK⟩ := leaf_parse h
    obtain ⟨hcl1, hcl2, hcl3⟩ := Form.closed_mk.1 hcl
    obtain ⟨hcl1', hcl2', hcl3'⟩ := Form.closed_mk.1 hcl'
    -- in scope: a node or an outer label
    have sc : ∀ x, x ∈ ns.map (·.name) ++ O → x ∈ o ∨ x ∈ O := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact .inl (hp.mem_iff.2 hx)
      · exact .inr hx
    have sc' : ∀ x, x ∈ ns'.map (·.name) ++ O' → x ∈ o' ∨ x ∈ O' := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact .inl (hp'.mem_iff.2 hx)
      · exact .inr hx
    -- conditions
    have nest : ∀ c ∈ cs, ∀ c' ∈ cs', (c.canon (O ++ o)).2 = (c'.canon (O' ++ o')).2 →
        ∃ lam ∈ bijections c.nodes c'.nodes, fresh lam (o.zip o' ++ O.zip O') = true ∧
          c.equiv (lam ++ (o.zip o' ++ O.zip O')) c' = true := by
      intro c hc c' hc' hk
      have wf := Form.wf_cond (fun _ => hp.mem_iff) (hcl3 c hc)
      have wf' := Form.wf_cond (fun _ => hp'.mem_iff) (hcl3' c' hc')
      have memb : ∀ p, p ∈ o.zip o' ++ O.zip O' ↔ p ∈ (O ++ o).zip (O' ++ o') := fun p => by
        rw [List.zip_append hlO, List.mem_append, List.mem_append, or_comm]
      obtain ⟨-, hf, hq⟩ := aligned_of_equiv wf wf' hk
        (leaf_sound c c' (O ++ o) (O' ++ o') _ _ wf wf' (by simp [hlO, hl]) (c.canon_perm _ wf.1)
          (c'.canon_perm _ wf'.1) (canon_leafKey hk))
      refine ⟨_, aligned_mem_bijections wf.1 wf'.1 hk, by rwa [fresh_congr memb], ?_⟩
      rwa [Form.equiv_congr c c' (π' := c.nodes.map (fun l => (l.name,
        alignWith (c'.canon (O' ++ o')).1 (c.canon (O ++ o)).1 l.name)) ++ (O ++ o).zip (O' ++ o')) fun p => by
          simp only [List.mem_append, memb]]
    refine Form.equiv_mk.2 ⟨he, sameUnder_of (fun l hl => ?_) (fun l' hl' => ?_),
      sameUnder_of (fun l hl => ?_) (fun l' hl' => ?_), sameUnder_of (fun d hd => ?_) (fun d' hd' => ?_),
      sameUnder_of (fun c hc => ?_) (fun c' hc' => ?_)⟩
    · obtain ⟨l', hl', hz, ht⟩ := hty l hl
      exact ⟨l', hl', labelRelated_iff.2 ⟨List.mem_append_left _ hz, ht⟩⟩
    · obtain ⟨l, hl, hz, ht⟩ := hty' l' hl'
      exact ⟨l, hl, labelRelated_iff.2 ⟨List.mem_append_left _ (mem_zip_swap hz), ht.symm⟩⟩
    · obtain ⟨l', hl', hk⟩ := List.mem_map.1 ((hT _).1 (List.mem_map_of_mem hl))
      obtain ⟨h1, h2⟩ := formNum_split hk.symm
      exact ⟨l', hl', labelRelated_iff.2 ⟨formNum_rel h1 (sc _ (hcl1 l (List.mem_append_right _ hl))),
        nameKey_inj h2⟩⟩
    · obtain ⟨l, hl, hk⟩ := List.mem_map.1 ((hT _).2 (List.mem_map_of_mem hl'))
      obtain ⟨h1, h2⟩ := formNum_split hk
      exact ⟨l, hl, labelRelated_iff.2 ⟨formNum_rel' h1 (sc' _ (hcl1' l' (List.mem_append_right _ hl'))),
        nameKey_inj h2⟩⟩
    · obtain ⟨d', hd', hk⟩ := List.mem_map.1 ((hE _).1 (List.mem_map_of_mem hd))
      exact ⟨d', hd', edgeRelated_of_key hk.symm (.inl ⟨sc _ (hcl2 d hd).1, sc _ (hcl2 d hd).2⟩)⟩
    · obtain ⟨d, hd, hk⟩ := List.mem_map.1 ((hE _).2 (List.mem_map_of_mem hd'))
      exact ⟨d, hd, edgeRelated_of_key hk (.inr ⟨sc' _ (hcl2' d' hd').1, sc' _ (hcl2' d' hd').2⟩)⟩
    · obtain ⟨c', hc', hk⟩ := List.mem_map.1 ((hK _).1 (List.mem_map_of_mem (f := fun c => (c.canon (O ++ o)).2) hc))
      obtain ⟨lam, hb, hf, hq⟩ := nest c hc c' hc' hk.symm
      exact ⟨c', hc', List.any_eq_true.2 ⟨lam, hb, by rw [hf, hq]; rfl⟩⟩
    · obtain ⟨c, hc, hk⟩ := List.mem_map.1 ((hK _).2 (List.mem_map_of_mem (f := fun c => (c.canon (O' ++ o')).2) hc'))
      obtain ⟨lam, hb, hf, hq⟩ := nest c hc c' hc' hk
      exact ⟨c, hc, List.any_eq_true.2 ⟨lam, hb, by rw [hf, hq]; rfl⟩⟩
termination_by F => sizeOf F
decreasing_by have := List.sizeOf_lt_of_mem hc; simp; omega

/-- **One key, one form**, for the forms around which `O` and `O'` are the
labels, paired by place: the canonical orders, paired by place too, relate
them. -/
theorem canon_sound (F G : Form) (O O' : List Name) (hF : F.Wf O) (hG : G.Wf O') (hlO : O.length = O'.length)
    (h : (F.canon O).2 = (G.canon O').2) : F.equiv ((F.canon O).1.zip (G.canon O').1 ++ O.zip O') G = true :=
  leaf_sound F G O O' _ _ hF hG hlO (F.canon_perm O hF.1) (G.canon_perm O' hG.1) (canon_leafKey h)

/-- A canonical specification's form is well formed inside its used givens,
in any order. -/
theorem Specification.form_wf {s : Specification} (hc : s.canonical = true) {O : List Name}
    (hO : O.Perm (s.usedGiven.map (·.name))) : s.form.Wf O := by
  obtain ⟨-, hd, hsc⟩ := canonical_spec hc
  have hnodes : s.form.nodes = levelFacts id s.usedGiven s.matchList true := by
    simp only [Specification.form]; rw [levelForm]; rfl
  refine ⟨by simpa [hnodes] using levelNodes_nodup (rep := id) hd, fun l hl hl' => hd.2 l.name
    ((names_sublist _).subset (levelNodes_names (List.mem_map_of_mem (hnodes ▸ hl)))) (hO.mem_iff.1 hl'), ?_⟩
  rw [hnodes]
  exact Form.closed_congr _ (fun x => by simp only [List.mem_append, hO.mem_iff])
    (levelForm_closed s.matchList true id s.usedGiven _ hd hsc (fun z hz => hz) fun z hz => hz)

/-- **One key, one form** (`CanonKeySound`). -/
theorem canonKey_sound : CanonKeySound := by
  intro s t o o' hs ht hp hp' hty hk
  have hF := Specification.form_wf hs (hp.map (·.name))
  have hG := Specification.form_wf ht (hp'.map (·.name))
  obtain ⟨hperm, hf, hq⟩ := aligned_of_equiv hF hG hk
    (canon_sound _ _ _ _ hF hG (by simpa using congrArg List.length hty) hk)
  simp only [alignedEquiv, Bool.and_eq_true, List.isPerm_iff]
  exact ⟨⟨hperm, hf⟩, hq⟩

end JinagaSpec
