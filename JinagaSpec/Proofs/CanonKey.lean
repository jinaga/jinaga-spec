import JinagaSpec.CanonKey
import JinagaSpec.Proofs.Canonical

/-!
# A form's canonical key decides equivalence (jinaga-spec#114)

`CanonKey.lean` states the two halves; this file proves the first.

* **The key parses** (`canonKey_split`): a form's canonical key ends itself,
  and two equal keys have equal flags, equal node types in their canonical
  orders, and the same typed facts, edges and conditions' keys, each written
  under its canonical order (`levelKey_split`).
* **One key, one form** (`canon_sound`; `canonKey_sound` in `Proofs/Correspond.lean`): two forms of
  one key are equivalent under the pairing of their canonical orders, and of
  the labels around them place by place. The pairing of each condition's nodes
  by canonical place is a bijection new to the labels around it
  (`aligned_mem_bijections`, `aligned_of_equiv`), so the induction goes down
  through the bijection `Form.equiv` asks for. It holds for whichever leaf the search
  returns: it reads only that the canonical order is a leaf
  (`Form.canon_eq`, from `canonicalLeaf_found`), not that it is the least, and
  so needs no hypothesis on pruning.

`CanonKeyComplete`, the other half, is proved in `Proofs/CanonComplete.lean`,
and both are assembled for specifications in `Proofs/Correspond.lean`.
-/
namespace JinagaSpec

/-! ## Keys that end themselves -/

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

/-- How a level's key writes a node ends itself, and says the node's type
and colour. -/
theorem nodeKey_split {col col' : Name → List Nat} {ns ns' : List Label} {x x' : Name} {r r' : List Nat}
    (h : nodeKey col ns x ++ r = nodeKey col' ns' x' ++ r') :
    (nodeType ns x = nodeType ns' x' ∧ col x = col' x') ∧ r = r' := by
  simp only [nodeKey, List.append_assoc] at h
  obtain ⟨h1, h⟩ := nameKey_prefixFree _ _ _ _ h
  obtain ⟨h2, h⟩ := listKey_prefixFree (key := fun n : Nat => [n]) (fun a b r r' h => by simpa using h) _ _ _ _ h
  exact ⟨⟨h1, h2⟩, h⟩

/-- **A level's key parses**: two equal, the conditions' keys each ending
itself, have one flag, the same node types and colours in order, and the same
typed facts', edges' and conditions' keys. -/
theorem levelKey_split {O o O' o' : List Name} {col col' : Name → List Nat} {e e' : Bool} {ns ns' ts ts' : List Label}
    {es es' : List Edge} {ks ks' : List (List Nat)} {r r' : List Nat}
    (hks : ∀ a ∈ ks, ∀ b ∈ ks', ∀ r r', a ++ r = b ++ r' → a = b ∧ r = r')
    (h : levelKey O col o e ns ts es ks ++ r = levelKey O' col' o' e' ns' ts' es' ks' ++ r') :
    e = e' ∧ o.map (nodeKey col ns) = o'.map (nodeKey col' ns') ∧
      (∀ k, k ∈ ts.map (fun l => formNum O o l.name ++ nameKey l.type) ↔
        k ∈ ts'.map (fun l => formNum O' o' l.name ++ nameKey l.type)) ∧
      (∀ k, k ∈ es.map (formEdgeKey (formNum O o)) ↔ k ∈ es'.map (formEdgeKey (formNum O' o'))) ∧
      (∀ k, k ∈ ks ↔ k ∈ ks') ∧ r = r' := by
  simp only [levelKey, List.cons_append, List.append_assoc, List.cons.injEq] at h
  obtain ⟨he, h⟩ := h
  obtain ⟨h1, h⟩ := listKey_split (k := nodeKey col ns) (k' := nodeKey col' ns')
    (fun a _ b _ r r' h => by obtain ⟨⟨e1, e2⟩, rfl⟩ := nodeKey_split h; exact ⟨by simp only [nodeKey, e1, e2], rfl⟩) h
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
  exact ⟨by cases e <;> cases e' <;> simp_all, h1, h2, h3, h4, h⟩

/-- The target cell of a form's search inside the labels `O`, its nodes
coloured by `col`. -/
abbrev Form.cell (O : List Name) (F : Form) (col : Name → List Nat) (p r : List Name) : List Name :=
  (formGraph O col F).cell p r

/-- The invariant of a node of a form's search. -/
abbrev Form.inv (O : List Name) (F : Form) (col : Name → List Nat) (p : List Name) : List Nat :=
  (formGraph O col F).inv p

/-- The key of a leaf of a form's search: its level's key, each condition's
its canonical key inside `O` and the leaf. -/
def Form.leafKey (O : List Name) (col : Name → List Nat) : Form → List Name → List Nat
  | .mk e ns ts es cs, o => levelKey O col o e ns ts es (cs.map fun c => (c.canon (O ++ o)).2)

theorem formCell_sub (O : List Name) (F : Form) (col : Name → List Nat) : ∀ p r u, u ∈ F.cell O col p r → u ∈ r :=
  fun _ _ _ h => (mem_targetCell.1 h).1

theorem formCell_ne (O : List Name) (F : Form) (col : Name → List Nat) : ∀ p r, r ≠ [] → F.cell O col p r ≠ [] :=
  fun _ _ h => targetCell_ne_nil h

/-- A form's canonical order and key are those of `canonicalLeaf` on its search. -/
theorem Form.canon_search (O : List Name) (F : Form) (col : Name → List Nat) :
    F.canon O col = (canonicalLeaf (F.cell O col) (F.inv O col) (F.leafKey O col) (F.nodes.map (·.name))).getD
      (F.nodes.map (·.name), F.leafKey O col (F.nodes.map (·.name))) := by
  obtain ⟨e, ns, ts, es, cs⟩ := F
  rw [Form.canon]
  simp only [Form.nodes, List.map_attach_eq_pmap, List.pmap_eq_map]
  split <;> rename_i h <;> rw [show canonicalLeaf (Form.cell O (.mk e ns ts es cs) col) (Form.inv O (.mk e ns ts es cs) col)
    (Form.leafKey O col (.mk e ns ts es cs)) (ns.map (·.name)) = _ from h] <;> rfl

/-- **A form's canonical order and key**: its canonical order is a leaf of
its search, and its key is that leaf's (`fullKey`). -/
theorem Form.canon_eq (O : List Name) (F : Form) (col : Name → List Nat) :
    ∃ o, Chosen (F.cell O col) [] (F.nodes.map (·.name)) o ∧
      F.canon O col = (o, fullKey (F.inv O col) (F.leafKey O col) o) := by
  obtain ⟨o, h, ho⟩ := canonicalLeaf_found (inv := F.inv O col) (key := F.leafKey O col) (formCell_sub O F col)
    (formCell_ne O F col) (F.nodes.map (·.name))
  exact ⟨o, ho, by rw [Form.canon_search, h]; rfl⟩

/-- Two canonical keys alike: the canonical orders' leaf keys are alike. -/
theorem canon_leafKey {F G : Form} {O O' : List Name} {col col' : Name → List Nat}
    (h : (F.canon O col).2 = (G.canon O' col').2) :
    F.leafKey O col (F.canon O col).1 = G.leafKey O' col' (G.canon O' col').1 := by
  obtain ⟨o, -, hF⟩ := Form.canon_eq O F col
  obtain ⟨o', -, hG⟩ := Form.canon_eq O' G col'
  rw [hF, hG] at h ⊢
  simpa using fullKey_split (r := []) (r' := []) (CGraph.inv_delim _ _)
    (by simpa using h)

/-- **A canonical key ends itself**. -/
theorem canonKey_split : ∀ (F G : Form) (O O' : List Name) (col col' : Name → List Nat) (r r' : List Nat),
    (F.canon O col).2 ++ r = (G.canon O' col').2 ++ r' → r = r'
  | .mk e ns ts es cs, .mk e' ns' ts' es' cs', O, O', col, col', r, r', h => by
    obtain ⟨o, -, hF⟩ := Form.canon_eq O (.mk e ns ts es cs) col
    obtain ⟨o', -, hG⟩ := Form.canon_eq O' (.mk e' ns' ts' es' cs') col'
    rw [hF, hG] at h
    have h := fullKey_split (CGraph.inv_delim _ _) h
    refine (levelKey_split (fun a ha b hb r r' h => ?_) h).2.2.2.2.2
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 hb
    have := canonKey_split c c' _ _ _ _ r r' h
    exact ⟨List.append_cancel_right (this ▸ h), this⟩
termination_by F => sizeOf F
decreasing_by have := List.sizeOf_lt_of_mem hc; simp; omega

/-- **A leaf's key parses**: two leaves of one key have one flag, the same
node types and colours in order, and the same typed facts', edges' and
conditions' keys. -/
theorem leaf_parse {e e' : Bool} {ns ns' ts ts' : List Label} {es es' : List Edge} {cs cs' : List Form}
    {O O' o o' : List Name} {col col' : Name → List Nat}
    (h : Form.leafKey O col (.mk e ns ts es cs) o = Form.leafKey O' col' (.mk e' ns' ts' es' cs') o') :
    e = e' ∧ o.map (nodeKey col ns) = o'.map (nodeKey col' ns') ∧
      (∀ k, k ∈ ts.map (fun l => formNum O o l.name ++ nameKey l.type) ↔
        k ∈ ts'.map (fun l => formNum O' o' l.name ++ nameKey l.type)) ∧
      (∀ k, k ∈ es.map (formEdgeKey (formNum O o)) ↔ k ∈ es'.map (formEdgeKey (formNum O' o'))) ∧
      (∀ k, k ∈ cs.map (fun c => (c.canon (O ++ o)).2) ↔ k ∈ cs'.map (fun c => (c.canon (O' ++ o')).2)) := by
  obtain ⟨he, ht, hT, hE, hK, -⟩ := levelKey_split (r := []) (r' := [])
      (ks := cs.map fun c => (c.canon (O ++ o)).2) (ks' := cs'.map fun c => (c.canon (O' ++ o')).2)
      (fun a ha b hb r r' h => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 hb
    have := canonKey_split c c' _ _ _ _ r r' h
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

theorem mem_zip_swap {α β : Type} {a : α} {b : β} : ∀ {l : List α} {l' : List β}, (a, b) ∈ l.zip l' → (b, a) ∈ l'.zip l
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

/-- Two orders without repetition, of one length: `alignWith` of them is
injective on the first. -/
theorem alignWith_injOn {o o' : List Name} (hnd : o.Nodup) (hnd' : o'.Nodup) (hl : o.length = o'.length) {a b : Name}
    (ha : a ∈ o) (hb : b ∈ o) (h : alignWith o' o a = alignWith o' o b) : a = b := by
  have e1 := (mem_zip_iff_align hnd' hl.symm _ _).1 (mem_zip_swap ((mem_zip_iff_align hnd hl a _).2 ⟨ha, rfl⟩))
  have e2 := (mem_zip_iff_align hnd' hl.symm _ _).1 (mem_zip_swap ((mem_zip_iff_align hnd hl b _).2 ⟨hb, rfl⟩))
  rw [e1.2, e2.2, h]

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
    (h : ∀ x ∈ xs, ∀ y ∈ ys, r x y = r' x y) : sameUnder r xs ys = sameUnder r' xs ys :=
  Bool.eq_iff_iff.2 ⟨sameUnder_imp fun x hx y hy e => h x hx y hy ▸ e,
    sameUnder_imp fun x hx y hy e => (h x hx y hy).symm ▸ e⟩

theorem fresh_congr {lam π π' : List (Name × Name)} (h : ∀ p, p ∈ π ↔ p ∈ π') : fresh lam π = fresh lam π' := by
  rw [Bool.eq_iff_iff, fresh_iff, fresh_iff]; simp only [h]

theorem related_congr {π π' : List (Name × Name)} (h : ∀ p, p ∈ π ↔ p ∈ π') (a b : Name) :
    related π a b = related π' a b := by
  rw [related, related, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, h]

theorem edgeRelated_congr {π π' : List (Name × Name)} (h : ∀ p, p ∈ π ↔ p ∈ π') (d d' : Edge) :
    edgeRelated π d d' = edgeRelated π' d d' := by
  simp only [edgeRelated, related_congr h]

/-- Two correspondences that hold the same pairs relate the same forms. -/
theorem Form.equiv_congr : ∀ (F G : Form) {π π' : List (Name × Name)}, (∀ p, p ∈ π ↔ p ∈ π') →
    F.equiv π G = F.equiv π' G
  | .mk e ns ts es cs, .mk e' ns' ts' es' cs', π, π', h => by
    have hl : labelRelated π = labelRelated π' := by funext l l'; simp only [labelRelated, related_congr h]
    have he : edgeRelated π = edgeRelated π' := funext fun d => funext (edgeRelated_congr h d)
    have hc : ∀ c ∈ cs, ∀ c' ∈ cs',
        ((bijections c.nodes c'.nodes).any fun lam => fresh lam π && c.equiv (lam ++ π) c') =
          ((bijections c.nodes c'.nodes).any fun lam => fresh lam π' && c.equiv (lam ++ π') c') := by
      intro c hc c' _
      congr 1; funext lam
      rw [fresh_congr h, Form.equiv_congr c c' (π := lam ++ π) (π' := lam ++ π') fun p => by simp only [List.mem_append, h]]
    rw [Bool.eq_iff_iff, Form.equiv_mk, Form.equiv_mk, hl, he, sameUnder_congr hc]
termination_by F => sizeOf F
decreasing_by have := List.sizeOf_lt_of_mem hc; simp; omega

/-- Two correspondences that hold the same pairs relate the same forms up to
the names of their facts. -/
theorem Form.EquivUnder.congr {γ γ' : List (Name × Name)} {F G : Form} (h : ∀ p, p ∈ γ ↔ p ∈ γ') :
    Form.EquivUnder γ F G → Form.EquivUnder γ' F G
  | ⟨lam, h1, h2, hfr, heq⟩ => ⟨lam, h1, h2, fresh_congr h ▸ hfr,
      Form.equiv_congr F G (π := lam ++ γ) (π' := lam ++ γ') (fun p => by simp only [List.mem_append, h]) ▸ heq⟩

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

theorem zip_map_eq {α β : Type} {f g : α → β} : ∀ {o o' : List α}, o.map f = o'.map g →
    ∀ {x y : α}, (x, y) ∈ o.zip o' → f x = g y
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

/-- An order without repetition, zipped with another of its length: the
graph of `alignWith` on the first. -/
theorem zip_eq_graph {o o' : List Name} (hnd : o.Nodup) (hl : o.length = o'.length) (p : Name × Name) :
    p ∈ o.zip o' ↔ p ∈ o.map fun x => (x, alignWith o' o x) := by
  obtain ⟨x, y⟩ := p
  rw [mem_zip_iff_align hnd hl, List.mem_map]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl, rfl⟩
  · rintro ⟨x, hx, rfl, rfl⟩
    exact ⟨hx, rfl⟩

/-- Nodes paired by their places in two orders of them: the pairs are the
orders' zip, and they take the first nodes onto the second. -/
theorem aligned_pairs {ns ns' : List Label} {o o' : List Name} (hp : o.Perm (ns.map (·.name)))
    (hp' : o'.Perm (ns'.map (·.name))) (hnd : (ns.map (·.name)).Nodup) (hl : o.length = o'.length) :
    (∀ p, p ∈ ns.map (fun l => (l.name, alignWith o' o l.name)) ↔ p ∈ o.zip o') ∧
      ((ns.map (fun l => (l.name, alignWith o' o l.name))).map (·.2)).Perm (ns'.map (·.name)) := by
  have hno := hp.nodup_iff.2 hnd
  refine ⟨fun p => ?_, ?_⟩
  · rw [zip_eq_graph hno hl, (hp.map _).mem_iff, List.map_map]
    rfl
  · have : (ns.map (fun l => (l.name, alignWith o' o l.name))).map (·.2) = (ns.map (·.name)).map (alignWith o' o) := by
      simp [List.map_map, Function.comp_def]
    rw [this]
    exact ((hp.symm.map _).trans (by rw [map_alignWith hno hl])).trans hp'

/-- A form whose nodes are named once, none of them a label of `O`, and which
is closed over its nodes and `O`: the forms a canonical key is taken of. -/
def Form.Wf (O : List Name) (F : Form) : Prop :=
  (F.nodes.map (·.name)).Nodup ∧ (∀ l ∈ F.nodes, l.name ∉ O) ∧ F.Closed (F.nodes.map (·.name) ++ O)

theorem Form.Wf.congr {F : Form} {O O' : List Name} (hm : ∀ x, x ∈ O ↔ x ∈ O') (h : F.Wf O) : F.Wf O' :=
  ⟨h.1, fun l hl h' => h.2.1 l hl ((hm _).2 h'), Form.closed_congr F (fun x => by simp only [List.mem_append, hm]) h.2.2⟩

theorem Form.canon_perm (O : List Name) (F : Form) (col : Name → List Nat) (hnd : (F.nodes.map (·.name)).Nodup) :
    (F.canon O col).1.Perm (F.nodes.map (·.name)) := by
  obtain ⟨o, ho, h⟩ := Form.canon_eq O F col
  rw [h]
  exact ho.perm (formCell_sub _ _ _) (List.Perm.refl _) hnd

/-- Two leaves of one key pair each node of the first, by place, with a node
of the second of its type. -/
theorem leaf_types {F G : Form} {O O' o o' : List Name} {col col' : Name → List Nat} (hnd : (F.nodes.map (·.name)).Nodup)
    (hnd' : (G.nodes.map (·.name)).Nodup) (hp : o.Perm (F.nodes.map (·.name))) (hp' : o'.Perm (G.nodes.map (·.name)))
    (h : F.leafKey O col o = G.leafKey O' col' o') :
    o.length = o'.length ∧ ∀ l ∈ F.nodes, ∃ l' ∈ G.nodes, (l.name, l'.name) ∈ o.zip o' ∧ l.type = l'.type := by
  obtain ⟨e, ns, ts, es, cs⟩ := F
  obtain ⟨e', ns', ts', es', cs'⟩ := G
  obtain ⟨-, ht, -⟩ := leaf_parse h
  have hl : o.length = o'.length := by simpa using congrArg List.length ht
  refine ⟨hl, fun l hlm => ?_⟩
  have hz := (mem_zip_iff_align (hp.nodup_iff.2 hnd) hl _ _).2 ⟨hp.mem_iff.2 (List.mem_map_of_mem hlm), rfl⟩
  obtain ⟨l', hl', he⟩ := List.mem_map.1 (hp'.mem_iff.1 (List.of_mem_zip hz).2)
  refine ⟨l', hl', he ▸ hz, ?_⟩
  exact (nodeType_of_mem hnd hlm).symm.trans (((nodeKey_split (ns := ns) (ns' := ns') (r := []) (r' := [])
    (by simpa using zip_map_eq ht (he ▸ hz))).1.1).trans (nodeType_of_mem hnd' hl'))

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

theorem labelRelated_iff {π : List (Name × Name)} {l l' : Label} :
    labelRelated π l l' = true ↔ (l.name, l'.name) ∈ π ∧ l.type = l'.type := by
  simp [labelRelated, related]

/-- Two canonical orders of one key pair each node with one of its type. -/
theorem canon_types {F G : Form} {O O' : List Name} {col col' : Name → List Nat} (hnd : (F.nodes.map (·.name)).Nodup)
    (hnd' : (G.nodes.map (·.name)).Nodup) (h : (F.canon O col).2 = (G.canon O' col').2) :
    (F.canon O col).1.length = (G.canon O' col').1.length ∧
      ∀ l ∈ F.nodes, ∃ l' ∈ G.nodes, (l.name, l'.name) ∈ (F.canon O col).1.zip (G.canon O' col').1 ∧ l.type = l'.type :=
  leaf_types hnd hnd' (F.canon_perm O col hnd) (G.canon_perm O' col' hnd') (canon_leafKey h)

/-- Two canonical orders of one key give the nodes at each place one type and
one colour. -/
theorem canon_nodeKeys {F G : Form} {O O' : List Name} {col col' : Name → List Nat}
    (h : (F.canon O col).2 = (G.canon O' col').2) :
    (F.canon O col).1.map (nodeKey col F.nodes) = (G.canon O' col').1.map (nodeKey col' G.nodes) := by
  obtain ⟨e, ns, ts, es, cs⟩ := F
  obtain ⟨e', ns', ts', es', cs'⟩ := G
  exact (leaf_parse (canon_leafKey h)).2.1

/-- A condition of a form well formed inside `O`, the form's nodes `N` in the
order `o`, is well formed inside `O ++ o`. -/
theorem Form.wf_cond {O o N : List Name} {c : Form} (hp : ∀ x, x ∈ o ↔ x ∈ N)
    (h : (c.nodes.map (·.name)).Nodup ∧ (∀ l ∈ c.nodes, l.name ∉ N ++ O) ∧ c.Closed (c.nodes.map (·.name) ++ (N ++ O))) :
    c.Wf (O ++ o) :=
  Form.Wf.congr (fun x => by simp only [List.mem_append, hp]; exact or_comm) h

/-- **The pairing by canonical places**: if the canonical orders, paired by
place, relate two well-formed forms of one key, so do the nodes of the first
paired with their places' nodes of the second, which is a bijection of the nodes, new to the labels around them. -/
theorem aligned_of_equiv {F G : Form} {O O' : List Name} {col col' : Name → List Nat} (hF : F.Wf O) (hG : G.Wf O')
    (hk : (F.canon O col).2 = (G.canon O' col').2)
    (h : F.equiv ((F.canon O col).1.zip (G.canon O' col').1 ++ O.zip O') G = true) :
    let lam := F.nodes.map fun l => (l.name, alignWith (G.canon O' col').1 (F.canon O col).1 l.name)
    (lam.map (·.2)).Perm (G.nodes.map (·.name)) ∧ fresh lam (O.zip O') = true ∧
      F.equiv (lam ++ O.zip O') G = true := by
  intro lam
  have hp := F.canon_perm O col hF.1
  have hp' := G.canon_perm O' col' hG.1
  obtain ⟨hmem, hperm⟩ := aligned_pairs hp hp' hF.1 (canon_types hF.1 hG.1 hk).1
  refine ⟨hperm, fresh_iff.2 ⟨by simpa [lam, List.map_map, Function.comp_def] using hF.1,
    hperm.nodup_iff.2 hG.1, fun p hpl q hq => ?_⟩,
    by rwa [Form.equiv_congr F G (π' := (F.canon O col).1.zip (G.canon O' col').1 ++ O.zip O') fun p => by
      simp only [List.mem_append]; exact or_congr_left (hmem p)]⟩
  obtain ⟨h1, h2⟩ := List.of_mem_zip ((hmem p).1 hpl)
  obtain ⟨l, hl, e1⟩ := List.mem_map.1 (hp.mem_iff.1 h1)
  obtain ⟨l', hl', e2⟩ := List.mem_map.1 (hp'.mem_iff.1 h2)
  obtain ⟨q1, q2⟩ := List.of_mem_zip hq
  exact ⟨fun e => hF.2.1 l hl (by rw [e1, e]; exact q1), fun e => hG.2.1 l' hl' (by rw [e2, e]; exact q2)⟩

/-- The pairing by canonical places is one of the bijections of the nodes. -/
theorem aligned_mem_bijections {F G : Form} {O O' : List Name} {col col' : Name → List Nat} (hnd : (F.nodes.map (·.name)).Nodup)
    (hnd' : (G.nodes.map (·.name)).Nodup) (hk : (F.canon O col).2 = (G.canon O' col').2) :
    F.nodes.map (fun l => (l.name, alignWith (G.canon O' col').1 (F.canon O col).1 l.name)) ∈ bijections F.nodes G.nodes := by
  have hp := F.canon_perm O col hnd
  obtain ⟨hl, hty⟩ := canon_types hnd hnd' hk
  have hperm := (aligned_pairs hp (G.canon_perm O' col' hnd') hnd hl).2
  simp only [List.map_map, Function.comp_def] at hperm
  refine map_mem_bijections _ hnd hnd' (by simpa using hperm.length_eq.symm)
    (fun a ha b hb hab => inj_of_nodup_map (hperm.nodup_iff.2 hnd') ha hb hab) fun x hx => ?_
  obtain ⟨l', hl', hz, hty⟩ := hty x hx
  exact ⟨l', hl', ((mem_zip_iff_align (hp.nodup_iff.2 hnd) hl _ _).1 hz).2, hty.symm⟩

/-- **One leaf key, one form**, for the forms around which `O` and `O'` are
the labels, paired by place: two leaves of one key, paired by place too,
relate them. -/
theorem leaf_sound : ∀ (F G : Form) (O O' o o' : List Name) (col col' : Name → List Nat), F.Wf O → G.Wf O' →
    O.length = O'.length → o.Perm (F.nodes.map (·.name)) → o'.Perm (G.nodes.map (·.name)) →
    F.leafKey O col o = G.leafKey O' col' o' →
    F.equiv (o.zip o' ++ O.zip O') G = true
  | .mk e ns ts es cs, .mk e' ns' ts' es' cs', O, O', o, o', col, col', ⟨hnd, _, hcl⟩, ⟨hnd', _, hcl'⟩, hlO, hp, hp', h => by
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
        (leaf_sound c c' (O ++ o) (O' ++ o') _ _ _ _ wf wf' (by simp [hlO, hl]) (c.canon_perm _ _ wf.1)
          (c'.canon_perm _ _ wf'.1) (canon_leafKey hk))
      refine ⟨_, aligned_mem_bijections wf.1 wf'.1 hk, by rwa [fresh_congr memb], ?_⟩
      rwa [Form.equiv_congr c c' (π' := c.nodes.map (fun l => (l.name,
        alignWith (c'.canon (O' ++ o')).1 (c.canon (O ++ o)).1 l.name)) ++ (O ++ o).zip (O' ++ o')) fun p => by
          simp only [List.mem_append, memb]]
    refine Form.equiv_mk.2 ⟨he, sameUnder_eq_true.2 ⟨fun l hl => ?_, fun l' hl' => ?_⟩,
      sameUnder_eq_true.2 ⟨fun l hl => ?_, fun l' hl' => ?_⟩, sameUnder_eq_true.2 ⟨fun d hd => ?_, fun d' hd' => ?_⟩,
      sameUnder_eq_true.2 ⟨fun c hc => ?_, fun c' hc' => ?_⟩⟩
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
theorem canon_sound (F G : Form) (O O' : List Name) (col col' : Name → List Nat) (hF : F.Wf O) (hG : G.Wf O') (hlO : O.length = O'.length)
    (h : (F.canon O col).2 = (G.canon O' col').2) : F.equiv ((F.canon O col).1.zip (G.canon O' col').1 ++ O.zip O') G = true :=
  leaf_sound F G O O' _ _ col col' hF hG hlO (F.canon_perm O col hF.1) (G.canon_perm O' col' hG.1) (canon_leafKey h)

/-- A level's form is well formed inside the labels around it. -/
theorem levelForm_wf {e : Bool} {L : List Label} {ms : List Match} (hd : Distinct (L.map (·.name)) ms)
    (hsc : ScopedMatches (L.map (·.name)) ms) : (levelForm e id L ms).Wf (L.map (·.name)) := by
  have hnodes : (levelForm e id L ms).nodes = levelFacts id L ms true := by rw [levelForm]; rfl
  refine ⟨by simpa [hnodes] using levelNodes_nodup (rep := id) hd, fun l hl hl' => hd.2 l.name
    ((names_sublist _).subset (levelNodes_names (List.mem_map_of_mem (hnodes ▸ hl)))) hl', ?_⟩
  rw [hnodes]
  exact levelForm_closed ms e id L _ hd hsc (fun z hz => hz) fun z hz => hz

/-- A canonical specification's form is well formed inside its used givens,
in any order. -/
theorem Specification.form_wf {s : Specification} (hc : s.canonical = true) {O : List Name}
    (hO : O.Perm (s.usedGiven.map (·.name))) : s.form.Wf O :=
  (levelForm_wf (canonical_spec hc).2.1 (canonical_spec hc).2.2).congr fun _ => hO.mem_iff.symm

end JinagaSpec
