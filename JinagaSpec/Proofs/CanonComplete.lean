import JinagaSpec.Proofs.CanonKey

/-!
# One form, one key (jinaga-spec#114)

Two forms related by a correspondence have one canonical key
(`canon_complete`). A correspondence is taken as a renaming `ρ` of the labels
around a form and its nodes (`Form.Corr`): injective on them, the second
form well formed inside the first's outer labels renamed, and the two
equivalent under `ρ`'s pairs.

* **The renamed graph** (`Form.Corr.graph`): `formGraph` of the second form is
  that of the first renamed by `ρ`, so refinement, target cells and
  invariants follow the renaming (`CGraph.Renamed.colours`,
  `targetCell_map`), and the search's leaves of one are the other's, renamed
  (`Chosen.map`, `Chosen.unmap`).
* **Leaf keys** (`Form.Corr.leafKey`): a leaf and its renaming have one leaf
  key, given that each pair of conditions the forms relate has one key in
  every place (`Form.KeyInv`). That is the induction: `canon_complete`
  recurses on the larger of the two forms, and its call on the conditions is
  what `Form.KeyInv` asks.
* **Automorphism pruning is sound for a form** (`Form.autPrunes`): two leaves
  of one key differ by an automorphism (`alignWith` of the two), which is a
  correspondence of the form with itself, so the branches the search skips
  have the keys of those it searched. This also needs `Form.KeyInv` for the
  form's own conditions, from the same induction. So the canonical order is
  the leaf of least key (`Form.canon_least`), and a renaming takes it to a
  leaf of the same least key.

`canonKey_complete` (`Proofs/Correspond.lean`) is this, for two canonical
specifications.
-/
namespace JinagaSpec

/-! ## A form's search -/

/-- **The canonical order has the least key**, when automorphisms prune. -/
theorem Form.canon_least {O : List Name} {F : Form} (hnd : (F.nodes.map (·.name)).Nodup)
    (haut : AutPrunes (F.cell O) (fullKey (F.inv O) (F.leafKey O)) (F.leafKey O)
      fun p r => (p ++ r).Perm (F.nodes.map (·.name))) :
    ∃ o, Chosen (F.cell O) [] (F.nodes.map (·.name)) o ∧ F.canon O = (o, fullKey (F.inv O) (F.leafKey O) o) ∧
      ∀ o', Chosen (F.cell O) [] (F.nodes.map (·.name)) o' →
        fullKey (F.inv O) (F.leafKey O) o ≤ fullKey (F.inv O) (F.leafKey O) o' := by
  obtain ⟨o, h, hc, hle⟩ := canonicalLeaf_least (formCell_sub O F) (formCell_ne O F)
    (fun _ _ _ hI hu => inv_step hI hnd (formCell_sub O F _ _ _ hu)) haut (List.Perm.refl _)
  exact ⟨o, hc, by rw [Form.canon_search, h]; rfl, hle⟩

/-! ## Correspondences as renamings -/

/-- `ρ`, except on the first labels of `lam`'s pairs, which go to the second. -/
def extendBy (lam : List (Name × Name)) (ρ : Name → Name) (x : Name) : Name :=
  ((lam.find? (·.1 == x)).map (·.2)).getD (ρ x)

theorem extendBy_of_not_mem {lam : List (Name × Name)} {ρ : Name → Name} {x : Name} (h : x ∉ lam.map (·.1)) :
    extendBy lam ρ x = ρ x := by
  unfold extendBy
  rw [List.find?_eq_none.2 fun q hq e => h (by simp only [beq_iff_eq] at e; exact e ▸ List.mem_map_of_mem hq)]
  rfl

theorem extendBy_of_mem {lam : List (Name × Name)} {ρ : Name → Name} (hnd : (lam.map (·.1)).Nodup)
    {q : Name × Name} (hq : q ∈ lam) : extendBy lam ρ q.1 = q.2 := by
  simp [extendBy, find?_key (f := (·.1)) hnd hq]

/-- **Extending a renaming by new pairs**: `ρ`, injective on `D`, extended by
pairs `lam` new to its graph on `D`, keeps `ρ` on `D`, is injective on `lam`'s
first labels and `D` (the labels `E` holds), and its graph there is `lam` and
`ρ`'s graph on `D`. -/
theorem extendBy_spec {D E : List Name} {ρ : Name → Name} {lam : List (Name × Name)}
    (hinj : ∀ a ∈ D, ∀ b ∈ D, ρ a = ρ b → a = b) (hf : fresh lam (D.map fun x => (x, ρ x)) = true)
    (hE : ∀ x, x ∈ E ↔ x ∈ lam.map (·.1) ∨ x ∈ D) :
    (∀ x ∈ D, extendBy lam ρ x = ρ x) ∧ (∀ a ∈ E, ∀ b ∈ E, extendBy lam ρ a = extendBy lam ρ b → a = b) ∧
      ∀ p, p ∈ E.map (fun x => (x, extendBy lam ρ x)) ↔ p ∈ lam ++ D.map fun x => (x, ρ x) := by
  obtain ⟨hnd1, hnd2, hfr⟩ := fresh_iff.1 hf
  have hπ : ∀ x ∈ D, (x, ρ x) ∈ D.map fun x => (x, ρ x) := fun x hx => List.mem_map_of_mem hx
  have hout : ∀ x ∈ D, extendBy lam ρ x = ρ x := fun x hx =>
    extendBy_of_not_mem fun hm => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      exact (hfr q hq _ (hπ _ hx)).1 rfl
  have hnode : ∀ x ∈ lam.map (·.1), ∃ q ∈ lam, q.1 = x ∧ extendBy lam ρ x = q.2 := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact ⟨q, hq, rfl, extendBy_of_mem hnd1 hq⟩
  refine ⟨hout, fun a ha b hb hab => ?_, fun ⟨x, y⟩ => ?_⟩
  · rcases (hE a).1 ha with ha | ha <;> rcases (hE b).1 hb with hb | hb
    · obtain ⟨q, hq, rfl, e1⟩ := hnode a ha
      obtain ⟨q', hq', rfl, e2⟩ := hnode b hb
      rw [inj_of_nodup_map hnd2 hq hq' (e1.symm.trans (hab.trans e2))]
    · obtain ⟨q, hq, rfl, e1⟩ := hnode a ha
      exact absurd (e1.symm.trans (hab.trans (hout b hb))) (hfr q hq _ (hπ b hb)).2
    · obtain ⟨q, hq, rfl, e1⟩ := hnode b hb
      exact absurd (e1.symm.trans (hab.symm.trans (hout a ha))) (hfr q hq _ (hπ a ha)).2
    · exact hinj a ha b hb (by rwa [hout a ha, hout b hb] at hab)
  · rw [List.mem_append, List.mem_map, List.mem_map]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨x, hx, rfl, rfl⟩
      rcases (hE x).1 hx with hx | hx
      · obtain ⟨q, hq, rfl, e1⟩ := hnode x hx
        exact .inl (by rw [e1]; exact hq)
      · exact .inr ⟨x, hx, rfl, (hout x hx).symm⟩
    · rintro (hq | ⟨x, hx, rfl, rfl⟩)
      · exact ⟨x, (hE x).2 (.inl (List.mem_map_of_mem (f := (·.1)) hq)), rfl, extendBy_of_mem hnd1 hq⟩
      · exact ⟨x, (hE x).2 (.inr hx), rfl, hout x hx⟩

/-- The labels a form inside `O` names: its nodes and `O`. -/
abbrev Form.dom (O : List Name) (F : Form) : List Name := F.nodes.map (·.name) ++ O

/-- `G` is `F` renamed by `ρ`: both well formed, inside `O` and its image,
`ρ` injective on what `F` names, and the forms equivalent under `ρ`'s pairs. -/
structure Form.Corr (O : List Name) (ρ : Name → Name) (F G : Form) : Prop where
  wf : F.Wf O
  wf' : G.Wf (O.map ρ)
  inj : ∀ a ∈ F.dom O, ∀ b ∈ F.dom O, ρ a = ρ b → a = b
  equiv : F.equivSearch ((F.dom O).map fun x => (x, ρ x)) G = true

theorem related_graph {D : List Name} {ρ : Name → Name} {a b : Name} :
    related (D.map fun x => (x, ρ x)) a b = true ↔ a ∈ D ∧ b = ρ a := by
  simp only [related, List.contains_iff_mem, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨x, hx, e1, e2⟩ => ⟨e1 ▸ hx, e1 ▸ e2.symm⟩, fun ⟨hx, e⟩ => ⟨a, hx, rfl, e.symm⟩⟩

theorem sameUnder_spec {α β : Type} {r : α → β → Bool} {xs : List α} {ys : List β} (h : sameUnder r xs ys = true) :
    (∀ x ∈ xs, ∃ y ∈ ys, r x y = true) ∧ ∀ y ∈ ys, ∃ x ∈ xs, r x y = true := by
  simpa only [sameUnder, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] using h

/-- The two edges of the graph of a form that a path condition gives, one
from each end. -/
abbrev edgePair (d : Edge) : List (Name × List Nat × Name) :=
  [(d.1, 0 :: listKey roleKey d.2.rolesLeft ++ listKey roleKey d.2.rolesRight, d.2.labelRight),
    (d.2.labelRight, 0 :: listKey roleKey d.2.rolesRight ++ listKey roleKey d.2.rolesLeft, d.1)]

/-- A path condition related to another under `ρ`'s pairs: its ends are in
`D`, and the other is it renamed, as written or from its other end. -/
theorem edgeRelated_graph {D : List Name} {ρ : Name → Name} {d d' : Edge}
    (h : edgeRelated (D.map fun x => (x, ρ x)) d d' = true) :
    (d.1 ∈ D ∧ d.2.labelRight ∈ D) ∧
      ((d'.1 = ρ d.1 ∧ d'.2.labelRight = ρ d.2.labelRight ∧ d'.2.rolesLeft = d.2.rolesLeft ∧
          d'.2.rolesRight = d.2.rolesRight) ∨
        (d'.1 = ρ d.2.labelRight ∧ d'.2.labelRight = ρ d.1 ∧ d'.2.rolesLeft = d.2.rolesRight ∧
          d'.2.rolesRight = d.2.rolesLeft)) := by
  simp only [edgeRelated, related_graph, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨ha, h1⟩, hb, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨⟨ha, h1⟩, hb, h2⟩, h3⟩, h4⟩
  · exact ⟨⟨ha, hb⟩, .inl ⟨h1, h2, h3.symm, h4.symm⟩⟩
  · exact ⟨⟨ha, hb⟩, .inr ⟨h2, h1, h4.symm, h3.symm⟩⟩

/-- The same: the other's two edges are its own renamed, in one order or the
other. -/
theorem edgeRelated_pair {D : List Name} {ρ : Name → Name} {d d' : Edge}
    (h : edgeRelated (D.map fun x => (x, ρ x)) d d' = true) :
    edgePair d' = (edgePair d).map (renameEdge ρ) ∨ edgePair d' = ((edgePair d).map (renameEdge ρ)).reverse := by
  obtain ⟨a', L', b', R'⟩ := d'
  obtain ⟨-, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ := edgeRelated_graph h <;> dsimp only at h1 h2 h3 h4 <;>
    subst h1 h2 h3 h4
  · exact .inl rfl
  · exact .inr rfl

/-- An edge's key, read from its other end, is its key. -/
theorem formEdgeKey_eq {num num' : Name → List Nat} {d d' : Edge}
    (h : (num' d'.1 = num d.1 ∧ num' d'.2.labelRight = num d.2.labelRight ∧ d'.2.rolesLeft = d.2.rolesLeft ∧
          d'.2.rolesRight = d.2.rolesRight) ∨
      (num' d'.1 = num d.2.labelRight ∧ num' d'.2.labelRight = num d.1 ∧ d'.2.rolesLeft = d.2.rolesRight ∧
          d'.2.rolesRight = d.2.rolesLeft)) :
    formEdgeKey num' d' = formEdgeKey num d := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> simp only [formEdgeKey, h1, h2, h3, h4]
  split <;> split
  · exact List.le_antisymm ‹_› ‹_›
  · rfl
  · rfl
  · rename_i h₁ h₂; exact absurd ((List.le_total _ _).resolve_left h₂) h₁

theorem eraseDups_sublist {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.Sublist l
  | _, [], _ => by simp
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons]
    exact ((eraseDups_sublist n _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h))).trans
      List.filter_sublist).cons_cons a

/-- Keys with the same members have the same `setKey`. -/
theorem setKey_congr {ks ks' : List (List Nat)} (h : ∀ k, k ∈ ks ↔ k ∈ ks') : setKey ks = setKey ks' := by
  have sorted : ∀ ks : List (List Nat), ((sortKeys ks).eraseDups).Pairwise (· ≤ ·) := fun ks =>
    ((List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (fun _ _ _ h1 h2 => decide_eq_true (List.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by rcases List.le_total a b with h | h <;> simp [h]) ks).sublist
        (eraseDups_sublist _ _ (Nat.le_refl _))).imp of_decide_eq_true
  unfold setKey
  congr 1
  refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => List.le_antisymm h1 h2) (sorted ks) (sorted ks') ?_
  refine (List.perm_ext_iff_of_nodup (List.nodup_eraseDups' _) (List.nodup_eraseDups' _)).2 fun k => ?_
  simp only [List.mem_eraseDups, sortKeys, List.mem_mergeSort, h]

theorem listKey_map_congr {α β : Type} {k : α → List Nat} {k' : β → List Nat} {f : β → α} :
    ∀ {l : List β}, (∀ x ∈ l, k (f x) = k' x) → listKey k (l.map f) = listKey k' l
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, listKey, h x (.head _), listKey_map_congr fun y hy => h y (.tail _ hy)]

theorem formNum_map {O o D : List Name} {ρ : Name → Name} (hinj : ∀ a ∈ D, ∀ b ∈ D, ρ a = ρ b → a = b)
    (hO : ∀ y ∈ O, y ∈ D) (ho : ∀ y ∈ o, y ∈ D) {x : Name} (hx : x ∈ D) (hin : x ∈ o ∨ x ∈ O) :
    formNum (O.map ρ) (o.map ρ) (ρ x) = formNum O o x := by
  unfold formNum
  rw [indexIn_map hinj hx ho, indexIn_map hinj hx hO]
  split
  · rfl
  · rename_i h1
    split
    · rfl
    · rename_i h2
      exfalso
      rcases hin with hin | hin
      · obtain ⟨i, hi⟩ := mem_iff_indexIn.1 hin; simp [h1] at hi
      · obtain ⟨i, hi⟩ := mem_iff_indexIn.1 hin; simp [h2] at hi

namespace Form.Corr

variable {O : List Name} {ρ : Name → Name} {e e' : Bool} {ns ns' ts ts' : List Label} {es es' : List Edge}
  {cs cs' : List Form}

theorem mem_dom {x : Name} : x ∈ Form.dom O (.mk e ns ts es cs) ↔ x ∈ ns.map (·.name) ∨ x ∈ O := List.mem_append

section
variable (h : Form.Corr O ρ (.mk e ns ts es cs) (.mk e' ns' ts' es' cs'))
include h

theorem parts : e = e' ∧
    (∀ l ∈ ns, ∃ l' ∈ ns', l'.name = ρ l.name ∧ l.type = l'.type) ∧
    (∀ l' ∈ ns', ∃ l ∈ ns, l'.name = ρ l.name ∧ l.type = l'.type) ∧
    (∀ l ∈ ts, ∃ l' ∈ ts', l.name ∈ Form.dom O (.mk e ns ts es cs) ∧ l'.name = ρ l.name ∧ l.type = l'.type) ∧
    (∀ l' ∈ ts', ∃ l ∈ ts, l.name ∈ Form.dom O (.mk e ns ts es cs) ∧ l'.name = ρ l.name ∧ l.type = l'.type) ∧
    (∀ d ∈ es, ∃ d' ∈ es', edgeRelated ((Form.dom O (.mk e ns ts es cs)).map fun x => (x, ρ x)) d d' = true) ∧
    (∀ d' ∈ es', ∃ d ∈ es, edgeRelated ((Form.dom O (.mk e ns ts es cs)).map fun x => (x, ρ x)) d d' = true) ∧
    sameUnder (fun c c' => (bijections c.nodes c'.nodes).any fun lam =>
      fresh lam ((Form.dom O (.mk e ns ts es cs)).map fun x => (x, ρ x)) &&
        c.equivSearch (lam ++ (Form.dom O (.mk e ns ts es cs)).map fun x => (x, ρ x)) c') cs cs' = true := by
  obtain ⟨he, hn, ht, hd, hc⟩ := Form.equivSearch_mk.1 h.equiv
  have lab : ∀ {l l'}, labelRelated ((Form.dom O (.mk e ns ts es cs)).map fun x => (x, ρ x)) l l' = true →
      l.name ∈ Form.dom O (.mk e ns ts es cs) ∧ l'.name = ρ l.name ∧ l.type = l'.type := fun hl => by
    simp only [labelRelated, Bool.and_eq_true, related_graph, beq_iff_eq] at hl
    exact ⟨hl.1.1, hl.1.2, hl.2⟩
  obtain ⟨hn1, hn2⟩ := sameUnder_spec hn
  obtain ⟨ht1, ht2⟩ := sameUnder_spec ht
  obtain ⟨hd1, hd2⟩ := sameUnder_spec hd
  exact ⟨he, fun l hl => (hn1 l hl).imp fun _ ⟨h1, h2⟩ => ⟨h1, (lab h2).2⟩,
    fun l hl => (hn2 l hl).imp fun _ ⟨h1, h2⟩ => ⟨h1, (lab h2).2⟩,
    fun l hl => (ht1 l hl).imp fun _ ⟨h1, h2⟩ => ⟨h1, lab h2⟩,
    fun l hl => (ht2 l hl).imp fun _ ⟨h1, h2⟩ => ⟨h1, lab h2⟩, hd1, hd2, hc⟩

/-- The nodes of `G` are those of `F`, renamed. -/
theorem nodes_iff (y : Name) : y ∈ ns'.map (·.name) ↔ ∃ x ∈ ns.map (·.name), ρ x = y := by
  obtain ⟨-, h1, h2, -⟩ := h.parts
  simp only [List.mem_map]
  constructor
  · rintro ⟨l', hl', rfl⟩
    obtain ⟨l, hl, e, -⟩ := h2 l' hl'
    exact ⟨l.name, ⟨l, hl, rfl⟩, e.symm⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    obtain ⟨l', hl', e, -⟩ := h1 l hl
    exact ⟨l', hl', e⟩

theorem nodeType {x : Name} (hx : x ∈ ns.map (·.name)) : nodeType ns' (ρ x) = nodeType ns x := by
  obtain ⟨-, h1, -⟩ := h.parts
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  obtain ⟨l', hl', e, ht⟩ := h1 l hl
  rw [← e, nodeType_of_mem (ns := ns') h.wf'.1 hl', nodeType_of_mem (ns := ns) h.wf.1 hl, ht]

/-- **The graph of `G` is the graph of `F`, renamed**, the same nodes
individualized. -/
theorem graph {p : List Name} (hp : ∀ x ∈ p, x ∈ Form.dom O (.mk e ns ts es cs)) :
    (formGraph O (.mk e ns ts es cs) p).Renamed (formGraph (O.map ρ) (.mk e' ns' ts' es' cs') (p.map ρ)) ρ
      (Form.dom O (.mk e ns ts es cs)) := by
  obtain ⟨-, -, -, ht1, ht2, hd1, hd2, -⟩ := h.parts
  obtain ⟨hcl1, hcl2, -⟩ := Form.closed_mk.1 h.wf.2.2
  have hD : ∀ x, x ∈ (O ++ ns.map (·.name)).eraseDups ↔ x ∈ Form.dom O (.mk e ns ts es cs) := fun x => by
    rw [List.mem_eraseDups, List.mem_append, mem_dom, or_comm]
  refine ⟨h.inj, fun x hx => (hD x).1 hx, List.nodup_eraseDups' _, List.nodup_eraseDups' _, fun y => ?_,
    fun x hx => ?_, fun d hd => ?_, fun d => ?_⟩
  · simp only [formGraph, Form.nodes, hD, List.mem_eraseDups, List.mem_append, h.nodes_iff, List.mem_map]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, .inr hx, rfl⟩
      · exact ⟨x, .inl hx, rfl⟩
    · rintro ⟨x, hx | hx, rfl⟩
      · exact .inr ⟨x, hx, rfl⟩
      · exact .inl ⟨x, hx, rfl⟩
  · have hxD := (hD x).1 hx
    simp only [formGraph, Form.nodes]
    rw [indexIn_map h.inj hxD hp, indexIn_map h.inj hxD fun y hy => List.mem_append_right _ hy]
    split
    · rfl
    · split
      · rfl
      · rename_i hO
        have hxn : x ∈ ns.map (·.name) := (mem_dom.1 hxD).resolve_right fun hxO => by
          obtain ⟨i, hi⟩ := mem_iff_indexIn.1 hxO; simp [hO] at hi
        rw [h.nodeType hxn]
  · simp only [formGraph, Form.typed, Form.edges, List.mem_append, List.mem_map, List.mem_flatMap] at hd
    rcases hd with ⟨l, hl, rfl⟩ | ⟨d₀, hd₀, hd⟩
    · exact ⟨hcl1 l (List.mem_append_right _ hl), hcl1 l (List.mem_append_right _ hl)⟩
    · have := hcl2 d₀ hd₀
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact this
      · exact ⟨this.2, this.1⟩
  · simp only [formGraph, Form.typed, Form.edges, List.mem_append, List.mem_map, List.mem_flatMap]
    constructor
    · rintro (⟨l', hl', rfl⟩ | ⟨d', hd', hd⟩)
      · obtain ⟨l, hl, -, hn, ht⟩ := ht2 l' hl'
        exact ⟨_, .inl ⟨l, hl, rfl⟩, by simp [hn, ht]⟩
      · obtain ⟨d₀, hd₀, hr⟩ := hd2 d' hd'
        have hm : d ∈ (edgePair d₀).map (renameEdge ρ) := by
          have hm : d ∈ edgePair d' := hd
          rcases edgeRelated_pair hr with hp | hp
          · rwa [hp] at hm
          · rwa [hp, List.mem_reverse] at hm
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
        exact ⟨y, .inr ⟨d₀, hd₀, hy⟩, rfl⟩
    · rintro ⟨y, ⟨l, hl, rfl⟩ | ⟨d₀, hd₀, hy⟩, rfl⟩
      · obtain ⟨l', hl', -, hn, ht⟩ := ht1 l hl
        exact .inl ⟨l', hl', by simp [hn, ht]⟩
      · obtain ⟨d', hd', hr⟩ := hd1 d₀ hd₀
        refine .inr ⟨d', hd', ?_⟩
        have hm : renameEdge ρ y ∈ (edgePair d₀).map (renameEdge ρ) := List.mem_map_of_mem hy
        rcases edgeRelated_pair hr with hp | hp
        · show renameEdge ρ y ∈ edgePair d'
          rw [hp]; exact hm
        · show renameEdge ρ y ∈ edgePair d'
          rw [hp, List.mem_reverse]; exact hm

/-- **A condition's correspondence**: a condition of `F` related to one of
`G` by a bijection `lam` of their nodes is renamed by `ρ` extended by `lam`,
inside `O` and a leaf's order of `F`'s nodes. -/
theorem cond {o : List Name} (ho : o.Perm (ns.map (·.name))) {c c' : Form} (hc : c ∈ cs) (hc' : c' ∈ cs')
    {lam : List (Name × Name)} (hb : lam ∈ bijections c.nodes c'.nodes)
    (hf : fresh lam ((Form.dom O (.mk e ns ts es cs)).map fun x => (x, ρ x)) = true)
    (hq : c.equivSearch (lam ++ (Form.dom O (.mk e ns ts es cs)).map fun x => (x, ρ x)) c' = true) :
    Form.Corr (O ++ o) (extendBy lam ρ) c c' ∧ (O ++ o).map (extendBy lam ρ) = O.map ρ ++ o.map ρ := by
  obtain ⟨h1, -⟩ := mem_bijections hb
  have hD : ∀ x, x ∈ O ++ o ↔ x ∈ Form.dom O (.mk e ns ts es cs) := fun x => by
    rw [mem_dom, List.mem_append, ho.mem_iff, or_comm]
  obtain ⟨hout, hinj, hgraph⟩ := extendBy_spec (E := c.nodes.map (·.name) ++ (O ++ o)) h.inj hf fun x => by
    rw [List.mem_append, hD, h1]
  have hmap : (O ++ o).map (extendBy lam ρ) = O.map ρ ++ o.map ρ := by
    rw [List.map_congr_left fun x hx => hout x ((hD x).1 hx), List.map_append]
  obtain ⟨-, -, hcl⟩ := Form.closed_mk.1 h.wf.2.2
  obtain ⟨-, -, hcl'⟩ := Form.closed_mk.1 h.wf'.2.2
  refine ⟨⟨Form.wf_cond (fun _ => ho.mem_iff) (hcl c hc), hmap ▸ Form.wf_cond (N := ns'.map (·.name))
    (fun y => by rw [h.nodes_iff, List.mem_map]; exact exists_congr fun x => and_congr_left' ho.mem_iff)
    (hcl' c' hc'), hinj, ?_⟩, hmap⟩
  rw [Form.equivSearch_congr c c' hgraph]
  exact hq

end

end Form.Corr

/-- The canonical key of `c` is read alike from every correspondence of it
to `c'`. -/
def Form.KeyInv (c c' : Form) : Prop := ∀ O ρ, Form.Corr O ρ c c' → (c.canon O).2 = (c'.canon (O.map ρ)).2

namespace Form.Corr

variable {O : List Name} {ρ : Name → Name} {e e' : Bool} {ns ns' ts ts' : List Label} {es es' : List Edge}
  {cs cs' : List Form} (h : Form.Corr O ρ (.mk e ns ts es cs) (.mk e' ns' ts' es' cs'))
include h

/-- **A leaf's key reads no name**: the leaf of `F` renamed has, in `G`, the
key it has in `F`, when the conditions' canonical keys do. -/
theorem leafKey (hIH : ∀ c ∈ cs, ∀ c' ∈ cs', Form.KeyInv c c') {o : List Name} (ho : o.Perm (ns.map (·.name))) :
    Form.leafKey (O.map ρ) (.mk e' ns' ts' es' cs') (o.map ρ) = Form.leafKey O (.mk e ns ts es cs) o := by
  obtain ⟨he, -, -, ht1, ht2, hd1, hd2, hc⟩ := h.parts
  have hoD : ∀ y ∈ o, y ∈ Form.dom O (.mk e ns ts es cs) := fun y hy => List.mem_append_left _ (ho.mem_iff.1 hy)
  have hOD : ∀ y ∈ O, y ∈ Form.dom O (.mk e ns ts es cs) := fun y hy => List.mem_append_right _ hy
  have num : ∀ x ∈ Form.dom O (.mk e ns ts es cs), formNum (O.map ρ) (o.map ρ) (ρ x) = formNum O o x :=
    fun x hx => formNum_map h.inj hOD hoD hx ((mem_dom.1 hx).imp_left ho.mem_iff.2)
  subst he
  simp only [Form.leafKey, levelKey]
  have ekey : ∀ d d', edgeRelated ((Form.dom O (.mk e ns ts es cs)).map fun x => (x, ρ x)) d d' = true →
      formEdgeKey (formNum (O.map ρ) (o.map ρ)) d' = formEdgeKey (formNum O o) d := fun d d' hr => by
    obtain ⟨⟨ha, hb⟩, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ := edgeRelated_graph hr
    · exact formEdgeKey_eq (.inl ⟨by rw [h1, num _ ha], by rw [h2, num _ hb], h3, h4⟩)
    · exact formEdgeKey_eq (.inr ⟨by rw [h1, num _ hb], by rw [h2, num _ ha], h3, h4⟩)
  have ckey : ∀ c ∈ cs, ∀ c' ∈ cs', (bijections c.nodes c'.nodes).any (fun lam =>
      fresh lam ((Form.dom O (.mk e ns ts es cs)).map fun x => (x, ρ x)) &&
        c.equivSearch (lam ++ (Form.dom O (.mk e ns ts es cs)).map fun x => (x, ρ x)) c') = true →
      (c'.canon (O.map ρ ++ o.map ρ)).2 = (c.canon (O ++ o)).2 := fun c hc c' hc' hr => by
    obtain ⟨lam, hb, hfq⟩ := List.any_eq_true.1 hr
    obtain ⟨hf, hq⟩ := Bool.and_eq_true _ _ ▸ hfq
    obtain ⟨hcorr, hmap⟩ := h.cond ho hc hc' hb hf hq
    rw [← hmap]
    exact (hIH c hc c' hc' _ _ hcorr).symm
  obtain ⟨hc1, hc2⟩ := sameUnder_spec hc
  congr 1
  congr 1
  congr 1
  congr 1
  · exact listKey_map_congr fun x hx => by rw [h.nodeType (ho.mem_iff.1 hx)]
  all_goals refine setKey_congr fun k => ?_
  all_goals simp only [List.mem_map]
  all_goals constructor
  · rintro ⟨l', hl', rfl⟩
    obtain ⟨l, hl, hD, hn, ht⟩ := ht2 l' hl'
    exact ⟨l, hl, by rw [hn, num _ hD, ht]⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨l', hl', hD, hn, ht⟩ := ht1 l hl
    exact ⟨l', hl', by rw [hn, num _ hD, ht]⟩
  · rintro ⟨d', hd', rfl⟩
    obtain ⟨d, hd, hr⟩ := hd2 d' hd'
    exact ⟨d, hd, (ekey d d' hr).symm⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨d', hd', hr⟩ := hd1 d hd
    exact ⟨d', hd', ekey d d' hr⟩
  · rintro ⟨c', hc', rfl⟩
    obtain ⟨c, hc, hr⟩ := hc2 c' hc'
    exact ⟨c, hc, (ckey c hc c' hc' hr).symm⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨c', hc', hr⟩ := hc1 c hc
    exact ⟨c', hc', ckey c hc c' hc' hr⟩

/-- **The target cells correspond**: the renamed graph's target cell is the
target cell renamed. -/
theorem cell : ∀ p r r', (∀ x ∈ p, x ∈ Form.dom O (.mk e ns ts es cs)) → (∀ x ∈ r, x ∈ Form.dom O (.mk e ns ts es cs)) →
    r.Nodup → r'.Nodup → (∀ y, y ∈ r' ↔ ∃ x ∈ r, ρ x = y) → ∀ u ∈ Form.dom O (.mk e ns ts es cs),
      (ρ u ∈ Form.cell (O.map ρ) (.mk e' ns' ts' es' cs') (p.map ρ) r' ↔ u ∈ Form.cell O (.mk e ns ts es cs) p r) :=
  fun _ _ _ hp hr hnd hnd' hr' _ hu => targetCell_map h.inj (fun _ hx => (h.graph hp).colours hx) hr hnd hnd' hr' hu

/-- **A leaf's full key reads no name**: its trace and its own key. -/
theorem fullKey (hIH : ∀ c ∈ cs, ∀ c' ∈ cs', Form.KeyInv c c') {o : List Name} (ho : o.Perm (ns.map (·.name))) :
    JinagaSpec.fullKey (Form.inv (O.map ρ) (.mk e' ns' ts' es' cs')) (Form.leafKey (O.map ρ) (.mk e' ns' ts' es' cs'))
      (o.map ρ) = JinagaSpec.fullKey (Form.inv O (.mk e ns ts es cs)) (Form.leafKey O (.mk e ns ts es cs)) o := by
  rw [JinagaSpec.fullKey, JinagaSpec.fullKey, h.leafKey hIH ho, tracePre_map (inv := Form.inv O (.mk e ns ts es cs)) fun i =>
    (h.graph (p := o.take i) fun x hx => List.mem_append_left _ (ho.mem_iff.1 (List.mem_of_mem_take hx))).invariant]

end Form.Corr

theorem mem_zip_self {x y : Name} : ∀ {l : List Name}, (x, y) ∈ l.zip l ↔ x ∈ l ∧ y = x
  | [] => by simp
  | a :: l => by
    rw [List.zip_cons_cons, List.mem_cons, mem_zip_self, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact ⟨.inl rfl, rfl⟩
      · exact ⟨.inr h, rfl⟩
    · rintro ⟨rfl | h, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨h, rfl⟩

/-- Two orders of the names `U`, without repetition: `alignWith` of them takes
each name of `U` at a place of the second to the name at that place of the
first, keeps every other name, and is a bijection. -/
theorem alignWith_perm {U o₁ o₂ : List Name} (hU : U.Nodup) (h₁ : o₁.Perm U) (h₂ : o₂.Perm U) :
    (∀ x, x ∉ U → alignWith o₁ o₂ x = x) ∧ (∀ x y, (x, y) ∈ o₂.zip o₁ ↔ x ∈ U ∧ y = alignWith o₁ o₂ x) ∧
      (∀ y ∈ U, ∃ x ∈ U, alignWith o₁ o₂ x = y) ∧ ∀ a b, alignWith o₁ o₂ a = alignWith o₁ o₂ b → a = b := by
  have hnd₁ := h₁.nodup_iff.2 hU
  have hnd₂ := h₂.nodup_iff.2 hU
  have hlen := h₂.length_eq.trans h₁.length_eq.symm
  have hkeep : ∀ x, x ∉ U → alignWith o₁ o₂ x = x := fun x hx => by
    have : indexIn x o₂ = none := Option.eq_none_iff_forall_ne_some.2 fun i hi =>
      hx (h₂.mem_iff.1 (mem_iff_indexIn.2 ⟨i, hi⟩))
    simp [alignWith, this]
  have hzip : ∀ x y, (x, y) ∈ o₂.zip o₁ ↔ x ∈ U ∧ y = alignWith o₁ o₂ x := fun x y => by
    rw [mem_zip_iff_align hnd₂ hlen, h₂.mem_iff]
  have hin : ∀ x ∈ U, alignWith o₁ o₂ x ∈ U := fun x hx =>
    h₁.mem_iff.1 (List.of_mem_zip ((hzip x _).2 ⟨hx, rfl⟩)).2
  refine ⟨hkeep, hzip, fun y hy => ?_, fun a b hab => ?_⟩
  · have := (mem_zip_iff_align hnd₁ hlen.symm y _).2 ⟨h₁.mem_iff.2 hy, rfl⟩
    obtain ⟨hx, e⟩ := (hzip _ _).1 (mem_zip_swap this)
    exact ⟨_, hx, e.symm⟩
  · by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
    · have e1 := (mem_zip_iff_align hnd₁ hlen.symm _ _).1 (mem_zip_swap ((hzip a _).2 ⟨ha, rfl⟩))
      have e2 := (mem_zip_iff_align hnd₁ hlen.symm _ _).1 (mem_zip_swap ((hzip b _).2 ⟨hb, rfl⟩))
      rw [e1.2, e2.2, hab]
    · exact absurd (hkeep b hb ▸ hab ▸ hin a ha) hb
    · exact absurd (hkeep a ha ▸ hab.symm ▸ hin b hb) ha
    · rwa [hkeep a ha, hkeep b hb] at hab

theorem alignWith_append_of_mem {p l₁ l₂ : List Name} {x : Name} (hx : x ∈ p) : alignWith (p ++ l₁) (p ++ l₂) x = x := by
  obtain ⟨i, hi⟩ := mem_iff_indexIn.1 hx
  have hlt := (List.getElem?_eq_some_iff.1 (getElem?_indexIn hi)).1
  simp [alignWith, indexIn_append_of_mem hx, hi, List.getElem?_append_left hlt, getElem?_indexIn hi]

theorem alignWith_append_cons {p l₁ l₂ : List Name} {u w : Name} (hu : u ∉ p) :
    alignWith (p ++ w :: l₁) (p ++ u :: l₂) u = w := by
  simp [alignWith, indexIn_append_cons hu]

/-- **Automorphisms prune a form's search**: two leaves of equal key below two
names of a target cell differ by an automorphism of the form that keeps what is
individualized (`leaf_sound`), so every key below the second is one below the
first. It reads the conditions' canonical keys, so it needs them to read no
name (`Form.KeyInv`). -/
theorem Form.autPrunes {O : List Name} {F : Form} (hwf : F.Wf O)
    (hIH : ∀ c ∈ F.conds, ∀ c' ∈ F.conds, Form.KeyInv c c') :
    AutPrunes (F.cell O) (fullKey (F.inv O) (F.leafKey O)) (F.leafKey O)
      fun p r => (p ++ r).Perm (F.nodes.map (·.name)) := by
  obtain ⟨e, ns, ts, es, cs⟩ := F
  intro p r u w o₁ o₂ hI hu hw h₁ h₂ hk o ho
  simp only [Form.nodes] at hI
  have hU : (ns.map (·.name)).Nodup := hwf.1
  have hpr := hI.nodup_iff.2 hU
  have hur := formCell_sub _ _ _ _ _ hu
  have hwr := formCell_sub _ _ _ _ _ hw
  have hp₁ := h₁.perm (formCell_sub _ _) (inv_step hI hU hwr) hU
  have hp₂ := h₂.perm (formCell_sub _ _) (inv_step hI hU hur) hU
  have heq := leaf_sound _ _ O O o₂ o₁ hwf hwf rfl hp₂ hp₁ hk.symm
  obtain ⟨hkeep, hzip, hsurj, hinj⟩ := alignWith_perm hU hp₁ hp₂
  have hmem : ∀ x, x ∈ r ↔ x ∈ ns.map (·.name) ∧ x ∉ p := fun x => by
    rw [← hI.mem_iff, List.mem_append]
    exact ⟨fun h => ⟨.inr h, fun h' => (List.nodup_append.1 hpr).2.2 x h' x h rfl⟩, fun ⟨h, h'⟩ => h.resolve_left h'⟩
  -- `σ` keeps what is individualized and the outer labels, and takes `u` to `w`.
  obtain ⟨q₁, rfl, -⟩ := h₁.shape (formCell_sub _ _) ((List.nodup_append.1 hpr).2.1.filter _)
  obtain ⟨q₂, rfl, -⟩ := h₂.shape (formCell_sub _ _) ((List.nodup_append.1 hpr).2.1.filter _)
  have hfix : ∀ x ∈ p, alignWith (p ++ [w] ++ q₁) (p ++ [u] ++ q₂) x = x := fun x hx => by
    simp only [List.append_assoc]; exact alignWith_append_of_mem hx
  have hσu : alignWith (p ++ [w] ++ q₁) (p ++ [u] ++ q₂) u = w := by
    simp only [List.append_assoc, List.singleton_append]; exact alignWith_append_cons ((hmem u).1 hur).2
  generalize alignWith (p ++ [w] ++ q₁) (p ++ [u] ++ q₂) = σ at hkeep hzip hsurj hinj hfix hσu
  have hOk : ∀ x ∈ O, σ x = x := fun x hx => hkeep x fun hxU => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hxU
    exact hwf.2.1 l hl hx
  have hOσ : O.map σ = O := by rw [List.map_congr_left hOk, List.map_id']
  have hc : Form.Corr O σ (.mk e ns ts es cs) (.mk e ns ts es cs) := by
    refine ⟨hwf, by rw [hOσ]; exact hwf, fun a _ b _ hab => hinj a b hab, ?_⟩
    rw [Form.equivSearch_congr _ _ (π' := (p ++ [u] ++ q₂).zip (p ++ [w] ++ q₁) ++ O.zip O)]
    · exact heq
    rintro ⟨x, y⟩
    rw [List.mem_map, List.mem_append, hzip, mem_zip_self]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨x, hx, rfl, rfl⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact .inl ⟨hx, rfl⟩
      · exact .inr ⟨hx, hOk x hx⟩
    · rintro (⟨hx, rfl⟩ | ⟨hx, rfl⟩)
      · exact ⟨_, List.mem_append_left _ hx, rfl, rfl⟩
      · exact ⟨_, List.mem_append_right _ hx, rfl, hOk _ hx⟩
  have hcell := hc.cell
  have hfk := hc.fullKey hIH (ho.perm (formCell_sub _ _) (inv_step hI hU hur) hU)
  rw [hOσ] at hcell hfk
  have hD : ∀ x ∈ ns.map (·.name), x ∈ Form.dom O (.mk e ns ts es cs) := fun x hx => List.mem_append_left _ hx
  have himg : ∀ y, y ∈ r.filter (· != w) ↔ ∃ x ∈ r.filter (· != u), σ x = y := by
    intro y
    simp only [List.mem_filter, bne_iff_ne, ne_eq, hmem]
    constructor
    · rintro ⟨⟨hy, hyp⟩, hyw⟩
      obtain ⟨x, hx, rfl⟩ := hsurj y hy
      exact ⟨x, ⟨⟨hx, fun hxp => hyp (by rw [hfix x hxp]; exact hxp)⟩, fun e => hyw (e ▸ hσu)⟩, rfl⟩
    · rintro ⟨x, ⟨⟨hx, hxp⟩, hxu⟩, rfl⟩
      refine ⟨⟨hp₁.mem_iff.1 (List.of_mem_zip ((hzip x _).2 ⟨hx, rfl⟩)).2, fun hp' => hxp ?_⟩,
        fun e => hxu (hinj x u (e.trans hσu.symm))⟩
      rw [hinj x (σ x) (hfix _ hp').symm]; exact hp'
  have hmapped := ho.map (fun a _ b _ hab => hinj a b hab) hcell (formCell_sub _ _)
    (fun x hx => (List.mem_append.1 hx).elim (fun h => hD x ((hI.mem_iff).1 (List.mem_append_left _ h)))
      fun h => List.mem_singleton.1 h ▸ hD u ((hmem u).1 hur).1)
    (fun x hx => hD x ((hmem x).1 (List.mem_filter.1 hx).1).1) ((List.nodup_append.1 hpr).2.1.filter _)
    ((List.nodup_append.1 hpr).2.1.filter _) himg
  rw [List.map_append, List.map_congr_left hfix, List.map_id', List.map_singleton, hσu] at hmapped
  exact ⟨o.map σ, hmapped, hfk⟩

/-- **One form, one key**: a form renamed by a correspondence (`Form.Corr`)
has the form's canonical key, inside the outer labels renamed. -/
theorem canon_complete : ∀ (F G : Form) (O : List Name) (ρ : Name → Name), Form.Corr O ρ F G →
    (F.canon O).2 = (G.canon (O.map ρ)).2
  | .mk e ns ts es cs, .mk e' ns' ts' es' cs', O, ρ, h => by
    have hIH : ∀ c₁ ∈ cs ++ cs', ∀ c₂ ∈ cs ++ cs', Form.KeyInv c₁ c₂ :=
      fun c₁ h₁ c₂ h₂ O ρ h => canon_complete c₁ c₂ O ρ h
    have hndF : (ns.map (·.name)).Nodup := h.wf.1
    have hndG : (ns'.map (·.name)).Nodup := h.wf'.1
    obtain ⟨oF, hcF, hF, leF⟩ := Form.canon_least (F := .mk e ns ts es cs) hndF (Form.autPrunes h.wf fun c hc c' hc' =>
      hIH c (List.mem_append_left _ hc) c' (List.mem_append_left _ hc'))
    obtain ⟨oG, hcG, hG, leG⟩ := Form.canon_least (F := .mk e' ns' ts' es' cs') hndG (Form.autPrunes h.wf' fun c hc c' hc' =>
      hIH c (List.mem_append_right _ hc) c' (List.mem_append_right _ hc'))
    have hfk : ∀ {o}, Chosen (Form.cell O (.mk e ns ts es cs)) [] (ns.map (·.name)) o → _ := fun hc =>
      h.fullKey (fun c hc c' hc' => hIH c (List.mem_append_left _ hc) c' (List.mem_append_right _ hc'))
        (hc.perm (formCell_sub _ _) (List.Perm.refl _) hndF)
    have hD : ∀ x ∈ ns.map (·.name), x ∈ Form.dom O (.mk e ns ts es cs) := fun x hx => List.mem_append_left _ hx
    obtain ⟨o, rfl, hc⟩ := hcG.unmap h.inj h.cell (formCell_sub _ _) (p := []) rfl (fun _ h => nomatch h) hD hndF
      hndG h.nodes_iff
    have h2 := leG _ (hcF.map h.inj h.cell (formCell_sub _ _) (fun _ h => nomatch h) hD hndF hndG h.nodes_iff)
    rw [hfk hc, hfk hcF] at h2
    rw [hF, hG]
    exact (hfk hc).symm ▸ List.le_antisymm (leF o hc) h2
termination_by F G => max (sizeOf F) (sizeOf G)
decreasing_by
  all_goals
    rcases List.mem_append.1 h₁ with h₁ | h₁ <;> rcases List.mem_append.1 h₂ with h₂ | h₂ <;>
      have := List.sizeOf_lt_of_mem h₁ <;> have := List.sizeOf_lt_of_mem h₂ <;> simp <;> omega

/-- Two orders of the same length, without repetition: their zip is the graph
of `alignWith` on the first, which is injective there. -/
theorem zip_graph {O O' : List Name} (hnd : O.Nodup) (hnd' : O'.Nodup) (hlen : O.length = O'.length) :
    (∀ p, p ∈ O.zip O' ↔ p ∈ O.map fun x => (x, alignWith O' O x)) ∧
      ∀ a ∈ O, ∀ b ∈ O, alignWith O' O a = alignWith O' O b → a = b := by
  refine ⟨fun ⟨x, y⟩ => ?_, fun a ha b hb hab => ?_⟩
  · rw [mem_zip_iff_align hnd hlen, List.mem_map]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨x, hx, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨hx, rfl⟩
  · have e1 := (mem_zip_iff_align hnd' hlen.symm _ _).1 (mem_zip_swap ((mem_zip_iff_align hnd hlen a _).2 ⟨ha, rfl⟩))
    have e2 := (mem_zip_iff_align hnd' hlen.symm _ _).1 (mem_zip_swap ((mem_zip_iff_align hnd hlen b _).2 ⟨hb, rfl⟩))
    rw [e1.2, e2.2, hab]

end JinagaSpec
