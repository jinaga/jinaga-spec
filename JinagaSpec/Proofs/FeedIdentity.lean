import JinagaSpec.FeedIdentity
import JinagaSpec.Proofs.Correspond
import JinagaSpec.Proofs.Writings

/-!
# One key, one feed (jinaga-spec#115, #129)

`Feed.key_eq_iff`: two canonical feeds have one key exactly when they are one
form with the same start facts under a correspondence of their givens
(`Feed.Corresponds`), with no hypothesis beyond the feeds' Bool checks. The
key is the canonical key of the feed's form with its givens as nodes, each
coloured by its start fact (`Feed.form`, `Feed.colour`), so it rests on what
the canonical key decides of a form whose nodes are coloured (`canon_sound`,
`Form.key_complete`, `canon_nodeKeys`). Its parts:

* **One key, one correspondence** (`Feed.canonGivens_correspond`). Two
  canonical orders of one key give the nodes at each place one type and one
  colour, so a given of one feed is at each place exactly where a given of the
  other is, of its type and start fact (`Feed.start_rel`). The givens in
  canonical order (`Feed.canonGivens`) are then orders of the used givens with
  the same types and start facts place by place, and the canonical orders,
  paired by place, relate the forms with their givens as nodes
  (`canon_sound`): their given pairs are the givens' pairing, and their other
  pairs a bijection of the forms' own nodes (`Pointwise.mem_zip_filter`,
  `Form.equiv_withNodes`). So the pairing of the canonical numberings of the
  givens is a correspondence, which #134 needs.
* **One correspondence, one key.** The correspondence's bijection of the
  nodes, with its pairing of the givens, relates the forms with their givens
  as nodes (`Form.withNodes_equiv`) and keeps the colours, since paired givens
  have one start fact; so the keys are one (`Form.key_complete`).
-/
namespace JinagaSpec

/-! ## Lists -/

theorem pointwise_of_map_eq {α β γ : Type} {k : α → γ} {k' : β → γ} :
    ∀ {l : List α} {l' : List β}, l.map k = l'.map k' → Pointwise (fun a b => k a = k' b) l l'
  | [], [], _ => .nil
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons h.1 (pointwise_of_map_eq h.2)

theorem Pointwise.filterMap {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {φ : α → Option γ}
    {ψ : β → Option δ} (h : ∀ a b, R a b → Option.Rel S (φ a) (ψ b)) :
    ∀ {l l'}, Pointwise R l l' → Pointwise S (l.filterMap φ) (l'.filterMap ψ)
  | _, _, .nil => .nil
  | _, _, .cons (a := a) (b := b) hab t => by
    have hr := h a b hab
    rcases hφ : φ a with _ | c <;> rcases hψ : ψ b with _ | d <;> rw [hφ, hψ] at hr <;> cases hr <;>
      simp only [List.filterMap_cons, hφ, hψ]
    · exact Pointwise.filterMap h t
    · exact .cons ‹_› (Pointwise.filterMap h t)

/-- Two lists related place by place, by a relation under which `P` and `Q`
agree: their zip is the zip of their items with `P` and `Q` and the zip of the
rest. -/
theorem Pointwise.mem_zip_filter {α β : Type} {R : α → β → Prop} {P : α → Bool} {Q : β → Bool}
    (hPQ : ∀ a b, R a b → P a = Q b) : ∀ {l l'}, Pointwise R l l' → ∀ z,
      z ∈ l.zip l' ↔ z ∈ (l.filter P).zip (l'.filter Q) ∨ z ∈ (l.filter (!P ·)).zip (l'.filter (!Q ·))
  | _, _, .nil, z => by simp
  | _, _, .cons (a := a) (b := b) hab t, z => by
    have ih := Pointwise.mem_zip_filter hPQ t z
    cases hb : Q b <;> simp only [List.zip_cons_cons, List.filter_cons, hPQ a b hab, hb, List.mem_cons, ih] <;>
      simp [or_assoc, or_left_comm]

theorem filterMap_map_eq_filter {α β : Type} {φ : α → Option β} {g : β → α} (h : ∀ x e, φ x = some e → g e = x) :
    ∀ l : List α, (l.filterMap φ).map g = l.filter fun x => (φ x).isSome
  | [] => rfl
  | x :: l => by
    cases hx : φ x with
    | none => simp [hx, filterMap_map_eq_filter h l]
    | some e => simp [hx, filterMap_map_eq_filter h l, h x e hx]

theorem Option.Rel.isSome_eq {α β : Type} {r : α → β → Prop} {a : Option α} {b : Option β} (h : Option.Rel r a b) :
    a.isSome = b.isSome := by
  cases h <;> rfl

theorem listKey_ne_nil {α : Type} (k : α → List Nat) (l : List α) : listKey k l ≠ [] := by
  cases l <;> simp [listKey]

theorem refKey_prefixFree : PrefixFree refKey :=
  append_prefixFree nameKey_prefixFree nameKey_prefixFree fun a b h1 h2 => by cases a; cases b; cases h1; cases h2; rfl

/-! ## The givens as nodes -/

theorem Form.withNodes_nodes (gs : List Label) (F : Form) : (F.withNodes gs).nodes = gs ++ F.nodes := by
  cases F; rfl

/-- A form well formed inside `gs`, with them as its nodes too, is well formed
inside nothing. -/
theorem Form.withNodes_wf {F : Form} {gs : List Label} (hnd : (gs.map (·.name)).Nodup) (hF : F.Wf (gs.map (·.name))) :
    (F.withNodes gs).Wf [] := by
  obtain ⟨e, ns, ts, es, cs⟩ := F
  obtain ⟨hnd', hout, hcl⟩ := hF
  obtain ⟨h1, h2, h3⟩ := Form.closed_mk.1 hcl
  have hN : ∀ x, x ∈ (gs ++ ns).map (·.name) ++ [] ↔ x ∈ ns.map (·.name) ++ gs.map (·.name) := fun x => by
    simp only [List.map_append, List.mem_append, List.append_nil]; exact or_comm
  refine ⟨?_, fun _ _ h => by simp at h, Form.closed_mk.2 ⟨fun l hl => ?_, fun d hd => ?_, fun c hc => ?_⟩⟩
  · show ((gs ++ ns).map (·.name)).Nodup
    rw [List.map_append]
    exact List.nodup_append.2 ⟨hnd, hnd', fun a ha b hb hab => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hb; exact hout l hl (hab ▸ ha)⟩
  · rw [List.append_assoc, List.mem_append] at hl
    exact (hN _).2 (hl.elim (fun hl => List.mem_append_right _ (List.mem_map_of_mem hl)) (h1 l))
  · exact ⟨(hN _).2 (h2 d hd).1, (hN _).2 (h2 d hd).2⟩
  · obtain ⟨c1, c2, c3⟩ := h3 c hc
    exact ⟨c1, fun l hl h => c2 l hl ((hN _).1 h), Form.closed_congr _ (fun x => by
      rw [Form.withNodes_nodes]; simp only [List.mem_append, List.map_append, List.not_mem_nil, or_false, Form.nodes]
      exact or_congr_right or_comm) c3⟩

/-- Relating two forms with nodes added relates the forms, when the pairs
relate an added node only to an added node, and the forms' own nodes are not
added ones. -/
theorem Form.equiv_withNodes {F G : Form} {gs gs' : List Label} {π : List (Name × Name)}
    (hF : ∀ l ∈ F.nodes, l.name ∉ gs.map (·.name)) (hG : ∀ l ∈ G.nodes, l.name ∉ gs'.map (·.name))
    (hsep : ∀ q ∈ π, q.1 ∈ gs.map (·.name) ↔ q.2 ∈ gs'.map (·.name))
    (h : (F.withNodes gs).equiv π (G.withNodes gs') = true) : F.equiv π G = true := by
  obtain ⟨e, ns, ts, es, cs⟩ := F
  obtain ⟨e', ns', ts', es', cs'⟩ := G
  obtain ⟨he, hn, rest⟩ := Form.equiv_mk.1 h
  refine Form.equiv_mk.2 ⟨he, sameUnder_eq_true.2 ⟨fun l hl => ?_, fun l' hl' => ?_⟩, rest⟩
  · obtain ⟨l', hl', hr⟩ := (sameUnder_eq_true.1 hn).1 l (List.mem_append_right _ hl)
    refine ⟨l', (List.mem_append.1 hl').resolve_left fun hg => hF l hl ?_, hr⟩
    exact (hsep _ (labelRelated_iff.1 hr).1).2 (List.mem_map_of_mem hg)
  · obtain ⟨l, hl, hr⟩ := (sameUnder_eq_true.1 hn).2 l' (List.mem_append_right _ hl')
    refine ⟨l, (List.mem_append.1 hl).resolve_left fun hg => hG l' hl' ?_, hr⟩
    exact (hsep _ (labelRelated_iff.1 hr).1).1 (List.mem_map_of_mem hg)

/-- Relating two forms, and the added nodes, relates the forms with them. -/
theorem Form.withNodes_equiv {F G : Form} {gs gs' : List Label} {π : List (Name × Name)}
    (hgs : sameUnder (labelRelated π) gs gs' = true) (h : F.equiv π G = true) :
    (F.withNodes gs).equiv π (G.withNodes gs') = true := by
  obtain ⟨e, ns, ts, es, cs⟩ := F
  obtain ⟨e', ns', ts', es', cs'⟩ := G
  obtain ⟨he, hn, rest⟩ := Form.equiv_mk.1 h
  obtain ⟨g1, g2⟩ := sameUnder_eq_true.1 hgs
  obtain ⟨n1, n2⟩ := sameUnder_eq_true.1 hn
  refine Form.equiv_mk.2 ⟨he, sameUnder_eq_true.2 ⟨fun l hl => ?_, fun l' hl' => ?_⟩, rest⟩
  · rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨l', hl', hr⟩ := g1 l hl; exact ⟨l', List.mem_append_left _ hl', hr⟩
    · obtain ⟨l', hl', hr⟩ := n1 l hl; exact ⟨l', List.mem_append_right _ hl', hr⟩
  · rcases List.mem_append.1 hl' with hl' | hl'
    · obtain ⟨l, hl, hr⟩ := g2 l' hl'; exact ⟨l, List.mem_append_left _ hl, hr⟩
    · obtain ⟨l, hl, hr⟩ := n2 l' hl'; exact ⟨l, List.mem_append_right _ hl, hr⟩

/-! ## A feed's givens -/

variable {f g : Feed}

theorem Feed.used_map (f : Feed) : f.used.map (·.1) = f.spec.usedGiven := by
  simp [Feed.used, Feed.spec, Specification.usedGiven, usedGivens, List.filter_map, Function.comp_def]

theorem Feed.names_used (f : Feed) : f.used.map (·.1.name) = f.spec.usedGiven.map (·.name) := by
  rw [← f.used_map, List.map_map]; rfl

theorem Feed.start_some {x : Name} {e : Label × FactRef} (h : f.start x = some e) : e ∈ f.used ∧ e.1.name = x :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem Feed.start_isSome {x : Name} : (f.start x).isSome ↔ x ∈ f.used.map (·.1.name) := by
  simp [Feed.start, List.find?_isSome]

theorem Feed.start_of_mem (hf : f.spec.canonical = true) {e : Label × FactRef} (he : e ∈ f.used) :
    f.start e.1.name = some e := by
  have hnd : (f.used.map fun e : Label × FactRef => e.1.name).Nodup := f.names_used ▸ (canonical_spec hf).1
  exact find?_key hnd he

theorem Feed.colour_of_mem (hf : f.spec.canonical = true) {e : Label × FactRef} (he : e ∈ f.used) :
    f.colour e.1.name = refKey e.2 := by
  simp [Feed.colour, f.start_of_mem hf he]

/-- The form with the givens as nodes is well formed inside nothing. -/
theorem Feed.form_wf (hf : f.spec.canonical = true) : f.form.Wf [] :=
  Form.withNodes_wf (by rw [List.map_map]; exact f.names_used ▸ (canonical_spec hf).1)
    (Specification.form_wf hf (by rw [List.map_map, ← f.names_used]; rfl))

/-- The form's own nodes are no givens. -/
theorem Feed.not_given (hf : f.spec.canonical = true) : ∀ l ∈ f.spec.form.nodes, l.name ∉ f.used.map (·.1.name) :=
  fun l hl h => (Specification.form_wf hf (.refl _)).2.1 l hl (f.names_used ▸ h)

/-- Two nodes keyed alike: both givens, of one type and start fact, or
neither. -/
theorem Feed.start_rel (hf : f.spec.canonical = true) (hg : g.spec.canonical = true) {x y : Name}
    (h : nodeKey f.colour f.form.nodes x = nodeKey g.colour g.form.nodes y) :
    Option.Rel (fun e e' => typeAndStart e = typeAndStart e') (f.start x) (g.start y) := by
  obtain ⟨⟨ht, hc⟩, -⟩ := nodeKey_split (r := []) (r' := []) (by simpa using h)
  simp only [Feed.colour] at hc
  have ty : ∀ {f : Feed}, f.spec.canonical = true → ∀ {x e}, f.start x = some e → nodeType f.form.nodes x = e.1.type :=
    fun hf _ _ he => by
      obtain ⟨hm, rfl⟩ := Feed.start_some he
      exact nodeType_of_mem (Feed.form_wf hf).1
        (by rw [Feed.form, Form.withNodes_nodes]; exact List.mem_append_left _ (List.mem_map_of_mem hm))
  cases hx : f.start x <;> cases hy : g.start y <;> simp only [hx, hy, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none] at hc
  · exact .none
  · exact absurd hc.symm (List.append_ne_nil_of_left_ne_nil (listKey_ne_nil _ _) _)
  · exact absurd hc (List.append_ne_nil_of_left_ne_nil (listKey_ne_nil _ _) _)
  · rename_i e e'
    exact .some (Prod.ext ((ty hf hx).symm.trans (ht.trans (ty hg hy))) (refKey_prefixFree e.2 e'.2 [] [] (by simpa using hc)).1)

/-! ## One key, one correspondence -/

/-- **The canonical numberings of the givens give a correspondence**: two
canonical feeds of one key correspond by pairing their used givens as their
canonical orders number them. -/
theorem Feed.canonGivens_correspond (hf : f.spec.canonical = true) (hg : g.spec.canonical = true)
    (h : f.key = g.key) :
    f.canonGivens.Perm f.used ∧ g.canonGivens.Perm g.used ∧
      f.canonGivens.map typeAndStart = g.canonGivens.map typeAndStart ∧
      Form.EquivUnder ((f.canonGivens.map (·.1.name)).zip (g.canonGivens.map (·.1.name))) f.spec.form g.spec.form := by
  have hF := f.form_wf hf
  have hG := g.form_wf hg
  have hp := f.form.canon_perm [] f.colour hF.1
  have hp' := g.form.canon_perm [] g.colour hG.1
  have hpw := (pointwise_of_map_eq (canon_nodeKeys h)).mono fun _ _ => f.start_rel hf hg
  have hiff : ∀ a b, Option.Rel (fun e e' => typeAndStart e = typeAndStart e') (f.start a) (g.start b) →
      (f.start a).isSome = (g.start b).isSome := fun _ _ => Option.Rel.isSome_eq
  have hnot : ∀ a b, Option.Rel (fun e e' => typeAndStart e = typeAndStart e') (f.start a) (g.start b) →
      (!(f.start a).isSome) = !(g.start b).isSome := fun a b h => by rw [hiff a b h]
  -- The givens in canonical order, and the rest.
  have perm : ∀ {f : Feed}, f.spec.canonical = true → ∀ {o : List Name}, o.Perm (f.form.nodes.map (·.name)) →
      (o.filterMap f.start).Perm f.used ∧ (o.filter fun x => !(f.start x).isSome).Perm (f.spec.form.nodes.map (·.name)) := by
    intro f hf o ho
    rw [Feed.form, Form.withNodes_nodes, List.map_append, List.map_map] at ho
    have hu : ∀ x ∈ f.spec.form.nodes.map (·.name), f.start x = none := fun x hx => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      exact Option.not_isSome_iff_eq_none.1 fun h => f.not_given hf l hl (Feed.start_isSome.1 h)
    constructor
    · refine (ho.filterMap _).trans ?_
      rw [List.filterMap_append, List.filterMap_eq_nil_iff.2 hu, List.append_nil, List.filterMap_map]
      conv => rhs; rw [← List.filterMap_some (l := f.used)]
      exact .of_eq (filterMap_congr_mem fun e he => f.start_of_mem hf he)
    · refine (ho.filter _).trans ?_
      rw [List.filter_append, List.filter_eq_nil_iff.2 fun x hx => by simp [Feed.start_isSome.2 (by simpa using hx)],
        List.filter_eq_self.2 fun x hx => by simp [hu x hx]]
      rfl
  have hnames := fun {f : Feed} => filterMap_map_eq_filter (φ := f.start) (g := (·.1.name)) fun _ _ h => (Feed.start_some h).2
  have heq := canon_sound f.form g.form [] [] f.colour g.colour hF hG rfl h
  unfold Feed.canonGivens
  generalize (f.form.canon [] f.colour).1 = o at hp hpw heq ⊢
  generalize (g.form.canon [] g.colour).1 = o' at hp' hpw heq ⊢
  obtain ⟨hpf, hrf⟩ := perm hf hp
  obtain ⟨hpg, hrg⟩ := perm hg hp'
  refine ⟨hpf, hpg, (hpw.filterMap fun _ _ h => h).map_eq fun _ _ h => h, ?_⟩
  rw [hnames, hnames]
  have hlen := (Pointwise.filter hnot hpw).length_eq
  have hside : ∀ {f : Feed} {x : Name}, x ∈ (f.used.map (·.1)).map (·.name) ↔ (f.start x).isSome := by
    intro f x; rw [List.map_map, Feed.start_isSome]; rfl
  refine ⟨(o.filter fun x => !(f.start x).isSome).zip (o'.filter fun x => !(g.start x).isSome),
    by rw [List.map_fst_zip (Nat.le_of_eq hlen)]; exact hrf, by rw [List.map_snd_zip (Nat.le_of_eq hlen.symm)]; exact hrg,
    fresh_iff.2 ⟨?_, ?_, fun p hp q hq => ?_⟩, Form.equiv_withNodes (fun l hl h => f.not_given hf l hl (by rwa [List.map_map] at h))
      (fun l hl h => g.not_given hg l hl (by rwa [List.map_map] at h)) (fun q hq => ?_) ?_⟩
  · rw [List.map_fst_zip (Nat.le_of_eq hlen)]; exact (hp.nodup_iff.2 hF.1).filter _
  · rw [List.map_snd_zip (Nat.le_of_eq hlen.symm)]; exact (hp'.nodup_iff.2 hG.1).filter _
  · obtain ⟨h1, h2⟩ := List.of_mem_zip hp
    obtain ⟨h3, h4⟩ := List.of_mem_zip hq
    simp only [List.mem_filter] at h1 h2 h3 h4
    exact ⟨fun e => by simp [e, h3.2] at h1, fun e => by simp [e, h4.2] at h2⟩
  · rw [hside, hside]
    rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨h1, h2⟩ := List.of_mem_zip hq <;>
      simp only [List.mem_filter] at h1 h2 <;> revert h1 h2 <;>
      cases (f.start q.1).isSome <;> cases (g.start q.2).isSome <;> simp
  · rw [Form.equiv_congr _ _ (π' := o.zip o' ++ [].zip []) fun z => by
      simp only [List.mem_append, hpw.mem_zip_filter hiff, List.zip_nil_left, List.not_mem_nil, or_false]; exact or_comm]
    exact heq
/-! ## One correspondence, one key -/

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

/-- A node of the form's own has no colour. -/
theorem Feed.colour_node (hf : f.spec.canonical = true) {x : Name} (hx : x ∈ f.spec.form.nodes.map (·.name)) :
    f.colour x = [] := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  simp [Feed.colour, Option.not_isSome_iff_eq_none.1 fun h => f.not_given hf l hl (Feed.start_isSome.1 h)]

/-- **One correspondence, one key**: the correspondence's bijection of the
nodes, with its pairing of the givens, relates the forms with their givens as
nodes and keeps the colours. -/
theorem Feed.key_of_corresponds (hf : f.spec.canonical = true) (hg : g.spec.canonical = true) :
    f.Corresponds g → f.key = g.key := by
  rintro ⟨p, q, hp, hq, ht, lam, h1, h2, -, heq⟩
  have hlen : p.length = q.length := by simpa using congrArg List.length ht
  have hz := typeAndStart_halves ht
  have hγ1 : ((p.map (·.1.name)).zip (q.map (·.1.name))).map (·.1) = p.map (·.1.name) :=
    List.map_fst_zip (by simp [hlen])
  have hγ2 : ((p.map (·.1.name)).zip (q.map (·.1.name))).map (·.2) = q.map (·.1.name) :=
    List.map_snd_zip (by simp [hlen])
  have hn : ∀ {f : Feed}, f.form.nodes.map (·.name) = f.used.map (·.1.name) ++ f.spec.form.nodes.map (·.name) := by
    intro f; rw [Feed.form, Form.withNodes_nodes, List.map_append, List.map_map]; rfl
  have k1 : ((lam ++ (p.map (·.1.name)).zip (q.map (·.1.name))).map (·.1)).Perm (f.form.nodes.map (·.name)) := by
    rw [List.map_append, hγ1, hn]; exact (h1.append (hp.map _)).trans List.perm_append_comm
  have k2 : ((lam ++ (p.map (·.1.name)).zip (q.map (·.1.name))).map (·.2)).Perm (g.form.nodes.map (·.name)) := by
    rw [List.map_append, hγ2, hn]; exact (h2.append (hq.map _)).trans List.perm_append_comm
  have hγ : ∀ c ∈ (p.map (·.1.name)).zip (q.map (·.1.name)), ∃ z ∈ p.zip q, c = (z.1.1.name, z.2.1.name) :=
    fun c hc => by rw [List.zip_map] at hc; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hc; exact ⟨z, hz, rfl⟩
  have hgs : sameUnder (labelRelated (lam ++ (p.map (·.1.name)).zip (q.map (·.1.name)))) (f.used.map (·.1))
      (g.used.map (·.1)) = true := by
    refine sameUnder_eq_true.2 ⟨fun l hl => ?_, fun l' hl' => ?_⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
      obtain ⟨e', hz'⟩ := exists_mem_zip hlen (hp.mem_iff.2 he)
      exact ⟨e'.1, List.mem_map_of_mem (hq.mem_iff.1 (List.of_mem_zip hz').2), labelRelated_iff.2
        ⟨List.mem_append_right _ (by rw [List.zip_map]; exact List.mem_map_of_mem hz'), congrArg Prod.fst (hz _ hz')⟩⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 hl'
      obtain ⟨e, hz'⟩ := exists_mem_zip hlen.symm (hq.mem_iff.2 he')
      have hz' := mem_zip_swap hz'
      exact ⟨e.1, List.mem_map_of_mem (hp.mem_iff.1 (List.of_mem_zip hz').1), labelRelated_iff.2
        ⟨List.mem_append_right _ (by rw [List.zip_map]; exact List.mem_map_of_mem hz'), congrArg Prod.fst (hz _ hz')⟩⟩
  refine Form.key_complete List.nodup_nil List.nodup_nil rfl (f.form_wf hf) (g.form_wf hg) k1
    (fresh_iff.2 ⟨k1.nodup_iff.2 (f.form_wf hf).1, k2.nodup_iff.2 (g.form_wf hg).1, by simp⟩)
    (by rw [List.zip_nil_left, List.append_nil]; exact Form.withNodes_equiv hgs heq) fun c hc => ?_
  rcases List.mem_append.1 hc with hc | hc
  · rw [f.colour_node hf (h1.mem_iff.1 (List.mem_map_of_mem hc)), g.colour_node hg (h2.mem_iff.1 (List.mem_map_of_mem hc))]
  · obtain ⟨z, hz', rfl⟩ := hγ c hc
    obtain ⟨m1, m2⟩ := List.of_mem_zip hz'
    rw [f.colour_of_mem hf (hp.mem_iff.1 m1), g.colour_of_mem hg (hq.mem_iff.1 m2)]
    exact congrArg refKey (congrArg Prod.snd (hz _ hz')).symm

/-- **One key, one feed**: two canonical feeds have one key exactly when they
are one form with the same start facts under a correspondence of their
givens. -/
theorem Feed.key_eq_iff (hf : f.spec.canonical = true) (hg : g.spec.canonical = true) :
    f.key = g.key ↔ f.Corresponds g :=
  ⟨fun h => ⟨_, _, Feed.canonGivens_correspond hf hg h⟩, Feed.key_of_corresponds hf hg⟩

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
under a correspondence of their givens. -/
theorem Feed.text_eq_iff {f g : Feed} (hf : f.spec.canonical = true)
    (hg : g.spec.canonical = true) : f.text = g.text ↔ f.Corresponds g :=
  ⟨fun h => (Feed.key_eq_iff hf hg).1 (keyText_inj h), fun h => congrArg keyText ((Feed.key_eq_iff hf hg).2 h)⟩

end JinagaSpec
