import JinagaSpec.Canonical

/-!
# What the canonical key decides (jinaga-spec#114, #115)

What it means for two forms to be one form, and the two halves of the
statement that a form's canonical key (`Form.canon`'s `.2`) decides it, for
forms inside their givens in given orders. `Specification.correspondences`
compares only keys; these statements say what that comparison decides,
independently of it. jinaga-spec#114 (S2) proves both halves
(`canonKey_sound`, `canonKey_complete`, `Proofs/Correspond.lean`), and so the
iff (`canonKey_iff`), on which the feed identity (`FeedIdentity.lean`,
`Feed.key_eq_iff`) rests. Here, in a file that imports only `Canonical.lean`,
so `Canonical.lean`'s consumers can import it.

* `Form.equiv`: two forms are one form under a correspondence `π` of
  the labels around them when `π` relates their nodes, typed facts and edges
  (an edge may be written from either end), and each condition of either to a
  condition of the other with the same flag, under `π` extended by some
  bijection of the two conditions' own nodes (`bijections`). It reads no
  canonical key, and is what equivalence means: nothing runs it, since
  `Specification.correspondences` compares keys.
* `Form.EquivUnder`: some bijection of the two forms' nodes, added to `γ`,
  makes them one form.
* `CanonKeySound`: one key, then equivalent under the pairing of the givens.
* `CanonKeyComplete`: equivalent under the pairing of the givens, then one
  key. That a feed of corresponding givens has the same identity rests on
  this half, for coloured forms (`Form.key_complete`, used by
  `Feed.key_of_corresponds`).

Both are stated for two canonical specifications and orders `o`, `o'` of their
used givens, of the same types place by place, the forms inside the givens in
those orders, paired place by place.
-/
namespace JinagaSpec

/-- `λ` pairs labels new to `π`, each once on each side. -/
def fresh (lam π : List (Name × Name)) : Bool :=
  (lam.map (·.1)).Nodup && (lam.map (·.2)).Nodup &&
    lam.all fun (a, b) => π.all fun (c, d) => a != c && b != d

def related (π : List (Name × Name)) (a b : Name) : Bool := π.contains (a, b)

def labelRelated (π : List (Name × Name)) (l l' : Label) : Bool := related π l.name l'.name && l.type == l'.type

/-- The same path condition under `π`, as written or from its other end. -/
def edgeRelated (π : List (Name × Name)) (e e' : Edge) : Bool :=
  (related π e.1 e'.1 && related π e.2.labelRight e'.2.labelRight &&
      e.2.rolesLeft == e'.2.rolesLeft && e.2.rolesRight == e'.2.rolesRight) ||
    (related π e.1 e'.2.labelRight && related π e.2.labelRight e'.1 &&
      e.2.rolesLeft == e'.2.rolesRight && e.2.rolesRight == e'.2.rolesLeft)

/-- Each item of `xs` is related to some item of `ys`, and each item of `ys`
to some item of `xs`. -/
def sameUnder {α β : Type} (r : α → β → Bool) (xs : List α) (ys : List β) : Bool :=
  xs.all (fun x => ys.any (r x)) && ys.all fun y => xs.any (r · y)

/-- `F` and `F'` are one form under the correspondence `π`, which relates
their nodes and every label around them: related nodes, typed facts and
edges, and each condition related to one of the other with the same flag,
under `π` extended by some bijection of the conditions' own nodes. -/
def Form.equiv (π : List (Name × Name)) : Form → Form → Bool
  | .mk e ns ts es cs, .mk e' ns' ts' es' cs' =>
    e == e' && sameUnder (labelRelated π) ns ns' && sameUnder (labelRelated π) ts ts' &&
      sameUnder (edgeRelated π) es es' &&
      cs.attach.all (fun c => cs'.any fun c' =>
        (bijections c.1.nodes c'.nodes).any fun lam => fresh lam π && Form.equiv (lam ++ π) c.1 c') &&
      cs'.all fun c' => cs.attach.any fun c =>
        (bijections c.1.nodes c'.nodes).any fun lam => fresh lam π && Form.equiv (lam ++ π) c.1 c'
termination_by F _ => sizeOf F
decreasing_by all_goals (have := List.sizeOf_lt_of_mem c.2; simp; omega)

/-- `F` and `G` are one form under `γ`, a correspondence of the labels around
them: some bijection of their nodes, new to `γ` and added to it, relates them
(`Form.equiv`). -/
def Form.EquivUnder (γ : List (Name × Name)) (F G : Form) : Prop :=
  ∃ lam : List (Name × Name), (lam.map (·.1)).Perm (F.nodes.map (·.name)) ∧
    (lam.map (·.2)).Perm (G.nodes.map (·.name)) ∧ fresh lam γ = true ∧ F.equiv (lam ++ γ) G = true

/-- **One key, one form** (proved: `canonKey_sound`, `Proofs/Correspond.lean`). -/
def CanonKeySound : Prop :=
  ∀ (s t : Specification) (o o' : List Label), s.canonical = true → t.canonical = true →
    o.Perm s.usedGiven → o'.Perm t.usedGiven → o.map (·.type) = o'.map (·.type) →
    (s.form.canon (o.map (·.name))).2 = (t.form.canon (o'.map (·.name))).2 →
    Form.EquivUnder ((o.map (·.name)).zip (o'.map (·.name))) s.form t.form

/-- **One form, one key** (proved: `canonKey_complete`, `Proofs/Correspond.lean`). -/
def CanonKeyComplete : Prop :=
  ∀ (s t : Specification) (o o' : List Label), s.canonical = true → t.canonical = true →
    o.Perm s.usedGiven → o'.Perm t.usedGiven → o.map (·.type) = o'.map (·.type) →
    Form.EquivUnder ((o.map (·.name)).zip (o'.map (·.name))) s.form t.form →
    (s.form.canon (o.map (·.name))).2 = (t.form.canon (o'.map (·.name))).2

end JinagaSpec
