import JinagaSpec.Canonical

/-!
# What the canonical key decides (jinaga-spec#114, #115)

The two halves of the statement that a form's canonical key (`Form.canon`'s
`.2`) decides equivalence, for forms inside their givens in given orders.
jinaga-spec#114 (S2) proves both (`canonKey_sound`, `canonKey_complete`,
`Proofs/Correspond.lean`), and so the iff (`canonKey_iff`). The feed identity
(`FeedIdentity.lean`, `Feed.key_eq_iff`) assumes the second, as a named
hypothesis, not an axiom; `canonKey_complete` discharges it. Here, in a
file that imports only `Canonical.lean`, so S2 can import it.

* `CanonKeySound`: one key, then the canonical orders pair the nodes as an
  equivalence does: the pairing `Specification.correspondences` tries
  (`alignWith` of the two canonical orders) passes the test it filters on.
* `CanonKeyComplete`: equivalent under the pairing of the givens, then one
  key. That a renaming or a reordering of a feed keeps its identity rests on
  this half alone.

Both are stated for two canonical specifications and orders `o`, `o'` of their
used givens, of the same types place by place, the forms inside the givens in
those orders, paired place by place.
-/
namespace JinagaSpec

/-- `F` and `G` are one form under `γ`, a correspondence of the labels around
them: some bijection of their nodes, added to `γ`, relates them
(`Form.equiv`), as `Specification.correspondences` asks of the bijection it
tries. -/
def Form.EquivUnder (γ : List (Name × Name)) (F G : Form) : Prop :=
  ∃ lam : List (Name × Name), (lam.map (·.1)).Perm (F.nodes.map (·.name)) ∧
    (lam.map (·.2)).Perm (G.nodes.map (·.name)) ∧ fresh lam γ = true ∧ F.equiv (lam ++ γ) G = true

/-- The test `Specification.correspondences` applies to a correspondence `γ` of
givens: the nodes of `F` paired with those of `G` by their places in the
canonical orders inside `o` and `o'` (`alignWith`) are a bijection, new to
`γ`, under which the forms are equivalent. -/
def alignedEquiv (F G : Form) (o o' : List Name) : Bool :=
  let γ := o.zip o'
  let lam := F.nodes.map fun l => (l.name, alignWith (G.canon o').1 (F.canon o).1 l.name)
  (lam.map (·.2)).isPerm (G.nodes.map (·.name)) && fresh lam γ && F.equiv (lam ++ γ) G

/-- **One key, one form** (proved: `canonKey_sound`, `Proofs/Correspond.lean`). -/
def CanonKeySound : Prop :=
  ∀ (s t : Specification) (o o' : List Label), s.canonical = true → t.canonical = true →
    o.Perm s.usedGiven → o'.Perm t.usedGiven → o.map (·.type) = o'.map (·.type) →
    (s.form.canon (o.map (·.name))).2 = (t.form.canon (o'.map (·.name))).2 →
    alignedEquiv s.form t.form (o.map (·.name)) (o'.map (·.name)) = true

/-- **One form, one key** (proved: `canonKey_complete`, `Proofs/Correspond.lean`). -/
def CanonKeyComplete : Prop :=
  ∀ (s t : Specification) (o o' : List Label), s.canonical = true → t.canonical = true →
    o.Perm s.usedGiven → o'.Perm t.usedGiven → o.map (·.type) = o'.map (·.type) →
    Form.EquivUnder ((o.map (·.name)).zip (o'.map (·.name))) s.form t.form →
    (s.form.canon (o.map (·.name))).2 = (t.form.canon (o'.map (·.name))).2

end JinagaSpec
