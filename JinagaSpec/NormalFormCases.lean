import JinagaSpec.ContentCases

/-!
# Normal form vectors (jinaga-spec#104, jinaga-spec#114)

Specifications for the normal form vectors (`vectors/normal-form/`), each
with its normal form, byte for byte: specifications whose unknowns tie, which
only canonical labelling names alike for every writing; the hard cases the
fuelled search refused (path trees, nests, lopsided trees, alike negative
conditions); and pairs of specifications that are, or are not, one writing.
-/
namespace JinagaSpec

/-- A tree under the given `g`: `a, b` under the given, `c, d` under `a` and
`e` under `b`. The leaves `c`, `d`, `e` tie for the first number, all the
other nodes named `u` alike, but `e` is not like the other two: a search
that follows only the first of them has two normal forms for the tree
written `a` first and `b` first (jinaga-spec#104). -/
def tiedUnknowns (bFirst : Bool) : Specification :=
  let up : List Role := [{ name := "parent", predecessorType := "Node" }]
  let node (n parent : Name) : Match := .mk { name := n, type := "Node" } [.path ⟨up, parent, []⟩]
  let a := node "a" "g"; let b := node "b" "g"
  let c := node "c" "a"; let d := node "d" "a"; let e := node "e" "b"
  { given := [{ name := "g", type := "Node" }], matchList := if bFirst then [b, a, e, c, d] else [a, b, c, d, e],
    projection := .fact "a" }

private def child (n t role parentType parent : Name) : Match :=
  .mk { name := n, type := t } [.path ⟨[{ name := role, predecessorType := parentType }], parent, []⟩]

/-- One match under the given with `e` negative conditions alike. -/
def alikeNegatives (e : Nat) : Specification :=
  { given := [{ name := "g", type := "G" }],
    matchList := [.mk { name := "a", type := "A" } (.path ⟨[{ name := "g", predecessorType := "G" }], "g", []⟩ ::
      (List.range e).map fun i => .existential false [child s!"x{i}" "X" "a" "A" "a"])],
    projection := .fact "a" }

/-- `k` matches under the given, each with `j` matches joined to it by a path
condition, all of one type at each depth. -/
def pathTree (k j : Nat) : Specification :=
  { given := [{ name := "g", type := "G" }],
    matchList := (List.range k).map (fun i => child s!"a{i}" "A" "g" "G" "g") ++
      (List.range k).flatMap fun i => (List.range j).map fun l => child s!"b{i}_{l}" "B" "a" "A" s!"a{i}",
    projection := .fact "g" }

/-- `m` nodes under the given, the `i`th with `i + 1` nodes under it, all of
one type: the leaves tie, and no symmetry takes a leaf to one under another
parent. -/
def lopsidedTree (m : Nat) : Specification :=
  { given := [{ name := "g", type := "Node" }],
    matchList := (List.range m).map (fun i => child s!"a{i}" "Node" "parent" "Node" "g") ++
      (List.range m).flatMap fun i => (List.range (i + 1)).map fun l =>
        child s!"c{i}_{l}" "Node" "parent" "Node" s!"a{i}",
    projection := .fact "g" }

/-- `k` matches under the given, each with a condition that `j` matches
joined to it must satisfy, all of one type at each depth. -/
def nestTree (k j : Nat) : Specification :=
  { given := [{ name := "g", type := "G" }],
    matchList := (List.range k).map fun i =>
      .mk { name := s!"a{i}", type := "A" } [.path ⟨[{ name := "g", predecessorType := "G" }], "g", []⟩,
        .existential true ((List.range j).map fun l => child s!"b{i}_{l}" "B" "a" "A" s!"a{i}")],
    projection := .fact "g" }

/-- The specification with each label `x` of its matches and projection named
`r_x`: a legal renaming, for the renamed pair. -/
def renamedAll (s : Specification) : Specification := s.relabel fun x =>
  if s.given.any (·.name == x) then x else "r_" ++ x

/-- Three unknowns of one type told apart only by their roles and how they
join: the colours refinement gives them, the roles included, order them, each
in a cell of its own. -/
def rolesDecide : Specification :=
  let path (role t y : Name) : Condition := .path ⟨[{ name := role, predecessorType := t }], y, []⟩
  { given := [{ name := "g", type := "G" }],
    matchList := [.mk { name := "x0", type := "A" } [path "q" "G" "g", path "p" "G" "g"],
      .mk { name := "x1", type := "A" } [path "q" "A" "x0"],
      .mk { name := "x2", type := "A" } [path "p" "A" "x0", path "p" "A" "x1"]],
    projection := .composite [] }

/-- Two unknowns joined to the given by the roles `q` and `p`, and one more
below each, joined by the other role. Refinement that ignores roles ties the
two pairs, and the least key of the leaves it then compares is another
numbering. -/
def rolesChain : Specification :=
  let path (role t y : Name) : Condition := .path ⟨[{ name := role, predecessorType := t }], y, []⟩
  { given := [{ name := "g", type := "G" }],
    matchList := [.mk { name := "x0", type := "A" } [path "q" "G" "g"],
      .mk { name := "x1", type := "A" } [path "p" "G" "g"],
      .mk { name := "x2", type := "A" } [path "q" "A" "x1"],
      .mk { name := "y0", type := "A" } [path "p" "A" "x0"]],
    projection := .composite [] }

/-- Two child specifications alike but for their names, each with one unknown
of type `A` joined to the given; `swapped` names the first child's unknown
`y` and the second's `x`, a legal renaming. The unknowns are told apart only
by the component they are in. -/
def twoChildren (swapped : Bool) : Specification :=
  let child (n x : Name) : Component :=
    .specification n [.mk { name := x, type := "A" } [.path ⟨[{ name := "g", predecessorType := "G" }], "g", []⟩]]
      (.composite [])
  { given := [{ name := "g", type := "G" }], matchList := [],
    projection := .composite (if swapped then [child "first" "y", child "second" "x"]
      else [child "first" "x", child "second" "y"]) }

/-- Nodes `A`, each joined to the given, and edges `B`, each naming two nodes
by the roles `l` and `r`: the nodes in `m` cycles of three and `m` of four.
Well formed and rooted; refinement alone tells no node of a cycle of three
from one of a cycle of four. Without invariant pruning, and without first
leaves that follow the invariant order, the search is exponential in `m`;
with them, polynomial. -/
def cycleFamily (m : Nat) : Specification :=
  let node (x : Name) : Match := .mk { name := x, type := "A" } [.path ⟨[{ name := "group", predecessorType := "G" }], "g", []⟩]
  let edge (x l r : Name) : Match := .mk { name := x, type := "B" }
    [.path ⟨[{ name := "l", predecessorType := "A" }], l, []⟩, .path ⟨[{ name := "r", predecessorType := "A" }], r, []⟩]
  let cycle (pre : String) (n : Nat) : List Match × List Match :=
    ((List.range n).map fun i => node s!"{pre}a{i}",
      (List.range n).map fun i => edge s!"{pre}b{i}" s!"{pre}a{i}" s!"{pre}a{(i + 1) % n}")
  let cs := (List.range m).flatMap fun k => [cycle s!"t{k}" 3, cycle s!"f{k}" 4]
  { given := [{ name := "g", type := "G" }], matchList := cs.flatMap (·.1) ++ cs.flatMap (·.2),
    projection := .composite [] }

/-- Unknowns of one type in two cycles, of three and of four, each naming the
next by one role: every unknown has one edge out and one in, so refinement
alone tells none apart, though one of the cycle of three is not one of the
cycle of four. Written with the cycle of three first, or of four. -/
def cycles (threeFirst : Bool) : Specification :=
  let next (x y : Name) : Match := .mk { name := x, type := "A" } [.path ⟨[{ name := "next", predecessorType := "A" }], y, []⟩]
  let three := [next "a0" "a1", next "a1" "a2", next "a2" "a0"]
  let four := [next "b0" "b1", next "b1" "b2", next "b2" "b3", next "b3" "b0"]
  { given := [{ name := "g", type := "G" }], matchList := if threeFirst then three ++ four else four ++ three,
    projection := .composite [] }

/-- A normal form case: a specification and, for a pair, another, with
whether the two are one writing (`same`). -/
structure NormalFormCase where
  name : String
  description : String
  share : Specification
  other : Option Specification := none
  same : Bool := true
  /-- For a pair whose other is the specification renamed: the renaming, as
  pairs (`renamingOf`). -/
  renamedBy : List (Name × Name) := []
  /-- The mutants of the procedure this case catches by another normal form,
  by label (`labelMutants`, `LabelMutants.lean`). -/
  catches : List String := []
  /-- The mutants it catches by another canonical key (`Specification.canonKey`). -/
  catchesByKey : List String := []

def normalFormCases : List NormalFormCase := [
  { name := "tied-unknowns-a-first"
    description := "Leaves that tie for the first number and are not alike (`tiedUnknowns`), written `a` first. Numbering the unknowns in the order written, or following only the first of a tied cell, finds another normal form for one of the two writings."
    share := tiedUnknowns false },
  { name := "tied-unknowns-b-first"
    description := "The same tree written `b` first: the same normal form."
    share := tiedUnknowns true },
  { name := "roles-decide-the-order"
    description := "Three unknowns of one type, told apart by their roles and how they join (`rolesDecide`). Refinement that ignores roles orders them otherwise, so finds another normal form."
    share := rolesDecide, catches := ["refinement that ignores roles"] },
  { name := "roles-chain"
    description := "Two unknowns joined to the given by different roles, and one below each by the other role (`rolesChain`). Refinement that ignores roles ties them, and finds another normal form."
    share := rolesChain, catches := ["refinement that ignores roles"] },
  { name := "children-named-apart"
    description := "Two child specifications alike but for their names, one unknown of one type in each, and the same with their unknowns' names exchanged (`twoChildren`): a legal renaming, so one normal form (`normalize_relabel`). Only the component a child's unknown is in tells it from the other's."
    share := twoChildren false, other := some (twoChildren true) },
  { name := "alike-negatives"
    description := "One match with five alike negative conditions: their unknowns are one cell, each a symmetry of the others."
    share := alikeNegatives 5 },
  { name := "alike-negatives-8"
    description := "One match with eight alike negative conditions. The fuelled search took nearly a second; canonical labelling finds one leaf below each cell and prunes the rest by the automorphisms it finds."
    share := alikeNegatives 8 },
  { name := "path-tree"
    description := "Three matches under the given, each with two joined to it by a path condition. Some exchanges are symmetries (two subtrees), some are not (a leaf and one under another parent)."
    share := pathTree 3 2, catches := ["another target-cell rule (the first largest cell)"] },
  { name := "path-tree-4x3"
    description := "Four matches under the given, each with three joined to it: the fuelled search refused it."
    share := pathTree 4 3, catches := ["another target-cell rule (the first largest cell)"] },
  { name := "nest-4x3"
    description := "Four matches under the given, each with a condition that three matches joined to it must satisfy: the fuelled search refused it."
    share := nestTree 4 3, catches := ["another target-cell rule (the first largest cell)"] },
  { name := "lopsided-tree"
    description := "Four nodes under the given with one, two, three and four under them, all of one type: the leaves tie with no symmetry across parents. Refinement tells the parents apart by how many they have under them, so one leaf is reached. The fuelled search refused it."
    share := lopsidedTree 4, catches := ["another target-cell rule (the first largest cell)"],
    catchesByKey := ["another target-cell rule (the first non-trivial cell)"] },
  { name := "lopsided-tree-5"
    description := "Five nodes under the given with one to five under them: the fuelled search refused it."
    share := lopsidedTree 5, catches := ["another target-cell rule (the first largest cell)"],
    catchesByKey := ["another target-cell rule (the first non-trivial cell)"] },
  { name := "cycles-of-three-and-four"
    description := "Two cycles of one type, of three and of four (`cycles`), written either way: refinement tells no unknown apart, and individualizing one of each gives different leaves. One normal form; taking the search's first leaf, not the least, finds two."
    share := cycles true, other := some (cycles false) },
  { name := "cycle-family-1"
    description := "One cycle of three and one of four, nodes joined to the given and edges naming two nodes (`cycleFamily 1`). With invariant pruning, and first leaves that follow the invariant order, the family's search grows polynomially in the number of cycles; without them, exponentially."
    share := cycleFamily 1 },
  { name := "cycle-family-2"
    description := "Two cycles of three and two of four (`cycleFamily 2`)."
    share := cycleFamily 2 },
  { name := "cycle-family-3"
    description := "Three cycles of three and three of four (`cycleFamily 3`)."
    share := cycleFamily 3 },
  { name := "cycle-family-4"
    description := "Four cycles of three and four of four (`cycleFamily 4`): 56 unknowns."
    share := cycleFamily 4 },
  { name := "renamed"
    description := "The path tree with every unknown renamed: one writing, so one normal form (`normalize_relabel`)."
    share := pathTree 3 2, other := some (renamedAll (pathTree 3 2)) },
  { name := "renaming-exchanges"
    description := "The tree of `tiedUnknowns` with `a` and `b`, and `c` and `e`, exchanged: a legal renaming (`isLegalRenaming`), so one normal form (`normalize_relabel`)."
    share := tiedUnknowns false, renamedBy := [("a", "b"), ("b", "a"), ("c", "e"), ("e", "c")],
    other := some ((tiedUnknowns false).relabel (renamingOf [("a", "b"), ("b", "a"), ("c", "e"), ("e", "c")])) },
  { name := "renaming-merges"
    description := "The tree of `tiedUnknowns` with `d` renamed `c`: no legal renaming (two labels, one name), which `normalize_relabel` does not cover, and the normal forms differ."
    share := tiedUnknowns false, renamedBy := [("d", "c")], same := false,
    other := some ((tiedUnknowns false).relabel (renamingOf [("d", "c")])) },
  { name := "renaming-names-a-given"
    description := "The tree of `tiedUnknowns` with `a` renamed `g`, the given's name: no legal renaming, and the normal forms differ."
    share := tiedUnknowns false, renamedBy := [("a", "g")], same := false,
    other := some ((tiedUnknowns false).relabel (renamingOf [("a", "g")])) },
  { name := "reordered"
    description := "The path tree with its matches in the other order: one normal form (`normalize_reorders`)."
    share := pathTree 3 2, other := some { pathTree 3 2 with matchList := (pathTree 3 2).matchList.reverse } },
  { name := "conditions-in-either-order"
    description := "A group's documents neither deleted nor hidden, the two negative conditions in either order: one normal form."
    share := liveVisibleDocuments false, other := some (liveVisibleDocuments true) },
  { name := "dropped-identity"
    description := "A group's documents in one of its archives, with and without `e = d`: two normal forms. The normal form merges no alias and drops no identity; that is the canonical form's (`Canonical.lean`), and these two are not one form either."
    share := archivedDocuments, other := some (archivedDocuments false), same := false },
  { name := "given-named-twice"
    description := "Comments in `b` on documents primary in `a` and not flagged in `b`, and the same with the comment in a third given `c`: two normal forms."
    share := commentsInB, other := some commentsInC, same := false },
  { name := "group-in-the-tuple"
    description := "A group's documents, and the same with the group in the tuple as `x`, `x = g`: two normal forms."
    share := documentsInGroup, other := some documentsBesideItsGroup, same := false },
  { name := "swapped-givens"
    description := "Documents primary in `a` and secondary in `b`, and the same with the givens declared `b` first: the givens keep their places, so two normal forms. Which correspondences of givens two specifications have is the canonical form's (`Specification.correspondences`)."
    share := primaryAndSecondary,
    other := some { primaryAndSecondary with given := primaryAndSecondary.given.reverse }, same := false }
]

end JinagaSpec
