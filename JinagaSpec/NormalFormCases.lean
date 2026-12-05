import JinagaSpec.Content

/-!
# Normal form vectors (jinaga-spec#104)

Specifications whose unknowns tie for the next number, for the normal form
vectors (`vectors/normal-form/`): each with its normal form and what the
search leaves of `normalizeFuel` (`Rule.fuelLeft`), so that a port that
prunes no tie, or prunes one that is no symmetry, fails one of them.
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

structure NormalFormCase where
  name : String
  description : String
  share : Specification

def normalFormCases : List NormalFormCase := [
  { name := "tied-unknowns-a-first"
    description := "Leaves that tie for the first number and are not alike (`tiedUnknowns`), written `a` first. A search that follows only the first tied unknown, or that prunes one no symmetry takes a kept one to, finds another normal form for one of the two writings."
    share := tiedUnknowns false },
  { name := "tied-unknowns-b-first"
    description := "The same tree written `b` first: the same normal form."
    share := tiedUnknowns true },
  { name := "alike-negatives"
    description := "One match with five alike negative conditions. Their unknowns tie, each a symmetry of the others: a search that prunes no tie takes more steps than `fuelLeft` says."
    share := alikeNegatives 5 },
  { name := "path-tree"
    description := "Three matches under the given, each with two joined to it by a path condition. Some ties are symmetries (exchanging two subtrees), some are not (a leaf under the numbered one's parent and one under another): `fuelLeft` pins which the search prunes."
    share := pathTree 3 2 },
  { name := "lopsided-tree"
    description := "Four nodes under the given with one, two, three and four under them: the leaves tie with no symmetry across parents, and the search needs more than `normalizeFuel` steps, so `fuelLeft` is null and a policy refuses the rule (`Rule.normalizesWithin`). Its normal form is not given: finding it is what the fuel refuses."
    share := lopsidedTree 4 }
]

end JinagaSpec
