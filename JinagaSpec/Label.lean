import JinagaSpec.Syntax

/-!
# Canonical labelling (jinaga-spec#114)

The one procedure that names a structure's labels canonically. The normal
form of a specification (`Specification.normalize`, `NormalForm.lean`) and
the canonical form of a specification's form (`Form.canonKey`,
`Canonical.lean`) are both this procedure, run on a coloured graph each
builds of what it names. It is individualization and refinement, as in
McKay's canonical labelling (McKay 1981; McKay and Piperno 2014, nauty and
Traces), with its three choices fixed, so that every implementation computes
the same canonical form, byte for byte:

1. **Refinement** (`CGraph.colours`): colour refinement, the one-dimensional
   Weisfeiler–Leman algorithm. Each round, a name's colour becomes its rank
   among the names' signatures (`CGraph.signature`): its colour, then the set
   of what it sees along its edges, each edge's label followed by the colour
   at its other end. The rounds stop when one adds no colour, at most one
   round for each name (`CGraph.refineFrom`).
2. **Target cell** (`targetCell`): among the names not yet individualized,
   the first smallest cell of two or more, in colour order; when every cell is
   one name, the one of least colour. Smallest first branches least at each
   step, the choice McKay's first programs made; colour order makes it
   canonical.
3. **Leaf order** (`explore`, then `minByKey`): a leaf numbers every name, in
   the order they were individualized; its key is the structure written out
   under that numbering, and the canonical leaf is the one of least key.

**Pruning.** Below each individualization the search tries each name of the
target cell in turn. Before searching below one, it follows the first name of
each target cell down to a leaf; if that leaf's key is one a leaf already
found at this node has, the two leaves differ by an automorphism that keeps
what is individualized and takes the earlier branch to this one, so this
branch's leaves have the keys of that branch's, and it is skipped. Pruning
never changes the result (`explore_complete`, `Proofs/Label.lean`): a search
without it finds the same least key.

What the procedure reads of a structure is its coloured graph (`CGraph`): its
names, each with a colour, and labelled edges between them. A name's colour
and an edge's label are keys, lists of numbers; the procedure compares them,
never a name's characters, so a structure renamed has the renamed search
(`CGraph.colours_map`).

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-! ## Keys -/

/-- The list, each item written out by `key`: `1` before each, `0` after the last. -/
def listKey {α : Type} (key : α → List Nat) : List α → List Nat
  | [] => [0]
  | x :: xs => 1 :: key x ++ listKey key xs

/-- A name as its characters' code points. -/
def nameKey (n : Name) : List Nat := listKey (fun c => [c.toNat]) n.toList

/-- The keys, sorted: the same list for every order of them. -/
def sortKeys (ks : List (List Nat)) : List (List Nat) := ks.mergeSort fun a b => a ≤ b

/-- Where `x` first is in `xs`, if it is there. -/
def indexIn (x : Name) : List Name → Option Nat
  | [] => none
  | y :: ys => if y == x then some 0 else (indexIn x ys).map (· + 1)

/-- The item of `x :: xs` with the least key; the first of them, if several. -/
def minByKey {α : Type} (key : α → List Nat) : α → List α → α
  | x, [] => x
  | x, y :: ys => minByKey key (if key x ≤ key y then x else y) ys

/-- The renaming that takes the `i`th of `o₂` to the `i`th of `o₁`, and keeps
every other name. -/
def alignWith (o₁ o₂ : List Name) (x : Name) : Name := ((indexIn x o₂).bind (o₁[·]?)).getD x

/-- The value a table gives `x`: the first its entries pair with `x`, or `0`. -/
def lookup (t : List (Name × Nat)) (x : Name) : Nat := ((t.find? (·.1 == x)).map (·.2)).getD 0

/-! ## Refinement -/

/-- A coloured graph: names, each with a colour, and edges between them, each
from a name to a name with a label. -/
structure CGraph where
  nodes : List Name
  colour : Name → List Nat
  edges : List (Name × List Nat × Name)

/-- Each name with its rank by its key: how many of the names have a smaller
key. Equal keys have equal ranks, and a smaller key a smaller rank. -/
def rankBy (keys : List (Name × List Nat)) : List (Name × Nat) :=
  keys.map fun (x, k) => (x, keys.countP fun (_, k') => decide (k' < k))

/-- What `x` is in a round of refinement under the colours `c`: its colour,
then each edge from it (each once), its label followed by the colour at its
other end, sorted. -/
def CGraph.signature (G : CGraph) (c : List (Name × Nat)) (x : Name) : List Nat :=
  lookup c x :: listKey id (sortKeys ((G.edges.filter (·.1 == x)).eraseDups.map fun e => e.2.1 ++ [lookup c e.2.2]))

/-- How many colours the table gives. -/
def colourCount (c : List (Name × Nat)) : Nat := (List.range c.length).countP fun i => c.any (·.2 == i)

/-- Colour refinement from the colours `c`, at most `n` rounds: each round
ranks the signatures, and the rounds stop when one adds no colour. -/
def CGraph.refineFrom (G : CGraph) : Nat → List (Name × Nat) → List (Name × Nat)
  | 0, c => c
  | n + 1, c =>
    let c' := rankBy (G.nodes.map fun x => (x, G.signature c x))
    if colourCount c' ≤ colourCount c then c else G.refineFrom n c'

/-- **The refinement**: each node with its colour, the graph's colours ranked,
then refined, at most a round for each node. -/
def CGraph.colours (G : CGraph) : List (Name × Nat) :=
  G.refineFrom G.nodes.length (rankBy (G.nodes.map fun x => (x, G.colour x)))

/-! ## The search -/

/-- What the target cell is chosen by, for the cell of `u` among the names `r`
coloured `c`: a cell of two or more before a cell of one, a smaller cell
before a larger, and then the cell of least colour. -/
def cellKey (c : List (Name × Nat)) (r : List Name) (u : Name) : List Nat :=
  let size := r.countP (lookup c · == lookup c u)
  if 2 ≤ size then [0, size, lookup c u] else [1, lookup c u]

/-- **The target cell** among the names `r` not yet individualized, coloured
`c`: the first smallest cell of two or more, in colour order; or, if each is
alone, the one of least colour. -/
def targetCell (c : List (Name × Nat)) (r : List Name) : List Name :=
  let keys := r.map fun u => (u, cellKey c r u)
  (keys.filter fun (_, k) => keys.all fun (_, k') => k ≤ k').map (·.1)

/-- The leaf below `p`, the names `r` left: each time, the first name of the
target cell `cell` gives. -/
def firstLeaf (cell : List Name → List Name → List Name) : Nat → List Name → List Name → List Name
  | n + 1, p, r@(_ :: _) =>
    match cell p r with
    | u :: _ => firstLeaf cell n (p ++ [u]) (r.filter (· != u))
    | [] => p
  | _, p, _ => p

/-- **The search**: the leaves found below `p`, the names `r` left, each with
its `key`. Each name `u` of the target cell `cell` gives is individualized in
turn, and the leaves below it searched, unless the first leaf below it has
the key of a leaf already found at this node (pruning). -/
def explore (cell : List Name → List Name → List Name) (key : List Name → List Nat) :
    Nat → List Name → List Name → List (List Name × List Nat)
  | _, p, [] => [(p, key p)]
  | 0, _, _ :: _ => []
  | n + 1, p, r@(_ :: _) =>
    (cell p r).foldl (fun found u =>
      if found.isEmpty then explore cell key n (p ++ [u]) (r.filter (· != u)) else
      let k := key (firstLeaf cell n (p ++ [u]) (r.filter (· != u)))
      if found.any (·.2 == k) then found else found ++ explore cell key n (p ++ [u]) (r.filter (· != u))) []

/-- **The canonical leaf**: of the leaves the search finds from nothing
individualized, the one of least key; the first of them, if several. -/
def canonicalLeaf (cell : List Name → List Name → List Name) (key : List Name → List Nat) (domain : List Name) :
    Option (List Name × List Nat) :=
  match explore cell key domain.length [] domain with
  | [] => none
  | l :: ls => some (minByKey (·.2) l ls)

end JinagaSpec
