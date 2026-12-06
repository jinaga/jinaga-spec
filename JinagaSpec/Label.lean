import JinagaSpec.Syntax

/-!
# Canonical labelling (jinaga-spec#114)

The one procedure that names a structure's labels canonically. The normal
form of a specification (`Specification.normalize`, `NormalForm.lean`) and
the canonical form of a specification's form (`Form.canonKey`,
`Canonical.lean`) are both this procedure, run on a coloured graph each
builds of what it names. That pruning never changes the result is proved for
the normal form and for the canonical form (`Form.autPrunes`). It is individualization and refinement, as in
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
3. **Leaf order** (`fullKey`): a leaf numbers every name, in the order they
   were individualized. Its key is its **trace** first (`tracePre`): for each
   node on the way from the root, `1` and the node's invariant
   (`CGraph.invariant`: the refined graph's signatures, sorted, which hold
   the cells' sizes in colour order and the quotient), then `0`, then the
   structure written out under the numbering. The canonical leaf is the one
   of least key. Comparing traces first is what nauty does: it lets a node be
   judged before its leaves are reached.

**Pruning** (`search`, `searchStep`). The search keeps the best leaf found
so far, and below each node tries the names of the target cell in the order
of the invariant each gives the node below it (`byInvariant`), so the branch
of least trace is searched first. *Invariant pruning*: a name is skipped when
the best key so far is less than the trace of the node below it, since every
leaf below that node has a key that starts with its trace
(`tracePre_prune`, `Proofs/Label.lean`). *Automorphism pruning*: before
searching below a name, the search follows the first name of each target
cell in that same order down to a leaf (`firstLeaf`), and if that leaf's key
is the key of the first leaf below a name already searched, the two leaves
differ by an automorphism that keeps what is individualized and takes the
earlier branch to this one, so this branch's leaves have the keys of that
branch's, and it is skipped. Following the invariant order rather than the
cell's own is what makes two such first leaves images of each other. Neither
pruning changes the result when automorphism pruning skips only branches an
automorphism gives (`AutPrunes`): the canonical leaf then has the least key of
every leaf (`search_spec`, `canonicalLeaf_least`). That is proved for the
normal form (`Specification.autPrunes`) and for `Form.canon`
(`Form.autPrunes`, `Proofs/CanonComplete.lean`).

What the procedure reads of a structure is its coloured graph (`CGraph`): its
names, each with a colour, and labelled edges between them. A name's colour
and an edge's label are keys, lists of numbers; the procedure compares them,
never a name's characters, so a structure renamed has the renamed search
(`CGraph.Renamed.colours`, `CGraph.Renamed.invariant`).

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

/-- **The invariant** of a node: the refined graph's signatures, sorted, each
written out so that it ends itself (`listKey`). It holds the cells' sizes in
colour order and the quotient: for each name, how many edges of each label
go from it to each cell. -/
def CGraph.invariant (G : CGraph) : List Nat :=
  let c := G.colours
  listKey (listKey fun n => [n]) (sortKeys (G.nodes.map fun x => G.signature c x))

/-- `G` with the names `p` individualized, in order: the `i`th coloured
`[0, i]`, every other name as `G` colours it. A structure's graph gives every
colour a first number of `1` or more, so the individualized names come first.
A search builds the graph once and only recolours it at each node: the names
and edges are the same at every node. -/
def CGraph.individualize (G : CGraph) (p : List Name) : CGraph :=
  { G with colour := fun x => match indexIn x p with
    | some i => [0, i]
    | none => G.colour x }

/-- The target cell at the node `p` of the search of `G`, of the names `r`
left: the target cell of `G` refined with `p` individualized. -/
def CGraph.cell (G : CGraph) (p r : List Name) : List Name := targetCell (G.individualize p).colours r

/-- The invariant of the node `p` of the search of `G`. -/
def CGraph.inv (G : CGraph) (p : List Name) : List Nat := (G.individualize p).invariant

/-- **The trace** of the path `p`: for the node at each of its prefixes, from
the root, `1` and the node's invariant `inv`. Every leaf below `p` has a key
that starts with it. -/
def tracePre (inv : List Name → List Nat) (p : List Name) : List Nat :=
  ((List.range (p.length + 1)).map (p.take ·)).flatMap fun q => 1 :: inv q

/-- **The key of a leaf** `o`: its trace, `0`, then its own key. Leaves are
compared by trace first, as nauty compares them. -/
def fullKey (inv key : List Name → List Nat) (o : List Name) : List Nat := tracePre inv o ++ 0 :: key o

/-- The best leaf so far, with its key, if any. -/
abbrev Best := Option (List Name × List Nat)

/-- The better of the best so far and the leaf `o` of key `k`; the best so far
if they tie. -/
def improve (b : Best) (o : List Name) (k : List Nat) : Best :=
  match b with
  | some (_, kb) => if kb ≤ k then b else some (o, k)
  | none => some (o, k)

/-- The best so far beats every leaf whose key starts with `t`. -/
def beats (b : Best) (t : List Nat) : Bool :=
  match b with
  | some (_, kb) => decide (kb < t)
  | none => false

/-- The names of a target cell in the order of the invariant each gives the
node it individualizes, stably: the branch of least trace is searched first,
so the branches of greater trace are cut as soon as a leaf below it is found. -/
def byInvariant (inv : List Name → List Nat) (p : List Name) (cs : List Name) : List Name :=
  ((cs.map fun u => (inv (p ++ [u]), u)).mergeSort fun a b => a.1 ≤ b.1).map (·.2)

/-- The leaf below `p`, the names `r` left, that the search reaches first:
each time, the first name of the target cell in the order `byInvariant`
gives. Following that order, rather than the cell's own, is what lets the
first leaves below two names an automorphism swaps have equal keys, so that
automorphism pruning finds them. -/
def firstLeaf (cell : List Name → List Name → List Name) (inv : List Name → List Nat) :
    Nat → List Name → List Name → List Name
  | n + 1, p, r@(_ :: _) =>
    match byInvariant inv p (cell p r) with
    | u :: _ => firstLeaf cell inv n (p ++ [u]) (r.filter (· != u))
    | [] => p
  | _, p, _ => p

/-- One name `u` of the target cell at the node `p`, `t` its trace, the names
`r` left: the best so far and the keys of the first leaves below the names
searched. `u` is skipped when the best so far beats the trace of the node it
individualizes (invariant pruning), or when the first leaf below it has the
key of the first leaf below a name searched (automorphism pruning);
otherwise `go` searches below it. -/
def searchStep (cell : List Name → List Name → List Name) (inv key : List Name → List Nat) (n : Nat)
    (go : List Name → List Name → List Nat → Best → Best) (p r : List Name) (t : List Nat)
    (st : Best × List (List Nat)) (u : Name) : Best × List (List Nat) :=
  let r' := r.filter (· != u)
  let t' := t ++ 1 :: inv (p ++ [u])
  if beats st.1 t' then st else
  let k := key (firstLeaf cell inv n (p ++ [u]) r')
  if st.2.contains k then st else (go (p ++ [u]) r' t' st.1, st.2 ++ [k])

/-- **The search** below the node `p`, the names `r` left, `t` its trace, `b`
the best leaf so far: the best leaf after it. Each name of its target cell is
searched in turn (`searchStep`), in the order `byInvariant` gives. -/
def search (cell : List Name → List Name → List Name) (inv key : List Name → List Nat) :
    Nat → List Name → List Name → List Nat → Best → Best
  | _, p, [], t, b => improve b p (t ++ 0 :: key p)
  | 0, _, _ :: _, _, b => b
  | n + 1, p, r@(_ :: _), t, b =>
    ((byInvariant inv p (cell p r)).foldl
      (searchStep cell inv key n (fun p r t b => search cell inv key n p r t b) p r t) (b, [])).1

/-- **The canonical leaf**: the leaf of least key (`fullKey`) the search finds
from nothing individualized. -/
def canonicalLeaf (cell : List Name → List Name → List Name) (inv key : List Name → List Nat) (domain : List Name) :
    Best :=
  search cell inv key domain.length [] domain (tracePre inv []) none

end JinagaSpec
