import JinagaSpec.Membership
import JinagaSpec.StreamCases

/-!
# Membership vectors (jinaga-spec#116, S4)

Rules and requested feeds for the membership vectors
(`vectors/membership/`): each with the correspondences the search finds
(`Rule.correspondencesOf`). The generator checks them against the definition
(`writingFeedsOf`) where it can enumerate the writings, and the Hamiltonian
instances against `Digraph.hasHamPath`. `check-feeds mutants` checks that
each membership mutant is caught by a case named here.

**The Hamiltonian construction** (`docs/findings.md`, "A rule's feeds have no
polynomial characterization"): a directed graph `G` on `n` vertices is the
rule `hamRule G`, `(g: Graph) { v0: V [v0->graph: Graph = g] … e0: E [e0->from:
V = vi, e0->to: V = vj] … c: Cut [c->graph: Graph = g, !E { x: X [x->cut:
Cut = c] }] } => c`. The feed `pathFeed n` is a directed path on `n`
vertices, then `c`, then `x`. Only the cut at `c` makes `x` a positive match,
the vertices and edges a writing places before it are any set closed under
the edges' endpoints, and a correspondence is one to one and keeps roles, so
the rule shares the feed exactly when `G` has a directed Hamiltonian path:
deciding membership is NP-hard. That is checked on these instances and
argued, not proved.
-/
namespace JinagaSpec

open Build ContentCases StreamCases

/-- A directed graph on the vertices `0, …, size - 1`. -/
structure Digraph where
  size : Nat
  edges : List (Nat × Nat)

def vertexName (i : Nat) : Name := s!"v{i}"

/-- The vertex `i`, joined to the graph `g`. -/
def vertexMatch (i : Nat) : Match := unknown (vertexName i) "V" [path [role "graph" "Graph"] "g"]

/-- The `j`th edge, from `e.1` to `e.2`. -/
def edgeMatch (j : Nat) (e : Nat × Nat) : Match :=
  unknown s!"e{j}" "E" [path [role "from" "V"] (vertexName e.1), path [role "to" "V"] (vertexName e.2)]

/-- The rule that encodes `G`: its vertices and edges, then a cut `c` with
one negative condition. -/
def hamRule (G : Digraph) : Rule :=
  { share := spec [("g", "Graph")]
      ((List.range G.size).map vertexMatch ++ G.edges.zipIdx.map (fun (e, j) => edgeMatch j e) ++
        [unknown "c" "Cut" [path [role "graph" "Graph"] "g",
          notExists [unknown "x" "X" [path [role "cut" "Cut"] "c"]]]]) (fact "c"),
    user := none }

/-- The feed of a directed path on `n` vertices, then the cut `c`, then `x`:
the one feed of the specification that writes them in that order. -/
def pathFeed (n : Nat) : Specification :=
  let s := spec [("g", "Graph")]
    ((List.range n).map vertexMatch ++ (List.range (n - 1)).map (fun i => edgeMatch i (i, i + 1)) ++
      [unknown "c" "Cut" [path [role "graph" "Graph"] "g"], unknown "x" "X" [path [role "cut" "Cut"] "c"]]) (fact "c")
  s.feeds.headD s

/-- `G` has a directed path through every vertex once: the reachable
(visited set, last vertex) pairs, by increasing set (Held–Karp). -/
def Digraph.hasHamPath (G : Digraph) : Bool := Id.run do
  let n := G.size
  if n == 0 then return true
  let mut reach : Array Bool := Array.replicate (2 ^ n * n) false
  for v in [0:n] do
    reach := reach.set! (2 ^ v * n + v) true
  for mask in [1:2 ^ n] do
    for v in [0:n] do
      if reach[mask * n + v]! then
        for (a, b) in G.edges do
          if a == v && (mask / 2 ^ b) % 2 == 0 then
            reach := reach.set! ((mask + 2 ^ b) * n + b) true
  return (List.range n).any fun v => reach[(2 ^ n - 1) * n + v]!

/-- A pseudo-random graph on `n` vertices with `m` edge draws, no loops and
no edge twice, and with `planted`, the path through a shuffled order of the
vertices too. -/
def randomDigraph (n m seed : Nat) (planted : Bool) : Digraph := Id.run do
  let mut x := seed * 2654435761 + 12345
  let next (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648
  let mut order : Array Nat := Array.range n
  for i in [0:n] do
    x := next x
    let j := i + (x / 65536) % (n - i)
    order := order.swapIfInBounds i j
  let mut edges : List (Nat × Nat) :=
    if planted then (List.range (n - 1)).map fun i => (order[i]!, order[i + 1]!) else []
  for _ in [0:m] do
    x := next x
    let a := (x / 65536) % n
    x := next x
    let b := (x / 65536) % n
    if a != b && !edges.contains (a, b) then edges := edges ++ [(a, b)]
  return { size := n, edges }

/-- The first graph of `randomDigraph n m` from `seed` on, unplanted, that has
no Hamiltonian path. -/
def nonHamiltonian (n m seed : Nat) : Digraph :=
  ((List.range 1000).findSome? fun i =>
    let G := randomDigraph n m (seed + i) false
    if G.hasHamPath then none else some G).getD { size := n, edges := [] }

/-- Edges both ways between `n / 2 + 1` vertices and the `n / 2 - 1` others:
a path alternates between the two sides, so none visits every vertex, but
many visit all but two. -/
def lopsidedBipartite (n : Nat) : Digraph :=
  let s := n / 2 + 1
  { size := n, edges := (List.range s).flatMap fun a => (List.range (n - s)).flatMap fun b => [(a, s + b), (s + b, a)] }

/-! ## The eight negative conditions -/

/-- The feed of `unmarkedDocuments`'s marks that stops at the negative
condition on the mark `stop`, filtered by one on each mark of `filters`: the
excluding feed of the specification that writes those conditions, then
`stop`'s last. -/
def unmarkedFeed (stop : Nat) (filters : List Nat) : Specification :=
  let mark (n : Name) (j : Nat) : Condition :=
    notExists [unknown n (markTypes.getD j "") [path [role "document" "Document"] "d"]]
  let s := spec [("g", "Group")] [unknown "d" "Document" (path [role "group" "Group"] "g" ::
    (filters.zipIdx.map fun (j, k) => mark s!"y{k}" j) ++ [mark "x" stop])] (fact "d")
  (s.feeds.find? fun f => f.matchList.any (·.unknown.name == "x")).getD s

/-! ## Restores -/

/-- `(g: Group) { d: Document [ d->group: Group = g, !E { r: Deleted [
r->document: Document = d, !E { s: Restored [ s->deleted: Deleted = r ] } ] } ] } => d`:
a group's documents not deleted, or restored. -/
def restorableDocuments : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g",
    notExists [unknown "r" "Deleted" [path [role "document" "Document"] "d",
      notExists [unknown "s" "Restored" [path [role "deleted" "Deleted"] "r"]]]]]] (fact "d")

/-- `(a: Jinaga.User, b: Jinaga.User) { d: Document [ d->owner: Jinaga.User =
a, d->editor: Jinaga.User = b ] } => d`, with `swapped` the owner `b` and
the editor `a`. -/
def ownedAndEdited (a b : Name) (swapped : Bool) : Specification :=
  let (o, e) := if swapped then (b, a) else (a, b)
  spec [(a, "Jinaga.User"), (b, "Jinaga.User")]
    [unknown "d" "Document" [path [role "owner" "Jinaga.User"] o, path [role "editor" "Jinaga.User"] e]] (fact "d")

/-! ## Positive conditions and later cuts -/

/-- `(g: G) { m: M [ m->g: G = g, E { p1: P1 [ p1->m: M = m, !E { a1: A1 [ a1->p1: P1 = p1 ] },
!E { a2: A2 [ a2->p1: P1 = p1 ] } ], p2: P2 [ p2->m: M = m, !E { b: B [ b->p2: P2 = p2 ] } ] } ] } => m`:
a positive condition whose two matches each hold negative conditions. A feed
joins the positive condition's level whole, so a feed that stops at a
negative condition of `p1` holds `p2` too. -/
def positiveSiblings : Specification :=
  let p1 := unknown "p1" "P1" [path [role "m" "M"] "m",
      notExists [unknown "a1" "A1" [path [role "p1" "P1"] "p1"]],
      notExists [unknown "a2" "A2" [path [role "p1" "P1"] "p1"]]]
  let p2 := unknown "p2" "P2" [path [role "m" "M"] "m",
      notExists [unknown "b" "B" [path [role "p2" "P2"] "p2"]]]
  spec [("g", "G")] [unknown "m" "M" [path [role "g" "G"] "g", exists' [p1, p2]]] (fact "m")

/-- `(g1: G1, g2: G2) { d: D [ d->g1: G1 = g1, !E { n: N [ n->d: D = d ] } ]
r1: Link [ r1->d: D = d, r1->g2: G2 = g2 ] r2: Anchor [ r2->g2: G2 = g2, !E { x: X [ x->r2: Anchor = r2 ] } ] } => d`:
only `r1` joins `g2`'s matches to `d`, so a writing connects every feed only
if it writes `r1` before `r2`, whatever it writes before the cut at `n`. The
types are chosen so that the normal form puts `r2` (`Anchor`) before `r1`
(`Link`). -/
def suffixConnects : Specification :=
  spec [("g1", "G1"), ("g2", "G2")] [
    unknown "d" "D" [path [role "g1" "G1"] "g1", notExists [unknown "n" "N" [path [role "d" "D"] "d"]]],
    unknown "r1" "Link" [path [role "d" "D"] "d", path [role "g2" "G2"] "g2"],
    unknown "r2" "Anchor" [path [role "g2" "G2"] "g2", notExists [unknown "x" "X" [path [role "r2" "Anchor"] "r2"]]]] (fact "d")

/-- `(g: G) { d: D [ d->g: G = g, E { q: P [ q->d: D = d ] }, !E { x: X [
x->d: D = d ] } ] } => d`: a positive condition on one match beside a
negative one. -/
def positiveOneMatch : Specification :=
  spec [("g", "G")] [unknown "d" "D" [path [role "g" "G"] "g",
    exists' [unknown "q" "P" [path [role "d" "D"] "d"]],
    notExists [unknown "x" "X" [path [role "d" "D"] "d"]]]] (fact "d")

/-- `(g: G) { d: D [ d->g: G = g, !E { x: X [ x->d: D = d ] } ] e: D [ e = d,
!E { y: Y [ y->e: D = e ] } ] } => e`: an equality, between two matches
with negative conditions. -/
def equalityBetween : Specification :=
  spec [("g", "G")] [
    unknown "d" "D" [path [role "g" "G"] "g", notExists [unknown "x" "X" [path [role "d" "D"] "d"]]],
    unknown "e" "D" [path [] "d", notExists [unknown "y" "Y" [path [role "e" "D"] "e"]]]] (fact "e")

/-- `(g: G) { d: D [ d->g: G = g, !E { x: X [ x->d: D = d ] } ] } => { d, c =
{ c: C [ c->d: D = d, !E { y: Y [ y->c: C = c ] } ] } => c }`: a child
specification with a negative condition of its own. -/
def childWithNegative : Specification :=
  spec [("g", "G")] [
    unknown "d" "D" [path [role "g" "G"] "g", notExists [unknown "x" "X" [path [role "d" "D"] "d"]]]]
    (.composite [.fact "d" "d", .specification "c"
      [unknown "c" "C" [path [role "d" "D"] "d", notExists [unknown "y" "Y" [path [role "c" "C"] "c"]]]] (fact "c")])

/-- The feed of `s` as written whose unknowns are `names`, in order. -/
def feedNamed (s : Specification) (names : List Name) : Specification :=
  (s.feeds.find? fun f => f.matchList.map (·.unknown.name) == names).getD s

/-! ## The cases -/

structure MembershipCase where
  name : String
  description : String
  rule : Rule
  feed : Specification
  /-- The membership mutants (`check-feeds mutants`) it must catch. -/
  catches : List String := []
  /-- Whether the generator checks it against every writing (`writingFeedsOf`),
  or, if not, against `Digraph.hasHamPath`. -/
  graph : Option Digraph := none

def hamCase (name description : String) (G : Digraph) (catches : List String := []) : MembershipCase :=
  { name, description, rule := hamRule G, feed := pathFeed G.size, catches, graph := some G }

def membershipCases : List MembershipCase := [
  { name := "eight-negatives-earlier-filters"
    description := "The rule with eight negative conditions on one match (`rule-with-too-many-writings`, 770 writings, 1025 feeds). The requested feed stops at the fifth mark, filtered by the first, third and eighth: a writing that places those three conditions before the fifth, and the others after it, has it."
    rule := { share := unmarkedDocuments, user := none }
    feed := unmarkedFeed 4 [0, 2, 7] },
  { name := "eight-negatives-filter-twice"
    description := "The same rule. The requested feed stops at the fifth mark and is filtered twice by the first. Two alike negative conditions are one filter, and equivalence reads a form's conditions as a set (`Form.equiv`, through `sameUnder`), so the feed is one with the rule's feed that stops at the fifth mark filtered once by the first: a writing that places the first mark before the fifth, and the others after it, has it."
    rule := { share := unmarkedDocuments, user := none }
    feed := unmarkedFeed 4 [0, 0] },
  { name := "eight-negatives-stop-filtered"
    description := "The same rule, and the feed that stops at the fifth mark, filtered by the fifth too: no writing places a condition before itself."
    rule := { share := unmarkedDocuments, user := none }
    feed := unmarkedFeed 4 [4] },
  { name := "eight-negatives-every-earlier-filter"
    description := "The same rule. The requested feed stops at the first mark, filtered by the seven others: the writing that places the first condition last has it."
    rule := { share := unmarkedDocuments, user := none }
    feed := unmarkedFeed 0 [1, 2, 3, 4, 5, 6, 7] },
  hamCase "hamiltonian-path-extra-edge"
    "The rule encodes the graph 0→1, 1→2, 0→2, written vertices, edges, then the cut. The requested feed is a path on three vertices, the cut and its negative condition's match: the writing that places the vertices, the edges 0→1 and 1→2, the cut, then 0→2 has it. As written, the cut follows every edge, and its feed holds three."
    { size := 3, edges := [(0, 1), (1, 2), (0, 2)] } ["written order only"],
  hamCase "hamiltonian-two-cycle"
    "The rule encodes the graph 0→1, 1→0 and the vertex 2, which no edge touches: no Hamiltonian path. A map that sends two of the path's vertices to the vertex 0 relates every node and edge both ways."
    { size := 3, edges := [(0, 1), (1, 0)] } ["not one to one"],
  hamCase "hamiltonian-converging"
    "The rule encodes the graph 0→1, 2→1: no directed Hamiltonian path. Without roles, the edge 2→1 reads as 1→2, and the path 0, 1, 2 is there."
    { size := 3, edges := [(0, 1), (2, 1)] } ["roles ignored"],
  hamCase "hamiltonian-six-planted"
    "A graph on six vertices with a planted Hamiltonian path and random edges."
    (randomDigraph 6 6 1 true),
  hamCase "hamiltonian-six-none"
    "A random graph on six vertices with no Hamiltonian path."
    (nonHamiltonian 6 9 1),
  { name := "restore-feed"
    description := "A group's documents not deleted, or restored. The requested feed is the restore branch: a document, its deletion and the deletion's restoration, all positive. Only a builder that restores through the canceller's level gives it."
    rule := { share := restorableDocuments, user := none }
    feed := (restorableDocuments.feeds.find? fun f => f.matchList.any (·.unknown.name == "s")).getD restorableDocuments
    catches := ["restore branches dropped"] },
  { name := "membership-given-assignment"
    description := "The rule `(a: Jinaga.User, b: Jinaga.User) { d: Document [ d->owner: Jinaga.User = a, d->editor: Jinaga.User = b ] } => d` and a feed of the same shape whose givens are named and written the other way round: of the two maps of its givens to the rule's, which have one type, only the one that keeps the roles is a correspondence."
    rule := { share := ownedAndEdited "a" "b" false, user := none }
    feed := (ownedAndEdited "x" "y" true).feeds.headD (ownedAndEdited "x" "y" true) },
  { name := "membership-reused-label"
    description := "The rule shares a group's documents neither deleted nor hidden, its two negative conditions each declaring a label named `x` (`rule-reuses-a-label`). The requested feed stops at the hidden documents. A plan names matches and levels by their labels, and a writing's feeds rename the second `x`, so the rule is outside the search's fragment (`Specification.isSearchFragment` asks every declared label to be distinct): the definition decides, over every writing."
    rule := { share := undeletedUnhidden "x", user := none }
    catches := ["repeated labels in the fragment"]
    feed := ((undeletedUnhidden "y").feeds.find? fun f => f.matchList.any (·.unknown.name == "y")).getD (undeletedUnhidden "y") },
  { name := "membership-arrives-other-writing"
    description := "The rule shares a group's documents' comments not hidden beside their tags not removed, written tags first (`commentsAndTags true`). The requested feed stops at the hidden comments and holds no tag: only the comments-first writing has it (the stream case of the same name)."
    rule := { share := commentsAndTags true, user := none }
    feed := hiddenComments
    catches := ["written order only"] },
  { name := "membership-positive-siblings"
    description := "The rule `positiveSiblings`: a positive condition whose two matches each hold negative conditions. The requested feed stops at the first negative condition of `p1`, unfiltered, and holds `p2`, which the positive condition's level joins whole. The writing as written has it. The positive condition puts the rule outside the search's fragment: the definition decides."
    rule := { share := positiveSiblings, user := none }
    feed := feedNamed positiveSiblings ["m", "p1", "p2", "a1"] },
  { name := "membership-suffix-connects"
    description := "The rule `suffixConnects`. The requested feed stops at the negative condition on `d`: `d`, then `n`. The rule is in the search's fragment. The search cuts at `n`, writes `d` first, and the other matches in the normal form's order, which puts `r2` (`Anchor`) before `r1` (`Link`). That writing has the feed, but its feed that stops at `x` is a product of `d` and `r2`, so it does not connect every feed and is not one the search's check covers (`flatCheck`): the search says `unknown`, and the definition decides. It finds the writing as written, `r1` before `r2`, which connects every feed and has the feed."
    catches := ["fallback dropped"]
    rule := { share := suffixConnects, user := none }
    feed := feedNamed suffixConnects ["d", "n"] },
  { name := "membership-positive-one-match"
    description := "The rule `positiveOneMatch`: a document with a positive condition on one match and a negative one. The requested feed is the positive condition's: `d`, then `q`. The definition finds it in the writing as written. The positive condition puts the rule outside the search's fragment, and the search, which reads only negative conditions, finds no writing with it: a fragment that admitted positive conditions would refuse the feed."
    rule := { share := positiveOneMatch, user := none }
    feed := feedNamed positiveOneMatch ["d", "q"]
    catches := ["positive conditions in the fragment"] },
  { name := "membership-equality"
    description := "The rule `equalityBetween`: `e = d`, each with a negative condition. The requested feed stops at the negative condition on `e`: `d`, `e`, then `y`. The definition finds it in the writing as written. The equality puts the rule outside the search's fragment, whose edges are path conditions with roles, and the search finds no writing with it: a fragment that admitted equalities would refuse the feed."
    rule := { share := equalityBetween, user := none }
    feed := feedNamed equalityBetween ["d", "e", "y"]
    catches := ["equalities in the fragment"] },
  { name := "membership-child-specification"
    description := "The rule `childWithNegative`: a child specification with a negative condition of its own. The requested feed is the child's: `d`, then `c`. The definition finds it in the writing as written. The child specification puts the rule outside the search's fragment, which plans only the specification's own matches, and the search finds no writing with it: a fragment that admitted child specifications would refuse the feed."
    rule := { share := childWithNegative, user := none }
    feed := feedNamed childWithNegative ["d", "c"]
    catches := ["child specifications in the fragment"] }
]

end JinagaSpec
