import JinagaSpec

/-!
# jinaga-spec#116 (S4): how many feeds a rule has, up to normal form

Measurements for the S4 report, not part of the spec. Run from the repository
root with `lake env lean --run scripts/s4-measure/Measure.lean`.
The numbers in `docs/findings.md` were taken at commit `a3f0938`; nothing
runs this script, so a later change to the feeds may break it.
Since jinaga-spec#134 phase 2 it no longer builds: `Rule.feeds` and
`Specification.writingBound` are deleted. Run it at `a3f0938`.

1. A rule's feeds (`Rule.feeds`, the union over its connected writings, one of
   each normal form) for one match with `e` negative conditions of distinct
   types: `1 + e * 2^(e-1)`. The same of one type: `e + 1`.
2. The same for `n` sibling matches, each with one negative condition.
3. The feeds of one writing, as written (`Specification.feeds`), for `n`
   sibling matches each with a restorable delete `!E { r [!E { s }] }`:
   `2^(n+1) - 1`, all of distinct normal forms.
4. `Rule.shares` decides directed subgraph isomorphism: the rule is a graph
   `G` (vertices `V` joined to the given, edges `E` with roles `a`, `b`) and a
   cut `c` with a negative condition; the feed is that of a graph `H`, the
   cut and its excluding level. It is shared iff `H` is a subgraph of `G`.
-/
open JinagaSpec Build

def neg (i : Nat) (ty : String) (parent pty : String) : Condition :=
  notExists [unknown s!"x{i}{parent}" ty [path [role "of" pty] parent]]

/-- one match with e negative conditions; distinct types or one type -/
def negsSpec (e : Nat) (distinct : Bool) : Specification :=
  spec [("g", "G")] [unknown "d" "D" (path [role "g" "G"] "g" ::
    (List.range e).map fun i => neg i (if distinct then s!"N{i}" else "N") "d" "D")] (fact "d")

/-- n sibling matches, each with one negative -/
def sibsSpec (n : Nat) (distinct : Bool) : Specification :=
  spec [("g", "G")] ((List.range n).map fun i =>
    let ty := if distinct then s!"A{i}" else "A"
    unknown s!"a{i}" ty [path [role "g" "G"] "g", neg 0 (if distinct then s!"N{i}" else "N") s!"a{i}" ty]) (fact "g")

/-- n sibling matches, no negatives -/
def plainSibs (n : Nat) : Specification :=
  spec [("g", "G")] ((List.range n).map fun i => unknown s!"a{i}" "A" [path [role "g" "G"] "g"]) (fact "g")

def count (name : String) (s : Specification) : IO Unit := do
  let R : Rule := { share := s, user := none }
  let ws := R.share.writings.length
  let wf := R.writingFeeds.length
  let fs := R.feeds.length
  IO.println s!"{name}: writings {ws}, writing feeds {wf}, distinct feeds {fs}, bound {s.writingBound}"

/-- n sibling matches, each with a restorable delete: !E{r [!E{s}]} -/
def restorableSibs (n : Nat) (distinct : Bool) : Specification :=
  spec [("g", "G")] ((List.range n).map fun i =>
    let ty := if distinct then s!"A{i}" else "A"
    let rt := if distinct then s!"R{i}" else "R"
    let st := if distinct then s!"S{i}" else "S"
    unknown s!"a{i}" ty [path [role "g" "G"] "g",
      notExists [unknown s!"r{i}" rt [path [role "of" ty] s!"a{i}",
        notExists [unknown s!"s{i}" st [path [role "of" rt] s!"r{i}"]]]]]) (fact "g")

def countOne (name : String) (s : Specification) : IO Unit := do
  IO.println s!"{name}: feeds as written {s.feeds.length}, distinct as written {(firstOfNormalForms [] s.feeds).length}"

def vertex (i : Nat) : Match := unknown s!"v{i}" "V" [path [role "g" "G"] "g"]
def edge (k : Nat) (i j : Nat) : Match :=
  unknown s!"e{k}" "E" [path [role "a" "V"] s!"v{i}", path [role "b" "V"] s!"v{j}"]
def cut : Match := unknown "c" "C" [path [role "g" "G"] "g", notExists [unknown "x" "X" [path [role "c" "C"] "c"]]]

/-- The graph on `n` vertices with directed edges `es`, as matches, then the cut. -/
def graphSpec (n : Nat) (es : List (Nat × Nat)) : Specification :=
  spec [("g", "G")] ((List.range n).map vertex ++ (es.zipIdx.map fun ((i, j), k) => edge k i j) ++ [cut]) (fact "g")

/-- The feed a writing with `H` before the cut has: H's matches, the cut, its excluding level. -/
def hFeed (n : Nat) (es : List (Nat × Nat)) : Specification :=
  ((graphSpec n es).feeds.find? fun f => f.matchList.any (·.unknown.name == "x")).getD (graphSpec n es)

def test (name : String) (G : Nat × List (Nat × Nat)) (H : Nat × List (Nat × Nat)) : IO Unit := do
  let R : Rule := { share := graphSpec G.1 G.2, user := none }
  let f := hFeed H.1 H.2
  IO.println s!"{name}: rule feeds {R.feeds.length}, shares H's feed: {R.shares f}"


def main : IO Unit := do
  for e in [1,2,3,4,5,6,7,8] do count s!"negatives e={e} distinct" (negsSpec e true)
  for e in [1,2,3,4,5,6] do count s!"negatives e={e} one type" (negsSpec e false)
  for n in [1,2,3,4,5,6] do count s!"siblings n={n} distinct, one negative each" (sibsSpec n true)
  for n in [1,2,3,4,5] do count s!"siblings n={n} one type, one negative each" (sibsSpec n false)
  for n in [1,2,3,4,5] do countOne s!"restorable siblings n={n} distinct" (restorableSibs n true)
  for n in [1,2,3,4,5] do countOne s!"restorable siblings n={n} one type" (restorableSibs n false)
  for n in [1,2,3,4] do count s!"restorable siblings n={n} distinct" (restorableSibs n true)
  for n in [1,2,3,4] do count s!"restorable siblings n={n} one type" (restorableSibs n false)
  let path3 := (3, [(0, 1), (1, 2)])
  let tri := (3, [(0, 1), (1, 2), (2, 0)])
  test "G = path 0->1->2, H = path of two edges" path3 path3
  test "G = path 0->1->2, H = directed triangle" path3 tri
  test "G = triangle, H = path of two edges" tri path3
  test "G = triangle, H = two disjoint edges (4 vertices)" tri (4, [(0, 1), (2, 3)])
  test "G = triangle, H = one edge and an isolated vertex" tri (3, [(0, 1)])
  test "G = path 0->1->2, H = two edges out of one vertex" path3 (3, [(0, 1), (0, 2)])
