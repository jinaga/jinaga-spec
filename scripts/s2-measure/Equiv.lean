import JinagaSpec

/-!
# jinaga-spec#114 (S2): what `Form.equiv` costs

A measurement for the S2 report, not part of the spec. Run from the
repository root with `lake env lean --run scripts/s2-measure/Equiv.lean`.
Nothing runs this script, so a later change may break it. The interpreter
runs it, so the times are relative, not what compiled code takes.

It times `Form.equiv`, which compares the conditions' canonical keys, against
`Form.equivSearch`, `Form.equiv` as it was before (every bijection of each
condition's nodes), on the same calls:

1. The content vectors (`contentCases`): the pairs the decision compares
   (`Policy.admits`), each feed of the case's specification with each feed of
   each rule, and each descendant of the specification with each descendant
   of each rule's share specification; for each pair in canonical form, each
   bijection `γ` of the givens, with the pairing
   `Specification.correspondences` tries.
2. A specification compared with itself, whose one negative condition has
   `n` unknowns of one type, each joined to the outer fact: the search tries
   `n!` bijections of the condition's nodes.
-/
open JinagaSpec Build

/-- One call `Specification.correspondences` makes of `Form.equiv`. -/
structure Call where
  π : List (Name × Name)
  F : Form
  G : Form

def callsOf (s t : Specification) : List Call :=
  if s.canonical && t.canonical then
    (bijections s.usedGiven t.usedGiven).map fun γ =>
      let F := s.form
      let G := t.form
      let lam := F.nodes.map fun l => (l.name, alignWith (G.canon (γ.map (·.2))).1 (F.canon (γ.map (·.1))).1 l.name)
      { π := lam ++ γ, F, G }
  else []

def pairsOf (c : ContentCase) : List (Specification × Specification) :=
  let s := c.spec.erase
  let rfs := c.rules.flatMap (·.feeds)
  let rds := c.rules.flatMap (·.share.descendants)
  (s.feeds.flatMap fun f => rfs.map (f, ·)) ++ (s.descendants.flatMap fun d => rds.map (d, ·))

/-- `d` with no `n` unknowns of type `X` that each name it. -/
def wide (n : Nat) : Specification :=
  spec [("g", "G")] [unknown "d" "D" [path [role "g" "G"] "g",
    notExists ((List.range n).map fun i => unknown s!"x{i}" "X" [path [role "d" "D"] "d"])]] (fact "d")

@[noinline] def run (equiv : List (Name × Name) → Form → Form → Bool) (calls : Array Call) (rep : Nat) : Nat :=
  calls.foldl (fun n k => if equiv ((if rep == 1000000000 then [("", "")] else []) ++ k.π) k.F k.G then n + 1 else n) 0

def time (name : String) (equiv : List (Name × Name) → Form → Form → Bool) (calls : Array Call) (reps : Nat) :
    IO Unit := do
  let t0 ← IO.monoNanosNow
  let mut held := 0
  for r in [0:reps] do held := run equiv calls r
  let t1 ← IO.monoNanosNow
  IO.println s!"  {name}: {held} of {calls.size} held, {(t1 - t0) / (reps * max calls.size 1) / 1000} µs per call"

def main : IO Unit := do
  let calls := (contentCases.flatMap fun c => (pairsOf c).flatMap fun (s, t) => callsOf s t).toArray
  IO.println "content vectors"
  time "Form.equiv (keys)" (fun π F G => F.equiv π G) calls 50
  time "Form.equivSearch (bijections)" (fun π F G => F.equivSearch π G) calls 50
  for n in [1, 2, 3, 4, 5, 6, 7] do
    IO.println s!"one condition of {n} unknowns of one type"
    let calls := (callsOf (wide n) (wide n)).toArray
    time "Form.equiv (keys)" (fun π F G => F.equiv π G) calls 5
    time "Form.equivSearch (bijections)" (fun π F G => F.equivSearch π G) calls 5
