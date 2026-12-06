import CheckGen

/-!
# Mutants of the split, the store, maintenance and hoisting

`lake exe check mutants` runs each mutant below on named vectors, and fails if
one passes them all. The statements the mutants break are proved:
`split_correct` (`Proofs/Hoist.lean`), `store_correct` and `store_denies`
(`Proofs/Store.lean`), `maintain_correct` and `evaluate_perm`
(`Proofs/Maintain.lean`). The randomized check that screened them before
their proofs was removed (jinaga-spec#106).
-/
open JinagaSpec Build

/-! ## Mutants

Deliberately wrong splits. The check must reject each, or it is not testing
anything. -/

def dropLast (xs : List α) : List α := xs.dropLast

def onTail (f : Specification → Specification) (sp : Split) : Split :=
  { sp with tail := sp.tail.map f }

def onHead (f : Specification → Specification) (sp : Split) : Split :=
  { sp with head := f sp.head }

def withoutExistentials : Match → Match
  | .mk u cs => .mk u (cs.filter fun | .path .. => true | .existential .. => false)

def mutants : List (String × (Split → Split)) := [
  ("tail loses a given", onTail fun t => { t with given := dropLast t.given }),
  ("tail loses its existential conditions", onTail fun t => { t with matchList := t.matchList.map withoutExistentials }),
  ("head loses its last match", onHead fun h => { h with matchList := dropLast h.matchList }),
  ("tail loses its first condition", onTail fun t => { t with matchList := t.matchList.map fun | .mk u cs => .mk u cs.tail })
]

/-- Without the absent-given rule, the tail would run on `store` regardless of
whether it is seeded with a fact the store does not have. -/
def evaluateStoreNoGuard (split : Split) (store : Graph) (f : Fact) (env : Env) :
    List (List (Option FactId)) :=
  match split.tail with
  | none => split.head.evaluate (Graph.authGraph store f) env
  | some tail =>
    (evalMatches (Graph.authGraph store f) env split.head.matchList).flatMap fun tuple =>
      tail.evaluate store (tuple.restrictTo (tail.given.map (·.name)))

/-- The mutant's named case: a new `A` whose `x` is an `A` some other `A` names
as its `y`. The head hoists `p1->x` and finds it in the store, so the tail,
run on the store without the new fact, finds `s1` and returns the new fact,
which the store does not hold. -/
def absentGivenCounterexample : Specification × Graph × Fact :=
  let s := spec [("p1", "A")]
    [unknown "s1" "A" [path [role "y" "A"] "p1" [role "x" "A"]]]
    (fact "p1")
  (s, [⟨0, "A", []⟩, ⟨1, "A", [("y", 0)]⟩], ⟨2, "A", [("x", 0)]⟩)


/-! ## Hoisting: the polarity experiment

`splitBeforeFirstSuccessor` (`Hoist.lean`) hoists an eligible path condition
only when it sits at positive polarity, tracking polarity as it recurses into
existential conditions: a fresh polarity for the matches inside one, from the
polarity outside it and whether it is negative. Two wrong ways to track that
are kept here as permanent mutation checks, both found unsound by the
randomized check, since removed, before the split had the rule it does now:
`hoistNoPolarity` hoists regardless of polarity (`nextPos := fun _ _ => true`,
so the starting polarity `true` never changes); `hoistNaiveParity` toggles
polarity on every existential (`nextPos := fun pos e => if e then pos else
!pos`), reasoning that two negative existentials cancel back to positive. -/

mutual
  def hoistMatchesGen (nextPos : Bool → Bool → Bool) (scope : List Name) :
      Nat → Bool → List Match → Nat × List Match × List Match
    | i, _, [] => (i, [], [])
    | i, pos, .mk u cs :: rest =>
      let (i1, headCs, cs') := hoistConditionsGen nextPos scope i pos cs
      let (i2, headRest, rest') := hoistMatchesGen nextPos scope i1 pos rest
      (i2, headCs ++ headRest, .mk u cs' :: rest')

  def hoistConditionsGen (nextPos : Bool → Bool → Bool) (scope : List Name) :
      Nat → Bool → List Condition → Nat × List Match × List Condition
    | i, _, [] => (i, [], [])
    | i, pos, c :: cs =>
      let (i1, headC, c') := hoistConditionGen nextPos scope i pos c
      let (i2, headCs, cs') := hoistConditionsGen nextPos scope i1 pos cs
      (i2, headC ++ headCs, c' :: cs')

  def hoistConditionGen (nextPos : Bool → Bool → Bool) (scope : List Name) :
      Nat → Bool → Condition → Nat × List Match × Condition
    | i, pos, .path pc =>
      match pos, pc.rolesRight.getLast?, scope.contains pc.labelRight with
      | true, some last, true =>
        (i + 1,
         [.mk { name := splitLabel i, type := last.predecessorType }
             [.path { rolesLeft := [], labelRight := pc.labelRight, rolesRight := pc.rolesRight }]],
         .path { rolesLeft := pc.rolesLeft, labelRight := splitLabel i, rolesRight := [] })
      | _, _, _ => (i, [], .path pc)
    | i, pos, .existential e ms =>
      let (i1, headMs, ms') := hoistMatchesGen nextPos scope i (nextPos pos e) ms
      (i1, headMs, .existential e ms')
end

def hoistAtGen (nextPos : Bool → Bool → Bool) (s : Specification) (before : List Match)
    (pivot : Match) (after : List Match) : Split :=
  let scope := scopeAt s before
  let (_, headExtra, tailMatches) := hoistMatchesGen nextPos scope 0 true (pivot :: after)
  let headMatches := before ++ headExtra
  let tailGiven := tailGivenAt s headMatches tailMatches
  { head := { given := s.given, matchList := headMatches,
              projection := .composite (tailGiven.map fun l => .fact l.name l.name) },
    tail := some { given := tailGiven, matchList := tailMatches, projection := s.projection } }

def hoistGen (nextPos : Bool → Bool → Bool) (s : Specification) : Split :=
  match s.matchList.span matchIsDeterministic with
  | (_, []) => { head := s, tail := none }
  | (before, pivot :: after) => hoistAtGen nextPos s before pivot after

def hoistNoPolarity : Specification → Split := hoistGen fun _ _ => true
def hoistNaiveParity : Specification → Split := hoistGen fun pos e => if e then pos else !pos

/-- The counterexample `docs/findings.md` describes: given `p1` with a
multi-valued predecessor role `y`, and a pivot carrying a negative existential
`!E { u2: T [ u2->x = p1->y ] }`. A fact of type `T` reaches one of `p1->y`'s
two values (`a`) but not the other (`b`). The whole specification excludes the
pivot's solution, because that fact witnesses the existential; hoisting the
walk regardless of polarity runs the tail once per value and unions the
results, which does not. -/
def polarityCounterexample : Specification × Graph :=
  let y := role "y" "A"
  let x := role "x" "A"
  let z := role "z" "P"
  let s := spec [("p1", "P")]
    [unknown "u1" "Q" [path [z] "p1" [],
       notExists [unknown "u2" "T" [path [x] "p1" [y]]]]]
    (fact "u1")
  let g : Graph := [
    { id := 0, type := "P", predecessors := [("y", 2), ("y", 3)] },
    { id := 1, type := "Q", predecessors := [("z", 0)] },
    { id := 2, type := "A", predecessors := [] },
    { id := 3, type := "A", predecessors := [] },
    { id := 4, type := "T", predecessors := [("x", 2)] }]
  (s, g)

/-- `hoistNaiveParity` (above) found unsound too, on random specifications
with *two* nested negative existentials sharing a multi-valued label — one
level deeper than `polarityCounterexample`. Reasoning that two negative
existentials cancel back to positive is wrong; the split makes polarity
monotone instead (`Hoist.lean`): a negative existential's matches are
negative regardless of the polarity outside them, and nothing nested inside a
negative existential ever recovers positive polarity.

Two `e1` candidates, `e1A` and `e1B`, each rescued by a different value of
the given's multi-valued `x` role (`e2A` witnesses `e1A` only at `20`, `e2B`
witnesses `e1B` only at `21`), so the whole specification excludes `s1`'s
solution (every `e1` finds *some* rescuing value, `∀e1 ∃v`), but no single
value rescues both at once (no `v` has `∀e1`): naive-parity hoisting picks one
value for the whole head and unions afterward (`∃v ∀e1`), which is strictly
stronger, and empty here. -/
def polarityDoubleNegCounterexample : Specification × Graph :=
  let z := role "z" "P"
  let w := role "w" "A"
  let y := role "y" "A"
  let x := role "x" "A"
  let vR := role "v" "R"
  let vA := role "v" "A"
  let s := spec [("p1", "P")]
    [unknown "s1" "Q" [path [z] "p1" [],
       notExists [unknown "e1" "R" [path [w] "p1" [y],
         notExists [unknown "e2" "S" [path [vR] "e1" [], path [vA] "p1" [x]]]]]]]
    (fact "p1")
  let g : Graph := [
    { id := 0, type := "P", predecessors := [("y", 10), ("x", 20), ("x", 21)] },
    { id := 1, type := "Q", predecessors := [("z", 0)] },
    { id := 2, type := "R", predecessors := [("w", 10)] },
    { id := 3, type := "R", predecessors := [("w", 10)] },
    { id := 4, type := "S", predecessors := [("v", 2), ("v", 20)] },
    { id := 5, type := "S", predecessors := [("v", 3), ("v", 21)] },
    { id := 10, type := "A", predecessors := [] },
    { id := 20, type := "A", predecessors := [] },
    { id := 21, type := "A", predecessors := [] }]
  (s, g)

/-! ## Maintaining a result (jinaga/jinaga-spec#6)

The mutant's candidates for `maintainStep` are the rows that full evaluation
says changed, less one of them, plus one row that did not. -/

def changedRows (s : Specification) (env : Env) (g : Graph) (B : List Fact) : List Row :=
  let old := s.evaluate g env
  let new := s.evaluate (g ++ B) env
  old.filter (!new.contains ·) ++ new.filter (!old.contains ·)

def candidatesDroppingOne (s : Specification) (env : Env) (g : Graph) (B : List Fact) : List Row :=
  let changed := changedRows s env g B
  let unchanged := (s.evaluate g env).filter (!changed.contains ·)
  changed.filter (some · != changed.head?) ++ unchanged.take 1

/-! ## Mutants on the named cases

The split vectors carry no graph, so the split and
maintenance mutants run on the inverse and feed vectors, which do: each a
specification, a graph and givens, and for the inverse vectors a batch. -/

/-- The specifications, graphs and givens of the inverse and feed vectors. -/
def namedGraphs : List (String × Specification × Graph × Env) :=
  inverseCases.map (fun c => (c.name, c.reduced, c.graph ++ c.batch, c.env)) ++
    feedCases.map fun c => (c.name, c.spec, c.graph, c.env)

/-- Whether a mutant of the split, of maintenance, of the store or of hoisting
is caught by some named vector or counterexample, and by which. -/
def namedCatches : List (String × List String) :=
  let split := mutants.map fun (label, mutate) =>
    (label, namedGraphs.filterMap fun (name, s, g, env) =>
      let sp := splitBeforeFirstSuccessor s
      if sp.tail.isSome && !sameSet (s.evaluate g env) ((mutate sp).evaluate g env) then some name else none)
  let maintain := ("drop one changed row from the candidates", inverseCases.filterMap fun c =>
    let (s, env) := (c.reduced, c.env)
    let state := maintainStep (s.evaluate · env) (candidatesDroppingOne s env) (c.graph, s.evaluate c.graph env) c.batch
    if sameSet state.2 (s.evaluate state.1 env) then none else some c.name)
  let (cx, gx) := polarityCounterexample
  let (cx2, gx2) := polarityDoubleNegCounterexample
  let p1 : Env := fun n => if n = "p1" then some 0 else none
  let hoist := [
    ("hoist ignoring polarity", if sameSet (cx.evaluate gx p1) ((hoistNoPolarity cx).evaluate gx p1) then []
      else ["polarityCounterexample"]),
    ("hoist with naive parity", if sameSet (cx2.evaluate gx2 p1) ((hoistNaiveParity cx2).evaluate gx2 p1) then []
      else ["polarityDoubleNegCounterexample"]),
    ("drop the absent-given rule", let (s, store, f) := absentGivenCounterexample
      let env : Env := fun n => if n = "p1" then some f.id else none
      if (evaluateStoreNoGuard (splitBeforeFirstSuccessor s) store f env).isEmpty then []
      else ["absentGivenCounterexample"])]
  split ++ [maintain] ++ hoist

def main (args : List String) : IO UInt32 :=
  match args with
  | ["mutants"] => reportMutants "split, store, maintenance and hoisting" namedCatches
  | _ => do IO.println "usage: check mutants"; return 2
