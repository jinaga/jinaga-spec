import CheckGen

/-!
# Mutants of inversion

`lake exe check-inverse mutants` runs each mutant below on the inverse vectors
(`inverseCases`), and fails if one passes every vector. The statements the
mutants break are proved: `candidates_complete` (`Proofs/Stream.lean`),
`candidates_complete_given` (`Proofs/GivenConditions.lean`), `adds_sound`,
`removes_sound`, `changes_complete` and `exact_correct` (`Proofs/Exact.lean`),
and `reorderOrSelf_correct` (`Proofs/Reorder.lean`). No mutant breaks
navigability; `reorder_navigable` and `reorderChecked_navigable` prove it
outright. The randomized check that screened them before their
proofs, and measured jinaga.js's `invertSpecification` (this port) against
law L4, was removed (jinaga-spec#106); `docs/findings.md` records what it
found.

`lake exe check-inverse dump <file>` writes random specifications and this
port's inverses as JSON, for `ports/typescript/inverse-diff.ts` to compare with
jinaga.js, and `dump-candidates` the inverses `candidates` builds, for
`ports/typescript/reference-diff.ts`. They prove nothing.
-/
open JinagaSpec Build
open Lean (Json)

def JinagaSpec.Operation.name : Operation → String
  | .add => "add"
  | .remove => "remove"

def JinagaSpec.Inverse.describe (ι : Inverse) : String :=
  s!"{ι.operation.name}\n" ++ describeMatch 0 ι.given ++ describeMatches 1 ι.matchList

def fired (inverses : List Inverse) (op : Operation) (s : Specification) (g : Graph) (env : Env) (f : Fact) : List Row :=
  (inverses.filter (·.operation == op)).flatMap (·.fire s g env f)

/-! ## Mutants

Each must be caught by some inverse vector. A fact the store already holds,
notified again (jinaga/jinaga.js#337), is the first: every inverse assumes its
fact has no successors, and this one may. -/

def dropExistentials : Match → Match
  | .mk u cs => .mk u (cs.filter (·.isPath))

/-- Every inverse loses its existential conditions. Caught when an "add"
reports a result the graph does not have. -/
def dropConditions (ι : Inverse) : Inverse :=
  { ι with given := dropExistentials ι.given, matchList := ι.matchList.map dropExistentials }

/-! ## Inverses built from the specification, by rule

To decide which rule an inverse must follow before proving one, these build an
inverse directly from the specification for each way `f` can reach a result,
without `shakeTree` or `simplifyMatches`: the semantics ranges over every fact,
so the order of the matches only has to keep every label bound before it is
used.

A *chain* is a path from the specification's matches down through existential
conditions, one per level, to an unknown that `f` is bound to. The inverse
flattens the chain: each level's matches become ordinary matches, and the
condition the chain passes through is removed. What happens to the *other*
existential conditions at each level is the rule under test. -/

/-- Each chain: the levels it passes through, each with the condition it
takes, and the unknown at the bottom. -/
partial def chains (level : List Match) : List (List (List Match × Condition) × Label) :=
  level.map (([], ·.unknown)) ++
    (level.flatMap (·.conditions)).flatMap fun c =>
      match c with
      | .path _ => []
      | .existential _ inner => (chains inner).map fun (steps, pin) => ((level, c) :: steps, pin)

/-- A rule says what becomes of a level's conditions. It is told whether the
level gained its solution or lost it, the condition the chain takes from this
level (if any), and whether the result as a whole was gained. -/
abbrev InverseRule := (levelGained : Bool) → (taken : Option Condition) → (resultGained : Bool) → Condition → Option Condition

def flatten (rule : InverseRule) (top : List Match) (steps : List (List Match × Condition)) : List Match :=
  let flags := steps.map fun (_, c) => match c with | .existential e _ => e | .path _ => true
  let finalLevel := match steps.getLast? with
    | some (_, .existential _ inner) => inner
    | _ => top
  let levels := (steps.map (·.1)) ++ [finalLevel]
  let resultGained := (flags.filter (!·)).length % 2 == 0
  (levels.zip (List.range levels.length)).flatMap fun (ms, k) =>
    let gained := ((flags.drop k).filter (!·)).length % 2 == 0
    let taken := (steps[k]?).map (·.2)
    ms.map fun m => .mk m.unknown (m.conditions.filterMap (rule gained taken resultGained))

/-- Every result any chain's inverse reports, whatever its operation. -/
def ruleCandidates (rule : InverseRule) (s : Specification) (g : Graph) (env : Env) (f : Fact) : List Row :=
  let top := s.given.map (fun l => Match.mk l []) ++ s.matchList
  ((chains top).filter (·.2.type == f.type)).flatMap fun (steps, pin) =>
    ((evalMatches g (fun _ => none) (flatten rule top steps)).filter fun σ =>
      σ pin.name == some f.id && s.given.all fun l => σ l.name == env l.name).map
      fun σ => s.projection.labels.map σ

/-- jinaga.js#338 as proposed: keep the enclosing conditions as written when the
result was gained, negate them when it was lost, keep every sibling. -/
def rule338 : InverseRule := fun _ taken resultGained c =>
  if some c == taken then
    match c with
    | .existential e ms => if resultGained then some c else some (.existential (!e) ms)
    | .path _ => some c
  else some c

/-- What a producer of candidates is given: the specification, the givens, the
graph before `f`, and `f`. -/
abbrev Producer := Specification → Env → Graph → Fact → List Row

def byRule (rule : InverseRule) : Producer := fun s env store f => ruleCandidates rule s (store ++ [f]) env f

/-- The results `f` changes on `store` that a producer's candidates miss. -/
def producerMisses (produce : Producer) (s : Specification) (env : Env) (store : Graph) (f : Fact) : List Row :=
  let old := s.evaluate store env
  let new := s.evaluate (store ++ [f]) env
  let changed := new.filter (!old.contains ·) ++ old.filter (!new.contains ·)
  if changed.isEmpty then [] else
    let candidates := produce s env store f
    changed.filter (!candidates.contains ·)

/-! ## Exact inverses: the mutants' families -/

/-- `factChanges`, `changes` with the inverse families as parameters, for the
mutants. The specification's own definitions stay unparameterized. -/
def changesWith (adds removes : Specification → List Specification) (s : Specification) (env : Env)
    (g : Graph) (B : List Fact) : List Row × List Row :=
  let new := g ++ B
  let each (f : Fact) : List Row × List Row :=
    if s.given.any (env ·.name == some f.id) then (s.read new env, [])
    else if s.given.all (new.has env) then
      (((adds s).map reorderOrSelf).flatMap (·.evaluate new (pinEnv s env f)),
       ((removes s).map reorderOrSelf).flatMap (·.evaluate new (pinEnv s env f)))
    else ([], [])
  (B.flatMap (each · |>.1), B.flatMap (each · |>.2))

/-- The projection widened to name every top-level unknown. -/
def widen (s : Specification) : Specification :=
  let labels := (s.projection.labels ++ s.matchList.map (·.unknown.name)).eraseDups
  { s with projection := .composite (labels.map fun l => .fact l l) }

/-! ## Reordering -/

/-- Mutant: a reordering that forgets to reverse the edges it moves. -/
def unreversed (r : Specification) : Specification :=
  { r with matchList := r.matchList.map fun
    | .mk u cs => .mk u (cs.map fun
      | .path pc => .path { rolesLeft := pc.rolesRight, labelRight := pc.labelRight, rolesRight := pc.rolesLeft }
      | c => c) }

/-! ## Dump for the TypeScript comparison -/

/-- Random specifications, reused names included, with the inverses
`candidates` builds and reorders, for `ports/typescript/reference-diff.ts`. -/
def dumpCandidates (path : System.FilePath) (seed : Nat) : IO Unit := do
  let mut gen : StdGen × Nat := (mkStdGen seed, 0)
  let mut out : Array Json := #[]
  for _ in [0:400] do
    let (s, g) := (genSpec 3 true).run gen
    gen := g
    let is := inverses s
    out := out.push (Json.mkObj [("specification", specificationToJson s),
      ("inverses", Json.arr (is.map specificationToJson).toArray),
      ("reordered", Json.arr (is.map (specificationToJson ∘ reorderOrSelf)).toArray)])
  IO.FS.writeFile path ((Json.arr out).compress ++ "\n")
  IO.println s!"wrote {out.size} specifications to {path}"

def dump (path : System.FilePath) (seed : Nat) : IO Unit := do
  let mut gen : StdGen × Nat := (mkStdGen seed, 0)
  let mut out : Array Json := #[]
  for _ in [0:400] do
    -- No reused names: with them, two matches of one name can carry the same
    -- condition, and the TypeScript removes it by identity where the port
    -- removes it by equality (`Inverse.lean`). jinaga.js#343 is that case.
    let (s, g) := (genSpec 3 false).run gen
    gen := g
    let inverses := match invertSpecification s with
      | .ok is => Json.arr (is.map fun ι => Json.str ι.describe).toArray
      | .error e => Json.mkObj [("error", Json.str e.message)]
    out := out.push (Json.mkObj [("specification", specificationToJson s), ("inverses", inverses)])
  IO.FS.writeFile path ((Json.arr out).compress ++ "\n")
  IO.println s!"wrote {out.size} specifications to {path}"

/-! ## Mutants on the named cases -/

/-- Each fact of a case's batch in turn, fresh on the graph and the batch before it. -/
def JinagaSpec.InverseCase.steps (c : InverseCase) : List (Graph × Fact) :=
  (c.batch.zip (List.range c.batch.length)).map fun (f, i) => (c.graph ++ c.batch.take i, f)

/-- Whether the rows `found` miss one the change from `old` to `new` gained or lost. -/
def missesChange (old new found : List Row) : Bool :=
  (new.filter (!old.contains ·) ++ old.filter (!new.contains ·)).any (!found.contains ·)

/-- Whether a named case catches each mutant. -/
def caseCatches (c : InverseCase) : List (String × Bool) :=
  let s := c.reduced
  let env := c.env
  let whole := c.graph ++ c.batch
  -- The batch mutants read the case's conditioned specification, reduced.
  let cc := c.conditioned
  let red := reduceGivenConditions (givenConditionsLabel cc) cc
  let batchMisses (found : List Row) := isWellFormed red && missesChange (cc.read c.graph env) (cc.read whole env) found
  -- The exact mutants read the specification widened to project its unknowns.
  let w := if projectsUnknowns s then s else widen s
  let exactNew := w.read whole env
  [("notify a fact the store already has", match invertSpecification s with
      | .ok inverses => whole.any fun f => (fired inverses .add s whole env f).any (!(s.evaluate whole env).contains ·)
      | .error _ => false),
   ("drop existential conditions", match invertSpecification s with
      | .ok inverses => c.steps.any fun (store, f) =>
        (fired (inverses.map dropConditions) .add s (store ++ [f]) env f).any (!(s.evaluate (store ++ [f]) env).contains ·)
      | .error _ => false),
   ("#338 as proposed", c.steps.any fun (store, f) => !(producerMisses (byRule rule338) s env store f).isEmpty),
   ("read each fact alone", batchMisses (c.batch.flatMap fun f => candidates red env c.graph [f])),
   ("ignore a given arriving", batchMisses (c.batch.flatMap fun f =>
      if red.given.any (env ·.name == some f.id) then [] else factCandidates red env whole f)),
   ("drop conditions on a given", batchMisses (candidates c.spec env c.graph c.batch)),
   ("add inverses without the re-attached conditions",
      (changesWith (inversesFor true) removeInverses w env c.graph c.batch).1.any (!exactNew.contains ·)),
   ("remove inverses without the flipped test",
      (changesWith addInverses (inversesFor false) w env c.graph c.batch).2.any (exactNew.contains ·)),
   ("swap roles of every path condition", (inverses s).any fun i => match reorderChecked i with
      | none => false
      | some r => c.steps.any fun (store, f) =>
        let g' := store ++ [f]
        let e := pinEnv s env f
        !sameSet (i.evaluate g' e) ((unreversed r).evaluate g' e))]

def mutantsOnCases : IO UInt32 :=
  let byCase := inverseCases.map fun c => (c.name, caseCatches c)
  let labels := ((byCase.head?.map (·.2)).getD []).map (·.1)
  reportMutants "inverse" <| labels.map fun label =>
    (label, (byCase.filter fun (_, cs) => cs.contains (label, true)).map (·.1))

def main (args : List String) : IO UInt32 := do
  match args with
  | "dump-candidates" :: rest =>
    dumpCandidates (rest.getD 0 "candidates-dump.json") ((rest.getD 1 "1").toNat?.getD 1)
    return 0
  | "dump" :: rest =>
    dump (rest.getD 0 "inverse-dump.json") ((rest.getD 1 "1").toNat?.getD 1)
    return 0
  | ["mutants"] => mutantsOnCases
  | _ => IO.println "usage: check-inverse mutants | dump [file] [seed] | dump-candidates [file] [seed]"; return 2
