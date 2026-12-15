import ContentMutants
import JinagaSpec.EstablishedCases
import CheckGen
import JinagaSpec.Purge

/-!
# The cost of guarded reads (jinaga-spec#165 T19b)

`lake exe measure-purge` (and `lake exe measure-purge fam` for the family
probe as well) measures, on the established reads, probe C and the family
probe, how many reads `Specification.isGuardedRead` admits under purge
conditions taken from each read: each negative condition of a match whose
matches have only path conditions among themselves and the match becomes a
purge condition on the match's type (an over-approximation of the root
types). It counts the reads guarded as they stand, those that adding the
missing purge conditions guards, those given a root (outside the
guarantee), and those refused for a root inside a condition or a path
through a root's type; and the changes T19b made to the check: the reads
the path clause newly refuses, and the reads the narrower clause (b) wins
back. Not run by `scripts/verify.sh`.
-/
open JinagaSpec Build
partial def genSucc2 (maxDepth : Nat) (scope : List (Name × Name)) (name : Name) (depth : Nat) : Gen Match := do
  let type ← pick feedTypes
  let (parent, parentType) ← pick scope
  let mut conditions := [path [toRole parentType] parent]
  if ← chance 1 2 then
    let (other, otherType) ← pick scope
    conditions := conditions ++ [path [toRole otherType] other]
  for _ in [0:(← below (if depth == 0 then 4 else 2))] do
    if depth < maxDepth then
      let inner ← genSucc2 maxDepth ((name, type) :: scope) s!"e{← fresh}" (depth + 1)
      conditions := conditions ++ [if ← chance 1 4 then exists' [inner] else notExists [inner]]
  return .mk { name := name, type := type } conditions

def genFamily : Gen Specification := do
  let given := [("p1", "R")] ++ (if ← chance 1 2 then [("p2", "A")] else [])
  let mut scope := given
  let mut matchList := []
  for i in [0:(← below 3) + 2] do
    let m ← genSucc2 2 scope s!"u{i + 1}" 0
    matchList := matchList ++ [m]
    scope := scope ++ [(m.unknown.name, m.unknown.type)]
  let labels := matchList.map (·.unknown.name)
  let s : Specification := { given := givens given, matchList := matchList, projection := .composite (labels.map (fun l => Component.fact l l)) }
  if ← chance 1 2 then
    return { s with projection := ← genChildProjection scope labels 0 }
  return s

def admitWith (m : EstablishedMutant) (bind : Specification → Bool) (R : Rule) (s : Specification) : Bool :=
  let est := m.establish (m.ruleFeeds R)
  bind s && (m.admitRead est (fun f => !(m.answer est f).2.2.2.2.isEmpty) (m.readFeeds s)).1

/-- Each negative condition of a match whose matches have only path
conditions naming the match or each other, taken as a purge condition on the
match's type. -/
def synth (f : Specification) : List PurgeCondition :=
  (deepMatches (f.matchList ++ (f.projection.paths.map (·.1)).flatten)).flatMap fun x =>
    x.negatives.filterMap fun ns =>
      let scope := x.unknown.name :: ns.map (·.unknown.name)
      if ns.all (·.conditions.all fun c => match c with
          | .path pc => scope.contains pc.labelRight
          | _ => false) then
        some { given := [x.unknown], matchList := ns, projection := .composite [] }
      else none



/-- Each root-type match of `s` (top level, child specifications included) with the purge conditions on its type it lacks, added. -/
def guardMatch (pcs : List PurgeCondition) (m : Match) : Match :=
  let missing := pcs.filter fun pc => pc.given.any (·.type == m.unknown.type) && !m.negatives.any (pc.isInstance m.unknown)
  .mk m.unknown (m.conditions ++ missing.map fun pc =>
    let g := (pc.given.head?.map (·.name)).getD ""
    notExists (relabelMatches (fun x => if x == g then m.unknown.name else m.unknown.name ++ "_" ++ x) pc.matchList))

partial def guardProjection (pcs : List PurgeCondition) : Projection → Projection
  | .composite cs => .composite (cs.map fun
      | .specification n ms p => .specification n (ms.map (guardMatch pcs)) (guardProjection pcs p)
      | c => c)
  | p => p

def addGuards (pcs : List PurgeCondition) (s : Specification) : Specification :=
  { s with matchList := s.matchList.map (guardMatch pcs), projection := guardProjection pcs s.projection }

/-- A read checked match by match with `check`. -/
def guardedWith (check : Match → Bool) (pcs : List PurgeCondition) (s : Specification) : Bool :=
  s.given.all (!isRootType pcs ·.type) && s.descendants.all fun d => d.matchList.all check

/-- Clause (b) as T19b first stated it: no path clause, every root inside a condition refused. -/
def firstClause (pcs : List PurgeCondition) (m : Match) : Bool :=
  m.carriesPurge pcs && m.conditions.all fun c => c.isPurgeOn pcs m.unknown || !(deepConditions [c]).any (isRootType pcs ·.unknown.type)

def report (label : String) (reads : List (String × Rule × Specification)) : IO Unit := do
  let mut bound := 0; let mut withPcs := 0; let mut already := 0; let mut givenRoot := 0; let mut needGuard := 0
  let mut refused := 0; let mut feedsBefore := 0; let mut feedsAfter := 0
  let mut first := 0; let mut flat := 0; let mut pathRefused := 0; let mut wonBack := 0
  for (_, R, s) in reads do
    unless admitWith {} Specification.isBindable R s do continue
    bound := bound + 1
    let f := s.feedForm
    let pcs := synth f
    if pcs.isEmpty then continue
    withPcs := withPcs + 1
    -- The check as first stated, with the path clause added, and as it stands.
    let g1 := guardedWith (firstClause pcs) pcs f
    let g2 := guardedWith (·.isGuardedFlat pcs) pcs f
    let g3 := f.isGuardedRead pcs
    if g1 then first := first + 1
    if g2 then flat := flat + 1
    if g1 && !g2 then pathRefused := pathRefused + 1
    if g3 && !g2 then wonBack := wonBack + 1
    if g3 then already := already + 1; continue
    if f.given.any (isRootType pcs ·.type) then givenRoot := givenRoot + 1; continue
    let f' := addGuards pcs f
    if f'.isGuardedRead pcs then
      needGuard := needGuard + 1
      feedsBefore := feedsBefore + (f.feedsUnder pcs).length
      feedsAfter := feedsAfter + (f'.feedsUnder pcs).length
    else refused := refused + 1
  IO.println s!"{label}: {reads.length} reads; bound {bound}; with purge conditions {withPcs}; guarded {already}; guarded once guards are added {needGuard} (feeds {feedsBefore} -> {feedsAfter}); given of a root type {givenRoot}; refused (a root inside a condition, or a path through a root type) {refused}. The check as first stated admits {first}; the path clause refuses {pathRefused} of them; clause (b) alone admits {flat}; the narrower clause (b) wins back {wonBack}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let est := establishedCases.filterMap fun c => c.read.map fun s => (c.name, c.rule, s)
  report "established" est
  let mut reads : List (String × Rule × Specification) := feedCases.map fun c => (c.name, { share := c.spec, user := none }, c.spec)
  for seed in [1:6] do
    let mut st : StdGen × Nat := (mkStdGen seed, 0)
    for i in [0:120] do
      let (s0, st') := genFeedSpec.run st
      st := st'
      if (declaredMatches s0.matchList).length > 7 then continue
      if !isWellFormedDeep s0 then continue
      reads := reads ++ [(s!"rand{seed}.{i}", { share := s0, user := none }, s0)]
  report "probe C" reads
  if args.contains "fam" then
    let mut fam : List (String × Rule × Specification) := []
    for seed in [1:7] do
      let mut st : StdGen × Nat := (mkStdGen seed, 0)
      for i in [0:60] do
        let (s0, st') := genFamily.run st
        st := st'
        if (declaredMatches s0.matchList).length > 9 then continue
        if !isWellFormedDeep s0 then continue
        fam := fam ++ [(s!"fam{seed}.{i}", { share := s0, user := none }, s0)]
    report "family probe" fam
