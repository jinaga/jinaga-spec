import JinagaSpec
import CheckGen

/-!
# Mutants of the content store

One read handler, one write handler and one save step, parameterized over the
rule each mutant breaks. Shared by `check-content`, which checks that SEC-1 to
SEC-5, `read_badRequest`, `confirmsIncludes_eq_includes`, `read_admitted`,
`Replicator.save_fresh`, `Replicator.run_closed` and the hold's theorems rule out each one, and `lake exe vectors`, which checks that the content vectors
catch each one.

A mutant labelled `vectors:` is one the random histories and the fixture do
not reach: the vectors catch it (`ContentCases.lean`), and `check-content`
does not require a statement to.
-/
open JinagaSpec

-- To memoize per specification (`Prepared`, and `boundWith` in `check-content`).
deriving instance BEq for Condition, Match
deriving instance BEq for Projection, Component
deriving instance BEq for Specification

/-- The correspondences of one feed to one rule feed. -/
abbrev Corrs := List (List (Name × Name))

/-- What `Policy.distributes` computes from the specifications alone, once:
each rule's feeds, the feeds of the proofs' specifications with their
correspondences to each rule's feeds, and whether each rule's user query is
bound. `check-content` asks for the decision on every read of every mutant,
and recomputing these dominated its time. With `specs` and `bounds` empty,
nothing is memoized: `Prepared.distributes` and `Prepared.reactive` are
`Policy.distributes` and `Policy.reactive`, which `check-content` confirms on
every read. -/
structure Prepared where
  policy : Policy
  rules : List (Rule × List Specification)
  /-- The correspondences of a feed to a rule feed: `Specification.correspondences`,
  or a mutant's. -/
  corr : Specification → Specification → Corrs := Specification.correspondences
  /-- Each feed of each specification, with `corr` to each rule's feeds, rule by rule. -/
  specs : List (Specification × List (Specification × List (List Corrs))) := []
  bounds : List (Specification × Bool) := []

/-- `corr` of the feed `f` to each rule's feeds, rule by rule. -/
def Prepared.corrsOf (k : Prepared) (f : Specification) : List (List Corrs) :=
  k.rules.map fun (_, rfs) => rfs.map (k.corr f)

/-- `k` with the correspondences `c`, memoized for the same specifications. -/
def Prepared.withCorr (k : Prepared) (c : Specification → Specification → Corrs) : Prepared :=
  let k := { k with corr := c }
  { k with specs := k.specs.map fun (s, fs) => (s, fs.map fun (f, _) => (f, k.corrsOf f)) }

/-- `P` prepared, with the feeds of `specs` and the user queries' `Proof.bound`. -/
def Prepared.of (P : Policy) (specs : List Specification := []) (memo : Bool := false) : Prepared :=
  let bounds := if memo then (P.rules.filterMap (·.user)).map fun q => (q, isWellFormedDeep q && isConnectedDeep q) else []
  let k : Prepared := { policy := P, rules := P.rules.map fun R => (R, R.share.feeds), bounds }
  { k with specs := specs.map fun s => (s, s.feeds.map fun f => (f, k.corrsOf f)) }

/-- The feeds of `p`, each with its correspondences to each rule's feeds. -/
def Prepared.feeds (k : Prepared) (p : Proof) : List (Proof × List (List Corrs)) :=
  let fs := match k.specs.find? (·.1 == p.spec) with
    | some (_, fs) => fs
    | none => p.spec.feeds.map fun f => (f, k.corrsOf f)
  fs.map fun (f, cs) => (p.feedProof f, cs)

def Prepared.bound (k : Prepared) (q : Proof) : Bool :=
  match k.bounds.find? (·.1 == q.spec) with
  | some (_, b) => q.givens.length == q.spec.given.length && b
  | none => q.bound

/-! ## Mutants of the canonical comparison

One comparison of canonical forms, parameterized over what it compares
(`Compare`), and transforms of the specifications compared. With no field
changed and no transform, `correspondencesWith` is
`Specification.correspondences`, which `check-content` confirms through
`Policy.distributes` on every read. -/

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (sublists xs).flatMap fun ys => [x :: ys, ys]

/-- What a mutant of `Form.equiv` compares. -/
structure Compare where
  /-- The facts of the tuple merged into outer labels (`Form.typed`). -/
  typed : Bool := true
  /-- The conditions. -/
  conds : Bool := true
  /-- The conditions inside conditions. -/
  nested : Bool := true
  /-- Pair the conditions in the order written, not by a bijection. -/
  ordered : Bool := false
  /-- Ask only that the feed's form be within the rule feed's. -/
  within : Bool := false

partial def Compare.equiv (c : Compare) (π : List (Name × Name)) (F F' : Form) : Bool :=
  let same {α β : Type} (r : α → β → Bool) (xs : List α) (ys : List β) : Bool :=
    if c.within then xs.all fun x => ys.any (r x) else sameUnder r xs ys
  let inner : Compare := { c with conds := c.nested }
  let cond (x y : Form) : Bool := (bijections x.nodes y.nodes).any fun lam => fresh lam π && inner.equiv (lam ++ π) x y
  F.flag == F'.flag && same (labelRelated π) F.nodes F'.nodes && (!c.typed || same (labelRelated π) F.typed F'.typed) &&
    same (edgeRelated π) F.edges F'.edges &&
    (!c.conds || if c.ordered then F.conds.length == F'.conds.length && (F.conds.zip F'.conds).all fun (x, y) => cond x y
      else same cond F.conds F'.conds)

/-- `Specification.correspondences`, comparing with `c` after `pre`. -/
def Compare.correspondences (c : Compare) (pre : Specification → Specification) (s t : Specification) :
    List (List (Name × Name)) :=
  let s := pre s
  let t := pre t
  -- Within a rule feed, the feed's facts are some of the rule feed's.
  let targets := if c.within then sublists t.form.nodes else [t.form.nodes]
  let F := s.form
  let F' := t.form
  if s.canonical && t.canonical then
    (bijections s.usedGiven t.usedGiven).filter fun γ => targets.any fun ns =>
      (bijections F.nodes ns).any fun lam => fresh lam γ && c.equiv (lam ++ γ) F F'
  else []

/-- jinaga.js's alias (jinaga/jinaga.js#478): a path condition with no roles
that is not its match's first adds no fact, so it is dropped. -/
partial def dropAliases : List Match → List Match :=
  List.map fun
    | .mk u (c :: cs) => .mk u (c :: (cs.filter fun
        | .path pc => !(pc.rolesLeft.isEmpty && pc.rolesRight.isEmpty)
        | .existential .. => true).map fun
          | .existential e ms => .existential e (dropAliases ms)
          | c => c)
    | m => m

/-- Merge labels from outside a level that its matches equate: each becomes
the first outer label of its class, so a pair of givens `x = a, x = b`
binds only `a`, and `x = d, x = e` inside a negative condition becomes a
condition on `d` alone. -/
partial def mergeOuter (outer : List Name) (ms : List Match) : List Match :=
  let eqs := equalities ms
  let ren (z : Name) : Name :=
    if outer.contains z then (outer.find? fun o => (closure eqs z).contains o).getD z else z
  let inner := outer ++ ms.map (·.unknown.name)
  ms.map fun
    | .mk u cs => .mk u (cs.map fun
      | .path pc => .path { pc with labelRight := ren pc.labelRight }
      | .existential e ms' => .existential e (mergeOuter inner ms'))

def JinagaSpec.Specification.mapMatches (f : Specification → List Match → List Match) (s : Specification) : Specification :=
  { s with matchList := f s s.matchList }

/-- What a mutant of `Policy.distributes` changes. With no field changed,
`Distribution.distributes` is `Policy.distributes`, which `check-content`
confirms on every read. -/
structure Distribution where
  /-- The correspondences of a feed to a rule feed tried; `none` is
  `Specification.correspondences`. Applied once per history
  (`Distribution.prepare`), not on each read. -/
  corr : Option (Specification → Specification → List (List (Name × Name))) := none
  /-- The rule's user query must name the reader. -/
  users : Bool := true
  /-- One rule must cover every feed. -/
  oneRule : Bool := false
  /-- A proof with no feeds is distributed. -/
  vacuous : Bool := false
  /-- Every feed is asked about, not only the first. -/
  everyFeed : Bool := true

/-- `Rule.assignments`, from the feed's correspondences to the rule's feeds. -/
def assignmentsOf (cs : List Corrs) (f : Proof) : List Env :=
  cs.flatMap fun c => c.map fun γ => assignment γ (f.spec.bindGivens f.givens)

/-- `Policy.userProofs`. -/
def Prepared.userProofs (k : Prepared) (p : Proof) : List Proof :=
  (k.feeds p).flatMap fun (f, css) => (k.rules.zip css).flatMap fun ((R, _), cs) =>
    (assignmentsOf cs f).filterMap R.userProof

/-- `Policy.wakes`. -/
def Prepared.wakes (k : Prepared) (g : Graph) (B : List Fact) (h : Held) : Bool :=
  h.user.any fun u => h.proof.mayChange g B h.key || (k.userProofs h.proof).any (·.mayChange g B u)

/-- `Rule.covers`, with the user query `m` makes. -/
def Distribution.covers (m : Distribution) (k : Prepared) (R : Rule) (cs : List Corrs) (u : User)
    (f : Proof) (g : Graph) : Bool :=
  (assignmentsOf cs f).any fun a =>
    !m.users || R.user.isNone || (R.userProof a).any fun q => k.bound q && q.confirms g u

/-- `k` with `m`'s correspondences. -/
def Distribution.prepare (m : Distribution) (k : Prepared) : Prepared :=
  match m.corr with
  | some c => k.withCorr c
  | none => k

def Distribution.distributes (m : Distribution) (k : Prepared) (g : Graph) (u : User) (p : Proof) : Bool :=
  match k.feeds p with
  | [] => m.vacuous
  | fs@(f :: _) =>
    let fs := if m.everyFeed then fs else [f]
    if m.oneRule then k.rules.zipIdx.any fun ((R, _), i) => fs.all fun (f, css) => m.covers k R (css.getD i []) u f g
    else fs.all fun (f, css) => (k.rules.zip css).any fun ((R, _), cs) => m.covers k R cs u f g

/-- `Policy.distributes`. -/
def Prepared.distributes (k : Prepared) (u : User) (p : Proof) (g : Graph) : Bool :=
  ({} : Distribution).distributes k g u p

/-- `Policy.admits`. -/
def Prepared.admits (k : Prepared) (g : Graph) (u : User) (key : FactId) (p : Proof) : Bool :=
  k.distributes u p g && p.includes g key

/-- `Policy.shares`. -/
def Prepared.shares (k : Prepared) (p : Proof) : Bool :=
  let fs := k.feeds p
  !fs.isEmpty && fs.all fun (_, css) => css.any (·.any (!·.isEmpty))

/-- `Policy.reactive`. -/
def Prepared.reactive (k : Prepared) (u : User) (p : Proof) (g : Graph) : Bool :=
  !k.distributes u p g && k.shares p

/-- What a mutant changes. With no field changed, `readWith`, `writeWith` and
`stepWith` are `Replicator.read`, `Replicator.write` and `Replicator.step`, which `check-content` confirms on
every request. The specification's own handlers stay unparameterized. -/
structure Mutant where
  /-- Which proofs a read accepts (RR-1); `none` is `Proof.bound`. -/
  bound : Option (Proof → Bool) := none
  /-- How a read finds the object for a key. -/
  lookup : Policy → Replicator → FactId → Option Bytes := fun _ r k => r.objects.lookup k
  /-- Whether the distribution rules let a reader run the proof (RR-3). -/
  distributes : Prepared → Graph → User → Proof → Bool := fun k g u p => k.distributes u p g
  /-- What the decision computes once per history (`Distribution.prepare`). -/
  prepare : Prepared → Prepared := id
  /-- The replicator's check that the proof includes the key (RR-4). -/
  confirm : Graph → FactId → Proof → Bool := fun g key p => p.confirmsIncludes g key
  /-- Answer 404 before checking the proof. -/
  existenceFirst : Bool := false
  /-- Whether the writer may create the fact. -/
  mayCreate : Policy → User → Graph → Fact → Bool := Policy.mayCreate
  /-- Compare the uploaded bytes with the content hash. -/
  checkHash : Bool := true
  /-- Compare the bytes with the content hash before checking the constraints. -/
  hashFirst : Bool := false
  /-- Answer a repeat upload (RW-8) before checking the writer. -/
  repeatFirst : Bool := false
  /-- Bytes that do not match take the stored bytes of the same hash instead. -/
  hashShortcut : Bool := false
  /-- A save stores a batch only if it is fresh. -/
  checkFresh : Bool := true
  /-- A save stores a batch only if the store and the batch hold every
  predecessor it names. -/
  checkClosed : Bool := true

/-- `Replicator.read`, with the rules `m` changes. The decision reads only the
fact store (its fields take a `Graph`), so a caller that asks the same read
of several states with one store may pass it as `decided`. -/
def readWith (m : Mutant) (P : Policy) (r : Replicator) (user : Option User) (key : FactId) (p : Proof)
    (decided : Option Bool := none) (k : Prepared := .of P) : Response :=
  match user with
  | none => .unauthenticated
  | some u =>
    if !(m.bound.getD Proof.bound) p then .badRequest
    else if m.existenceFirst && (m.lookup P r key).isNone then .notUploaded
    else if !(decided.getD (m.distributes k r.store u p && m.confirm r.store key p)) then .forbidden
    else match m.lookup P r key with
      | none => .notUploaded
      | some o => .ok o

def writeWith (m : Mutant) (P : Policy) (r : Replicator) (user : Option User) (key : FactId) (o : Bytes) :
    Replicator × Response :=
  match user with
  | none => (r, .unauthenticated)
  | some u =>
    match r.store.factOf key with
    | none => (r, .factMissing)
    | some f =>
      if m.repeatFirst && (r.objects.lookup key).isSome then (r, .alreadyStored)
      else if !m.mayCreate P u r.store f then (r, .forbidden)
      else match P.contentHash f with
      | none => (r, .unprocessable)
      | some h =>
        if !m.hashFirst && !P.fits f o then (r, .tooLarge) else
        let known := if m.hashShortcut then (r.objects.find? fun (_, b) => P.hash b == h).map (·.2) else none
        let o := if P.hash o != h then known.getD o else o
        if m.checkHash && P.hash o != h then (r, .unprocessable)
        else if m.hashFirst && !P.fits f o then (r, .tooLarge)
        else match r.objects.lookup key with
          | some _ => (r, .alreadyStored)
          | none => ({ r with objects := (key, o) :: r.objects }, .stored)

def stepWith (m : Mutant) (P : Policy) (r : Replicator) : Event → Replicator
  | .save B =>
    if (!m.checkFresh || isFresh r.store B) && (!m.checkClosed || isClosed r.store B) then
      { r with store := r.store ++ B }
    else r
  | .write u key o => (writeWith m P r u key o).1

/-- The spoof: any object stored under a key whose fact has the same content
hash. -/
def byContentHash (P : Policy) (r : Replicator) (k : FactId) : Option Bytes :=
  match (r.store.factOf k).bind P.contentHash with
  | none => none
  | some h => (r.objects.find? fun (k', _) => (r.store.factOf k').bind P.contentHash == some h).map (·.2)

/-- What a mutant of the replicator's check, `Proof.confirmsIncludes`,
changes. With no field changed, `confirmsWith` is `Proof.confirmsIncludes`,
which `check-content` confirms on every read. -/
structure Check where
  /-- The specifications checked: every descendant, or fewer. -/
  descendants : Specification → List Specification := Specification.descendants
  /-- The labels of a descendant that may hold the key: those projected
  that are not inputs, or more. -/
  labels : Specification → List Name := fun d => d.projection.labels.filter (!d.isInput ·)
  /-- The pinned match keeps its own conditions. -/
  keepConditions : Bool := true
  /-- Every given must be held. -/
  held : Bool := true

def Check.pinResult (c : Check) (d : Specification) (u : Label) : Specification :=
  { given := d.given ++ [{ name := pinLabel, type := u.type }], projection := .fact u.name,
    matchList := d.matchList.map fun m => if m.unknown.name == u.name then
      .mk m.unknown (pinCondition :: if c.keepConditions then m.conditions else []) else m }

def Check.bindsResult (c : Check) (d : Specification) (g : Graph) (env : Env) (key : FactId) (l : Name) : Bool :=
  match d.matchList.find? (·.unknown.name == l) with
  | some m => !((reorderOrSelf (c.pinResult d m.unknown)).evaluate g (env.bind pinLabel key)).isEmpty
  | none => env l == some key && !(evalMatches g env d.matchList).isEmpty

def confirmsWith (c : Check) (p : Proof) (g : Graph) (key : FactId) : Bool :=
  (c.descendants p.spec).any fun d =>
    let env := d.bindGivens p.givens
    (!c.held || d.given.all (g.has env)) && (c.labels d).any (c.bindsResult d g env key)

/-- Mutants of the replicator's check that the proof includes the key. -/
def checkMutants : List (String × Check) := [
  ("read_admitted: check the top-level specification only, ignoring child specifications",
    { descendants := fun s => [s] }),
  ("SEC-1: include the key at any projected label, a given included", { labels := (·.projection.labels) }),
  -- A label-based test: a label is an input only if it is a given's name, so
  -- an alias of a given (`x = d`) passes.
  ("SEC-1: decide whether a label is an input by its name",
    { labels := fun d => d.projection.labels.filter fun l => !d.given.any (·.name == l) }),
  ("SEC-1: drop the pinned match's own conditions", { keepConditions := false }),
  ("confirmsIncludes_eq_includes: skip the check that the givens are held", { held := false })
]

/-- A comparison mutant, with no transform. -/
def comparing (c : Compare) : Distribution := { corr := some (c.correspondences id) }

/-- jinaga.js's `permutationsOf` (jinaga/jinaga.js#477): every assignment of
the givens by type, once some correspondence exists. -/
def everyAssignment : Distribution :=
  { corr := some fun s t => if s.equivalent t then bijections s.usedGiven t.usedGiven else [] }

/-- jinaga.js's aliases (jinaga/jinaga.js#478). -/
def jinagaAliases : Distribution := { corr := some (({} : Compare).correspondences (·.mapMatches fun _ => dropAliases)) }

/-- Two givens a specification equates merged into the first. -/
def mergeGivens : Distribution :=
  { corr := some (({} : Compare).correspondences (·.mapMatches fun s => mergeOuter (s.given.map (·.name)))) }

/-- Mutants of the distribution rules' check. -/
def distributionMutants : List (String × Distribution) := [
  ("SEC-1: distribute a proof with no feeds", { vacuous := true }),
  ("SEC-1: skip the user query", { users := false }),
  ("SEC-1: cover a feed by a rule feed that contains it", comparing { within := true }),
  ("SEC-1: ignore not-exists conditions", comparing { conds := false }),
  ("vectors: ignore the facts of the tuple merged into givens", comparing { typed := false }),
  ("vectors: pair conditions in the order written", comparing { ordered := true }),
  ("read_admitted: ask one rule to cover every feed", { oneRule := true }),
  ("SEC-1: try every type-matching assignment of the givens", everyAssignment),
  ("SEC-1: drop a zero-role path condition on a known unknown", jinagaAliases),
  ("read_admitted: merge two givens the matches equate, binding the first", mergeGivens)
]

def mutants : List (String × Mutant) := [
  ("SEC-1: no inclusion check", { confirm := fun _ _ _ => true }),
  ("SEC-1: ask the rules about the first feed only",
    { distributes := ({ everyFeed := false } : Distribution).distributes })] ++
  distributionMutants.map (fun (label, d) => (label, { distributes := d.distributes, prepare := d.prepare })) ++
  checkMutants.map (fun (label, c) => (label, { confirm := fun g key p => confirmsWith c p g key })) ++ [
  ("RR-1: check only the top-level specification",
    { bound := some fun p => p.givens.length == p.spec.given.length && isWellFormed p.spec }),
  ("RR-1: skip the connectedness check",
    { bound := some fun p => p.givens.length == p.spec.given.length && isWellFormedDeep p.spec }),
  ("SEC-1: no distribution check", { distributes := fun _ _ _ _ => true }),
  ("SEC-2: store bytes without hashing them", { checkHash := false }),
  ("SEC-3: authorize the fact's presence, not the writer", { mayCreate := fun _ _ _ _ => true }),
  ("SEC-3: map a key to stored bytes of the same hash", { hashShortcut := true }),
  ("SEC-4: look an object up by its content hash", { lookup := byContentHash }),
  ("SEC-5: answer 404 before checking the proof", { existenceFirst := true }),
  ("SEC-5: answer a repeat upload before checking the writer", { repeatFirst := true }),
  ("write_tooLarge: check the hash before the constraints", { hashFirst := true }),
  ("save_fresh: store a batch without checking it is fresh", { checkFresh := false }),
  ("run_closed: store a batch that names a predecessor not stored", { checkClosed := false })
]


/-! ## Mutants of the fact read

One fact read handler (`Replicator.readFacts`, `FactRead.lean`),
parameterized over the distribution check, which reuses the content read's
`Distribution` family, and over the structural check on the projected
labels. With no field changed, `readFactsWith` is `Replicator.readFacts`,
which `check-content` and `lake exe vectors` confirm on every read. -/

/-- The labels whose facts a projection names as facts, ignoring fields and
hashes. -/
def factLabels : Projection → List Name
  | .fact l => [l]
  | .composite cs => cs.filterMap fun | .fact _ l => some l | _ => none

/-- What a mutant of `Specification.projectsOutputs` changes. -/
structure Outputs where
  /-- The specifications checked: every descendant, or fewer. -/
  descendants : Specification → List Specification := Specification.descendants
  /-- The labels a descendant's projection names. -/
  labels : Projection → List Name := Projection.labels
  /-- Whether a label is an input. -/
  isInput : Specification → Name → Bool := Specification.isInput
  /-- An input label needs a label that is not one, projected beside it. -/
  witness : Bool := true
  /-- That label must reach it (`Specification.reaches`). -/
  reach : Bool := true

def Outputs.check (o : Outputs) (s : Specification) : Bool :=
  (o.descendants s).all fun d => (o.labels d.projection).all fun l =>
    !o.isInput d l || !o.witness || (o.labels d.projection).any fun m => !o.isInput d m && (!o.reach || d.reaches m l)

structure FactMutant where
  /-- Whether the distribution rules let a reader run the proof. -/
  distributes : Prepared → Graph → User → Proof → Bool := fun k g u p => k.distributes u p g
  /-- What the decision computes once per history (`Distribution.prepare`). -/
  prepare : Prepared → Prepared := id
  /-- The structural check on the projected labels. -/
  outputs : Outputs := {}

/-- `Replicator.readFacts`, with the checks `m` makes. -/
def readFactsWith (m : FactMutant) (k : Prepared) (r : Replicator) (user : Option User) (p : Proof)
    (bound : Proof → Bool := Proof.bound) : ReadResponse :=
  match user with
  | none => .unauthenticated
  | some u =>
    if !bound p then .badRequest
    else if !(m.distributes k r.store u p && m.outputs.check p.spec) then .forbidden
    else .results (p.spec.readsOf r.store (p.spec.bindGivens p.givens))

/-- A fact read's answer, comparable: the status, and the results as sets at
every depth (`Result.key`). -/
def JinagaSpec.ReadResponse.key : ReadResponse → Nat × List String
  | .results rs => (200, ((rs.map Result.key).eraseDups.mergeSort (· ≤ ·)))
  | .badRequest => (400, [])
  | .unauthenticated => (401, [])
  | .forbidden => (403, [])

def factMutants : List (String × FactMutant) := [
  ("readFacts_feedless: admit a proof with no feeds",
    { distributes := ({ vacuous := true } : Distribution).distributes }),
  ("readFacts_authorized: admit a projected input when any projected label is not one",
    { outputs := { reach := false } }),
  ("readFacts_authorized: decide whether a label is an input by its name",
    { outputs := { isInput := fun d l => d.given.any (·.name == l) } }),
  ("readFacts_authorized: cover a feed by a rule feed that contains it",
    { distributes := (comparing { within := true }).distributes, prepare := (comparing { within := true }).prepare }),
  ("readFacts_authorized: return every projected fact", { outputs := { witness := false } }),
  ("readFacts_bound: ask one rule to cover every feed",
    { distributes := ({ oneRule := true } : Distribution).distributes }),
  ("readFacts_authorized: skip the user query", { distributes := ({ users := false } : Distribution).distributes }),
  ("readFacts_authorized: ignore fields and hashes", { outputs := { labels := factLabels } }),
  ("readFacts_authorized: check the top-level specification only", { outputs := { descendants := fun s => [s] } }),
  ("readFacts_authorized: try every type-matching assignment of the givens",
    { distributes := everyAssignment.distributes, prepare := everyAssignment.prepare }),
  ("readFacts_authorized: drop a zero-role path condition on a known unknown",
    { distributes := jinagaAliases.distributes, prepare := jinagaAliases.prepare }),
  ("readFacts_bound: merge two givens the matches equate, binding the first",
    { distributes := mergeGivens.distributes, prepare := mergeGivens.prepare })
]


/-! ## Mutants of the cache

One cached replicator, parameterized over how a save invalidates
(`ContentCache.lean`). With no field changed, `cachedStepWith` is
`Cached.step` and `candidatesWith` is `candidates`, which `check-content`
confirms on every request, with `bound` a memo of `Proof.bound`. Each mutant
is a way to invalidate too little. -/

/-- A batch's candidates (`candidates`, `Reorder.lean`), parameterized over the
inverses, whether a given arriving in the batch counts, and the graph each
fact's inverses read. -/
def candidatesWith (inv : Specification → List Specification) (arrival : Bool)
    (graph : Graph → List Fact → Fact → Graph) (s : Specification) (env : Env) (g : Graph) (B : List Fact) :
    List Row :=
  let inverses := (inv s).map reorderOrSelf
  B.flatMap fun f =>
    let new := graph g B f
    if arrival && s.given.any (env ·.name == some f.id) then s.read new env
    else inverses.flatMap (·.evaluate new (pinEnv s env f))

structure CacheMutant where
  /-- Which proofs a read accepts (RR-1); `none` is `Proof.bound`. -/
  bound : Option (Proof → Bool) := none
  inverses : Specification → List Specification := JinagaSpec.inverses
  /-- A given arriving in the batch makes every result a candidate. -/
  arrival : Bool := true
  /-- The graph a fact's inverses read: the store and the whole batch. -/
  graph : Graph → List Fact → Fact → Graph := fun g B _ => g ++ B
  /-- The user queries are checked, not only the reader's proof. -/
  rules : Bool := true
  /-- An entry the rules refused is invalidated too. -/
  refused : Bool := true
  /-- Any fact may invalidate, not only one of the content fact's type. -/
  anyType : Bool := true

def CacheMutant.mayChange (m : CacheMutant) (p : Proof) (g : Graph) (B : List Fact) (k : FactId) : Bool :=
  p.spec.descendants.any fun d =>
    (candidatesWith m.inverses m.arrival m.graph d (d.bindGivens p.givens) g B).any (·.contains (some k))

def CacheMutant.invalidates (m : CacheMutant) (k : Prepared) (g : Graph) (B : List Fact) (e : Entry) : Bool :=
  (m.refused || e.admitted) &&
    (m.anyType || B.any fun f => ((g ++ B).factOf e.key).any (·.type == f.type)) &&
    (m.mayChange e.proof g B e.key || m.rules && (k.userProofs e.proof).any (m.mayChange · g B e.user))

/-- `Cached.admits`, with `k` for `P`. -/
def cachedAdmits (k : Prepared) (c : Cached) (u : User) (key : FactId) (p : Proof) : Cached × Bool :=
  match c.cache.find? fun e => e.user == u && e.key == key && e.proof.beq p with
  | some e => (c, e.admitted)
  | none =>
    let a := k.distributes u p c.replicator.store && p.confirmsIncludes c.replicator.store key
    ({ c with cache := { user := u, proof := p, key, admitted := a } :: c.cache }, a)

/-- `Cached.read`, with `m.bound` for `Proof.bound`. -/
def cachedReadWith (m : CacheMutant) (k : Prepared) (c : Cached) (user : Option User) (key : FactId) (p : Proof) :
    Cached × Response :=
  match user with
  | none => (c, .unauthenticated)
  | some u =>
    if !(m.bound.getD Proof.bound) p then (c, .badRequest)
    else
      let (c, a) := cachedAdmits k c u key p
      (c, if !a then .forbidden
        else match c.replicator.objects.lookup key with
          | none => .notUploaded
          | some o => .ok o)

def cachedStepWith (m : CacheMutant) (k : Prepared) (c : Cached) : Request → Cached
  | .event (.save B) =>
    if c.replicator.store.accepts B then
      { replicator := c.replicator.step k.policy (.save B), cache := c.cache.filter (!m.invalidates k c.replicator.store B ·) }
    else c
  | .read u key p => (cachedReadWith m k c u key p).1
  | q => c.step k.policy q

def cacheMutants : List (String × CacheMutant) := [
  ("cached_read: invalidate only on a fact of the content fact's type", { anyType := false }),
  ("cached_read: ignore a given arriving in the batch", { arrival := false }),
  ("cached_read: read each fact of a batch alone", { graph := fun g _ f => g ++ [f] }),
  ("cached_read: never invalidate on a revocation", { inverses := inversesFor true }),
  ("cached_read: keep the entries the rules refused", { refused := false }),
  ("cached_read: invalidate on the reader's proof only, never the rules", { rules := false })
]


/-! ## Mutants of the hold

One holding read endpoint, parameterized over how it holds, wakes, answers and
times out (`ContentHold.lean`). Each held read keeps the object stored under
its key when it was held, which only the mutant that answers with it reads.
With no field changed, `holdStepWith` is `Holding.step`, which
`check-content` confirms on every request, with `bound` a memo of
`Proof.bound`. -/

/-- `Policy.holds`, with `bound` for `Proof.bound`. -/
def holdsWith (bound : Proof → Bool) (k : Prepared) (g : Graph) : Option User → Proof → Bool
  | some u, p => bound p && k.reactive u p g
  | none, _ => false

structure HoldMutant where
  /-- Which proofs a read accepts (RR-1); `none` is `Proof.bound`. -/
  bound : Option (Proof → Bool) := none
  /-- Whether a read is held, given which proofs a read accepts. -/
  holds : (Proof → Bool) → Prepared → Replicator → Option User → FactId → Proof → Bool :=
    fun b k r u _ p => holdsWith b k r.store u p
  /-- Which held reads an accepted save wakes. -/
  wakes : Prepared → Graph → List Fact → Held → Bool := Prepared.wakes
  /-- Answer a woken read with the object stored when it was held. -/
  atStart : Bool := false
  /-- The deadline's tick answers 409, and a hold for no ticks at once. -/
  expires : Bool := true

structure MHolding where
  replicator : Replicator
  held : List (Held × Option Bytes)
  now : Nat
  count : Nat

def MHolding.empty : MHolding := { replicator := .empty, held := [], now := 0, count := 0 }

/-- `Replicator.read`, with `m.bound` for `Proof.bound`. -/
def HoldMutant.read (m : HoldMutant) (k : Prepared) (r : Replicator) (user : Option User) (key : FactId) (p : Proof) :
    Response :=
  readWith { bound := m.bound } k.policy r user key p (k := k)

def HoldMutant.answer (m : HoldMutant) (k : Prepared) (r : Replicator) (x : Held) (start : Option Bytes) :
    Response :=
  match m.read k r x.user x.key x.proof, m.atStart, start with
  | .ok _, true, some o | .notUploaded, true, some o => .ok o
  | .ok _, true, none | .notUploaded, true, none => .notUploaded
  | resp, _, _ => resp

def holdStepWith (m : HoldMutant) (k : Prepared) (h : MHolding) (q : Request) : MHolding × List (Held × Response) :=
  let h' := { h with count := h.count + 1 }
  let holds := m.holds (m.bound.getD Proof.bound) k
  match q with
  | .event (.save B) =>
    let r := h.replicator.step k.policy (.save B)
    if h.replicator.store.accepts B then
      let (answered, held) := h.held.partition fun (x, _) =>
        m.wakes k h.replicator.store B x && !holds r x.user x.key x.proof
      ({ h' with replicator := r, held }, answered.map fun (x, start) => (x, m.answer k r x start))
    else ({ h' with replicator := r }, [])
  | .event e => ({ h' with replicator := h.replicator.step k.policy e }, [])
  | .read .. => (h', [])
  | .hold user key p ticks =>
    let x : Held := { id := h.count, user, key, proof := p, deadline := h.now + ticks }
    if !holds h.replicator user key p then (h', [(x, m.read k h.replicator user key p)])
    else if m.expires && ticks == 0 then (h', [(x, .undecided)])
    else ({ h' with held := h.held ++ [(x, h.replicator.objects.lookup key)] }, [])
  | .tick =>
    let (expired, held) := h.held.partition fun (x, _) => m.expires && x.deadline ≤ h.now + 1
    ({ h' with held, now := h.now + 1 }, expired.map fun (x, _) => (x, .undecided))

def holdMutants : List (String × HoldMutant) := [
  ("held_not_forbidden: answer 403 while Reactive", { holds := fun _ _ _ _ _ _ => false }),
  ("held_noninterference: decide the hold by reading objects",
    { holds := fun b k r u key p => holdsWith b k r.store u p && (r.objects.lookup key).isSome }),
  ("held_live: wake only on saves of the content fact's type",
    { wakes := fun _ g B x => B.any fun f => ((g ++ B).factOf x.key).any (·.type == f.type) }),
  ("held_live: look up the object when the hold starts", { atStart := true }),
  ("held_expires: never time out", { expires := false })
]
