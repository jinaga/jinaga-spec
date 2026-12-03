import JinagaSpec

/-!
# Mutants of the content store

One read handler, one write handler and one save step, parameterized over the
rule each mutant breaks. Shared by `check-content`, which checks that SEC-1 to
SEC-5, `read_badRequest`, `confirmsLeaf_eq_delivers`, `read_admitted`,
`Replicator.save_fresh`, `Replicator.run_closed` and the hold's theorems rule out each one, and `lake exe vectors`, which checks that the content vectors
catch each one.
-/
open JinagaSpec

/-- What a mutant changes. With no field changed, `readWith`, `writeWith` and
`stepWith` are `Replicator.read`, `Replicator.write` and `Replicator.step`, which `check-content` confirms on
every request. The specification's own handlers stay unparameterized. -/
structure Mutant where
  /-- Which proofs a read accepts (RR-1); `none` is `Proof.bound`. -/
  bound : Option (Proof → Bool) := none
  /-- How a read finds the object for a key. -/
  lookup : Policy → Replicator → FactId → Option Bytes := fun _ r k => r.objects.lookup k
  /-- Whether the distribution rules let a reader run the proof (RR-3). -/
  distributes : Policy → Graph → User → Proof → Bool := fun P g u p => P.distributes u p g
  /-- The replicator's check that the proof delivers the key (RR-4). -/
  confirm : Graph → FactId → Proof → Bool := fun g key p => p.confirmsLeaf g key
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
    (decided : Option Bool := none) : Response :=
  match user with
  | none => .unauthenticated
  | some u =>
    if !(m.bound.getD Proof.bound) p then .badRequest
    else if m.existenceFirst && (m.lookup P r key).isNone then .notUploaded
    else if !(decided.getD (m.distributes P r.store u p && m.confirm r.store key p)) then .forbidden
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

/-- What a mutant of the replicator's check, `Proof.confirmsLeaf`, changes.
With no field changed, `confirmsWith` is `Proof.confirmsLeaf`, which
`check-content` confirms on every read. -/
structure Check where
  /-- The feeds whose leaves are checked: every feed, or fewer. -/
  feeds : Proof → List Proof := Proof.feeds
  /-- The labels of a feed bound to the key: its leaf, or more. -/
  labels : Specification → List Name := fun f => f.leaf.projection.labels
  /-- The pinned match keeps its own conditions. -/
  keepConditions : Bool := true
  /-- Every given of the feed must be held. -/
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
  (c.feeds p).any fun f =>
    let env := f.spec.bindGivens f.givens
    (!c.held || f.spec.given.all (g.has env)) && (c.labels f.spec).any (c.bindsResult f.spec g env key)

/-- Mutants of the replicator's check that a feed delivers the key as its leaf. -/
def checkMutants : List (String × Check) := [
  ("read_admitted: feeds of the top-level specification only, ignoring child specifications",
    { feeds := fun p => (buildFeeds (withDistinctLabels { p.spec with projection := .composite [] })).map p.feedProof }),
  ("SEC-1: confirm the key at an earlier unknown of a feed", { labels := fun f => f.matchList.map (·.unknown.name) }),
  ("SEC-1: drop the pinned match's own conditions", { keepConditions := false }),
  ("confirmsLeaf_eq_delivers: skip the check that the givens are held", { held := false })
]

/-- jinaga/jinaga-server#311's `projectedGivenFeeds`: for each given some
descendant projects, a feed of that given alone, with no matches. -/
def projectedGivenFeeds (p : Proof) : List Proof :=
  (p.spec.given.filter fun l => p.spec.descendants.any (·.projection.labels.contains l.name)).map fun l =>
    p.feedProof { given := [l], matchList := [], projection := .composite [] }

def mutants : List (String × Mutant) := [
  ("SEC-1: no yields check", { confirm := fun _ _ _ => true }),
  ("SEC-1: confirm the key at any projected label", { confirm := fun g key p => p.confirms g key }),
  -- jinaga/jinaga-server#280: with no feeds, distribution is vacuous, and the
  -- key is confirmed at any projected label. With leaf-only confirmation the
  -- vacuous half alone is unobservable: no leaf delivers anything.
  ("SEC-1: distribute a proof with no feeds, and confirm at any projected label",
    { distributes := fun P g u p => p.feeds.isEmpty || P.distributes u p g,
      confirm := fun g key p => if p.feeds.isEmpty then p.confirms g key else p.confirmsLeaf g key }),
  ("SEC-1: synthesize a feed for each projected given, and let it confirm the given",
    { distributes := fun P g u p => let fs := p.feeds ++ projectedGivenFeeds p
        !fs.isEmpty && fs.all (P.covers u · g),
      confirm := fun g key p => p.confirmsLeaf g key || (projectedGivenFeeds p).any fun f =>
        f.givens == [key] && f.spec.given.all (g.has (f.spec.bindGivens f.givens)) }),
  ("SEC-1: ask the rules about the first feed only",
    { distributes := fun P g u p => match p.feeds with | f :: _ => P.covers u f g | [] => false })] ++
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
  /-- The rule proofs are checked, not only the reader's. -/
  rules : Bool := true
  /-- An entry the rules refused is invalidated too. -/
  refused : Bool := true
  /-- Any fact may invalidate, not only one of the content fact's type. -/
  anyType : Bool := true

def CacheMutant.mayChange (m : CacheMutant) (p : Proof) (g : Graph) (B : List Fact) (k : FactId) : Bool :=
  p.spec.descendants.any fun d =>
    (candidatesWith m.inverses m.arrival m.graph d (d.bindGivens p.givens) g B).any (·.contains (some k))

def CacheMutant.invalidates (m : CacheMutant) (P : Policy) (g : Graph) (B : List Fact) (e : Entry) : Bool :=
  (m.refused || e.admitted) &&
    (m.anyType || B.any fun f => ((g ++ B).factOf e.key).any (·.type == f.type)) &&
    (e.proof.feeds.any (m.mayChange ·.leaf g B e.key) ||
      m.rules && e.proof.feeds.any fun f => (P.distribution f.spec f.givens).any (m.mayChange · g B e.user))

/-- `Cached.read`, with `m.bound` for `Proof.bound`. -/
def cachedReadWith (m : CacheMutant) (P : Policy) (c : Cached) (user : Option User) (key : FactId) (p : Proof) :
    Cached × Response :=
  match user with
  | none => (c, .unauthenticated)
  | some u =>
    if !(m.bound.getD Proof.bound) p then (c, .badRequest)
    else
      let (c, a) := c.admits P u key p
      (c, if !a then .forbidden
        else match c.replicator.objects.lookup key with
          | none => .notUploaded
          | some o => .ok o)

def cachedStepWith (m : CacheMutant) (P : Policy) (c : Cached) : Request → Cached
  | .event (.save B) =>
    if c.replicator.store.accepts B then
      { replicator := c.replicator.step P (.save B), cache := c.cache.filter (!m.invalidates P c.replicator.store B ·) }
    else c
  | .read u key p => (cachedReadWith m P c u key p).1
  | q => c.step P q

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
def holdsWith (bound : Proof → Bool) (P : Policy) (g : Graph) : Option User → Proof → Bool
  | some u, p => bound p && P.reactive u p g
  | none, _ => false

structure HoldMutant where
  /-- Which proofs a read accepts (RR-1); `none` is `Proof.bound`. -/
  bound : Option (Proof → Bool) := none
  /-- Whether a read is held, given which proofs a read accepts. -/
  holds : (Proof → Bool) → Policy → Replicator → Option User → FactId → Proof → Bool :=
    fun b P r u _ p => holdsWith b P r.store u p
  /-- Which held reads an accepted save wakes. -/
  wakes : Policy → Graph → List Fact → Held → Bool := Policy.wakes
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
def HoldMutant.read (m : HoldMutant) (P : Policy) (r : Replicator) (user : Option User) (key : FactId) (p : Proof) :
    Response :=
  readWith { bound := m.bound } P r user key p

def HoldMutant.answer (m : HoldMutant) (P : Policy) (r : Replicator) (x : Held) (start : Option Bytes) :
    Response :=
  match m.read P r x.user x.key x.proof, m.atStart, start with
  | .ok _, true, some o | .notUploaded, true, some o => .ok o
  | .ok _, true, none | .notUploaded, true, none => .notUploaded
  | resp, _, _ => resp

def holdStepWith (m : HoldMutant) (P : Policy) (h : MHolding) (q : Request) : MHolding × List (Held × Response) :=
  let h' := { h with count := h.count + 1 }
  let holds := m.holds (m.bound.getD Proof.bound) P
  match q with
  | .event (.save B) =>
    let r := h.replicator.step P (.save B)
    if h.replicator.store.accepts B then
      let (answered, held) := h.held.partition fun (x, _) =>
        m.wakes P h.replicator.store B x && !holds r x.user x.key x.proof
      ({ h' with replicator := r, held }, answered.map fun (x, start) => (x, m.answer P r x start))
    else ({ h' with replicator := r }, [])
  | .event e => ({ h' with replicator := h.replicator.step P e }, [])
  | .read .. => (h', [])
  | .hold user key p ticks =>
    let x : Held := { id := h.count, user, key, proof := p, deadline := h.now + ticks }
    if !holds h.replicator user key p then (h', [(x, m.read P h.replicator user key p)])
    else if m.expires && ticks == 0 then (h', [(x, .undecided)])
    else ({ h' with held := h.held ++ [(x, h.replicator.objects.lookup key)] }, [])
  | .tick =>
    let (expired, held) := h.held.partition fun (x, _) => m.expires && x.deadline ≤ h.now + 1
    ({ h' with held, now := h.now + 1 }, expired.map fun (x, _) => (x, .undecided))

def holdMutants : List (String × HoldMutant) := [
  ("held_not_forbidden: answer 403 while Reactive", { holds := fun _ _ _ _ _ _ => false }),
  ("held_noninterference: decide the hold by reading objects",
    { holds := fun b P r u k p => holdsWith b P r.store u p && (r.objects.lookup k).isSome }),
  ("held_live: wake only on saves of the content fact's type",
    { wakes := fun _ g B x => B.any fun f => ((g ++ B).factOf x.key).any (·.type == f.type) }),
  ("held_live: look up the object when the hold starts", { atStart := true }),
  ("held_expires: never time out", { expires := false })
]
