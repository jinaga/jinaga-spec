import CheckGen
import Lean.Data.Json
import ContentMutants

/-!
# Randomized check of the content store

`lake exe check-content [seed]` tests SEC-1 to SEC-5, `read_admitted`, `write_tooLarge` and
`confirms_eq_yields` (`Proofs/Content.lean`), and `Replicator.save_fresh`,
`Replicator.run_closed` and `cached_read` (`Proofs/ContentCache.lean`), as the theorems state them, on random histories
of saves, uploads and reads: a random well-formed specification, a graph for
it, and memberships in its givens' facts, some removed and some removals
restored, saved in batches, with uploads by random users to random keys and
reads with a few random proofs among them; then reads by every user of every
key with random proofs. Half the histories end with a read held while its
key is uploaded and then admitted, and half with a read refused until two
givens no match uses arrive in one batch: cases the random histories reach
only once or twice in 2000, for the mutants they catch. The distribution rule
is membership (`ContentCases.membersOf`). The policy makes collisions common: a content hash
is one of three values, so many content facts share one, and different bytes
share a hash.

Each history runs again with half its reads made holds (RR-6) and ticks
among its requests, against the holding endpoint (`ContentHold.lean`), and
checks `held_authorized`, `held_not_forbidden`, `held_live`, `held_expires`,
`held_noninterference` and `wake_on_invalidates` (`Proofs/ContentHold.lean`)
on every request.

The theorems are proved, so the real handlers fail none of them. What the check
measures is that each statement rules out the mutant it is meant to: each
mutant breaks one rule of `read` or `write`, of the cache's invalidation, or
of the hold, and must be caught on some histories, by the statement named in its label.
-/
open JinagaSpec

-- To memoize `Proof.bound` per specification (`boundWith`).
deriving instance BEq for Condition, Match
deriving instance BEq for Projection, Component
deriving instance BEq for Specification

instance : Inhabited Replicator := ⟨.empty⟩
instance : Inhabited Role := ⟨{ name := "", predecessorType := "" }⟩
instance : Inhabited Proof := ⟨{ spec := { given := [], matchList := [], projection := .fact "" }, givens := [] }⟩

/-! ## The statements, as the theorems state them -/

/-- A policy in which collisions are common. The distribution rule is
membership: of the first given itself, or of the fact `via` reaches from it. -/
def policyVia (via : Option Role) : Policy where
  hash b := toString (b.length % 3)
  contentHash f := if f.id % 4 == 3 then none else some (toString (f.id % 3))
  fits _ b := b.length ≤ 4
  mayCreate u g f := (u * 7 + f.id * 3 + g.length) % 3 != 0
  -- One feed, which the current members of the first given's group may read.
  distribution s gs := match s.given.head? with
    | some l =>
      let rule := membersOf ("g", l.type) ((via.map (·.predecessorType)).getD l.type) via.toList
      [[{ spec := rule, givens := gs.take 1 }]]
    | none => [[]]

/-- `Proof.bound`, with the checks on the specification taken from `memo`
where it has them. Every proof of a history has one of the history's two
specifications, and `isConnectedDeep` dominates the check's cost, so `main`
computes them once per specification, and confirms this is `Proof.bound` on
every read. -/
def boundWith (memo : List (Specification × Bool)) (p : Proof) : Bool :=
  p.givens.length == p.spec.given.length && match memo.find? (·.1 == p.spec) with
    | some (_, b) => b
    | none => p.bound

/-- Which statements a history and its reads break, by name. -/
def violations (m : Mutant) (P : Policy) (evs : List Event) (reads : List (Option User × FactId × Proof))
    (bound : Proof → Bool := Proof.bound) : List String := Id.run do
  -- `bound` is `Proof.bound`, or a memo of it (`boundWith`).
  let m := { m with bound := m.bound <|> some bound }
  let states := (List.range (evs.length + 1)).map fun i => (evs.take i).foldl (stepWith m P) .empty
  let r := states.getLast!
  let mut out := []
  -- SEC-3: every stored object was uploaded, those bytes, by an authorized writer.
  for (k, o) in r.objects do
    let witnessed := (evs.zip states).any fun (e, s) => match e with
      | .write (some u) k' o' => k' == k && o' == o && match s.store.factOf k with
        | some f => P.mayCreate u s.store f && P.contentHash f == some (P.hash o)
        | none => false
      | _ => false
    unless witnessed do out := "SEC-3" :: out
  -- SEC-5, for uploads: to a writer the rules refuse, the same answer with no objects.
  for (e, s) in evs.zip states do
    if let .write (some u) k o := e then
      let refused := match s.store.factOf k with | some f => !P.mayCreate u s.store f | none => true
      if refused && (writeWith m P s (some u) k o).2 != (writeWith m P { s with objects := [] } (some u) k o).2 then
        out := "SEC-5" :: out
  -- write_tooLarge: an authorized upload to a content-bearing fact that breaks
  -- the constraints is refused with 413, whatever its hash.
  for (e, s) in evs.zip states do
    if let .write (some u) k o := e then
      if let some f := s.store.factOf k then
        let (s', resp) := writeWith m P s (some u) k o
        if P.mayCreate u s.store f && (P.contentHash f).isSome && !P.fits f o &&
            (resp != .tooLarge || s'.objects != s.objects) then
          out := "write_tooLarge" :: out
  for ((e, s), s') in (evs.zip states).zip states.tail do
    if let .save B := e then
      -- save_fresh: a save stores the whole batch, and only if it is fresh, or nothing.
      unless s'.store.length == s.store.length || (s'.store.length == s.store.length + B.length && isFresh s.store B) do
        out := "save_fresh" :: out
      -- run_closed: the store holds every predecessor of each fact it holds.
      unless isClosed [] s'.store do out := "run_closed" :: out
  for (user, key, p) in reads do
    let resp := readWith m P r user key p
    if let .ok o := resp then
      -- SEC-1
      unless (match user with | some u => P.distributes u p.spec p.givens r.store && p.yields r.store key | none => false) do
        out := "SEC-1" :: out
      -- SEC-2
      unless (match r.store.factOf key with | some f => P.contentHash f == some (P.hash o) | none => false) do
        out := "SEC-2" :: out
    -- SEC-4: the same store, and only the object under this key.
    unless resp == readWith m P { r with objects := r.objects.filter (·.1 == key) } user key p do
      out := "SEC-4" :: out
    -- SEC-5: to a user the rules do not admit, the same answer with no objects.
    let admitted := match user with | some u => P.admits r.store u key p | none => false
    unless admitted || resp == readWith m P { r with objects := [] } user key p do
      out := "SEC-5" :: out
    -- RR-1: an authenticated read is refused with 400 exactly when the proof is not bound.
    if user.isSome && (resp == .badRequest) != !bound p then
      out := "RR-1" :: out
    -- confirms_eq_yields: for a bound proof, the handler's check that the proof
    -- yields the key is `Proof.yields`, seen with distribution rules that admit everyone.
    if let some u := user then
      let all := { P with distribution := fun _ _ => [] }
      if bound p && m.admits all r.store u key p != p.yields r.store key then
        out := "confirms_eq_yields" :: out
    -- read_admitted: an admitted reader with a bound proof is served, or told nothing is stored.
    if admitted && bound p then
      unless resp == (match r.objects.lookup key with | none => .notUploaded | some o => .ok o) do
        out := "read_admitted" :: out
  return out.eraseDups

/-- A proof yields `key` as `Specification.readsOf` lists nested results:
some result, at any depth of child specifications, names it. `yields_iff`
proves `Proof.yields` is the nested reading; this checks `readsOf`, whose
results are read (`reads_of_mem_readsOf`), agrees. -/
partial def resultNames (key : FactId) : Result → Bool
  | .mk row children => row.contains (some key) || children.any (·.any (resultNames key))

def yieldsByReads (p : Proof) (g : Graph) (key : FactId) : Bool :=
  (p.spec.readsOf g (p.spec.bindGivens p.givens)).any (resultNames key)

/-! ## Random histories -/

def genBytes : Gen Bytes := do
  let n ← below 6
  return String.ofList (← repeatGen n (pick ['a', 'b']))

/-- The users, whose facts every history saves first. -/
def users : List User := [100, 101, 102, 103]

def genUser : Gen (Option User) := do
  if ← chance 1 6 then return none else return some (← pick users)

def genGivens (s : Specification) (g : Graph) (key : FactId) : Gen (List FactId) := do
  let mut ids := []
  for l in s.given do
    let candidates := (g.filter (·.type == l.type)).map (·.id)
    ids := ids ++ [← if candidates.isEmpty then pure 0 else pick candidates]
  if ← chance 1 10 then return ids.drop 1
  -- Sometimes a given is the key read, whatever its type, so the store may
  -- not hold it as a given.
  if ← chance 1 8 then
    return ids.set (← below ids.length) key
  return ids

/-- An upload to a random key. Half its bytes match the key's content hash in
`policyVia`, so that most writers who may create the fact get it stored. -/
def genUpload : Gen Event := do
  let key ← below 8
  let matching := String.ofList (← repeatGen (key % 3 + 3 * (← below 2)) (pick ['a', 'b']))
  let bytes ← if ← chance 1 2 then genBytes else pure matching
  return .write (← genUser) key bytes

/-- Memberships of random users in random facts of type `t`, some removed, and
some of the removals restored. -/
def genMemberships (g : Graph) (t : Name) : Gen (List Fact) := do
  let groups := (g.filter (·.type == t)).map (·.id)
  if groups.isEmpty then return []
  let mut ms := []
  for i in [0:4] do
    ms := ms ++ [{ id := 200 + i, type := "Member", predecessors := [("group", ← pick groups), ("user", ← pick users)] }]
  let mut rs := []
  for m in ms do
    if ← chance 1 2 then rs := rs ++ [{ id := m.id + 100, type := "Removal", predecessors := [("member", m.id)] }]
  let mut ss := []
  for r in rs do
    if ← chance 1 2 then ss := ss ++ [{ id := r.id + 100, type := "Restore", predecessors := [("removal", r.id)] }]
  return ms ++ rs ++ ss

/-- The graph's facts and the memberships, interleaved at random, each in its
own order, and a membership only once its predecessors are placed. Half the
time a membership is placed as soon as it can be, so that the graph's later
facts arrive for readers already admitted. -/
def genOrder (graph extra : List Fact) : Gen (List Fact) := do
  let eager ← chance 1 2
  let mut a := graph
  let mut b := extra
  let mut out : List Fact := []
  for _ in [0:graph.length + extra.length] do
    let ready := match b with
      | f :: _ => f.predecessors.all fun p => users.contains p.2 || out.any (·.id == p.2)
      | [] => false
    match a, b with
    | x :: a', f :: b' =>
      if ready && (eager || (← chance 1 2)) then out := out ++ [f]; b := b'
      else out := out ++ [x]; a := a'
    | x :: a', [] => out := out ++ [x]; a := a'
    | [], f :: b' => out := out ++ [f]; b := b'
    | [], [] => pure ()
  return out

/-- A history: the users' facts, then `facts` saved in batches of one to four,
with uploads and reads with proofs from `pool` among them. One batch in ten
also repeats a fact already saved, so is not fresh, and is not stored; one in
ten is preceded by a later fact saved alone before a predecessor it names, so
not closed, and not stored. Some
uploads are for a key that is not saved yet; many repeat a key. -/
def genHistory (facts : List Fact) (pool : List (Option User × FactId × Proof)) : Gen (List Request) := do
  let mut hs : List Request := [.event (.save (users.map fun u => { id := u, type := "Jinaga.User", predecessors := [] }))]
  let mut rest := facts
  let mut saved : List Fact := []
  while !rest.isEmpty do
    for _ in [0:(← below 3)] do
      hs := hs ++ [.event (← genUpload)]
    let n := (← below 4) + 1
    let mut B := rest.take n
    saved := saved ++ B
    rest := rest.drop n
    if !saved.isEmpty && (← chance 1 10) then B := B ++ [← pick saved]
    -- One batch in ten is preceded by a later fact alone, before a
    -- predecessor it names: not closed, so not stored.
    let early := rest.filter fun f => f.predecessors.any fun p => !users.contains p.2 && !saved.any (·.id == p.2)
    if !early.isEmpty && (← chance 1 10) then hs := hs ++ [.event (.save [← pick early])]
    hs := hs ++ [.event (.save B)]
    for _ in [0:(← below 3) + 1] do
      let (u, k, p) ← pick pool
      hs := hs ++ [.read u k p]
  for _ in [0:(← below 4)] do
    hs := hs ++ [.event (← genUpload)]
  return hs

/-- The answers `Replicator.read` gives to the reads of a history, in order,
each on the state the events before it produce. -/
def readAnswers (P : Policy) (hs : List Request) : List Response := Id.run do
  let mut r := Replicator.empty
  let mut out := []
  for q in hs do
    match q with
    | .read u k p => out := r.read P u k p :: out
    | .event e => r := r.step P e
    | _ => pure ()
  return out.reverse

/-- `cached_read`: every read in the history, answered by the cached
replicator `m` makes, is answered as `Replicator.read` answers it on the state
the same events produce: `expected`, from `readAnswers`. -/
def cacheViolations (m : CacheMutant) (P : Policy) (hs : List Request) (expected : List Response)
    (bound : Proof → Bool := Proof.bound) : List String := Id.run do
  -- `bound` is `Proof.bound`, or a memo of it (`boundWith`).
  let m := { m with bound := m.bound <|> some bound }
  let mut c := Cached.empty
  let mut expected := expected
  for q in hs do
    if let .read u k p := q then
      let (c', resp) := cachedReadWith m P c u k p
      if some resp != expected.head? then return ["cached_read"]
      c := c'
      expected := expected.tail
    else c := cachedStepWith m P c q
  return []

/-- The cache mutant family with no field changed but `bound` is `Cached.step`:
the same answers, and the same entries after every request. -/
def cacheFamilyAgrees (P : Policy) (hs : List Request) (bound : Proof → Bool) : Bool := Id.run do
  let m : CacheMutant := { bound := some bound }
  let mut c := Cached.empty
  let mut c' := Cached.empty
  for q in hs do
    if let .read u k p := q then
      let (d, a) := c.read P u k p
      let (d', a') := cachedReadWith m P c' u k p
      unless a == a' do return false
      c := d; c' := d'
    else
      c := c.step P q
      c' := cachedStepWith m P c' q
    let key (e : Entry) := (e.user, e.key, e.admitted)
    unless c.cache.map key == c'.cache.map key && c.replicator.store.map (·.id) == c'.replicator.store.map (·.id) do return false
  return true

/-! ## The hold -/

/-- `hs`, with each read, half the time, a hold for zero to five ticks, and a
tick after one request in four. Drawn from its own generator, so that the
histories above, and their counts, are those without holds. -/
def genHolds (hs : List Request) : Gen (List Request) := do
  let mut out := []
  for q in hs do
    let q ← match q with
      | .read u k p => do if ← chance 1 2 then pure (Request.hold u k p (← below 6)) else pure q
      | q => pure q
    out := out ++ [q]
    if ← chance 1 4 then out := out ++ [.tick]
  return out

def answerKeys (a : List (Held × Response)) : List (Nat × Response) := a.map fun (x, r) => (x.id, r)

/-- Which of the hold's theorems a history breaks, run on the holding endpoint
`m` makes, each checked as stated on every request. -/
def holdViolations (m : HoldMutant) (P : Policy) (hs : List Request) (bound : Proof → Bool := Proof.bound) :
    List String := Id.run do
  -- `bound` is `Proof.bound`, or a memo of it (`boundWith`).
  let m := { m with bound := m.bound <|> some bound }
  let mut s := MHolding.empty
  let mut out := []
  for q in hs do
    let (s', answers) := holdStepWith m P s q
    let store := s'.replicator.store
    let answered (x : Held) (r : Response) := answers.any (fun (y, r') => y.id == x.id && r' == r) &&
      !s'.held.any (·.1.id == x.id)
    for (x, resp) in answers do
      -- held_authorized: an object only to a reader admitted now, the one stored now.
      if let .ok o := resp then
        unless (x.user.any fun u => P.admits store u x.key x.proof && s'.replicator.objects.lookup x.key == some o) do
          out := "held_authorized" :: out
      -- held_not_forbidden: never 403 while Reactive.
      if resp == .forbidden && x.user.any (P.reactive · x.proof.spec x.proof.givens store) then
        out := "held_not_forbidden" :: out
    if let .event (.save B) := q then
      if s.replicator.store.accepts B then
        -- held_live: a held read the save admits is answered now, with the object stored now.
        for (x, _) in s.held do
          if x.user.any (P.admits store · x.key x.proof) then
            unless answered x (match s.replicator.objects.lookup x.key with | none => .notUploaded | some o => .ok o) do
              out := "held_live" :: out
        -- wake_on_invalidates: the same as waking every held read.
        let (all, allAnswers) := holdStepWith { m with wakes := fun _ _ _ _ => true } P s q
        unless all.held.map (·.1.id) == s'.held.map (·.1.id) && answerKeys allAnswers == answerKeys answers do
          out := "wake_on_invalidates" :: out
    -- held_expires: the deadline's tick answers 409.
    if let .tick := q then
      for (x, _) in s.held do
        if x.deadline ≤ s.now + 1 && !answered x .undecided then out := "held_expires" :: out
    -- held_expires: a hold for no ticks is never held.
    if let .hold _ _ _ 0 := q then
      unless s'.held.length == s.held.length do out := "held_expires" :: out
    -- held_noninterference: the same request, with no objects stored, holds and
    -- answers the same reads, the same way but for the object.
    let (n', nAnswers) := holdStepWith m P { s with replicator := { s.replicator with objects := [] } } q
    let blind (a : List (Held × Response)) := a.map fun (x, r) => (x.id, r.outcome)
    unless n'.held.map (·.1.id) == s'.held.map (·.1.id) && blind nAnswers == blind answers do
      out := "held_noninterference" :: out
    s := s'
  return out.eraseDups

/-- The hold mutant family with no field changed but `bound` is `Holding.step`:
the same held reads and answers after every request. Counts the reads held. -/
def holdFamilyAgrees (P : Policy) (hs : List Request) (bound : Proof → Bool) : Option Nat := Id.run do
  let mut h := Holding.empty
  let mut s := MHolding.empty
  let mut held := 0
  for q in hs do
    let (h', a) := h.step P q
    let (s', b) := holdStepWith { bound := some bound } P s q
    unless answerKeys a == answerKeys b && h'.held.map (·.id) == s'.held.map (·.1.id) &&
        h'.replicator.objects == s'.replicator.objects do return none
    if h'.held.length > h.held.length then held := held + 1
    h := h'; s := s'
  return some held

/-- What the histories a process evaluates show: the counts `main` reports,
summed over processes (`Tally.add`), so the report does not depend on how
many processes share the histories. -/
structure Tally where
  requests : Nat := 0
  notFresh : Nat := 0
  notClosed : Nat := 0
  stored : Nat := 0
  reads : Nat := 0
  served : Nat := 0
  real : Nat := 0
  disagree : Nat := 0
  -- `confirms_eq_yields`: on bound proofs, the check is `Proof.yields`.
  confirmDisagree : Nat := 0
  -- How often `reorderChecked` refuses a pinned specification, so the check
  -- reads it in written order.
  pinned : Nat := 0
  fallback : Nat := 0
  holds : Nat := 0
  held : Nat := 0
  /-- The first history, by number, whose real handlers break a statement. -/
  first : Option (Nat × String) := none
  caught : List (Nat × List String) := mutants.map fun _ => (0, [])
  cacheCaught : List Nat := cacheMutants.map fun _ => 0
  holdCaught : List (Nat × List String) := holdMutants.map fun _ => (0, [])
  deriving Lean.ToJson, Lean.FromJson

def Tally.add (a b : Tally) : Tally :=
  let both (x y : List (Nat × List String)) := (x.zip y).map fun ((n, l), (m, k)) => (n + m, (l ++ k).eraseDups)
  { requests := a.requests + b.requests, notFresh := a.notFresh + b.notFresh,
    notClosed := a.notClosed + b.notClosed, stored := a.stored + b.stored, reads := a.reads + b.reads,
    served := a.served + b.served, real := a.real + b.real, disagree := a.disagree + b.disagree,
    confirmDisagree := a.confirmDisagree + b.confirmDisagree, pinned := a.pinned + b.pinned,
    fallback := a.fallback + b.fallback, holds := a.holds + b.holds, held := a.held + b.held,
    first := match a.first, b.first with
      | some (i, f), some (j, e) => if j < i then some (j, e) else some (i, f)
      | x, none => x
      | none, y => y,
    caught := both a.caught b.caught,
    cacheCaught := (a.cacheCaught.zip b.cacheCaught).map fun (n, m) => n + m,
    holdCaught := both a.holdCaught b.holdCaught }

def histories : Nat := 2000

/-- Generate every history of the seed, and evaluate those whose number is
`shard` modulo `shards`. Every process generates every history, so each sees
the same ones; generating is a small part of the time. -/
def runShard (seed shard shards : Nat) : IO Tally := do
  let mut gen : StdGen × Nat := (mkStdGen seed, 0)
  let mut holdGen : StdGen × Nat := (mkStdGen (seed + 7919), 0)
  let mut t : Tally := {}
  for i in [0:histories] do
    let ((g, hs, rs, policy), gen') := (do
      -- One history in three has child specifications.
      let children ← chance 1 3
      let s ← if children then genChildSpec else genSpec
      let g ← if children then genFeedGraph s 6 else genAcyclicGraph s 6
      -- The rule's group: the first given, or half the time a predecessor of it.
      let givenType := (s.given.head?.map (·.type)).getD ""
      let roles := (g.filter (·.type == givenType)).flatMap fun f => f.predecessors.filterMap fun (r, id) =>
        (g.factOf id).map fun t => ({ name := r, predecessorType := t.type } : Role)
      let via ← if !roles.isEmpty && (← chance 1 2) then some <$> pick roles else pure none
      let groupOf (f : Fact) : List FactId := match via with
        | none => [f.id]
        | some r => f.predecessors.filterMap fun (n, id) => if n == r.name then some id else none
      let extra ← genMemberships g ((via.map (·.predecessorType)).getD givenType)
      let memberUsers := extra.filterMap fun m => if m.type == "Member" then m.predecessors.lookup "user" else none
      let memberGroups := extra.filterMap fun m => if m.type == "Member" then m.predecessors.lookup "group" else none
      -- A few proofs, read again and again through the history: often by a
      -- member, of a group with members, for a key the proof yields.
      let mut pool := []
      for _ in [0:4] do
        let key ← below 8
        let mut givens ← genGivens s g key
        let admitted := (g.filter fun f => f.type == givenType && (groupOf f).any memberGroups.contains).map (·.id)
        if !givens.isEmpty && !admitted.isEmpty && (← chance 2 3) then givens := givens.set 0 (← pick admitted)
        let p : Proof := { spec := s, givens }
        let yielded := (p.spec.descendants.flatMap fun d => (d.read g (d.bindGivens givens)).flatten).filterMap id
        let key ← if !yielded.isEmpty && (← chance 2 3) then pick yielded else pure key
        let user ← if !memberUsers.isEmpty && (← chance 2 3) then some <$> pick memberUsers else genUser
        pool := (user, key, p) :: pool
      let hs ← genHistory (← genOrder g extra) pool
      let P := policyVia via
      let store := users.map (fun u => { id := u, type := "Jinaga.User", predecessors := [] }) ++ g ++ extra
      let mut hs := hs
      -- Half the time the history ends with a read held by a reader who is
      -- not yet a member, an upload of its key while it is held, and the
      -- membership that admits it: the object a woken read is answered with
      -- is one stored while it was held (`held_live`).
      let reader : User := 104
      let joins (grp : FactId) : List Fact := [{ id := reader, type := "Jinaga.User", predecessors := [] },
        { id := 600, type := "Member", predecessors := [("group", grp), ("user", reader)] }]
      let held := pool.filterMap fun (_, key, p) =>
        ((p.givens.head?.bind g.factOf).bind fun f => (groupOf f).head?).bind fun grp =>
          if key % 4 != 3 && P.admits (store ++ joins grp) reader key p then some (key, p, grp) else none
      if !held.isEmpty && (← chance 1 2) then
        let (key, p, grp) ← pick held
        hs := hs ++ [.hold (some reader) key p 5] ++
          users.map (fun u => .event (.write (some u) key (String.ofList (List.replicate (key % 3) 'a')))) ++
          [.event (.save (joins grp))]
      -- Half the time it ends with a read refused only because two givens no
      -- match uses are not yet held, both arriving in one batch, and the read
      -- again: only a given's arrival, with the whole batch read, changes the
      -- decision (`cached_read`).
      let admitted := pool.filter fun (u, key, p) => u.any (P.admits store · key p)
      if !admitted.isEmpty && (← chance 1 2) then
        let (u, key, p) ← pick admitted
        let lateGivens : List Label := [{ name := "late1", type := "Late" }, { name := "late2", type := "Late" }]
        let late : Proof := { spec := { p.spec with given := p.spec.given ++ lateGivens }, givens := p.givens ++ [700, 701] }
        hs := hs ++ [.read u key late,
          .event (.save [{ id := 700, type := "Late", predecessors := [] }, { id := 701, type := "Late", predecessors := [] }]),
          .read u key late]
      let mut rs := []
      for key in List.range 8 do
        for user in none :: users.map some do
          rs := (user, key, { spec := s, givens := ← genGivens s g key : Proof }) :: rs
      -- Some proofs have an ill-formed child specification: one that declares
      -- its parent's unknowns again.
      if !s.matchList.isEmpty then
        let bad := { s with projection := .composite [.specification "again" s.matchList s.projection] }
        rs := (some 0, 0, { spec := bad, givens := ← genGivens bad g 0 : Proof }) :: rs
      return (g, hs, rs, policyVia via) : Gen (Graph × List Request × List (Option User × FactId × Proof) × Policy)).run gen
    gen := gen'
    let (hhs, holdGen') := (genHolds hs).run holdGen
    holdGen := holdGen'
    if i % shards != shard then continue
    let evs := hs.filterMap Request.event?
    -- `Proof.bound`, once per specification: every mutant asks it on every read.
    let asked := rs.map (·.2.2) ++ hs.filterMap fun | .read _ _ p | .hold _ _ p _ => some p | _ => none
    let specs := (asked.map (·.spec)).foldl (fun ss s => if ss.contains s then ss else ss ++ [s]) []
    let memo := specs.map fun s => (s, isWellFormedDeep s && isConnectedDeep s)
    let bound := boundWith memo
    t := { t with requests := t.requests + hs.length }
    let mut before := Replicator.empty
    for e in evs do
      if let .save B := e then
        if !isFresh before.store B then t := { t with notFresh := t.notFresh + 1 }
        if !isClosed before.store B then t := { t with notClosed := t.notClosed + 1 }
      before := before.step policy e
    unless cacheFamilyAgrees policy hs bound do
      throw <| IO.userError "the cache mutant family differs from Cached.step"
    let expected := readAnswers policy hs
    let fail (f : String) := { t with real := t.real + 1, first := t.first <|> some (i, f) }
    unless (cacheViolations {} policy hs expected bound).isEmpty do
      t := fail s!"cached_read: {hs.length} requests"
    t := { t with cacheCaught := (t.cacheCaught.zip cacheMutants).map fun (n, (_, m)) =>
      if (cacheViolations m policy hs expected bound).isEmpty then n else n + 1 }
    t := { t with holds := t.holds + (hhs.filter fun | .hold .. => true | _ => false).length }
    match holdFamilyAgrees policy hhs bound with
    | none => throw <| IO.userError "the hold mutant family differs from Holding.step"
    | some n => t := { t with held := t.held + n }
    let hv := holdViolations {} policy hhs bound
    unless hv.isEmpty do
      t := fail s!"{hv}: {hhs.length} requests with holds"
    t := { t with holdCaught := (t.holdCaught.zip holdMutants).map fun ((n, by_), (_, mu)) =>
      let v := holdViolations mu policy hhs bound
      if v.isEmpty then (n, by_) else (n + 1, (by_ ++ v).eraseDups) }
    let r := Replicator.run policy evs
    if let some (_, _, p) := rs.getLast? then
      for d in p.spec.descendants do
        for l in d.projection.labels do
          if let some m := d.matchList.find? (·.unknown.name == l) then
            t := { t with pinned := t.pinned + 1 }
            if (reorderChecked (d.pinResult m.unknown)).isNone then t := { t with fallback := t.fallback + 1 }
    -- The mutant family with no rule changed is the specification's handlers.
    let r' := evs.foldl (stepWith {} policy) .empty
    unless r.objects == r'.objects && r.store.map (·.id) == r'.store.map (·.id) do
      throw <| IO.userError "the mutant family's write or save differs from Replicator.step"
    for (user, key, p) in rs do
      let b := p.bound
      unless bound p == b do
        throw <| IO.userError "the memo of Proof.bound differs from Proof.bound"
      let resp := r.read policy user key p
      unless resp == readWith { bound := some bound } policy r user key p do
        throw <| IO.userError "the mutant family's read differs from Replicator.read"
      if let .ok _ := resp then t := { t with served := t.served + 1 }
      -- `Proof.yields` agrees with the test library's nested reading.
      if p.yields r.store key != yieldsByReads p r.store key then t := { t with disagree := t.disagree + 1 }
      unless confirmsWith {} p r.store key == p.confirms r.store key do
        throw <| IO.userError "the check family differs from Proof.confirms"
      if b then
        if p.confirms r.store key != p.yields r.store key then
          t := { t with confirmDisagree := t.confirmDisagree + 1 }
    t := { t with reads := t.reads + rs.length, stored := t.stored + r.objects.length }
    let v := violations {} policy evs rs bound
    unless v.isEmpty do
      t := fail s!"{v}: {g.length} facts, {evs.length} events"
    t := { t with caught := (t.caught.zip mutants).map fun ((n, by_), (_, mu)) =>
      let v := violations mu policy evs rs bound
      if v.isEmpty then (n, by_) else (n + 1, (by_ ++ v).eraseDups) }
  return t

/-- `lake exe check-content [seed] [processes]` evaluates the seed's histories
in `processes` processes (default 4), each started as
`check-content shard <seed> <shard> <processes>`, which prints its `Tally` as
JSON. -/
def main (args : List String) : IO UInt32 := do
  if args.head? == some "shard" then
    match args.drop 1 |>.map String.toNat? with
    | [some seed, some shard, some shards] =>
      IO.println (Lean.toJson (← runShard seed shard shards)).compress
      return 0
    | _ => throw <| IO.userError "usage: check-content shard <seed> <shard> <shards>"
  let seed := (args.head?.bind String.toNat?).getD 1
  let shards := (((args.drop 1).head?.bind String.toNat?).getD 4).max 1
  let t ← if shards == 1 then runShard seed 0 1 else do
    let self := (← IO.appPath).toString
    let mut children : Array (IO.Process.Child { stdout := .piped }) := #[]
    for i in [0:shards] do
      children := children.push (← IO.Process.spawn
        { cmd := self, args := #["shard", toString seed, toString i, toString shards], stdout := .piped })
    let mut t : Tally := {}
    for child in children do
      let out ← child.stdout.readToEnd
      unless (← child.wait) == 0 do throw <| IO.userError "a check-content process failed"
      match Lean.Json.parse out >>= Lean.fromJson? with
      | .ok u => t := t.add u
      | .error e => throw <| IO.userError s!"a check-content process printed no tally: {e}"
    pure t
  IO.println s!"histories {histories}, requests {t.requests}, batches not fresh {t.notFresh}, not closed {t.notClosed}, objects stored {t.stored}, reads {t.reads}, served {t.served}"
  IO.println s!"real handlers: {t.real} histories break a statement; yields disagrees with readsOf on {t.disagree} reads, confirms with yields on {t.confirmDisagree} bound reads"
  IO.println s!"pinned specifications {t.pinned}, read in written order (reorderChecked refuses) {t.fallback}"
  for ((label, _), (n, by_)) in mutants.zip t.caught do
    IO.println s!"  mutant \"{label}\": caught on {n} of {histories} histories, by {by_.mergeSort (· ≤ ·)}"
  for ((label, _), n) in cacheMutants.zip t.cacheCaught do
    IO.println s!"  cache mutant \"{label}\": caught on {n} of {histories} histories, by cached_read"
  IO.println s!"histories with holds {histories}: holds {t.holds}, held {t.held}"
  for ((label, _), (n, by_)) in holdMutants.zip t.holdCaught do
    IO.println s!"  hold mutant \"{label}\": caught on {n} of {histories} histories, by {by_.mergeSort (· ≤ ·)}"
  if t.disagree > 0 || t.confirmDisagree > 0 then return 1
  match t.first with
  | some (_, f) => IO.println s!"\nFIRST FAILURE\n{f}"; return 1
  | none =>
    -- Each mutant must be caught by the statement its label names.
    let named := (t.caught.zip mutants).all fun ((_, by_), (label, _)) => by_.any (label.startsWith ·)
    let holdNamed := (t.holdCaught.zip holdMutants).all fun ((_, by_), (label, _)) => by_.any (label.startsWith ·)
    return if named && holdNamed && t.cacheCaught.all (· > 0) then 0 else 1
