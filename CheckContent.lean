import CheckGen
import ContentMutants

/-!
# Randomized check of the content store

`lake exe check-content [seed]` tests SEC-1 to SEC-5, `read_admitted`, `write_tooLarge` and
`confirmsLeaf_eq_delivers` (`Proofs/Content.lean`), and `Replicator.save_fresh`,
`Replicator.run_closed` and `cached_read` (`Proofs/ContentCache.lean`), as the theorems state them, on random histories
of saves, uploads and reads: a random well-formed specification, a graph for
it, and memberships in its givens' facts, some removed and some removals
restored, saved in batches, with uploads by random users to random keys and
reads with a few random proofs among them; then reads by every user of every
key with random proofs. Half the histories end with a read held while its
key is uploaded and then admitted, and half with a read refused until a copy
of its given arrives with the reader's membership of the copy's group, in one
batch: cases the random histories reach rarely, for the mutants they catch.
Half the histories whose rule is membership of a feed's last given itself
end with the leaf fixture: a few facts of the content cases' types, read
with the content cases' specifications, for the shapes jinaga-spec#82's
mutants differ on and random specifications rarely have (no feed, two feeds
with different givens, a given of the wrong type, a given arriving alone).
A feed's distribution rule is membership of its last given's group
(`ContentCases.membersOf`), so two feeds of one proof can be covered
differently. The policy makes collisions common: a content hash
is one of three values, so many content facts share one, and different bytes
share a hash.

Each history runs again with half its reads made holds (RR-6) and ticks
among its requests, against the holding endpoint (`ContentHold.lean`), and
checks `held_authorized`, `held_not_forbidden`, `held_live`, `held_expires`,
`held_noninterference` and `wake_on_invalidates` (`Proofs/ContentHold.lean`)
on every request.

It also asserts that `Proof.bound`'s check that every feed's leaf is well
formed, which is checked rather than proved, never refuses a proof the other
checks accept.

The theorems are proved, so the real handlers fail none of them. What the check
measures is that each statement rules out the mutant it is meant to: each
mutant breaks one rule of `read` or `write`, of the cache's invalidation, or
of the hold, and must be caught on some histories, by the statement named in its label.
-/
open JinagaSpec JinagaSpec.Build

-- To memoize `Proof.bound` per specification (`boundWith`).
deriving instance BEq for Condition, Match
deriving instance BEq for Projection, Component
deriving instance BEq for Specification

instance : Inhabited Replicator := ⟨.empty⟩
instance : Inhabited Role := ⟨{ name := "", predecessorType := "" }⟩
instance : Inhabited Specification := ⟨{ given := [], matchList := [], projection := .fact "" }⟩
instance : Inhabited Proof := ⟨{ spec := { given := [], matchList := [], projection := .fact "" }, givens := [] }⟩

/-! ## The statements, as the theorems state them -/

/-- A policy in which collisions are common. A feed's distribution rule is
membership: of the feed's last given itself, or of the fact `via` reaches
from it, so that two feeds of one proof, with different givens, can be
covered differently. A feed with no given has no rule. -/
def policyVia (via : Option Role) : Policy where
  hash b := toString (b.length % 3)
  contentHash f := if f.id % 4 == 3 then none else some (toString (f.id % 3))
  fits _ b := b.length ≤ 4
  mayCreate u g f := (u * 7 + f.id * 3 + g.length) % 3 != 0
  -- Each feed, which the current members of its last given's group may read.
  distribution f gs := match f.given.getLast?, gs.getLast? with
    | some l, some x =>
      [{ spec := membersOf ("g", l.type) ((via.map (·.predecessorType)).getD l.type) via.toList, givens := [x] }]
    | _, _ => []

/-- `Proof.bound`, with the checks on the specification taken from `memo`
where it has them. Every proof of a history has one of the history's few
specifications, and `isConnectedDeep` and the feeds dominate the check's
cost, so `main` computes them once per specification, and confirms this is
`Proof.bound` on every read. -/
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
    -- The decision reads only the store, which the SEC-4 and SEC-5 variants
    -- below share, so it is computed once.
    let decided := match user with
      | some u => if bound p then some (m.distributes P r.store u p && m.confirm r.store key p) else none
      | none => none
    let resp := readWith m P r user key p decided
    if let .ok o := resp then
      -- SEC-1: the rules distribute the proof, and some feed of `buildFeeds`
      -- delivers the key as its leaf, a feed the rules cover.
      let delivered (u : User) := (buildFeeds (withDistinctLabels p.spec)).any fun f =>
        match f.matchList.getLast? with
        | some m =>
          let env := f.bindGivens (p.feedGivens f)
          f.given.all (r.store.has env) && (evalMatches r.store env f.matchList).any (· m.unknown.name == some key) &&
            P.covers u (p.feedProof f) r.store
        | none => false
      unless (match user with | some u => P.distributes u p r.store && delivered u | none => false) do
        out := "SEC-1" :: out
      -- SEC-2
      unless (match r.store.factOf key with | some f => P.contentHash f == some (P.hash o) | none => false) do
        out := "SEC-2" :: out
    -- SEC-4: the same store, and only the object under this key.
    unless resp == readWith m P { r with objects := r.objects.filter (·.1 == key) } user key p decided do
      out := "SEC-4" :: out
    -- SEC-5: to a user the rules do not admit, the same answer with no objects.
    let admitted := match user with | some u => P.admits r.store u key p | none => false
    unless admitted || resp == readWith m P { r with objects := [] } user key p decided do
      out := "SEC-5" :: out
    -- RR-1: an authenticated read is refused with 400 exactly when the proof is not bound.
    if user.isSome && (resp == .badRequest) != !bound p then
      out := "RR-1" :: out
    -- confirmsLeaf_eq_delivers: for a bound proof, the handler's check that
    -- the proof delivers the key is `Proof.delivers`.
    if bound p && m.confirm r.store key p != p.delivers r.store key then
      out := "confirmsLeaf_eq_delivers" :: out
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

/-- The most feeds a history's specification may have. Each feed has its own
rule proof, leaf and inverses, and nested negative conditions can give a
random specification hundreds of feeds (914 at most of 300 drawn, median 2),
which would make a history cost minutes. `check-feeds` covers such
specifications; here they are drawn again. -/
def maxFeeds : Nat := 30

/-- A random specification, one in three drawn with child specifications
(and so marked), with at most `maxFeeds` feeds. -/
partial def genContentSpec : Gen (Bool × Specification) := do
  let children ← chance 1 3
  let s ← if children then genChildSpec else genSpec
  if (buildFeeds (withDistinctLabels s)).length ≤ maxFeeds then return (children, s) else genContentSpec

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

/-- The reader of the held case in `genEndings`: a user no membership names. -/
def reader : User := 104

/-- The facts that make `reader` a member of `grp`. -/
def joins (grp : FactId) : List Fact :=
  [{ id := reader, type := "Jinaga.User", predecessors := [] },
   { id := 600, type := "Member", predecessors := [("group", grp), ("user", reader)] }]

/-! ## The leaf fixture

Random specifications of `genSpec` use two fact types and two roles, so they
rarely have a proof with no feed that still projects a held fact, two feeds
with different givens, or a given of the wrong type whose walk still reaches
a leaf: the shapes jinaga-spec#82's mutants differ on. The fixture saves a
few facts of the content cases' types (`ContentCases.lean`), with ids no
random history uses, and reads them with the content cases' specifications,
under `policyVia none`, whose rule for a feed is membership of its last
given. Users 100 and 101 are members of group 800; the documents 802 and
818 are in it, with a comment 803 that also names 802, and user 100 is also
a member of 818. The fixture revokes
user 101's membership between two of its reads, and saves group 806 with a
document 809 and user 100's membership in one batch, read before and after; and a subgroup alone,
which a proof names as a given (`beside`), read before and after.
`check-content` checks the statements on the reads on the store a history
ends with, so user 100 stays a member. -/

def fixtureFacts : List Fact :=
  [{ id := 800, type := "Group", predecessors := [] },
   { id := 802, type := "Document", predecessors := [("group", 800)] },
   { id := 803, type := "Comment", predecessors := [("doc", 802)] },
   { id := 804, type := "Member", predecessors := [("group", 800), ("user", 100)] },
   { id := 810, type := "Member", predecessors := [("group", 800), ("user", 101)] },
   { id := 818, type := "Document", predecessors := [("group", 800)] },
   { id := 819, type := "Member", predecessors := [("group", 818), ("user", 100)] }]

/-- Group 806, its document 809 and user 100's membership, which arrive together. -/
def fixtureArrival : List Fact :=
  [{ id := 806, type := "Group", predecessors := [] },
   { id := 809, type := "Document", predecessors := [("group", 806)] },
   { id := 808, type := "Member", predecessors := [("group", 806), ("user", 100)] }]

/-- The fixture's reads, by user 100: two feeds, of which the rules cover
only the first (`commentsOnBoth`); no feed at all, though the document is
projected (`theDocument`, `aliasDocument`), once for a document 818 whose own
members include user 100, so that a feed synthesized for the given is
covered; a projected given (`groupAndDocument`) and a projected earlier
unknown (`documentsAndComments`), each stored, of a feed the rules cover; a
`Group` given bound to the document, whose walk reaches the document all
the same (`documentsBesideGroup`); and the group's documents. -/
def fixtureReads : List (Option User × FactId × Proof) :=
  [(some 100, 802, { spec := commentsOnBoth, givens := [800, 802] }),
   (some 100, 818, { spec := theDocument, givens := [818] }),
   (some 100, 800, { spec := groupAndDocument, givens := [800] }),
   (some 100, 802, { spec := documentsAndComments, givens := [800] }),
   (some 100, 803, { spec := commentsOnBoth, givens := [800, 802] }),
   (some 100, 802, { spec := theDocument, givens := [802] }),
   (some 100, 802, { spec := aliasDocument, givens := [802] }),
   (some 100, 802, { spec := documentsBesideGroup, givens := [802] }),
   (some 100, 802, { spec := documentsInGroup, givens := [800] })]

/-- Uploads of `key` by every user, of bytes whose length `policyVia` hashes
to the key's content hash. -/
def uploads (key : FactId) : List Request :=
  users.map fun u => .event (.write (some u) key (String.ofList (List.replicate (key % 3) 'a')))

/-- `(a: Group, b: Group) { d: Document [ d->group: Group = b
d->group: Group = a->group: Group ] } => d`: one feed, with both givens,
whose rule is membership of `b`. -/
def besideBoth : Specification :=
  spec [("a", "Group"), ("b", "Group")]
    [unknown "d" "Document" [path [role "group" "Group"] "b", path [role "group" "Group"] "a" [role "group" "Group"]]]
    (fact "d")

/-- A group within group 800, the first given of `beside`. -/
def subgroup : Fact := { id := 812, type := "Group", predecessors := [("group", 800)] }

/-- User 100's proof that the document 802 is beside `subgroup`: refused
until the subgroup arrives, alone, and then admitted, though the arrival
adds no document and no membership. Only the given's arrival changes it. -/
def beside : Proof := { spec := besideBoth, givens := [812, 800] }

/-- The fixture's requests: its facts and uploads, its reads, user 101's
read before and after the revocation, then the arrivals, each read before
and after. -/
def fixture : List Request :=
  let reads := fixtureReads.map fun (u, k, p) => Request.read u k p
  let mine : Request := .read (some 101) 802 { spec := documentsInGroup, givens := [800] }
  let late : Proof := { spec := documentsInGroup, givens := [806] }
  [.event (.save fixtureFacts)] ++ uploads 802 ++ uploads 818 ++ uploads 800 ++ reads ++
    [mine, .event (.save [{ id := 811, type := "Removal", predecessors := [("member", 810)] }]), mine] ++
    [.read (some 100) 809 late, .event (.save fixtureArrival)] ++ uploads 809 ++ [.read (some 100) 809 late] ++
    [.read (some 100) 802 beside, .event (.save [subgroup]), .read (some 100) 802 beside]

/-- Cases the random histories reach only once or twice in 2000, for the
mutants that need them, to end a history with. Drawn from their own
generator, so that the random histories, and their counts, are unchanged.

Half the time: a read held by `reader`, who is not yet a member, of a key
`held` says the rules admit once `reader` joins the group; an upload of the
key while it is held; and the membership that admits `reader`. The object a
woken read is answered with is one stored while it was held (`held_live`).

Half the time: a read by a reader `arrives` says the rules admit once a
batch arrives, with a proof from the history whose first given is a copy of
the original (a new fact of the same type, with the same predecessors),
refused because the copy is not yet held; the copy arriving in one batch
with the reader's membership of the copy's group; and the read again. A leaf
proof reads nothing until its givens are held, and no inverse reaches a
given, so only a given's arrival changes the decision; where the copy is its
own group, only with the whole batch read (`cached_read`). -/
def genEndings (held : List (FactId × Proof × FactId)) (arrives : List (Option User × FactId × Proof × List Fact)) :
    Gen (List Request) := do
  let mut out := []
  if !held.isEmpty && (← chance 1 2) then
    let (key, p, grp) ← pick held
    out := out ++ [.hold (some reader) key p 5] ++ uploads key ++ [.event (.save (joins grp))]
  if !arrives.isEmpty && (← chance 1 2) then
    let (u, key, p, B) ← pick arrives
    out := out ++ [.read u key p, .event (.save B), .read u key p]
  return out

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
      if resp == .forbidden && x.user.any (P.reactive · x.proof store) then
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

def main (args : List String) : IO UInt32 := do
  let seed := (args.head?.bind String.toNat?).getD 1
  let mut gen : StdGen × Nat := (mkStdGen seed, 0)
  -- Enough that the rarest mutants are caught several times on each seed:
  -- the report's last line says how close a run came to missing one.
  let histories := 1000
  let mut reads := 0
  let mut served := 0
  let mut stored := 0
  let mut real := 0
  let mut disagree := 0
  let mut first : Option String := none
  let mut caught : List (Nat × List String) := mutants.map fun _ => (0, [])
  let mut cacheCaught : List Nat := cacheMutants.map fun _ => 0
  let mut holdCaught : List (Nat × List String) := holdMutants.map fun _ => (0, [])
  let mut holdGen : StdGen × Nat := (mkStdGen (seed + 7919), 0)
  let mut endGen : StdGen × Nat := (mkStdGen (seed + 104729), 0)
  let mut held := 0
  let mut holds := 0
  let mut requests := 0
  let mut notFresh := 0
  let mut notClosed := 0
  -- `confirms_eq_yields` and `confirmsLeaf_eq_delivers`: on bound proofs, the
  -- checks are `Proof.yields` and `Proof.delivers`.
  let mut confirmDisagree := 0
  -- Bound proofs with no feeds, which every read refuses.
  let mut feedless := 0
  -- How often `reorderChecked` refuses a pinned specification, so the check
  -- reads it in written order.
  let mut pinned := 0
  let mut fallback := 0
  for _ in [0:histories] do
    let ((g, hs, rs, via, toHold, toRefuse), gen') := (do
      -- One history in three has child specifications.
      let (children, s) ← genContentSpec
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
      -- member, of a group with members, for a key a leaf of the proof
      -- delivers, or one the proof projects.
      let mut pool := []
      for _ in [0:4] do
        let key ← below 8
        let mut givens ← genGivens s g key
        let admitted := (g.filter fun f => f.type == givenType && (groupOf f).any memberGroups.contains).map (·.id)
        if !givens.isEmpty && !admitted.isEmpty && (← chance 2 3) then givens := givens.set 0 (← pick admitted)
        let p : Proof := { spec := s, givens }
        let yielded := (p.spec.descendants.flatMap fun d => (d.read g (d.bindGivens givens)).flatten).filterMap id
        let leaves := (p.feeds.flatMap fun f => (f.leaf.spec.read g (f.spec.bindGivens f.givens)).flatten).filterMap id
        let key ← if !leaves.isEmpty && (← chance 1 2) then pick leaves
          else if !yielded.isEmpty && (← chance 2 3) then pick yielded else pure key
        let user ← if !memberUsers.isEmpty && (← chance 2 3) then some <$> pick memberUsers else genUser
        pool := (user, key, p) :: pool
      let hs ← genHistory (← genOrder g extra) pool
      -- The cases `genEndings` may end the history with, from the pool.
      let P := policyVia via
      let store := users.map (fun u => { id := u, type := "Jinaga.User", predecessors := [] }) ++ g ++ extra
      let toHold := pool.filterMap fun (_, key, p) =>
        ((p.givens.head?.bind g.factOf).bind fun f => (groupOf f).head?).bind fun grp =>
          if key % 4 != 3 && P.admits (store ++ joins grp) reader key p then some (key, p, grp) else none
      -- A copy of each pool proof's first given, and the user's membership of
      -- its group: `genEndings` keeps those that admit the user only once both
      -- arrive.
      let toRefuse := pool.filterMap fun (u, key, p) => do
        let u' ← u
        let f ← p.givens.head? >>= g.factOf
        let copy : Fact := { f with id := 700 }
        let grp ← (groupOf copy).head?
        let mem : Fact := { id := 701, type := "Member", predecessors := [("group", grp), ("user", u')] }
        pure (u, key, { p with givens := p.givens.set 0 700 }, [copy, mem])
      let mut rs := []
      for key in List.range 8 do
        for user in none :: users.map some do
          rs := (user, key, { spec := s, givens := ← genGivens s g key : Proof }) :: rs
      -- Some proofs have an ill-formed child specification: one that declares
      -- its parent's unknowns again.
      if !s.matchList.isEmpty then
        let bad := { s with projection := .composite [.specification "again" s.matchList s.projection] }
        rs := (some 0, 0, { spec := bad, givens := ← genGivens bad g 0 : Proof }) :: rs
      return (g, hs, rs, via, toHold, toRefuse) : Gen (Graph × List Request ×
        List (Option User × FactId × Proof) × Option Role × List (FactId × Proof × FactId) ×
        List (Option User × FactId × Proof × List Fact))).run gen
    gen := gen'
    let policy := policyVia via
    -- Only the copies that the batch admits, on the store the history ends with.
    let last := (Replicator.run policy (hs.filterMap Request.event?)).store
    let toRefuse := toRefuse.filter fun (u, key, p, B) =>
      u.any fun u => !policy.admits last u key p && policy.admits (last ++ B) u key p
    let (ending, endGen') := (genEndings toHold toRefuse).run endGen
    let ((withFixture, _), endGen') := (do return (← chance 1 2, ())).run endGen'
    endGen := endGen'
    -- Half the histories whose rules are membership of a feed's last given
    -- itself end with the leaf fixture, and read its proofs at the end.
    let withFixture := withFixture && via.isNone
    let hs := hs ++ ending ++ (if withFixture then fixture else [])
    let rs := if withFixture then rs ++ fixtureReads else rs
    let evs := hs.filterMap Request.event?
    -- `Proof.bound`, once per specification: every mutant asks it on every read.
    let asked := rs.map (·.2.2) ++ hs.filterMap fun | .read _ _ p | .hold _ _ p _ => some p | _ => none
    let specs := (asked.map (·.spec)).foldl (fun ss s => if ss.contains s then ss else ss ++ [s]) []
    let memo := specs.map fun s => (s, isWellFormedDeep s && isConnectedDeep s &&
      (buildFeeds (withDistinctLabels s)).all fun f => isWellFormed f.leaf)
    let bound := boundWith memo
    requests := requests + hs.length
    let mut before := Replicator.empty
    for e in evs do
      if let .save B := e then
        if !isFresh before.store B then notFresh := notFresh + 1
        if !isClosed before.store B then notClosed := notClosed + 1
      before := before.step policy e
    unless cacheFamilyAgrees policy hs bound do
      throw <| IO.userError "the cache mutant family differs from Cached.step"
    let expected := readAnswers policy hs
    unless (cacheViolations {} policy hs expected bound).isEmpty do
      real := real + 1
      if first.isNone then first := some s!"cached_read: {hs.length} requests"
    cacheCaught := (cacheCaught.zip cacheMutants).map fun (n, (_, m)) =>
      if (cacheViolations m policy hs expected bound).isEmpty then n else n + 1
    let (hhs, holdGen') := (genHolds hs).run holdGen
    holdGen := holdGen'
    holds := holds + (hhs.filter fun | .hold .. => true | _ => false).length
    match holdFamilyAgrees policy hhs bound with
    | none => throw <| IO.userError "the hold mutant family differs from Holding.step"
    | some n => held := held + n
    let hv := holdViolations {} policy hhs bound
    unless hv.isEmpty do
      real := real + 1
      if first.isNone then first := some s!"{hv}: {hhs.length} requests with holds"
    holdCaught := (holdCaught.zip holdMutants).map fun ((n, by_), (_, mu)) =>
      let v := holdViolations mu policy hhs bound
      if v.isEmpty then (n, by_) else (n + 1, (by_ ++ v).eraseDups)
    let r := Replicator.run policy evs
    if let some (_, _, p) := rs.getLast? then
      for d in p.spec.descendants do
        for l in d.projection.labels do
          if let some m := d.matchList.find? (·.unknown.name == l) then
            pinned := pinned + 1
            if (reorderChecked (d.pinResult m.unknown)).isNone then fallback := fallback + 1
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
      if let .ok _ := resp then served := served + 1
      -- `Proof.yields` agrees with the test library's nested reading.
      if p.yields r.store key != yieldsByReads p r.store key then disagree := disagree + 1
      unless confirmsWith {} p r.store key == p.confirmsLeaf r.store key do
        throw <| IO.userError "the check family differs from Proof.confirmsLeaf"
      -- `Proof.bound` checks that every feed's leaf is well formed, which is
      -- not proved: it must never refuse a proof the other checks accept.
      if p.givens.length == p.spec.given.length && isWellFormedDeep p.spec && isConnectedDeep p.spec && !b then
        throw <| IO.userError "Proof.bound refuses a proof only for a feed's leaf that is not well formed"
      if b then
        if p.feeds.isEmpty then feedless := feedless + 1
        if p.confirms r.store key != p.yields r.store key then confirmDisagree := confirmDisagree + 1
        if p.confirmsLeaf r.store key != p.delivers r.store key then confirmDisagree := confirmDisagree + 1
    reads := reads + rs.length
    stored := stored + r.objects.length
    let v := violations {} policy evs rs bound
    unless v.isEmpty do
      real := real + 1
      if first.isNone then first := some s!"{v}: {g.length} facts, {evs.length} events"
    caught := (caught.zip mutants).map fun ((n, by_), (_, mu)) =>
      let v := violations mu policy evs rs bound
      if v.isEmpty then (n, by_) else (n + 1, (by_ ++ v).eraseDups)
  IO.println s!"histories {histories}, requests {requests}, batches not fresh {notFresh}, not closed {notClosed}, objects stored {stored}, reads {reads}, served {served}"
  IO.println s!"real handlers: {real} histories break a statement; yields disagrees with readsOf on {disagree} reads, confirms with yields or confirmsLeaf with delivers on {confirmDisagree} bound reads; bound reads with no feeds {feedless}; served {served}"
  IO.println s!"pinned specifications {pinned}, read in written order (reorderChecked refuses) {fallback}"
  for ((label, _), (n, by_)) in mutants.zip caught do
    IO.println s!"  mutant \"{label}\": caught on {n} of {histories} histories, by {by_.mergeSort (· ≤ ·)}"
  for ((label, _), n) in cacheMutants.zip cacheCaught do
    IO.println s!"  cache mutant \"{label}\": caught on {n} of {histories} histories, by cached_read"
  IO.println s!"histories with holds {histories}: holds {holds}, held {held}"
  for ((label, _), (n, by_)) in holdMutants.zip holdCaught do
    IO.println s!"  hold mutant \"{label}\": caught on {n} of {histories} histories, by {by_.mergeSort (· ≤ ·)}"
  -- A mutant caught on `n` of these histories would be missed by another
  -- `histories` from the same generator with chance about e^-n, so a change
  -- to the generator that makes one rarer shows here before it turns red.
  let counts := (mutants.zip caught).map (fun ((l, _), (n, _)) => (n, l)) ++
    (cacheMutants.zip cacheCaught).map (fun ((l, _), n) => (n, l)) ++
    (holdMutants.zip holdCaught).map (fun ((l, _), (n, _)) => (n, l))
  if let some (n, label) := counts.foldl (fun r c => if r.all (c.1 < ·.1) then some c else r) none then
    let tenths := (Float.exp (-n.toFloat) * 1000).round.toUInt64.toNat
    IO.println s!"rarest mutant \"{label}\": caught on {n}; another {histories} histories would miss it with chance about {tenths / 10}.{tenths % 10}%"
  if disagree > 0 || confirmDisagree > 0 then return 1
  match first with
  | some f => IO.println s!"\nFIRST FAILURE\n{f}"; return 1
  | none =>
    -- Each mutant must be caught by the statement its label names.
    let named := (caught.zip mutants).all fun ((_, by_), (label, _)) => by_.any (label.startsWith ·)
    let holdNamed := (holdCaught.zip holdMutants).all fun ((_, by_), (label, _)) => by_.any (label.startsWith ·)
    return if named && holdNamed && cacheCaught.all (· > 0) then 0 else 1
