import CheckGen
import ContentMutants

/-!
# Randomized check of the content store

`lake exe check-content [seed]` tests `read_returned` (T4), `admits_iff`,
`admits_erase` (T5), `admits_local` (T6, on the stores `localStores`
builds), `read_admitted`, SEC-2 to SEC-5 and
`write_tooLarge` (`Proofs/Content.lean`, `Proofs/Projections.lean`,
`Proofs/Noninterference.lean`), `readFacts_local`, `feed_local` and
`load_local` (T6 on the fact store, on one history in four,
`factLocalViolations`), and
`Replicator.save_fresh`, `Replicator.run_closed` and `cached_read`
(`Proofs/ContentCache.lean`), as the theorems state them, on random histories
of saves, uploads and reads: a random well-formed specification, a graph for
it, and memberships in its givens' facts, some removed and some removals
restored, saved in batches, with uploads by random users to random keys and
reads with a few random proofs among them; then reads by every user of every
key with random proofs. Half the histories end with a read held while its
key is uploaded and then admitted, and half with a read refused until a copy
of its given arrives with the reader's membership of the copy's group, in one
batch: cases the random histories reach rarely, for the mutants they catch.
Half the histories end with the fixture: a few facts of the content cases'
types, read with the content cases' specifications, for the shapes
jinaga-spec#88's mutants differ on and random specifications rarely have.
The fixture is one fixed scenario, the same in every history that ends with
it, not a random one: a mutant only it catches is caught on about half the
histories, by the same reads each time.
The rules share the history's specification, or one of its child
specifications, or one of its feeds, each alone (`feedRule`), with the
members of its last given's group, or with everyone; and the fixture's rules
(`fixtureRules`). The last random rule is added again with its matches
written in another order the scope allows, at every level, and its
conditions reversed (`reorderSpecification`), from a generator of its own, so the random histories are
unchanged; that pair, and the fixture's `commentsByAuthor` in both orders,
are the pairs `returns_indistinguishable` is checked on: on every bound
read, each rule of a pair returns the key exactly when the other does. The
theorem assumes the pair indistinguishable; the check confirms it where the
proof reads it (`indistinguishableAt`), and counts the pairs and reads where
it fails, which the theorem does not cover. Every policy is one the loader
accepts (`Policy.check`, jinaga-spec#101): a random rule it would refuse is
not added. The policy makes collisions common: a content hash is one
of three values, so many content facts share one, and different bytes share
a hash.

Each history runs again with half its reads made holds (RR-6) and ticks
among its requests, against the holding endpoint (`ContentHold.lean`), and
checks `held_authorized`, `held_not_forbidden`, `held_live`, `held_expires`,
`held_noninterference` and `wake_on_invalidates` (`Proofs/ContentHold.lean`)
on every request.

Each history runs a third time with its reads dropped and, before one event in
eight, a user subscribing to a feed of one of the history's proofs, against
the feed endpoint's streams (`Wake.lean`), and checks `stream_served`,
`stream_current` and `feed_wakes` (`Proofs/Wake.lean`) on every request. The
stream mutants labelled `precision:` or `hypothesis:` break no statement;
only the stream vectors catch them.

It also asserts that the mutant families with nothing changed are the
handlers' own checks (`Policy.admits`, `Policy.distributes`,
`Policy.reactive`), read through `Prepared`, which computes the
correspondences of the proofs' descendants and feeds to the rules' once per
history.

`lake exe check-content [seed] [histories]`: 1000 histories unless given.

The theorems are proved, so the real handlers fail none of them. What the check
measures is that each statement rules out the mutant it is meant to: each
mutant breaks one rule of `read` or `write`, of the cache's invalidation, or
of the hold, and must be caught on some histories, by the statement named in its
label.

Of `admits_iff` the check reports one half: a read the mutant admits where
the right side fails. The right side is `Admission.admits` with nothing
changed (`ContentMutants.lean`), which tries the assignments of
`Rule.Assigns` and asks `Rule.names` and, clause by clause,
`Specification.Binds`, and which `main` confirms is `Policy.admits` on every
read. The other half, a
read the mutant refuses where the right side holds, is reported as
`read_admitted`: the reader the rules admit is not served.
-/
open JinagaSpec JinagaSpec.Build


instance : Inhabited Replicator := ⟨.empty⟩
instance : Inhabited Role := ⟨{ name := "", predecessorType := "" }⟩
instance : Inhabited Specification := ⟨{ given := [], matchList := [], projection := .fact "" }⟩
instance : Inhabited Proof := ⟨{ spec := { given := [], matchList := [], projection := .fact "" }, givens := [] }⟩

/-! ## The statements, as the theorems state them -/

/-- The rule sharing the feed `f`: with the current members of its last
given's group (`ContentCases.membersOf`), or of the group `via` reaches from
it, run with all of `f`'s givens; or with everyone. -/
def feedRule (via : Option Role) (everyone : Bool) (f : Specification) : Rule :=
  { share := f, user := if everyone then none else f.given.getLast?.map fun l =>
      { membersOf (l.name, l.type) ((via.map (·.predecessorType)).getD l.type) via.toList with given := f.given } }

/-- A policy in which collisions are common, with the rules `rules`. -/
def policyOf (rules : List Rule) : Policy where
  hash b := toString (b.length % 3)
  contentHash f := if f.id % 4 == 3 then none else some (toString (f.id % 3))
  fits _ b := b.length ≤ 4
  mayCreate u g f := (u * 7 + f.id * 3 + g.length) % 3 != 0
  rules := rules

/-- `Proof.bound`, with the checks on the specification taken from `memo`
where it has them. Every proof of a history has one of the history's few
specifications, and `isConnectedDeep` dominates the check's cost, so `main`
computes it once per specification, and confirms this is `Proof.bound` on
every read. -/
def boundWith (memo : List (Specification × Bool)) (p : Proof) : Bool :=
  p.givens.length == p.spec.given.length && match memo.find? (·.1 == p.spec) with
    | some (_, b) => b
    | none => p.bound

/-- The facts a solution of a descendant of `R`'s share specification, from
the assignment `a`, binds to an unknown. -/
def returnsWith (R : Rule) (g : Graph) (a : Env) : List FactId :=
  R.share.descendants.flatMap fun d =>
    (evalMatches g a d.matchList).flatMap fun σ => d.matchList.filterMap (σ ·.unknown.name)

/-- `Policy.Returned` (`read_returned`): some rule names `u` under some
assignment of its share specification's givens, and a solution of one of its
descendants from that assignment binds an unknown to `key`. The assignments
tried give each given one of `facts`, the proof's givens: every assignment a
decision built from the proof can make, so a mutant is not caught for an
assignment it could not have made. -/
def returned (P : Policy) (g : Graph) (u : Option User) (key : FactId) (facts : List FactId) : Bool :=
  P.rules.any fun R =>
    let envs : List Env := R.share.given.foldr (fun l envs => envs.flatMap fun e =>
      facts.map fun f => e.bind l.name f) [fun _ => none]
    envs.any fun a => (returnsWith R g a).contains key && (R.user.isNone || (R.userProof a).any fun q => u.any (q.yields g))

/-- `k` with only its `i`th rule. -/
def Prepared.only (k : Prepared) (i : Nat) : Prepared :=
  let one {α : Type} (xs : List α) : List α := (xs.drop i).take 1
  { k with policy := { k.policy with rules := one k.policy.rules }, rules := one k.rules,
           specs := k.specs.map (fun (s, fs) => (s, fs.map fun (f, css) => (f, one css))),
           contents := k.contents.map fun (s, cs) => (s, one cs) }

/-- The correspondences of the descendants of `p`'s specification to the
`i`th rule's descendants, in order. -/
def Prepared.corrsTo (k : Prepared) (p : Proof) (i : Nat) : List Corrs :=
  let cs := match k.contents.find? (·.1 == p.spec.erase) with
    | some (_, cs) => cs
    | none => k.contentsOf p.spec
  ((cs.drop i).headD []).map (·.2.2)

/-- `returns_indistinguishable`'s hypothesis, for the `i`th and `j`th rules,
where its proof reads it on `p`: each descendant of `p`'s specification has
the same correspondences to the two rules' descendants, pair by pair. -/
def indistinguishableAt (k : Prepared) (p : Proof) (i j : Nat) : Bool :=
  k.corrsTo p i == k.corrsTo p j

/-- `returns_indistinguishable`'s other hypotheses, for two rules whose
descendants are paired in order: the same givens and user query, each pair
passing `Specification.isKeyRunnable` alike, and each descendant
corresponding to the other as to itself (the instance the proof reads at the
rule's own descendant). -/
def pairHolds (R R' : Rule) : Bool :=
  R.user == R'.user && R.share.given == R'.share.given && R.share.readsAs R'.share

/-- The types of the unknowns of the matches, at any depth of condition. -/
partial def matchTypes (ms : List Match) : List Name :=
  ms.flatMap fun m => m.unknown.type :: m.conditions.flatMap fun
    | .path _ => []
    | .existential _ ns => matchTypes ns

/-- The facts tupled for `u` on `g` (`Policy.Tupled`), with the feeds of
`k`'s connected writings (`Rule.writingFeeds`). -/
def tupledFor (k : Prepared) (g : Graph) (u : Option User) : List FactId :=
  tupledBy ((k.policy.rules.zip k.writings).map fun (R, ws) => (R, ws.flatMap (·.feeds))) g u

/-- The stores `admits_local` compares for `u`, each as `(H ++ B, H ++ B')`.
`H` is the facts tupled for `u` on `g` and `givens`, with their ancestors,
and `B` the rest of `g`. `B'` is none of `B`; or the facts of `B` of the
types the user queries name that have `u` as an ancestor, with their
ancestors; or all of `B` of those types, with their ancestors. A pair is
kept if `B'` is less than `B` and both are hidden from `u` (`Policy.Hidden`:
both are fresh to `H`, which holds every predecessor of its facts). -/
def secondStores (k : Prepared) (g : Graph) (u : Option User) (givens : List FactId) : List (Graph × Graph) :=
  let held := closure g (tupledFor k g u ++ givens)
  let H := g.filter (held.contains ·.id)
  let rest (N : Graph) : Graph :=
    let c := closure g (N.map (·.id))
    g.filter fun x => c.contains x.id && !held.contains x.id
  let userTypes := (k.policy.rules.flatMap fun R => R.user.toList.flatMap fun q =>
    q.descendants.flatMap fun d => matchTypes d.matchList).eraseDups
  let named := g.filter (userTypes.contains ·.type)
  let B := rest g
  if (tupledFor k (H ++ B) u).all held.contains then
    ([[], named.filter fun x => u.any (closure g [x.id]).contains, named].map rest).filterMap fun B' =>
      if B'.length < B.length && (tupledFor k (H ++ B') u).all held.contains then some (H ++ B, H ++ B') else none
  else []

/-- For each read, the stores `admits_local` compares, if its hypotheses
hold of some pair of `secondStores`, for `k`'s rules, all connectable
(`Policy.isValid`): the proof is bound, and the rules name the reader alike on both, under each assignment
a correspondence of the proof fixes. The reader's `H` holds the givens of all
of the reader's reads. -/
def localStores (k : Prepared) (g : Graph) (reads : List (Option User × FactId × Proof)) (bound : Proof → Bool) :
    List (Option (Graph × Graph)) :=
  let readers := (reads.map (·.1)).eraseDups.map fun u =>
    (u, secondStores k g u (reads.flatMap fun (v, _, p) => if v == u then p.givens else []).eraseDups)
  reads.map fun (u, _, p) => do
    if !bound p then none
    (← readers.lookup u).find? fun (G, G') => (k.contentMatches p).all fun (R, ms) =>
      ms.all fun (_, _, a) => k.names R G u a == k.names R G' u a

/-- Which statements a history and its reads break, by name. -/
def violations (m : Mutant) (k : Prepared) (evs : List Event) (reads : List (Option User × FactId × Proof))
    (bound : Proof → Bool := Proof.bound) (pairs : List (Nat × Nat) := [])
    (stores : List (Option (Graph × Graph)) := []) : List String := Id.run do
  -- The rules' decision, to which `read_admitted` holds the mutant.
  let k0 := k
  let k := m.prepare k
  let P := k.policy
  -- `bound` is `Proof.bound`, or a memo of it (`boundWith`).
  let m := { m with bound := m.bound <|> some bound }
  let states := (List.range (evs.length + 1)).map fun i => (evs.take i).foldl (stepWith m P) .empty
  let r := states.getLast!
  let stores := if stores.length == reads.length then stores else reads.map fun _ => none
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
  for ((user, key, p), pair) in reads.zip stores do
    -- The decision reads only the store, which the SEC-4 and SEC-5 variants
    -- below share, so it is computed once.
    let decided := if bound p then some (m.admits k r.store user key p) else none
    let resp := readWith m P r user key p decided k
    if let .ok o := resp then
      -- read_returned (T4): some rule's own specification returns the key to the reader.
      unless returned P r.store user key p.givens.eraseDups do out := "read_returned" :: out
      -- SEC-2
      unless (match r.store.factOf key with | some f => P.contentHash f == some (P.hash o) | none => false) do
        out := "SEC-2" :: out
    -- SEC-4: the same store, and only the object under this key.
    unless resp == readWith m P { r with objects := r.objects.filter (·.1 == key) } user key p decided k do
      out := "SEC-4" :: out
    -- SEC-5: to a user the rules do not admit, the same answer with no objects.
    let admitted := k0.admits r.store user key p
    unless admitted || resp == readWith m P { r with objects := [] } user key p decided k do
      out := "SEC-5" :: out
    -- RR-1: a read is refused with 400 exactly when the proof is not bound.
    if (resp == .badRequest) != !bound p then
      out := "RR-1" :: out
    -- admits_erase (T5): the decision does not read the projection.
    if bound p && m.admits k r.store user key { p with spec := p.spec.erase } != m.admits k r.store user key p then
      out := "admits_erase" :: out
    -- admits_local (T6): two stores that share the facts tupled for the
    -- reader and the givens, with their ancestors, and on which the rules
    -- name the reader alike, decide alike (`localStores`).
    if let some (G, G') := pair then
      if m.admits k G user key p != m.admits k G' user key p then out := "admits_local" :: out
    -- admits_iff, the only-if half: a read is admitted only if some rule
    -- names the reader and binds the key under an assignment a
    -- correspondence of the proof fixes. `k0.admits` is that right side
    -- (`Admission.admits`, nothing changed). A read refused where it holds
    -- is `read_admitted`'s, below.
    if decided == some true && !admitted then out := "admits_iff" :: out
    -- returns_indistinguishable: two writings of one rule return the key alike,
    -- where the rules' own correspondences cannot tell them apart.
    if bound p then
      for (i, j) in pairs do
        if indistinguishableAt k0 p i j &&
            m.admits (k.only i) r.store user key p != m.admits (k.only j) r.store user key p then
          out := "returns_indistinguishable" :: out
    -- read_unauthenticated, read_forbidden: a bound read no rule matches is
    -- answered 403 to every reader; one the rules refuse otherwise, 401 to an
    -- anonymous reader and 403 to a user.
    if bound p && !admitted then
      let expected := if k0.matches p then Response.refused user (k0.matchesNamed p) else .forbidden
      if resp != expected then
        out := (if expected == .unauthenticated then "read_unauthenticated" else "read_forbidden") :: out
    -- read_admitted: an admitted reader with a bound proof is served, or told nothing is stored.
    if admitted && bound p then
      unless resp == (match r.objects.lookup key with | none => .notUploaded | some o => .ok o) do
        out := "read_admitted" :: out
  return out.eraseDups

/-! ## The fact read -/

/-- Every fact a result names, at any depth. -/
partial def resultFacts : Result → List FactId
  | .mk row children => row.filterMap id ++ children.flatMap (·.flatMap resultFacts)

/-- The facts `Proof.Includes` holds of: bound to a projected label that is
not an input, in some descendant with its givens held. -/
def includedFacts (p : Proof) (g : Graph) : List FactId :=
  p.spec.descendants.flatMap fun d => (d.read g (d.bindGivens p.givens)).flatMap fun row =>
    (d.projection.labels.zip row).filterMap fun (l, x) => if d.isInput l then none else x

/-- `Policy.Consistent`, as the fact read's soundness states it: a feed, and
every feed corresponding to a rule feed under whose assignment the rule shares
with everyone or its user query yields the reader. The feeds are `k`'s,
computed once (`Prepared`). -/
def consistent (k : Prepared) (g : Graph) (u : Option User) (p : Proof) : Bool :=
  !(k.feeds p).isEmpty &&
    ((k.feeds p).all fun (f, css) => (k.rules.zip css).any fun ((R, _, _), cs) => cs.any fun c =>
      c.any fun γ =>
        let a := assignment γ (f.spec.bindGivens f.givens)
        R.user.isNone || (R.userProof a).any fun q => u.any (q.yields g))

/-- The record of the pages the feed endpoint serves each reader of `reads`,
for each feed of its proof (`Session.serve`). -/
def servedBy (k : Prepared) (r : Replicator) (reads : List (Option User × Proof)) (bound : Proof → Bool) : Served :=
  reads.flatMap fun (u, p) => (k.feeds p).flatMap fun fc =>
    if bound fc.1 && ({} : Distribution).coversFeed k r.store u fc then
      (fc.1.spec.tuples r.store (fc.1.spec.bindGivens fc.1.givens)).flatten.map (u, ·)
    else []

/-- Which of the fact read's statements (`Proofs/FactRead.lean`) the reads
break on `r`, by name, with the fact read `m` makes. `served` is
`servedBy k r reads bound`, computed once for every mutant. -/
def factViolations (m : FactMutant) (k : Prepared) (r : Replicator) (reads : List (Option User × Proof))
    (bound : Proof → Bool) (served : Served) : List String := Id.run do
  -- The rules' own correspondences, which the statements state.
  let k0 := k
  let k := m.prepare k
  let mut out := []
  for (user, p) in reads do
    let resp := readFactsWith m k r user p bound
    -- readFacts_authorized (`Policy.FactReadAuthorized`).
    if let .results rs := resp then
      let allowed := closure r.store (includedFacts p r.store)
      unless consistent k0 r.store user p && (rs.flatMap resultFacts).all allowed.contains do
        out := "readFacts_authorized" :: out
    if bound p then
      -- readFacts_feedless
      if p.feeds.isEmpty && resp.key != ReadResponse.forbidden.key then out := "readFacts_feedless" :: out
      -- readFacts_final: refused 403 here and on the empty store.
      if (!k0.shares p || !p.spec.projectsOutputs) && (resp.key != ReadResponse.forbidden.key ||
          (readFactsWith m k .empty user p bound).key != ReadResponse.forbidden.key) then
        out := "readFacts_final" :: out
      -- readFacts_bound
      let expected : ReadResponse := if !(k0.shares p && p.spec.projectsOutputs) then .forbidden
        else if !k0.distributes user p r.store then .refused user
        else .results (p.spec.readsOf r.store (p.spec.bindGivens p.givens))
      if resp.key != expected.key then
        out := "readFacts_bound" :: out
        -- readFacts_unauthenticated, readFacts_forbidden: the refusal's code.
        if expected.key == ReadResponse.unauthenticated.key then out := "readFacts_unauthenticated" :: out
        if expected.key == ReadResponse.forbidden.key then out := "readFacts_forbidden" :: out
  -- load_served: `/load` returns only facts a page served to the same reader
  -- named, or their ancestors. `/load` of every fact returns the closure of
  -- the records the mutant lets the reader load (`loadWith`), so it holds
  -- exactly when each of those records is in the closure of the reader's own.
  for u in (reads.map (·.1)).eraseDups do
    let reach := closure r.store ((served.filter (·.1 == u)).map (·.2))
    unless (served.filter (m.loads ·.1 u)).all (reach.contains ·.2) do out := "load_served" :: out
  return out.eraseDups

/-- T6 on the fact read, the feed endpoint and `/load` (`readFacts_local`,
`feed_local`, `load_local`), on the pairs of stores `secondStores` builds
for each reader of a fact read, the reader's `H` holding the givens of all of
the reader's fact reads: for each fact read with a pair on which the rules
name the reader alike under every assignment the proof's feeds'
correspondences fix, the same answer to the read (up to the order of rows),
to each of its feeds (as sets of tuples), and to `/load` of every fact of the
store, with the record of the pages of those feeds served on the first
store, which are tupled there (the session's duty). The count of reads
checked, and the statements broken. -/
def factLocalViolations (k : Prepared) (g : Graph) (reads : List (Option User × Proof)) (bound : Proof → Bool) :
    Nat × List String := Id.run do
  let mut checked := 0
  let mut out := []
  for u in (reads.map (·.1)).eraseDups do
    let mine := reads.filterMap fun (v, p) => if v == u then some p else none
    let pairs := secondStores k g u (mine.flatMap (·.givens)).eraseDups
    for p in mine do
      let fs := k.feeds p
      let alike (G G' : Graph) : Bool := fs.all fun (f, css) => (k.rules.zip css).all fun ((R, _, _), cs) =>
        (assignmentsOf cs f).all fun a => k.names R G u a == k.names R G' u a
      if let some (G, G') := pairs.find? fun (G, G') => alike G G' then
        checked := checked + 1
        let r : Replicator := { store := G, objects := [] }
        let r' : Replicator := { store := G', objects := [] }
        if (readFactsWith {} k r u p bound).key != (readFactsWith {} k r' u p bound).key then
          out := "readFacts_local" :: out
        let pageKey (G : Graph) (fc : Proof × List (List Corrs)) : Option (List String) :=
          if ({} : Distribution).coversFeed k G u fc then
            some (((fc.1.spec.tuples G (fc.1.spec.bindGivens fc.1.givens)).map toString).eraseDups.mergeSort (· ≤ ·))
          else none
        if fs.any fun fc => pageKey G fc != pageKey G' fc then out := "feed_local" :: out
        let served : Served := fs.flatMap fun fc =>
          if ({} : Distribution).coversFeed k G u fc then
            (fc.1.spec.tuples G (fc.1.spec.bindGivens fc.1.givens)).flatten.map (u, ·)
          else []
        let ids := g.map (·.id)
        if (r.load served u ids).map (·.id) != (r'.load served u ids).map (·.id) then out := "load_local" :: out
  return (checked, out.eraseDups)

/-- `s` with the components of each composite projection, at every depth,
taken in turn as a fact, a field and a hash of the same label: the same
results (`Component.labels`), for the mutant that ignores fields and hashes. -/
partial def withFieldsAndHashes : Projection → Projection
  | .fact l => .fact l
  | .composite cs => .composite (cs.zipIdx.map fun
    | (.fact n l, i) => if i % 3 == 1 then .field n l "f" else if i % 3 == 2 then .hash n l else .fact n l
    | (.specification n ms q, _) => .specification n ms (withFieldsAndHashes q)
    | (c, _) => c)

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
rule, user query and inverses, and nested negative conditions can give a
random specification hundreds of feeds (914 at most of 300 drawn, median 2),
which would make a history cost minutes. `check-feeds` covers such
specifications; here they are drawn again. -/
def maxFeeds : Nat := 30

/-- The most facts a feed may have. Comparing canonical forms tries every
bijection of facts of the same type, and a random specification's facts are
often all of one type, so one feed of eight facts costs 8! comparisons, for
each feed it is compared with. -/
def maxFeedFacts : Nat := 6

/-- A random specification, one in three drawn with child specifications
(and so marked), with at most `maxFeeds` feeds, each of at most
`maxFeedFacts` facts. -/
partial def genContentSpec : Gen (Bool × Specification) := do
  let children ← chance 1 3
  let s ← if children then genChildSpec else genSpec
  let fs := buildFeeds (withDistinctLabels s)
  if fs.length ≤ maxFeeds && fs.all (·.matchList.length ≤ maxFeedFacts) then return (children, s) else genContentSpec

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
`policyOf`, so that most writers who may create the fact get it stored. -/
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

/-! ## The fixture

Random specifications of `genSpec` use two fact types and two roles, and the
random rules share their own feeds, so they rarely have a proof with no feed
that still includes a held fact, an alias of a given beside a feed, two feeds
covered by different rules, a feed that is a sub-feed of a rule's but not
equal to it, a filter that differs from a rule's in a role only, or a given
of the wrong type whose walk still reaches the key: the shapes
jinaga-spec#82's mutants differ on. The fixture saves a few facts of the
content cases' types (`ContentCases.lean`), with ids no random history uses,
and reads them with the content cases' specifications, under `fixtureRules`,
which every history's policy holds and which share none of a random
specification's types. Users 100 and 101 are members of group 800; the
documents 802 and 818 are in it, with a comment 803 that names 802, and user
100 is also a member of 818. Folder 820 holds document 821, in group 800,
and user 100 is a member of the folder; user 100 owns document 824; and
document 830, in group 800, has no object. Users 100 and 101 own groups 840
and 841; document 842 is primary in 840 and secondary in 841; archive 843 of
group 840 holds documents 844, of group 840, and 845, of group 841. User
101 owns group 846; document 848 is primary in 841, with a comment 849 in
group 846. User 100 is an author (880), with a comment 881 on 802. A key
that must be stored is never 3 mod 4, which has no content hash in
`policyOf`. The fixture revokes user 101's membership between two of its reads, and saves
group 806 with a document 809 and user 100's membership in one batch, read
before and after; and a subgroup alone, which a proof names as a given
(`beside`), read before and after. `check-content` checks the statements on
the reads on the store a history ends with, so user 100 stays a member. -/

def fixtureFacts : List Fact :=
  [{ id := 800, type := "Group", predecessors := [] },
   { id := 802, type := "Document", predecessors := [("group", 800)] },
   { id := 803, type := "Comment", predecessors := [("doc", 802)] },
   { id := 804, type := "Member", predecessors := [("group", 800), ("user", 100)] },
   { id := 810, type := "Member", predecessors := [("group", 800), ("user", 101)] },
   { id := 818, type := "Document", predecessors := [("group", 800)] },
   { id := 819, type := "Member", predecessors := [("group", 818), ("user", 100)] },
   { id := 820, type := "Folder", predecessors := [] },
   { id := 821, type := "Document", predecessors := [("group", 800), ("folder", 820)] },
   { id := 822, type := "Member", predecessors := [("group", 820), ("user", 100)] },
   { id := 824, type := "Document", predecessors := [("owner", 100)] },
   { id := 830, type := "Document", predecessors := [("group", 800)] },
   { id := 840, type := "Group", predecessors := [("owner", 100)] },
   { id := 841, type := "Group", predecessors := [("owner", 101)] },
   { id := 842, type := "Document", predecessors := [("primary", 840), ("secondary", 841)] },
   { id := 843, type := "Archive", predecessors := [("group", 840)] },
   { id := 844, type := "Document", predecessors := [("group", 840), ("archive", 843)] },
   { id := 845, type := "Document", predecessors := [("group", 841), ("archive", 843)] },
   { id := 846, type := "Group", predecessors := [("owner", 101)] },
   { id := 848, type := "Document", predecessors := [("primary", 841)] },
   { id := 849, type := "Comment", predecessors := [("doc", 848), ("group", 846)] },
   { id := 852, type := "Document", predecessors := [("owner", 101)] },
   { id := 853, type := "Ban", predecessors := [("user", 101)] },
   { id := 854, type := "Note", predecessors := [("doc", 802)] },
   { id := 862, type := "Document", predecessors := [("owner", 101)] },
   { id := 861, type := "Comment", predecessors := [("doc", 862)] },
   { id := 870, type := "Document", predecessors := [("group", 840), ("group", 841)] },
   { id := 872, type := "Document", predecessors := [("primary", 841), ("secondary", 840)] },
   { id := 874, type := "Ban", predecessors := [("subject", 101)] },
   -- A tombstone of document 802: no rule's specification names its type (`admits_local`).
   { id := 876, type := "Tombstone", predecessors := [("document", 802)] },
   { id := 880, type := "Author", predecessors := [("user", 100)] },
   { id := 881, type := "Comment", predecessors := [("doc", 802), ("author", 880)] },
   -- Groups 890 and 891 in pair 893, user 100 a member of 890 only, and a
   -- deleted document of each in the pair (`pairedDocuments`, jinaga-spec#134).
   { id := 890, type := "Group", predecessors := [] },
   { id := 891, type := "Group", predecessors := [] },
   { id := 892, type := "Member", predecessors := [("group", 890), ("user", 100)] },
   { id := 893, type := "Pair", predecessors := [("group", 890), ("group", 891)] },
   { id := 894, type := "Document", predecessors := [("pair", 893), ("group", 890)] },
   { id := 895, type := "Deleted", predecessors := [("document", 894)] },
   { id := 896, type := "Document", predecessors := [("pair", 893), ("group", 891)] },
   { id := 897, type := "Deleted", predecessors := [("document", 896)] }]

/-- Group 806, its document 809 and user 100's membership, which arrive together. -/
def fixtureArrival : List Fact :=
  [{ id := 806, type := "Group", predecessors := [] },
   { id := 809, type := "Document", predecessors := [("group", 806)] },
   { id := 808, type := "Member", predecessors := [("group", 806), ("user", 100)] }]

/-- `(f: Folder) { d: Document [ d->folder: Folder = f ] } => d`. -/
def folderDocuments : Specification :=
  spec [("f", "Folder")] [unknown "d" "Document" [path [role "folder" "Folder"] "f"]] (fact "d")

/-- `(f: Folder) { d: Document [ d->folder: Folder = f ] o: Group [ o = d->group: Group ] } => o`:
a folder's documents' groups, whose feed has `folderDocuments`' as a sub-feed. -/
def folderGroups : Specification :=
  spec [("f", "Folder")] [unknown "d" "Document" [path [role "folder" "Folder"] "f"],
    unknown "o" "Group" [path [] "d" [role "group" "Group"]]] (fact "o")

/-- `(g: Group) { d: Document [ d->group: Group = g ] } => { doc = d notes = { n: Note [ n->doc: Document = d ] } => n }`:
a group's documents, and their notes in a child specification. -/
def documentsWithNotes : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"]]
    (.composite [.fact "doc" "d", .specification "notes" [unknown "n" "Note" [path [role "doc" "Document"] "d"]] (fact "n")])

/-- `(g: Group) { d: Document [ d->group: Group = g ] n: Note [ n->doc: Document = d ] } => n`:
the child specification of `documentsWithNotes`, with its parent's matches. -/
def documentsAndNotes : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
    unknown "n" "Note" [path [role "doc" "Document"] "d"]] (fact "n")

/-- `(u: Jinaga.User) { d: Document [ d->owner: Jinaga.User = u, E { c: Comment [ c->doc: Document = d ] } ] } => d`:
a user's documents that have a comment. -/
def ownCommented : Specification :=
  spec [("u", "Jinaga.User")] [unknown "d" "Document" [path [role "owner" "Jinaga.User"] "u",
    exists' [unknown "c" "Comment" [path [role "doc" "Document"] "d"]]]] (fact "d")

/-- `(u: Jinaga.User) { d: Document [ d->owner: Jinaga.User = u ] c: Comment [ c->doc: Document = d ] } => c`:
the comments on a user's documents, the comment a match where `ownCommented`
has a condition. -/
def commentsOnOwn : Specification :=
  spec [("u", "Jinaga.User")] [unknown "d" "Document" [path [role "owner" "Jinaga.User"] "u"],
    unknown "c" "Comment" [path [role "doc" "Document"] "d"]] (fact "c")

/-- `ownDocuments` with the ban on another role, `subject`: a user's documents
with no ban of them as `subject` that is not undone. The fixture's rule
(`unbannedBy "subject"`) has the same condition without the one inside it. -/
def unbannedOrUndone : Specification :=
  spec [("u", "Jinaga.User")] [unknown "d" "Document" [path [role "owner" "Jinaga.User"] "u",
    notExists [unknown "x" "Ban" [path [role "subject" "Jinaga.User"] "u",
      notExists [unknown "r" "Unban" [path [role "ban" "Ban"] "x"]]]]]] (fact "d")

/-- `(d: Document) { n: Note [ n->doc: Document = d ] } => n`, a document's
notes, the note under the label `note`. -/
def documentNotes (note : Name := "n") : Specification :=
  spec [("d", "Document")] [unknown note "Note" [path [role "doc" "Document"] "d"]] (fact note)

/-- The fixture's reads, by user 100 unless named: two feeds, of which the rules cover
only the first (`commentsOnBoth`); a document's notes from a document
reached only through an existential condition, which RR-1 refuses
(`labelBeforeWalk`, jinaga-spec#101); no feed at all, though the key is
projected (`theDocument`, `aliasDocument`, and `documentGroup`, whose group
is not an input); a projected given (`groupAndDocument`); an alias of the
given beside a covered feed (`aliasAndMembers`); a projected earlier unknown
(`documentsAndComments`); two feeds covered by different rules
(`documentsWithComments`); the group's documents, directly and as a child
specification; a sub-feed of a rule's feed (`folderDocuments`); a filter
that differs from every rule's in a role (`unbannedBy "issuer"`: `ownDocuments`
and `unbannedBy "user"` filter on `user`); and a `Group`
given bound to the document, whose walk reaches the document all the same
(`documentsBesideGroup`); and a document of the group that nothing is
uploaded for, whose content hash is 818's, which is; a rule with two
`Group` givens shared with the first one's owner, read by the owners of the
first (100) and of the second (101), whom only the swapped assignment admits
(jinaga/jinaga.js#477); and a rule whose feed has `e = d` on a known
unknown, read with its own specification and with the same one without
`e = d`, which reads user 101's document 845 in user 100's archive
(jinaga/jinaga.js#478); and a rule sharing the comments in `b` with `b`'s
owner, read by user 100, the owner of `b`, with the comment in a third group
`c` (846), whose canonical form is not the rule's (`given-named-twice`);
the group's documents by user 101, whose membership the fixture revokes: a
rule of the same canonical form, whose user query does not name him; user
101's own document, while a ban of him is in force (`ownDocuments`); and a
note on 802 through a child specification, whose rule names only the group's
owner, which 800 has none of, while the rule matching the parent names user
100 (`documentsWithNotes`); a rule's specification with its conditions in the
other order (`liveVisibleDocuments`); the documents of a group that is
both givens (`documentsOfBoth`); and the comments on user 101's documents
(861, on 862),
whose feeds are a rule's, though the comment is a condition there
(`commentsOnOwn`), which only a decision by feeds admits.

Then the reads the rules refuse, or admit, by which assignment a
correspondence fixes (`admits_iff`, jinaga-spec#94), each for the one mutant
that no other read of a short run catches under its label (dropping any one
of them, or its rule, leaves that mutant uncaught, or caught only under
another statement, on seed 1's first 150 histories). A document in groups
841 and 840, shared with the first one's owner, read by user 100, who owns
the second, whom the symmetric correspondence admits (`documentsInBoth`):
taking only the first correspondence refuses her, which is
`read_admitted`'s. User 101's document, primary in 841 and secondary in
840, read by user 101 with the groups the other way round, whom only an
assignment no correspondence fixes admits (`primaryAndSecondary`). User
100's own archived document, read with the rule's specification less
`e = d` (`archivedDocuments false`): the rule's solution binds it, so the
comparison that drops `e = d` admits it; without this read that mutant is
caught only by `read_admitted`. A group's documents with the group in the
tuple (`documentsBesideItsGroup`). User 100's document through a condition
that differs from the rule's only inside it (`unbannedOrUndone`); user 101
is banned as `subject` (874), so that rule returns him none of his
documents.

Last, a bound proof of a rule's canonical form, under a rule whose own
specifications the read must refuse to run: user 101's document 848, named
by a comment in his group 846, and a note on 802, both under no rule (the
rules that shared them, one with a user query that is not connected and one
that named the note with a reserved label, are ones a loader refuses,
jinaga-spec#101); and user 100's comment 881 on 802,
with the author's match first, under the rule that writes the document's
first, which is not connected in that order, and under the rule that writes
the author's first (`commentsByAuthor`, `fixturePairs`). -/
def fixtureReads : List (Option User × FactId × Proof) :=
  [(some 100, 802, { spec := commentsOnBoth, givens := [800, 802] }),
   (some 100, 802, { spec := labelBeforeWalk, givens := [800] }),
   (some 100, 818, { spec := theDocument, givens := [818] }),
   (some 100, 800, { spec := groupAndDocument, givens := [800] }),
   (some 100, 802, { spec := documentsAndComments, givens := [800] }),
   (some 100, 803, { spec := commentsOnBoth, givens := [800, 802] }),
   (some 100, 802, { spec := theDocument, givens := [802] }),
   (some 100, 802, { spec := aliasDocument, givens := [802] }),
   (some 100, 800, { spec := documentGroup, givens := [802] }),
   (some 100, 802, { spec := aliasAndMembers, givens := [802] }),
   (some 100, 802, { spec := documentsWithComments, givens := [800] }),
   (some 100, 802, { spec := groupWithDocuments, givens := [800] }),
   (some 100, 821, { spec := folderDocuments, givens := [820] }),
   (some 100, 824, { spec := unbannedBy "issuer", givens := [100] }),
   (some 100, 802, { spec := documentsBesideGroup, givens := [802] }),
   (some 100, 802, { spec := documentsInGroup, givens := [800] }),
   (some 100, 830, { spec := documentsInGroup, givens := [800] }),
   (some 100, 842, { spec := primaryAndSecondary, givens := [840, 841] }),
   (some 101, 842, { spec := primaryAndSecondary, givens := [840, 841] }),
   (some 100, 844, { spec := archivedDocuments, givens := [840] }),
   (some 100, 845, { spec := archivedDocuments false, givens := [840] }),
   (some 100, 849, { spec := commentsInC, givens := [841, 840, 846] }),
   (some 101, 802, { spec := documentsInGroup, givens := [800] }),
   (some 101, 852, { spec := ownDocuments, givens := [101] }),
   (some 100, 854, { spec := documentsWithNotes, givens := [800] }),
   (some 100, 802, { spec := liveVisibleDocuments false, givens := [800] }),
   (some 100, 844, { spec := documentsOfBoth, givens := [840, 840] }),
   (some 101, 861, { spec := commentsOnOwn, givens := [101] }),
   (some 100, 870, { spec := documentsInBoth, givens := [841, 840] }),
   (some 101, 872, { spec := primaryAndSecondary, givens := [840, 841] }),
   (some 100, 844, { spec := archivedDocuments false, givens := [840] }),
   (some 100, 802, { spec := documentsBesideItsGroup, givens := [800] }),
   (some 100, 824, { spec := unbannedOrUndone, givens := [100] }),
   (some 101, 848, { spec := documentsNamedInGroup, givens := [846] }),
   (some 100, 854, { spec := documentNotes, givens := [802] }),
   (some 100, 881, { spec := commentsByAuthor true, givens := [800, 100] })]

/-- Uploads of `key` by every user, of bytes whose length `policyOf` hashes
to the key's content hash. -/
def uploads (key : FactId) : List Request :=
  users.map fun u => .event (.write (some u) key (String.ofList (List.replicate (key % 3) 'a')))

/-- Uploads of `key` by every user, of bytes whose length `policyOf` hashes
to another content hash: each is refused, so a handler that stores bytes
without hashing them (SEC-2) serves them to the fixture's admitted reads. -/
def wrongUploads (key : FactId) : List Request :=
  users.map fun u => .event (.write (some u) key (String.ofList (List.replicate (key % 3 + 1) 'a')))

/-- `(a: Group, b: Group) { d: Document [ d->group: Group = b
d->group: Group = a->group: Group ] } => d`: one feed, with both givens. -/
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

/-- The rule for `besideBoth`: shared with the members of `b`. -/
def besideRule : Rule := feedRule none false besideBoth

/-- The rules for the fixture's specifications: those of the content cases;
a folder's documents' groups with the folder's members; a user's documents
unbanned on `user`, and the bans by `issuer` of a user who owns one, with the
user; `besideBoth`; a document and its group with the group's members; the
documents of two groups with the first one's owner; a group's documents
in its archives with the group's owner; the comments in `b` with `b`'s
owner; a group's documents' notes with the group's owner; its documents
neither deleted nor hidden, with its members; the documents of a group that
is both givens, with the second's owner; `aliasInChild`, with the members
of the document's group; a user's documents that have a comment, with
the user, which returns no comment (`comment-as-a-match`); the documents of
two groups that hold them both, with the first one's owner; the documents
beside a group, with everyone, so that only the given not being held refuses
`documentsBesideGroup` with a document as its group; a user's documents
not banned as `subject`, with the user; and two rules that return nothing,
whatever the store holds: a group's documents' comments not hidden
beside their tags not removed, tags first, with its members, whose two
connected orders have different feeds (jinaga-spec#104); a pair of groups'
documents not deleted, with the first group's members (`pairedDocuments`),
whose feeds that stop at either document's deletion are two established
feeds, one only with the givens swapped (jinaga-spec#134); and
`commentsByAuthor` written document first, with everyone; and last, `commentsByAuthor` written author first, with
everyone, which returns what the one before it does (`fixturePairs`). -/
def fixtureRules : List Rule :=
  defaultRules ++ [{ share := folderGroups, user := some (membersOf ("f", "Folder") "Folder" []) },
    { share := unbannedBy "user", user := some theUser }, { share := bansOfOwner "issuer", user := some theUser },
    besideRule, { share := documentAndParent, user := some groupMembers },
    { share := primaryAndSecondary, user := some firstOwner }, { share := archivedDocuments, user := some groupOwner },
    { share := commentsInB, user := some secondOwner }, { share := documentsAndNotes, user := some groupOwner },
    { share := liveVisibleDocuments true, user := some groupMembers }, { share := documentsOfBoth, user := some secondOwner },
    { share := aliasInChild, user := some documentGroupMembers },
    { share := ownCommented, user := some theUser },
    { share := documentsInBoth, user := some firstOwner }, { share := documentsBesideGroup, user := none },
    { share := unbannedBy "subject", user := some theUser },
    { share := commentsAndTags true, user := some groupMembers },
    { share := pairedDocuments, user := some firstGroupMembers },
    { share := commentsByAuthor false, user := none },
    { share := commentsByAuthor true, user := none }]

/-- The fixture's rules written two ways (`returns_indistinguishable`): its
last two, by index. -/
def fixturePairs : List (Nat × Nat) := [(fixtureRules.length - 2, fixtureRules.length - 1)]

/-- The fixture's fact reads: its content reads' proofs, and the fact read
cases' (`FactReadCases.lean`), by user 100: `commentsAndTags` written
comments first is covered only by the feeds of the rule's other connected
order (`feeds-of-another-order`); and the deletions of a document of the
first of two paired groups, 890 and 891, then 891 and 890, each covered by
only one of the two established feeds of `pairedDocuments`, which name user
100 as a member of 890 (`swapped-rule-givens`). Random specifications have
one given type and rules that share their own feeds, so they never have a
rule whose feeds are one only with its givens swapped. -/
def factFixtureReads : List (Option User × Proof) :=
  fixtureReads.map (fun (u, _, p) => (u, p)) ++
    [(some 100, { spec := aliasFieldAndHash, givens := [802] }), (some 100, { spec := aliasInChild, givens := [802] }),
     (some 100, { spec := documentAndParent, givens := [800] }), (some 100, { spec := ownDocuments, givens := [100] }),
     (some 100, { spec := commentsAndTags false, givens := [800] }),
     (some 100, { spec := pairedDeletions, givens := [890, 891] }),
     (some 100, { spec := pairedDeletions, givens := [891, 890] })]

/-- The fixture's stream (`membership-arrives-other-writing`, jinaga-spec#104):
group 900's document 901 has a comment 902, hidden (903); user 103, a member
of no fixture group, subscribes to group 900's hidden comments, the feed of
`commentsAndTags` written comments first, which `fixtureRules` holds written
tags first; then user 103's membership of group 900 (904) arrives, which
wakes the stream through the rule's user query under that feed's assignment.
A stream that wakes on the user queries of a rule's feeds in the order it is
written never asks again. The mutants run on the policy rewritten in another
order, so they differ here only when the rewriting writes that rule's tags
first. Random subscriptions are to the pool's feeds, of random rules, which
never have two connected orders with different feeds. Appended to the
streams of a history that ends with the fixture, drawing nothing from the
generator, so the random streams are as before. -/
def fixtureStream : List StreamRequest :=
  [.event (.save [{ id := 900, type := "Group", predecessors := [] },
      { id := 901, type := "Document", predecessors := [("group", 900)] },
      { id := 902, type := "Comment", predecessors := [("doc", 901)] },
      { id := 903, type := "Hidden", predecessors := [("comment", 902)] }]),
    .subscribe (some 103) { spec := StreamCases.hiddenComments, givens := [900] },
    .event (.save [{ id := 904, type := "Member", predecessors := [("group", 900), ("user", 103)] }])]

/-- Group 800's documents not deleted, projecting only the group. -/
def groupOnly : Proof :=
  { spec := { liveDocumentsInGroup with projection := .composite [.fact "group" "g"] }, givens := [800] }

/-- The fixture's requests: its facts, uploads of the wrong bytes and then
the right ones, its reads, user 101's
read before and after the revocation, then the arrivals, each read before
and after, and a read that projects only the group before and after the
document is deleted. -/
def fixture : List Request :=
  let reads := fixtureReads.map fun (u, k, p) => Request.read u k p
  let mine : Request := .read (some 101) 802 { spec := documentsInGroup, givens := [800] }
  let late : Proof := { spec := documentsInGroup, givens := [806] }
  [.event (.save fixtureFacts)] ++ wrongUploads 802 ++ wrongUploads 852 ++ uploads 802 ++ uploads 818 ++ uploads 800 ++ uploads 821 ++ uploads 824 ++
    uploads 842 ++ uploads 844 ++ uploads 845 ++ uploads 849 ++ uploads 852 ++ uploads 854 ++ uploads 861 ++ reads ++
    [mine, .event (.save [{ id := 811, type := "Removal", predecessors := [("member", 810)] }]), mine] ++
    [.read (some 100) 809 late, .event (.save fixtureArrival)] ++ uploads 809 ++ [.read (some 100) 809 late] ++
    [.read (some 100) 802 beside, .event (.save [subgroup]), .read (some 100) 802 beside] ++
    [.read (some 100) 830 groupOnly, .event (.save [{ id := 855, type := "Deleted", predecessors := [("document", 830)] }]),
      .read (some 100) 830 groupOnly]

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
with the reader's membership of the copy's group; and the read again. A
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
def cacheViolations (m : CacheMutant) (k : Prepared) (hs : List Request) (expected : List Response)
    (bound : Proof → Bool := Proof.bound) : List String := Id.run do
  -- `bound` is `Proof.bound`, or a memo of it (`boundWith`).
  let m := { m with bound := m.bound <|> some bound }
  let mut c := Cached.empty
  let mut expected := expected
  for q in hs do
    if let .read u key p := q then
      let (c', resp) := cachedReadWith m k c u key p
      if some resp != expected.head? then return ["cached_read"]
      c := c'
      expected := expected.tail
    else c := cachedStepWith m k c q
  return []

/-- The cache mutant family with no field changed but `bound` is `Cached.step`:
the same answers, and the same entries after every request. -/
def cacheFamilyAgrees (k : Prepared) (hs : List Request) (bound : Proof → Bool) : Bool := Id.run do
  let m : CacheMutant := { bound := some bound }
  let mut c := Cached.empty
  let mut c' := Cached.empty
  for q in hs do
    if let .read u key p := q then
      let (d, a) := c.read k.policy u key p
      let (d', a') := cachedReadWith m k c' u key p
      unless a == a' do return false
      c := d; c' := d'
    else
      c := c.step k.policy q
      c' := cachedStepWith m k c' q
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
def holdViolations (m : HoldMutant) (k : Prepared) (hs : List Request) (bound : Proof → Bool := Proof.bound) :
    List String := Id.run do
  -- `bound` is `Proof.bound`, or a memo of it (`boundWith`).
  let m := { m with bound := m.bound <|> some bound }
  let mut s := MHolding.empty
  let mut out := []
  for q in hs do
    let (s', answers) := holdStepWith m k s q
    let store := s'.replicator.store
    let answered (x : Held) (r : Response) := answers.any (fun (y, r') => y.id == x.id && r' == r) &&
      !s'.held.any (·.1.id == x.id)
    for (x, resp) in answers do
      -- held_authorized: an object only to a reader admitted now, the one stored now.
      if let .ok o := resp then
        unless k.admits store x.user x.key x.proof && s'.replicator.objects.lookup x.key == some o do
          out := "held_authorized" :: out
      -- held_not_forbidden: never 403 while Reactive.
      if resp == .forbidden && k.reactive x.user x.proof store then
        out := "held_not_forbidden" :: out
    if let .event (.save B) := q then
      if s.replicator.store.accepts B then
        -- held_live: a held read the save admits is answered now, with the object stored now.
        for (x, _) in s.held do
          if k.admits store x.user x.key x.proof then
            unless answered x (match s.replicator.objects.lookup x.key with | none => .notUploaded | some o => .ok o) do
              out := "held_live" :: out
        -- wake_on_invalidates: the same as waking every held read.
        let (all, allAnswers) := holdStepWith { m with wakes := fun _ _ _ _ => true } k s q
        unless all.held.map (·.1.id) == s'.held.map (·.1.id) && answerKeys allAnswers == answerKeys answers do
          out := "wake_on_invalidates" :: out
    -- Holding.run_valid: every held read is Reactive on the current store
    -- (an anonymous reader never is).
    unless s'.held.all fun (x, _) => k.reactive x.user x.proof store do out := "Holding.run_valid" :: out
    -- held_expires: the deadline's tick answers 409.
    if let .tick := q then
      for (x, _) in s.held do
        if x.deadline ≤ s.now + 1 && !answered x .undecided then out := "held_expires" :: out
    -- held_expires: a hold for no ticks is never held.
    if let .hold _ _ _ 0 := q then
      unless s'.held.length == s.held.length do out := "held_expires" :: out
    -- held_noninterference: the same request, with no objects stored, holds and
    -- answers the same reads, the same way but for the object.
    let (n', nAnswers) := holdStepWith m k { s with replicator := { s.replicator with objects := [] } } q
    let blind (a : List (Held × Response)) := a.map fun (x, r) => (x.id, r.outcome)
    unless n'.held.map (·.1.id) == s'.held.map (·.1.id) && blind nAnswers == blind answers do
      out := "held_noninterference" :: out
    s := s'
  return out.eraseDups

/-- The hold mutant family with no field changed but `bound` is `Holding.step`:
the same held reads and answers after every request. Counts the reads held. -/
def holdFamilyAgrees (k : Prepared) (hs : List Request) (bound : Proof → Bool) : Option Nat := Id.run do
  let mut h := Holding.empty
  let mut s := MHolding.empty
  let mut held := 0
  for q in hs do
    let (h', a) := h.step k.policy q
    let (s', b) := holdStepWith { bound := some bound } k s q
    unless answerKeys a == answerKeys b && h'.held.map (·.id) == s'.held.map (·.1.id) &&
        h'.replicator.objects == s'.replicator.objects do return none
    if h'.held.length > h.held.length then held := held + 1
    h := h'; s := s'
  return some held

/-! ## The feed endpoint's streams (jinaga-spec#102) -/

/-- The history's events, with a subscription to one of `subs` before each
one time in eight. -/
def genStreams (hs : List Request) (subs : List (User × Proof)) : Gen (List StreamRequest) := do
  let mut out := []
  let mut n := 0
  for q in hs do
    if !subs.isEmpty && (← chance 1 8) then
      let (u, f) ← pick subs
      -- Every eighth subscription is anonymous (jinaga-spec#118), drawing
      -- nothing from the generator, so the named ones are as before.
      n := n + 1
      out := out ++ [.subscribe (if n % 8 == 0 then none else some u) f]
    if let .event e := q then out := out ++ [.event e]
  return out

/-- Which of the streams' theorems (`Proofs/Wake.lean`) a history breaks, run
on the streams `m` makes, each checked as stated on every request. -/
def streamViolations (m : StreamMutant) (k : Prepared) (hs : List StreamRequest) : List String := Id.run do
  let mut s : MStreams := { replicator := .empty }
  let mut out := []
  for q in hs do
    let (s', answers) := streamStepWith m k s q
    let now (xc : Subscription × List (List Corrs)) := k.feed s'.replicator xc.1.user xc.1.feed xc.2
    -- stream_served: every answer is the feed endpoint's, on the store after the request.
    for (id, resp) in answers do
      unless (s'.subs.find? (·.1.id == id)).any (resp == now ·) do out := "stream_served" :: out
    -- stream_current: every open stream's last answer is the page now.
    for xc in s'.subs do
      unless xc.1.last.key == (now xc).key do out := "stream_current" :: out
    -- feed_wakes: an accepted save that changes a page wakes its stream.
    if let .event (.save B) := q then
      if s.replicator.store.accepts B then
        for xc in s.subs do
          if !answers.any (·.1 == xc.1.id) &&
              (k.feed s.replicator xc.1.user xc.1.feed xc.2).key != (now xc).key then
            out := "feed_wakes" :: out
    s := s'
  return out.eraseDups

/-- The stream mutant family with no field changed is `Streams.step`: the
same answers and the same open streams after every request. Counts the
answers to woken streams. -/
def streamFamilyAgrees (k : Prepared) (hs : List StreamRequest) : Option Nat := Id.run do
  let mut t : Streams := .empty
  let mut s : MStreams := { replicator := .empty }
  let mut woken := 0
  for q in hs do
    let (t', a) := t.step k.policy q
    let (s', b) := streamStepWith {} k s q
    unless a.map (fun (x, r) => (x.id, r)) == b &&
        t'.subs.map (fun x => (x.id, x.last)) == s'.subs.map (fun (x, _) => (x.id, x.last)) do return none
    if let .event _ := q then woken := woken + a.length
    t := t'; s := s'
  return some woken

/-- A stream mutant the randomized check must catch: one labelled with a
statement. The others are caught by the stream vectors alone. -/
def StreamMutant.checked (label : String) : Bool := label.startsWith "stream_"

def main (args : List String) : IO UInt32 := do
  let seed := (args.head?.bind String.toNat?).getD 1
  let mut gen : StdGen × Nat := (mkStdGen seed, 0)
  -- Enough that the rarest mutants are caught several times on each seed:
  -- the report's last line says how close a run came to missing one.
  let histories := ((args.drop 1).head?.bind String.toNat?).getD 1000
  let mut reads := 0
  let mut served := 0
  let mut stored := 0
  let mut real := 0
  let mut disagree := 0
  let mut first : Option String := none
  -- Only the mutants that differ on a policy that loads, on the histories built.
  let mutants := mutants.filter fun (l, _) => !vectorOnlyMutants.contains l
  let mut caught : List (Nat × List String) := mutants.map fun _ => (0, [])
  let mut cacheCaught : List Nat := cacheMutants.map fun _ => 0
  let mut holdCaught : List (Nat × List String) := holdMutants.map fun _ => (0, [])
  let mut factCaught : List (Nat × List String) := factMutants.map fun _ => (0, [])
  let mut factCount := 0
  let mut factServed := 0
  let mut holdGen : StdGen × Nat := (mkStdGen (seed + 7919), 0)
  let mut streamGen : StdGen × Nat := (mkStdGen (seed + 15485863), 0)
  let mut streamCaught : List (Nat × List String) := streamMutants.map fun _ => (0, [])
  let mut subscriptions := 0
  let mut streamAnswers := 0
  let mut endGen : StdGen × Nat := (mkStdGen (seed + 104729), 0)
  let mut reorderGen : StdGen × Nat := (mkStdGen (seed + 1299709), 0)
  -- `returns_indistinguishable`: reordered rules added, the pairs whose
  -- hypothesis fails at the rules' own descendants, and the bound reads
  -- whose correspondences tell a pair apart.
  let mut reordered := 0
  -- jinaga-spec#104: the policy's rules rewritten, the rules whose feeds in
  -- written order change, and the reads checked.
  let mut rewrittenRules := 0
  let mut writtenFeedsChanged := 0
  let mut rewriteReads := 0
  let mut pairsDistinguished := 0
  let mut readsDistinguished := 0
  let mut held := 0
  let mut holds := 0
  let mut requests := 0
  let mut notFresh := 0
  let mut notClosed := 0
  -- `confirms_eq_yields`: on bound proofs, the check is `Proof.yields`.
  let mut confirmDisagree := 0
  -- Bound proofs no rule matches, which every read refuses.
  let mut unmatched := 0
  -- How often `reorderChecked` refuses a pinned specification, so the check
  -- reads it in written order.
  let mut pinned := 0
  -- The histories whose rules meet `admits_local`'s hypotheses, and the reads it is checked on.
  let mut localHistories := 0
  let mut localReads := 0
  let mut factLocalReads := 0
  let mut fallback := 0
  for hi in [0:histories] do
    -- `Policy.distributes` and `Replicator.readFacts` enumerate each rule's
    -- writings on every call (`Rule.established`), so the families are compared
    -- with them on one history in four; every other check reads `Prepared`.
    let sampled := hi % 4 == 0
    let ((g, hs, rs, rules, toHold, toRefuse, pool), gen') := (do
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
      -- A rule for each of three feeds in four, sharing it with the members
      -- of its last given's group, or one time in ten with everyone; so a
      -- proof's feeds are often covered by different rules, and sometimes
      -- one is not covered. The content read matches whole specifications,
      -- so likewise a rule for the specification and each of its child
      -- specifications, two times in three. Not one with more than
      -- `maxWritten` matches: its writings grow exponentially.
      let mut rules := fixtureRules
      for f in s.feeds do
        if ← chance 3 4 then
          let everyone ← chance 1 10
          if writtenSize f ≤ maxWritten && (feedRule via everyone f).check.isNone then
            rules := rules ++ [feedRule via everyone f]
      for d in s.descendants do
        if ← chance 2 3 then
          let everyone ← chance 1 10
          if writtenSize d ≤ maxWritten && (feedRule via everyone d).check.isNone then
            rules := rules ++ [feedRule via everyone d]
      let memberUsers := extra.filterMap fun m => if m.type == "Member" then m.predecessors.lookup "user" else none
      let memberGroups := extra.filterMap fun m => if m.type == "Member" then m.predecessors.lookup "group" else none
      -- A few proofs, read again and again through the history: often by a
      -- member, of a group with members, for a key the proof includes, or
      -- one it projects.
      let mut pool := []
      for _ in [0:4] do
        let key ← below 8
        let mut givens ← genGivens s g key
        let admitted := (g.filter fun f => f.type == givenType && (groupOf f).any memberGroups.contains).map (·.id)
        if !givens.isEmpty && !admitted.isEmpty && (← chance 2 3) then givens := givens.set 0 (← pick admitted)
        let p : Proof := { spec := s, givens }
        let yielded := (p.spec.descendants.flatMap fun d => (d.read g (d.bindGivens givens)).flatten).filterMap id
        -- The keys a projected label that is not an input binds.
        let included := includedFacts p g
        let key ← if !included.isEmpty && (← chance 1 2) then pick included
          else if !yielded.isEmpty && (← chance 2 3) then pick yielded else pure key
        let user ← if !memberUsers.isEmpty && (← chance 2 3) then some <$> pick memberUsers else genUser
        pool := (user, key, p) :: pool
      let hs ← genHistory (← genOrder g extra) pool
      -- The cases `genEndings` may end the history with, from the pool.
      let P := policyOf rules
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
      return (g, hs, rs, rules, toHold, toRefuse, pool) : Gen (Graph × List Request ×
        List (Option User × FactId × Proof) × List Rule × List (FactId × Proof × FactId) ×
        List (Option User × FactId × Proof × List Fact) × List (Option User × FactId × Proof))).run gen
    gen := gen'
    -- The last random rule, written again in another order.
    let mut pairs := fixturePairs
    let mut rules := rules
    if let some R := (rules.drop fixtureRules.length).getLast? then
      let (s', reorderGen') := (reorderSpecification R.share).run reorderGen
      reorderGen := reorderGen'
      let R' := { R with share := s' }
      if !(s' == R.share) && R'.check.isNone then
        reordered := reordered + 1
        if pairHolds R R' then
          pairs := pairs ++ [(rules.length - 1, rules.length)]
          rules := rules ++ [R']
        else pairsDistinguished := pairsDistinguished + 1
    let policy := policyOf rules
    -- Every policy loads (`Policy.check`, jinaga-spec#101): the generator
    -- keeps only the rules the loader accepts, and the fixture's all are.
    if let some (i, e) := policy.check then
      throw <| IO.userError s!"the loader refuses rule {i} ({repr e}):\n{(rules[i]?.map (describeSpecification ·.share)).getD ""}"
    -- So every key specification a read runs is well formed: the mutant that
    -- skips that check is equivalent here (`refusedPolicyMutants`).
    unless rules.all (·.share.descendants.all (·.isKeyRunnable)) do
      throw <| IO.userError "a loaded rule has a key specification that is not well formed"
    unless rules.all (·.userBound) do
      throw <| IO.userError "a loaded rule has a user query that is not bound"
    -- Every rule written again, its unknowns renamed and in another order
    -- (`rewriteSpecification`): the same normal form (`normalize_rewrites`),
    -- the rewrite theorems' hypothesis.
    let mut rewritten := []
    for R in rules do
      let (s', reorderGen') := (rewriteSpecification R.share).run reorderGen
      reorderGen := reorderGen'
      let R' := { R with share := s' }
      unless R'.share.normalize == R.share.normalize do
        throw <| IO.userError s!"rewriteSpecification changed a rule's normal form:\n{describeSpecification R.share}"
      if !(s' == R.share) then
        rewrittenRules := rewrittenRules + 1
        if !(R'.share.feeds == R.share.feeds) then writtenFeedsChanged := writtenFeedsChanged + 1
      rewritten := rewritten ++ [R']
    let policy' := policyOf rewritten
    -- Only the copies that the batch admits, on the store the history ends with.
    let last := (Replicator.run policy (hs.filterMap Request.event?)).store
    let toRefuse := toRefuse.filter fun (u, key, p, B) =>
      u.any fun u => !policy.admits last u key p && policy.admits (last ++ B) u key p
    let (ending, endGen') := (genEndings toHold toRefuse).run endGen
    let ((withFixture, _), endGen') := (do return (← chance 1 2, ())).run endGen'
    endGen := endGen'
    -- Half the histories end with the fixture, and read its proofs at the end.
    let hs := hs ++ ending ++ (if withFixture then fixture else [])
    let rs := if withFixture then rs ++ fixtureReads else rs
    let evs := hs.filterMap Request.event?
    -- The fact reads: each reader and proof of the reads once, again with
    -- the projection's components as facts, fields and hashes in turn, and
    -- the fixture's.
    let factReads := (rs.map fun (u, _, p) => (u, p)).foldl (fun acc (u, p) =>
      if acc.any fun (v, q) => v == u && q.givens == p.givens then acc else acc ++ [(u, p)]) []
    let factReads := factReads ++ factReads.map (fun (u, p) => (u, { p with spec := { p.spec with
      projection := withFieldsAndHashes p.spec.projection } })) ++ (if withFixture then factFixtureReads else [])
    -- `Proof.bound`, once per specification: every mutant asks it on every read.
    let asked := rs.map (·.2.2) ++ factReads.map (·.2) ++
      hs.filterMap fun | .read _ _ p | .hold _ _ p _ => some p | _ => none
    let specs := (asked.map (·.spec)).foldl (fun ss s => if ss.contains s then ss else ss ++ [s]) []
    let memo := specs.map fun s => (s, isWellFormedDeep s && isConnectedDeep s && isRootedDeep s)
    let bound := boundWith memo
    -- The correspondences of the proofs' descendants and feeds, once (`Prepared`).
    let k := Prepared.of policy specs (memo := true)
    -- The rewritten policy, prepared on its own, so each rule's feeds are
    -- computed once (`Corr.rules`).
    let k' := Prepared.of policy' specs
    requests := requests + hs.length
    let mut before := Replicator.empty
    for e in evs do
      if let .save B := e then
        if !isFresh before.store B then notFresh := notFresh + 1
        if !isClosed before.store B then notClosed := notClosed + 1
      before := before.step policy e
    unless cacheFamilyAgrees k hs bound do
      throw <| IO.userError "the cache mutant family differs from Cached.step"
    let expected := readAnswers policy hs
    unless (cacheViolations {} k hs expected bound).isEmpty do
      real := real + 1
      if first.isNone then first := some s!"cached_read: {hs.length} requests"
    cacheCaught := (cacheCaught.zip cacheMutants).map fun (n, (_, m)) =>
      if (cacheViolations m k hs expected bound).isEmpty then n else n + 1
    let (hhs, holdGen') := (genHolds hs).run holdGen
    holdGen := holdGen'
    holds := holds + (hhs.filter fun | .hold .. => true | _ => false).length
    match holdFamilyAgrees k hhs bound with
    | none => throw <| IO.userError "the hold mutant family differs from Holding.step"
    | some n => held := held + n
    let hv := holdViolations {} k hhs bound
    unless hv.isEmpty do
      real := real + 1
      if first.isNone then first := some s!"{hv}: {hhs.length} requests with holds"
    holdCaught := (holdCaught.zip holdMutants).map fun ((n, by_), (_, mu)) =>
      let v := holdViolations mu k hhs bound
      if v.isEmpty then (n, by_) else (n + 1, (by_ ++ v).eraseDups)
    -- The feed endpoint's streams: every user, and one time in eight an
    -- anonymous reader, subscribing to the feeds of the pool's proofs.
    let subs := pool.flatMap fun (_, _, p) => users.flatMap fun u => p.feeds.map (u, ·)
    let (shs, streamGen') := (genStreams hs subs).run streamGen
    streamGen := streamGen'
    let shs := if withFixture then shs ++ fixtureStream else shs
    subscriptions := subscriptions + (shs.filter fun | .subscribe .. => true | _ => false).length
    -- `Streams.step` recomputes every correspondence, so the family is
    -- compared with it on one history in ten; the stream vectors compare it on each.
    if hi % 10 == 0 then
      match streamFamilyAgrees k shs with
      | none => throw <| IO.userError "the stream mutant family differs from Streams.step"
      | some n => streamAnswers := streamAnswers + n
    -- The theorems hold of the policy and of its rewriting; the mutants run
    -- on the rewriting, whose rules are written in an order other than the
    -- one their feeds were drawn from (jinaga-spec#104).
    let sv := streamViolations {} k shs ++ streamViolations {} k' shs
    unless sv.isEmpty do
      real := real + 1
      if first.isNone then first := some s!"{sv.eraseDups}: {shs.length} requests with subscriptions"
    streamCaught := (streamCaught.zip streamMutants).map fun ((n, by_), (label, mu)) =>
      if !StreamMutant.checked label then (n, by_) else
      let v := streamViolations mu k' shs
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
      unless resp == readWith { bound := some bound } policy r user key p (k := k) do
        throw <| IO.userError "the mutant family's read differs from Replicator.read"
      if let .ok _ := resp then served := served + 1
      -- `Proof.yields` agrees with the test library's nested reading.
      if p.yields r.store key != yieldsByReads p r.store key then disagree := disagree + 1
      if let some u := user then
        unless k.admits r.store u key p == policy.admits r.store u key p do
          throw <| IO.userError "the admission family differs from Policy.admits"
        if sampled && ({} : Distribution).distributes k r.store u p != policy.distributes u p r.store then
          throw <| IO.userError "the distribution family differs from Policy.distributes"
        unless k.reactive u p r.store == policy.reactive u p r.store do
          throw <| IO.userError "Prepared.reactive differs from Policy.reactive"
      if b && user.isSome then
        for (i, j) in pairs do
          if !indistinguishableAt k p i j then readsDistinguished := readsDistinguished + 1
      if b then
        if !policy.matches p then unmatched := unmatched + 1
        if p.confirms r.store key != p.yields r.store key then confirmDisagree := confirmDisagree + 1
    reads := reads + rs.length
    stored := stored + r.objects.length
    -- `Policy.distributes_rewrite`, `Policy.shares_rewrite`, `Policy.relevant_rewrite`.
    for (user, p) in factReads do
      if let some u := user then
        rewriteReads := rewriteReads + 1
        unless k'.distributes u p r.store == k.distributes u p r.store && k'.shares p == k.shares p do
          real := real + 1
          if first.isNone then first := some s!"distributes_rewrite: {describeSpecification p.spec}"
    for u in (factReads.filterMap (·.1)).eraseDups do
      unless (tupledFor k' r.store u).mergeSort (· ≤ ·) == (tupledFor k r.store u).mergeSort (· ≤ ·) do
        real := real + 1
        if first.isNone then first := some s!"relevant_rewrite: user {u}"
    -- The fact read mutant family with no rule changed is `Replicator.readFacts`.
    for (user, p) in factReads do
      let resp := readFactsWith {} k r user p bound
      if sampled && (r.readFacts policy user p).key != resp.key then
        throw <| IO.userError "the fact read mutant family differs from Replicator.readFacts"
      if let .results _ := resp then factServed := factServed + 1
    factCount := factCount + factReads.length
    let record := servedBy k r factReads bound
    let fv := factViolations {} k r factReads bound record
    unless fv.isEmpty do
      real := real + 1
      if first.isNone then first := some s!"{fv}: fact reads on {g.length} facts"
    -- `readFacts_local`, `feed_local` and `load_local` (`factLocalViolations`),
    -- on one history in four: each reader's pairs of stores are built again.
    if sampled then
      let (n, lv) := factLocalViolations k r.store factReads bound
      factLocalReads := factLocalReads + n
      unless lv.isEmpty do
        real := real + 1
        if first.isNone then first := some s!"{lv}: fact reads on {g.length} facts"
    factCaught := (factCaught.zip factMutants).map fun ((n, by_), (_, mu)) =>
      let v := factViolations mu k r factReads bound record
      if v.isEmpty then (n, by_) else (n + 1, (by_ ++ v).eraseDups)
    -- `admits_local`, on every history: its policy loads.
    let stores := localStores k r.store rs bound
    if stores.any (·.isSome) then localHistories := localHistories + 1
    localReads := localReads + (stores.filter (·.isSome)).length
    let v := violations {} k evs rs bound pairs stores
    unless v.isEmpty do
      real := real + 1
      if first.isNone then first := some s!"{v}: {g.length} facts, {evs.length} events"
    caught := (caught.zip mutants).map fun ((n, by_), (_, mu)) =>
      let v := violations mu k evs rs bound pairs stores
      if v.isEmpty then (n, by_) else (n + 1, (by_ ++ v).eraseDups)
  IO.println s!"histories {histories}, requests {requests}, batches not fresh {notFresh}, not closed {notClosed}, objects stored {stored}, reads {reads}, served {served}"
  IO.println s!"real handlers: {real} histories break a statement; yields disagrees with readsOf on {disagree} reads, confirms with yields on {confirmDisagree} bound reads; bound reads no rule matches {unmatched}; served {served}"
  IO.println s!"pinned specifications {pinned}, read in written order (reorderChecked refuses) {fallback}"
  IO.println s!"rules written again in another order {reordered}, told apart from the original by their own correspondences {pairsDistinguished}; bound reads whose correspondences tell a pair apart {readsDistinguished}"
  IO.println s!"rules written again, renamed and in another order, every rule of each policy {rewrittenRules}, their feeds in written order changed {writtenFeedsChanged}; fact reads checked the same under the rewritten policy {rewriteReads}"
  IO.println s!"admits_local: checked on {localReads} of {reads} reads, in {localHistories} of {histories} histories, each policy loaded (Policy.check)"
  for ((label, _), (n, by_)) in mutants.zip caught do
    IO.println s!"  mutant \"{label}\": caught on {n} of {histories} histories, by {by_.mergeSort (· ≤ ·)}"
  IO.println s!"fact reads {factCount}, served {factServed}"
  IO.println s!"readFacts_local, feed_local, load_local: checked on {factLocalReads} fact reads, in the histories sampled"
  for ((label, _), (n, by_)) in factMutants.zip factCaught do
    IO.println s!"  fact read mutant \"{label}\": caught on {n} of {histories} histories, by {by_.mergeSort (· ≤ ·)}"
  for ((label, _), n) in cacheMutants.zip cacheCaught do
    IO.println s!"  cache mutant \"{label}\": caught on {n} of {histories} histories, by cached_read"
  IO.println s!"histories with holds {histories}: holds {holds}, held {held}"
  for ((label, _), (n, by_)) in holdMutants.zip holdCaught do
    IO.println s!"  hold mutant \"{label}\": caught on {n} of {histories} histories, by {by_.mergeSort (· ≤ ·)}"
  IO.println s!"streams: subscriptions {subscriptions}; answers to woken streams, in the histories compared with Streams.step, {streamAnswers}"
  for ((label, _), (n, by_)) in streamMutants.zip streamCaught do
    if StreamMutant.checked label then
      IO.println s!"  stream mutant \"{label}\": caught on {n} of {histories} histories, by {by_.mergeSort (· ≤ ·)}"
  -- A mutant caught on `n` of these histories would be missed by another
  -- `histories` from the same generator with chance about e^-n, so a change
  -- to the generator that makes one rarer shows here before it turns red.
  let counts := (mutants.zip caught).map (fun ((l, _), (n, _)) => (n, l)) ++
    (cacheMutants.zip cacheCaught).map (fun ((l, _), n) => (n, l)) ++
    (holdMutants.zip holdCaught).map (fun ((l, _), (n, _)) => (n, l)) ++
    (factMutants.zip factCaught).map (fun ((l, _), (n, _)) => (n, l)) ++
    ((streamMutants.zip streamCaught).filter (StreamMutant.checked ·.1.1)).map (fun ((l, _), (n, _)) => (n, l))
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
    let factNamed := (factCaught.zip factMutants).all fun ((_, by_), (label, _)) => by_.any (label.startsWith ·)
    let streamNamed := (streamCaught.zip streamMutants).all fun ((_, by_), (label, _)) =>
      !StreamMutant.checked label || by_.any (label.startsWith ·)
    return if named && holdNamed && factNamed && streamNamed && cacheCaught.all (· > 0) then 0 else 1
