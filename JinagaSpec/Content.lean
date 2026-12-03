import JinagaSpec.WellFormed
import JinagaSpec.Reorder
import JinagaSpec.Connected
import JinagaSpec.DistinctLabels
import JinagaSpec.Skeleton

/-!
# Distribution-based content storage

The replicator's content store, from "Distribution-Based Content Storage:
Functional Requirements" (Nov 20, 2026). A content fact names an object by the
hash of its bytes. The object itself is never part of a fact: the replicator
keeps it beside the fact store, indexed by the content fact's own id, the
*content key* (ST-1), never by the content hash.

Two endpoints change or read that index:

* `Replicator.write` (RW-1 to RW-9): store an object under a content key, once
  the writer is authorized to create the fact and the bytes match its hash.
* `Replicator.read` (RR-1 to RR-7): return the object under a content key, once
  the proof is consistent with the distribution rules for the reader and
  includes the content fact (jinaga/jinaga-spec#82).

What a fact's fields hold and how a writer is authorized are not modelled
here: `Policy` takes each as a parameter, and the theorems
(`Proofs/Content.lean`) hold for every policy. The fact store already models
authorization rules (`Store.lean`). A policy names, for a fact, its content
hash (none if its type is not content-bearing, MD-1); for bytes, their hash;
whether an object fits the declared constraints (MD-2); whether a user may
create a fact; and the distribution rules (RR-3), each a share specification
and a user query (`Rule`). The user queries are specifications, read on the
store with the same engine as every other proof, so a save invalidates a
cached decision exactly as it invalidates any other query
(`ContentCache.lean`).

## The rule (jinaga-spec#82)

A reader may have a fact's content when:

1. **The proof is consistent with the distribution rules.** Its
   specification has at least one feed (`Specification.feeds`: `buildFeeds`
   after `withDistinctLabels`), and every feed has the skeleton
   (`Skeleton.lean`) of some feed of some rule's share specification, and,
   with each of that feed's givens given the fact of the feed's given at the
   same skeleton fact (`assignmentOf`), the rule's user query yields the
   reader, or the rule has none (`Policy.distributes`).
   Different feeds may be covered by different rules. A specification with no
   feeds is refused: there is no vacuous success.
2. **The proof includes the fact.** Some result of the specification, at any
   depth of child specifications, binds to it a projected label whose
   skeleton fact is not an input: not a given, and not an alias (`x = d`) of
   one (`Proof.includes`). The test is on skeleton facts, not labels, because
   an alias names its given's fact.

Skeletons are compared by equality only (`skeletonsEqual`); jinaga.js's
sub-feed relaxation (`skeletonContains`, jinaga/jinaga.js#204) and rule
composition (`canAuthorizeByComposition`) are not modelled.

A read whose decision may still change is held (RR-6): `Policy.reactive`
says when, and `ContentHold.lean` models the hold. Chunked uploads and the
client are out of scope.

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-- An object's bytes. -/
abbrev Bytes := String
/-- A hash of bytes, as stored in a content fact's content hash field. -/
abbrev Hash := String
/-- A user, by the id of their user fact. -/
abbrev User := FactId

/-- A reader's proof: a specification and the given facts it is run with. -/
structure Proof where
  spec : Specification
  givens : List FactId

/-- A distribution rule, `share(share).with(user)`: the feeds of the share
specification may be read by the users its user query projects, run with the
same givens. A rule with no user query shares with everyone. -/
structure Rule where
  share : Specification
  user : Option Specification

/-- What the content store reads from the model and its rules. -/
structure Policy where
  /-- The hash of an object's bytes. Abstract here; in Jinaga, the fact hash's
  digest and encoding applied to the raw bytes (`vectors/content-hash/`). -/
  hash : Bytes → Hash
  /-- The fact's content hash field, if its type is declared content-bearing. -/
  contentHash : Fact → Option Hash
  /-- The object meets the declared size and media-type constraints. -/
  fits : Fact → Bytes → Bool
  /-- The authorization rules let the user create the fact, on this store. -/
  mayCreate : User → Graph → Fact → Bool
  /-- The distribution rules (RR-3). -/
  rules : List Rule

/-! ## Feeds and skeletons -/

/-- The feeds of a specification, as the feeds endpoint builds them:
`buildFeeds`, renamed first (`withDistinctLabels`, jinaga/jinaga-spec#71).
A read's feeds and a rule's are built the same way. -/
def Specification.feeds (s : Specification) : List Specification := buildFeeds (withDistinctLabels s)

/-- The facts the proof binds to the feed's givens. A feed keeps the givens it
uses, under their names (`asFeed`; `withDistinctLabels` keeps givens). -/
def Proof.feedGivens (p : Proof) (f : Specification) : List FactId :=
  f.given.filterMap fun l => p.spec.bindGivens p.givens l.name

/-- The feed `f`, run with the facts the proof binds to its givens. -/
def Proof.feedProof (p : Proof) (f : Specification) : Proof := { spec := f, givens := p.feedGivens f }

/-- The proof's feeds, each run with the facts the proof binds to its givens. -/
def Proof.feeds (p : Proof) : List Proof := p.spec.feeds.map p.feedProof

/-- Every given is bound, the specification and each of its child
specifications are well formed, and the specification is connected
(`isConnectedDeep`) (RR-1). A proof that leaves a given unbound says nothing
about which facts its reader can reach. The replicator's checks
(`Proof.confirmsWhere`) are what they check only on well-formed descendants
(`confirmsWhere_eq_yieldsWhere`).
A disconnected proof is refused as every endpoint that takes a specification
refuses one (jinaga/jinaga-server#250, jinaga/jinaga.js#436): its results are
a product, and a replicator's query builders never receive one. No theorem
needs connectedness; refusing more proofs keeps SEC-1 to SEC-6.
`Proof.bound_iff` proves this decides `Proof.Bound`.

`Specification` has no conditions on its givens, so no theorem covers a proof
that has them. A port whose specification type can carry them (jinaga.js's
does) refuses such a proof here too: `bound` in
`ports/typescript/content-store.ts`. -/
def Proof.bound (p : Proof) : Bool :=
  p.givens.length == p.spec.given.length && isWellFormedDeep p.spec && isConnectedDeep p.spec

/-! ## What a proof yields

A specification's results, at any depth of child specifications, are the
results of its descendants (`Specification.descendants`): a child
specification's results under some solution of its parent are the results of
the descendant whose matches go on from the parent's. -/

/-- Running the proof's specification with its givens on `g`, some result
binds a projected label that `sel` selects to `key`, at any depth of child
specifications. -/
def Proof.yieldsWhere (p : Proof) (g : Graph) (key : FactId) (sel : Specification → Name → Bool) : Bool :=
  p.spec.descendants.any fun d => (d.read g (d.bindGivens p.givens)).any fun r =>
    (d.projection.labels.zip r).any fun (l, x) => sel d l && x == some key

/-- The proof yields `key`: some result names it, at any depth (CR-1). What a
rule's user query must yield of the reader. -/
def Proof.yields (p : Proof) (g : Graph) (key : FactId) : Bool := p.yieldsWhere g key fun _ _ => true

/-- The proof includes `key` (RR-4, jinaga-spec#82): some result binds to it
a projected label whose skeleton fact is not an input
(`Specification.isInput`): neither a given, nor an alias of one by its first path
condition. -/
def Proof.includes (p : Proof) (g : Graph) (key : FactId) : Bool := p.yieldsWhere g key fun d l => !d.isInput l

/-! ## Confirming that a proof yields a fact

`Proof.yieldsWhere` reads every result. The replicator need not: it knows
which fact it wants. For each projected label it binds that label to the fact
and asks whether a solution exists (RR-4). A label that is a given is bound
already, so the given must be the fact. A label that is an unknown is pinned
to the fact with the inverse's reserved `pinLabel` (`Candidates.lean`), and
the pinned matches are reordered to start at the pin (`reorderOrSelf`,
`Reorder.lean`), so the read walks from the fact to the givens instead of from
the givens to every result. `confirmsWhere_eq_yieldsWhere`
(`Proofs/Content.lean`) proves the check is `Proof.yieldsWhere` on every proof
whose descendants are well formed. The replicator runs it on each rule's user
query, for the user (`Proof.confirms`), and on the reader's proof, for the
content key (`Proof.confirmsIncludes`). -/

/-- `ms`, with the match whose unknown is `l` pinned to the new fact: it gains
the condition `l = __f`, and keeps its own conditions. -/
def pinUnknown (l : Name) (ms : List Match) : List Match :=
  ms.map fun m => if m.unknown.name == l then .mk m.unknown (pinCondition :: m.conditions) else m

/-- `d`, with the unknown `u` pinned to the new fact, given as `pinLabel`, and
projected: its solutions are those of `d` that bind `u` to the new fact. -/
def Specification.pinResult (d : Specification) (u : Label) : Specification :=
  { given := d.given ++ [{ name := pinLabel, type := u.type }], matchList := pinUnknown u.name d.matchList,
    projection := .fact u.name }

/-- Some solution of `d`'s matches from `env` binds the label `l` to `key`.
If `l` is one of the matches' unknowns, pin it to `key` and look for a
solution, reading from the pin. Otherwise the matches do not bind `l`, so it
is as `env` binds it (a given), and any solution will do. -/
def Specification.bindsResult (d : Specification) (g : Graph) (env : Env) (key : FactId) (l : Name) : Bool :=
  match d.matchList.find? (·.unknown.name == l) with
  | some m => !((reorderOrSelf (d.pinResult m.unknown)).evaluate g (env.bind pinLabel key)).isEmpty
  | none => env l == some key && !(evalMatches g env d.matchList).isEmpty

/-- Some descendant of the proof's specification, with every given held, has
a projected label that `sel` selects and some solution binds to `key`. -/
def Proof.confirmsWhere (p : Proof) (g : Graph) (key : FactId) (sel : Specification → Name → Bool) : Bool :=
  p.spec.descendants.any fun d =>
    let env := d.bindGivens p.givens
    d.given.all (g.has env) && (d.projection.labels.filter (sel d)).any (d.bindsResult g env key)

/-- The check of `Proof.yields`, which the replicator runs on a rule's user
query (`confirms_eq_yields`). -/
def Proof.confirms (p : Proof) (g : Graph) (key : FactId) : Bool := p.confirmsWhere g key fun _ _ => true

/-- The check of `Proof.includes`, which the replicator runs on the reader's
proof (`confirmsIncludes_eq_includes`). -/
def Proof.confirmsIncludes (p : Proof) (g : Graph) (key : FactId) : Bool :=
  p.confirmsWhere g key fun d l => !d.isInput l

/-! ## The distribution rules -/

/-- The ways the rule `R` may cover the feed `f`: each feed `f'` of its share
specification whose skeleton equals `f`'s (`skeletonsEqual`), with the
assignment of `f`'s given facts to `f'`'s givens that the equal skeletons fix
(`assignmentOf`): each given of `f'` takes the fact of `f`'s given at the same
fact index. -/
def Rule.matchesOf (R : Rule) (f : Proof) : List (Specification × List (Nat × FactId)) :=
  R.share.feeds.filterMap fun f' =>
    if skeletonsEqual (skeletonOf f') (skeletonOf f.spec) then
      (assignmentOf f.givens (skeletonOf f') (skeletonOf f.spec)).map (f', ·)
    else none

/-- The rule's user query, run with the facts the assignment `a` gives the
feed `f'`'s givens, as the share specification's givens of the same names; none
if the rule has no user query, or `f'` does not use one of its givens. -/
def Rule.userProof (R : Rule) (f' : Specification) (a : List (Nat × FactId)) : Option Proof :=
  R.user.bind fun q => (R.share.given.mapM fun l => (f'.given.findIdx? (·.name == l.name)).bind (List.lookup · a)).map
    fun givens => { spec := q, givens }

/-- The rule `R` covers the feed `f` for `u` on `g`: some feed of its share
specification has `f`'s skeleton, and, with the assignment of `f`'s facts to
its givens that the equal skeletons fix (`assignmentOf`), the rule shares
with everyone, or its user query yields `u`. The
replicator checks that with `Proof.confirms` on a bound user query (it is
`Proof.yields` there, `confirms_eq_yields`); one that is not bound counts for
nothing. -/
def Rule.covers (R : Rule) (u : User) (f : Proof) (g : Graph) : Bool :=
  (R.matchesOf f).any fun (f', a) => R.user.isNone || (R.userProof f' a).any fun q => q.bound && q.confirms g u

/-- Some feed of the rule's share specification has the skeleton of `f`: the
shape test, which reads no graph. -/
def Rule.shares (R : Rule) (f : Specification) : Bool :=
  R.share.feeds.any fun f' => skeletonsEqual (skeletonOf f') (skeletonOf f)

/-- The proof has a feed, and every feed has the skeleton of some rule's feed:
the shape test, which reads no graph. A read that fails it is refused on
every store (`denied_final`, `readFacts_final`). -/
def Policy.shares (P : Policy) (p : Proof) : Bool :=
  !p.feeds.isEmpty && p.feeds.all fun f => P.rules.any (·.shares f.spec)

/-- The distribution rules let `u` run the proof on `g`: it has a feed, and
some rule covers each one; different feeds may be covered by different rules.
A specification with no feeds is refused. -/
def Policy.distributes (P : Policy) (u : User) (p : Proof) (g : Graph) : Bool :=
  !p.feeds.isEmpty && p.feeds.all fun f => P.rules.any (·.covers u f g)

/-- **Reactive** (RR-6): the distribution rules do not let `u` run the proof
on `g` now, but it has a feed, and every feed has the skeleton of some rule's
feed. This is jinaga-server's distinction between `reactive` and `denied`
(`POST /feeds`), derived as the server derives it, not chosen: the state is
`distributes`, read from the givens through the rules' user queries
(`Proof.confirms`), and the shape is `Policy.shares`, which reads no graph.

Every feed, not any: a feed whose skeleton no rule shares can never be
covered, on any store, so a read with one is denied at once (`denied_final`,
`Proofs/ContentHold.lean`), where jinaga-server's shape test, which asks for
any feed, would hold it until it times out. A proof with no feeds is never
distributed, so it is not Reactive either: denied at once. Only the
`distributes` half holds a read: a reader the rules admit whose proof does
not include the key is refused at once (RR-5), as by `read`. -/
def Policy.reactive (P : Policy) (u : User) (p : Proof) (g : Graph) : Bool :=
  !P.distributes u p g && P.shares p

/-- The distribution rules let `u` run the proof, and it includes `key`. -/
def Policy.admits (P : Policy) (g : Graph) (u : User) (key : FactId) (p : Proof) : Bool :=
  P.distributes u p g && p.includes g key

/-- The replicator's state: the fact store, and the objects by content key. -/
structure Replicator where
  store : Graph
  objects : List (FactId × Bytes)

def Replicator.empty : Replicator := { store := [], objects := [] }

/-- An endpoint's answer. -/
inductive Response where
  /-- 200, with the object. -/
  | ok (o : Bytes)
  /-- 201: stored. -/
  | stored
  /-- 200: the same key was already stored (RW-8). -/
  | alreadyStored
  /-- 400: the proof is not bound (RR-1, `Proof.bound`). -/
  | badRequest
  /-- 401: no valid token (RR-2). -/
  | unauthenticated
  /-- 403 (RW-4, RR-5). -/
  | forbidden
  /-- 404 `not_uploaded`: authorized, but no object is stored (RR-7). -/
  | notUploaded
  /-- The content fact is not in the store, and the request did not carry it
  (RW-2). -/
  | factMissing
  /-- 422: not a content-bearing type (RW-3), or the bytes do not match the
  content hash (RW-5). -/
  | unprocessable
  /-- 413: the object breaks the declared constraints (RW-6). -/
  | tooLarge
  /-- 409, with Retry-After: a held read still Reactive at its deadline (RR-6). -/
  | undecided
deriving DecidableEq, Repr

/-- `PUT /content/{key}`: store `o` under `key`. The user is the one behind the
token, if it is valid. The writer must be authorized to create the fact
(RW-4), and the bytes must hash to the fact's content hash (RW-5), before
anything is stored. A repeat upload leaves the stored object in place (RW-8).

The writer is checked as soon as the fact is found, so a writer who may not
create it learns only that it is in the store (which naming its key implies
they know), not whether its type is content-bearing or an object is stored.
Only the fact being missing (RW-2) is answered first: there is no fact to
authorize.

The constraints (RW-6) are checked before the hash (RW-5): an oversized stream
is aborted with 413 before all of it has arrived, so before its hash is known.
Bytes that are both too large and mismatched get 413. -/
def Replicator.write (P : Policy) (r : Replicator) (user : Option User) (key : FactId) (o : Bytes) :
    Replicator × Response :=
  match user with
  | none => (r, .unauthenticated)
  | some u =>
    match r.store.factOf key with
    | none => (r, .factMissing)
    | some f =>
      if !P.mayCreate u r.store f then (r, .forbidden)
      else match P.contentHash f with
      | none => (r, .unprocessable)
      | some h =>
        if !P.fits f o then (r, .tooLarge)
        else if P.hash o != h then (r, .unprocessable)
        else match r.objects.lookup key with
          | some _ => (r, .alreadyStored)
          | none => ({ r with objects := (key, o) :: r.objects }, .stored)

/-- `POST /content/{key}/read`: the object under `key`, if the distribution
rules cover every feed of the proof for the user and the proof includes the
content fact (RR-3, RR-4), which `Proof.confirmsIncludes` checks by binding
the fact to each projected label whose skeleton fact is not an input.
Otherwise 403, whether or not an object is stored (RR-5). The object is looked
up by its content key alone (ST-1). The bytes are not hashed again: `write`
verified them. -/
def Replicator.read (P : Policy) (r : Replicator) (user : Option User) (key : FactId) (p : Proof) :
    Response :=
  match user with
  | none => .unauthenticated
  | some u =>
    if !p.bound then .badRequest
    else if !(P.distributes u p r.store && p.confirmsIncludes r.store key) then .forbidden
    else match r.objects.lookup key with
      | none => .notUploaded
      | some o => .ok o

/-- The batch `B` is new to `g`: no fact of `g` has the id of a fact of `B`,
or names one as a predecessor (`Fresh`, `Proofs/Fresh.lean`; `isFresh_iff`). -/
def isFresh (g : Graph) (B : List Fact) : Bool :=
  B.all fun b => g.all fun x => x.id != b.id && x.predecessors.all (·.2 != b.id)

/-- Every predecessor a fact of `B` names is a fact of `g` or of `B`. So
`isClosed [] g` says the store `g` holds every predecessor of each fact it
holds (`isClosed_iff`). -/
def isClosed (g : Graph) (B : List Fact) : Bool :=
  B.all fun b => b.predecessors.all fun p => (g ++ B).any (·.id == p.2)

/-- A save stores the batch `B` on `g` only if it is fresh and closed. -/
def Graph.accepts (g : Graph) (B : List Fact) : Bool := isFresh g B && isClosed g B

/-- What changes the replicator's state: a batch of facts saved through the
normal path, or an upload. A read changes nothing. A batch is stored only if it
is fresh and names no predecessor outside the store and the batch, and is
otherwise ignored. So the store holds every predecessor of each fact it holds
(`Replicator.run_closed`), and a batch from which a real replicator has
dropped the facts it already stores is fresh (`Closed.fresh_new`). The fact
store's own authorization is not modelled, so the theorems hold against every
store. -/
inductive Event where
  | save (B : List Fact)
  | write (user : Option User) (key : FactId) (o : Bytes)

def Replicator.step (P : Policy) (r : Replicator) : Event → Replicator
  | .save B => if r.store.accepts B then { r with store := r.store ++ B } else r
  | .write u key o => (r.write P u key o).1

/-- The state after a history of events, from an empty replicator. -/
def Replicator.run (P : Policy) (evs : List Event) : Replicator :=
  evs.foldl (Replicator.step P) .empty

end JinagaSpec
