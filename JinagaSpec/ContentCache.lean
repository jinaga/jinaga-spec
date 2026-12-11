import JinagaSpec.Content
import JinagaSpec.Reorder

/-!
# Caching read decisions (NF-2)

The replicator SHOULD cache proof results per user, specification and givens
(NF-2), and any saved fact that could change a result MUST invalidate the
entry. `Cached` is the replicator of `Content.lean` with a cache of
`Policy.admits` decisions, keyed by reader (a user, or anonymous), proof and
content key.

A decision is `P.admits g u key p`, and it reads the store only through
proofs: for each way some rule's share specification matches the proof
(`Rule.contentMatches`), the rule's user query, run for the user
(`Rule.userProof`), and the rule's own specification, run for the content key
(`Specification.keyProof`). Which rule specifications match the proof reads no
store. So the inverse candidates of `Reorder.lean`, which find every result
a fresh batch adds or removes, also find every decision it may change: a save
of a fresh batch `B` onto `g` drops an entry when, for some rule's key proof
and the content key, or for some user query and the user, some descendant has
a candidate row naming that fact (`Proof.mayChange`). The candidates include those of negative existential
conditions, so a revocation invalidates, and of conditions nested under them,
so a restore does too.

A read with a proof that is not bound is answered as `Replicator.read`
answers it, and nothing is cached. An anonymous reader's decisions are cached
under `none`; no user query can change one (`Rule.names_none`). Otherwise the decision is
taken from the cache, or computed on the store and cached. Reads change the
state, so a history (`Request`) holds reads as well as events.

`Proofs/ContentCache.lean` proves that the cache never changes an answer
(`cached_read`), so T4 holds at the moment of every read, cached or not
(`cached_read_returned`): the pointwise form of SEC-7.

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-! ## Comparing proofs -/

/-- The same specification, run with the same givens. -/
def Proof.beq (p q : Proof) : Bool :=
  p.spec.given == q.spec.given && Match.beqList p.spec.matchList q.spec.matchList &&
    Projection.beq p.spec.projection q.spec.projection && p.givens == q.givens

/-! ## Invalidation -/

/-- Saving the fresh batch `B` onto `g` may change whether the proof yields
`k`: for some descendant of its specification, some candidate row (`candidates`,
`Reorder.lean`) names `k`. Asked of each rule's key proof for the content key,
and of each user query for the user. -/
def Proof.mayChange (p : Proof) (g : Graph) (B : List Fact) (k : FactId) : Bool :=
  p.spec.descendants.any fun d => (candidates d (d.bindGivens p.givens) g B).any (·.contains (some k))

/-- A cached decision: whether the rules admit `user` reading `key` with
`proof`. -/
structure Entry where
  user : Option User
  proof : Proof
  key : FactId
  admitted : Bool

/-- The user queries the content decision runs: for each rule and each way it
matches the proof. -/
def Policy.userProofs (P : Policy) (p : Proof) : List Proof :=
  P.rules.flatMap fun R => (R.contentMatches p).filterMap fun (_, a) => R.userProof a

/-- The rules' own specifications the content decision runs: for each rule and
each way it matches the proof. -/
def Policy.keyProofs (P : Policy) (p : Proof) : List Proof :=
  P.rules.flatMap fun R => (R.contentMatches p).filterMap fun (d, a) => d.keyProof a

/-- Saving the fresh batch `B` onto `g` may change the entry's decision: it may
change whether a key proof yields the key, or whether a user query yields the
user. -/
def Policy.invalidates (P : Policy) (g : Graph) (B : List Fact) (e : Entry) : Bool :=
  (P.keyProofs e.proof).any (·.mayChange g B e.key) || (P.userProofs e.proof).any fun q => e.user.any (q.mayChange g B)

/-! ## The cached replicator -/

structure Cached where
  replicator : Replicator
  cache : List Entry

def Cached.empty : Cached := { replicator := .empty, cache := [] }

/-- The rules' decision for `u` reading `key` with `p`: cached, or computed on
the store as `Replicator.read` computes it, and cached. -/
def Cached.admits (P : Policy) (c : Cached) (u : Option User) (key : FactId) (p : Proof) : Cached × Bool :=
  match c.cache.find? fun e => e.user == u && e.key == key && e.proof.beq p with
  | some e => (c, e.admitted)
  | none =>
    let a := P.admits c.replicator.store u key p
    ({ c with cache := { user := u, proof := p, key, admitted := a } :: c.cache }, a)

/-- `Replicator.read`, with the decision taken from the cache. -/
def Cached.read (P : Policy) (c : Cached) (u : Option User) (key : FactId) (p : Proof) :
    Cached × Response :=
  if !p.bound then (c, .badRequest)
  else if !P.matches p then (c, .forbidden)
  else
    let (c, a) := c.admits P u key p
    (c, if !a then .refused u (P.matchesNamed p)
      else match c.replicator.objects.lookup key with
        | none => .notUploaded
        | some o => .ok o)

/-- An event or a read, in the order the replicator handles them. A `read` is
answered at once (RR-5). A `hold` is a read that, while Reactive, waits up to
`ticks` ticks for the facts that would admit it (RR-6), and a `tick` is a unit
of time passing; `ContentHold.lean` handles both, and the cache ignores them. -/
inductive Request where
  | event (e : Event)
  | read (user : Option User) (key : FactId) (p : Proof)
  | hold (user : Option User) (key : FactId) (p : Proof) (ticks : Nat)
  | tick

def Request.event? : Request → Option Event
  | .event e => some e
  | _ => none

/-- A save whose new facts the store accepts (`Graph.newIn`, `Graph.accepts`)
drops every entry they may invalidate; a save the store refuses changes nothing.
An upload changes no fact, so no decision. -/
def Cached.step (P : Policy) (c : Cached) : Request → Cached
  | .event (.save B) =>
    { replicator := c.replicator.step P (.save B),
      cache := let D := c.replicator.store.newIn B
        if c.replicator.store.accepts D then c.cache.filter (!P.invalidates c.replicator.store D ·)
        else c.cache }
  | .event e => { c with replicator := c.replicator.step P e }
  | .read u key p => (c.read P u key p).1
  | .hold .. | .tick => c

/-- The state after a history of requests, from an empty replicator and cache. -/
def Cached.run (P : Policy) (hs : List Request) : Cached :=
  hs.foldl (Cached.step P) .empty

end JinagaSpec
