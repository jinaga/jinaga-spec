import JinagaSpec.Serve
import JinagaSpec.ContentCache

/-!
# What wakes a feed's stream (jinaga-spec#102)

A replica subscribes to a feed and keeps the stream open: the replicator
answers at once (`Replicator.feed`, `Serve.lean`), then answers again each time
a saved batch wakes the stream. `Replicator.feed` decides each page on the
store at the time of the page, so what matters is which batches wake it.

A page reads the store in two places: the feed's tuples
(`Specification.tuples`), and, for each rule whose feeds correspond to the
feed, the rule's user query under the assignment that correspondence fixes
(`Rule.covers`, through `Rule.names`). Which correspondences there are reads
no store: it is the canonical form of the feed and of the rule's feeds. So a
batch wakes the stream (`Policy.wakesFeed`) when

* it may change the tuples (`Proof.tuplesMayChange`): one of the feed's givens
  arrives in it (jinaga-server's anchor listeners, jinaga/jinaga.js#129), or
  an inverse of the feed, projecting every unknown (`Specification.tupleSpec`),
  has a candidate (`candidates`, `Reorder.lean`); or
* it may change whether a rule names the reader: some user query the feed
  endpoint runs for the feed (`Policy.feedUserProofs`) has a candidate row
  naming the reader (`Proof.mayChange`, `ContentCache.lean`, the cache's own
  test). A candidate of a negative existential condition is one, so a
  membership's removal wakes the stream, and its restore does too. No user
  query names an anonymous reader, so only the tuples wake its stream.

A feed that is not bound (`Proof.feedBound`: well formed, connected, the right
number of givens) is answered 400 on every store (`Replicator.feed`), so no
batch wakes its stream. A bound feed's `tupleSpec` is well formed
(`isWellFormed_tupleSpec`), which the inverses' theorems ask.

A woken stream answers `Replicator.feed` on the store with the batch: the
same distribution check as every page, so waking is never a way around it.
`Proofs/Wake.lean` proves that a batch that would change a page wakes the
stream (`feed_wakes`), that every answer a stream sends is the feed endpoint's
on the store at that moment (`stream_served`), so T1 holds of it
(`stream_relevant`), and that after any history every open stream's last
answer is the page the feed endpoint gives now (`stream_current`).

This replaces the lifted user query of jinaga.js's intersected feeds
(`intersectForSubscribe`), which jinaga-server served with no distribution
check (jinaga-spec#93): the stream wakes on the same facts, and every page it
sends is checked.

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-- `s`, projecting every unknown: its rows are the tuples of a page of `s`
(`Specification.tuples`), each with its unknowns' facts in order. -/
def Specification.tupleSpec (s : Specification) : Specification :=
  { s with projection := .composite (s.matchList.map fun m => .fact m.unknown.name m.unknown.name) }

/-- The user queries the feed endpoint runs for the feed `f`: each rule's,
under each assignment by which it may cover `f`: `Rule.assignments`, the
list `Rule.covers` iterates, over the rule's established feeds, one of each
class of the feeds of every writing of the rule that connects them
(`Rule.established`), not only the order it is written in. -/
def Policy.feedUserProofs (P : Policy) (f : Proof) : List Proof :=
  P.rules.flatMap fun R => (R.assignments f).filterMap R.userProof

/-- Saving the fresh batch `B` onto `g` may change the feed's tuples: one of
its givens arrives in `B`, or some inverse of it, reordered to start at a
fact of `B`, has a candidate row. -/
def Proof.tuplesMayChange (f : Proof) (g : Graph) (B : List Fact) : Bool :=
  let s := f.spec.tupleSpec
  let env := f.spec.bindGivens f.givens
  B.any (fun b => s.given.any (env ·.name == some b.id)) || !(candidates s env g B).isEmpty

/-- Saving the fresh batch `B` onto `g` wakes `u`'s stream of the feed `f`:
the feed is bound, and the batch may change its tuples, or whether some rule
whose feeds correspond to `f` names `u`. -/
def Policy.wakesFeed (P : Policy) (g : Graph) (B : List Fact) (u : Option User) (f : Proof) : Bool :=
  f.feedBound && (f.tuplesMayChange g B || (P.feedUserProofs f).any fun q => u.any (q.mayChange g B))

/-- An open stream: the `id`-th request, `user` (a user, or `none` for an
anonymous reader) subscribing to the feed `feed`, and the last answer sent. -/
structure Subscription where
  id : Nat
  user : Option User
  feed : Proof
  last : FeedResponse

/-- An event, or a subscription to a feed. -/
inductive StreamRequest where
  | event (e : Event)
  | subscribe (user : Option User) (f : Proof)

/-- The feed endpoint's streams: the replicator, the open streams, and the
requests handled. -/
structure Streams where
  replicator : Replicator
  subs : List Subscription := []
  count : Nat := 0

def Streams.empty : Streams := { replicator := .empty }

/-- A request, and the answers it sends: a subscription is answered at once
and stays open, whatever the answer (a reader the rules refuse now may be
named later); a save the store accepts answers each stream it wakes with the
page on the store that holds the batch. -/
def Streams.step (P : Policy) (s : Streams) : StreamRequest → Streams × List (Subscription × FeedResponse)
  | .event (.save B) =>
    let r := s.replicator.step P (.save B)
    let D := s.replicator.store.newIn B
    if s.replicator.store.accepts D then
      let woken (x : Subscription) := P.wakesFeed s.replicator.store D x.user x.feed
      let answer (x : Subscription) := r.feed P x.user x.feed
      let subs := s.subs.map fun x => if woken x then { x with last := answer x } else x
      ({ s with replicator := r, subs, count := s.count + 1 },
        (s.subs.filter woken).map fun x => (x, answer x))
    else ({ s with replicator := r, count := s.count + 1 }, [])
  | .event e => ({ s with replicator := s.replicator.step P e, count := s.count + 1 }, [])
  | .subscribe u f =>
    let x : Subscription := { id := s.count, user := u, feed := f, last := s.replicator.feed P u f }
    ({ s with subs := s.subs ++ [x], count := s.count + 1 }, [(x, x.last)])

/-- The streams after a history of requests, from an empty replicator. -/
def Streams.run (P : Policy) (hs : List StreamRequest) : Streams :=
  hs.foldl (fun s q => (s.step P q).1) .empty

end JinagaSpec
