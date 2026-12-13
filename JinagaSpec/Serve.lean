import JinagaSpec.Content

/-!
# Serving feeds and loading facts (jinaga-spec#88)

The smallest model of the two endpoints through which a replica receives
facts:

* `Replicator.feed`: a page of a feed. The request names a feed and the facts
  of its givens (a `Proof` whose specification is the feed). A feed that is
  not bound (`Proof.feedBound`: well formed, connected, the right number of
  givens) is refused with 400 on every store, as `/read` refuses a proof
  (RR-1). Otherwise it is answered with the feed's tuples on the current
  store if some rule covers the feed for the reader (`Rule.covers`,
  `Content.lean`), and refused with 403 if none does. The reader may be
  anonymous (jinaga-spec#118): only a rule with no user query covers a feed
  for it, and it is refused with 401 when none does, if some rule has a feed
  one with it: a token is what it lacks (GraphQL over HTTP's practice for a
  request with no credentials). A feed no rule has is 403 to every reader.
  Bookmarks and paging are left out: a page here is every tuple.
* `Replicator.load`: the facts a replica asks for by id. It returns those
  named by a page served to the same reader, or ancestors of one, and nothing
  else. The record is keyed by the optional reader: a page served to an
  anonymous reader is never loadable by a user, nor a user's by an anonymous
  reader (jinaga-spec#118).

`Session` records the pages served to each reader. `Proofs/Serve.lean` proves
that every fact a page names is relevant to the user (T1, `feed_relevant`),
that `/load` returns only what a page named or an ancestor of it (T2,
`load_served`), that an admitted read returns what the specification reads on
the relevant facts alone (T3, `reads_relevant`), and that a rule's own feeds
are served to every user it names (T7, `feed_own`).

Intersected feeds (jinaga.js's `intersectForSubscribe`, which jinaga-server's
router, as read from its source, serves to their owner with no check) are not
modelled: on the fact read vectors `comments-beside-a-shared-feed` and
`removals-beside-a-shared-feed` they hold facts no rule shares with the
reader, so T1 does not extend to them (jinaga-spec#93, `docs/findings.md`).
`Replicator.feed` decides each page on the store at the time of the page, so
a page asked for after the authorizing fact arrives is served. What asks for
it then is `Wake.lean`: a stream wakes on the batches that may change its
page, the authorizing fact included (jinaga-spec#102).

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-- A feed request's answer. -/
inductive FeedResponse where
  /-- 200, with the feed's tuples. -/
  | page (tuples : List (List FactId))
  /-- 400: the feed is not bound (`Proof.feedBound`). -/
  | badRequest
  /-- 401, with the challenge `WWW-Authenticate: Bearer`: no rule covers the
  feed for an anonymous reader (jinaga-spec#118). -/
  | unauthenticated
  /-- 403: no rule covers the feed for a user. -/
  | forbidden
deriving DecidableEq, Repr

/-- A feed request refused: 401 to an anonymous reader, 403 to a user. -/
def FeedResponse.refused (u : Option User) : FeedResponse :=
  if u.isNone then .unauthenticated else .forbidden

/-- A page of the feed `f`, run with its givens: 400 if it is not bound
(`Proof.feedBound`: what `Replicator.read` checks, but not of the feed's own
feeds); 403 to every reader if no rule has
a feed one with it (`Rule.shares`, which reads no store); its tuples on the
current store, if some rule covers it for the reader (`Rule.covers`);
otherwise 403 to a user and 401 to an anonymous reader. -/
def Replicator.feed (P : Policy) (r : Replicator) (u : Option User) (f : Proof) : FeedResponse :=
  if !f.feedBound then .badRequest
  else if !P.rules.any (·.shares f.spec) then .forbidden
  else if P.rules.any (·.covers u f r.store) then .page (f.spec.tuples r.store (f.spec.bindGivens f.givens))
  else .refused u

/-- The predecessors of the fact `y` names. -/
def Graph.preds (g : Graph) (y : FactId) : List FactId := ((g.factOf y).map fun f => f.predecessors.map (·.2)).getD []

/-- Each fact `ys` names, and each of its predecessors, transitively, on `g`.
Iterated once per fact of `g`, enough to reach every ancestor, each round
without repeats, so a round costs no more than the facts it holds. -/
def Graph.ancestorsOf (g : Graph) (ys : List FactId) : List FactId :=
  (List.range (g.length + 1)).foldl (fun xs _ => (xs ++ xs.flatMap g.preds).eraseDups) ys

/-- The facts named by the pages served, each with the reader it was served
to: a user, or `none` for an anonymous reader. -/
abbrev Served := List (Option User × FactId)

/-- `/load`: the facts of `ids` on the store that a page served to the same
reader `u` named, or ancestors of one. An anonymous reader loads only what
was served anonymously, and a user nothing that was. -/
def Replicator.load (r : Replicator) (served : Served) (u : Option User) (ids : List FactId) : List Fact :=
  let reach := r.store.ancestorsOf ((served.filter (·.1 == u)).map (·.2))
  r.store.filter fun x => ids.contains x.id && reach.contains x.id

/-- The replicator and the pages it has served. -/
structure Session where
  replicator : Replicator
  served : Served := []

/-- Serve a page of `f` to `u`, and record the facts it names. -/
def Session.serve (P : Policy) (s : Session) (u : Option User) (f : Proof) : Session × FeedResponse :=
  match s.replicator.feed P u f with
  | .page ts => ({ s with served := ts.flatten.map (u, ·) ++ s.served }, .page ts)
  | resp => (s, resp)

/-- **The session's duty for `/load`** (jinaga-spec#101): after the store
changes, keep a recorded fact only while some page the session served the
same user, asked for again on the current store, names it. `pages` are the
feed requests the session has served, each with its user. A fact a later fact
removed from every such page, a document deleted or a membership revoked, is
dropped, so the record names only facts tupled for its user now
(`refresh_tupled`), which T6 for `/load` assumes (`load_local`). An
implementation may keep the record otherwise, provided every fact it names is
tupled for its user on the current store. -/
def Session.refresh (P : Policy) (s : Session) (pages : List (Option User × Proof)) : Session :=
  { s with served := s.served.filter fun (u, x) => pages.any fun (v, f) => v == u &&
      match s.replicator.feed P u f with
      | .page ts => ts.any (·.contains x)
      | _ => false }

end JinagaSpec
