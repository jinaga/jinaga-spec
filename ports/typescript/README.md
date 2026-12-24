# TypeScript port

Runs the conformance vectors against the split in a `jinaga.js` checkout:
`splitBeforeFirstSuccessor` (jinaga/jinaga.js#325), each split vector's own
`expected` envelope.

```
npm ci
JINAGA_JS=/path/to/jinaga.js npm run vectors
```

`JINAGA_JS` defaults to `../../../jinaga.js`. The runner imports the source
directly, so it tests whatever is on disk there. Point it at a worktree of an
earlier commit to see which vectors that commit fails.

It changes nothing in `jinaga.js`.

The same command holds each well-formedness vector to its `expected` envelope:
`expected.wellFormed` against the reference and jinaga.js's `wellFormedErrors`,
and `expected.connected` against the reference's `isConnectedDeep` and, on a
well-formed vector, jinaga.js's `detectDisconnectedSpecification`. jinaga.js
connects a vector when that call does not throw. The runner names, in `jinagaRefusesUnusedGiven`, the
vectors jinaga.js is known to refuse because a given is unused
(jinaga/jinaga-spec#60): they are reported, not failed. It names none since
jinaga.js accepts an unused given.

It also holds each `vectors/distinct-labels/` vector to its `expected`
envelope: the reference `withDistinctLabels` (`distinct-labels.ts`) structure
for structure and text for text, and jinaga.js's `withDistinctLabels`
(jinaga/jinaga.js#430) text for text, so that jinaga.js's renaming is the one
`Proofs/DistinctLabels.lean` proves.

## Cascade vectors

```
CASCADE_CORE=/path/to/jinaga-cascade-core npm run cascade
```

Builds each `vectors/cascade/` pipeline through `@jinaga/cascade-core`'s builder,
performs its operations in each of its orders, and compares the output with the
vector's, up to the order of each array. `CASCADE_CORE` defaults to
`../../../jinaga-cascade-core`.

## Feed vectors

```
JINAGA_JS=/path/to/jinaga.js npm run feeds
JINAGA_JS=/path/to/jinaga.js PORT=./feed-builder.ts npm run feeds
```

Reads each `vectors/feeds/` vector's feeds with jinaga.js's `MemoryStore`, as
the replicator serves them, and checks they deliver the vector's facts. Then
checks a `buildFeeds` three ways: its feeds equal the vector's; a replica
holding what they deliver reads the vector's results, child specifications'
at every depth; and they deliver no fact
the vector's feeds withhold, which is deferral. `feed-builder.ts` is the
reference implementation, and must pass all three. It builds the feeds with
the walk (`walkFeeds`, a generator, jinaga-spec#144). The walk yields
`buildFeeds`' feeds in order, enters only a branch that yields a feed, and
builds them only as the caller reads them. It counts the partial feeds it
builds (`counter`), and the runner holds the count to each vector's
`built`. It renames a specification
that repeats a label first (`distinct-labels.ts`, `withDistinctLabels`), and
refuses one whose renaming `well-formed.ts`'s `isConnectedDeep` refuses, and `npm run vectors` holds
that check to each well-formedness vector's `expected.connected`.

Without `PORT`, the runner holds jinaga.js's own `buildFeeds` to the feeds
production serves, not to the feeds cut as written: each vector's
`grantFeeds` (`Specification.feeds` of the
feed form). Its feeds must equal `grantFeeds`, structurally and in order; a
replica holding what they deliver must read the vector's results; and,
givens aside, they must send exactly the facts `grantFeeds` sends
(`grantSends`). All three must pass on every vector. Where a feed of
`grantFeeds` is not joined (`isJoined`, `well-formed.ts`), production
refuses the specification, as its feed would be a product; jinaga.js must
refuse it too, and the runner reports it as expected
(`own-paths-team-alerts`). The runner decides this from `isJoined`, not from
a list of names. A `buildFeeds` that throws on any other vector covers
nothing, and fails.

`feed-builder.ts` also cuts excluding feeds at what each condition depends on
(`dependentFeedsOf`, jinaga-spec#156): the runner holds it to each vector's
`dependentFeeds`, and the two orders of a `reordered` vector to
`reorderedSameKeys` and `reorderedSameKeysAsWritten`. Against jinaga.js, the
two orders of a `reordered` vector must give feeds of the same keys exactly
when their `grantFeeds` do. The vectors carry no field for that, so the
runner cuts both orders with `grant.ts`'s `grantFeedsOf`.
Rules' feeds are cut as written (`writtenFeedsOf`).
`ownFeedsOf` cuts each excluding feed at what its condition's own paths
need (`ownFeeds`, jinaga-spec#165 T16, a candidate): the runner holds it to
each vector's `ownFeeds`, and the established runner holds a read's decision
with both sides so cut to `ownReadAdmitted`.

## Content vectors

```
npm run content
PORT=./my-content-store.ts npm run content
```

Runs each `vectors/content/` history against `content-store.ts`, the
reference port of `JinagaSpec/Content.lean`, or against the `ContentStore`
class that `PORT` exports. The harness builds each vector's policy from its
data. A reader may have a fact's content only if some rule returns it
(jinaga-spec#88, `admits`): some descendant of the presented specification has
the canonical form (`canonical.ts`, the port of `Canonical.lean`) of some
descendant of the rule's share specification, conditions and tuple included
(its correspondences are the bijections of the givens under which the two
forms have one canonical key, `canon`, by the procedure of `label.ts`);
under the assignment of givens that correspondence fixes, the rule's user
query, runnable, yields the reader by `confirms` (or the rule has none); and the
rule descendant's own matches, run with that assignment and projecting every
unknown (`keySpec`, `keyProof`), bind the fact to an unknown by `confirms`
(`contentMatches`, `returns`). The presented specification's projection plays
no part. The store checks each proof itself: the given count, no conditions
on a given (`hasGivenConditions`: Lean's `Specification` has none, so no
theorem covers them), the deep `isWellFormed` of `well-formed.ts`,
`isRootedDeep` (`writings.ts`: every match at any depth has a path
condition, jinaga-spec#101), `isConnectedEach` of the placed form, and every
feed of its feed form joined, and no two givens sharing a name
(`givensNamedOnce`), and of its feed form each grant written before what it
grants and none on its host (`isFeedBindable`, which the feed endpoint and
the stream ask of a feed, `feedBound`); a read asks the same of each of its
feeds too, so the feed endpoint serves every feed of a bound read (RR-1,
`bound`, `isBindable`, jinaga-spec#165 T18b). A user query is
run, not cut: it asks the same without the feeds (`runnable`). `confirms`, in `content-proof.ts`, the
port of `Proof.confirms` (RR-4), binds the fact to each projected label, pins
it with `reorderInverse`'s `__f` and looks for a solution, with a port of the
naive evaluator. A user query that is not runnable, or a key specification that is not
bound, authorizes nothing. A read with no reader is anonymous (jinaga-spec#118): a
proof no rule matches is 403 to every reader, and one the rules do not admit
is 403 to a user and, to an anonymous reader, 401 with the challenge only
when some rule with a user query matches the proof (`matchesNamed`, the port
of `Policy.matchesNamed`), 403 otherwise. A save stores the facts of the batch the store
does not hold, each once (`newIn`), if they are closed (`isClosed`: every
predecessor they name is in the store or among them) and collide with no
fact (`isIdsUnique`); the harness checks all three against each save's
`new`, `closed` and `idsUnique`, and that the save adds exactly `new` or
nothing. Every response and the objects stored at the end must equal the
vector's. Two port-only cases, which the Lean generator cannot express, check
that a reader's proof with conditions on a given is refused with 400 and a
user query with them authorizes nothing. Each rule's `refusal` must equal
`checkRule` (the port of `Rule.check`), and `checkPolicy` must name the first
rule with one (below). A vector with `factReads` is also read
with `fact-read.ts` under its rules and under `rewritten`, the same rules
written another way, and each reader's Relevant(u, G) (`relevant` on the
store) must equal the vector's under both (jinaga-spec#104).

**Established feeds are a constant of the policy.** `established`
(`content-store.ts`) enumerates the rule's writing feeds, which grow
exponentially with its matches and negative conditions, and keeps one of
each class (`establish`). This reference port computes them once per rule
object (`WeakMap`); an implementation computes them once per rule when it
loads the policy and keeps them for its life. No rule is refused for its
size (jinaga-spec#134): what a request costs is bounded by the established
feeds (`Rule.request_cost`). A read is admitted lazily (`everyFeed`,
jinaga-spec#144): its feeds are walked (`lazyFeeds`, `content-proof.ts`) and
checked in order, and the read is refused at the first one no rule shares
or covers. The normal form vectors (`npm run --silent normal-form`) pin the
canonical forms and their keys, and pairs that are one writing or not, and
check five mutants of the procedure, among them the least `specKey` alone
with no trace, on the vectors of at most 20 unknowns, the search without
pruning only on those of at most 1000 leaves (`vectors/README.md`).

Each history runs a second time against `content-cache.ts`, the port of
`JinagaSpec/ContentCache.lean` (or the `CachedContentStore` that `CACHE_PORT`
exports), which caches each read's decision per user, proof and key, and drops
an entry when the inverse candidates of the facts a save adds (`buildInverses` of
`inverse-candidates.ts`, each reordered by `reorderInverse`, read on the store with the whole batch, and every
result when a given arrives) name the key for a rule's own specification the
decision runs (`keyProofs`), or the user for a rule's user query
(`userProofs`). A cache never changes an answer (`cached_read`), so it must
give the same responses. Needs no jinaga.js checkout.

The cached store also holds a read while it is Reactive (RR-6, the port of
`JinagaSpec/ContentHold.lean`): `hold(id, user, key, proof, ticks)` answers at
once unless some rule's share specification matches the proof but no way it
does names the reader now (`reactive`, in `content-store.ts`, from the same
match admission uses); `save` wakes the held reads whose entry it invalidates, the
cache's own test, and answers those no longer Reactive as `read` does then;
`tick` answers 409 those whose deadline it reaches, and a hold for 0 ticks
gets 409 at once. The `hold-*` vectors check every
answer. The uncached store does not hold, and skips them.

### Loading a policy (jinaga-spec#101)

A replicator checks its policy once, when it loads it, and refuses one with
a rule the theorems do not cover, naming the rule and why: `loadPolicy`
throws with the index and refusal `checkPolicy` returns. `checkRule` runs,
cheapest first, `isWellFormed` of the share specification (and no
conditions on a given, as `bound` refuses them), `isRootedDeep`,
`userBound` (the user query, if any, passes `runnable` with the share
specification's givens), and returns `notWellFormed`,
`notRooted`, `userNotBound`,
or null (`Rule.check`, decided by `Rule.check_eq_none`). The handlers do not
call it: like Lean's, they run on any policy, and the vectors whose rules it
refuses (`refusal` not null: `rule-declares-reserved-label`,
`rule-match-without-a-path`, `rule-user-query-without-a-path`,
`user-query-not-bound`) check what they answer all the same. T6 on the
content read (`admits_local`, `read_local`) asks only that every rule's
descendants be well formed and rooted, which a policy
`loadPolicy` accepts is.

### Anonymous readers and the 401 challenge

A reader is a `Reader`, `User | null` (`content-store.ts`); `null` is a
request with no token (jinaga-spec#118). Only a rule with no user query names
it (`names`), and it is never Reactive, so never held. A read the rules
refuse is answered by `refused(user)`: 403 to a user, and 401 with
`wwwAuthenticate: "Bearer"` to an anonymous reader, on `read`, `readFacts`
and `feed` alike. A refusal of the request's shape, which reads no store
(`matches` on `read`; `shares` and `projectsOutputs` on `readFacts`; no rule
`shares` the feed on `feed`), is 403 to every reader, and is asked after the
400 for a proof that is not bound and before the rules. A write with no user is 401, with the same field. A
conforming server sends the header `WWW-Authenticate: Bearer` with every 401;
the vectors write it as `"wwwAuthenticate": "Bearer"`, and the runners
compare it with the rest of the answer. `/load` (`load`, `fact-read.ts`)
refuses nothing: it returns what pages `serve` served to the same reader
named, or their ancestors, keeping an anonymous reader's record apart from
every user's.

### Conformance requirements no vector checks

* **The store's order.** Every endpoint must answer alike, up to the order
  of rows, tuples and loaded facts, whatever order the store's facts arrived
  in (`Proofs/StoreOrder.lean`, `Replicator.read_perm`, `readFacts_perm`,
  `feed_perm`, `load_perm`).
* **The session's duty for `/load`.** A replicator that answers `/load`
  from a record of the facts its pages served each user must keep, in that
  record, only facts tupled for the user on the current store: after a save,
  drop a recorded fact that no page served to the same user, asked for again
  now, names (`Session.refresh`, `refresh_tupled`), or decide `/load` on
  such a page. Serving a page keeps the duty (`serve_tupled`). T6 for
  `/load` (`load_local_of_tupled`) assumes it. jinaga-server's
  `distributedFacts` does not keep it: it drops a recorded batch five
  minutes after recording it, whatever the store holds
  (`distributed-fact-cache.ts`), not when its facts stop being tupled
  (`docs/findings.md`). `refresh_tupled` is a safety fact about one refresh;
  no history of saves, serves and refreshes is proved to keep the duty.
* **A batch's ids.** A save must refuse a batch in which two facts share an
  id, including one fact listed twice (`accepts`, `isIdsUnique`; vector
  `batch-ids-not-unique`): so the store holds each fact once
  (`Replicator.run_nodup`), which the store-order theorems and the list
  forms of placement assume.

## Fact read vectors

```
npm run fact-read
```

Runs each `vectors/fact-read/` history against `fact-read.ts`, the port of
`JinagaSpec/FactRead.lean`: `FactReader` extends the content store with
`readFacts(user, proof)`, which answers 400 for a proof that is not bound,
403 to every reader for a proof of the wrong shape (a feed no rule has,
`shares`, or a projection `projectsOutputs` refuses: no token would lift
either), a refusal (403 to a user, 401 with the challenge to an anonymous
reader) unless the rules admit the proof (`distributes`: every feed
has the canonical form of some rule's feed, tuple included, under whose
assignment the rule names the reader; a rule's feeds, `established`, are one
of each class of the feeds of every writing of its share specification that
connects them, enumerated by `writings.ts` from its normal form,
jinaga-spec#104 and jinaga-spec#134), where `projectsOutputs` asks that every projected label
at every depth names an output or is reached from one, and
otherwise the specification's results (`readsOf`). Each response must equal
the vector's, results compared as sets of rows. `feeds(user, proof)`
(`content-store.ts`) answers each feed of the read as the feed endpoint
answers the same user (`feed`, the port of `Replicator.feed`,
`JinagaSpec/Serve.lean`: the feed's tuples if some rule covers it, otherwise
the same refusal), and each answer must equal the step's `feeds` entry, tuples
compared as a set. Each feed of a read is then served (`serve`, the port of
`Session.serve`), and a `load` step's ids must equal what `load(user, ids)`
returns (`Replicator.load`). Then twenty-four mutants (admit with
no feeds, skip the reach test, decide inputs by label name, admit when any
projected label is an output, ignore fields and hashes, check the top-level
specification only, admit a read, and serve its every feed, when some feed is
covered, try every type-matching assignment of the givens,
jinaga/jinaga.js#477, and drop a zero-role path condition that is not its
match's first, jinaga/jinaga.js#478; and build a rule's feeds in the order
it is written, in that order if it connects them and otherwise the first
connected one, or in the first connected writing of its normal form,
jinaga-spec#104; let a rule with a user query name an anonymous reader, read
an anonymous reader as Alice, refuse every anonymous read 401, refuse an
anonymous reader 403, refuse a user 401, refuse an anonymous reader 401 a
proof `projectsOutputs` or `shares` refuses, refuse one 401 a proof `shares`
alone refuses, refuse an anonymous reader the rules do not let read 401
before checking the proof, let every user load an anonymous record, and let
an anonymous reader load every record, jinaga-spec#118; keep one rule feed
of each isomorphism class, ignoring which of the rule's givens each given is,
and take only the first correspondence, jinaga-spec#134) must each fail some
vector. Needs no jinaga.js checkout.

## Stream vectors

```
npm run feed-stream
PORT=./my-feed-stream.ts npm run feed-stream
```

Runs each `vectors/feed-stream/` history against `feed-stream.ts`, the port
of `JinagaSpec/Wake.lean`, or against the `FeedStreams` class that `PORT`
exports: `subscribe(user, feed)` answers at once with `feed`
(`content-store.ts`, the port of `Replicator.feed`) and keeps the stream
open whatever the answer; `save(batch)`, if the store accepts the batch,
answers each stream it wakes with `feed` on the store that holds the batch.
A batch wakes a stream (`wakesFeed`) when one of the feed's givens arrives in
it, when an inverse of the feed projecting every unknown (`tupleSpec`) has a
candidate (`candidates`, `content-cache.ts`), or when the user query of a
rule whose feeds correspond to the feed, under the assignment that
correspondence fixes (`feedUserProofs`), has a candidate row naming the
reader (`mayChange`); a feed that is not bound (`bound`) is answered 400
and never wakes. Every answer must equal the vector's,
tuples compared as a set. `feedUserProofs` is built on `assignments`, the
list `covers` iterates, over the rule's established feeds (`established`,
jinaga-spec#134). Then twelve mutants (wake only on the feed's own
inverses; wake only on the results a user query gains; serve a woken page
without the distribution check; wake on every batch; wake on a user query's
candidates for any reader; answer a feed that is not bound as one that is;
wake a stream of a feed that is not bound; wake on the user queries of a rule's feeds in the order it is
written; let a rule with a user query name an anonymous reader; refuse an
anonymous subscriber 403; refuse a user 401; refuse an anonymous subscriber
401 a feed no rule has) must each fail some vector. Needs no jinaga.js checkout.

## Feed log vectors

```
npm run feed-log
PORT=./my-feed-log.ts npm run feed-log
```

Runs each `vectors/feed-log/` interleaving against `FeedLog` and each
`vectors/feed-log-upgrade/` interleaving against `FeedLog158`, in
`feed-log.ts`, the port of `JinagaSpec/FeedLog.lean`, or in the module `PORT`
names: `step(event)` applies one event, and `pageOf(reader, limit)` answers
what a read would return now. Every read's page and bookmark must equal the
vector's, in order. Each `vectors/feed-log-cache/` interleaving runs against
`FeedLogCache` in `feed-log-cache.ts`, the port of
`JinagaSpec/FeedLogCache.lean`, or in the module `CACHE_PORT` names:
`answerOf(event)` answers a read or a statement as `[rows, bookmark,
cached]` before `step(event)` applies it. Each `vectors/feed-log-recovery/`
case runs against `FeedLogRecovery` in `feed-log-recovery.ts`, the port of
`JinagaSpec/FeedLogRecovery.lean`, or in the module `RECOVERY_PORT` names,
constructed with the vector's feed: after its last step, the committed
facts, rows, removed tuples, `high`, `served()` and reader 0's bookmark and rows must equal the
vector's. The protocol's mutants run in Lean (`FeedLogMutants.lean`). Needs
no jinaga.js checkout.

These vectors check the TypeScript port of the model, not jinaga-server. The
server at `8fec256` appends in #158's three transactions and would fail
`appended-twice`: a tuple already in the log leaves its reserved position
empty, so the next tuple's position differs (`docs/findings.md`, "Feed log",
divergence 2). A runner against the server would have to drive its
transactions and read its pages.

## Established feed vectors

```
npm run established
```

`established.ts` is the port of `JinagaSpec/Established.lean`
(jinaga-spec#134). When a policy is loaded, `establish` keeps one of the
rule's feeds (`ruleFeeds`) of each class, keyed by `feedKey`: the
used givens and the canonical key with each given its own colour. A request
filters the established feeds by `countsAgree`; once one passes, it
collapses the requested feed's form (`collapse`, `request`, built once,
`lazyRequest`, as `Rule.candidates` reads it only after the counts check),
and filters by the request's `size`, then by
`histogramsAgree` (`candidates`), and takes every correspondence to each,
labelling the request (`requestCorrespondences`; `content-store.ts`,
`assignments`). Lean proves that admits what every feed of the rule does under
every correspondence (`Rule.covers_iff`), that no pre-check refuses a
correspondence (`Rule.mem_candidates`), and that the request's cost is
bounded by the established feeds (`Rule.request_cost`). `content-store.ts`
caches the established feeds per rule (`established`). Each
`vectors/established/` vector's counts, established feeds, request size,
the places each pre-check leaves and correspondences must match; the runner
prints the load and request time of each. It also runs the request with
each of thirty-three mutants (`establishedMutants`, `ContentMutants.lean`, but
the two that change the load): five of a renamed read (jinaga-spec#149:
keys by text, relabel skipping child specifications, three legality checks,
against `readKey`, `isApart` and `writings.ts`'s `relabel` and
`isLegalRenaming`), skip the collapse, collapse the top level
only, collapse conditions whose counts agree, deduplicate path conditions
as written, no size check, no histogram
check, the histogram with the givens in written order, the phase-1
counts and correspondence mutants, and three of how a read is decided
(check every feed, admit at the first shared feed, refuse more feeds than
the rule has established feeds: jinaga-spec#144); each must fail some
vector. A read vector's `readFeedCount` and `readChecked` must match too.

A vector with `placedRead` (jinaga-spec#165 T14, T15) also places its share
and its read onto the givens with `placeGivens` (`place-givens.ts`, the port
of `JinagaSpec/PlaceGivens.lean`): the placed forms must equal the vector's
`placedShare` and `placedRead`.

Since jinaga-spec#165 T15 a read and a rule are cut alike: from the feed form
(`feedForm`, `content-proof.ts`: placed onto the givens, renamed apart and
collapsed), at what each condition depends on (`specificationFeeds`). A
rule's cut is `cut` and its feeds the joined ones of it (`ruleFeeds`,
`content-store.ts`), as `Rule.cut` and `Rule.feeds` take them. A repeated
condition, at any depth, is one condition (jinaga-spec#143). A vector with a
`read` gives the read's feeds, which of them some established feed
corresponds to, and whether the read is admitted. A vector with `rewritten`
gives that rule's established feeds and whether they, and their feed keys,
are the rule's. A vector with `loads` gives whether the loader accepts the
rule (`Rule.check`), so a share that reuses a label and repeats a condition
still loads. Seven more mutants change where the collapse runs: none, the
read only, the rule only, the top level only, conditions written alike,
conditions whose counts agree, and after building the feeds; three change
placement: neither side placed, the read only, the rule only. Those that
change the rule's feeds reload it (`reloads`, `run-established-vectors.ts`).

## Content-hash vectors

```
npm run content-hash
JINAGA_JS=/path/to/jinaga.js npm run content-hash
```

Hashes each `vectors/content-hash/` object with Node's crypto, one shot and in
chunks of 1, 3, 64, 1000 and 65536 bytes, and compares each with the vector's
hash. With a jinaga.js checkout it also hashes the bytes with the primitives
its fact hash uses (`@stablelib/sha512`, then `@stablelib/base64`'s `encode`,
resolved from `src/util/encoding.ts`), and checks that `computeStringHash` of
`not-utf8`'s lossily decoded text gives a different hash: decoding the bytes
to text is not the content hash. Without a checkout, both checks are skipped.

## Chain vectors

```
npm run chain
```

`chain.ts` ports the chain rule (`JinagaSpec/Chain.lean`, jinaga-spec#165,
`docs/tiers.md`) line for line: `chainErrors` on a specification whose givens
carry no conditions, and `conditionedChainErrors`, which reduces them first.
`run-chain-vectors.ts` compares its refusals with each vector's, checks on
each chain that `writtenFeedsOf` equals `canonFeedsOf` and that `isBridged`
holds, and runs eight mutants of the rule, each of which some vector must
catch.

## Gate vectors

```
npm run gate
```

`gate.ts` ports the third tier (`JinagaSpec/Gate.lean`, jinaga-spec#165,
`docs/tiers.md`) line for line: `gateGivenConditions`, which reduces the
givens' conditions onto a gate and names the gate wherever the given it is
bound to was named, `gateChainErrors`, the chain rule through the gate, and
`inGateTier`, the client's whole check (well formed at every depth, givens
named once, renamed apart a chain). `run-gate-vectors.ts` compares the gate,
the renaming and the refusals with each vector's, checks `gate_tier` from
`inGateTier` against the port's feed builder, and runs six mutants of the
tier, each of which some vector must catch.

## Context-chain vectors

```
npm run context-chain
```

`context-chain.ts` ports the context-chain rule and its normalization
(`JinagaSpec/ContextChain.lean`, jinaga-spec#165 T4, `docs/tiers.md`) line for
line: `contextChainErrors`, `conditionedContextChainErrors`, and `sortPaths`,
which writes each match's path conditions first, sorted by their other end's
place in the context and then their roles. `run-context-chain-vectors.ts`
compares its refusals and its sort with each vector's, checks on each context
chain apart that `writtenFeedsOf` of the sorted specification equals
`canonFeedsOf` and that `isBridged` holds, and runs nine mutants of the rule,
each of which some vector must catch.

The same file ports the fifth and sixth tiers (T5, T6): `tierErrorsBy(several,
forks, ·)` is `tierErrorsBy` in Lean, `contextChainErrorsBy(several, ·)` its
`forks = false` case, and `forkErrors`/`isForked`/`conditionedForkErrors` its
`true, true` case, a forked specification: every later match of a level joins
some match in scope that is not a given (an earlier match of its level or, in
a condition or a child, a match of its context), and an existential condition may name the
earlier matches of its host's level. The runner compares each vector's
`severalErrors` and `forkErrors`, checks that every vector of the fifth tier is
forked and that every forked vector's feeds, cut as written and reversed, are
joined, its levels product-free and its matches rooted, compares the sizes of
its feeds cut as written (`feedSizes`, `buildFeeds`) and at what each condition
depends on (`dependentFeedSizes`, `dependentFeedsOf`), and runs the fifth
tier's four mutants and the sixth tier's eight (`forkMutants`), each caught by
a named vector, three of the four that widen the tier by one whose feeds or
levels are products, and the fourth, a path condition written twice, by
`repeated-path`.

## Feed identity vectors

```
npm run --silent feed-identity
JINAGA_JS=/path/to/jinaga.js npm run --silent feed-identity
TIMING=1 npm run --silent feed-identity
```

`feed-identity.ts` ports `JinagaSpec/FeedIdentity.lean` line for line
(jinaga-spec#115, #129): a feed's key (the canonical key, `canon` in
`canonical.ts`, of its form with its used givens as nodes, `feedForm`, each
given coloured by its start fact, `colour`; `canon` takes the colouring as an
argument, by default none), the givens in canonical order (`canonGivens`), the key as a
JSON array of numbers (`text`), and the identity, SHA-512 of that text in
URL-safe base64 with no padding (`identity`). The runner checks each
`vectors/feed-identity/` vector's `serialization` and `identity` byte for
byte (both null where the feed has none: a given with no start fact, or a
feed that is not `canonical`), that a pair has one identity exactly when
`same`, that the givens written in the reverse order give every vector's
key, and that five mutants are each caught by some pair: the start facts in
written given order, ignoring the start facts, the givens coloured by type
only with their start facts listed in the order the labelling numbers them,
and, from the design before #129 (defined in the runner, not the port), an
ordering of symmetric givens that depends on the assignment picked and the
first sorted ordering rather than the least. It checks each vector's
`canonGivens` (the used givens in canonical order), that zipping the lists of
a pair that is one feed is a correspondence (`correspondences`), and that two
numbering mutants, which key correctly but number the givens wrongly (written
order; the labelling with no colours), are caught. No ordering of the givens is
tried outside the labelling; `TIMING=1` prints the key's time for 3 to 8
givens of distinct types and of one type and start fact. With a
jinaga.js checkout, it also checks each identity against jinaga.js's own
primitives, `urlSafe(computeStringHash(serialization))`. `feedOf` refuses a
given with conditions, which Lean's specification has no place for, rather
than drop them. What jinaga.js's
`computeFeedHash` gives on the same vectors is the conformance probe's
`feedhash` check (`.claude/skills/jinaga-conformance`).

## Purge vectors

```
npm run purge
```

`purge.ts` ports `JinagaSpec/Purge.lean` (jinaga-spec#20, jinaga-spec#165
T19, `docs/tiers.md`) line for line: `isInstance`, `isPurgeOn`,
`purgeTags`, `purgeOrdered`, `purgeForm`, `feedsUnder`, `triggers`,
`purgeKeeps`, `purge` and `purgeSpares`; `purgeOrdered` is `lastBy` in
`chain.ts`, which also gives `run-context-chain-vectors.ts` its
`positivesLast`. The guard is
`guardTrips` in `feed-builder.ts`, and statement P's purge guards are
`purgeGuards` in `grant.ts`, which take the purge tags as `pg`.
`run-purge-vectors.ts` compares each field of each vector under
`vectors/purge/`, checks that the feeds deliver the same from the purged
graph wherever `spares` holds, and, on each negative vector of `spares`,
that they send a fact the purge removes. It reads no jinaga.js, whose `buildFeeds`
takes no purge condition; `probe.mts purge` in the `jinaga-conformance`
skill compares jinaga.js's feeds on the same vectors. Purge on save,
trigger fetching and purge records are screened in `check-feeds purge`
only; nothing of them is ported. Purge records are ported with T19b.

