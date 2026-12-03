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
reference implementation, and must pass all three. It renames a specification
that repeats a label first (`distinct-labels.ts`, `withDistinctLabels`), and
refuses one whose renaming `well-formed.ts`'s `isConnectedDeep` refuses, and `npm run vectors` holds
that check to each well-formedness vector's `expected.connected`. Against jinaga.js's own
`buildFeeds`, a replica of its feeds must read the vector's results, except on
the vectors the runner names in `jinagaMisses`, of which there are none now. A
`buildFeeds` that throws covers nothing. Its feeds
differ from the vector's, so the other two are reported.

## Content vectors

```
npm run content
PORT=./my-content-store.ts npm run content
```

Runs each `vectors/content/` history against `content-store.ts`, the
reference port of `JinagaSpec/Content.lean`, or against the `ContentStore`
class that `PORT` exports. The harness builds each vector's policy from its
data. A reader may have a fact's content only if the presented specification
has a feed, every feed has the skeleton (`skeleton.ts`, the port of
`Skeleton.lean` and of jinaga.js's `skeletonOfSpecification`) of some rule's
feed with an assignment under which that rule's user query yields the reader
(or the rule has none), and some result binds the fact to a projected label
whose skeleton fact is not an input: not a given, and not an alias of one by
its first path condition
(jinaga-spec#82). The feeds are `feedsOf` of `feed-builder.ts` after
`withDistinctLabels` (`feeds` in `content-proof.ts`, the port of
`Proof.feeds`). The store checks each proof itself: the given count, no
conditions on a given (`hasGivenConditions`: Lean's `Specification` has none,
so no theorem covers them), the deep `isWellFormed` of `well-formed.ts` and
`isConnectedDeep` (RR-1, `bound`), then `confirmsIncludes` in
`content-proof.ts`, the port of `Proof.confirmsIncludes` (RR-4), which binds
the content fact to each projected label that is not an input (`isInput` of
`skeleton.ts`), pins it with `reorderInverse`'s `__f` and looks for a
solution, with a port of the naive evaluator. The harness checks
`confirmsIncludes` against each bound read's `includes`. The distribution
rules are the vector's `rules`, each a share specification and a user query
(`Rule`); a rule covers a feed when a feed of its share specification has an
equal skeleton and, under the assignment the equal skeletons fix
(`assignmentOf`, not jinaga.js's `permutationsOf`, jinaga/jinaga.js#477;
an `e = d` on a known unknown is an identity edge, jinaga/jinaga.js#478),
the rule has no
user query or its user query, bound, yields the reader by `confirms`
(`matchesOf`, `userProof`, `covers`); the store asks that the specification
has a feed and that every feed is covered by some rule (`distributes`). A
user query that is not bound authorizes nothing. A save is a batch, stored only if it is fresh (`isFresh`)
and closed (`isClosed`: every predecessor it names is in the store or the
batch); the harness checks both against each save's `fresh` and `closed`.
Every response and the objects stored at the end must equal the vector's.
Two port-only cases, which the Lean generator cannot express, check that a
reader's proof with conditions on a given is refused with 400 and a user
query with them authorizes nothing.

Each history runs a second time against `content-cache.ts`, the port of
`JinagaSpec/ContentCache.lean` (or the `CachedContentStore` that `CACHE_PORT`
exports), which caches each read's decision per user, proof and key, and drops
an entry when a fresh batch's inverse candidates (`buildInverses` of
`inverse-candidates.ts`, each reordered by `reorderInverse`, read on the store with the whole batch, and every
result when a given arrives) name the key for the reader's proof, or the
user for a user query that may cover one of its feeds (`userProofs`). A cache never changes an answer (`cached_read`), so it must
give the same responses. Needs no jinaga.js checkout.

The cached store also holds a read while it is Reactive (RR-6, the port of
`JinagaSpec/ContentHold.lean`): `hold(id, user, key, proof, ticks)` answers at
once unless the rules do not admit the reader now but the proof has a feed
and every feed has the skeleton of some rule's feed (`reactive`, in
`content-store.ts`, from the same skeleton match admission uses); `save` wakes the held reads whose entry it invalidates, the
cache's own test, and answers those no longer Reactive as `read` does then;
`tick` answers 409 those whose deadline it reaches, and a hold for 0 ticks
gets 409 at once. The `hold-*` vectors check every
answer. The uncached store does not hold, and skips them.


## Fact read vectors

```
npm run fact-read
```

Runs each `vectors/fact-read/` history against `fact-read.ts`, the port of
`JinagaSpec/FactRead.lean`: `FactReader` extends the content store with
`readFacts(user, proof)`, which answers 401 with no user, 400 for a proof that
is not bound, 403 unless the rules admit the proof (`distributes`, shared
with the content read) and every projected label at every depth names an
output or is reached from one (`projectsOutputs`), and otherwise the
specification's results (`readsOf`). Each response must equal the vector's,
results compared as sets of rows. Then six mutants (admit with no feeds, skip
the reach test, decide inputs by label name, admit when any projected label is
an output, ignore fields and hashes, check the top-level specification only)
must each fail some vector. Needs no jinaga.js checkout.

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
