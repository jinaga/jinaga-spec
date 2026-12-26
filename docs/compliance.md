# Compliance of the Jinaga libraries with the spec

What each library does today against each requirement the spec proves, with
the evidence, the issue that tracks each gap, and what is left to file. Use it
to plan the alignment work; re-assess a row (last section) before relying on
it, since the libraries move.

Assessed 2026-12-05 against jinaga-spec `23981ff`:

| library | commit | how it was assessed |
|---|---|---|
| jinaga.js | `0346f5b` (6.18.0, 2026-12-02) | the port's cross-check runners with `JINAGA_JS` set, the conformance probe, and source |
| jinaga-server | `5d76ad7` (2026-12-02; runs jinaga 6.18.0 from npm) | its own test suite (passes, no database), the conformance probe (`read`, `intersect`, `sql`, `wellformed`, `disconnected`), and source. No SQL was run against Postgres, and the HTTP router was read, not exercised |
| jinaga.net | `f72eb85` (2026-12-02) | `dotnet test` (.NET 10 SDK from Ubuntu apt): 1403/1403 as pinned; re-pinned to the spec's current vectors, see A4 and "Vector pins" |

Issue states were read through `search/issues` on 2026-12-05. jinaga-server's
column could not search, so its states come from this repo's docs, marked
"(docs)". A verdict is **complies** only with evidence: a passing vector run, or
code that plainly implements the rule; otherwise it is **partial**, **diverges**,
**absent**, or **n/a** (the library does not carry that logic).

## The isomorphism standard (decided 2026-12-05)

The maintainer decided that implementations use a real canonical-labelling
algorithm, of the nauty / Traces / Bliss class (colour refinement,
individualization and refinement, invariant and automorphism pruning), and that the spec
applies **no arbitrary limits**. What "the correct graph isomorphism
behaviour" must pin down follows from where a canonical form is observable:

1. **The relation.** Which specifications are one (same form under a legal
   renaming and reordering, tuple and conditions included), and, for each such
   pair, exactly which correspondences of givens hold: those the form's
   automorphisms allow, and no other (`symmetric-givens`, `swapped-givens`).
   Distribution (`Policy.distributes`), content (`Policy.admits`) and
   Tupled/Relevant depend only on this, and any correct algorithm decides it
   alike.
2. **The representative.** A feed's identity on the wire is a hash of a
   structure of the feed (jinaga.js `computeFeedHash`,
   `src/specification/feed-cache.ts:57`, exported; jinaga-server uses it as the
   feed key and to coalesce reads, `src/feeds/feed-identity.ts:50-70`). A
   client sends back the hash a replicator gave it, and jinaga.js's in-process
   distribution computes it too. Once two parties compute a feed's identity,
   or a client moves between replicators, they must compute the same canonical
   form, not merely an equivalent one. Today's hash is of a skeleton numbered in
   written order: it ignores label names but not match or condition order
   (measured in jinaga.js and jinaga-server: swapping two sibling matches, or two
   conditions of one match, changes the hash).

So the spec must define the canonical form itself, as a procedure every
implementation computes identically, not only the relation. An
individualization-refinement canonical form is a function of its refinement,
its target-cell selector and its leaf order. The spec fixes these three and
proves the result canonical: equal for every legal renaming and reordering
(the property `normalize_rewrites` states today), and different for
specifications that are not one. Defining it as "the lexicographically least
labelling" instead would be algorithm-independent, but no known algorithm
computes a lexicographically least form efficiently in the worst case, so it
would not deliver the speed the decision asks for.

### What this changes in the spec

- **S1 (jinaga-spec#113). Drop the limits. Done in jinaga-spec#134 phase 2.**
  `Policy.check`'s `tooManyWritings` (`writingBound` ≤ 1000) is deleted;
  `rule-with-too-many-writings` is now `rule-with-eight-marks`, accepted, and
  the cost of a request is bounded by the rule's established feeds
  (`Rule.request_cost`). The fuel
  (`normalizationTooCostly`, `normalizeFuel` = 10,000 steps, `Rule.fuelLeft`,
  `Rule.normalizesWithin` and the vectors' `fuelLeft`) went with S2, which
  needs none.
- **S2 (jinaga-spec#114). Specify the canonical labelling. In review: the
  normal form and the canonical key of a form are both proved (below).**
  `Label.lean` fixes the procedure: colour refinement (1-WL,
  `CGraph.colours`); the target cell, the first smallest cell of two or more
  in colour order (`targetCell`); the leaf of least key, its trace first
  (`fullKey`: for each node from the root its invariant, `CGraph.invariant`,
  then the structure's own key), found by a search with invariant pruning and
  automorphism pruning, neither of which changes the result (`search_spec`,
  `canonicalLeaf_least`): proved for the normal form
  (`Specification.autPrunes`) and for `Form.canon` (`Form.autPrunes`). `Specification.normalize` (`NormalForm.lean`) runs
  it on the specification's graph; `normalize_rewrites`, `normalize_relabel`
  and `normalize_reorders` hold as before, and `orderings_complete` is
  succeeded by `canonicalLeaf_least`. `Form.canon`
  (`Canonical.lean`) runs it on a form, and `Specification.correspondences`
  keeps the bijections of the givens under which the two forms have one key.
  Equal keys exactly when the forms are equivalent under the pairing of the
  givens (`canonKey_iff`), so the correspondences are exactly the
  equivalences (`Form.equiv`, under some bijection of the nodes;
  `mem_correspondences`, `correspondences_eq_search`). The labelling search
  needs no fuel, so the fuel and its refusal (`normalizationTooCostly`) are gone.
- **S3 (jinaga-spec#115). Define feed identity.** Done (2026-12-05,
  `FeedIdentity.lean`, `findings.md` "Feed identity"). A feed's wire hash is
  SHA-512, URL-safe base64 with no padding, of a key: the canonical key
  (`Form.canon`) of its form with its used givens as nodes, each given
  coloured by its start fact (jinaga-spec#129, which replaced a least over
  the orderings of tied givens, factorial in their number, with one coloured
  canonical labelling). It does not depend on names, match or condition
  order, or which of several symmetric givens was written first.
  `Feed.key_eq_iff`: one key exactly when one form with the same start facts
  under a correspondence of givens, with no hypothesis beyond the feeds' Bool
  checks; and the pairing of the givens in canonical order is such a
  correspondence (`Feed.canonGivens_correspond`).
- **S4 (jinaga-spec#116). Writings without enumeration. Superseded by
  jinaga-spec#134:** a rule's writing feeds are enumerated once per rule, at
  load, and one of each class kept (`Rule.established`); a request is decided
  against those (`Rule.covers_iff`), and its cost is bounded by them
  (`Rule.request_cost`). Phase 2 deleted `Rule.feeds`, `flatSearch` and
  `Membership.lean`. What follows is the record of S4. `Rule.feeds` was the union of the
  feeds of every connected writing, and the writings are exponential in the
  rule's size, which is what `writingBound` was guarding. Removing that limit
  needs a characterization of a rule's feeds, up to canonical form, that does
  not enumerate writings: for example, show that the set of feeds is decided per
  level by which matches can cut, and build each distinct feed once. This is
  open design work. Until it is done, the spec has an unbounded enumeration
  where it had a limit. **Measured 2026-12-05: no polynomial
  characterization exists** (measured and argued; not proved in Lean). One writing already has `2^(n+1) − 1` feeds
  for `n` restorable deletes. The union over writings has `1 + e·2^(e−1)`
  for `e` negative conditions. Deciding membership in the union is NP-hard,
  by a reduction from subgraph isomorphism (`docs/findings.md`, "A rule's
  feeds have no polynomial characterization"). Decided
  2026-12-05: the union stays the specification. `Rule.shares` becomes an
  exact, on-demand membership test that never materializes the union, and
  its worst-case cost is reported separately (NP-hard already with one
  negative condition, by a reduction from directed Hamiltonian path).
  **Test implemented 2026-12-05, and proved equal to the union over every
  writing feed; handlers still read `Rule.feeds`, and the union is still
  built at load** (`Membership.lean`; `docs/findings.md`, "Membership decided
  on demand"):
  - for a rule in a fragment (`Specification.isSearchFragment`), a search
    driven by the requested feed decides membership without listing the
    union; it is proved sound and complete there, and the dispatch (the
    search in the fragment, the definition elsewhere) is proved equal to the
    definition over every writing feed (`Rule.correspondencesOf_eq`), so
    coverage and sharing by it are the definition's (`Rule.searchCovers_iff`,
    `Rule.searchShares_iff`);
  - the union it is proved equal to is `Rule.writingFeeds`, the feeds of
    every connected writing, not `Rule.feeds`, which keeps one writing of
    each normal form (`firstOfNormalForms`); the two differ in which
    feeds they list, so the test does not yet replace `Rule.shares`;
  - how often the search falls back to the definition in the fragment is
    measured (`check-feeds membership-coverage`), not bounded; the
    Hamiltonian reduction is checked, not proved;
  - Lean's `Rule.covers` and the TypeScript port's `shares`, `covers`, fact
    read and stream wake-ups keep `Rule.feeds`, so T7 is unchanged, and the
    port still builds the union when a rule is first served (`writingFeeds`,
    `ruleFeeds`);
  - the loader's `isConnectable` and cost check still enumerate, behind
    `tooManyWritings`.
  - superseded by jinaga-spec#165 T15b: a rule is cut once, from its placed
    form (`Rule.cut`, `Rule.feeds`), and `Rule.writingFeeds`, the union and
    `isConnectable` are gone (`docs/tiers.md`, T15b).
- **S5 (jinaga-spec#117). Vectors for the standard.** The S2 part is done:
  `vectors/normal-form/` carries each canonical form byte for byte and its
  key, pairs that are one writing or not, and the hard cases (`path-tree-4x3`,
  `nest-4x3`, `lopsided-tree` of 4 and 5, `alike-negatives-8`, and
  `cycles-of-three-and-four` and `cycle-family-1` to `-4`, which refinement
  alone does not split; `roles-chain`, ordered by roles alone; and
  `children-named-apart`). Each also pins the canonical key of its form
  (`Specification.canonKey`, `Form.canon`'s key), hashed as a feed's identity
  is, except `cycles-of-three-and-four`, whose identities are null: it names a
  label before declaring it, so is not canonical. Each pair pins the
  correspondences of its givens. The correspondences are pinned by the content vectors
  `symmetric-givens` and `swapped-givens` too. S3's feed identities are in
  `vectors/feed-identity/`, each with its serialization and identity byte for
  byte. The mutants of the procedure (`LabelMutants.lean`, run by
  `lake exe vectors`) are each caught by named vectors: refinement that
  ignores roles by `roles-decide-the-order` and `roles-chain`; the first
  largest cell as the target cell by `path-tree`, `path-tree-4x3`,
  `nest-4x3` and `lopsided-tree` of 4 and 5; nauty's first non-trivial cell
  by `lopsided-tree` of 4 and 5, by the canonical key alone. Search without
  automorphism pruning gives the same normal form and canonical key on every
  vector it finishes. With nothing varied the mutant family is the procedure
  (`Procedure.normalize_default`, `Procedure.canonKey_default`). Done.

Note that jinaga.js and jinaga-server have no limits today because they have
no search. jinaga.js loads `lopsided-tree`, which the spec refused before S2,
and that matches the new decision. Since S2 the spec loads it too, and since
jinaga-spec#134 phase 2 no rule is refused for its size.

## Summary

| row | requirement | jinaga.js | jinaga-server | jinaga.net |
|---|---|---|---|---|
| A1 | well formed, deep; `__` reserved | partial | partial | complies |
| A2 | connected; unused given allowed; refuse, never reorder | partial | complies | complies |
| A3 | rooted at every depth; unrooted proof 400 | partial (stricter) | partial | complies |
| A4 | reused labels renamed (`withDistinctLabels`) | partial | partial | **diverges** |
| A5 | given conditions reduced before feeds | partial | **diverges** | complies |
| B1 | split; a rule refused for `tailReadsGiven` or its projected type | partial | n/a | partial |
| B2 | exact inverses | partial | n/a | complies |
| B3 | feeds (`buildFeeds`) | partial | n/a | partial |
| B4 | content hash | absent (primitives agree) | complies | complies |
| B5 | cascade | n/a | n/a | n/a |
| C1 | canonical-form equivalence | **diverges** | **diverges** | n/a |
| C2 | canonical labelling and feed identity (2026-12-05 standard) | **diverges** | **diverges** | absent |
| D1 | store authorization | complies | n/a (jinaga.js) | complies |
| D2 | distribution (`Policy.distributes`) | **diverges** | **diverges** | n/a |
| D3 | policy validated at load | partial | partial | n/a |
| D4 | `POST /read` fact read | n/a | **diverges** | n/a |
| D5 | content read, T4 | n/a | partial | n/a |
| D6 | reactive hold | n/a | absent | n/a |
| D7 | feed endpoint 400/401/403; no bypass | **diverges** | **diverges** | n/a |
| D8 | stream wake rule | **diverges** | partial | n/a |
| D9 | `/load` record tupled now | n/a | **diverges** | n/a |
| D10 | unique ids per save; store order | n/a | partial | n/a |
| D11 | revocation, proof cache | n/a | n/a | n/a |

B5 (cascade) is carried by jinaga-cascade-core, which was not assessed.
jinaga.js's D7 and D8 verdicts are for its own in-process code
(`NetworkDistribution`, `AuthorizationWebSocketHandler`), not for the server's
endpoints.

## Rows

The spec's statement of each row is in `docs/status.md` ("Standing
decisions"), `docs/contracts.md` and the `docs/findings.md` section named.
Paths are relative to each library.

### A. Specification language and entry checks

**A1. Well formed** (`isWellFormedDeep`; `docs/contracts.md`). vectors/well-formed.
- jinaga.js, partial: `wellFormedErrors` (`src/specification/specification-validation.ts:89-147`) passes 31/31, but only authorization rules call it (`src/authorization/authorizationRules.ts:246`). The parser, `DistributionRules.combine` and `jinaga.query` accept a reserved `__` label (`npm run audit`: 3 vectors).
- jinaga-server, partial: `/read` and `POST /feeds` (`src/http/router.ts:540-549,603-623`) never call `wellFormedErrors`. `(p: P) { __x: C [__x->p: P = p] } => __x` builds feeds where the spec answers 400. The content proof check does refuse it (`src/content/proof-bound.ts:357-363`).
- jinaga.net, complies: `Jinaga/Projections/WellFormedSpecification.cs:66,120,146`. 30/30 as pinned, 31/31 re-pinned. Used by authorization rules and `FeedBuilder`.

**A2. Connected** (`isConnectedDeep`; #55, #60, #74). vectors/well-formed `connected`, vectors/feeds.
- jinaga.js, partial: `src/specification/UnionFind.ts:300` ports it, but its feed clause reads jinaga.js's own feeds, so it disagrees on specifications with a negative condition written before a positive one on the same match (`inverse-diff.ts`: 2/400). Unused givens are accepted, except by the legacy `invertSpecification` (50/400). jinaga.js#463 (open), #450 (open).
- jinaga-server, complies: the parser refuses with 400 (`test/http/disconnectedSpecificationSpec.ts` passes). The probe `disconnected` finds 0 problems on vectors/feeds.
- jinaga.net, complies: `Jinaga/Projections/ConnectedSpecification.cs:58`, refused in `FeedBuilder.cs:286`. Agrees on every vector. It is reached only through `FeedBuilder`, which production never calls (the replicator builds the feeds).

**A3. Rooted** (`isRootedDeep`; #101; `Proof.bound` 400).
- jinaga.js, partial (stricter; to relax, decided 2026-12-05): `matchStructureError` (`specification-validation.ts:20-35`) requires a match's *first* condition to be a path condition. `(g: Group) { d: Document [ !E { x: Del [x->doc: Document = d] } d->group: Group = g ] } => d` is rooted and connected in the spec, but jinaga.js refuses it. Not filed.
- jinaga-server, partial: text endpoints inherit the parser's stricter check. The content proof check has no rootedness clause: `label-before-walk` is bound there, where the spec answers 400 (`proof-bound.ts`). Not filed.
- jinaga.net, complies: `FeedBuilder.cs:335` `CheckRooted`, at every depth.

**A4. Reused labels renamed** (`withDistinctLabels`; #71), after A5 and before A2. vectors/distinct-labels, vectors/feeds.
- jinaga.js, partial: `src/specification/distinct-labels.ts:24`, called by `feeds.ts:51`, passes 11/11. The order is not the spec's: given conditions are not reduced first (A5), and the connectivity check reads the unrenamed specification.
- jinaga-server, partial: feeds are renamed by jinaga.js, but `/read` SQL runs on the unrenamed specification (`src/postgres/postgres-store.ts:318`). It builds for the vectors; not run against a database.
- jinaga.net, **diverges**: `FeedBuilder.cs:316-330` `CheckLabels` refuses a reused label. Re-pinned, 5 feed vectors × 2 tests fail. jinaga.net#395 (open).

**A5. Given conditions reduced** (`reduceGivenConditions`) before feeds.
- jinaga.js, partial: the exact inverses reduce (`inverse-candidates.ts:367`), but `buildFeeds` sets `conditions: []` (`feeds.ts:128`), dropping them. jinaga.js#449 (open).
- jinaga-server, **diverges**: it calls `buildFeeds` directly (`router.ts:707`; `authorization-keystore.ts:170,427`). Repro: `(p: P [!E {d: D [d->p: P = p]}]) { x: C [x->p: P = p] } => x` yields one feed, for `x`, and none for `D`, so a replica never receives the facts that close the gate. `/read` SQL does honour the condition (`test/postgres/conditionGivenSqlSpec.ts`).
- jinaga.net, complies: `Jinaga/Pipelines/InverseCandidates.cs:265`, 43/43 inverse vectors re-pinned; `FeedBuilder.cs:299` refuses a given that still carries one, as the port does.

### B. Algorithms

**B1. Split** (`splitBeforeFirstSuccessor`), and the rule checks made beside it: a rule is refused exactly when `tailReadsGiven` is true or it projects a type other than `Jinaga.User` or `Jinaga.Device` (`docs/contracts.md`; the projected type added by jinaga-spec#210). vectors/split.
- jinaga.js, partial: split 18/18, `tailReadsGiven` 14/14 (`authorizationRules.ts:266`). jinaga.js#308, #311 (merged). It accepts any projected type, so 8/14 rule vectors agree on both conditions (measured at `af6f6f9`, 7.0.2, 2026-12-26). jinaga.js#525 (open).
- jinaga-server: n/a, it uses jinaga.js.
- jinaga.net, partial: `WellFormedSpecification.cs:199`, `AuthorizationRuleSpecification.cs:66-77`; 18/18 re-pinned (needs the loader fix, see "Vector pins"). Whether it refuses a rule for its projected type has not been checked. The pivot differs from Lean's `matchIsDeterministic` on a match with no conditions (`(p: Post) { u: Jinaga.User [ ] } => u`). Only the head and tail text differ, and no difference in authorization was shown.

**B2. Exact inverses.** vectors/inverse.
- jinaga.js, partial: the port (`inverse-candidates.ts`) passes 43/43 and the observer uses it. The legacy `invertSpecification` misses changes on 13/43 and is still used by `managers/PurgeManager.ts:11` and `ws/authorization-websocket-handler.ts:164`. jinaga.js#471, #450 (open).
- jinaga-server: n/a. Its stream wakes through jinaga.js's legacy `invertSpecification` (`src/feeds/feed-stream-session.ts:348-376`), see D8.
- jinaga.net, complies: `InverseCandidates.cs:141`, used by the observer; inverse, observer and exact-inverse tests pass. Purge still uses the old inverter (jinaga.net#302, open; outside the spec).

**B3. Feeds** (`buildFeeds`). vectors/feeds.
- jinaga.js, partial: 24/24 vectors covered, and every one defers. Only 7/24 have the spec's structure, and the feed hash is of that structure (C2). jinaga.js#463 (open: port the spec's `buildFeeds`), #449, #294.
- jinaga-server: n/a (jinaga.js). The probe `sql` builds every feed's SQL without error; jinaga-server#233 (FROM seeded with the first edge's given, docs) is untested without a database.
- jinaga.net, partial: `FeedBuilder.cs:57` passes 19/19 pinned; the 5 newer vectors fail on A4. Production never calls it.

**B4. Content hash** (#64). vectors/content-hash.
- jinaga.js, absent: no content-hash function. Its SHA-512/base64 primitives agree with the 5 vectors.
- jinaga-server, complies: `src/content/object-store.ts:107-109`; vendored vectors byte-identical.
- jinaga.net, complies: `Jinaga/Content/ContentHash.cs:49`; current pin, one-shot and chunked.

**B5. Cascade.** Carried by jinaga-cascade-core, not assessed; n/a for all three.

### C. Graph isomorphism

**C1. Canonical-form equivalence** (#88, `Canonical.lean`).
- jinaga.js, **diverges**: `DistributionEngine` compares skeletons (`distribution/distribution-engine.ts:528-552`). Skeletons are numbered in written order, with no bijection search. The tuple and inputs are not compared, nested negative conditions are not compared, and a positive `E { … }` flattens into a match. Givens are paired by type in every way (`permutationsOf`, `:772`). The probe `canonical` disagrees on 7 fact-read and 7 content vectors, both ways: `reordered-matches`, `feeds-of-another-order`, `alias-under-the-merged-rule`, `merged-under-the-alias-rule`, `alias-before-a-path`, `conditions-in-either-order` and `rule-feed-not-joined` differ but are one form; `alias-beside-members`, `dropped-identity`, `given-named-twice`, `alias-of-a-given` and `group-in-the-tuple` are equal but are not one form. Tracked by jinaga.js#479, #477, #478, #362 (open). `given-named-twice`, `group-in-the-tuple` and `conditions-in-either-order` are not in their tables.
- jinaga-server, **diverges**: through jinaga.js (`authorization-keystore.ts:171,193,428`).
- jinaga.net: n/a, it has no distribution decision. It becomes required with jinaga.net#210 (local distribution engine, open).

**C2. Canonical labelling and feed identity** (the 2026-12-05 standard above; specified by S2, `Label.lean`, vectors `vectors/normal-form/`, and S3, `FeedIdentity.lean`, vectors `vectors/feed-identity/`).
- jinaga.js, **diverges**: `computeFeedHash` (`specification/feed-cache.ts:57`) gives two identities where the spec gives one on 10 of the 13 feed identity pairs that are one feed: `swapped-sibling-matches`, `swapped-conditions`, `givens-in-another-order`, `givens-of-two-types`, `symmetric-givens`, `symmetric-three-givens`, `chain-reversed`, `alias-in-either-order`, `tied-givens`, `three-tied-givens` (`probe.mts feedhash`); it agrees on the rest, and returns a hash for a feed with no start fact or that is not canonical. No normal form or canonical labelling. Comparisons are skeletons (C1) and `describeSpecification` text, which keys rule composition (`distribution-composition.ts:106`) and is sensitive to both names and order. The feed hash is of the skeleton: renaming leaves it unchanged, but swapping sibling matches changes it, as do `tied-unknowns-a-first` and `-b-first`. jinaga.js#479 allows a bijection search, so its acceptance criteria predate the standard.
- jinaga-server, **diverges**: feed identity and read coalescing are the skeleton hash (`src/feeds/feed-identity.ts:50-70`). `FeedCache` keeps the last feed written for a hash (jinaga.js `feed-cache.ts:26-44`).
- jinaga.net, absent: specifications are keyed by a SHA-512 of their descriptive text (`Jinaga/Observers/ObservableSource.cs:112,212`; `Jinaga/Identity/IdentityUtilities.cs:20`), which is sensitive to both order and names. Feed hashes are taken from the replicator. `Distribution/Skeleton.cs` is positional by design and unused in production. Today this costs duplicate listeners and `/feeds` requests, not wrong answers.

### D. Authorization, distribution and endpoints

**D1. Store authorization** (`store_correct`, `store_denies`).
- jinaga.js, complies: `authorizationRules.ts:242-272` (well formed, one given, a fact projection, the split, a tail that reads the given refused). The projected type is under B1.
- jinaga-server: n/a. It authorizes whole batches through jinaga.js (`authorization-keystore.ts:264-312`); `mayCreate` re-asks the rules on the current store.
- jinaga.net, complies: `Jinaga/Authorization/AuthorizationEngine.cs:39`, `AuthorizationRuleSpecification.cs`. This is the local engine in `Jinaga.UnitTest`; the production client no longer authorizes saves (jinaga.net#392).

**D2. Distribution** (`Policy.distributes`; a rule's feeds are those of every connected writing, #104).
- jinaga.js, **diverges**: skeletons, not canonical forms (C1); the tuple is ignored; a rule's feeds are its written-order `buildFeeds` (`distribution-rules.ts:103-104`); composition and sub-feed admission (`skeletonContains`) are present. The probe `read` admits where the spec refuses: `alias-beside-members`, `dropped-identity`, `given-named-twice`, `swapped-givens`, `comments-in-the-shared-group`, `sub-feed-not-covered`. It refuses where the spec admits: `feeds-of-another-order`, `alias-under-the-merged-rule`, `merged-under-the-alias-rule`. jinaga.js#479, #480, #477, #478, #362 (open).
- jinaga-server, **diverges**: through jinaga.js, plus the intersected-feed bypass (D7). The probe `read`: 20 of the 27 fact-read vectors' steps differ.
- jinaga.net: n/a (jinaga.net#210).

**D3. Policy validated at load** (`Policy.check`; #101; S1 removes the two limits; since S2 the normalization limit never refuses).
- jinaga.js and jinaga-server, partial: the load checks are in `distribution-rules.ts:102-128`; the server loads rules once at startup (`src/jinaga-server.ts:109-110`).
  - `notRooted`: enforced, stricter (A3).
  - `notWellFormed`: absent. A reserved label loads, and an out-of-scope label fails only because building the skeleton throws.
  - `userNotBound`: absent. A user query with two givens on a one-given rule loads.
  - `notConnectable`: diverges, it refuses by written order (jinaga.js#480).
  - The limits: absent, as the new decision requires.
- jinaga.net: n/a; `ShareTarget` accepts any specification. The checks belong in jinaga.net#210's engine.

**D4. `POST /read`** (#83: per feed, `projectsOutputs`, refusals final). vectors/fact-read.
- jinaga-server, **diverges** (`router.ts:530-565`, `authorization-keystore.ts:163-177`):
  - there is no `projectsOutputs`: `alias-of-a-given`, `alias-as-a-field-and-a-hash` and `alias-in-a-child` get 200 where the spec gives 403;
  - a proof with no feeds is admitted (`the-document`, `alias-without-feeds`, `predecessor-without-feeds`);
  - an anonymous caller (no token) is served under a rule with no user
    query, as the spec now models (jinaga-spec#118; `anonymous-reads-public`
    agrees). One no rule admits is answered 403; the spec answers 401 with
    `WWW-Authenticate: Bearer`, keeping 403 for a named user
    (`readFacts_unauthenticated`; the probe `read` on `anonymous-not-shared`),
    and for a refusal of the request's shape, which both answer 403 to every
    reader (`anonymous-projects-a-given`). No 401 the server sends carries the
    challenge. Drafted; not filed.

  jinaga-server#323 (open, docs); #321 describes the handler. jinaga.js's `canDistributeToAll([])` returns success, which is where the vacuous admission comes from.

**D5. Content read** (#88, #94: `Policy.admits`, T4). vectors/content.
- jinaga-server, partial: `ContentService` (`src/content/content-service.ts:104-131`) ports the request order as it was before jinaga-spec#118: it answers 401 to every reader with no user, before RR-1, where the spec decides an anonymous reader as any other (served under a rule with no user query, 400 for an unbound proof, 403 when no rule matches the proof, 401 with `WWW-Authenticate: Bearer` only when some rule with a user query matches the proof but none admits the reader, 403 when only rules with no user query match and none admits it; `shared-with-everyone`, `anonymous-not-shared`, `anonymous-no-rule-matches`, `anonymous-public-rule-not-returned`, `anonymous-unbound-proof`). It has no HTTP route in production, and its 35 vendored vectors are pinned at spec `c71a068`, before #88; the spec now has 83, in the `rules` format. Neither `Policy.admits` nor Returned is implemented. jinaga-server#280, #311 (need restating), #323.

**D6. Reactive hold** (#65: Reactive derived, 409 at the n-th tick, Denied final).
- jinaga-server, absent: the 5 `hold-*` vectors are skipped (`test/content/contentVectorsSpec.ts:83-89`, "#261 Phase 3"). The `/feeds` "reactive" label means "authorized by intersection", not the spec's Reactive.

**D7. Feed endpoint** (400 `Proof.bound` / 403 to every reader for a feed no rule has / 401 with `WWW-Authenticate: Bearer` to an anonymous reader no rule covers the feed for, 403 to a user / page; no bypass, #93, #118).
- jinaga-server, **diverges**:
  - the `feedPreVerified` bypass is present (`router.ts:764-768`, `authorization-keystore.ts:207-224`). The probe `intersect` reproduces the leaks: Comment 21 and Member 40 on `comments-beside-a-shared-feed`; Member 45 and Removal 46 on `removals-beside-a-shared-feed`;
  - a denied poll is 200 with an empty page, not 403 (`router.ts:801-807`, commented as intended so that the client keeps polling);
  - an anonymous caller gets pages of a feed a rule with no user query covers, as the spec does (jinaga-spec#118); one no rule covers is denied like a user (an empty 200 on a poll, above), where the spec answers 401 with `WWW-Authenticate: Bearer` when some rule with a user query has the feed, and 403 to every reader when no rule has it (`anonymous-feed-no-rule-has`);
  - a reserved label is not 400 (A1);
  - count and type mismatches of the givens are 400 (`router.ts:609-618`).

  jinaga-server#323 item 4 covers the bypass (docs).
- jinaga.js, **diverges**: `NetworkDistribution` (`managers/NetworkManager.ts:108-110,127,147`, used by `JinagaTest`) keeps the same bypass in-process, and `intersectForSubscribe` (`distribution-engine.ts:446`) builds the unsound feeds the server serves. Not filed in jinaga.js.

**D8. Stream wake rule** (#102, `Wake.lean`). vectors/feed-stream.
- jinaga-server, partial: it wakes on a given arriving and on the feed's inverses (`src/feeds/feed-stream-session.ts:138-150,348-406`), not on a covering rule's user query naming the reader, so a denied stream misses its membership arriving (`membership-arrives`). A woken stream re-queries (`router.ts:860-861`), through the bypass for intersected feeds. The change is drafted in `findings.md`, "What wakes a feed's stream"; not filed.
- jinaga.js, **diverges** (its own `ws/authorization-websocket-handler.ts`, which jinaga-server does not use; read from source): distribution is checked once at subscribe, a wake pushes the legacy inverse's facts without re-answering the feed, and it never wakes on a user query, so a revoked reader keeps receiving. jinaga.js#471, #363-#366 (open).

**D9. `/load` record holds only facts tupled for the user now** (`Session.refresh`).
- jinaga-server, **diverges**: `DistributedFactCache` drops batches by age (5 minutes, `src/authorization/distributed-fact-cache.ts:30-34`). It also:
  - records facts served through the bypass;
  - lets any user load a batch recorded for an anonymous reader (`:27`);
  - admits exact references only, not ancestors (narrower than `Replicator.load`).

  The cache is in-process memory. Drafted in `findings.md`; not filed.

**D10. Unique ids per save; store-order independence.**
- jinaga-server, partial: `verifyEnvelopes` recomputes every hash (`router.ts:510-513`), so one reference cannot name two facts. Order independence is broken by fact_id assignment before commit (jinaga-server#203, #207; standing).

**D11. Revocation and the proof cache.** jinaga-server keeps no proof cache (each content read is decided on the current store), so this is n/a; its analogue for `/load` is D9.

## Work list

Ordered so that each item unblocks the next where it can. "New" means no
issue was found for it.

### Spec (jinaga-spec)

1. S1–S5 above (jinaga-spec#113–#117): the isomorphism standard and the
   removal of the limits. S2 (jinaga-spec#114) is in review: the normal form
   is proved, and that a form's canonical key decides equivalence
   (`canonKey_iff`). S3 (jinaga-spec#115) defines the feed identity, so
   C1/C2/D2 work can be checked against vectors; S1 waits on S4 (see S4
   above).
2. **Anonymous readers** (jinaga-spec#118, decided 2026-12-05; done): the
   spec models them. jinaga-server serves `/read` and feeds to an
   unauthenticated caller under rules with no user query (public data), and
   production relies on it. The endpoints read at an optional reader, and a
   rule with no user query is the only kind that admits an anonymous one.
   Refusals follow GraphQL over HTTP's practice for a request with no
   credentials:
   - a refusal of the request's shape reads no store and no reader, and is
     403 to every reader;
   - otherwise a user gets 403;
   - an anonymous reader gets 401 with `WWW-Authenticate: Bearer` only when
     a token could help (on the content read, when some rule with a user
     query matches the proof), and 403 otherwise.

   `/load` refuses nothing, and keeps the records of the two kinds of
   reader apart.
3. **Rooting** (decided 2026-12-05): the spec's `isRootedDeep` stands, and
   jinaga.js relaxes its rule that a match's first condition must be a path
   condition (jinaga.js item 9).
4. Fix `docs/status.md`'s jinaga.net entry (done with this document).

### jinaga.js

1. Canonical forms and the isomorphism standard in `DistributionEngine` and
   `computeFeedHash` (C1, C2, D2). jinaga.js#479 (restate its acceptance for S2
   and S3), #477, #478, #362. Add `given-named-twice`, `group-in-the-tuple`
   and `conditions-in-either-order` to its table.
2. A rule's feeds from every connected writing (D2, D3). jinaga.js#480.
3. Port the spec's `buildFeeds`, reducing given conditions first (A2, A4, A5,
   B3). jinaga.js#463, #449.
4. Retire the legacy `invertSpecification` (B2, D8). jinaga.js#471, #450.
5. **New:** call `wellFormedErrors` at the parser, `DistributionRules.combine`
   and `jinaga.query`, so a reserved label is refused everywhere (A1, D3).
6. **New:** refuse a distribution rule whose user query is not bound
   (`userNotBound`, D3).
7. **New:** remove the pre-verified bypass from `NetworkDistribution`, and
   stop serving `intersectForSubscribe` feeds without a distribution check
   (D7; the server's copy is jinaga-server#323 item 4).
8. **New:** the WebSocket handler re-answers the feed on wake and wakes on
   rules' user queries (D8), or is deprecated.
9. **New:** relax `matchStructureError` (`specification-validation.ts:20-35`)
   from "the first condition is a path condition" to `isRootedDeep` (some
   path condition, at every depth), at the parser and at distribution-rule load
   (A3, D3; decided 2026-12-05).
10. Refuse an authorization rule that projects a type other than `Jinaga.User`
    or `Jinaga.Device`, and move the jinaga-spec pin in the same pull request
    (B1). jinaga.js#525.

### jinaga-server

1. Remove `feedPreVerified` (D7). jinaga-server#323 item 4. This also removes
   its effect on `/load` (D9) and on woken streams (D8).
2. `/read` per the spec: `projectsOutputs`, refuse a proof with no feeds,
   and admit an anonymous reader per jinaga-spec#118: 401 with
   `WWW-Authenticate: Bearer` to one no rule admits, 403 to a named user, on
   `/read`, the feed endpoint and the content read (D4, D5, D7). Drafted (the
   anonymous refusal); not filed. **New** in this repository's tracker: `findings.md` says it is
   not filed, and #323 covers the policy.
3. **New:** answer a denied feed poll with 403, not an empty 200 (D7). The
   stream stays open, as the spec's does.
4. **New:** call `wellFormedErrors` and the rootedness check on `/read`,
   `POST /feeds` and the content proof check (A1, A3, RR-1).
5. Stream wake rule: wake on covering rules' user queries naming the reader
   (D8). Drafted in `findings.md`; not filed.
6. `/load` keeps only facts tupled for the user now, keyed by user and never
   shared from an anonymous record (D9). Drafted; not filed.
7. **New:** reduce given conditions before `buildFeeds`, or refuse them (A5;
   mostly a jinaga.js fix, item 3 there).
8. Route `ContentService`, restate it as `Policy.admits`, and re-pin its
   content vectors to the `rules` format (D5). jinaga-server#280, #311.
9. The reactive hold (D6). jinaga-server#261 Phase 3.
10. Picks up jinaga.js items 1–3 and 5–6 by upgrading its jinaga dependency
    (C1, C2, D2, D3).
11. jinaga-server#233 (SQL `FROM`) and #203/#207 (fact_id order) stand.

### jinaga.net

1. **New:** the conformance loader reads a `hash` projection
   (`Jinaga.Test/Conformance/ConformanceVector.cs:235`). Without it, a re-pin
   fails before the library is tested.
2. Re-pin `Vectors/` from `79d406a` to current, and pin distinct-labels.
3. Rename reused labels instead of refusing (A4, B3). jinaga.net#395.
4. When jinaga.net#210's local distribution engine is built: canonical forms
   under the standard, `Policy.distributes`, `Policy.check` (C1, C2, D2, D3).
   Pin normal-form vectors then.
5. **New:** key listeners and the `/feeds` cache by the canonical form, not by
   the descriptive text (C2). Today this causes only duplicate work.
6. Check whether an authorization rule that projects a type other than
   `Jinaga.User` or `Jinaga.Device` is refused where it is written (B1).

## Vector pins

| library | pin | stale or missing |
|---|---|---|
| jinaga.js | runs against this repo's vectors through the port's runners (`JINAGA_JS`); CI does not | — |
| jinaga-server | content-hash: current; content: `c71a068` (pre-#88, 35 of 83) | content (D5) |
| jinaga.net | `Vectors/`: `79d406a` (2026-11-23); `ContentHash/`: `c71a068` (current); exact-inverse fixture: `65a5d18` | well-formed (8 changed, 1 missing), split (+1), inverse (+1), feeds (+5); distinct-labels and normal-form not pinned |

Re-pinned with the loader fix, jinaga.net passes 631 of 641 conformance and
feed-builder tests; the 10 that fail are A4.

## Outside the spec

The spec does not model these, so no library can be assessed against them:
- `time` projections;
- bookmarks and paging (jinaga-server `?b=`, a limit of 100; jinaga.net `Subscriber.cs`);
- the stream waitlist (jinaga-server caps it at 50,000);
- purge (jinaga-spec#20);
- exactness across batches (jinaga-spec#13);
- jinaga-server's keystore-less mode, `AuthorizationNoOpWithSubscriptions`, which performs no distribution check.

## Re-assessing a row

- **jinaga.js:** in `ports/typescript`, set `JINAGA_JS` to a built checkout and
  run `npm run vectors`, `npm run feeds`, `npm run inverse` and
  `npm run content-hash`. Also run `inverse-diff.ts` against
  `lake exe check-inverse dump`, and the conformance probe
  (`.claude/skills/jinaga-conformance/scripts/probe.mts`: `read`, `intersect`,
  `canonical`, `wellformed`, `disconnected`, `sql`).
- **jinaga-server:** its jest suite, and the probe checks above against the
  jinaga.js version its lockfile pins.
- **jinaga.net:** copy this repo's `vectors/` over `Jinaga.Test/Conformance/Vectors`
  and run `dotnet test Jinaga.Test`. In a cloud session, the SDK installs from
  Ubuntu apt (`dotnet-sdk-10.0`); dot.net is blocked by the proxy.
