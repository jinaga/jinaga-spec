---
name: jinaga-conformance
description: "Compare jinaga-spec's Lean definitions and TypeScript ports against jinaga.js and jinaga-server on vectors or ad-hoc specifications: well-formedness, disconnection, buildFeeds, and jinaga-server's SQL for each feed. Use when checking whether jinaga.js or jinaga-server agrees with the spec on a new kind of input, reproducing a reviewer's counterexample, or confirming a divergence before recording it in docs/findings.md — instead of writing one-off scripts in the scratchpad."
---

# Conformance against jinaga.js and jinaga-server

## The runners that already exist

`scripts/verify.sh` runs these. Run one directly while iterating, from
`ports/typescript`:

| What | Command |
|---|---|
| Split and well-formedness vectors vs jinaga.js | `JINAGA_JS=../../../jinaga.js npm run --silent vectors` |
| Feed vectors vs jinaga.js `buildFeeds`, held to `grantFeeds` (must all pass) | `JINAGA_JS=../../../jinaga.js npm run --silent feeds` |
| Feed vectors vs the port (must all pass) | `JINAGA_JS=../../../jinaga.js PORT=./feed-builder.ts npm run --silent feeds` |
| Inverse vectors vs jinaga.js / the reference | `npm run --silent inverse`, `PORT=./inverse-candidates.ts npm run --silent inverse` |
| Cascade vectors | `npm run --silent cascade` |
| Fact read vectors vs the port (must all pass) | `npm run --silent fact-read` |
| Lean oracle vs jinaga.js on random specifications | `lake exe check-inverse dump <file> 1`, then `npx tsx inverse-diff.ts <file>` |

## The probe, for everything else

`scripts/probe.mts` (in this skill) runs a specification through jinaga.js and
jinaga-server. Its input is a vector directory, one vector file, or a
`.jinaga` file of specification text:

```bash
cd ports/typescript
P=../../.claude/skills/jinaga-conformance/scripts/probe.mts
npx tsx $P wellformed ../../vectors/well-formed     # validateSpecification + wellFormedErrors
npx tsx $P disconnected ../../vectors/feeds         # detectDisconnectedSpecification
npx tsx $P feeds my-spec.jinaga                     # jinaga.js buildFeeds, as text
npx tsx $P sql ../../vectors/feeds                  # jinaga-server SQL for the vectors' feeds
FEEDS=jinaga npx tsx $P sql ../../vectors/feeds     # ...for jinaga.js's own feeds
npx tsx $P canonical ../../vectors/fact-read        # jinaga.js skeleton equality vs canonical.ts, per pair of feeds
SHOW=1 npx tsx $P canonical ../../vectors/content   # ...and print each pair
npx tsx $P read ../../vectors/fact-read             # POST /read as jinaga-server#321 answers it
npx tsx $P intersect ../../vectors/fact-read        # refused reads whose intersected feeds serve facts (jinaga-spec#93)
npx tsx $P feedhash ../../vectors/feed-identity     # jinaga.js computeFeedHash per pair, against `same` (jinaga-spec#115)
npx tsx $P purge ../../vectors/purge                # jinaga.js buildFeeds on each purge vector: purged facts sent, triggers withheld
npx tsx $P purge-save ../../vectors/purge           # the graph saved in three orders through PurgeManager: purged facts kept
PG=postgres://user:pass@localhost/throwaway PG_RESET_PUBLIC=1 JINAGA_SERVER=../../../jinaga-server \
  npx tsx $P purge-save ../../vectors/purge         # ...with jinaga-server's PostgresStore; drops and recreates schema public, so it refuses without PG_RESET_PUBLIC=1
```

The `feedhash` check runs jinaga.js's `computeFeedHash`
(`src/specification/feed-cache.ts`) on each feed identity vector's feed and
start, prints the hashes, and reports each pair whose hashes are equal where
the spec gives two identities, or differ where it gives one. It also checks
each vector's identity against jinaga.js's primitives,
`urlSafe(computeStringHash(serialization))`, and reports any that differ.

The `read` check replays a fact read vector's saves into a jinaga.js
`MemoryStore`, decides each read with `DistributionEngine.canDistributeToAll`
on `buildFeeds` (the rules combined with `DistributionRules.combine`), and
reports each read whose status differs from the vector's. It models
jinaga-server's handler from its description in jinaga-spec#83, not from its
code; say so when you report it.

The `intersect` check replays the same saves, and for each read the vector
refuses runs `DistributionEngine.intersectForSubscribe`, then reads every feed
of every branch with the givens that feed uses, the reader as
`distributionUser`: what jinaga-server serves the feed's owner through
`feedPreVerified`, with no distribution check. It reports a refused read whose
intersected feeds hold any fact besides the givens, the reader, and the
tuples the spec's own feed endpoint serves the reader for that read (the
vector's `feeds`) (jinaga-spec#93: `comments-beside-a-shared-feed` and
`removals-beside-a-shared-feed`, and no other vector). It runs jinaga.js's
engine on a `MemoryStore`, not jinaga-server's router or its SQL; say so when
you report it.

The `canonical` check compares, for each feed of a vector's specification and
each feed of its rules' share specifications, whether jinaga.js's skeletons
are equal with whether the spec's canonical forms are equivalent
(jinaga-spec#88). Every disagreement is reported: the spec departs from
jinaga.js on purpose where jinaga.js numbers facts in walk order
(jinaga/jinaga.js#362), drops an identity (jinaga/jinaga.js#478) or ignores
the tuple, so read each report against those before calling it new. A `.jinaga`
file has no rules, so the check needs a vector. The spec departs from
jinaga.js's `permutationsOf` too (jinaga/jinaga.js#477), which the `read`
check shows on `vectors/fact-read/swapped-givens.json`.

`JINAGA_JS` and `JINAGA_SERVER` default to sibling checkouts. The probe exits 1 when it reports any problem, and a `.jinaga` file must hold one specification and nothing after it. The `sql`
check runs jinaga-server's SQL builder only. It doesn't run a database, so a
query that builds may still return wrong rows. Say so when you report it.

Put a reviewer's counterexample in a `.jinaga` file in the scratchpad and
probe it, rather than writing a new script. If you need a check the probe
lacks, add a case to `probe.mts` so the next run has it.

## Reporting a divergence

For each disagreement, record in `docs/findings.md`:
- the input (vector name or specification text);
- what jinaga.js or jinaga-server does, with exact error text;
- what the spec does, and the theorem that says why.

Note the jinaga.js version (`node_modules/jinaga/package.json` in
jinaga-server, or `git -C ../jinaga.js log -1 --oneline`). If the divergence
should be filed, use the `file-divergence` skill.
