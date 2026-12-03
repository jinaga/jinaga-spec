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
| Feed vectors vs jinaga.js `buildFeeds` (misses reported) | `JINAGA_JS=../../../jinaga.js npm run --silent feeds` |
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
npx tsx $P skeleton ../../vectors/content           # jinaga.js skeletonOfSpecification vs skeleton.ts
SHOW=1 npx tsx $P skeleton my-spec.jinaga           # ...and print each feed's skeleton
npx tsx $P read ../../vectors/fact-read             # POST /read as jinaga-server#321 answers it
```

The `read` check replays a fact read vector's saves into a jinaga.js
`MemoryStore`, decides each read with `DistributionEngine.canDistributeToAll`
on `buildFeeds` (the rules combined with `DistributionRules.combine`), and
reports each read whose status differs from the vector's. It models
jinaga-server's handler from its description in jinaga-spec#83, not from its
code; say so when you report it.

The `skeleton` check reports a feed whose skeletons differ only by the
spec's identity edges (`e = d` on an unknown already walked, which jinaga.js
drops: jinaga/jinaga.js#478, a deliberate divergence) as that divergence,
not as a problem. The spec departs from jinaga.js's `permutationsOf` too
(jinaga/jinaga.js#477), which the `read` check shows on
`vectors/fact-read/swapped-givens.json`.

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
