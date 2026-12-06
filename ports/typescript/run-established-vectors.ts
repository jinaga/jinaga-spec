// Runs the established feed vectors (vectors/established/) against
// established.ts (jinaga-spec#134).
//
//   npm run --silent established
//
// Each vector is a rule's share specification. The port's writing feeds
// (`writingFeeds`, ./content-store.ts) must be as many as `writingFeeds`, and
// its established feeds (`establish`) as many as `established`, and, where
// the vector lists them, the same feeds in the same order. A request vector
// adds a requested feed: the places of the established feeds the counts check
// leaves (`candidates`) must be `candidates`, and each that corresponds, with
// every correspondence, `correspondences`. The time each vector takes is
// printed: the load is paid once per policy, the request once per feed.
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { correspondences } from "./canonical.ts";
import { writingFeeds } from "./content-store.ts";
import { countsAgree, establish } from "./established.ts";

/** The value as JSON would carry it. */
const asJson = (value: unknown) => JSON.parse(JSON.stringify(value));

const here = dirname(fileURLToPath(import.meta.url));
const vectorsDir = resolve(here, "../../vectors/established");
const vectors = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()
    .map(file => JSON.parse(readFileSync(join(vectorsDir, file), "utf8")));

const problems: string[] = [];
for (const v of vectors) {
    const t0 = performance.now();
    const ws = writingFeeds({ share: v.share, user: null } as any);
    const est = establish(ws);
    const t1 = performance.now();
    if (ws.length !== v.writingFeeds) problems.push(`${v.name}: ${ws.length} writing feeds, expected ${v.writingFeeds}`);
    if (est.length !== v.established) problems.push(`${v.name}: ${est.length} established feeds, expected ${v.established}`);
    if (v.establishedFeeds !== undefined && !isDeepStrictEqual(asJson(est), v.establishedFeeds))
        problems.push(`${v.name}: other established feeds`);
    let request = "";
    if (v.feed !== undefined) {
        const candidates = est.flatMap((e, i) => countsAgree(v.feed, e) ? [i] : []);
        const found = candidates.map(i => ({ established: i, correspondences: correspondences(v.feed, est[i]) }))
            .filter(c => c.correspondences.length > 0);
        if (!isDeepStrictEqual(candidates, v.candidates))
            problems.push(`${v.name}: candidates ${JSON.stringify(candidates)}, expected ${JSON.stringify(v.candidates)}`);
        if (!isDeepStrictEqual(asJson(found), v.correspondences))
            problems.push(`${v.name}: found ${JSON.stringify(found)}, expected ${JSON.stringify(v.correspondences)}`);
        request = `, request ${(performance.now() - t1).toFixed(0)} ms`;
    }
    console.log(`  ${v.name}: load ${(t1 - t0).toFixed(0)} ms${request}`);
}
for (const p of problems) console.log(`FAIL ${p}`);
console.log(`${vectors.length - new Set(problems.map(p => p.split(":")[0])).size} of ${vectors.length} established feed vectors pass`);
process.exit(problems.length === 0 ? 0 : 1);
