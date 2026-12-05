// Runs the membership vectors (vectors/membership/) against membership.ts
// (jinaga-spec#116).
//
//   npm run --silent membership
//   npx tsx run-membership-vectors.ts DIR    # other vectors, e.g. check-feeds membership-timing's
//
// Each vector is a rule's share specification and a requested feed. The
// port's search (`correspondencesOf`) must find exactly `correspondences`:
// the maps of the feed's givens to the rule's normal form's under which some
// feed of a connected writing of the rule is one with the requested feed. A
// vector that carries `normalForm` asks the port's normal form to be it, and
// one that carries `expected` instead asks only whether the rule shares the
// feed. The time each takes is printed.
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { correspondencesOf, normalFormOf } from "./membership.ts";

/** The value as JSON would carry it. */
const asJson = (value: unknown) => JSON.parse(JSON.stringify(value));

const here = dirname(fileURLToPath(import.meta.url));
const vectorsDir = process.argv[2] ? resolve(process.argv[2]) : resolve(here, "../../vectors/membership");
const vectors = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()
    .map(file => JSON.parse(readFileSync(join(vectorsDir, file), "utf8")));

const problems: string[] = [];
for (const v of vectors) {
    const rule = { share: v.share, user: null } as any;
    const t0 = performance.now();
    const n = normalFormOf(rule);
    if (v.normalForm !== undefined && !isDeepStrictEqual(asJson(n), v.normalForm))
        problems.push(`${v.name}: another normal form`);
    const t1 = performance.now();
    const found = correspondencesOf(rule, v.feed);
    const t2 = performance.now();
    if (v.correspondences !== undefined && !isDeepStrictEqual(found, v.correspondences))
        problems.push(`${v.name}: found ${JSON.stringify(found)}, expected ${JSON.stringify(v.correspondences)}`);
    if (v.expected !== undefined && (found.length > 0) !== v.expected)
        problems.push(`${v.name}: shares ${found.length > 0}, expected ${v.expected}`);
    console.log(`  ${v.name}: normal form ${(t1 - t0).toFixed(0)} ms, search ${(t2 - t1).toFixed(0)} ms`);
}
for (const p of problems) console.log(`FAIL ${p}`);
console.log(`${vectors.length - new Set(problems.map(p => p.split(":")[0])).size} of ${vectors.length} membership vectors pass`);
process.exit(problems.length === 0 ? 0 : 1);
