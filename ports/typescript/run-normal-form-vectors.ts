// Runs the normal form vectors (vectors/normal-form/) against writings.ts and
// content-store.ts.
//
//   npm run --silent normal-form
//
// Each vector is the share specification of a rule whose unknowns tie for
// the next number. The port's normal form (`normalize`) must equal
// `normalForm`, unless that is null: the fuel refuses the rule, and its normal
// form is not asked for. What the search for the share specification's normal
// form leaves of `normalizeFuel` must equal `shareFuelLeft`, and what the
// searches for the rule's normal forms leave, `fuelLeft` (`Rule.fuelLeft`);
// null where they need more.
//
// Two mutants of the search must each fail some vector: one that prunes no
// tie, and one that prunes every tie but the first, symmetry or not.
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import type { Same } from "./writings.ts";
import { eraseProjection, normalize, normalizeWithin, orderingsWithin, scoreOf, unknowns } from "./writings.ts";
import { fuelLeft, normalizeFuel } from "./content-store.ts";

/** The value as JSON would carry it. */
const asJson = (value: unknown) => JSON.parse(JSON.stringify(value));

const here = dirname(fileURLToPath(import.meta.url));
const vectorsDir = resolve(here, "../../vectors/normal-form");
const vectors = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()
    .map(file => JSON.parse(readFileSync(join(vectorsDir, file), "utf8")));

const problems: string[] = [];
for (const v of vectors) {
    const found = normalizeWithin(normalizeFuel, v.share);
    if ((found?.[1] ?? null) !== v.shareFuelLeft)
        problems.push(`${v.name}: share fuel left ${found?.[1]}, expected ${v.shareFuelLeft}`);
    if (v.normalForm !== null && !isDeepStrictEqual(asJson(normalize(v.share)), v.normalForm))
        problems.push(`${v.name}: another normal form`);
    if (v.normalForm !== null && found && !isDeepStrictEqual(asJson(found[0]), v.normalForm))
        problems.push(`${v.name}: normalizeWithin gives another normal form`);
    const left = fuelLeft(normalizeFuel, { share: v.share } as any);
    if ((left ?? null) !== v.fuelLeft) problems.push(`${v.name}: fuel left ${left}, expected ${v.fuelLeft}`);
}
for (const p of problems) console.log(`FAIL ${p}`);
console.log(`${vectors.length - new Set(problems.map(p => p.split(":")[0])).size} of ${vectors.length} normal form vectors pass`);

/** What the search for the share's normal form leaves of the fuel, its ties pruned by `same`. */
const shareFuelLeftWith = (same: Same, s: any): number | null => {
    const e = { ...s, projection: eraseProjection(s.projection) };
    return orderingsWithin(scoreOf(e), same, normalizeFuel, [], unknowns(e))?.[0] ?? null;
};
const mutants: [string, Same][] = [
    ["prune no tie", () => false],
    ["prune every tie but the first, symmetry or not", () => true],
];
let missed = 0;
for (const [label, same] of mutants) {
    if (vectors.every(v => shareFuelLeftWith(same, v.share) === v.shareFuelLeft)) {
        missed++;
        console.log(`FAIL no normal form vector catches the mutant "${label}"`);
    }
}
console.log(`${mutants.length - missed} of ${mutants.length} normal form mutants caught`);
process.exit(problems.length === 0 && missed === 0 ? 0 : 1);
