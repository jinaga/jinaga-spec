// Runs the purge vectors (vectors/purge/) against the port (./purge.ts).
//
//   npm run --silent purge
//
// For each vector (jinaga-spec#165 T19): the port's purge form, purge tags and
// feeds equal the vector's; what they deliver, what the form permits, the
// check `withholdPChecks` and `WithholdsP` at the purge's part agree; and the
// purge's triggers, the facts it keeps, what the feeds deliver from the purged
// graph, and the hypothesis `purgeSpares` agree. Where `spares` holds, the
// feeds deliver from the purged graph what they deliver from the graph
// (`purge_withheld`); where it does not, they send a fact the purge removes.
// The T19b checks (guarded read, shaped and topped purge conditions, the
// roots, purge on save, `sparesTriggers`) agree, the feeds of each guarded read
// deliver the triggers of every root they deliver, and a vector is marked
// as outside the guarantee (`givenUp`) whenever its read is not guarded.
// jinaga.js has no purge input to `buildFeeds`, so this runner reads no
// jinaga.js.

import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { deliverAll, permitted, withholdPChecks, withholdsPOn } from "./grant.ts";
import { same as eq } from "./withhold.ts";
import { deliversTriggers, feedsUnder, isGuardedRead, isShaped, isTopped, purge, purgeForm, purgeKeeps, purgeRoots, purgeSpares,
    purgeTags, roots, sparesTriggers, triggers } from "./purge.ts";

const here = dirname(fileURLToPath(import.meta.url));
const vectorsDir = join(resolve(process.env.VECTORS ?? join(here, "../../vectors")), "purge");

const ids = (xs: Iterable<number>) => [...new Set(xs)].sort((a, b) => a - b);

let failures = 0, count = 0;
for (const file of readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()) {
    const v = JSON.parse(readFileSync(join(vectorsDir, file), "utf8"));
    const s = v.specification, pcs = v.purgeConditions.map((p: any) => p.specification), g = v.graph, r = v.root;
    const env = new Map<string, number>(Object.entries(v.givens) as [string, number][]);
    const t = purgeForm(pcs, s), pg = purgeTags(pcs, t), fs = feedsUnder(pcs, s);
    const purged = purge(g, pcs, r);
    const got: Record<string, unknown> = {
        purgeForm: t,
        purgeTags: pg,
        feeds: fs,
        delivered: ids(deliverAll(fs, g, env)),
        permitted: ids(permitted(t, g, env, pg)),
        withholdPChecks: withholdPChecks(t, fs, pg),
        withholdsP: withholdsPOn(t, fs, g, env, purgeKeeps(g, pcs, r), pg),
        spares: purgeSpares(t, pg, pcs, g, env, r),
        triggers: ids(triggers(g, pcs, r)),
        kept: ids(purged.map((f: any) => f.id)),
        deliveredFromPurge: ids(deliverAll(fs, purged, env)),
        guardedRead: isGuardedRead(pcs, s),
        shaped: pcs.map(isShaped),
        topped: pcs.map(isTopped),
        deliversTriggers: deliversTriggers(pcs, fs, g, env),
        roots: ids(roots(g, pcs)),
        sparesTriggers: sparesTriggers(g, pcs),
        purgedRoots: ids(purgeRoots(g, pcs).map((f: any) => f.id)),
    };
    for (const [key, value] of Object.entries(got)) {
        const expected = key === "purgeForm" ? v.expected.purgeForm.specification
            : key === "feeds" ? v.expected.feeds.map((f: any) => f.specification) : v.expected[key];
        if (!eq(value, expected)) {
            failures++;
            console.log(`FAIL ${v.name}: ${key} is ${JSON.stringify(value)}, expected ${JSON.stringify(expected)}`);
        }
    }
    if (got.spares === true && !eq(got.delivered, got.deliveredFromPurge)) {
        failures++;
        console.log(`FAIL ${v.name}: spares holds, but the feeds deliver ${JSON.stringify(got.deliveredFromPurge)} from the purge`);
    }
    // A negative vector of `purgeSpares` shows the purge statement needs it: the feeds send a fact the purge removes.
    if (got.spares === false && (got.delivered as number[]).every(purgeKeeps(g, pcs, r))) {
        failures++;
        console.log(`FAIL ${v.name}: spares fails, but the feeds send nothing the purge removes`);
    }
    // Trigger delivery for guarded reads: the feeds of a guarded read deliver every trigger of each root they deliver.
    if (got.guardedRead === true && got.deliversTriggers !== true) {
        failures++;
        console.log(`FAIL ${v.name}: a guarded read, but its feeds deliver a root without its triggers`);
    }
    // A vector whose read is not guarded is outside the guarantee, and says what is given up.
    if (got.guardedRead === false && !(typeof v.givenUp === "string" && v.givenUp !== "")) {
        failures++;
        console.log(`FAIL ${v.name}: guardedRead is ${got.guardedRead}, but givenUp is ${JSON.stringify(v.givenUp)}`);
    }
    count++;
}
console.log(`${count - failures} of ${count} purge vectors pass`);
if (failures > 0 || count === 0) process.exit(1);
