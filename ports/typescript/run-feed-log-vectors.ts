// Runs the feed log vectors (vectors/feed-log/) against the merged append.
//
//   npm run --silent feed-log
//   PORT=./my-feed-log.ts npm run --silent feed-log
//
// The log under test is feed-log.ts's, or the module PORT names, which must
// export a `FeedLog` class of the same shape: `step(event)` applies one event
// of a vector, and `pageOf(reader, limit)` answers what a read would return
// now, as `[rows, bookmark]` with each row `{ pos, tup }`. Every read's page
// and bookmark must equal its `expected`, in order.
//
// The mutants of the protocol run in Lean (FeedLogMutants.lean), where the
// generator requires that each is caught by a named vector.
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const vectorsDir = join(resolve(process.env.VECTORS ?? join(here, "../../vectors")), "feed-log");
const { FeedLog } = await import(pathToFileURL(resolve(process.env.PORT ?? join(here, "feed-log.ts"))).href);

let failures = 0;
const files = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort();
for (const file of files) {
    const v = JSON.parse(readFileSync(join(vectorsDir, file), "utf8"));
    const log = new FeedLog();
    v.steps.forEach((step: any, i: number) => {
        const { expected, ...event } = step;
        if (expected !== undefined) {
            const [rows, bookmark] = log.pageOf(event.read.reader, event.read.limit);
            const actual = { page: rows.map((r: any) => ({ position: r.pos, tuple: r.tup })), bookmark };
            if (!isDeepStrictEqual(actual, expected)) {
                failures++;
                console.log(`FAIL ${v.name}, step ${i}: expected ${JSON.stringify(expected)}, got ${JSON.stringify(actual)}`);
            }
        }
        log.step(event);
    });
}
if (failures > 0) {
    console.log(`FAIL: ${failures} feed log steps differ`);
    process.exit(1);
}
console.log(`${files.length} feed log vectors pass`);
