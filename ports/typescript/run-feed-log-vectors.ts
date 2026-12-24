// Runs the feed log vectors against the TypeScript port of the model, not
// against jinaga-server: vectors/feed-log/ against the merged append
// (`FeedLog`), vectors/feed-log-upgrade/ against the rolling upgrade
// (`FeedLog158`), and vectors/feed-log-cache/ against the watermark cache
// (`FeedLogCache`, feed-log-cache.ts, or the module CACHE_PORT names), and
// vectors/feed-log-recovery/ against crash recovery (`FeedLogRecovery`,
// feed-log-recovery.ts, or the module RECOVERY_PORT names).
//
//   npm run --silent feed-log
//   PORT=./my-feed-log.ts npm run --silent feed-log
//
// The logs under test are feed-log.ts's, or those the module PORT names, which
// must export `FeedLog` and `FeedLog158` classes of the same shape:
// `step(event)` applies one event of a vector, and `pageOf(reader, limit)`
// answers what a read would return now, as `[rows, bookmark]` with each row
// `{ pos, tup }`. Every read's page and bookmark must equal its `expected`, in
// order. A recovery vector's expected is the state after its last step: the
// committed facts, the rows, the removed tuples, m, the tuples served, and reader 0's bookmark and
// the rows it was served. A cache vector's expected answer also has the bookmark's generation
// and whether the cache answered; the cache port answers through
// `answerOf(event)`, as `[rows, bookmark, cached]`, for a read or a statement.
//
// The mutants of the protocol run in Lean (FeedLogMutants.lean), where the
// generator requires that each is caught by a named vector.
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const vectorsRoot = resolve(process.env.VECTORS ?? join(here, "../../vectors"));
const { FeedLog, FeedLog158 } = await import(pathToFileURL(resolve(process.env.PORT ?? join(here, "feed-log.ts"))).href);
const { FeedLogCache } = await import(pathToFileURL(resolve(process.env.CACHE_PORT ?? join(here, "feed-log-cache.ts"))).href);
const { FeedLogRecovery } = await import(pathToFileURL(resolve(process.env.RECOVERY_PORT ?? join(here, "feed-log-recovery.ts"))).href);

let failures = 0;
let count = 0;
for (const [kind, Log] of [["feed-log", FeedLog], ["feed-log-upgrade", FeedLog158]] as const) {
    const vectorsDir = join(vectorsRoot, kind);
    const files = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort();
    count += files.length;
    for (const file of files) {
        const v = JSON.parse(readFileSync(join(vectorsDir, file), "utf8"));
        const log = new Log();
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
}
{
    const vectorsDir = join(vectorsRoot, "feed-log-cache");
    const files = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort();
    count += files.length;
    for (const file of files) {
        const v = JSON.parse(readFileSync(join(vectorsDir, file), "utf8"));
        const log = new FeedLogCache();
        v.steps.forEach((step: any, i: number) => {
            const { expected, ...event } = step;
            const answer = log.answerOf(event);
            const actual = answer === undefined ? undefined : {
                page: answer[0].map((r: any) => ({ position: r.pos, tuple: r.tup })),
                bookmark: answer[1],
                cached: answer[2]
            };
            if (!isDeepStrictEqual(actual, expected)) {
                failures++;
                console.log(`FAIL ${v.name}, step ${i}: expected ${JSON.stringify(expected)}, got ${JSON.stringify(actual)}`);
            }
            log.step(event);
        });
    }
}
{
    const vectorsDir = join(vectorsRoot, "feed-log-recovery");
    const files = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort();
    count += files.length;
    const rows = (rs: any[]) => rs.map((r: any) => ({ position: r.pos, tuple: r.tup }));
    for (const file of files) {
        const v = JSON.parse(readFileSync(join(vectorsDir, file), "utf8"));
        const log = new FeedLogRecovery(v.feed);
        v.steps.forEach((event: any) => log.step(event));
        const reader = log.reader(0);
        const actual = {
            facts: log.facts,
            rows: rows(log.db.rows),
            removed: log.db.removed,
            high: log.high,
            served: log.served(),
            reader: { bookmark: reader.bookmark, got: rows(reader.got) }
        };
        if (!isDeepStrictEqual(actual, v.expected)) {
            failures++;
            console.log(`FAIL ${v.name}: expected ${JSON.stringify(v.expected)}, got ${JSON.stringify(actual)}`);
        }
    }
}
if (failures > 0) {
    console.log(`FAIL: ${failures} feed log steps differ`);
    process.exit(1);
}
console.log(`${count} feed log vectors pass`);
