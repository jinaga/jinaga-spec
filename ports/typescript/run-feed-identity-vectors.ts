// Runs the feed identity vectors (vectors/feed-identity/) against
// feed-identity.ts.
//
//   npm run --silent feed-identity
//   JINAGA_JS=/path/to/jinaga.js npm run --silent feed-identity
//
// Each vector is a feed (a specification with no projection) and the fact
// each given starts from. The port's serialization (`text`) and identity must
// equal the vector's byte for byte, or both be null where the feed has none.
// A pair carries a second feed, and `same`: whether the two are one feed, so
// have one identity.
//
// Mutants of the identity, here and not in the port, each of which some pair
// must catch (the Lean generator checks the rest, Vectors.lean):
//   - the start facts in the order the givens are written;
//   - ignoring the start facts;
//   - the givens in the first ordering by type that gives the least form,
//     whichever assignment of symmetric givens that is;
//   - the first ordering by type and start fact, not the least.
//
// With a jinaga.js checkout, it also checks every identity against jinaga.js's
// own primitives: `urlSafe(computeStringHash(serialization))`
// (src/util/encoding.ts). Not `computeObjectHash` of the key, whose canonical
// JSON writes a top-level array as an object.
//
// It also times the key on feeds with many givens: of distinct types, and of
// one type with one start fact (TIMING=1).
import { isDeepStrictEqual } from "node:util";
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { canon, form } from "./canonical.ts";
import { listKey, nameKey } from "./label.ts";
import type { Key } from "./label.ts";
import { candidates, feedOf, feedSpec, identity, key, keyIn, leastKey, orderings, refKey, sortedBy, text, used } from "./feed-identity.ts";
import type { Feed } from "./feed-identity.ts";

const here = dirname(fileURLToPath(import.meta.url));
const vectorsDir = resolve(here, "../../vectors/feed-identity");
const vectors = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()
    .map(file => JSON.parse(readFileSync(join(vectorsDir, file), "utf8")));

const jinagaJs = resolve(process.env.JINAGA_JS ?? join(here, "../../../jinaga.js"));
const encoding = join(jinagaJs, "src/util/encoding.ts");
const computeStringHash: ((s: string) => string) | undefined =
    existsSync(encoding) ? (await import(pathToFileURL(encoding).href)).computeStringHash : undefined;
const urlSafe = (h: string) => h.replace(/\+/g, "-").replace(/\//g, "_").replace(/=/g, "");

const problems: string[] = [];
const check = (name: string, f: Feed | undefined, serialization: string | null, id: string | null) => {
    if ((f ? text(f) : null) !== serialization) problems.push(`${name}: another serialization`);
    if ((f ? identity(f) : null) !== id) problems.push(`${name}: another identity`);
    if (computeStringHash && serialization !== null && urlSafe(computeStringHash(serialization)) !== id)
        problems.push(`${name}: jinaga.js's urlSafe(computeStringHash(serialization)) is not the identity`);
};

const noStarts = (f: Feed): Feed => ({ ...f, given: f.given.map(([l]) => [l, { type: l.type, hash: "" }]) });
const formKey = (f: Feed, o: Feed["given"]): Key => canon(o.map(([l]) => l.name), form(feedSpec(f)))[1];
const mutants: [string, (f: Feed) => Key][] = [
    ["start facts in written given order", f => [...key(noStarts(f)), ...listKey(refKey, f.given.map(([, r]) => r))]],
    ["ignoring the start facts", f => key(noStarts(f))],
    ["an indexing that depends on the assignment picked", f => {
        const byType = orderings(used(f)).filter(o => sortedBy(([l]) => nameKey(l.type), o));
        const least = leastKey(byType.map(o => formKey(f, o)));
        const o = byType.find(o => isDeepStrictEqual(formKey(f, o), least));
        return o ? keyIn(f, o) : [];
    }],
    ["the first sorted ordering, not the least", f => keyIn(f, candidates(f)[0])],
];
const caught = new Set<string>();

for (const v of vectors) {
    const f = feedOf(v.feed, v.start);
    check(v.name, f, v.serialization, v.identity);
    if (v.otherFeed === undefined) continue;
    const g = feedOf(v.otherFeed, v.otherStart);
    check(`${v.name} (other)`, g, v.otherSerialization, v.otherIdentity);
    if ((v.identity === v.otherIdentity) !== v.same) problems.push(`${v.name}: same is ${v.same}, the identities say otherwise`);
    if (!f || !g) continue;
    for (const [label, m] of mutants)
        if (isDeepStrictEqual(m(f), m(g)) !== v.same) caught.add(label);
}
for (const [label] of mutants)
    if (!caught.has(label)) problems.push(`no vector catches the mutant "${label}"`);

if (process.env.TIMING) {
    // A document with a path to each of n givens: of n types, or n of one type from one fact.
    const timed = (n: number, oneType: boolean) => {
        const given = Array.from({ length: n }, (_, i) => ({ name: `g${i}`, type: oneType ? "Group" : `Type${i}` }));
        const f: Feed = {
            given: given.map(l => [l, { type: l.type, hash: "h" }]),
            matches: [{ unknown: { name: "d", type: "Document" }, conditions: given.map((l, i) =>
                ({ type: "path" as const, rolesLeft: [{ name: `r${i}`, predecessorType: l.type }], labelRight: l.name, rolesRight: [] })) }],
        };
        const t = performance.now();
        key(f);
        console.log(`  ${n} givens${oneType ? " of one type and start fact" : " of distinct types"}: ${candidates(f).length} candidates, ${(performance.now() - t).toFixed(0)} ms`);
    };
    for (const n of [8, 9, 12]) timed(n, false);
    timed(7, true);
}

if (problems.length > 0) {
    for (const p of problems) console.log(`FAIL: ${p}`);
    process.exit(1);
}
console.log(`feed identity vectors pass: ${vectors.length}; feed identity mutants caught: ${mutants.length}` +
    (computeStringHash ? `; identities agree with jinaga.js's computeStringHash at ${jinagaJs}` : ""));
