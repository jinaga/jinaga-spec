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
//   - the givens coloured by type only, their start facts listed in the order
//     the labelling numbers them, whichever of symmetric givens that is;
//   - under the design before jinaga-spec#129 (the least key over the
//     orderings of the givens, the form keyed inside each): the givens in the
//     first ordering by type that gives the least form, and the first
//     ordering by type and start fact, not the least.
// And one that is right and must give every vector's key: the givens written
// in the reverse order.
//
// With a jinaga.js checkout, it also checks every identity against jinaga.js's
// own primitives: `urlSafe(computeStringHash(serialization))`
// (src/util/encoding.ts). Not `computeObjectHash` of the key, whose canonical
// JSON writes a top-level array as an object.
//
// It also times the key on feeds with 3 to 8 givens: of distinct types, and of
// one type with one start fact (TIMING=1).
import { isDeepStrictEqual } from "node:util";
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { canon, form, noColour } from "./canonical.ts";
import { compareKeys, listKey, minByKey, nameKey } from "./label.ts";
import type { Key } from "./label.ts";
import { feedForm, feedOf, feedSpec, identity, key, refKey, start, text, typeAndStart, used } from "./feed-identity.ts";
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

// The design before jinaga-spec#129, for its mutants.
/** Every order of the items: the first inserted at each place of each order of the rest. */
const orderings = <T>(l: T[]): T[][] => l.length === 0 ? [[]] :
    orderings(l.slice(1)).flatMap(o => Array.from({ length: o.length + 1 }, (_, i) => [...o.slice(0, i), l[0], ...o.slice(i)]));
const sortedBy = <T>(key: (x: T) => Key, l: T[]): boolean =>
    l.every((a, i) => i + 1 >= l.length || compareKeys(key(a), key(l[i + 1])) <= 0);
const leastKey = (ks: Key[]): Key => ks.length === 0 ? [] : minByKey(k => k, ks[0], ks.slice(1));
const keyIn = (f: Feed, o: Feed["given"]): Key =>
    [...listKey(([t, r]) => [...nameKey(t), ...refKey(r)], o.map(typeAndStart)), ...formKey(f, o)];

const noStarts = (f: Feed): Feed => ({ ...f, given: f.given.map(([l]) => [l, { type: l.type, hash: "" }]) });
const formKey = (f: Feed, o: Feed["given"]): Key => canon(o.map(([l]) => l.name), form(feedSpec(f)))[1];
const mutants: [string, (f: Feed) => Key][] = [
    ["start facts in written given order", f => [...key(noStarts(f)), ...listKey(refKey, f.given.map(([, r]) => r))]],
    ["ignoring the start facts", f => key(noStarts(f))],
    ["givens coloured by type only, start facts in canonical order", f => {
        const [o, k] = canon([], feedForm(f), noColour);
        return [...k, ...listKey(refKey, o.flatMap(x => { const e = start(f, x); return e ? [e[1]] : []; }))];
    }],
    ["an indexing that depends on the assignment picked", f => {
        const byType = orderings(used(f)).filter(o => sortedBy(([l]) => nameKey(l.type), o));
        const least = leastKey(byType.map(o => formKey(f, o)));
        const o = byType.find(o => isDeepStrictEqual(formKey(f, o), least));
        return o ? keyIn(f, o) : [];
    }],
    ["the first sorted ordering, not the least", f => {
        const o = orderings(used(f)).find(o => sortedBy(([l, r]) => [...nameKey(l.type), ...refKey(r)], o));
        return o ? keyIn(f, o) : [];
    }],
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
    const reversed = (h: Feed): Feed => ({ ...h, given: [...h.given].reverse() });
    if (!isDeepStrictEqual(key(reversed(f)), key(f)) || !isDeepStrictEqual(key(reversed(g)), key(g)))
        problems.push(`${v.name}: the givens written in the reverse order change the key`);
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
        console.log(`  ${n} givens${oneType ? " of one type and start fact" : " of distinct types"}: ${(performance.now() - t).toFixed(0)} ms`);
    };
    for (const oneType of [false, true]) for (let n = 3; n <= 8; n++) timed(n, oneType);
}

if (problems.length > 0) {
    for (const p of problems) console.log(`FAIL: ${p}`);
    process.exit(1);
}
console.log(`feed identity vectors pass: ${vectors.length}; feed identity mutants caught: ${mutants.length}` +
    (computeStringHash ? `; identities agree with jinaga.js's computeStringHash at ${jinagaJs}` : ""));
