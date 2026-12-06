// Runs the established feed vectors (vectors/established/) against
// established.ts (jinaga-spec#134).
//
//   npm run --silent established
//
// Each vector is a rule's share specification. The port's writing feeds
// (`writingFeeds`, ./content-store.ts) must be as many as `writingFeeds`, and
// its established feeds (`establish`) as many as `established`, and, where
// the vector lists them, the same feeds in the same order. A request vector
// adds a requested feed: the size of its request (`request`, collapsed) must
// be `requestSize`; the places of the established feeds the counts check
// leaves `counted`, of those the size check leaves `sized`, and of those the
// histogram check leaves (`candidates`) `candidates`; and each candidate that
// corresponds, with every correspondence, `correspondences`. The time each
// vector takes is printed: the load is paid once per policy, the request once
// per feed.
//
// The request also runs with each mutant below in place of one of its steps
// (`establishedMutants`, ContentMutants.lean, but for the two that change the
// load), and each mutant must fail some vector: the vectors' `catches` in Lean
// (EstablishedCases.lean), here.
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { bijections, canon, canonical, eraseDups, equivalent, form, formEdgeKey, formNum, keyEq, labelEq, usedGiven } from "./canonical.ts";
import type { Form, Pairs } from "./canonical.ts";
import { writingFeeds } from "./content-store.ts";
import { countsAgree, establish, firstOfKeys, formCountsAgree, histogram, request, size } from "./established.ts";
import type { Specification } from "./well-formed.ts";

/** The request's steps, each one a mutant may change (`EstablishedMutant`, ContentMutants.lean). */
interface Mutant {
    counts: (f: Specification, e: Specification) => boolean;
    request: (f: Specification) => Form;
    size: boolean;
    histogram: (f: Specification, r: Form, e: Specification) => boolean;
    correspondences: (f: Specification, r: Form, e: Specification) => Pairs[];
    firstFeed: boolean;
}

/** The correspondences of `f` to `e`, labelling `r` in place of `f`'s request (`labelWith`). */
const labelWith = (f: Specification, r: Form, e: Specification): Pairs[] =>
    !(canonical(f) && canonical(e)) ? [] : bijections(usedGiven(f), usedGiven(e)).filter(gamma =>
        keyEq(canon(gamma.map(p => p[0]), r)[1], canon(gamma.map(p => p[1]), form(e))[1]));

const reference: Mutant = {
    counts: countsAgree,
    request,
    size: true,
    histogram: (f, r, e) => bijections(usedGiven(f), usedGiven(e)).some(gamma =>
        keyEq(histogram(gamma.map(p => p[0]), r), histogram(gamma.map(p => p[1]), form(e)))),
    correspondences: labelWith,
    firstFeed: false,
};

/** The first of each class under `same`, in order (`firstBy`). */
const firstBy = <T>(same: (a: T, b: T) => boolean, xs: T[]): T[] =>
    xs.reduce((kept: T[], x) => kept.some(k => same(k, x)) ? kept : [...kept, x], []);

type Edges = (outer: string[], names: string[], es: Form["edges"]) => Form["edges"];
/** The path conditions `collapse` keeps: the first of each edge key (`keyEdges`). */
const keyEdges: Edges = (outer, names, es) => firstOfKeys(formEdgeKey(formNum(outer, names)), es);

/** `collapse`, its path conditions those `edges` keeps, its conditions the first of each class under `same`, collapsed themselves only if `deep` (`collapseWith`). */
const collapseWith = (edges: Edges, same: (N: string[], c: Form, d: Form) => boolean, deep: boolean) => function go(outer: string[], F: Form): Form {
    const names = F.nodes.map(l => l.name);
    const N = [...names, ...outer];
    return {
        exists: F.exists, nodes: F.nodes, typed: eraseDups(F.typed, labelEq),
        edges: edges(outer, names, F.edges),
        conds: firstBy((c, d) => same(N, c, d), F.conds.map(c => deep ? go(N, c) : c)),
    };
};
const sameKey = (N: string[], c: Form, d: Form) => keyEq(canon(N, c)[1], canon(N, d)[1]);
const givenNames = (f: Specification) => usedGiven(f).map(l => l.name);

const mutants: [string, Partial<Mutant>][] = [
    ["established: keep only the first correspondence", { correspondences: (f, r, e) => labelWith(f, r, e).slice(0, 1) }],
    ["established: stop at the first established feed that corresponds", { firstFeed: true }],
    ["established: compute a correspondence to every established feed", { counts: () => true }],
    ["established: count the facts only", { counts: (f, e) => form(f).nodes.length === form(e).nodes.length }],
    ["established: count the conditions",
        { counts: (f, e) => countsAgree(f, e) && form(f).conds.length === form(e).conds.length }],
    ["established: counts ignore the used givens' types", { counts: (f, e) => formCountsAgree(form(f), form(e)) }],
    ["established: every bijection of the givens once the feeds are equivalent, ignoring start facts",
        { correspondences: (f, _, e) => equivalent(f, e) ? bijections(usedGiven(f), usedGiven(e)) : [] }],
    ["established: pair the givens in the order they are written",
        { correspondences: (f, _, e) => equivalent(f, e) ? [givenNames(f).map((a, i) => [a, givenNames(e)[i]] as [string, string])] : [] }],
    ["request: skip the collapse", { request: form }],
    ["request: collapse the top level only",
        { request: f => collapseWith(keyEdges, sameKey, false)(givenNames(f), form(f)) }],
    ["request: collapse conditions whose counts agree",
        { request: f => collapseWith(keyEdges, (_, c, d) => formCountsAgree(c, d), true)(givenNames(f), form(f)) }],
    ["request: deduplicate path conditions as written",
        { request: f => collapseWith((_, __, es) => eraseDups(es, (a, b) => isDeepStrictEqual(a, b)), sameKey, true)(givenNames(f), form(f)) }],
    ["request: no size check", { size: false }],
    ["request: no histogram check", { histogram: () => true }],
    ["request: histogram with the givens in the order they are written",
        { histogram: (f, r, e) => keyEq(histogram(givenNames(f), r), histogram(givenNames(e), form(e))) }],
];

/** What a request answers, as the mutant `m` takes its steps (`EstablishedMutant.answer`). */
function answer(m: Mutant, est: Specification[], f: Specification) {
    const r = m.request(f);
    const counted = est.flatMap((e, i) => m.counts(f, e) ? [i] : []);
    const sized = counted.filter(i => !m.size || size(r) <= size(form(est[i])));
    const candidates = sized.filter(i => m.histogram(f, r, est[i]));
    const found = candidates.map(i => ({ established: i, correspondences: m.correspondences(f, r, est[i]) }))
        .filter(c => c.correspondences.length > 0);
    return { requestSize: size(r), counted, sized, candidates, correspondences: m.firstFeed ? found.slice(0, 1) : found };
}

/** The value as JSON would carry it. */
const asJson = (value: unknown) => JSON.parse(JSON.stringify(value));

const here = dirname(fileURLToPath(import.meta.url));
const vectorsDir = resolve(here, "../../vectors/established");
const vectors = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()
    .map(file => JSON.parse(readFileSync(join(vectorsDir, file), "utf8")));

const problems: string[] = [];
const requests: [Specification, Specification[], unknown][] = [];
for (const v of vectors) {
    const t0 = performance.now();
    const ws = writingFeeds({ share: v.share, user: null } as any);
    const est = establish(ws);
    const t1 = performance.now();
    if (ws.length !== v.writingFeeds) problems.push(`${v.name}: ${ws.length} writing feeds, expected ${v.writingFeeds}`);
    if (est.length !== v.established) problems.push(`${v.name}: ${est.length} established feeds, expected ${v.established}`);
    if (v.establishedFeeds !== undefined && !isDeepStrictEqual(asJson(est), v.establishedFeeds))
        problems.push(`${v.name}: other established feeds`);
    let timing = "";
    if (v.feed !== undefined) {
        const got = asJson(answer(reference, est, v.feed));
        for (const field of ["requestSize", "counted", "sized", "candidates", "correspondences"])
            if (!isDeepStrictEqual(got[field], v[field]))
                problems.push(`${v.name}: ${field} ${JSON.stringify(got[field])}, expected ${JSON.stringify(v[field])}`);
        requests.push([v.feed, est, got]);
        timing = `, request ${(performance.now() - t1).toFixed(0)} ms`;
    }
    console.log(`  ${v.name}: load ${(t1 - t0).toFixed(0)} ms${timing}`);
}
for (const p of problems) console.log(`FAIL ${p}`);
console.log(`${vectors.length - new Set(problems.map(p => p.split(":")[0])).size} of ${vectors.length} established feed vectors pass`);
let missed = 0;
for (const [label, change] of mutants) {
    const m = { ...reference, ...change };
    if (requests.every(([f, est, got]) => isDeepStrictEqual(asJson(answer(m, est, f)), got))) {
        missed++;
        console.log(`FAIL no established feed vector catches the mutant "${label}"`);
    }
}
console.log(`${mutants.length - missed} of ${mutants.length} established feed request mutants caught`);
process.exit(problems.length === 0 && missed === 0 ? 0 : 1);
