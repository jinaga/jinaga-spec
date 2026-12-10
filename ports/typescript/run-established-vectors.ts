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
// A read vector (jinaga-spec#143) adds a read: its feeds (`feeds`,
// ./content-proof.ts: renamed apart, its repeated conditions collapsed, built)
// must be `readFeeds`, and each is requested as above: whether some
// established feed corresponds to it must be `readShared`, and whether every
// one does `readAdmitted`. A read is decided lazily (jinaga-spec#144): its
// feeds are checked in order and it is refused at the first none shares, so
// how many it has must be `readFeedCount`, and how many were checked
// `readChecked`. A read with more than 16 feeds lists none of them.
//
// The request also runs with each mutant below in place of one of its steps
// (`establishedMutants`, ContentMutants.lean, but for the two that change
// which writing feed is kept), and each mutant must fail some vector: the
// vectors' `catches` in Lean (EstablishedCases.lean), here. A mutant that
// changes the rule's writing feeds loads the rule again.
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { bijections, canon, canonical, correspondences, eraseDups, equivalent, form, formEdgeKey, formNum, keyEq, labelEq, usedGiven } from "./canonical.ts";
import { descendants, isWellFormed } from "./well-formed.ts";
import type { Form, Pairs } from "./canonical.ts";
import { collapsed, specificationFeeds, writtenFeeds } from "./content-proof.ts";
import { connectedWritings, everyFeed, isConnectable, isFeedable, isKeyRunnable, ruleDependentFeeds, writingFeeds } from "./content-store.ts";
import type { Rule } from "./content-store.ts";
import { withDistinctLabels } from "./distinct-labels.ts";
import { dependentFeedsOf } from "./feed-builder.ts";
import { placeGivens } from "./place-givens.ts";
import { collapseSpecification, countsAgree, establish, feedKey, feedKeyPairs, firstOfKeys, formCountsAgree, histogram, isApart, readKey, repeatKey, request,
    size }
    from "./established.ts";
import type { Condition, Label, Match, Specification } from "./well-formed.ts";
import { isLegalRenaming, labelsIn, normalize, relabel, relabelMatches, renamingOf, writings } from "./writings.ts";

/** The request's steps, each one a mutant may change (`EstablishedMutant`, ContentMutants.lean). */
interface Mutant {
    counts: (f: Specification, e: Specification) => boolean;
    request: (f: Specification) => Form;
    size: boolean;
    histogram: (f: Specification, r: Form, e: Specification) => boolean;
    correspondences: (f: Specification, r: Form, e: Specification) => Pairs[];
    firstFeed: boolean;
    /** The rule's writing feeds, the load reads. */
    writingFeeds: (rule: Rule) => Specification[];
    /** A read's feeds, each a requested feed. */
    readFeeds: (s: Specification) => Specification[];
    /** Whether the loader finds the rule connectable. */
    connectable: (rule: Rule) => boolean;
    /** How a read is admitted, and how many of its feeds are checked (`admitRead`). */
    admitRead: (est: Specification[], shared: (f: Specification) => boolean, fs: Specification[]) => [boolean, number];
    /** A read with its labels renamed (jinaga-spec#149). */
    relabel: (f: (x: string) => string, s: Specification) => Specification;
    /** Whether a renaming of a read is legal. */
    legal: (s: Specification, rho: (x: string) => string) => boolean;
    /** What a read's decisions read of one of its feeds. */
    readKey: (f: Specification) => string;
}

/** Check a read's feeds in order, and refuse at the first none shares (`admitLazily`, jinaga-spec#144). */
const admitLazily = (_est: Specification[], shared: (f: Specification) => boolean, fs: Specification[]): [boolean, number] => {
    const i = fs.findIndex(f => !shared(f));
    return i >= 0 ? [false, i + 1] : [fs.length > 0, fs.length];
};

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
    writingFeeds,
    readFeeds: s => specificationFeeds(collapsed(s)),
    connectable: isConnectable,
    admitRead: admitLazily,
    relabel,
    legal: isLegalRenaming,
    readKey,
};

/** `readsAs` comparing every pair of descendants, canonical or not: what it was before jinaga-spec#143 (`readsAsEvery`). */
const readsAsEvery = (s: Specification, w: Specification): boolean => {
    const ds = descendants(s), ws = descendants(w);
    const same = (a: unknown, b: unknown) => JSON.stringify(a) === JSON.stringify(b);
    return ds.length === ws.length && ds.every((d, i) => isKeyRunnable(d) === isKeyRunnable(ws[i]) &&
        same(correspondences(d, d), correspondences(d, ws[i])) && same(correspondences(ws[i], ws[i]), correspondences(ws[i], d)));
};

/** `collapseMatches`, a match keeping the first of its conditions of each key under `key`, an existential condition's matches collapsed only if `deep` (`collapseMatchesWith`). */
const collapseMatchesWith = (key: (L: Label[], c: Condition) => string, deep: boolean) => function go(L: Label[], ms: Match[]): Match[] {
    return ms.map(m => {
        L = [m.unknown, ...L];
        const scope = L;
        const cs = m.conditions.map((c): Condition => c.type === "path" || !deep ? c : { ...c, matches: go(scope, c.matches) });
        return { unknown: m.unknown, conditions: firstBy((a, b) => key(scope, a) === key(scope, b), cs) };
    });
};
/** A specification's matches collapsed as `collapseMatchesWith` does (`collapseSpecWith`). */
const collapseSpecWith = (key: (L: Label[], c: Condition) => string, deep: boolean) => (s: Specification): Specification =>
    ({ ...s, matches: collapseMatchesWith(key, deep)(s.given.map(g => g.label), s.matches) });
/** A read's feeds, its specification renamed apart and changed by `K` (`readFeedsWith`). */
const readFeedsWith = (K: (s: Specification) => Specification) => (s: Specification) =>
    specificationFeeds(K(withDistinctLabels(s) as any));
/** A rule's writing feeds, its share specification's normal form renamed apart and changed by `K` (`writingFeedsWith`). */
const writingFeedsWith = (K: (s: Specification) => Specification) => (rule: Rule) =>
    writings(K(withDistinctLabels(normalize(rule.share as any) as any) as any)).filter(isFeedable).flatMap(writtenFeeds);
const ident = (s: Specification) => s;
const byRepeatKey = (L: Label[], c: Condition) => JSON.stringify(repeatKey(L, c));
/** An existential condition by its flag and its unknowns' types (`countsKey`). */
const byCounts = (_: Label[], c: Condition) =>
    c.type === "path" ? JSON.stringify(c) : JSON.stringify([c.exists, c.matches.map(m => m.unknown.type)]);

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

/** A read with its labels renamed, its child specifications left as written (`relabelSkippingChildren`). */
const relabelSkippingChildren = (f: (x: string) => string, s: Specification): Specification => ({
    ...s, matches: relabelMatches(f, s.matches),
    projection: s.projection.type !== "composite" ? { ...s.projection, label: f(s.projection.label) } :
        { type: "composite", components: s.projection.components.map(c => c.type === "specification" ? c : { ...c, label: f(c.label) }) },
});
/** Whether `rho` tells apart the labels `D` (`tellsApart`). */
const tellsApart = (rho: (x: string) => string, D: string[]) => D.every(x => D.every(y => rho(x) !== rho(y) || x === y));
const keepsGivens = (s: Specification, rho: (x: string) => string) => s.given.every(g => rho(g.label.name) === g.label.name);

const mutants: [string, Partial<Mutant>][] = [
    ["renaming: key a read's feeds by their text", { readKey: f => JSON.stringify(f) }],
    ["renaming: relabel skips child specifications", { relabel: relabelSkippingChildren }],
    ["renaming: legality ignores the givens' names", { legal: (s, rho) => keepsGivens(s, rho) && tellsApart(rho, labelsIn(s)) }],
    ["renaming: legality without injectivity", { legal: keepsGivens }],
    ["renaming: legality lets a given be renamed",
        { legal: (s, rho) => tellsApart(rho, [...labelsIn(s), ...s.given.map(g => g.label.name)]) }],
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
    ["repeated: no collapse", { writingFeeds: writingFeedsWith(ident), readFeeds: readFeedsWith(ident) }],
    ["repeated: collapse the read only", { writingFeeds: writingFeedsWith(ident) }],
    ["repeated: compare a writing with the share at every descendant, canonical or not",
        { connectable: rule => connectedWritings(rule).some(w => readsAsEvery(rule.share, w)) }],
    ["repeated: collapse the share as written",
        { writingFeeds: rule => writings(collapseSpecification(rule.share)).filter(isFeedable).flatMap(writtenFeeds) }],
    ["repeated: collapse the rule only", { readFeeds: readFeedsWith(ident) }],
    ["repeated: collapse the top level only",
        { writingFeeds: writingFeedsWith(collapseSpecWith(byRepeatKey, false)), readFeeds: readFeedsWith(collapseSpecWith(byRepeatKey, false)) }],
    ["repeated: collapse conditions written alike",
        { writingFeeds: writingFeedsWith(collapseSpecWith((_, c) => JSON.stringify(c), true)),
          readFeeds: readFeedsWith(collapseSpecWith((_, c) => JSON.stringify(c), true)) }],
    ["repeated: collapse conditions whose counts agree",
        { writingFeeds: writingFeedsWith(collapseSpecWith(byCounts, true)), readFeeds: readFeedsWith(collapseSpecWith(byCounts, true)) }],
    ["repeated: collapse after building the feeds",
        { writingFeeds: rule => writingFeedsWith(ident)(rule).map(collapseSpecification),
          readFeeds: s => readFeedsWith(ident)(s).map(collapseSpecification) }],
    ["read: check every feed before deciding", { admitRead: (_, shared, fs) => [fs.length > 0 && fs.every(shared), fs.length] }],
    ["read: admit at the first shared feed", { admitRead: (_, shared, fs) => {
        const i = fs.findIndex(shared);
        return i >= 0 ? [true, i + 1] : [false, fs.length];
    } }],
    ["read: refuse a read with more feeds than the rule has established feeds",
        { admitRead: (est, shared, fs) => fs.length > est.length ? [false, 0] : admitLazily(est, shared, fs) }],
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

/** What a vector answers, as the mutant `m` takes its steps; `est` the established feeds, when `m` loads as the reference does. */
function run(m: Mutant, v: any, loaded?: Specification[]) {
    const out: any = {};
    let est = loaded;
    if (est === undefined) {
        const ws = m.writingFeeds({ share: v.share, user: null } as any);
        est = establish(ws);
        out.writingFeeds = ws.length;
        out.established = est.length;
        if (v.establishedFeeds !== undefined) out.establishedFeeds = asJson(est);
        if (v.connectable !== undefined) out.connectable = m.connectable({ share: v.share, user: null } as any);
        if (v.rewritten !== undefined) {
            const est2 = establish(m.writingFeeds({ share: v.rewritten, user: null } as any));
            const keys = (es: Specification[]) => JSON.stringify(es.map(f => feedKeyPairs(feedKey(f))));
            Object.assign(out, {
                rewrittenEstablishedFeeds: asJson(est2),
                rewrittenSameFeeds: isDeepStrictEqual(asJson(est2), asJson(est)),
                rewrittenSameKeys: keys(est2) === keys(est),
            });
            if (v.read !== undefined) out.rewrittenReadAdmitted = admitted(m, est2, m.readFeeds(v.read));
        }
    }
    if (v.feed !== undefined) Object.assign(out, asJson(answer(m, est, v.feed)));
    if (v.read !== undefined) {
        const fs = m.readFeeds(v.read);
        const shared = (f: Specification) => answer(m, est!, f).correspondences.length > 0;
        // The reference decides the read with the production store's own
        // lazy admission (`everyFeed`), counting the feeds it checks, so an
        // admission that builds or checks every feed fails `readChecked`.
        const [readAdmitted, readChecked] = m === reference ? decideLazily(v.read, shared) : m.admitRead(est, shared, fs);
        if (fs.length <= 16) Object.assign(out, { readFeeds: asJson(fs), readShared: fs.map(shared) });
        Object.assign(out, { readFeedCount: fs.length, readChecked, readAdmitted });
        if (v.readDistinct !== undefined) out.readDistinct = new Set(fs.map(f => JSON.stringify(feedKeyPairs(feedKey(f))))).size;
        if (v.renaming !== undefined) Object.assign(out, renamed(m, est, shared, v.read, v.renaming));
        // Cut at what each condition depends on (jinaga-spec#156).
        if (v.dependentReadAdmitted !== undefined)
            out.dependentReadAdmitted = m.admitRead(est, shared, dependentFeedsOf(withDistinctLabels(collapsed(v.read))))[0];
        // The rule cut at what each condition depends on too (jinaga-spec#165 T13).
        if (v.dependentRuleReadAdmitted !== undefined) {
            const dest = establish(ruleDependentFeeds({ share: v.share, user: null } as any));
            const dshared = (f: Specification) => answer(m, dest, f).correspondences.length > 0;
            Object.assign(out, {
                dependentEstablishedFeeds: asJson(dest),
                dependentRuleReadAdmitted: m.admitRead(dest, dshared, dependentFeedsOf(withDistinctLabels(collapsed(v.read))))[0],
            });
            // Both placed onto the givens first (jinaga-spec#165 T14).
            if (v.placedDependentRuleReadAdmitted !== undefined) {
                const ps = placeGivens(v.share), pr = placeGivens(v.read);
                const pest = establish(ruleDependentFeeds({ share: ps, user: null } as any));
                const pshared = (f: Specification) => answer(m, pest, f).correspondences.length > 0;
                Object.assign(out, {
                    placedShare: asJson(ps),
                    placedRead: asJson(pr),
                    placedDependentRuleReadAdmitted: m.admitRead(pest, pshared, dependentFeedsOf(withDistinctLabels(collapsed(pr))))[0],
                });
            }
        }
    }
    return { out, est };
}

/**
 * The read renamed (jinaga-spec#149): whether the renaming is legal, whether
 * the read is apart and the renamed read well formed, and, when both are well formed, whether their feeds
 * have the same keys, as a set, and whether the renamed read is admitted.
 */
function renamed(m: Mutant, est: Specification[], shared: (f: Specification) => boolean, s: Specification, pairs: [string, string][]) {
    const rho = renamingOf(pairs);
    const t = m.relabel(rho, s);
    const out: any = { renaming: pairs, renamed: asJson(t), renamingLegal: m.legal(s, rho), readApart: isApart(s), renamedWellFormed: isWellFormed(t) };
    if (isWellFormed(s) && isWellFormed(t)) {
        const ks = new Set(m.readFeeds(s).map(m.readKey)), kt = new Set(m.readFeeds(t).map(m.readKey));
        out.renamedSameKeys = ks.size === kt.size && [...ks].every(k => kt.has(k));
        out.renamedReadAdmitted = m.admitRead(est, shared, m.readFeeds(t))[0];
    }
    return out;
}

/** The read decided by `everyFeed` (content-store.ts), and how many of its feeds it checked. */
function decideLazily(read: Specification, shared: (f: Specification) => boolean): [boolean, number] {
    let checked = 0;
    const givens = read.given.map((_, i) => i + 1);
    const admitted = everyFeed({ specification: read, givens } as any, f => { checked++; return shared(f.specification); });
    return [admitted, checked];
}

/** Whether the read of feeds `fs` is admitted, as the mutant decides it. */
function admitted(m: Mutant, est: Specification[], fs: Specification[]): boolean {
    return m.admitRead(est, f => answer(m, est, f).correspondences.length > 0, fs)[0];
}

const problems: string[] = [];
const loads: [any, Specification[], any][] = [];
for (const v of vectors) {
    const t0 = performance.now();
    const { out, est } = run(reference, v);
    for (const [field, value] of Object.entries(out))
        if (!isDeepStrictEqual(value, v[field]))
            problems.push(`${v.name}: ${field} ${JSON.stringify(value)}, expected ${JSON.stringify(v[field])}`);
    loads.push([v, est, out]);
    console.log(`  ${v.name}: ${(performance.now() - t0).toFixed(0)} ms`);
}
for (const p of problems) console.log(`FAIL ${p}`);
console.log(`${vectors.length - new Set(problems.map(p => p.split(":")[0])).size} of ${vectors.length} established feed vectors pass`);
let missed = 0;
for (const [label, change] of mutants) {
    const m = { ...reference, ...change };
    const reloads = "writingFeeds" in change || "connectable" in change;
    if (loads.every(([v, est, out]) => (reloads && v.established > 64) ||
            isDeepStrictEqual(run(m, v, reloads ? undefined : est).out, reloads ? out : withoutLoad(out)))) {
        missed++;
        console.log(`FAIL no established feed vector catches the mutant "${label}"`);
    }
}
console.log(`${mutants.length - missed} of ${mutants.length} established feed request mutants caught`);
process.exit(problems.length === 0 && missed === 0 ? 0 : 1);

/** The answer but the load's fields. */
function withoutLoad(out: any) {
    const { writingFeeds: _, established: __, establishedFeeds: ___, connectable: _e, rewrittenEstablishedFeeds: _a, rewrittenSameFeeds: _b,
        rewrittenSameKeys: _c, rewrittenReadAdmitted: _d, ...rest } = out;
    return rest;
}
