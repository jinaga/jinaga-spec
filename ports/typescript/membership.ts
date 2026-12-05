// A port of JinagaSpec/Membership.lean (jinaga-spec#116, S4), line for line:
// is a feed one of a rule's? A rule's feeds are those of every connected
// writing of its share specification (`writingFeeds`, ./content-store.ts,
// jinaga-spec#104). There can be exponentially many, and deciding whether a
// feed is one of them is NP-hard (docs/findings.md, "A rule's feeds have no
// polynomial characterization"), so they are not listed: given the feed a
// reader asks for, the search looks for a writing that has it
// (`correspondsSomewhere`), driven by the requested feed, and checks what it
// finds against the definitions (`checkWitness`).
//
// 1. Compile the rule (`layoutLevel`): every match at any depth with its
//    level, and every level with where it is.
// 2. Pin the givens by the correspondence `gamma`.
// 3. Embed the feed's matches one to one in the rule's of the same types, so
//    that every path condition, roles included, is one of the rule's
//    (`embed`), in an order that keeps each next to one already placed
//    (`embedOrder`).
// 4. Map each filter of the feed to a negative condition of the rule of the
//    same types (`assignFilters`), not one to one: filters compare as a set.
// 5. Plan a writing (`stopPlans`) and write it (`writeSpec`).
// 6. Check: the writing is well formed and connects every feed, and one of
//    its feeds corresponds to the requested feed (`correspondsUnder`).
//
// Lean proves the search sound (`correspondsSomewhere_sound`); completeness is
// checked (`check-feeds claims`) and by the membership vectors.

import { canonical, equiv, form, fresh, usedGiven } from "./canonical.ts";
import type { Pairs } from "./canonical.ts";
import { specificationFeeds, bindGivens } from "./content-proof.ts";
import type { Env } from "./content-proof.ts";
import { level, negatives } from "./feed-builder.ts";
import { descendants, isWellFormed } from "./well-formed.ts";
import type { Component, Condition, Label, Match, PathCondition, Projection, Role, Specification } from "./well-formed.ts";
import { cuts, firstOrder, isPlainCondition, needs, normalize, writingsOf } from "./writings.ts";
import { assignment, correspondences } from "./canonical.ts";
import { isFeedable } from "./content-store.ts";
import type { Proof, Rule } from "./content-store.ts";

type Edge = [string, PathCondition];

const same = (a: unknown, b: unknown) => JSON.stringify(a) === JSON.stringify(b);
const labelEq = (a: Label, b: Label) => a.name === b.name && a.type === b.type;
const rolesEq = (a: Role[], b: Role[]) =>
    a.length === b.length && a.every((r, i) => r.name === b[i].name && r.predecessorType === b[i].predecessorType);
const pathEq = (a: PathCondition, b: PathCondition) =>
    a.labelRight === b.labelRight && rolesEq(a.rolesLeft, b.rolesLeft) && rolesEq(a.rolesRight, b.rolesRight);
const lookup = <B>(xs: [string, B][], k: string): B | undefined => xs.find(p => p[0] === k)?.[1];
const range = (n: number) => [...Array(n).keys()];
/** `List.erase`: without the first item equal to `x`. */
const erase = <T>(xs: T[], x: T, eq: (a: T, b: T) => boolean = (a, b) => a === b): T[] => {
    const i = xs.findIndex(y => eq(y, x));
    return i < 0 ? xs : [...xs.slice(0, i), ...xs.slice(i + 1)];
};
/** `List.eraseDups`: the first of each run of equal items. */
const eraseDups = <T>(xs: T[], eq: (a: T, b: T) => boolean = (a, b) => a === b): T[] =>
    xs.filter((x, i) => xs.findIndex(y => eq(x, y)) === i);
const findSome = <T, A>(xs: T[], f: (x: T) => A | undefined): A | undefined => {
    for (const x of xs) { const a = f(x); if (a !== undefined) return a; }
    return undefined;
};

/* ---------------- Writing a plan ---------------- */

/** The level's key: the name of its first match's unknown (`levelKey`). */
const levelKey = (ms: Match[]): string | undefined => ms[0]?.unknown.name;

/** An existential condition's key: its level's (`Condition.key`). */
const conditionKey = (c: Condition): string | undefined => c.type === "existential" ? levelKey(c.matches) : undefined;

/** Where to cut a writing (`Plan`). */
export interface Plan { levelCuts: [string, string][]; condCuts: [string, string][]; matchesBefore: string[]; condsBefore: string[] }

const emptyPlan: Plan = { levelCuts: [], condCuts: [], matchesBefore: [], condsBefore: [] };

/** An order of `n` items that `cutOrders` lists (`planOrder`). */
export function planOrder(needsAt: (i: number, j: number) => boolean, cutsAt: (i: number) => boolean, n: number,
    cut: number | undefined, before: (i: number) => boolean): number[] | undefined {
    const first = (xs: number[]) => firstOrder(needsAt, xs.length, xs);
    const ahead = (i: number) => i !== (cut ?? n) && before(i);
    if (cut !== undefined && cut < n && cutsAt(cut)) {
        const a = first(range(n).filter(ahead));
        if (a === undefined) return undefined;
        const b = first(erase(range(n).filter(i => !ahead(i)), cut));
        return b === undefined ? undefined : [...a, cut, ...b];
    }
    return first(range(n));
}

const idxOf = <T>(xs: T[], x: T): number | undefined => { const i = xs.indexOf(x); return i < 0 ? undefined : i; };

/** The writing of the level `ms` the plan picks (`writeLevel`). */
function writeLevel(p: Plan, ms: Match[]): Match[] | undefined {
    const ws = writeMatches(p, ms);
    if (ws === undefined) return undefined;
    const k = levelKey(ms);
    const c = k === undefined ? undefined : lookup(p.levelCuts, k);
    const o = planOrder((i, j) => needs(ms[i], ms[j]), i => cuts(ms[i]), ms.length,
        c === undefined ? undefined : idxOf(ms.map(m => m.unknown.name), c),
        i => p.matchesBefore.includes(ms[i].unknown.name));
    return o === undefined ? undefined : o.flatMap(i => ws[i] === undefined ? [] : [ws[i]]);
}

/** Each match, its conditions written as the plan says (`writeMatches`). */
function writeMatches(p: Plan, ms: Match[]): Match[] | undefined {
    const out: Match[] = [];
    for (const m of ms) {
        const cs = writeConditions(p, m.unknown.name, m.conditions);
        if (cs === undefined) return undefined;
        out.push({ unknown: m.unknown, conditions: cs });
    }
    return out;
}

/** The conditions of the match `owner` as `conditionWritings` writes them (`writeConditions`). */
function writeConditions(p: Plan, owner: string, cs: Condition[]): Condition[] | undefined {
    const ws = writeExistentials(p, cs);
    if (ws === undefined) return undefined;
    const plain = ws.filter(w => isPlainCondition(w[0])), others = ws.filter(w => !isPlainCondition(w[0]));
    const k = lookup(p.condCuts, owner);
    const o = planOrder(() => false, () => true, others.length,
        k === undefined ? undefined : idxOf(others.map(w => conditionKey(w[0])), k),
        i => { const key = conditionKey(others[i][0]); return key !== undefined && p.condsBefore.includes(key); });
    return o === undefined ? undefined :
        [...cs.filter(c => c.type === "path"), ...[...plain, ...o.flatMap(i => others[i] === undefined ? [] : [others[i]])].map(w => w[1])];
}

/** Each existential condition, with its writing (`writeExistentials`). */
function writeExistentials(p: Plan, cs: Condition[]): [Condition, Condition][] | undefined {
    const out: [Condition, Condition][] = [];
    for (const c of cs) {
        if (c.type === "path") continue;
        const ms = writeLevel(p, c.matches);
        if (ms === undefined) return undefined;
        out.push([c, { ...c, matches: ms }]);
    }
    return out;
}

function writeProjection(p: Plan, q: Projection): Projection | undefined {
    if (q.type !== "composite") return q;
    const cs = writeComponents(p, q.components);
    return cs === undefined ? undefined : { type: "composite", components: cs };
}

function writeComponents(p: Plan, cs: Component[]): Component[] | undefined {
    const out: Component[] = [];
    for (const c of cs) {
        if (c.type !== "specification") { out.push(c); continue; }
        const ms = writeLevel(p, c.matches);
        if (ms === undefined) return undefined;
        const q = writeProjection(p, c.projection);
        if (q === undefined) return undefined;
        out.push({ ...c, matches: ms, projection: q });
    }
    return out;
}

/** The writing of the normal form `n` the plan picks (`writeSpec`). */
export function writeSpec(p: Plan, n: Specification): Specification | undefined {
    const ms = writeLevel(p, n.matches);
    if (ms === undefined) return undefined;
    const q = writeProjection(p, n.projection);
    return q === undefined ? undefined : { ...n, matches: ms, projection: q };
}

/* ---------------- Checking a correspondence ---------------- */

/** `lam` is one of `bijections xs ys`, checked without listing them (`isBijection`). */
function isBijection(xs: Label[], ys: Label[], lam: Pairs): boolean {
    if (xs.length === 0) return ys.length === 0 && lam.length === 0;
    if (lam.length === 0) return false;
    const [x, ...rest] = xs, [[a, b], ...more] = lam;
    const y = eraseDups(ys.filter(z => z.type === x.type), labelEq).find(z => z.name === b);
    return a === x.name && y !== undefined && isBijection(rest, erase(ys, y, labelEq), more);
}

/** `gamma` is one of `correspondences(s, t)`, under `lam` (`Specification.correspondsUnder`). */
export const correspondsUnder = (s: Specification, t: Specification, gamma: Pairs, lam: Pairs): boolean =>
    canonical(s) && canonical(t) && isBijection(usedGiven(s), usedGiven(t), gamma) &&
    isBijection(form(s).nodes, form(t).nodes, lam) && fresh(lam, gamma) && equiv([...lam, ...gamma], form(s), form(t));

/** What the search found (`Witness`). */
export interface Witness { plan: Plan; feed: number; lam: Pairs }

const isWellFormedDeep = (s: Specification) => descendants(s).every(d => isWellFormed(d as any));

/** The plan writes a connected writing whose `feed`th feed corresponds to `f` (`Witness.check`). */
export function checkWitness(n: Specification, f: Specification, gamma: Pairs, w: Witness): boolean {
    const W = writeSpec(w.plan, n);
    if (W === undefined) return false;
    const f2 = isWellFormedDeep(W) && isFeedable(W) ? specificationFeeds(W)[w.feed] : undefined;
    return f2 !== undefined && correspondsUnder(f, f2, gamma, w.lam);
}

/* ---------------- The rule's layout ---------------- */

/** Where a level is (`LevelKind`). */
type LevelKind = { kind: "root" } | { kind: "positive"; owner: string } | { kind: "negative"; owner: string };

/** Every match at any depth with its level's key, every level with where it is, every negative condition (`Layout`). */
interface Layout { sites: [Match, string][]; levels: [string, LevelKind][]; negatives: [string, string, Match[]][] }

const emptyLayout = (): Layout => ({ sites: [], levels: [], negatives: [] });
const append = (a: Layout, b: Layout): Layout =>
    ({ sites: [...a.sites, ...b.sites], levels: [...a.levels, ...b.levels], negatives: [...a.negatives, ...b.negatives] });

function layoutLevel(kind: LevelKind, ms: Match[]): Layout {
    const k = levelKey(ms);
    if (k === undefined) return emptyLayout();
    const l = layoutMatches(k, ms);
    return { ...l, levels: [[k, kind], ...l.levels] };
}

const layoutMatches = (k: string, ms: Match[]): Layout =>
    ms.reduceRight((acc, m) => append(append({ sites: [[m, k]], levels: [], negatives: [] }, layoutConditions(m.unknown.name, m.conditions)), acc), emptyLayout());

const layoutConditions = (owner: string, cs: Condition[]): Layout =>
    cs.reduceRight((acc, c) => {
        if (c.type === "path") return acc;
        let l = layoutLevel(c.exists ? { kind: "positive", owner } : { kind: "negative", owner }, c.matches);
        if (!c.exists) l = { ...l, negatives: [[levelKey(c.matches) ?? "", owner, c.matches], ...l.negatives] };
        return append(l, acc);
    }, emptyLayout());

const layoutProjection = (q: Projection): Layout => q.type !== "composite" ? emptyLayout() :
    q.components.reduceRight((acc, c) => c.type !== "specification" ? acc :
        append(append(layoutLevel({ kind: "root" }, c.matches), layoutProjection(c.projection)), acc), emptyLayout());

const layout = (n: Specification): Layout => append(layoutLevel({ kind: "root" }, n.matches), layoutProjection(n.projection));

const levelOf = (L: Layout, x: string): string | undefined => L.sites.find(s => s[0].unknown.name === x)?.[1];
const kindOf = (L: Layout, k: string): LevelKind | undefined => lookup(L.levels, k);

/** Every path condition of the layout's matches, on the match it is written on (`Layout.edges`). */
const layoutEdges = (L: Layout): Edge[] =>
    L.sites.flatMap(([m]) => m.conditions.flatMap(c => c.type === "path" ? [[m.unknown.name, c] as Edge] : []));

/** Up from `m` through positive levels to the negative condition it is in, and its match (`Layout.enclosingNegative`). */
function enclosingNegative(L: Layout, fuel: number, m: string): [string, string] | undefined {
    if (fuel === 0) return undefined;
    const k = levelOf(L, m);
    if (k === undefined) return undefined;
    const kind = kindOf(L, k);
    if (kind?.kind === "positive") return enclosingNegative(L, fuel - 1, kind.owner);
    if (kind?.kind === "negative") return [k, kind.owner];
    return undefined;
}

/** Cut at the match `k` at its level, and at every level the walk to it went through (`Layout.cutAt`). */
function cutAt(L: Layout, fuel: number, k: string, p: Plan): Plan {
    if (fuel === 0) return p;
    const lk = levelOf(L, k);
    if (lk === undefined) return p;
    p = { ...p, levelCuts: [[lk, k], ...p.levelCuts] };
    const kind = kindOf(L, lk);
    if (kind?.kind === "positive") return cutAt(L, fuel - 1, kind.owner, p);
    if (kind?.kind === "negative") {
        const e = enclosingNegative(L, fuel - 1, kind.owner);
        return e === undefined ? p : cutAt(L, fuel - 1, e[1], { ...p, condCuts: [[e[1], e[0]], ...p.condCuts] });
    }
    return p;
}

/* ---------------- The search ---------------- */

/** The path condition `(a, pc)`, written on either end, is one of `edges` (`edgeIn`). */
const edgeIn = (edges: Edge[], a: string, pc: PathCondition): boolean =>
    edges.some(([a2, pc2]) => (a2 === a && pathEq(pc2, pc)) ||
        (a2 === pc.labelRight && pc2.labelRight === a && rolesEq(pc2.rolesLeft, pc.rolesRight) && rolesEq(pc2.rolesRight, pc.rolesLeft)));

/** The path conditions between `x` and the labels `phi` maps hold of the rule when `x` is `u` (`fits`). */
const fits = (ruleEdges: Edge[], feedEdges: Edge[], phi: Pairs, x: string, u: string): boolean =>
    feedEdges.every(([a, pc]) => {
        const img = (y: string) => y === x ? u : lookup(phi, y);
        if (a !== x && pc.labelRight !== x) return true;
        const a2 = img(a), b2 = img(pc.labelRight);
        return a2 === undefined || b2 === undefined || edgeIn(ruleEdges, a2, { ...pc, labelRight: b2 });
    });

/** The path conditions between `x` and the labels `placed` (`linkCount`). */
const linkCount = (edges: Edge[], placed: string[], x: string): number =>
    edges.filter(([a, pc]) => (a === x && placed.includes(pc.labelRight)) || (pc.labelRight === x && placed.includes(a))).length;

/** The feed's matches, each next the first with the most path conditions to those before it (`embedOrder`). */
function embedOrder(edges: Edge[], fuel: number, placed: string[], ms: Match[]): Match[] {
    if (ms.length === 0) return [];
    if (fuel === 0) return ms;
    const best = ms.slice(1).reduce((b, c) => linkCount(edges, placed, c.unknown.name) > linkCount(edges, placed, b.unknown.name) ? c : b, ms[0]);
    return [best, ...embedOrder(edges, fuel - 1, [best.unknown.name, ...placed], erase(ms, best))];
}

/** Each one-to-one map of `xs` to the sites of their types under which every path condition fits, handed to `k` (`embed`). */
function embed<A>(sites: [Match, string][], ruleEdges: Edge[], feedEdges: Edge[], k: (phi: Pairs) => A | undefined,
    xs: Match[], phi: Pairs): A | undefined {
    if (xs.length === 0) return k(phi);
    const [x, ...rest] = xs;
    return findSome(sites.filter(([m]) => m.unknown.type === x.unknown.type && !phi.some(p => p[1] === m.unknown.name) &&
        fits(ruleEdges, feedEdges, phi, x.unknown.name, m.unknown.name)),
        ([m]) => embed(sites, ruleEdges, feedEdges, k, rest, [[x.unknown.name, m.unknown.name], ...phi]));
}

/** The same types, as many of each (`sameTypes`). */
const sameTypes = (xs: Match[], ys: Match[]): boolean =>
    xs.length === ys.length && xs.every(x =>
        xs.filter(y => y.unknown.type === x.unknown.type).length === ys.filter(y => y.unknown.type === x.unknown.type).length);

/** Each map of the feed's filters to the rule's negative conditions of the same types, handed to `k` with their keys (`assignFilters`). */
function assignFilters<A>(negs: [string, string, Match[]][], k: (keys: string[]) => A | undefined, filters: Match[][], used: string[]): A | undefined {
    if (filters.length === 0) return k(used);
    const [flt, ...rest] = filters;
    return findSome(negs.filter(([, , ms]) => sameTypes(level(ms), flt)), ([key]) => assignFilters(negs, k, rest, [key, ...used]));
}

/** The matches of the level `k` that the match `c` needs, at any remove (`Layout.needed`). */
function needed(L: Layout, k: string, c: Match): string[] {
    const items = L.sites.filter(s => s[1] === k).map(s => s[0]);
    return range(items.length).reduce((acc: string[]) => [...acc, ...eraseDups(items.filter(x => !acc.includes(x.unknown.name) &&
        [c, ...items.filter(y => acc.includes(y.unknown.name))].some(y => needs(y, x))).map(x => x.unknown.name))], []);
}

/** The plans an embedding gives (`stopPlans`). */
function stopPlans(L: Layout, touched: string[], conds: string[]): Plan[] {
    const base: Plan = { ...emptyPlan, matchesBefore: touched, condsBefore: conds };
    return [base,
        ...touched.flatMap(k => L.negatives.filter(([key, owner]) => owner === k && conds.includes(key))
            .map(([key]) => cutAt(L, L.sites.length + 1, k, { ...base, condCuts: [[k, key]] }))),
        ...L.sites.filter(([c]) => cuts(c)).map(([c, k]) => ({ ...base, levelCuts: [[k, c.unknown.name]] as [string, string][], matchesBefore: needed(L, k, c) }))];
}

/** The search for a writing of `n` with a feed that corresponds to `f` under `gamma` (`searchWitness`). */
export function searchWitness(n: Specification, f: Specification, gamma: Pairs): Witness | undefined {
    const L = layout(n);
    const ruleEdges = layoutEdges(L);
    const feedEdges: Edge[] = f.matches.flatMap(m => m.conditions.flatMap(c => c.type === "path" ? [[m.unknown.name, c] as Edge] : []));
    const nodes = form(f).nodes;
    return embed(L.sites, ruleEdges, feedEdges, phi => {
        const touched = phi.map(p => p[1]);
        return assignFilters(L.negatives, keys => {
            const conds = [...keys, ...touched.flatMap(x => {
                const k = levelOf(L, x);
                if (k === undefined) return [];
                const kind = kindOf(L, k);
                return kind === undefined || kind.kind === "root" ? [] : [k];
            })];
            const lam: Pairs = nodes.map(x => [x.name, lookup(phi, x.name) ?? x.name]);
            return findSome(stopPlans(L, touched, conds), p => {
                const W = writeSpec(p, n);
                if (W === undefined || !(isWellFormedDeep(W) && isFeedable(W))) return undefined;
                const i = specificationFeeds(W).findIndex(f2 => correspondsUnder(f, f2, gamma, lam));
                return i < 0 ? undefined : { plan: p, feed: i, lam };
            });
        }, f.matches.flatMap(negatives), []);
    }, embedOrder(feedEdges, f.matches.length, [], f.matches), [...gamma]);
}

/* ---------------- Deciding ---------------- */

/** Some path condition at any depth has no roles: an equality (`hasEqualityMatches`). */
const hasEqualityMatches = (ms: Match[]): boolean =>
    ms.some(m => m.conditions.some(c => c.type === "path"
        ? c.rolesLeft.length === 0 && c.rolesRight.length === 0
        : hasEqualityMatches(c.matches)));

/** No two matches at any depth declare one label, and none a given's (`Specification.namesApart`). */
const namesApart = (s: Specification): boolean => {
    const names = layout(s).sites.map(([m]) => m.unknown.name);
    return eraseDups(names).length === names.length && !names.some(x => s.given.some(g => g.label.name === x));
};

/** The search covers the normal form `n` and the feed `f` (`Specification.isSearchable`). */
export const isSearchable = (n: Specification, f: Specification): boolean =>
    !hasEqualityMatches(n.matches) && !descendants(n).some(d => hasEqualityMatches(d.matches)) && !hasEqualityMatches(f.matches) &&
    namesApart(n) && namesApart(f);

const writingFeedsOf = (n: Specification): Specification[] => writingsOf(n).filter(isFeedable).flatMap(specificationFeeds);

/** Some feed of a connected writing of `n` corresponds to `f` under `gamma` (`Specification.correspondsSomewhere`). */
export const correspondsSomewhere = (n: Specification, f: Specification, gamma: Pairs): boolean => {
    if (!isSearchable(n, f)) return writingFeedsOf(n).some(f2 => correspondences(f, f2).some(g => same(g, gamma)));
    const w = searchWitness(n, f, gamma);
    return w !== undefined && checkWitness(n, f, gamma, w);
};

/** Every one-to-one map of `xs` into `ys` that keeps types (`injections`). */
export function injections(xs: Label[], ys: Label[]): Pairs[] {
    if (xs.length === 0) return [[]];
    const [x, ...rest] = xs;
    return eraseDups(ys.filter(y => y.type === x.type), labelEq).flatMap(y =>
        injections(rest, erase(ys, y, labelEq)).map(g => [[x.name, y.name] as [string, string], ...g]));
}

/** Each rule's normal form, computed once per rule object. */
const normalForms = new WeakMap<Rule, Specification>();
export const normalFormOf = (rule: Rule): Specification => {
    let n = normalForms.get(rule);
    if (!n) normalForms.set(rule, n = normalize(rule.share));
    return n;
};

/** The correspondences of the feed's givens to the rule's under which some writing has it (`Rule.correspondencesOf`). */
export const correspondencesOf = (rule: Rule, f: Specification): Pairs[] => {
    const n = normalFormOf(rule);
    return injections(usedGiven(f), n.given.map(g => g.label)).filter(gamma => correspondsSomewhere(n, f, gamma));
};

/** `Rule.assignments`, by the search (`Rule.searchAssignments`). */
export const searchAssignments = (rule: Rule, feed: Proof): Env[] =>
    correspondencesOf(rule, feed.specification).map(gamma => assignment(gamma, bindGivens(feed.specification, feed.givens)));

/** `Rule.shares`, by the search (`Rule.searchShares`). */
export const searchShares = (rule: Rule, f: Specification): boolean => correspondencesOf(rule, f).length > 0;
