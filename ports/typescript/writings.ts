// A port of JinagaSpec/Writings.lean (jinaga-spec#104): every writing of a
// specification in an order its scope allows. A rule's feeds are those of
// every writing of its share specification that connects them
// (`ruleFeeds`, ./content-store.ts), not those of the order it is written in.
//
// A writing has the matches of each level (its own, those of each
// existential condition at any depth, and those of each child specification)
// in an order that puts each match after every match of its level whose
// unknown it names, and each match's path conditions followed by its
// existential conditions in each order; it is well formed. Not every such
// order: of a level's orders, for each set of its matches and each match
// outside it with a negative condition, the set in its first order, then that
// match, then the rest (`cutOrders`): sets, not orders. A plain positive
// existential condition is written in one place (`Condition.isPlain`). The
// writings are enumerated from the specification's normal form (a port of
// NormalForm.lean), which drops the fact, field, hash and time projections (a
// feed has none), names the unknowns canonically, and sorts the matches of
// every level and the conditions of every match by their key, so two
// writings of a specification, renamed or reordered, have the same writings.

import { negativesOf } from "./feed-builder.ts";
import { descendants, freeIn, isWellFormed } from "./well-formed.ts";
import type { Component, Condition, Label, Match, Projection, Role, Specification } from "./well-formed.ts";

/* ---------------- Orders ---------------- */

/** Each item of `xs`, with the others in order (`picks`). */
export const picks = <T>(xs: T[]): [T, T[]][] =>
    xs.length === 0 ? [] :
        [[xs[0], xs.slice(1)], ...picks(xs.slice(1)).map(([y, ys]) => [y, [xs[0], ...ys]] as [T, T[]])];

/**
 * The first order of `xs` that puts each item after every item of `xs` it
 * `needs`: each time, the first item that needs none of those left;
 * undefined if there is none (`firstOrder`).
 */
export function firstOrder<T>(needs: (x: T, y: T) => boolean, n: number, xs: T[]): T[] | undefined {
    if (xs.length === 0) return [];
    if (n === 0) return undefined;
    const pick = picks(xs).find(([x, rest]) => !rest.some(y => needs(x, y)));
    if (pick === undefined) return undefined;
    const rest = firstOrder(needs, n - 1, pick[1]);
    return rest === undefined ? undefined : [pick[0], ...rest];
}

/** Each way of putting each item of `xs` in one list or the other, both in the order of `xs` (`splits`). */
export const splits = <T>(xs: T[]): [T[], T[]][] =>
    xs.length === 0 ? [[[], []]] :
        splits(xs.slice(1)).flatMap(([s, r]) => [[s, [xs[0], ...r]], [[xs[0], ...s], r]] as [T[], T[]][]);

/**
 * The orders of the items `0 … n-1` whose cuts a level's feeds need: all in
 * their first order, and for each set of them and each item outside it that
 * `cuts`, the set in its first order, then that item, then the rest; each
 * once, the first time (`cutOrders`).
 */
export function cutOrders(needs: (i: number, j: number) => boolean, cuts: (i: number) => boolean, n: number): number[][] {
    const first = (xs: number[]) => firstOrder(needs, xs.length, xs);
    const all = [...Array(n).keys()];
    const orders: number[][] = [];
    const whole = first(all);
    if (whole !== undefined) orders.push(whole);
    for (const [s, r] of splits(all))
        for (const [c, rest] of picks(r)) {
            if (!cuts(c)) continue;
            const a = first(s), b = first(rest);
            if (a !== undefined && b !== undefined) orders.push([...a, c, ...b]);
        }
    const seen = new Set<string>();
    return orders.filter(o => { const k = o.join(","); if (seen.has(k)) return false; seen.add(k); return true; });
}

/** Every way of taking one item of each list, in order (`choices`). */
export const choices = <T>(xss: T[][]): T[][] =>
    xss.length === 0 ? [[]] : xss[0].flatMap(x => choices(xss.slice(1)).map(rest => [x, ...rest]));

/** Every label a condition names from outside itself (`Condition.freeLabels`). */
const freeLabels = (c: Condition): string[] =>
    c.type === "path" ? [c.labelRight] : freeIn(c.matches.map(m => m.unknown.name), c.matches);

/** The match names the other's unknown, so it is written after it (`Match.needs`). */
const needs = (m: Match, m2: Match): boolean =>
    m.conditions.some(c => freeLabels(c).includes(m2.unknown.name));

/** The match has a negative condition, at any depth of positive condition: the level's feeds are cut at it (`Match.cuts`). */
const cuts = (m: Match): boolean => negativesOf([m]).length > 0;

/** A positive existential condition with no negative condition at any depth (`Condition.isPlain`). */
const isPlainCondition = (c: Condition): boolean =>
    c.type === "existential" && c.exists && negativesOf(c.matches).length === 0;

/* ---------------- Projections ---------------- */

/** The projection with its fact, field, hash and time components dropped, at every depth (`Projection.erase`). */
export const eraseProjection = (p: Projection): Projection =>
    p.type !== "composite" ? { type: "composite", components: [] } :
        { type: "composite", components: p.components.flatMap(c => c.type !== "specification" ? [] :
            [{ ...c, projection: eraseProjection(c.projection) } as Component]) };

/* ---------------- The normal form (NormalForm.lean) ---------------- */

// The key of a specification, match, condition, projection or component
// (`specKey`, `matchKey`, ...): it written out as numbers, which two
// different ones never share. Each list is `1` before each item and `0` at
// its end; a name is the list of its characters' code points (not UTF-16 code
// units: `Array.from` walks code points, as Lean's `String.toList` does).
const listKey = <T>(key: (x: T) => number[], xs: T[]): number[] => [...xs.flatMap(x => [1, ...key(x)]), 0];
const nameKey = (n: string): number[] => listKey(c => [c.codePointAt(0)!], Array.from(n));
const labelKey = (l: Label): number[] => [...nameKey(l.name), ...nameKey(l.type)];
const roleKey = (r: Role): number[] => [...nameKey(r.name), ...nameKey(r.predecessorType)];
const conditionKey = (c: Condition): number[] => c.type === "path"
    ? [0, ...listKey(roleKey, c.rolesLeft), ...nameKey(c.labelRight), ...listKey(roleKey, c.rolesRight)]
    : [1, c.exists ? 1 : 0, ...listKey(matchKey, c.matches)];
const matchKey = (m: Match): number[] => [...labelKey(m.unknown), ...listKey(conditionKey, m.conditions)];
type Named = { name?: string; field?: string };
const projectionKey = (p: Projection): number[] => p.type === "composite"
    ? [1, ...listKey(componentKey, p.components)] : [0, ...nameKey(p.label)];
const componentKey = (c: Component): number[] => {
    const name = nameKey((c as Named).name ?? "");
    switch (c.type) {
        case "specification": return [3, ...name, ...listKey(matchKey, c.matches), ...projectionKey(c.projection)];
        case "field": return [1, ...name, ...nameKey(c.label), ...nameKey((c as Named).field ?? "")];
        case "hash": return [2, ...name, ...nameKey(c.label)];
        // A time component is jinaga.js's, not Lean's; the normal form drops it, with the facts.
        default: return [c.type === "fact" ? 0 : 4, ...name, ...nameKey(c.label)];
    }
};
const specKey = (s: Specification): number[] =>
    [...listKey(labelKey, s.given.map(g => g.label)), ...listKey(matchKey, s.matches), ...projectionKey(s.projection)];

/** Keys compared item by item, a key before every longer one it starts (Lean's `List` order on `Nat`). */
const compareKeys = (a: number[], b: number[]): number => {
    for (let i = 0; i < Math.min(a.length, b.length); i++) if (a[i] !== b[i]) return a[i] - b[i];
    return a.length - b.length;
};
const byKey = <T>(key: (x: T) => number[]) => (a: T, b: T) => compareKeys(key(a), key(b));
const sortMatches = (ms: Match[]): Match[] => [...ms].sort(byKey(matchKey));
const sortConditions = (cs: Condition[]): Condition[] => [...cs].sort(byKey(conditionKey));

/** Each match with its conditions in normal form, sorted (`normalizeEach`). */
const normalizeEach = (ms: Match[]): Match[] =>
    ms.map(m => ({ unknown: m.unknown, conditions: sortConditions(normalizeConditions(m.conditions)) }));
const normalizeConditions = (cs: Condition[]): Condition[] =>
    cs.map(c => c.type === "path" ? c : { ...c, matches: sortMatches(normalizeEach(c.matches)) });
const normalizeProjection = (p: Projection): Projection =>
    p.type !== "composite" ? p : { type: "composite", components: p.components.map(c => c.type !== "specification" ? c :
        { ...c, matches: sortMatches(normalizeEach(c.matches)), projection: normalizeProjection(c.projection) } as Component) };

/** The specification with every level's matches and every match's conditions sorted by their key (`Specification.sorted`). */
const sorted = (s: Specification): Specification =>
    ({ ...s, matches: sortMatches(normalizeEach(s.matches)), projection: normalizeProjection(s.projection) });

/** Every label the matches declare or name, at every depth (`labelsInMatches`). */
const labelsInMatches = (ms: Match[]): string[] => ms.flatMap(m => [m.unknown.name, ...labelsInConditions(m.conditions)]);
const labelsInConditions = (cs: Condition[]): string[] =>
    cs.flatMap(c => c.type === "path" ? [c.labelRight] : labelsInMatches(c.matches));
const labelsInProjection = (p: Projection): string[] => p.type !== "composite" ? [p.label] :
    p.components.flatMap(c => c.type !== "specification" ? [c.label] :
        [...labelsInMatches(c.matches), ...labelsInProjection(c.projection)]);

/** Each label `x` of the matches named `f(x)`, at every depth (`relabelMatches`). */
const relabelMatches = (f: (x: string) => string, ms: Match[]): Match[] =>
    ms.map(m => ({ unknown: { ...m.unknown, name: f(m.unknown.name) }, conditions: relabelConditions(f, m.conditions) }));
const relabelConditions = (f: (x: string) => string, cs: Condition[]): Condition[] =>
    cs.map(c => c.type === "path" ? { ...c, labelRight: f(c.labelRight) } : { ...c, matches: relabelMatches(f, c.matches) });
const relabelProjection = (f: (x: string) => string, p: Projection): Projection => p.type !== "composite"
    ? { ...p, label: f(p.label) }
    : { type: "composite", components: p.components.map(c => c.type !== "specification" ? { ...c, label: f(c.label) } :
        { ...c, matches: relabelMatches(f, c.matches), projection: relabelProjection(f, c.projection) } as Component) };

/** `u`, with as many `_` after it as it takes for no given's name to begin with it (`unknownPrefix`). */
const unknownPrefix = (given: Label[]): string => {
    const longest = Math.max(0, ...given.map(l => Array.from(l.name).length));
    const start = (k: number) => "u" + "_".repeat(k);
    for (let k = 0; k < longest; k++) if (!given.some(l => l.name.startsWith(start(k)))) return start(k);
    return start(longest);
};

/** The labels of the specification that are not givens, once each (`Specification.unknowns`). */
const unknowns = (s: Specification): string[] =>
    [...new Set([...labelsInMatches(s.matches), ...labelsInProjection(s.projection)]
        .filter(x => !s.given.some(g => g.label.name === x)))];

/**
 * The specification with the unknowns `named` numbered in order, `u0`, `u1`,
 * ..., the others all `u`, then sorted (`canonicalName`, `Specification.named`).
 */
const named = (s: Specification, numbered: string[]): Specification => {
    const base = unknownPrefix(s.given.map(g => g.label)), us = unknowns(s);
    const f = (x: string) => numbered.indexOf(x) >= 0 ? base + numbered.indexOf(x) : us.includes(x) ? base : x;
    return sorted({ ...s, matches: relabelMatches(f, s.matches), projection: relabelProjection(f, s.projection) });
};

/**
 * The orders of `r` after `p` the search finds: each time, each item of those
 * left whose `score` after those before it is least (`orderings`).
 */
function orderings(score: (p: string[], u: string) => number[], p: string[], r: string[]): string[][] {
    if (r.length === 0) return [p];
    const scored = r.map(u => [u, score(p, u)] as [string, number[]]);
    return scored.filter(([, k]) => scored.every(([, k2]) => compareKeys(k, k2) <= 0))
        .flatMap(([u]) => orderings(score, [...p, u], r.filter(x => x !== u)));
}

/**
 * The specification under the numbering of its unknowns, of those the search
 * finds, whose sorted specification has the least key; the first of them, if
 * several (`Specification.leastNamed`, `minByKey`).
 */
const leastNamed = (s: Specification): Specification => {
    const us = unknowns(s);
    const ns = orderings((p, u) => specKey(named(s, [...p, u])), [], us).map(o => named(s, o));
    return ns.length === 0 ? sorted(s) :
        ns.slice(1).reduce((x, y) => compareKeys(specKey(x), specKey(y)) <= 0 ? x : y, ns[0]);
};

/**
 * The normal form: the specification with its fact, field, hash and time
 * projections dropped, its unknowns named canonically, and the matches of
 * every level and the conditions of every match sorted
 * (`Specification.normalize`). The same for every writing of it: its
 * unknowns renamed legally, its matches and conditions in any order.
 */
export const normalize = (s: Specification): Specification =>
    leastNamed({ ...s, projection: eraseProjection(s.projection) });

/* ---------------- Writings ---------------- */

/**
 * The writings of the level `ms`: its matches in the orders whose cuts its
 * feeds need (`cutOrders`), each match written each way (`levelWritings`).
 */
export function levelWritings(ms: Match[]): Match[][] {
    const ws = matchWritings(ms);
    return cutOrders((i, j) => needs(ws[i][0], ws[j][0]), i => cuts(ws[i][0]), ws.length)
        .flatMap(o => choices(o.map(i => ws[i][1])));
}

/** Each match, with every writing of it (`matchWritings`). */
const matchWritings = (ms: Match[]): [Match, Match[]][] =>
    ms.map(m => [m, conditionWritings(m.conditions).map(cs => ({ unknown: m.unknown, conditions: cs }))]);

/**
 * The writings of a match's conditions: its path conditions, then its plain
 * existential conditions in their order, then the others in the orders whose
 * cuts its feeds need (`cutOrders`); each written each way (`conditionWritings`).
 */
const conditionWritings = (cs: Condition[]): Condition[][] => {
    const ws = existentialWritings(cs);
    const plain = ws.filter(w => isPlainCondition(w[0])), others = ws.filter(w => !isPlainCondition(w[0]));
    return cutOrders(() => false, () => true, others.length)
        .flatMap(o => choices([...plain, ...o.map(i => others[i])].map(w => w[1])).map(es => [...cs.filter(c => c.type === "path"), ...es]));
};

/** Each existential condition, with every writing of it (`existentialWritings`). */
const existentialWritings = (cs: Condition[]): [Condition, Condition[]][] =>
    cs.flatMap(c => c.type === "path" ? [] :
        [[c, levelWritings(c.matches).map(ms => ({ ...c, matches: ms }) as Condition)] as [Condition, Condition[]]]);

const projectionWritings = (p: Projection): Projection[] =>
    p.type !== "composite" ? [p] : componentWritings(p.components).map(components => ({ type: "composite", components }));

/** Every writing of the components: each child specification's matches written as a level, and its projection likewise (`componentWritings`). */
function componentWritings(cs: Component[]): Component[][] {
    if (cs.length === 0) return [[]];
    const [c, ...rest] = cs;
    if (c.type !== "specification") return componentWritings(rest).map(r => [c, ...r]);
    return levelWritings(c.matches).flatMap(ms => projectionWritings(c.projection).flatMap(p =>
        componentWritings(rest).map(r => [{ ...c, matches: ms, projection: p } as Component, ...r])));
}

/**
 * Every writing of the specification in an order the scope allows, its fact,
 * field, hash and time projections dropped, each well formed
 * (`Specification.writings`).
 */
export function writings(s: Specification): Specification[] {
    const n = normalize(s);
    return levelWritings(n.matches).flatMap(ms => projectionWritings(n.projection).map(p => ({ ...n, matches: ms, projection: p })))
        .filter(w => isWellFormed(w));
}

/* ---------------- A bound on the writings ---------------- */

const factorial = (n: number): number => n <= 1 ? 1 : n * factorial(n - 1);
const product = (ns: number[]): number => ns.reduce((a, b) => a * b, 1);

/** The bound on the writings of a level: `(1 + c · 2ⁿ⁻¹) ·` its matches' bounds (`levelBound`). */
const levelBound = (ms: Match[]): number =>
    (1 + ms.filter(cuts).length * 2 ** Math.max(ms.length - 1, 0)) * product(ms.map(m => conditionsBound(m.conditions)));

/** The bound on the writings of a match's conditions (`conditionsBound`). */
const conditionsBound = (cs: Condition[]): number => {
    const e = cs.filter(c => c.type !== "path" && !isPlainCondition(c)).length;
    return Math.min(factorial(e), 1 + e * 2 ** Math.max(e - 1, 0)) *
        product(cs.flatMap(c => c.type === "path" ? [] : [levelBound(c.matches)]));
};

const projectionBound = (p: Projection): number =>
    p.type !== "composite" ? 1 : product(p.components.flatMap(c => c.type !== "specification" ? [] :
        [levelBound(c.matches) * projectionBound(c.projection)]));

/**
 * The bound on the writings of the specification, computed without
 * enumerating them (`Specification.writingBound`): a loader refuses a rule
 * whose share specification's exceeds `writingLimit` (jinaga-spec#104's limit,
 * `Rule.check`).
 */
export const writingBound = (s: Specification): number => levelBound(s.matches) * projectionBound(s.projection);

/** The most writings a loader enumerates for a rule (`writingLimit`). */
export const writingLimit = 1000;

/**
 * The specifications but those whose normal form is that of one before them
 * (`firstOfNormalForms`).
 */
export function firstOfNormalForms(fs: Specification[]): Specification[] {
    const seen = new Set<string>();
    return fs.filter(f => {
        const key = specKey(normalize(f)).join(",");
        if (seen.has(key)) return false;
        seen.add(key);
        return true;
    });
}

/** Every match, at any depth of condition, has a path condition (`isRootedMatches`). */
export const isRootedMatches = (ms: Match[]): boolean =>
    ms.every(m => m.conditions.some(c => c.type === "path") &&
        m.conditions.every(c => c.type === "path" || isRootedMatches(c.matches)));

/**
 * Every match of every descendant, at any depth of condition, has a path
 * condition (`isRootedDeep`): part of RR-1 (`bound`) and of a rule's check at
 * policy load (`checkRule`), as jinaga.js's parser refuses a match with none.
 */
export const isRootedDeep = (s: Specification): boolean => descendants(s).every(d => isRootedMatches(d.matches));
