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
 * once, the first time (`cutOrders`). With no item that cuts, the first order
 * alone, the sets not enumerated.
 */
export function cutOrders(needs: (i: number, j: number) => boolean, cuts: (i: number) => boolean, n: number): number[][] {
    const first = (xs: number[]) => firstOrder(needs, xs.length, xs);
    const all = [...Array(n).keys()];
    const orders: number[][] = [];
    const whole = first(all);
    if (whole !== undefined) orders.push(whole);
    if (!all.some(cuts)) return orders;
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
export const needs = (m: Match, m2: Match): boolean =>
    m.conditions.some(c => freeLabels(c).includes(m2.unknown.name));

/** The match has a negative condition, at any depth of positive condition: the level's feeds are cut at it (`Match.cuts`). */
export const cuts = (m: Match): boolean => negativesOf([m]).length > 0;

/** A positive existential condition with no negative condition at any depth (`Condition.isPlain`). */
export const isPlainCondition = (c: Condition): boolean =>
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
// Each key is written onto `out`, the same numbers as Lean's lists, without
// building one list per part.
type Out = number[];
const listKey = <T>(key: (out: Out, x: T) => void, out: Out, xs: T[]): void => {
    for (const x of xs) { out.push(1); key(out, x); }
    out.push(0);
};
const nameKey = (out: Out, n: string): void => {
    for (const c of n) out.push(1, c.codePointAt(0)!);
    out.push(0);
};
const labelKey = (out: Out, l: Label): void => { nameKey(out, l.name); nameKey(out, l.type); };
const roleKey = (out: Out, r: Role): void => { nameKey(out, r.name); nameKey(out, r.predecessorType); };
const conditionKeyOn = (out: Out, c: Condition): void => {
    if (c.type === "path") {
        out.push(0); listKey(roleKey, out, c.rolesLeft); nameKey(out, c.labelRight); listKey(roleKey, out, c.rolesRight);
    } else {
        out.push(1, c.exists ? 1 : 0); listKey(matchKeyOn, out, c.matches);
    }
};
const matchKeyOn = (out: Out, m: Match): void => { labelKey(out, m.unknown); listKey(conditionKeyOn, out, m.conditions); };
type Named = { name?: string; field?: string };
const projectionKey = (out: Out, p: Projection): void => {
    if (p.type === "composite") { out.push(1); listKey(componentKey, out, p.components); }
    else { out.push(0); nameKey(out, p.label); }
};
const componentKey = (out: Out, c: Component): void => {
    const name = (c as Named).name ?? "";
    switch (c.type) {
        case "specification": out.push(3); nameKey(out, name); listKey(matchKeyOn, out, c.matches); projectionKey(out, c.projection); return;
        case "field": out.push(1); nameKey(out, name); nameKey(out, c.label); nameKey(out, (c as Named).field ?? ""); return;
        case "hash": out.push(2); nameKey(out, name); nameKey(out, c.label); return;
        // A time component is jinaga.js's, not Lean's; the normal form drops it, with the facts.
        default: out.push(c.type === "fact" ? 0 : 4); nameKey(out, name); nameKey(out, c.label);
    }
};
const keyOf = <T>(key: (out: Out, x: T) => void) => (x: T): number[] => { const out: Out = []; key(out, x); return out; };
const conditionKey = keyOf(conditionKeyOn);
const matchKey = keyOf(matchKeyOn);
const specKey = keyOf((out: Out, s: Specification): void => {
    listKey(labelKey, out, s.given.map(g => g.label)); listKey(matchKeyOn, out, s.matches); projectionKey(out, s.projection);
});

/** Keys compared item by item, a key before every longer one it starts (Lean's `List` order on `Nat`). */
const compareKeys = (a: number[], b: number[]): number => {
    for (let i = 0; i < Math.min(a.length, b.length); i++) if (a[i] !== b[i]) return a[i] - b[i];
    return a.length - b.length;
};
/** The items sorted by their key, each key computed once (`List.mergeSort`, stable). */
const sortByKey = <T>(key: (x: T) => number[], xs: T[]): T[] =>
    xs.map(x => [key(x), x] as [number[], T]).sort((a, b) => compareKeys(a[0], b[0])).map(([, x]) => x);
const sortMatches = (ms: Match[]): Match[] => sortByKey(matchKey, ms);
const sortConditions = (cs: Condition[]): Condition[] => sortByKey(conditionKey, cs);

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

/** Every unknown the matches declare, at any depth (`declaredInMatches`). */
const declaredInMatches = (ms: Match[]): string[] =>
    ms.flatMap(m => [m.unknown.name, ...m.conditions.flatMap(c => c.type === "path" ? [] : declaredInMatches(c.matches))]);
/** The labels the conditions name on their right-hand side, at any depth (`usedInMatches`). */
const usedInMatches = (ms: Match[]): string[] =>
    ms.flatMap(m => m.conditions.flatMap(c => c.type === "path" ? [c.labelRight] : usedInMatches(c.matches)));
/** Every label a projection names, child specifications' included (`Projection.allLabels`). */
const allLabels = (p: Projection): string[] => p.type !== "composite" ? [p.label] :
    p.components.flatMap(c => c.type !== "specification" ? [c.label] :
        [...declaredInMatches(c.matches), ...usedInMatches(c.matches), ...allLabels(c.projection)]);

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
export const unknowns = (s: Specification): string[] =>
    [...new Set([...declaredInMatches(s.matches), ...usedInMatches(s.matches), ...allLabels(s.projection)]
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

/** The items of `tied` but those a kept one before them stands for (`pruneTied`). */
const pruneTied = (same: (v: string, u: string) => boolean, tied: string[]): string[] =>
    tied.reduce((kept: string[], u) => kept.some(v => same(v, u)) ? kept : [...kept, u], []);

export type Score = (p: string[], u: string) => number[];
export type Same = (p: string[], v: string, u: string) => boolean;

/** The items of `r` whose `score` after `p` is least, kept as `pruneTied` keeps them. */
const keptTied = (score: Score, same: Same, p: string[], r: string[]): string[] => {
    const scored = r.map(u => [u, score(p, u)] as [string, number[]]);
    const tied = scored.filter(([, k]) => scored.every(([, k2]) => compareKeys(k, k2) <= 0)).map(([u]) => u);
    return pruneTied((v, u) => same(p, v, u), tied);
};

/**
 * The orders of `r` after `p` the search finds: each time, each item of those
 * left whose `score` after those before it is least, but those an item kept
 * before them stands for (`orderings`).
 */
function orderings(score: Score, same: Same, p: string[], r: string[]): string[][] {
    if (r.length === 0) return [p];
    return keptTied(score, same, p, r).flatMap(u => orderings(score, same, [...p, u], r.filter(x => x !== u)));
}

/**
 * `orderings`, its work counted: what is left of `fuel` once the search has
 * taken one at each order it extends, with the orders it finds; or undefined
 * if it runs out (`orderingsWithin`).
 */
export function orderingsWithin(score: Score, same: Same, fuel: number, p: string[], r: string[]): [number, string[][]] | undefined {
    if (r.length === 0) return [fuel, [p]];
    if (fuel === 0) return undefined;
    let f = fuel - 1;
    const os: string[][] = [];
    for (const u of keptTied(score, same, p, r)) {
        const found = orderingsWithin(score, same, f, [...p, u], r.filter(x => x !== u));
        if (found === undefined) return undefined;
        f = found[0];
        for (const o of found[1]) os.push(o);
    }
    return [f, os];
}

/** The item of `xs` with the least key; the first of them, if several (`minByKey`). */
const minByKey = <T>(key: (x: T) => number[], xs: T[]): T =>
    xs.slice(1).reduce((x, y) => compareKeys(key(x), key(y)) <= 0 ? x : y, xs[0]);

/** The renaming that exchanges the `i`th of `o` and the `i`th of `o2` (`exchange`). */
const exchange = (o: string[], o2: string[]) => (x: string): string =>
    o.indexOf(x) >= 0 ? (o2[o.indexOf(x)] ?? x) : o2.indexOf(x) >= 0 ? (o[o2.indexOf(x)] ?? x) : x;

/** Every label the conditions declare, at any depth (`declaredInConditions`). */
const declaredInConditions = (cs: Condition[]): string[] =>
    cs.flatMap(c => c.type === "path" ? [] : c.matches.flatMap(m => [m.unknown.name, ...declaredInConditions(m.conditions)]));

type Enclosing = [string, string[]][];
/** The matches that enclose the match of `x`, outermost first, and it (`enclosingMatches`). */
const enclosingMatches = (x: string, ms: Match[]): Enclosing | undefined => {
    for (const m of ms) {
        const here: [string, string[]] = [m.unknown.name, declaredInConditions(m.conditions)];
        if (m.unknown.name === x) return [here];
        const d = enclosingConditions(x, m.conditions);
        if (d) return [here, ...d];
    }
    return undefined;
};
const enclosingConditions = (x: string, cs: Condition[]): Enclosing | undefined => {
    for (const c of cs) if (c.type === "existential") { const d = enclosingMatches(x, c.matches); if (d) return d; }
    return undefined;
};
const enclosingProjection = (x: string, p: Projection): Enclosing | undefined => {
    if (p.type !== "composite") return undefined;
    for (const c of p.components) if (c.type === "specification") {
        const d = enclosingMatches(x, c.matches) ?? enclosingProjection(x, c.projection);
        if (d) return d;
    }
    return undefined;
};
/** The chain itself, then the other labels declared under its outermost match (`alignedLabels`). */
const alignedLabels = (e: Enclosing): string[] => {
    const chain = e.map(([a]) => a);
    return [...chain, ...(e[0]?.[1] ?? []).filter(x => !chain.includes(x))];
};

/** `Specification.enclosing`. */
const enclosing = (s: Specification, x: string): Enclosing =>
    enclosingMatches(x, s.matches) ?? enclosingProjection(x, s.projection) ?? [];

/** The label the match of `x` in `ms` names in its first path condition (`pathParent`). */
const pathParent = (ms: Match[], x: string): string | undefined => {
    const c = ms.find(m => m.unknown.name === x)?.conditions.find(c => c.type === "path");
    return c?.type === "path" ? c.labelRight : undefined;
};
/** `x`, then the match of `ms` it names first in a path condition, and so on, at most `n` times (`pathChain`). */
const pathChain = (ms: Match[], n: number, x: string): string[] => {
    const y = n === 0 ? undefined : pathParent(ms, x);
    return y !== undefined && ms.some(m => m.unknown.name === y) ? [x, ...pathChain(ms, n - 1, y)] : [x];
};
/** `xs`, then the unknowns of the matches of `ms` that name one of them in a path condition, and so on, `n` times (`pathBelow`). */
const pathBelow = (ms: Match[], n: number, xs: string[]): string[] => {
    if (n === 0) return [];
    const next = ms.filter(m => m.conditions.some(c => c.type === "path" && xs.includes(c.labelRight))).map(m => m.unknown.name);
    return [...xs, ...(next.length === 0 ? [] : pathBelow(ms, n - 1, next))];
};
/** The labels of the subtree of the level under the `k`th of the chain `c` (`pathLabels`). */
const pathLabels = (ms: Match[], c: string[], k: number): string[] => {
    const chain = c.slice(0, k + 1).reverse();
    const below = [...chain, ...new Set(pathBelow(ms, ms.length, c.slice(k, k + 1)).filter(x => !chain.includes(x)))];
    return [...below, ...below.flatMap(x => {
        const m = ms.find(m => m.unknown.name === x);
        return m ? declaredInConditions(m.conditions) : [];
    })];
};

const relabel = (f: (x: string) => string, s: Specification): Specification =>
    ({ ...s, matches: relabelMatches(f, s.matches), projection: relabelProjection(f, s.projection) });

/**
 * `σ` is a symmetry of `s` that keeps `p`: it maps the unknowns to unknowns,
 * undoing itself; it keeps the givens' names and those of `p`; and `s`
 * renamed by it sorts as `s` does (`Specification.isSymmetry`).
 */
const isSymmetry = (s: Specification, us: string[], key: number[], p: string[], sigma: (x: string) => string): boolean =>
    us.every(x => us.includes(sigma(x)) && sigma(sigma(x)) === x) &&
    s.given.every(g => sigma(g.label.name) === g.label.name) && p.every(x => sigma(x) === x) &&
    compareKeys(specKey(sorted(relabel(sigma, s))), key) === 0;

/** The search's score: the key of `s` with `p` numbered, then `u` (`Specification.score`). */
export const scoreOf = (s: Specification): Score => (p, u) => specKey(named(s, [...p, u]));

/**
 * `u` is `v` after `p` up to a symmetry of `s` that keeps `p`: the two
 * exchanged; or their matches, or those that enclose them one level out at a
 * time, exchanged with the labels declared under them, the chains down to
 * `v` and `u` paired first; or, in the specification's own level, the
 * matches below the two, or below those they name through path conditions
 * one step up at a time, exchanged likewise (`Specification.symmetric`).
 */
const symmetricOf = (s: Specification): Same => {
    const us = unknowns(s), key = specKey(sorted(s));
    return (p, v, u) => {
        const holds = (sigma: (x: string) => string) => sigma(v) === u && isSymmetry(s, us, key, p, sigma);
        const ev = enclosing(s, v), eu = enclosing(s, u);
        const levels = Array.from({ length: Math.min(ev.length, eu.length) }, (_, k) => k);
        const ms = s.matches, cv = pathChain(ms, ms.length, v), cu = pathChain(ms, ms.length, u);
        const steps = Array.from({ length: Math.min(cv.length, cu.length) }, (_, k) => k);
        return holds(exchange([v], [u])) ||
            levels.some(k => holds(exchange(alignedLabels(ev.slice(ev.length - (k + 1))), alignedLabels(eu.slice(eu.length - (k + 1)))))) ||
            steps.some(k => holds(exchange(pathLabels(ms, cv, k), pathLabels(ms, cu, k))));
    };
};

/**
 * The specification under the numbering of its unknowns, of those the search
 * finds, whose sorted specification has the least key; the first of them, if
 * several (`Specification.leastNamed`, `minByKey`).
 */
const leastNamed = (s: Specification): Specification => leastOf(s, orderings(scoreOf(s), symmetricOf(s), [], unknowns(s)));

/** `s` under the numbering, of the orders `os`, whose sorted specification has the least key (`Specification.leastOf`). */
const leastOf = (s: Specification, os: string[][]): Specification => {
    const ns = os.map(o => named(s, o));
    return ns.length === 0 ? sorted(s) : minByKey(specKey, ns);
};

/**
 * The normal form of `s`, and what is left of `fuel` once its search has taken
 * a step for each order it extends; or undefined if it runs out
 * (`Specification.normalizeWithin`).
 */
export const normalizeWithin = (fuel: number, s: Specification): [Specification, number] | undefined => {
    const e = { ...s, projection: eraseProjection(s.projection) };
    const found = orderingsWithin(scoreOf(e), symmetricOf(e), fuel, [], unknowns(e));
    return found && [leastOf(e, found[1]), found[0]];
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
export const writings = (s: Specification): Specification[] => writingsOf(normalize(s));

/** The writings of the normal form `n` (`writingsOf`). */
export function writingsOf(n: Specification): Specification[] {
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

/** The specifications but those that sort as one before them (`firstOfSorted`): they have its normal form. */
export function firstOfSorted(fs: Specification[]): Specification[] {
    const seen = new Set<string>();
    return fs.filter(f => {
        const key = specKey(sorted(f)).join(",");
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
