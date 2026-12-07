// A port of JinagaSpec/Writings.lean (jinaga-spec#104): every writing of a
// specification in an order its scope allows. A rule's feeds are those of
// every writing of its share specification that connects them
// (`writingFeeds`, ./content-store.ts), not those of the order it is written in.
//
// A writing has the matches of each level (its own, those of each
// existential condition at any depth, and those of each child specification)
// in an order that puts each match after every match of its level whose
// unknown it names, and each match's path conditions followed by its
// existential conditions in each order; it is well formed. Not every such
// order: of each sequence the feeds walk in order, one order for each set of
// its items some order puts before a cut with every feed cut so far joined,
// then the cut, then the rest in an order that joins every feed after it
// (`prefixOrders`), each sequence entered with the partial feeds that enter
// it (`levelThrough`, `negThrough`): sets, not orders (jinaga-spec#145). The
// writings are enumerated from the specification's normal form (a port of
// NormalForm.lean), which drops the fact, field, hash and time projections (a
// feed has none), names the unknowns canonically, and sorts the matches of
// every level and the conditions of every match by their key, so two
// writings of a specification, renamed or reordered, have the same writings.

import { addLast, asFeed, level, levelWalk, needs, negativesOf, negWalk, walksSuccessor } from "./feed-builder.ts";
import { canonicalLeaf, cell, compareKeys, indexIn, inv, keyOf, listKeyOn as listKey, nameKeyOn as nameKey,
    roleKeyOn as roleKey } from "./label.ts";
import type { Cell, CGraph, Key, Out } from "./label.ts";
import { descendants, isJoined, isWellFormed } from "./well-formed.ts";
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

/**
 * The orders of a sequence whose cuts its feeds need, by prefix sets (bit
 * sets of the positions of `items`) (`prefixOrders`). An item is placed after
 * a set when every item it `needs` is in the set; it is placed in one of its
 * writings, as `writes` gives them after the order placed so far, that `ok`
 * accepts there. `reach`: for each set, an order of it placed so, the first
 * item by position that can be placed last; `steps`: for each set `reach`
 * orders and each item that can be placed after it, the item's writings `ok`
 * accepts there, computed once; `tail`: for each set `reach` orders, the
 * positions of the rest in an order they can be placed in after it, the first
 * item by position that can be placed next. The orders: the whole sequence
 * (`tail` of the empty set), and for each set `reach` orders and each item
 * outside it that `cuts`, the set's order, then each writing of the item `ok`
 * accepts there, then the rest in `tail`'s order, each written after the
 * prefix the order actually has, in its first writing `ok` accepts there, an
 * order dropped if one has none (`complete`): every order returned is placed
 * so. Each order once. With no item that cuts, the sets are not enumerated:
 * the first order, each item in its first writing (no feed is cut there, so
 * `ok` accepts every writing). Cost: `2ⁿ` sets of `n` items, `n` calls of
 * `writes` and `ok` each, then `n` for each order returned, in a sequence
 * with a cut.
 */
export function prefixOrders<A, B>(items: B[], needs: (x: B, y: B) => boolean, cuts: (x: B) => boolean,
    writes: (o: A[], x: B) => A[], ok: (o: A[], x: A) => boolean, key: (o: A[]) => string): A[][] {
    if (!items.some(cuts)) {
        const xs = firstOrder(needs, items.length, items);
        if (xs === undefined) return [];
        let o: A[] = [];
        for (const x of xs) { const w = writes(o, x)[0]; if (w === undefined) return []; o = [...o, w]; }
        return [o];
    }
    const n = items.length, N = 2 ** n;
    const has = (T: number, i: number) => Math.floor(T / 2 ** i) % 2 === 1;
    const range = [...Array(n).keys()];
    const fits = (T: number, i: number) => !has(T, i) && range.every(j => j === i || has(T, j) || !needs(items[i], items[j]));
    const accepted = (o: A[], i: number) => writes(o, items[i]).filter(x => ok(o, x));
    const reach: (A[] | undefined)[] = [], steps: A[][][] = [];
    for (let T = 0; T < N; T++) {
        let r: A[] | undefined = T === 0 ? [] : undefined;
        for (const i of range) {
            if (T === 0 || !has(T, i)) continue;
            const o = reach[T - 2 ** i], x = steps[T - 2 ** i][i][0];
            if (o !== undefined && x !== undefined) { r = [...o, x]; break; }
        }
        reach.push(r);
        steps.push(range.map(i => r !== undefined && fits(T, i) ? accepted(r, i) : []));
    }
    const tail: (number[] | undefined)[] = Array(N).fill(undefined);
    for (let T = N - 1; T >= 0; T--) {
        if (T + 1 === N) { tail[T] = []; continue; }
        for (const i of range) {
            const t = tail[T + 2 ** i];
            if (t !== undefined && steps[T][i].length > 0) { tail[T] = [i, ...t]; break; }
        }
    }
    const complete = (o: A[], is: number[]): A[] | undefined => {
        for (const i of is) { const x = accepted(o, i)[0]; if (x === undefined) return undefined; o = [...o, x]; }
        return o;
    };
    const orders: A[][] = [];
    const push = (o: A[] | undefined) => { if (o !== undefined) orders.push(o); };
    if (tail[0] !== undefined) push(complete([], tail[0]));
    for (let T = 0; T < N; T++) {
        const o = reach[T];
        if (o === undefined) continue;
        for (const i of range) {
            if (!cuts(items[i])) continue;
            const t = tail[T + 2 ** i];
            if (t !== undefined) for (const x of steps[T][i]) push(complete([...o, x], t));
        }
    }
    const seen = new Set<string>();
    return orders.filter(o => { const k = key(o); if (seen.has(k)) return false; seen.add(k); return true; });
}

/** Every way of taking one item of each list, in order (`choices`). */
export const choices = <T>(xss: T[][]): T[][] =>
    xss.length === 0 ? [[]] : xss[0].flatMap(x => choices(xss.slice(1)).map(rest => [x, ...rest]));

/** The match has a negative condition, at any depth of positive condition: the level's feeds are cut at it (`Match.cuts`). */
export const cuts = (m: Match): boolean => negativesOf([m]).length > 0;

/** A positive existential condition with no negative condition at any depth (`Condition.isPlain`). */
export const isPlainCondition = (c: Condition): boolean =>
    c.type === "existential" && c.exists && negativesOf(c.matches).length === 0;

/** A condition the feeds walk in order: a negative one, or a positive one that holds one (`Condition.isWalked`). */
export const isWalked = (c: Condition): boolean => c.type === "existential" && !isPlainCondition(c);

/* ---------------- The feeds a sequence is entered with ---------------- */

type K = (Q: Match[]) => Match[][];
/** The partial feeds `levelFeeds` hands `k`, but not the excluding feeds, which stop (`levelThrough`). */
export const levelThrough = (k: K, P: Match[], ms: Match[]): Match[][] =>
    ms.length === 0 ? k(P) : negThrough(Q => levelThrough(k, Q, ms.slice(1)), [...P, ...level([ms[0]])], negativesOf([ms[0]]));
/** The partial feeds `negFeeds` hands `k` (`negThrough`). */
export function negThrough(k: K, Q: Match[], negs: Match[][]): Match[][] {
    if (negs.length === 0) return k(Q);
    const [ns, ...rest] = negs;
    return [...negThrough(k, addLast({ type: "existential", exists: false, matches: level(ns) }, Q), rest),
        ...negativesOf(ns).flatMap(ns2 => levelThrough(Q2 => negThrough(k, Q2, rest), [...Q, ...level(ns)], ns2))];
}
/**
 * The excluding feeds that walk a successor edge, of the level `ms` after `P`
 * and of the negative conditions `negs` after `Q`, each cut at the feed so
 * far, as a rule's writing cuts them (`levelStops`, `negStops`): feed-builder's
 * walk, with nothing after (`writtenFeeds`). `joinedAll` reads no other feed.
 */
const levelStops = (P: Match[], ms: Match[]): Match[][] => [...levelWalk(false, function* () {}, false, [], P, [], ms)];
const negStops = (Q: Match[], negs: Match[][]): Match[][] =>
    [...negWalk(false, function* () {}, false, { base: [], holders: [], states: [] }, Q, negs)];
const enter: K = Q => [Q];

/** Every feed of `fs` that walks a successor edge, as a feed of `given`, is joined (`joinedAll`). */
export const joinedAll = (given: { label: Label }[], fs: Match[][]): boolean =>
    fs.every(f => !walksSuccessor(f) || isJoined(asFeed(given, f)));

/** The partial feeds after walking `ms` from each of `ctx` (`through`). */
export const through = (ctx: Match[][], ms: Match[]): Match[][] => ctx.flatMap(P => levelThrough(enter, P, ms));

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
// its end; a name is the list of its characters' code points. The writers
// (`listKey`, `nameKey`, `roleKey`, `keyOf`) are label.ts's, shared with
// canonical.ts.
const labelKey = (out: Out, l: Label): void => { nameKey(out, l.name); nameKey(out, l.type); };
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
const conditionKey = keyOf(conditionKeyOn);
const matchKey = keyOf(matchKeyOn);
export const specKey = keyOf((out: Out, s: Specification): void => {
    listKey(labelKey, out, s.given.map(g => g.label)); listKey(matchKeyOn, out, s.matches); projectionKey(out, s.projection);
});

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
export const relabelMatches = (f: (x: string) => string, ms: Match[]): Match[] =>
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
export const named = (s: Specification, numbered: string[]): Specification => {
    const base = unknownPrefix(s.given.map(g => g.label)), us = unknowns(s);
    const f = (x: string) => numbered.indexOf(x) >= 0 ? base + numbered.indexOf(x) : us.includes(x) ? base : x;
    return sorted({ ...s, matches: relabelMatches(f, s.matches), projection: relabelProjection(f, s.projection) });
};

/*
 * The graph the search refines (`Specification.graph`): the givens and labels,
 * and an edge for each thing the specification says of them. A declaration is
 * an edge from the label to itself, labelled with its type and the scopes it is
 * declared in (`[0, flag]` an existential condition, `1 :: name` a child
 * specification); a path condition an edge each way labelled with both role
 * lists; an existential condition of the match of `x` an edge from `x` to each
 * unknown it declares and back (`scopeEdges`, `edgesMatches`).
 */
export type LEdge = [string, Key, string];
const rolesKey = keyOf((out: Out, rs: Role[]) => listKey(roleKey, out, rs));
const ctxKey = keyOf((out: Out, ctx: Key[]) => listKey((o: Out, k: Key) => { o.push(...k); }, out, ctx));
const flagKey = (e: boolean): number => e ? 1 : 0;
const scopeEdges = (x: string, e: boolean, ms: Match[]): LEdge[] =>
    ms.flatMap(m => [[x, [3, flagKey(e)], m.unknown.name], [m.unknown.name, [4, flagKey(e)], x]] as LEdge[]);
const edgesMatches = (ctx: Key[], ms: Match[]): LEdge[] => ms.flatMap(m => [
    [m.unknown.name, [0, ...ctxKey(ctx), ...keyOf(nameKey)(m.unknown.type)], m.unknown.name] as LEdge,
    ...edgesConditions(ctx, m.unknown.name, m.conditions)]);
const edgesConditions = (ctx: Key[], x: string, cs: Condition[]): LEdge[] => cs.flatMap(c => c.type === "path"
    ? [[x, [1, ...rolesKey(c.rolesLeft), ...rolesKey(c.rolesRight)], c.labelRight],
        [c.labelRight, [2, ...rolesKey(c.rolesLeft), ...rolesKey(c.rolesRight)], x]] as LEdge[]
    : [...scopeEdges(x, c.exists, c.matches), ...edgesMatches([...ctx, [0, flagKey(c.exists)]], c.matches)]);
const edgesProjection = (ctx: Key[], p: Projection): LEdge[] => p.type !== "composite" ? [] :
    p.components.flatMap(c => {
        if (c.type !== "specification") return [];
        const inner = [...ctx, [1, ...keyOf(nameKey)((c as Named).name ?? "")]];
        return [...edgesMatches(inner, c.matches), ...edgesProjection(inner, c.projection)];
    });
export const specEdges = (s: Specification): LEdge[] => [...edgesMatches([], s.matches), ...edgesProjection([], s.projection)];

/** The labels of the matches and projection, at every depth (`Specification.labelsIn`). */
export const labelsIn = (s: Specification): string[] =>
    [...declaredInMatches(s.matches), ...usedInMatches(s.matches), ...allLabels(s.projection)];

/** The specification with each label `x` of its matches and projection named `f(x)` (`Specification.relabel`). */
export const relabel = (f: (x: string) => string, s: Specification): Specification =>
    ({ ...s, matches: relabelMatches(f, s.matches), projection: relabelProjection(f, s.projection) });

/**
 * `rho` renames the unknowns of `s` legally: it keeps every given's name and
 * gives different names to different labels of `s` and its givens
 * (`Specification.isLegalRenaming`, which decides `LegalRenaming`). The
 * normal form is the same for a legal renaming only (`normalize_relabel`).
 */
export const isLegalRenaming = (s: Specification, rho: (x: string) => string): boolean => {
    const D = [...labelsIn(s), ...s.given.map(g => g.label.name)];
    return s.given.every(g => rho(g.label.name) === g.label.name) && D.every(x => D.every(y => rho(x) !== rho(y) || x === y));
};

/** The renaming a list of pairs gives: `x` to the name it is paired with first, a name it does not pair kept (`renamingOf`). */
export const renamingOf = (r: [string, string][]) => (x: string): string => r.find(p => p[0] === x)?.[1] ?? x;

/**
 * The specification as a coloured graph: the `i`th given coloured `[1, i]`, every other label `[2]`
 * (`Specification.graph`). The search individualizes its unknowns in it (`individualize`). The edges are the
 * specification's unless given (the mutants' edges).
 */
export const specGraph = (s: Specification, edges: LEdge[] = specEdges(s)): CGraph => {
    const givens = s.given.map(g => g.label.name);
    return {
        nodes: [...new Set([...givens, ...labelsIn(s)])],
        colour: x => {
            const j = indexIn(x, givens);
            return j !== undefined ? [1, j] : [2];
        },
        edges,
    };
};

/** The unknowns the search individualizes next (`Specification.cell`). */
export const specCell = (s: Specification): Cell => cell(specGraph(s));

/** The invariant of the node `p` (`Specification.inv`). */
export const specInv = (s: Specification): ((p: string[]) => Key) => inv(specGraph(s));

/** The key of a leaf, after its trace: the specification under its numbering, sorted (`Specification.leafKey`). */
export const leafKey = (s: Specification) => (o: string[]): Key => specKey(named(s, o));

/**
 * `s` under the numbering of its unknowns the search finds canonical
 * (`Specification.leastNamed`, `canonicalLeaf`).
 */
const leastNamed = (s: Specification): Specification => {
    const G = specGraph(s);
    const leaf = canonicalLeaf(cell(G), inv(G), leafKey(s), unknowns(s));
    return leaf ? named(s, leaf[0]) : sorted(s);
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

type Given = { label: Label }[];
const matchesKey = (ms: Match[]): string => JSON.stringify(ms);
const conditionsKey = (cs: Condition[]): string => JSON.stringify(cs);

/**
 * The writings of the level `ms`, entered with the partial feeds `ctx`: its
 * matches in the orders whose cuts its feeds need (`prefixOrders`), a match
 * placed when every feed cut so far is joined, each written as its
 * conditions allow in the context it is placed in (`levelWritings`).
 */
export const levelWritings = (given: Given, ctx: Match[][], ms: Match[]): Match[][] =>
    prefixOrders<Match, Match>(ms, needs, cuts,
        (o, m) => conditionWritings(given, through(ctx, o).map(P => [...P, ...level([m])]), m.unknown, m.conditions),
        (o, x) => joinedAll(given, ctx.flatMap(P => levelStops(P, [...o, x]))), matchesKey);

/**
 * The writings of the match `u` with conditions `cs`, its negative conditions
 * entered with the partial feeds `ctx`: its path and plain conditions in
 * their order, then its negative conditions, then its positive conditions
 * that hold one, in the orders whose cuts its feeds need (`conditionWritings`).
 */
function conditionWritings(given: Given, ctx: Match[][], u: Label, cs: Condition[]): Match[] {
    return choices(cs.filter(c => !isWalked(c)).map(c => c.type === "path" ? [c] :
        insideWritings(given, [], c.matches).map(ms => ({ ...c, matches: ms }) as Condition))).flatMap(fixed => {
        const negs = (o: Condition[]) => negativesOf([{ unknown: u, conditions: [...fixed, ...o] }]);
        const ctxN = (o: Condition[]) => ctx.flatMap(Q => negThrough(enter, Q, negs(o)));
        return prefixOrders<Condition, Condition>(cs.filter(isWalked),
            (a, b) => isPositive(a) && !isPositive(b), () => true,
            (o, c) => c.type === "path" ? [c] : c.exists
                ? liftedWritings(given, ctxN(o), c.matches).map(ms => ({ ...c, matches: ms }))
                : insideWritings(given, ctxN(o).map(Q => [...Q, ...level(c.matches)]), c.matches).map(ms => ({ ...c, matches: ms })),
            (o, x) => joinedAll(given, ctx.flatMap(Q => negStops(Q, negs([...o, x])))), conditionsKey)
            .map(o => ({ unknown: u, conditions: [...fixed, ...o] }));
    });
}
const isPositive = (c: Condition): boolean => c.type === "existential" && c.exists;

/**
 * The writings of a positive condition's matches, which are in the level
 * already: their negative conditions walked in their order, entered with the
 * partial feeds `ctx` (`liftedWritings`).
 */
const liftedWritings = (given: Given, ctx: Match[][], ms: Match[]): Match[][] =>
    prefixOrders<Match, Match>(ms, needs, cuts,
        (o, m) => conditionWritings(given, ctx.flatMap(Q => negThrough(enter, Q, negativesOf(o))), m.unknown, m.conditions),
        (o, x) => joinedAll(given, ctx.flatMap(Q => negStops(Q, negativesOf([...o, x])))), matchesKey);

/**
 * The writings of a negative condition's matches, a set to its feeds, in
 * their first order: each negative condition inside them, at any depth of
 * positive condition, walked from the partial feeds `ctx` (`insideWritings`).
 */
function insideWritings(given: Given, ctx: Match[][], ms: Match[]): Match[][] {
    const o = firstOrder(needs, ms.length, ms);
    return o === undefined ? [] : choices(o.map(m => choices(m.conditions.map(c => c.type === "path" ? [c] :
        (c.exists ? insideWritings(given, ctx, c.matches) : levelWritings(given, ctx, c.matches))
            .map(ns => ({ ...c, matches: ns }) as Condition))).map(cs => ({ unknown: m.unknown, conditions: cs }))));
}

const projectionWritings = (given: Given, ctx: Match[][], p: Projection): Projection[] =>
    p.type !== "composite" ? [p] : componentWritings(given, ctx, p.components).map(components => ({ type: "composite", components }));

/**
 * Every writing of the components: each child specification's matches
 * written as a level, entered with the partial feeds `ctx` that complete its
 * parent, and its projection after them (`componentWritings`).
 */
function componentWritings(given: Given, ctx: Match[][], cs: Component[]): Component[][] {
    if (cs.length === 0) return [[]];
    const [c, ...rest] = cs;
    if (c.type !== "specification") return componentWritings(given, ctx, rest).map(r => [c, ...r]);
    return levelWritings(given, ctx, c.matches).flatMap(ms => projectionWritings(given, through(ctx, ms), c.projection).flatMap(p =>
        componentWritings(given, ctx, rest).map(r => [{ ...c, matches: ms, projection: p } as Component, ...r])));
}

/**
 * Every writing of the specification in an order the scope allows, its fact,
 * field, hash and time projections dropped, each well formed
 * (`Specification.writings`).
 */
export const writings = (s: Specification): Specification[] => writingsOf(normalize(s));

/** The writings of the normal form `n` (`writingsOf`). */
export function writingsOf(n: Specification): Specification[] {
    return levelWritings(n.given, [[]], n.matches).flatMap(ms =>
        projectionWritings(n.given, through([[]], ms), n.projection).map(p => ({ ...n, matches: ms, projection: p })))
        .filter(w => isWellFormed(w));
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
