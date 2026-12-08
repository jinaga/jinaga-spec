// A port of JinagaSpec/CanonOrder.lean (jinaga-spec#156, "canonical order +
// written cut"): every level's matches put in one order that reads only the
// level's structure, each path condition written on its later end, each
// existential condition on the last match of its level it names; a condition
// written twice then kept once, the order computed again, and the feeds cut as
// written (`canonFeedsOf`).
//
// The developer's rule: matches are put in a canonical order, the cheapest
// join from the givens first, then matches with more conditions, then
// structure; a condition's excluding feed is everything before it.
//
// Ported line for line. The one difference is the labelling that decides
// ties (`rankOf`): it is computed only when two matches tie on everything
// else, which the result does not show.

import { writtenFeedsOf } from "./feed-builder.ts";
import { withDistinctLabels } from "./distinct-labels.ts";
import { compareKeys, indexIn, listKey, minByKey, nameKey, roleKey, sortKeys } from "./label.ts";
import type { Key } from "./label.ts";
import { freeIn } from "./well-formed.ts";
import type { Component, Condition, Match, Projection, Specification } from "./well-formed.ts";
import { eraseProjection, leafOrder, normalize, specKey } from "./writings.ts";
import { collapseSpecification } from "./established.ts";

type PathCondition = Extract<Condition, { type: "path" }>;
type Edge = [string, PathCondition];
type Cost = [number, number];

const isPath = (c: Condition): c is PathCondition => c.type === "path";

/** Every label a condition names from outside itself (`Condition.freeLabels`). */
const freeLabels = (c: Condition): string[] =>
    c.type === "path" ? [c.labelRight] : freeIn(c.matches.map(m => m.unknown.name), c.matches);

/* ---------------- A level's structure ---------------- */

/** The path conditions of a level's matches, each with the match it is written on (`unitEdges`). */
export const unitEdges = (ms: Match[]): Edge[] =>
    ms.flatMap(m => m.conditions.flatMap(c => isPath(c) ? [[m.unknown.name, c] as Edge] : []));

/** The existential conditions of a level's matches, in order (`existentials`). */
export const existentials = (ms: Match[]): Condition[] => ms.flatMap(m => m.conditions.filter(c => !isPath(c)));

/** A path condition of the edges joins `x` and `y`, in either direction (`joins`). */
const joins = (es: Edge[], x: string, y: string): boolean =>
    es.some(([a, pc]) => (a === x && pc.labelRight === y) || (a === y && pc.labelRight === x));

/** The lesser cost, lexicographically, of two that may be missing (`minCost`). */
const minCost = (a: Cost | undefined, b: Cost | undefined): Cost | undefined =>
    a === undefined ? b : b === undefined ? a : (b[0] < a[0] || (b[0] === a[0] && b[1] < a[1])) ? b : a;

/** The cost of `x`, read from the costs `d` of the nodes (`costOf`). */
const costOf = (nodes: string[], d: (Cost | undefined)[]) => (x: string): Cost | undefined => {
    const i = indexIn(x, nodes);
    return i === undefined ? undefined : d[i];
};

/** The cost of reaching `x` by one path condition from a node of cost `d` (`relaxCost`). */
const relaxCost = (es: Edge[], d: (x: string) => Cost | undefined) => (x: string): Cost | undefined =>
    es.reduce<Cost | undefined>((acc, [a, pc]) => {
        const len = pc.rolesLeft.length + pc.rolesRight.length;
        const r = a === x ? d(pc.labelRight) : undefined;
        const viaRight: Cost | undefined = r && [r[0] + (pc.rolesLeft.length === 0 ? 0 : 1), r[1] + len];
        const l = pc.labelRight === x ? d(a) : undefined;
        const viaLeft: Cost | undefined = l && [l[0] + (pc.rolesRight.length === 0 ? 0 : 1), l[1] + len];
        return minCost(acc, minCost(viaRight, viaLeft));
    }, d(x));

/** The cheapest join of each node, the context then the units, from the context (`dists`). */
const dists = (ctx: string[], units: string[], es: Edge[]): (Cost | undefined)[] => {
    const nodes = [...ctx, ...units];
    let d: (Cost | undefined)[] = nodes.map(x => ctx.includes(x) ? [0, 0] as Cost : undefined);
    for (let i = 0; i < units.length; i++) d = nodes.map(relaxCost(es, costOf(nodes, d)));
    return d;
};

/** How many of the conditions are existential with the flag `e` and name `x` (`naming`). */
const naming = (cs: Condition[], e: boolean, x: string): number =>
    cs.filter(c => c.type === "existential" && c.exists === e && freeLabels(c).includes(x)).length;

/** An end of a path condition: its place in the context, or its type (`endKey`). */
const endKey = (ctx: string[], ms: Match[], x: string): Key => {
    const p = indexIn(x, ctx);
    return p !== undefined ? [0, p] : [1, ...nameKey(ms.find(m => m.unknown.name === x)?.unknown.type ?? "")];
};

const rolesKey = (rs: PathCondition["rolesLeft"]): Key => listKey(roleKey, rs);

/** The path conditions of the level at `x`, each from `x`'s side (`edgeKeys`). */
const edgeKeys = (ctx: string[], ms: Match[], x: string): Key[] =>
    unitEdges(ms).flatMap(([a, pc]) => [
        ...(a === x ? [[...rolesKey(pc.rolesLeft), ...endKey(ctx, ms, pc.labelRight), ...rolesKey(pc.rolesRight)]] : []),
        ...(pc.labelRight === x ? [[...rolesKey(pc.rolesRight), ...endKey(ctx, ms, a), ...rolesKey(pc.rolesLeft)]] : [])]);

/** The structure of a match of the level (`structKey`). */
export const structKey = (ctx: string[], ms: Match[], m: Match): Key =>
    [...nameKey(m.unknown.type), ...listKey((k: Key) => k, sortKeys(edgeKeys(ctx, ms, m.unknown.name)))];

/** The key of a match of the level (`unitKey`). */
const unitKey = (rank: (x: string) => number, ctx: string[], ms: Match[], d: (x: string) => Cost | undefined, m: Match): Key => {
    const x = m.unknown.name, cs = existentials(ms), c = d(x);
    return [...(c ? [0, c[0], c[1]] : [1, 0, 0]), cs.length - naming(cs, false, x), cs.length - naming(cs, true, x),
        ...structKey(ctx, ms, m), rank(x)];
};

/* ---------------- The order of a level ---------------- */

/** The next unit to place (`pickNext`). */
const pickNext = (joined: (i: number, j: number) => boolean, toCtx: (i: number) => boolean,
    key: (i: number) => Key, placed: number[], rest: number[]): number => {
    const c1 = rest.filter(u => placed.some(p => joined(u, p)));
    const c2 = rest.filter(u => toCtx(u) || placed.some(p => joined(u, p)));
    const cands = c1.length > 0 ? c1 : c2.length > 0 ? c2 : rest;
    return cands.length === 0 ? 0 : minByKey(key, cands[0], cands.slice(1));
};

/** The units placed one at a time (`greedy`). */
const greedy = (joined: (i: number, j: number) => boolean, toCtx: (i: number) => boolean,
    key: (i: number) => Key, n: number, placed: number[], rest: number[]): number[] => {
    for (; n > 0 && rest.length > 0; n--) {
        const x = pickNext(joined, toCtx, key, placed, rest);
        placed = [...placed, x];
        const i = rest.indexOf(x);
        if (i >= 0) rest = [...rest.slice(0, i), ...rest.slice(i + 1)];
    }
    return n === 0 ? [...placed, ...rest] : placed;
};

/** The canonical order of a level, as indices into it (`levelOrder`). */
export const levelOrder = (rank: (x: string) => number, ctx: string[], ms: Match[]): number[] => {
    const es = unitEdges(ms), units = ms.map(m => m.unknown.name);
    const d = costOf([...ctx, ...units], dists(ctx, units, es));
    const name = (i: number) => units[i] ?? "";
    const keys = new Map<number, Key>();
    const key = (i: number): Key => {
        if (!keys.has(i)) keys.set(i, ms[i] ? unitKey(rank, ctx, ms, d, ms[i]) : []);
        return keys.get(i)!;
    };
    return greedy((i, j) => joins(es, name(i), name(j)), i => es.some(([a, pc]) => a === name(i) && ctx.includes(pc.labelRight)),
        key, ms.length, [], ms.map((_, i) => i));
};

/** The items of `L` at the indices, in their order (`permuteBy`). */
const permuteBy = <T>(idx: number[], L: T[]): T[] => idx.flatMap(i => i < L.length ? [L[i]] : []);

/** The names of a level's matches in canonical order (`orderedNames`). */
const orderedNames = (rank: (x: string) => number, ctx: string[], ms: Match[]): string[] =>
    permuteBy(levelOrder(rank, ctx, ms), ms).map(m => m.unknown.name);

/* ---------------- Where conditions go ---------------- */

/** Where a condition goes among the matches of its level: the last it names, or the first (`hostOf`). */
const hostOf = (ms: Match[], c: Condition): number => {
    const named = freeLabels(c);
    return ms.reduce((h, m, i) => named.includes(m.unknown.name) ? i : h, 0);
};

/** The path conditions written on the `i`th match once each is on its later end (`homed`). */
const homed = (L: Match[], i: number): PathCondition[] => {
    const units = L.map(m => m.unknown.name);
    return unitEdges(L).flatMap(([a, pc]): PathCondition[] => {
        const ia = indexIn(a, units), ib = indexIn(pc.labelRight, units);
        if (ia === undefined) return [];
        if (ib !== undefined && ia < ib)
            return ib === i ? [{ type: "path", rolesLeft: pc.rolesRight, labelRight: a, rolesRight: pc.rolesLeft }] : [];
        return ia === i ? [pc] : [];
    });
};

/** The order of a match's path conditions (`pathSortKey`). */
const pathSortKey = (ctx: string[], pc: PathCondition): Key =>
    [indexIn(pc.labelRight, ctx) ?? ctx.length, ...rolesKey(pc.rolesLeft), ...rolesKey(pc.rolesRight)];

/** The order of a match's existential conditions (`condSortKey`). */
const condSortKey = (rank: (x: string) => number, ctx: string[], c: Condition): Key =>
    c.type === "path" ? [] : [c.exists ? 1 : 0, ...listKey((m: Match) => structKey(ctx, c.matches, m), c.matches),
        c.matches.length > 0 ? rank(c.matches[0].unknown.name) : 0];

/** The items sorted by their key, stably (`List.mergeSort`). */
const sortBy = <T>(key: (x: T) => Key, xs: T[]): T[] =>
    xs.map(x => [key(x), x] as [Key, T]).sort((a, b) => compareKeys(a[0], b[0])).map(([, x]) => x);

/** A level in canonical order, its conditions placed (`arrange`). */
const arrange = (rank: (x: string) => number, ctx: string[], L: Match[]): Match[] => {
    const cs = existentials(L);
    return L.map((m, i) => ({
        unknown: m.unknown,
        conditions: [...sortBy(pc => pathSortKey(ctx, pc), homed(L, i)),
            ...sortBy(c => condSortKey(rank, ctx, c), cs.filter(c => hostOf(L, c) === i))]
    }));
};

/** One level put in canonical order, its matches `inner` with their conditions' levels canonical (`levelStep`). */
const levelStep = (rank: (x: string) => number, ctx: string[], ms: Match[], inner: Match[]): Match[] =>
    arrange(rank, [...ctx, ...orderedNames(rank, ctx, ms)], permuteBy(levelOrder(rank, ctx, ms), inner));

/** Each existential condition's level of the matches put in canonical order (`canonIn`, `canonConds`). */
const canonIn = (rank: (x: string) => number, ctx: string[], ms: Match[]): Match[] =>
    ms.map(m => ({ unknown: m.unknown, conditions: m.conditions.map(c => isPath(c) ? c :
        { ...c, matches: levelStep(rank, ctx, c.matches, canonIn(rank, [...ctx, ...orderedNames(rank, ctx, c.matches)], c.matches)) }) }));

/** A level in canonical order, at every depth (`canonLevel`). */
export const canonLevel = (rank: (x: string) => number, ctx: string[], ms: Match[]): Match[] =>
    levelStep(rank, ctx, ms, canonIn(rank, [...ctx, ...orderedNames(rank, ctx, ms)], ms));

/** Each child specification in canonical order (`canonProjection`). */
const canonProjection = (rank: (x: string) => number, ctx: string[], p: Projection): Projection =>
    p.type !== "composite" ? p : {
        type: "composite",
        components: p.components.map(c => c.type !== "specification" ? c :
            { ...c, matches: canonLevel(rank, ctx, c.matches), projection: canonProjection(rank, [...ctx, ...orderedNames(rank, ctx, c.matches)], c.projection) } as Component)
    };

/* ---------------- The labelling that decides ties ---------------- */

/** A level written as every writing of it is alike (`spreadStep`). */
const spreadStep = (L: Match[]): Match[] => {
    const es = unitEdges(L), cs = existentials(L), units = L.map(m => m.unknown.name);
    return L.map(m => {
        const x = m.unknown.name;
        return {
            unknown: m.unknown,
            conditions: [...m.conditions.filter(isPath),
                ...es.filter(([, pc]) => pc.labelRight === x).map(([a, pc]): Condition => ({ type: "path", rolesLeft: pc.rolesRight, labelRight: a, rolesRight: pc.rolesLeft })),
                ...cs.filter(c => freeLabels(c).includes(x) || !units.some(u => freeLabels(c).includes(u)))]
        };
    });
};

const spreadIn = (ms: Match[]): Match[] =>
    ms.map(m => ({ unknown: m.unknown, conditions: m.conditions.map(c => isPath(c) ? c : { ...c, matches: spreadStep(spreadIn(c.matches)) }) }));

const spreadProjection = (p: Projection): Projection => p.type !== "composite" ? p : {
    type: "composite",
    components: p.components.map(c => c.type !== "specification" ? c :
        { ...c, matches: spreadStep(spreadIn(c.matches)), projection: spreadProjection(c.projection) } as Component)
};

/** The specification spread at every level, its fact, field and hash projections dropped (`spreadSpec`). */
const spreadSpec = (s: Specification): Specification => {
    const p = eraseProjection(s.projection);
    return { ...s, matches: spreadStep(spreadIn(s.matches)), projection: spreadProjection(p) };
};

/**
 * `t` is a writing of `s` (`Specification.isWritingOf`): the two renamed apart
 * and spread have one normal form, so renamed apart and spread, `s` renamed
 * legally sorts as `t`.
 */
export const isWritingOf = (s: Specification, t: Specification): boolean =>
    compareKeys(specKey(normalize(spreadSpec(withDistinctLabels(structuredClone(s) as any) as Specification))),
        specKey(normalize(spreadSpec(withDistinctLabels(structuredClone(t) as any) as Specification)))) === 0;

/** Each label's place in the order `o`, a label not in it after every one (`rankIn`). */
const rankIn = (o: string[]) => (x: string): number => indexIn(x, o) ?? o.length;

/* ---------------- The specification in canonical order ---------------- */

/**
 * The specification in canonical order (`Specification.canonOrder`), the
 * labelling of the specification spread computed once. It asks that no two
 * matches declare the same label: apply it to the specification renamed apart.
 */
export const canonOrder = (s: Specification): Specification => {
    const rank = rankIn(leafOrder(spreadSpec(s))), ctx = s.given.map(g => g.label.name);
    return { ...s, matches: canonLevel(rank, ctx, s.matches), projection: canonProjection(rank, [...ctx, ...orderedNames(rank, ctx, s.matches)], s.projection) };
};

/**
 * A read or a rule in canonical order (`Specification.inCanonOrder`): renamed
 * apart, in canonical order, collapsed, and in canonical order again. The
 * collapse is per match, so it follows the order, which puts a condition
 * written twice on one match; the order is then computed again, from the
 * specification with each condition once.
 */
export const inCanonOrder = (s: Specification): Specification =>
    canonOrder(collapseSpecification(canonOrder(withDistinctLabels(s as any) as Specification)));

/** The feeds of a read or a rule: in canonical order, cut as written (`canonFeeds`). */
export const canonFeedsOf = (s: Specification): Specification[] =>
    writtenFeedsOf(inCanonOrder(s) as any) as Specification[];
