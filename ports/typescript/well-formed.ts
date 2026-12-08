// A reference implementation of `isWellFormed`, mirroring JinagaSpec/WellFormed.lean
// line for line. It depends on no other package, so it can be lifted as it
// stands. Its types are structural: they match `Specification` in
// `src/specification/specification.ts` in jinaga.js.
//
// It checks the preconditions of `splitBeforeFirstSuccessor`:
//   scoped      every label a path condition names is in scope
//   well-named  every declared label is new (not already in scope) and ordinary
//               (not reserved for the split: it does not begin with `__`)
//   projected   the projection names only givens and top-level unknowns
//
// A child specification in the projection is checked as a specification of its
// own: the parent's givens, and the parent's matches followed by its own
// (`isWellFormedDeep`, `Specification.descendants`). Not modelled yet, and
// ignored here: conditions on givens.
//
// `isConnectedDeep` (JinagaSpec/Connected.lean) is the check `buildFeeds`
// needs besides: every descendant, as a feed, is connected, and every feed is
// joined, so no feed is a product of two chains (jinaga/jinaga-spec#55). A
// given no match uses is allowed (jinaga/jinaga-spec#60). It reads the feeds from
// ./feed-builder.ts, which is the one dependency of this file.

import { asFeed, children, feedsOf, freeLabels, level, negativesOf, paths } from "./feed-builder.ts";
import { withDistinctLabels } from "./distinct-labels.ts";
import { inCanonOrder } from "./canon-order.ts";

export interface Label { name: string; type: string }
export interface Role { name: string; predecessorType: string }
export interface PathCondition { type: "path"; rolesLeft: Role[]; labelRight: string; rolesRight: Role[] }
export interface ExistentialCondition { type: "existential"; exists: boolean; matches: Match[] }
export type Condition = PathCondition | ExistentialCondition;
export interface Match { unknown: Label; conditions: Condition[] }
export type Component =
    | { type: "specification"; name: string; matches: Match[]; projection: Projection }
    | { type: "fact" | "field" | "hash" | "time"; name: string; label: string };
export type Projection =
    | { type: "composite"; components: Component[] }
    | { type: "fact" | "field" | "hash" | "time"; label: string };
export interface Specification {
    /** jinaga.js's givens carry conditions; Lean's `Specification` has none (see `bound`, ./content-store.ts). */
    given: { label: Label; conditions?: ExistentialCondition[] }[];
    matches: Match[];
    projection: Projection;
}

const isReserved = (name: string) => name.startsWith("__");

// `scope` holds the labels a match may join. A match adds its unknown to the
// scope of the matches after it, and of its own existential conditions. Scope
// is lexical: the labels a nested match declares do not outlive its condition,
// so sibling existential conditions may reuse a name.
function isWellFormedMatches(scope: string[], matches: Match[]): boolean {
    for (const match of matches) {
        const name = match.unknown.name;
        const inner = [name, ...scope];
        if (scope.includes(name) || isReserved(name) ||
            !match.conditions.every(c => isWellFormedCondition(inner, scope, c))) {
            return false;
        }
        scope = inner;
    }
    return true;
}

// `inner` is the scope of existential conditions, `outer` of path conditions.
function isWellFormedCondition(inner: string[], outer: string[], condition: Condition): boolean {
    return condition.type === "path"
        ? outer.includes(condition.labelRight)
        : isWellFormedMatches(inner, condition.matches);
}

/** The labels whose facts a projection names; a child specification names its own (`Projection.labels`). */
export function projectedLabels(projection: Projection): string[] {
    return projection.type === "composite"
        ? projection.components.flatMap(c => c.type === "specification" ? [] : [c.label])
        : [projection.label];
}

function isWellFormedNode(specification: Specification): boolean {
    const givens = specification.given.map(g => g.label.name);
    const unknowns = specification.matches.map(m => m.unknown.name);
    return givens.every(name => !isReserved(name)) &&
        isWellFormedMatches(givens, specification.matches) &&
        projectedLabels(specification.projection).every(label => givens.includes(label) || unknowns.includes(label));
}

/**
 * A specification and its child specifications at every depth, each as a
 * specification: the same givens, and the parent's matches followed by its own.
 */
export function descendants(specification: Specification): Specification[] {
    const children = specification.projection.type === "composite" ? specification.projection.components : [];
    return [specification, ...children.flatMap(c => c.type !== "specification" ? [] :
        descendants({ given: specification.given, matches: [...specification.matches, ...c.matches], projection: c.projection }))];
}

/** A specification and each child specification of its projection, at every depth, are well formed. */
export function isWellFormed(specification: Specification): boolean {
    return descendants(specification).every(isWellFormedNode);
}

// The connectivity check `invertSpecification` runs (`isConnected`,
// JinagaSpec/Inverse.lean, after jinaga.js's UnionFind.ts). A path condition
// joins its match's unknown to the label it names. An existential condition
// joins its match's unknown to every label its path conditions name. Only the
// givens the matches use are labels, as for a feed (`usedGivens`); UnionFind.ts
// counts every given, and so refuses an unused one (jinaga/jinaga-spec#60).

function referenced(matches: Match[]): string[] {
    return matches.flatMap(m => m.conditions.flatMap(c => c.type === "path" ? [c.labelRight] : referenced(c.matches)));
}

/** Every label, and every pair the connectivity check joins. */
function connections(matches: Match[]): { labels: string[]; edges: [string, string][] } {
    const labels: string[] = [];
    const edges: [string, string][] = [];
    for (const m of matches) {
        const u = m.unknown.name;
        labels.push(u);
        for (const c of m.conditions) {
            if (c.type === "path") {
                labels.push(c.labelRight);
                edges.push([u, c.labelRight]);
            } else {
                const inner = connections(c.matches);
                const names = referenced(c.matches);
                labels.push(...inner.labels, ...names);
                edges.push(...inner.edges, ...names.map(n => [u, n] as [string, string]));
            }
        }
    }
    return { labels, edges };
}

/** Every label is joined to every other, through path conditions or through labels an existential condition names. */
export function isConnected(specification: Specification): boolean {
    const { labels: matchLabels, edges } = connections(specification.matches);
    const given = usedGivens(specification.given, specification.matches);
    const labels = [...new Set([...given.map(g => g.label.name), ...matchLabels])];
    if (labels.length === 0) return true;
    let reached = [labels[0]];
    for (let i = 0; i < labels.length; i++) {
        reached = [...new Set([...reached, ...edges.flatMap(([a, b]) =>
            reached.includes(a) ? [b] : reached.includes(b) ? [a] : [])])];
    }
    return labels.every(l => reached.includes(l));
}

/** Labels the matches name but do not bind. `inner` holds the labels bound around them. */
export function freeIn(inner: string[], matches: Match[]): string[] {
    return matches.flatMap(m => m.conditions.flatMap(c => c.type === "path"
        ? (inner.includes(c.labelRight) ? [] : [c.labelRight])
        : freeIn([...inner, ...c.matches.map(n => n.unknown.name)], c.matches)));
}

/** The givens the matches name, in their path conditions or their filters, in the specification's order (`usedGivens`). */
export function usedGivens<G extends { label: Label }>(given: G[], matches: Match[]): G[] {
    const free = freeIn([], matches);
    return given.filter(g => free.includes(g.label.name));
}

/**
 * A feed is joined when its path conditions alone, its negative conditions'
 * filters dropped, join its matches and the givens it uses, so it is not a
 * product; and it passes `isConnected`, so each filter's matches are joined to
 * it (`isJoined`).
 */
export const isJoined = (f: Specification): boolean =>
    isConnected(f) && isConnected(asFeed(f.given, f.matches.map(paths)));

/**
 * Every descendant, as a feed, is connected, and every feed `buildFeeds`
 * emits is joined (`ConnectedDescendants`).
 */
export function isConnectedDeep(specification: Specification): boolean {
    // Renamed apart first (`withDistinctLabels`): a reused label joins nothing.
    const renamed = withDistinctLabels(structuredClone(specification)) as Specification;
    return descendants(renamed).every(d => isConnected(asFeed(d.given, d.matches))) &&
        feedsOf(renamed as any).every(isJoined);
}

/*
 * Product-free specifications (JinagaSpec/ProductFree.lean, jinaga-spec#156
 * option B), each over the specification renamed apart (`withDistinctLabels`):
 * sibling conditions may reuse a label, which `level` would join by. A level is the specification's matches, a child
 * specification's in the context of its parent's units, or a negative
 * condition's in the context of the units around it. `isProductFree`: at every
 * level, its units and its context's are joined by their path conditions, a
 * given joining nothing. `isBridged`: each negative condition, the units it
 * names, and the units that depend on none of those, are joined, in
 * canonical order.
 */

/** The path conditions among the matches' own labels: a given joins nothing (`edgesAmong`). */
const edgesAmong = (ms: Match[]): [string, string][] => {
    const own = ms.map(m => m.unknown.name);
    return ms.flatMap(m => m.conditions.flatMap(c => c.type === "path" && own.includes(c.labelRight)
        ? [[m.unknown.name, c.labelRight] as [string, string]] : []));
};

/** Every unknown is in the first one's class of the path conditions among them (`isLinked`). */
export function isLinked(ms: Match[]): boolean {
    const own = ms.map(m => m.unknown.name);
    if (own.length === 0) return true;
    const eqs = edgesAmong(ms);
    const reached = new Set([own[0]]);
    for (let i = 0; i <= eqs.length; i++)
        for (const [a, b] of eqs) { if (reached.has(a)) reached.add(b); else if (reached.has(b)) reached.add(a); }
    return own.every(x => reached.has(x));
}

type Level = [Match[], Match[]];
const levelsOf = (X: Match[], ms: Match[]): Level[] =>
    [[X, ms], ...negativesOf(ms as any).flatMap(ns => levelsOf([...X, ...level(ms as any) as Match[]], ns as Match[]))];
const projectionLevels = (X: Match[], p: Projection): Level[] =>
    children(p as any).flatMap(c => [...levelsOf(X, c.matches as Match[]),
        ...projectionLevels([...X, ...level(c.matches as any) as Match[]], c.projection as Projection)]);

/** Every level of the specification, with its context (`Specification.levels`). */
export const levels = (s: Specification): Level[] =>
    [...levelsOf([], s.matches), ...projectionLevels(level(s.matches as any) as Match[], s.projection)];

/** No level is a product (`isProductFree`). */
export const isProductFree = (s: Specification): boolean =>
    levels(withDistinctLabels(structuredClone(s)) as Specification).every(([X, ms]) => isLinked([...X, ...level(ms as any) as Match[]]));

/** The labels of the matches that reach one of `named` by path conditions, through others of them (`dependents`). */
const dependents = (ms: Match[], named: string[]): string[] => {
    const xs: string[] = [];
    for (let i = 0; i < ms.length; i++)
        xs.push(...ms.filter(m => !xs.includes(m.unknown.name) && m.conditions.some(c =>
            c.type === "path" && (named.includes(c.labelRight) || xs.includes(c.labelRight)))).map(m => m.unknown.name));
    return xs;
};

/** What a negative condition must be joined to (`bridge`). */
export const bridge = (X: Match[], ms: Match[], ns: Match[]): Match[] => {
    const U = [...X, ...level(ms as any) as Match[]];
    const own = U.map(u => u.unknown.name);
    const named = freeLabels({ type: "existential", exists: false, matches: ns as any }).filter(x => own.includes(x));
    const deps = dependents(U, named);
    return [...U.filter(u => named.includes(u.unknown.name) || !deps.includes(u.unknown.name)), ...level(ns as any) as Match[]];
};

/**
 * Each negative condition is joined to what it does not depend on (`isBridged`),
 * read on the specification in canonical order, where each path condition is
 * on its later end: read as written, which units depend on what a condition
 * names turns on where its path conditions are written.
 */
export const isBridged = (s: Specification): boolean =>
    levels(inCanonOrder(structuredClone(s))).every(([X, ms]) => negativesOf(ms as any).every(ns => isLinked(bridge(X, ms, ns as Match[]))));

/** No two givens share a name (`Specification.givensNamedOnce`): `canonFeeds_writing` asks it. */
export const givensNamedOnce = (s: Specification): boolean =>
    new Set(s.given.map(g => g.label.name)).size === s.given.length;
