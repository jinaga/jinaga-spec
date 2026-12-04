// A port of JinagaSpec/Writings.lean (jinaga-spec#104): every writing of a
// specification in an order its scope allows. A rule's feeds are those of
// every writing of its share specification that connects them
// (`ruleFeeds`, ./content-store.ts), not those of the order it is written in.
//
// A writing has the matches of each level (its own, those of each
// existential condition at any depth, and those of each child specification)
// in an order that puts each match after every match of its level whose
// unknown it names, and each match's path conditions followed by its
// existential conditions in each order; it is well formed. The writings are
// enumerated from the specification's normal form, which sorts the matches of
// every level and the conditions of every match by their text, so two
// writings of a specification have the same writings. Fact, field, hash and
// time projections are dropped: a feed has no projection.

import { descendants, freeIn, isWellFormed } from "./well-formed.ts";
import type { Component, Condition, Match, Projection, Role, Specification } from "./well-formed.ts";

/* ---------------- Orders ---------------- */

/** Each item of `xs`, with the others in order (`picks`). */
export const picks = <T>(xs: T[]): [T, T[]][] =>
    xs.length === 0 ? [] :
        [[xs[0], xs.slice(1)], ...picks(xs.slice(1)).map(([y, ys]) => [y, [xs[0], ...ys]] as [T, T[]])];

/** Every order of `xs` that puts each item after every item it `needs`, for `n` at least the length of `xs` (`ordersOf`). */
export function ordersOf<T>(needs: (x: T, y: T) => boolean, n: number, xs: T[]): T[][] {
    if (xs.length === 0) return [[]];
    if (n === 0) return [];
    return picks(xs).flatMap(([x, rest]) =>
        rest.some(y => needs(x, y)) ? [] : ordersOf(needs, n - 1, rest).map(o => [x, ...o]));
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

/* ---------------- Projections ---------------- */

/** The projection with its fact, field, hash and time components dropped, at every depth (`Projection.erase`). */
export const eraseProjection = (p: Projection): Projection =>
    p.type !== "composite" ? { type: "composite", components: [] } :
        { type: "composite", components: p.components.flatMap(c => c.type !== "specification" ? [] :
            [{ ...c, projection: eraseProjection(c.projection) } as Component]) };

/* ---------------- The normal form ---------------- */

// The text of a match or condition (`describeMatch`, `describeCondition`,
// JinagaSpec/Describe.lean), which the normal form sorts by.
const indentOf = (depth: number) => "    ".repeat(depth);
const describeRoles = (roles: Role[]) => roles.map(r => `->${r.name}: ${r.predecessorType}`).join("");
const describeMatch = (depth: number, m: Match): string =>
    `${indentOf(depth)}${m.unknown.name}: ${m.unknown.type} [\n` +
    m.conditions.map(c => describeCondition(m.unknown.name, depth + 1, c)).join("") + `${indentOf(depth)}]\n`;
const describeCondition = (unknown: string, depth: number, c: Condition): string =>
    c.type === "path"
        ? `${indentOf(depth)}${unknown}${describeRoles(c.rolesLeft)} = ${c.labelRight}${describeRoles(c.rolesRight)}\n`
        : `${indentOf(depth)}${c.exists ? "" : "!"}E {\n` + c.matches.map(m => describeMatch(depth + 1, m)).join("") +
            `${indentOf(depth)}}\n`;

// Code-point order, as Lean's `String ≤`; a stable sort, as `List.mergeSort`.
const byText = <T>(text: (x: T) => string) => (a: T, b: T) => {
    const x = text(a), y = text(b);
    return x < y ? -1 : x > y ? 1 : 0;
};
const sortMatches = (ms: Match[]): Match[] => [...ms].sort(byText(m => describeMatch(0, m)));
const sortConditions = (cs: Condition[]): Condition[] => [...cs].sort(byText(c => describeCondition("", 0, c)));

/** Each match with its conditions in normal form, sorted (`normalizeEach`). */
const normalizeEach = (ms: Match[]): Match[] =>
    ms.map(m => ({ unknown: m.unknown, conditions: sortConditions(normalizeConditions(m.conditions)) }));
const normalizeConditions = (cs: Condition[]): Condition[] =>
    cs.map(c => c.type === "path" ? c : { ...c, matches: sortMatches(normalizeEach(c.matches)) });
const normalizeProjection = (p: Projection): Projection =>
    p.type !== "composite" ? p : { type: "composite", components: p.components.map(c => c.type !== "specification" ? c :
        { ...c, matches: sortMatches(normalizeEach(c.matches)), projection: normalizeProjection(c.projection) } as Component) };

/** The specification with every level's matches and every match's conditions sorted by their text (`Specification.normalize`). */
export const normalize = (s: Specification): Specification =>
    ({ ...s, matches: sortMatches(normalizeEach(s.matches)), projection: normalizeProjection(s.projection) });

/* ---------------- Writings ---------------- */

/** Every writing of the level `ms`: its matches in each order its scope allows, each match written each way (`levelWritings`). */
export const levelWritings = (ms: Match[]): Match[][] =>
    ordersOf<[Match, Match[]]>((x, y) => needs(x[0], y[0]), ms.length, matchWritings(ms))
        .flatMap(o => choices(o.map(x => x[1])));

/** Each match, with every writing of it (`matchWritings`). */
const matchWritings = (ms: Match[]): [Match, Match[]][] =>
    ms.map(m => [m, conditionWritings(m.conditions).map(cs => ({ unknown: m.unknown, conditions: cs }))]);

/** Every writing of a match's conditions: its path conditions, then its existential conditions in each order, each written each way (`conditionWritings`). */
const conditionWritings = (cs: Condition[]): Condition[][] => {
    const ws = existentialWritings(cs);
    return ordersOf<Condition[]>(() => false, ws.length, ws)
        .flatMap(o => choices(o).map(es => [...cs.filter(c => c.type === "path"), ...es]));
};

/** Each existential condition, with every writing of it (`existentialWritings`). */
const existentialWritings = (cs: Condition[]): Condition[][] =>
    cs.flatMap(c => c.type === "path" ? [] : [levelWritings(c.matches).map(ms => ({ ...c, matches: ms }) as Condition)]);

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
    const n = normalize({ ...s, projection: eraseProjection(s.projection) });
    return levelWritings(n.matches).flatMap(ms => projectionWritings(n.projection).map(p => ({ ...n, matches: ms, projection: p })))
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
