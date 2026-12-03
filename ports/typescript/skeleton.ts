// A feed's skeleton, ported line for line from JinagaSpec/Skeleton.lean: the
// facts it walks, typed and numbered from 1 in the order the walk adds them,
// which of them are givens (inputs), and the edges between them, numbered from
// 1 across the whole skeleton; a negative existential condition's edges go to
// a not-exists condition. This is jinaga.js's `skeletonOfSpecification`
// (src/specification/skeleton.ts), compared as its `skeletonsEqual` compares
// (src/distribution/distribution-engine.ts).
//
// Where it differs from jinaga.js, on purpose (JinagaSpec/Skeleton.lean):
// - equal skeletons fix which given of the target feed each given of the rule
//   feed stands for, the input at the same fact index (`assignmentOf`), where
//   jinaga.js's `permutationsOf` tries every assignment of inputs of the same
//   type (jinaga/jinaga.js#477, vector swapped-givens), and refused if one rule
//   given would take two facts (vector given-named-twice);
// - a path condition with no roles on an unknown the walk already knows
//   (`e = d`) adds an identity edge, with no role (`role: null`), where
//   jinaga.js adds nothing (jinaga/jinaga.js#478, vector dropped-identity);
// - a path condition whose right-hand label has no fact names fact 0 instead
//   of throwing, and the two sides' types are not checked; a bound proof can
//   reach either, and is refused with 403, since no rule feed jinaga.js builds
//   has such a skeleton (vectors label-before-walk, type-mismatch).
// Outputs are not recorded, since equality does not read them.

import type { Condition, Label, Match, PathCondition, Specification } from "./well-formed.ts";

export interface SkeletonFact { index: number; type: string }
export interface SkeletonInput { factIndex: number; inputIndex: number }
/** An edge; one with no role (`null`) is an identity, `x = d` on an unknown the walk already knows. */
export interface SkeletonEdge { index: number; predecessor: number; successor: number; role: string | null }
export interface NotExistsSkeleton { edges: SkeletonEdge[]; notExists: NotExistsSkeleton[] }
export interface Skeleton {
    facts: SkeletonFact[];
    inputs: SkeletonInput[];
    edges: SkeletonEdge[];
    notExists: NotExistsSkeleton[];
}

/**
 * The walk's state: the facts and inputs so far; how many edges there are, at
 * every depth; the fact each label names, latest first; and the edges and
 * not-exists conditions of the level being walked. Never mutated.
 */
interface Walk {
    facts: SkeletonFact[];
    inputs: SkeletonInput[];
    edgeCount: number;
    known: [string, number][];
    edges: SkeletonEdge[];
    notExists: NotExistsSkeleton[];
}

const emptyWalk: Walk = { facts: [], inputs: [], edgeCount: 0, known: [], edges: [], notExists: [] };

const lookup = (known: [string, number][], name: string): number | undefined => known.find(([n]) => n === name)?.[1];

/** Add a fact of type `type`. */
function fact(w: Walk, type: string): [Walk, number] {
    const i = w.facts.length + 1;
    return [{ ...w, facts: [...w.facts, { index: i, type }] }, i];
}

/** Add an edge to the level being walked. */
const edge = (w: Walk, predecessor: number, successor: number, role: string | null): Walk =>
    ({ ...w, edgeCount: w.edgeCount + 1, edges: [...w.edges, { index: w.edgeCount + 1, predecessor, successor, role }] });

/**
 * One role of a path condition, from the fact `i`: to the fact `target`, if
 * there is one, or else to a new fact of type `type`. Walking up, that fact is
 * the predecessor; walking down, the successor.
 */
function step(w: Walk, i: number, role: string | null, type: string, up: boolean, target: number | undefined): [Walk, number] {
    let j: number;
    if (target !== undefined) j = target;
    else [w, j] = fact(w, type);
    return [up ? edge(w, j, i, role) : edge(w, i, j, role), j];
}

/**
 * The path condition `unknown->rolesLeft = labelRight->rolesRight`, as jinaga.js's `addPathCondition` walks it.
 * A condition with no roles on an unknown the walk knows adds an identity edge, where jinaga.js adds
 * nothing (jinaga/jinaga.js#478).
 */
function path(w: Walk, given: Label[], unknown: Label, pc: PathCondition): Walk {
    const n = given.findIndex(l => l.name === pc.labelRight);
    if (n !== -1 && lookup(w.known, pc.labelRight) === undefined) {
        let i: number;
        [w, i] = fact(w, given[n].type);
        w = { ...w, inputs: [...w.inputs, { factIndex: i, inputIndex: n }], known: [[given[n].name, i], ...w.known] };
    }
    const target = lookup(w.known, unknown.name);
    const last = Math.max(pc.rolesLeft.length + pc.rolesRight.length - 1, 0);
    let i = lookup(w.known, pc.labelRight) ?? 0;
    pc.rolesRight.forEach((r, k) => {
        [w, i] = step(w, i, r.name, r.predecessorType, true, k === last ? target : undefined);
    });
    const down = pc.rolesLeft.map((r, k) => [r, k === 0 ? unknown.type : pc.rolesLeft[k - 1].predecessorType] as const).reverse();
    down.forEach(([r, t], k) => {
        [w, i] = step(w, i, r.name, t, false, pc.rolesRight.length + k === last ? target : undefined);
    });
    if (target === undefined) return { ...w, known: [[unknown.name, i], ...w.known] };
    return pc.rolesLeft.length === 0 && pc.rolesRight.length === 0 ? edge(w, i, target, null) : w;
}

/** The matches, in order, as jinaga.js's `addEdges` walks them. */
const walkMatches = (given: Label[], w: Walk, ms: Match[]): Walk =>
    ms.reduce((w, m) => walkConditions(given, m.unknown, w, m.conditions), w);

/** A match's conditions. An existential condition's labels are not known after it. */
function walkConditions(given: Label[], u: Label, w: Walk, cs: Condition[]): Walk {
    for (const c of cs) {
        if (c.type === "path") w = path(w, given, u, c);
        else if (c.exists) w = { ...walkMatches(given, w, c.matches), known: w.known };
        else {
            const inner = walkMatches(given, { ...w, edges: [], notExists: [] }, c.matches);
            const condition: NotExistsSkeleton = { edges: inner.edges, notExists: inner.notExists };
            w = { ...inner, known: w.known, edges: w.edges, notExists: [...w.notExists, condition] };
        }
    }
    return w;
}

/** The walk of a specification's matches from its givens (`Specification.walk`). */
const walkOf = (s: Specification): Walk => walkMatches(s.given.map(g => g.label), emptyWalk, s.matches);

/** jinaga.js's `skeletonOfSpecification` (`skeletonOf`). */
export function skeletonOf(s: Specification): Skeleton {
    const w = walkOf(s);
    return { facts: w.facts, inputs: w.inputs, edges: w.edges, notExists: w.notExists };
}

/**
 * The label's fact is an input of the specification's skeleton: a given, or an
 * alias of one by its first path condition, which names the given's own fact;
 * a later `x = d` adds no fact, only an identity edge. A label with no fact counts
 * as one too (`Specification.isInput`).
 */
export function isInput(s: Specification, l: string): boolean {
    const w = walkOf(s);
    const i = lookup(w.known, l);
    return i === undefined || w.inputs.some(x => x.factIndex === i);
}

/** jinaga.js's `compareSets`: the same length, and every item of `a` equal to some item of `b`. */
export const compareSets = <T>(eq: (a: T, b: T) => boolean, a: T[], b: T[]): boolean =>
    a.length === b.length && a.every(x => b.some(y => eq(x, y)));

const factsEqual = (a: SkeletonFact, b: SkeletonFact) => a.index === b.index && a.type === b.type;
const edgesEqual = (a: SkeletonEdge, b: SkeletonEdge) =>
    a.index === b.index && a.predecessor === b.predecessor && a.successor === b.successor && a.role === b.role;

/** jinaga.js's `skeletonsEqual`: the facts, the edges, and the top-level not-exists conditions' edges, each equal as sets. */
export const skeletonsEqual = (rule: Skeleton, target: Skeleton): boolean =>
    compareSets(factsEqual, rule.facts, target.facts) && compareSets(edgesEqual, rule.edges, target.edges) &&
    compareSets((c: NotExistsSkeleton, d: NotExistsSkeleton) => compareSets(edgesEqual, c.edges, d.edges),
        rule.notExists, target.notExists);

/**
 * The assignment of the target's given facts to the rule's givens that skeleton
 * equality fixes: each input of the rule's skeleton, as its given position,
 * with the fact `start` binds to the given position of the target's input at
 * the same fact index; undefined if the target has no input there, or if one
 * rule given would take two facts (`assignmentOf`). jinaga.js's `permutationsOf` tries every assignment of
 * inputs of the same type (jinaga/jinaga.js#477).
 */
export function assignmentOf<F>(start: F[], rule: Skeleton, target: Skeleton): [number, F][] | undefined {
    const a: [number, F][] = [];
    for (const r of rule.inputs) {
        const t = target.inputs.find(t => t.factIndex === r.factIndex);
        if (t === undefined || t.inputIndex >= start.length) return undefined;
        a.push([r.inputIndex, start[t.inputIndex]]);
    }
    return a.every(([i, x]) => a.find(([j]) => j === i)![1] === x) ? a : undefined;
}
