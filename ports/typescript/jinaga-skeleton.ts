// jinaga.js's two skeleton behaviours that the spec departs from
// (JinagaSpec/Skeleton.lean), for the fact read runner's mutants and the
// conformance probe's skeleton check. Not part of the port: a replicator uses
// ./skeleton.ts.
//
// - jinaga/jinaga.js#477: `permutationsOf` tries every assignment of the
//   target's inputs to the rule's inputs of the same type, where the spec
//   tries the one equal skeletons fix (`assignmentOf`).
// - jinaga/jinaga.js#478: `addPathCondition` adds nothing for a path condition
//   with no roles on an unknown it already knows, where the spec adds an
//   identity edge (`role: null`).
// The Lean mutants are `permutationsOf` and `Skeleton.withoutIdentities`
// (ContentMutants.lean).

import type { NotExistsSkeleton, Skeleton, SkeletonEdge } from "./skeleton.ts";

const typeOf = (s: Skeleton, i: number): string | undefined => s.facts.find(f => f.index === i)?.type;

/**
 * jinaga.js's `permutationsOf`: every way to assign each input of the rule's
 * skeleton a distinct input of the target's whose fact has the same type, each
 * as the rule input's given position and the fact `start` binds to the target
 * input's given position.
 */
export function permutationsOf<F>(start: F[], rule: Skeleton, target: Skeleton): [number, F][][] {
    const go = (rs: Skeleton["inputs"], ts: Skeleton["inputs"]): [number, F][][] => {
        if (rs.length === 0) return [[]];
        const [r, ...rest] = rs;
        return ts.flatMap((t, j) => {
            if (t.inputIndex >= start.length || typeOf(target, t.factIndex) !== typeOf(rule, r.factIndex)) return [];
            return go(rest, [...ts.slice(0, j), ...ts.slice(j + 1)]).map(a => [[r.inputIndex, start[t.inputIndex]] as [number, F], ...a]);
        });
    };
    return go(rule.inputs, target.inputs);
}

const allEdges = (c: NotExistsSkeleton): SkeletonEdge[] => [...c.edges, ...c.notExists.flatMap(allEdges)];

/** jinaga.js's skeleton, from the spec's: no identity edges, and every edge numbered as if they had never been added. */
export function withoutIdentities(s: Skeleton): Skeleton {
    const ids = [...s.edges, ...s.notExists.flatMap(allEdges)].filter(e => e.role === null).map(e => e.index);
    const f = (es: SkeletonEdge[]) => es.filter(e => e.role !== null)
        .map(e => ({ ...e, index: e.index - ids.filter(i => i < e.index).length }));
    const mapEdges = (c: NotExistsSkeleton): NotExistsSkeleton => ({ edges: f(c.edges), notExists: c.notExists.map(mapEdges) });
    return { ...s, edges: f(s.edges), notExists: s.notExists.map(mapEdges) };
}
