// Purge conditions in feeds (jinaga-spec#20, jinaga-spec#165 T19): a port of
// JinagaSpec/Purge.lean, line for line.
//
// A root's purge condition guards the root's other conditions: the cut walks
// each match's purge conditions first (`purgeOrdered`), renamed apart
// (`purgeForm`), and holds their states for the match's other conditions
// (`guardTrips`, ./feed-builder.ts). The purge condition's own excluding feed
// is never guarded, so its trigger is always sent.

import type { Condition, Label, Match, Projection, Specification } from "./well-formed.ts";
import { deepMatches, grantCtx, negatives, projectionPaths, purgeTag, walkFeedsBy } from "./feed-builder.ts";
import type { GrantCtx } from "./feed-builder.ts";
import { evalMatches } from "./content-proof.ts";
import type { Env, Graph } from "./content-proof.ts";
import { withDistinctLabels } from "./distinct-labels.ts";
import { ancestorsOf } from "./withhold.ts";
import { relabelMatches } from "./writings.ts";
import { permitted } from "./grant.ts";

/** A purge condition: a specification whose given is the root (`PurgeCondition`). */
export type PurgeCondition = Specification;

/** One given and no existential condition (`isPurgeCondition`). */
export const isPurgeCondition = (pc: PurgeCondition): boolean =>
    pc.given.length === 1 && pc.matches.every(m => m.conditions.every(c => c.type === "path"));

/** Structural equality (`Match.beqList`). */
const same = (a: unknown, b: unknown): boolean => {
    if (a === b) return true;
    if (typeof a !== "object" || typeof b !== "object" || a === null || b === null) return false;
    if (Array.isArray(a) !== Array.isArray(b)) return false;
    const ka = Object.keys(a), kb = Object.keys(b);
    return ka.length === kb.length && ka.every(k => same((a as any)[k], (b as any)[k]));
};

/** The negative condition `ns`, written on the match whose unknown is `u`, is `pc` (`PurgeCondition.isInstance`). */
export const isInstance = (pc: PurgeCondition, u: Label, ns: Match[]): boolean => {
    if (pc.given.length !== 1) return false;
    const g = pc.given[0].label;
    const σ = (x: string): string => {
        if (x === g.name) return u.name;
        const i = pc.matches.slice(0, ns.length).findIndex(m => m.unknown.name === x);
        return i < 0 ? x : ns[i].unknown.name;
    };
    return g.type === u.type && ns.length === pc.matches.length && same(relabelMatches(σ, pc.matches), ns);
};

/** The purge conditions written on a match (`Match.purgeNegatives`). */
export const purgeNegatives = (pcs: PurgeCondition[], x: Match): Match[][] =>
    negatives(x).filter(ns => pcs.some(pc => isInstance(pc, x.unknown, ns)));

/** Every purge condition on the match's type is written on it (`Match.isGuarded`). */
export const isGuarded = (pcs: PurgeCondition[], x: Match): boolean =>
    pcs.filter(pc => pc.given.some(l => l.label.type === x.unknown.type))
        .every(pc => negatives(x).some(ns => isInstance(pc, x.unknown, ns)));

/** The labels of the purge conditions written on `s`, at every depth (`Specification.purgeTags`). */
export const purgeTags = (pcs: PurgeCondition[], s: Specification): string[] =>
    deepMatches([...s.matches, ...projectionPaths(s.projection).flat()])
        .flatMap(x => purgeNegatives(pcs, x).map(purgeTag));

/** Cut G with each purge condition guarding its root's other conditions (`Specification.purgeCtx`). */
export const purgeCtx = (pcs: PurgeCondition[], s: Specification): GrantCtx => ({ ...grantCtx(s), purges: purgeTags(pcs, s) });

/** The condition, on the match whose unknown is `u`, is a purge condition (`Condition.isPurgeOn`). */
const isPurgeOn = (pcs: PurgeCondition[], u: Label, c: Condition): boolean =>
    c.type === "existential" && !c.exists && pcs.some(pc => isInstance(pc, u, c.matches));

/** Each match with its purge conditions first, at every depth (`purgeFirstMatches`). */
const purgeFirstMatches = (pcs: PurgeCondition[], ms: Match[]): Match[] => ms.map(({ unknown, conditions }) => {
    const cs = purgeFirstConditions(pcs, conditions);
    return { unknown, conditions: [...cs.filter(c => isPurgeOn(pcs, unknown, c)), ...cs.filter(c => !isPurgeOn(pcs, unknown, c))] };
});

const purgeFirstConditions = (pcs: PurgeCondition[], cs: Condition[]): Condition[] =>
    cs.map(c => c.type === "path" ? c : { ...c, matches: purgeFirstMatches(pcs, c.matches) });

const purgeFirstProjection = (pcs: PurgeCondition[], p: Projection): Projection =>
    p.type !== "composite" ? p : {
        type: "composite", components: p.components.map(c => c.type !== "specification" ? c :
            { ...c, matches: purgeFirstMatches(pcs, c.matches), projection: purgeFirstProjection(pcs, c.projection) })
    };

/** Each match's purge conditions written first (`Specification.purgeOrdered`). */
export const purgeOrdered = (pcs: PurgeCondition[], s: Specification): Specification =>
    ({ ...s, matches: purgeFirstMatches(pcs, s.matches), projection: purgeFirstProjection(pcs, s.projection) });

/** Each match's purge conditions first, renamed apart (`Specification.purgeForm`). */
export const purgeForm = (pcs: PurgeCondition[], s: Specification): Specification => withDistinctLabels(purgeOrdered(pcs, s));

/** Cut G under the purge conditions (`Specification.feedsUnder`). */
export const feedsUnder = (pcs: PurgeCondition[], s: Specification): Specification[] => {
    const t = purgeForm(pcs, s);
    return [...walkFeedsBy({ grant: purgeCtx(pcs, t) }, t)];
};

/** Every fact a purge condition on `r`'s type binds, its given bound to `r` (`Graph.triggers`). */
export const triggers = (g: Graph, pcs: PurgeCondition[], r: number): number[] => {
    const f = g.find(x => x.id === r);
    if (f === undefined) return [];
    return pcs.flatMap(pc => {
        if (pc.given.length !== 1 || pc.given[0].label.type !== f.type) return [];
        const env: Env = new Map([[pc.given[0].label.name, r]]);
        return evalMatches(g, env, pc.matches).flatMap(e => pc.matches.flatMap(m => e.has(m.unknown.name) ? [e.get(m.unknown.name)!] : []));
    });
};

/** The purge of `r` keeps `id`: not a strict descendant, or a trigger or an ancestor of one (`Graph.purgeKeeps`). */
export const purgeKeeps = (g: Graph, pcs: PurgeCondition[], r: number) => {
    const kept = ancestorsOf(g, triggers(g, pcs, r));
    return (id: number): boolean => id === r || !ancestorsOf(g, [id]).has(r) || kept.has(id);
};

/** The graph without the strict descendants of `r`, but every trigger and its ancestors (`Graph.purge`). */
export const purge = (g: Graph, pcs: PurgeCondition[], r: number): Graph => g.filter(f => purgeKeeps(g, pcs, r)(f.id));

/** The purge of `r` spares what the form `t` permits (`purgeSpares`). */
export const purgeSpares = (t: Specification, pg: string[], pcs: PurgeCondition[], g: Graph, env: Env, r: number): boolean =>
    [...permitted(t, g, env, pg)].every(purgeKeeps(g, pcs, r));
