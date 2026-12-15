// Purge conditions in feeds (jinaga-spec#20, jinaga-spec#165 T19): a port of
// JinagaSpec/Purge.lean, line for line.
//
// A root's purge condition guards the root's other conditions: the cut walks
// each match's purge conditions first (`purgeOrdered`), renamed apart
// (`purgeForm`), and holds their states for the match's other conditions
// (`guardTrips`, ./feed-builder.ts). The purge condition's own excluding feed
// is never guarded, so its trigger is always sent.

import type { Condition, Label, Match, Specification } from "./well-formed.ts";
import { allMatches, deepMatches, grantCtx, negatives, purgeTag, walkFeedsBy } from "./feed-builder.ts";
import type { GrantCtx } from "./feed-builder.ts";
import { evalMatches } from "./content-proof.ts";
import type { Env, Graph } from "./content-proof.ts";
import { withDistinctLabels } from "./distinct-labels.ts";
import { ancestorsOf, same } from "./withhold.ts";
import { relabelMatches } from "./writings.ts";
import { deliverAll, permitted } from "./grant.ts";
import { descendants } from "./well-formed.ts";
import { lastBy } from "./chain.ts";

/** A purge condition: a specification whose given is the root (`PurgeCondition`). */
export type PurgeCondition = Specification;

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

/** The condition, on the match whose unknown is `u`, is a purge condition (`Condition.isPurgeOn`). */
const isPurgeOn = (pcs: PurgeCondition[], u: Label, c: Condition): boolean =>
    c.type === "existential" && !c.exists && pcs.some(pc => isInstance(pc, u, c.matches));

/** The labels of the purge conditions written on `s`, at every depth (`Specification.purgeTags`). */
export const purgeTags = (pcs: PurgeCondition[], s: Specification): string[] =>
    allMatches(s)
        .flatMap(x => negatives(x).filter(ns => isPurgeOn(pcs, x.unknown, { type: "existential", exists: false, matches: ns })).map(purgeTag));

/** Cut G with each purge condition guarding its root's other conditions (`Specification.purgeCtx`). */
export const purgeCtx = (pcs: PurgeCondition[], s: Specification): GrantCtx => ({ ...grantCtx(s), purges: purgeTags(pcs, s) });

/** Each match's purge conditions written first (`Specification.purgeOrdered`). */
export const purgeOrdered = (pcs: PurgeCondition[], s: Specification): Specification =>
    lastBy((u, c) => !isPurgeOn(pcs, u, c), s);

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
export const purge = (g: Graph, pcs: PurgeCondition[], r: number): Graph => {
    const keeps = purgeKeeps(g, pcs, r);
    return g.filter(f => keeps(f.id));
};

/** The purge of `r` spares what the form `t` permits (`purgeSpares`). */
export const purgeSpares = (t: Specification, pg: string[], pcs: PurgeCondition[], g: Graph, env: Env, r: number): boolean =>
    [...permitted(t, g, env, pg)].every(purgeKeeps(g, pcs, r));

// Purge on save, and guarded reads (jinaga-spec#165 T19b).

/** One given with no conditions, and no existential condition (`PurgeCondition.isShaped`). Lean's
 * `Specification` has no given conditions; jinaga.js's JSON can carry them, so the port refuses them too. */
export const isShaped = (pc: PurgeCondition): boolean =>
    pc.given.length === 1 && (pc.given[0].conditions ?? []).length === 0 &&
    pc.matches.every(m => m.conditions.every(c => c.type === "path"));

/** Some match of `ms` walks up to `x` (`namesUp`). */
export const namesUp = (ms: Match[], x: string): boolean =>
    ms.some(m => m.conditions.some(c => c.type === "path" && c.labelRight === x && c.rolesLeft.length > 0 && c.rolesRight.length === 0));

/** Each match but the last is walked up to from a match after it (`toppedFrom`). */
export const toppedFrom = (ms: Match[]): boolean =>
    ms.length <= 1 || (namesUp(ms.slice(1), ms[0].unknown.name) && toppedFrom(ms.slice(1)));

/** Every result lies below one of its facts (`PurgeCondition.isTopped`). */
export const isTopped = (pc: PurgeCondition): boolean =>
    pc.matches.length > 0 && pc.given.every(l => namesUp(pc.matches, l.label.name)) && toppedFrom(pc.matches);

/** `t` is the type of a purge condition's given (`isRootType`). */
export const isRootType = (pcs: PurgeCondition[], t: string): boolean => pcs.some(pc => pc.given.some(l => l.label.type === t));

/** The roles of a path condition naming a type it passes through (`PathCondition.innerRoles`). */
export const innerRoles = (p: { rolesLeft: any[], rolesRight: any[] }): any[] => [
    ...(p.rolesRight.length === 0 ? p.rolesLeft.slice(0, -1) : p.rolesLeft),
    ...(p.rolesLeft.length === 0 ? p.rolesRight.slice(0, -1) : p.rolesRight)];

/** The path conditions of a condition, at any depth (`Condition.paths`). */
export const conditionPaths = (c: Condition): any[] => c.type === "path" ? [c]
    : deepMatches(c.matches).flatMap(x => x.conditions.filter((d: any) => d.type === "path"));

/** Some path condition of `c` passes through a root's type (`Condition.passesRoot`). */
export const passesRoot = (pcs: PurgeCondition[], c: Condition): boolean =>
    conditionPaths(c).some(p => innerRoles(p).some(r => isRootType(pcs, r.predecessorType)));

/** No match of a purge condition is of a root's type (`isUnchained`). */
export const isUnchained = (pcs: PurgeCondition[]): boolean =>
    pcs.every(pc => pc.matches.every(m => !isRootType(pcs, m.unknown.type)));

/** The match carries each purge condition on its type (`Match.carriesPurge`). */
const carriesPurge = (pcs: PurgeCondition[], m: Match): boolean =>
    pcs.every(pc => !pc.given.some(l => l.label.type === m.unknown.type) || negatives(m).some(ns => isInstance(pc, m.unknown, ns)));

/** Guarded with nothing of a root's type below it (`Match.isGuardedFlat`). */
const isGuardedFlat = (pcs: PurgeCondition[], m: Match): boolean =>
    carriesPurge(pcs, m) && m.conditions.every(c => isPurgeOn(pcs, m.unknown, c) ||
        (!(c.type === "existential" ? deepMatches(c.matches) : []).some(x => isRootType(pcs, x.unknown.type)) &&
            !passesRoot(pcs, c)));

/** Some match of `ms`, at any depth, is of a root's type (`holdsRoot`). */
const holdsRoot = (pcs: PurgeCondition[], ms: Match[]): boolean => deepMatches(ms).some(x => isRootType(pcs, x.unknown.type));

/** `unitMatchesOk`. */
const unitMatchesOk = (pcs: PurgeCondition[], ms: Match[]): boolean =>
    ms.every(m => isRootType(pcs, m.unknown.type) ? isGuardedFlat(pcs, m) : unitConditionsOk(pcs, m.unknown, m.conditions));

/** `unitConditionsOk`. */
const unitConditionsOk = (pcs: PurgeCondition[], u: Label, cs: Condition[]): boolean =>
    cs.every(c => isPurgeOn(pcs, u, c) || c.type === "path" ||
        (c.exists ? unitMatchesOk(pcs, c.matches) : holdsRoot(pcs, c.matches) && unitMatchesOk(pcs, c.matches)));

/** The match is guarded under `pcs` (`Match.isGuardedBy`). */
export const isGuardedBy = (pcs: PurgeCondition[], m: Match): boolean =>
    carriesPurge(pcs, m) && m.conditions.every(c => isPurgeOn(pcs, m.unknown, c) || !passesRoot(pcs, c)) &&
    (m.conditions.every(c => isPurgeOn(pcs, m.unknown, c) ||
        !(c.type === "existential" ? deepMatches(c.matches) : []).some(x => isRootType(pcs, x.unknown.type))) ||
        unitConditionsOk(pcs, m.unknown, m.conditions));

/** A guarded read (`Specification.isGuardedRead`). */
export const isGuardedRead = (pcs: PurgeCondition[], s: Specification): boolean =>
    s.given.every(l => !isRootType(pcs, l.label.type)) && descendants(s).every(d => d.matches.every(m => isGuardedBy(pcs, m)));

/** The facts of `g` with a trigger (`Graph.roots`). */
export const roots = (g: Graph, pcs: PurgeCondition[]): number[] => g.map(f => f.id).filter(r => triggers(g, pcs, r).length > 0);

/** The purge of every root, each decided on `g` (`Graph.purgeRoots`). */
export const purgeRoots = (g: Graph, pcs: PurgeCondition[]): Graph => {
    const keeps = roots(g, pcs).map(r => purgeKeeps(g, pcs, r));
    return g.filter(f => keeps.every(k => k(f.id)));
};

/** Purge on save: the batch's new facts added, then the purge of every root (`savePurged`). */
export const savePurged = (pcs: PurgeCondition[], g: Graph, B: Graph): Graph => {
    const held = new Set(g.map(f => f.id));
    const fresh: Graph = [];
    for (const f of B) if (!held.has(f.id) && !fresh.some(x => same(x, f))) fresh.push(f);
    return purgeRoots([...g, ...fresh], pcs);
};

/** The feeds deliver every trigger of each root they deliver (`deliversTriggers`). */
export const deliversTriggers = (pcs: PurgeCondition[], fs: Specification[], g: Graph, env: Env): boolean => {
    const d = new Set(deliverAll(fs, g, env));
    return [...d].every(r => triggers(g, pcs, r).every(t => d.has(t)));
};

/** No root's purge removes the trigger of a root it keeps, or an ancestor of one (`Graph.sparesTriggers`). */
export const sparesTriggers = (g: Graph, pcs: PurgeCondition[]): boolean => {
    const rs = roots(g, pcs);
    const keeps = rs.map(r => purgeKeeps(g, pcs, r));
    return rs.every(r => keeps.every(k => !k(r) || [...ancestorsOf(g, triggers(g, pcs, r))].every(id => k(id))));
};
