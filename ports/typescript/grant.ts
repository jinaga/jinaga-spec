// Grants, what a read permits, and cut G (JinagaSpec/Grant.lean,
// JinagaSpec/GrantFeeds.lean, jinaga-spec#165 T18), line for line.
//
// A grant of a match `m` is another match of its level that joins a given
// (a gate, a match bound to a given by a bare path, counting as its given)
// that `m` and the matches it needs do not reach, and that does not need
// `m`. Of two matches that each join a given the other does not, the one
// written first is the grant (`grants`, ./feed-builder.ts). A grant travels
// with what it grants: cut G takes each excluding feed of `m` at `m` naming
// its grants written before it, so the feed holds them in the walk's own
// states, and a read permits what a witness of one of `m`'s negative
// conditions binds only together with what `m` permits with it (its grants
// wherever written, what it needs, and theirs, transitively).

import type { Match, Specification } from "./well-formed.ts";
import { beforeIn, children, flatten, grantCtx, grants, isPurgeLevel, level, needed, negatives, negativesOf, paths, reach, walkFeedsBy } from "./feed-builder.ts";
import type { GrantCtx } from "./feed-builder.ts";
import { evalMatches } from "./content-proof.ts";
import type { Env, Graph } from "./content-proof.ts";
import { ancestorsOf, backedBy, contextOK, contextsIn, feedOK, passes, witnessClosed, witnessClosedAt, withholdForm, withholdsOn } from "./withhold.ts";
import type { Context } from "./withhold.ts";

/* ---------------- What a read permits ---------------- */

/** A context of what a read permits: its prefix, its witness level, and its guards (`PContext`). */
type PContext = { prefix: Match[]; witness: Match[]; guards: Match[][] };

/**
 * What the host `m` permits with it in its level `L`: what it needs, its grants
 * wherever they are written, and, transitively, what each of those needs and
 * its grants (`GrantCtx.hostNeeds`). It reads no cut.
 */
const hostNeeds = (k: GrantCtx, L: Match[], m: Match): Match[] => {
    let ns: string[] = [];
    for (let i = 0; i < L.length; i++)
        ns = [...ns, ...L.filter(x => x.unknown.name === m.unknown.name || ns.includes(x.unknown.name))
            .flatMap(x => [...needed(x, beforeIn(L, x)), ...grants(k, L, x)]).map(x => x.unknown.name)];
    return L.filter(x => x.unknown.name !== m.unknown.name && ns.includes(x.unknown.name));
};

/**
 * The purge conditions guarding the condition `ns` of the unit `m`: those
 * written on the match `ns` is written on, unless `ns` is one itself
 * (`GrantCtx.purgeGuards`, jinaga-spec#165 T19).
 */
const purgeGuards = (k: GrantCtx, m: Match, ns: Match[]): Match[][] => {
    const pg = k.purges ?? [];
    if (isPurgeLevel(pg, ns)) return [];
    const key = JSON.stringify(ns);
    return flatten([m]).filter(x => negatives(x).some(n => JSON.stringify(n) === key))
        .flatMap(x => negatives(x).filter(n => isPurgeLevel(pg, n)));
};

/** The witness contexts of the level after `before`, each host with what it permits with it, its plain ones with `plain` (`grantContextsIn`). */
function grantContextsIn(plain: boolean, k: GrantCtx, before: Match[], ms: Match[]): PContext[] {
    if (ms.length === 0) return [];
    const [m, ...rest] = ms;
    const L = [...before, ...ms];
    const nd = hostNeeds(k, L, m);
    const pre = L.filter(x => x.unknown.name === m.unknown.name || nd.some(y => y.unknown.name === x.unknown.name));
    const below = [
        ...(plain ? [{ matches: [] as Match[], guards: [] as Match[][] }, ...negativesOf([m]).flatMap(ns => {
            const gs = purgeGuards(k, m, ns);
            return gs.length === 0 ? [] : [{ matches: [] as Match[], guards: gs }];
        })] : []),
        ...negativesOf([m]).flatMap(ns => [
            { matches: level(ns), guards: [] as Match[][] },
            ...negativesOf(ns).flatMap(ns2 => [{ matches: level(ns2), guards: negativesOf(ns2) }, ...contextsIn(plain, [], ns2)]
                .map(c => ({ matches: [...level(ns), ...c.matches], guards: c.guards }))),
        ].map(c => ({ matches: c.matches, guards: [...purgeGuards(k, m, ns), ...c.guards] })))];
    return [
        ...below.map(c => ({ prefix: level(pre), witness: c.matches, guards: [...negativesOf(nd), ...c.guards] })),
        ...grantContextsIn(plain, k, [...before, m], rest),
    ];
}

/** A level's row, then its witness contexts with grants (`grantLevelContexts`). */
const grantLevelContexts = (plain: boolean, k: GrantCtx, ms: Match[]): PContext[] =>
    [{ prefix: level(ms), witness: [], guards: negativesOf(ms) }, ...grantContextsIn(plain, k, [], ms)];

/** The contexts of the child specifications of `p` inside `E` (`childGrantContexts`). */
const childGrantContexts = (plain: boolean, k: GrantCtx, E: Match[], p: Specification["projection"]): PContext[] =>
    children(p).flatMap(c => [
        ...grantLevelContexts(plain, k, c.matches).map(x => ({ prefix: [...level(E), ...x.prefix], witness: x.witness,
            guards: [...negativesOf(E), ...x.guards] })),
        ...childGrantContexts(plain, k, [...E, ...c.matches], c.projection),
    ]);

/** The contexts of what `s` permits, its plain ones with `plain`, under the purge conditions `pg` names (`Specification.permittedContextsBy`). */
const permittedContextsBy = (plain: boolean, s: Specification, pg: string[] = []): PContext[] => {
    const k = { ...grantCtx(s), purges: pg };
    return [...grantLevelContexts(plain, k, s.matches), ...childGrantContexts(plain, k, s.matches, s.projection)];
};

/** Every context of what `s` permits (`Specification.permittedContexts`). */
const permittedContexts = (s: Specification, pg: string[] = []): PContext[] => permittedContextsBy(false, s, pg);

const bound = (σ: Env, ms: Match[]): number[] => ms.flatMap(m => σ.has(m.unknown.name) ? [σ.get(m.unknown.name)!] : []);

/** What the form `s` permits on `g`: every given, what each context binds where its guards pass, and their ancestors (`Specification.permitted`). */
export const permitted = (s: Specification, g: Graph, env: Env, pg: string[] = []): Set<number> =>
    ancestorsOf(g, [
        ...s.given.flatMap(l => env.has(l.label.name) ? [env.get(l.label.name)!] : []),
        ...permittedContexts(s, pg).flatMap(c => evalMatches(g, env, [...c.prefix, ...c.witness])
            .filter(σ => c.guards.every(ns => passes(g, σ, ns))).flatMap(σ => bound(σ, [...c.prefix, ...c.witness]))),
    ]);

/** The facts feeds deliver (`deliver`). */
export const deliverAll = (Fs: Specification[], g: Graph, env: Env): number[] =>
    Fs.flatMap(f => evalMatches(g, env, f.matches).flatMap(σ => bound(σ, f.matches)));

/** `WithholdsP` at one graph, environment and part (`withholdsPOn`). */
export const withholdsPOn = (t: Specification, Fs: Specification[], g: Graph, env: Env, keep: (id: number) => boolean,
    pg: string[] = []): boolean => {
    const r = permitted(t, g, env, pg);
    return deliverAll(Fs, g, env).every(x => r.has(x)) && withholdsOn(Fs, g, env, x => keep(x) || r.has(x));
};

/** The contexts of `ctxs` witness-closed among themselves after `n` rounds (`closedPart`). */
const closedPart = (reps: Context[], n: number, ctxs: Context[]): Context[] =>
    n === 0 ? ctxs : closedPart(reps, n - 1, ctxs.filter(p => witnessClosedAt(reps, ctxs, p)));

/** The check that the feeds withhold what the form `t` does not permit (`withholdPChecks`). */
export function withholdPChecks(t: Specification, feeds: Specification[], pg: string[] = []): boolean {
    const G0 = t.given.map(l => l.label.name), pcs = permittedContexts(t, pg);
    const reps = pcs.map(c => ({ matches: [...c.prefix, ...c.witness], guards: c.guards }));
    const cand = permittedContextsBy(true, t, pg).map(c => ({ matches: [...c.prefix, ...c.witness], guards: c.guards }))
        .filter(c => contextOK(G0, c));
    const ctxs = closedPart(reps, cand.length, cand);
    return reps.every(p => contextOK(G0, p)) && ctxs.every(p => contextOK(G0, p)) && witnessClosed(reps, ctxs) &&
        feeds.every(f => backedBy(reps, ctxs, f.matches) && feedOK(G0, f.matches));
}

/* ---------------- Cut G ---------------- */

/** Each grant of a match of the level `L` with a negative condition is written before it (`GrantCtx.grantsBefore`). */
const grantsBefore = (k: GrantCtx, L: Match[]): boolean =>
    L.every(m => negativesOf([m]).length === 0 || grants(k, L, m).every(p => beforeIn(L, m).some(x => x.unknown.name === p.unknown.name)));

/** The match lists of the child specifications of `p`, at every depth (`Projection.childLevels`). */
const childLevels = (p: Specification["projection"]): Match[][] => children(p).flatMap(c => [c.matches, ...childLevels(c.projection)]);

/** The restorations below the level `ms`, at every depth (`restorationLevels`). */
const restorationLevels = (ms: Match[]): Match[][] =>
    ms.flatMap(m => negativesOf([m]).flatMap(ns => negativesOf(ns).flatMap(ns2 => [ns2, ...restorationLevels(ns2)])));

/** The levels of `s` the walk cuts: its matches, each child specification's, and the restorations below each (`Specification.grantLevels`). */
const grantLevels = (s: Specification): Match[][] =>
    [s.matches, ...childLevels(s.projection)].flatMap(L => [L, ...restorationLevels(L)]);

/** Each grant is written before what it grants, at every level (`Specification.isGrantsBefore`). */
export const isGrantsBefore = (s: Specification): boolean => grantLevels(s).every(L => grantsBefore(grantCtx(s), L));

/** The matches inside the positive conditions of `m` that grant it access (`GrantCtx.innerGrants`). */
const innerGrants = (k: GrantCtx, L: Match[], m: Match): Match[] => {
    const hr = reach(k, [...needed(m, beforeIn(L, m)), paths(m)]);
    return flatten([m]).slice(1).filter(p => negatives(p).length > 0 && reach(k, [paths(p)]).some(n => !hr.includes(n)));
};

/** No unit of `L` holds a grant inside a positive condition beside a negative condition outside it (`GrantCtx.grantsOutside`). */
const grantsOutside = (k: GrantCtx, L: Match[]): boolean =>
    L.every(m => innerGrants(k, L, m).every(p => negativesOf([m]).length === negativesOf([p]).length));

/** No grant is written as a positive condition on its host, at every level (`Specification.isGrantsOutside`). */
export const isGrantsOutside = (s: Specification): boolean => grantLevels(s).every(L => grantsOutside(grantCtx(s), L));

/** Cut G of a form: each excluding feed cut at its host naming its grants (`grantFeeds`). */
export const grantFeedsOfForm = (s: Specification): Specification[] => [...walkFeedsBy({ grant: grantCtx(s) }, s)];

/** Cut G of a read: of its placed form, renamed apart (`Specification.grantFeeds`). */
export const grantFeedsOf = (s: Specification): Specification[] => grantFeedsOfForm(withholdForm(s));
