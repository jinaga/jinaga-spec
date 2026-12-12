// Grants, what a read permits, and cut G (JinagaSpec/Grant.lean,
// JinagaSpec/GrantFeeds.lean, jinaga-spec#165 T18), line for line.
//
// A grant of a match `m` is another match of its level that joins a given
// (a gate, a match bound to a given by a bare path, counting as its given)
// that `m` and the matches it needs do not reach, and that does not need
// `m`. Of two matches that each join a given the other does not, the one
// written first is the grant. A grant travels with what it grants: cut G
// holds, in each excluding feed of `m`, its grant closure with each match's
// negative conditions as filters, and a read permits what a witness of one
// of `m`'s negative conditions binds only together with that closure.

import type { Condition, Match, Specification } from "./well-formed.ts";
import {
    addLast, asFeed, children, cutFeed, cutNext, flatten, holdersOf, level, needed, negatives, negativesOf, paths, walksSuccessor,
} from "./feed-builder.ts";
import type { Cut } from "./feed-builder.ts";
import { declaredMatches } from "./canonical.ts";
import { evalMatches } from "./content-proof.ts";
import type { Env, Graph } from "./content-proof.ts";
import { ancestorsOf, contextsIn, passes, withholdForm, withholdsOn } from "./withhold.ts";

/** The givens of a form, and each gate with the given it is bound to (`GrantCtx`). */
export type GrantCtx = { givens: string[]; gates: [string, string][] };

/** The givens and gates of the top level of `s` (`Specification.grantCtx`). */
export const grantCtx = (s: Specification): GrantCtx => {
    const givens = s.given.map(g => g.label.name);
    const gates = s.matches.flatMap((m): [string, string][] => {
        const cs = paths(m).conditions;
        if (cs.length !== 1) return [];
        const pc = cs[0] as any;
        return pc.type === "path" && pc.rolesLeft.length === 0 && pc.rolesRight.length === 0 && givens.includes(pc.labelRight)
            ? [[m.unknown.name, pc.labelRight]] : [];
    });
    return { givens, gates };
};

/** The givens the path conditions of `ms` join, a gate counting as its given (`GrantCtx.reach`). */
export const reach = (k: GrantCtx, ms: Match[]): string[] =>
    level(ms).flatMap(m => m.conditions).flatMap((c: any) => {
        if (c.type !== "path") return [];
        if (k.givens.includes(c.labelRight)) return [c.labelRight];
        const gate = k.gates.find(([n]) => n === c.labelRight);
        return gate ? [gate[1]] : [];
    });

/** The matches of the level `L` written before `m` (`beforeIn`). */
const beforeIn = (L: Match[], m: Match): Match[] => {
    const i = L.findIndex(x => x.unknown.name === m.unknown.name);
    return i < 0 ? L : L.slice(0, i);
};

/** `p` joins a given that `m` and the matches it needs do not reach, and does not need `m` (`GrantCtx.joinsOther`). */
const joinsOther = (k: GrantCtx, L: Match[], m: Match, p: Match): boolean => {
    const hr = reach(k, [...needed(m, beforeIn(L, m)), m]);
    return reach(k, [p]).some(n => !hr.includes(n)) && !needed(p, beforeIn(L, p)).some(x => x.unknown.name === m.unknown.name);
};

/** The grants of `m` in its level `L` (`GrantCtx.grants`). */
export const grants = (k: GrantCtx, L: Match[], m: Match): Match[] => {
    const nd = needed(m, beforeIn(L, m)).map(x => x.unknown.name);
    return L.filter(p => p.unknown.name !== m.unknown.name && !nd.includes(p.unknown.name) && joinsOther(k, L, m, p) &&
        (!joinsOther(k, L, p, m) || beforeIn(L, m).some(x => x.unknown.name === p.unknown.name)));
};

/** The grant closure of `m`: its grants and what they need, without `m` and what it needs (`GrantCtx.closure`). */
export const closure = (k: GrantCtx, L: Match[], m: Match): Match[] => {
    const nd = [...needed(m, beforeIn(L, m)).map(x => x.unknown.name), m.unknown.name];
    const names = grants(k, L, m).flatMap(p => [...needed(p, beforeIn(L, p)), p].map(x => x.unknown.name));
    return L.filter(x => names.includes(x.unknown.name) && !nd.includes(x.unknown.name));
};

/* ---------------- What a read permits ---------------- */

/** A context of what a read permits: its prefix, its witness level, and its guards (`PContext`). */
type PContext = { prefix: Match[]; witness: Match[]; guards: Match[][] };

/** The witness contexts of the level after `before`, each host with its grant closure (`grantContextsIn`). */
function grantContextsIn(k: GrantCtx, before: Match[], ms: Match[]): PContext[] {
    if (ms.length === 0) return [];
    const [m, ...rest] = ms;
    const cl = closure(k, [...before, ...ms], m);
    const below = negativesOf([m]).flatMap(ns => [
        { matches: level(ns), guards: [] as Match[][] },
        ...negativesOf(ns).flatMap(ns2 => [{ matches: level(ns2), guards: negativesOf(ns2) }, ...contextsIn(false, [], ns2)]
            .map(c => ({ matches: [...level(ns), ...c.matches], guards: c.guards }))),
    ]);
    const need = needed(m, before);
    return [
        ...below.map(c => ({ prefix: [...level([...need, m]), ...level(cl)], witness: c.matches,
            guards: [...negativesOf(need), ...negativesOf(cl), ...c.guards] })),
        ...grantContextsIn(k, [...before, m], rest),
    ];
}

/** A level's row, then its witness contexts with grants (`grantLevelContexts`). */
const grantLevelContexts = (k: GrantCtx, ms: Match[]): PContext[] =>
    [{ prefix: level(ms), witness: [], guards: negativesOf(ms) }, ...grantContextsIn(k, [], ms)];

/** The contexts of the child specifications of `p` inside `E` (`childGrantContexts`). */
const childGrantContexts = (k: GrantCtx, E: Match[], p: Specification["projection"]): PContext[] =>
    children(p).flatMap(c => [
        ...grantLevelContexts(k, c.matches).map(x => ({ prefix: [...level(E), ...x.prefix], witness: x.witness,
            guards: [...negativesOf(E), ...x.guards] })),
        ...childGrantContexts(k, [...E, ...c.matches], c.projection),
    ]);

/** Every context of what `s` permits (`Specification.permittedContexts`). */
const permittedContexts = (s: Specification): PContext[] => {
    const k = grantCtx(s);
    return [...grantLevelContexts(k, s.matches), ...childGrantContexts(k, s.matches, s.projection)];
};

const bound = (σ: Env, ms: Match[]): number[] => ms.flatMap(m => σ.has(m.unknown.name) ? [σ.get(m.unknown.name)!] : []);

/** What the form `s` permits on `g`: every given, what each context binds where its guards pass, and their ancestors (`Specification.permitted`). */
export const permitted = (s: Specification, g: Graph, env: Env): Set<number> =>
    ancestorsOf(g, [
        ...s.given.flatMap(l => env.has(l.label.name) ? [env.get(l.label.name)!] : []),
        ...permittedContexts(s).flatMap(c => evalMatches(g, env, [...c.prefix, ...c.witness])
            .filter(σ => c.guards.every(ns => passes(g, σ, ns))).flatMap(σ => bound(σ, [...c.prefix, ...c.witness]))),
    ]);

/** What a witness level of a context binds, guards ignored (`Specification.witnessed`). */
export const witnessed = (s: Specification, g: Graph, env: Env): Set<number> =>
    new Set(permittedContexts(s).flatMap(c => evalMatches(g, env, [...c.prefix, ...c.witness]).flatMap(σ => bound(σ, c.witness))));

/** The facts feeds deliver (`deliver`). */
const deliverAll = (Fs: Specification[], g: Graph, env: Env): number[] =>
    Fs.flatMap(f => evalMatches(g, env, f.matches).flatMap(σ => bound(σ, f.matches)));

/** `WithholdsP` at one graph, environment and part (`withholdsPOn`). */
export const withholdsPOn = (t: Specification, Fs: Specification[], g: Graph, env: Env, keep: (id: number) => boolean): boolean => {
    const r = permitted(t, g, env), w = witnessed(t, g, env);
    return deliverAll(Fs, g, env).every(x => r.has(x)) && withholdsOn(Fs, g, env, x => keep(x) || r.has(x) || w.has(x));
};

/* ---------------- Cut G ---------------- */

/** A match with its negative conditions as filters (`Match.withFilters`). */
const withFilters = (x: Match): Match => ({
    unknown: x.unknown,
    conditions: [...paths(x).conditions, ...negatives(x).map((ns): Condition => ({ type: "existential", exists: false, matches: level(ns) }))],
});

/** The dependent cut of the unit `m`, with its grant closure in the level after it (`grantUnit`). */
const grantUnit = (k: GrantCtx, X: Match[], P: Match[], before: Match[], m: Match, rest: Match[]): Cut => {
    const extra = flatten(closure(k, [...before, m, ...rest], m)).map(withFilters);
    const baseOf = (seed: Match): Match[] => {
        const keep = needed(seed, before).flatMap(h => declaredMatches([h]));
        return [...X, ...P.filter(x => keep.includes(x.unknown.name)), ...level([m]), ...extra];
    };
    return { holders: holdersOf([m]), states: [], host: m, baseOf };
};

type K = (feed: Match[]) => Match[][];

/** `levelFeeds` at the dependent cut, each unit cut with its grants (`grantLevelFeeds`). */
function grantLevelFeeds(g: GrantCtx, k: K, X: Match[], P: Match[], before: Match[], ms: Match[]): Match[][] {
    if (ms.length === 0) return k(P);
    const [m, ...rest] = ms;
    return grantNegFeeds(g, Q => grantLevelFeeds(g, k, X, Q, [...before, m], rest), grantUnit(g, X, P, before, m, rest),
        [...P, ...level([m])], negativesOf([m]));
}

/** `negFeeds` at the dependent cut (`grantNegFeeds`). */
function grantNegFeeds(g: GrantCtx, k: K, c: Cut, Q: Match[], negs: Match[][]): Match[][] {
    if (negs.length === 0) return k(Q);
    const [ns, ...rest] = negs;
    const E = [...cutFeed(c), ...level(ns)];
    return [E,
        ...grantNegFeeds(g, k, cutNext(c, ns, undefined), addLast({ type: "existential", exists: false, matches: level(ns) }, Q), rest),
        ...negativesOf(ns).flatMap(ns2 =>
            grantLevelFeeds(g, Q2 => grantNegFeeds(g, k, cutNext(c, ns, Q2.slice(Q.length)), Q2, rest), E, [...Q, ...level(ns)], [], ns2)),
    ];
}

/** `projectionFeeds` with each level cut with its grants (`grantProjectionFeeds`). */
const grantProjectionFeeds = (g: GrantCtx, p: Specification["projection"]): K => P =>
    [P, ...children(p).flatMap(c => grantLevelFeeds(g, grantProjectionFeeds(g, c.projection), P, P, [], c.matches))];

/** Cut G of a form: each excluding feed with its host's grants (`grantFeeds`). */
export const grantFeedsOfForm = (s: Specification): Specification[] => {
    const g = grantCtx(s);
    return grantLevelFeeds(g, grantProjectionFeeds(g, s.projection), [], [], [], s.matches)
        .filter(walksSuccessor).map(ms => asFeed(s.given, ms));
};

/** Cut G of a read: of its placed form, renamed apart (`Specification.grantFeeds`). */
export const grantFeedsOf = (s: Specification): Specification[] => grantFeedsOfForm(withholdForm(s));
