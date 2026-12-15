// Withholding the details of an excluded entity (JinagaSpec/Withhold.lean,
// jinaga-spec#165 T18), line for line.
//
// A level reaches a fact through a row, all of its matches guarded by every
// negative condition of it. A witness context binds a match with the matches
// before it that it needs (`needed`), then the level of one of its negative
// conditions, and below that, optionally, a row or a witness context of the
// level of one of that condition's own. Its guards are the negative
// conditions of the matches it needs, at each level. A plain context, a unit
// with what it needs, reaches nothing: it is where a guard's witnesses are
// evaluated. The read reaches every fact a row or a witness context binds
// where each guard passes, every given, and their ancestors (`reached`), of
// its placed form (`withholdForm`). Feeds withhold when each delivers, from
// any part of the graph that keeps what the read reaches, what it delivers
// from the whole graph (`withholdsOn`).

import type { Match, Specification } from "./well-formed.ts";
import { children, level, needed, negativesOf } from "./feed-builder.ts";
import { evalMatches, feedForm } from "./content-proof.ts";
import { withDistinctLabels } from "./distinct-labels.ts";
import type { Env, Graph } from "./content-proof.ts";

export type Context = { matches: Match[]; guards: Match[][] };

/** The negative condition passes at `σ` (`passes`): no witness, or a witness with a canceller. */
export const passes = (g: Graph, σ: Env, ns: Match[]): boolean => {
    const ws = evalMatches(g, σ, level(ns));
    return ws.length === 0 || ws.some(w => negativesOf(ns).some(ns2 => evalMatches(g, w, level(ns2)).length > 0));
};

/** The witness contexts of the level `ms` after the matches `before`, with `plain` its plain ones too (`contextsIn`). */
export function contextsIn(plain: boolean, before: Match[], ms: Match[]): Context[] {
    if (ms.length === 0) return [];
    const [m, ...rest] = ms;
    const below: Context[] = [...(plain ? [{ matches: [], guards: [] }] : []), ...negativesOf([m]).flatMap(ns => [
        { matches: level(ns), guards: [] },
        ...negativesOf(ns).flatMap(ns2 => [{ matches: level(ns2), guards: negativesOf(ns2) }, ...contextsIn(plain, [], ns2)]
            .map(c => ({ matches: [...level(ns), ...c.matches], guards: c.guards }))),
    ])];
    const need = needed(m, before);
    return [
        ...below.map(c => ({ matches: [...level([...need, m]), ...c.matches], guards: [...negativesOf(need), ...c.guards] })),
        ...contextsIn(plain, [...before, m], rest),
    ];
}

/** The level's row, then its witness contexts (`levelContexts`). */
export const levelContexts = (plain: boolean, ms: Match[]): Context[] =>
    [{ matches: level(ms), guards: negativesOf(ms) }, ...contextsIn(plain, [], ms)];

/**
 * The contexts of the child specifications of `p` inside the enclosing
 * matches `E` (`childContexts`): each after the enclosing level whole, guarded
 * by every negative condition of it.
 */
export const childContexts = (plain: boolean, E: Match[], p: Specification["projection"]): Context[] =>
    children(p).flatMap(c => [
        ...levelContexts(plain, c.matches).map(x => ({ matches: [...level(E), ...x.matches], guards: [...negativesOf(E), ...x.guards] })),
        ...childContexts(plain, [...E, ...c.matches], c.projection),
    ]);

/** The contexts of a read, its plain ones with `plain` (`Specification.contextsBy`). */
export const contextsBy = (plain: boolean, s: Specification): Context[] =>
    [...levelContexts(plain, s.matches), ...childContexts(plain, s.matches, s.projection)];

/** Every context of a read (`Specification.contexts`). */
export const contexts = (s: Specification): Context[] => contextsBy(true, s);

/** The rows and witness contexts of a read (`Specification.reports`). */
export const reports = (s: Specification): Context[] => contextsBy(false, s);

/** Every given, and every fact a row or witness context binds where each guard passes (`Specification.reachedBound`). */
export const reachedBound = (s: Specification, g: Graph, env: Env): number[] => [
    ...s.given.flatMap(l => env.has(l.label.name) ? [env.get(l.label.name)!] : []),
    ...reports(s).flatMap(c => evalMatches(g, env, c.matches).filter(σ => c.guards.every(ns => passes(g, σ, ns)))
        .flatMap(σ => c.matches.flatMap(m => σ.has(m.unknown.name) ? [σ.get(m.unknown.name)!] : []))),
];

/** The facts `ys` name and their ancestors on `g` (`Graph.ancestorsOf`). */
export function ancestorsOf(g: Graph, ys: number[]): Set<number> {
    const out = new Set<number>(ys), todo = [...ys];
    while (todo.length > 0) {
        const id = todo.pop();
        const f = g.find(x => x.id === id);
        for (const p of f?.predecessors ?? []) if (!out.has(p.id)) { out.add(p.id); todo.push(p.id); }
    }
    return out;
}

/** What the read, as written, reaches through entities it does not exclude (`Specification.reached`). */
export const reached = (s: Specification, g: Graph, env: Env): Set<number> => ancestorsOf(g, reachedBound(s, g, env));

/** The placed form, renamed apart, whose contexts state what a read reaches (`Specification.withholdForm`). */
export const withholdForm = (s: Specification): Specification => withDistinctLabels(feedForm(s as any) as any) as any;

/** The facts a feed's tuples bind (`deliver`). */
export const deliver = (f: Specification, g: Graph, env: Env): Set<number> =>
    new Set(evalMatches(g, env, f.matches).flatMap(σ => f.matches.flatMap(m => σ.has(m.unknown.name) ? [σ.get(m.unknown.name)!] : [])));

/** Each feed delivers the same facts from `g` and from the part of it `keep` keeps (`withholdsOn`). */
export function withholdsOn(feeds: Specification[], g: Graph, env: Env, keep: (id: number) => boolean): boolean {
    const part = g.filter(f => keep(f.id));
    return feeds.every(f => {
        const a = deliver(f, part, env), b = deliver(f, g, env);
        return a.size === b.size && [...a].every(x => b.has(x));
    });
}

/** The facts a feed delivers that the read does not reach: its details (empty when it withholds). */
export const details = (s: Specification, feeds: Specification[], g: Graph, env: Env): number[] => {
    const r = reached(s, g, env);
    return [...new Set(feeds.flatMap(f => [...deliver(f, g, env)]))].filter(x => !r.has(x));
};

/* ---------------- A sufficient check (`withholdChecks`) ---------------- */

/** Structural equality of matches, conditions and lists of them (`==`, `Match.beqList`),
 * object keys in any order. Shared with ./purge.ts and ./run-purge-vectors.ts. */
export const same = (a: unknown, b: unknown): boolean => {
    if (a === b) return true;
    if (typeof a !== "object" || typeof b !== "object" || a === null || b === null) return false;
    if (Array.isArray(a) !== Array.isArray(b)) return false;
    const ka = Object.keys(a), kb = Object.keys(b);
    return ka.length === kb.length && ka.every(k => same((a as any)[k], (b as any)[k]));
};

/** Every path condition names a label in scope (`isScopedMatches`). */
function isScopedMatches(scope: string[], ms: Match[]): boolean {
    for (const m of ms) {
        const inner = [m.unknown.name, ...scope];
        if (!m.conditions.every(c => c.type === "path" ? scope.includes(c.labelRight) : isScopedMatches(inner, c.matches)))
            return false;
        scope = inner;
    }
    return true;
}

const pathOf = (m: Match): Match => ({ unknown: m.unknown, conditions: m.conditions.filter(c => c.type === "path") });
const nodup = (xs: string[]) => new Set(xs).size === xs.length;

/** The feed holds a state of the negative condition `ns` (`guardedBy`). */
export const guardedBy = (F: Match[], ns: Match[]): boolean =>
    F.some(m => m.conditions.some(c => same(c, { type: "existential", exists: false, matches: level(ns) }))) ||
    negativesOf(ns).some(ns2 => [...level(ns), ...level(ns2)].every(m => F.some(m2 => same(pathOf(m2), m))));

/** The contexts back the feed `F` (`backedBy`). */
export function backedBy(reps: Context[], ctxs: Context[], F: Match[]): boolean {
    const has = (c: Match[]) => c.every(m => F.some(m2 => same(pathOf(m2), m)));
    return F.every(x => reps.some(p => p.matches.some(m => m.unknown.name === x.unknown.name) && has(p.matches) &&
            p.guards.every(ns => guardedBy(F, ns)))) &&
        F.every(m => m.conditions.every(c => c.type !== "existential" || c.exists ||
            ctxs.some(p => has(p.matches) && p.guards.every(ns => guardedBy(F, ns)) &&
                reps.some(q => same(q.matches, [...p.matches, ...c.matches]) && q.guards.every(n => p.guards.some(n2 => same(n, n2)))))));
}

/** Each guard of the context `p` has a witness context in `ctxs` (`witnessClosedAt`). */
export const witnessClosedAt = (reps: Context[], ctxs: Context[], p: Context): boolean =>
    p.guards.every(ns => ctxs.some(q =>
        (q.matches.length < p.matches.length || q.matches.length === p.matches.length && q.guards.length < p.guards.length) &&
        q.matches.every(m => p.matches.some(m2 => same(m2, m))) &&
        q.guards.every(n => p.guards.some(n2 => same(n, n2))) &&
        reps.some(r => same(r.matches, [...q.matches, ...level(ns)]) && r.guards.every(n => q.guards.some(n2 => same(n, n2))))));

/** Each guard of a context has a witness context (`witnessClosed`). */
export const witnessClosed = (reps: Context[], ctxs: Context[]): boolean => ctxs.every(p => witnessClosedAt(reps, ctxs, p));

/** A context is hygienic (`contextOK`). */
export const contextOK = (G0: string[], p: Context): boolean =>
    p.matches.every(m => m.conditions.every(c => c.type === "path")) && isScopedMatches(G0, p.matches) &&
    nodup(p.matches.map(m => m.unknown.name)) && p.matches.every(m => !G0.includes(m.unknown.name)) &&
    p.guards.every(ns => isScopedMatches([...G0, ...p.matches.map(m => m.unknown.name)], ns));

/** A feed is hygienic (`feedOK`). */
export const feedOK = (G0: string[], F: Match[]): boolean =>
    F.every(m => m.conditions.every(c => c.type === "path" ||
        (!c.exists && c.matches.every(m2 => m2.conditions.every(c2 => c2.type === "path"))))) &&
    isScopedMatches(G0, F) && nodup(F.map(m => m.unknown.name)) && F.every(m => !G0.includes(m.unknown.name));

/** The check that the feeds withhold the details of every entity the form `t` excludes (`withholdChecks`). */
export function withholdChecks(t: Specification, feeds: Specification[]): boolean {
    const G0 = t.given.map(l => l.label.name), ctxs = contexts(t), reps = reports(t);
    return ctxs.every(p => contextOK(G0, p)) && witnessClosed(reps, ctxs) &&
        feeds.every(f => backedBy(reps, ctxs, f.matches) && feedOK(G0, f.matches));
}
