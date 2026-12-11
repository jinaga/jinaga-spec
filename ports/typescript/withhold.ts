// Withholding the details of an excluded entity (JinagaSpec/Withhold.lean,
// jinaga-spec#165 T18), line for line.
//
// A context of a read binds a match with the matches before it that it needs
// (`needed`), then optionally the level of one of its negative conditions, and
// below that a context of the level of one of that condition's own. Its guards
// are the negative conditions of the matches it needs, at each level. The read
// reaches every fact a context binds where each guard passes, every given, and
// their ancestors (`reached`). Feeds withhold when each delivers, from any part
// of the graph that keeps what the read reaches, what it delivers from the
// whole graph (`withholdsOn`).

import type { Match, Specification } from "./well-formed.ts";
import { children, level, needed, negativesOf } from "./feed-builder.ts";
import { evalMatches } from "./content-proof.ts";
import type { Env, Graph } from "./content-proof.ts";

type Context = { matches: Match[]; guards: Match[][] };

/** The negative condition passes at `σ` (`passes`): no witness, or a witness with a canceller. */
export const passes = (g: Graph, σ: Env, ns: Match[]): boolean => {
    const ws = evalMatches(g, σ, level(ns));
    return ws.length === 0 || ws.some(w => negativesOf(ns).some(ns2 => evalMatches(g, w, level(ns2)).length > 0));
};

/** The contexts of the level `ms` after the matches `before` (`contextsIn`). */
export function contextsIn(before: Match[], ms: Match[]): Context[] {
    if (ms.length === 0) return [];
    const [m, ...rest] = ms;
    const below: Context[] = [{ matches: [], guards: [] }, ...negativesOf([m]).flatMap(ns => [
        { matches: level(ns), guards: [] },
        ...negativesOf(ns).flatMap(ns2 => contextsIn([], ns2).map(c => ({ matches: [...level(ns), ...c.matches], guards: c.guards }))),
    ])];
    const need = needed(m, before);
    return [
        ...below.map(c => ({ matches: [...level([...need, m]), ...c.matches], guards: [...negativesOf(need), ...c.guards] })),
        ...contextsIn([...before, m], rest),
    ];
}

/**
 * The contexts of the child specifications of `p` inside the enclosing
 * matches `E` (`childContexts`): each after the enclosing level whole, guarded
 * by every negative condition of it.
 */
export const childContexts = (E: Match[], p: Specification["projection"]): Context[] =>
    children(p).flatMap(c => [
        ...contextsIn([], c.matches).map(x => ({ matches: [...level(E), ...x.matches], guards: [...negativesOf(E), ...x.guards] })),
        ...childContexts([...E, ...c.matches], c.projection),
    ]);

/** The contexts of a read: its matches', and its child specifications' (`Specification.contexts`). */
export const contexts = (s: Specification): Context[] => [...contextsIn([], s.matches), ...childContexts(s.matches, s.projection)];

/** Every given, and every fact a context binds where each guard passes (`Specification.reachedBound`). */
export const reachedBound = (s: Specification, g: Graph, env: Env): number[] => [
    ...s.given.flatMap(l => env.has(l.label.name) ? [env.get(l.label.name)!] : []),
    ...contexts(s).flatMap(c => evalMatches(g, env, c.matches).filter(σ => c.guards.every(ns => passes(g, σ, ns)))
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

/** What the read reaches through entities it does not exclude (`Specification.reached`). */
export const reached = (s: Specification, g: Graph, env: Env): Set<number> => ancestorsOf(g, reachedBound(s, g, env));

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
