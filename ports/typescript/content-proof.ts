// The replicator's checks that a read's proof includes the content fact, and
// that a rule's user query yields the reader (RR-3, RR-4), ported line for line
// from JinagaSpec/Content.lean (`Proof.feeds`, `Proof.confirmsWhere`,
// `Proof.confirms`, `Proof.confirmsIncludes`), with the naive evaluator they
// read with (`evalMatches`, JinagaSpec/Semantics.lean).
//
// A read's feeds are `buildFeeds` of its specification renamed first
// (`withDistinctLabels`, ./distinct-labels.ts; `feedsOf`, ./feed-builder.ts),
// each run with the facts the proof binds to the givens it uses.
//
// `confirmsWhere`: for each specification and child specification of the proof, with every
// given held, and each label it projects that `sel` selects: bind the label to the fact
// and look for a solution. A label that is a given is bound already, so the
// given must be the fact. A label that is an unknown is pinned to the fact
// (`l = __f`, keeping its match's own conditions) and the matches are reordered
// to start at the pin (`reorderInverse`, ./inverse-candidates.ts), so the read
// walks from the content fact to the givens.
//
// Proved equal to `Proof.yieldsWhere`, whether some result of the specification
// binds a selected label to the fact, for every proof whose specification and
// child specifications are well formed (`confirmsWhere_eq_yieldsWhere`).
// `confirms` selects every label (a user query, for the reader);
// `confirmsIncludes` those whose skeleton fact is not an input (`isInput`,
// ./skeleton.ts): the content key may not be a given, or an alias of one
// (jinaga-spec#82). `read` checks the proof is well formed first (`bound`,
// ./content-store.ts), which also refuses conditions on a given, which
// `confirms`, like Lean's `Specification`, does not read.

import { pinLabel, reorderInverse } from "./inverse-candidates.ts";
import { descendants, projectedLabels } from "./well-formed.ts";
import type { Condition, Label, Match, PathCondition, Specification } from "./well-formed.ts";
import { feedsOf } from "./feed-builder.ts";
import { isInput } from "./skeleton.ts";
import { withDistinctLabels } from "./distinct-labels.ts";
import type { Fact, FactId, Proof } from "./content-store.ts";

export type Graph = Fact[];
export type Env = Map<string, FactId>;

/* ---------------- The semantics (JinagaSpec/Semantics.lean) ---------------- */

const factOf = (g: Graph, id: FactId): Fact | undefined => g.find(f => f.id === id);

/** The facts a fact points to by one role, of the role's declared type. */
function step(g: Graph, role: { name: string; predecessorType: string }, id: FactId): FactId[] {
    const fact = factOf(g, id);
    if (fact === undefined) return [];
    return fact.predecessors.filter(p => p.role === role.name).map(p => p.id)
        .filter(p => factOf(g, p)?.type === role.predecessorType);
}

function walk(g: Graph, start: FactId, roles: { name: string; predecessorType: string }[]): FactId[] {
    if (roles.length === 0) return [start];
    const [role, ...rest] = roles;
    return step(g, role, start).flatMap(p => walk(g, p, rest));
}

export const bind = (env: Env, name: string, id: FactId): Env => new Map(env).set(name, id);

function holdsPath(g: Graph, env: Env, unknown: string, c: PathCondition): boolean {
    const u = env.get(unknown), r = env.get(c.labelRight);
    if (u === undefined || r === undefined) return false;
    const right = walk(g, r, c.rolesRight);
    return walk(g, u, c.rolesLeft).some(a => right.includes(a));
}

/** Every way to bind the unknowns of the matches, in order, so that each match's conditions hold. */
export function evalMatches(g: Graph, env: Env, ms: Match[]): Env[] {
    if (ms.length === 0) return [env];
    const [{ unknown, conditions }, ...rest] = ms;
    return g.filter(f => f.type === unknown.type).flatMap(f => {
        const env2 = bind(env, unknown.name, f.id);
        return allHold(g, env2, unknown.name, conditions) ? evalMatches(g, env2, rest) : [];
    });
}

const allHold = (g: Graph, env: Env, unknown: string, cs: Condition[]): boolean =>
    cs.every(c => holds(g, env, unknown, c));

const holds = (g: Graph, env: Env, unknown: string, c: Condition): boolean =>
    c.type === "path" ? holdsPath(g, env, unknown, c) : c.exists === (evalMatches(g, env, c.matches).length > 0);

/** The label is bound to a fact of `g` of the label's type. */
export function has(g: Graph, env: Env, l: Label): boolean {
    const id = env.get(l.name);
    return id !== undefined && factOf(g, id)?.type === l.type;
}

/** Bind the givens, in order, to the facts a caller supplies. */
export function bindGivens(s: Specification, facts: FactId[]): Env {
    const env: Env = new Map();
    s.given.forEach((g, i) => { if (i < facts.length && !env.has(g.label.name)) env.set(g.label.name, facts[i]); });
    return env;
}

/* ---------------- The check (JinagaSpec/Content.lean) ---------------- */

const pinCondition: PathCondition = { type: "path", rolesLeft: [], labelRight: pinLabel, rolesRight: [] };

/** `ms`, with the match whose unknown is `l` pinned to the new fact; it keeps its own conditions. */
const pinUnknown = (l: string, ms: Match[]): Match[] =>
    ms.map(m => m.unknown.name === l ? { unknown: m.unknown, conditions: [pinCondition, ...m.conditions] } : m);

/** `d`, with the unknown `u` pinned to the new fact, given as `pinLabel`, and projected. */
const pinResult = (d: Specification, u: Label): Specification => ({
    given: [...d.given, { label: { name: pinLabel, type: u.type }, conditions: [] }],
    matches: pinUnknown(u.name, d.matches),
    projection: { type: "fact", label: u.name }
});

/** Some solution of `d`'s matches from `env` binds the label `l` to `key`. */
function bindsResult(d: Specification, g: Graph, env: Env, key: FactId, l: string): boolean {
    const m = d.matches.find(m => m.unknown.name === l);
    if (m !== undefined) {
        const reordered = reorderInverse(pinResult(d, m.unknown) as any);
        return evalMatches(g, bind(env, pinLabel, key), reordered.matches).length > 0;
    }
    return env.get(l) === key && evalMatches(g, env, d.matches).length > 0;
}

/**
 * Some descendant of the proof's specification, with every given held, has a
 * projected label that `sel` selects and some solution binds to `key`
 * (`Proof.confirmsWhere`).
 */
export function confirmsWhere(specification: Specification, givens: FactId[], g: Graph, key: FactId,
    sel: (d: Specification, l: string) => boolean): boolean {
    return descendants(specification).some(d => {
        const env = bindGivens(d, givens);
        return d.given.every(l => has(g, env, l.label)) &&
            projectedLabels(d.projection).filter(l => sel(d, l)).some(l => bindsResult(d, g, env, key, l));
    });
}

/** The check of `Proof.yields`, which the replicator runs on a rule's user query (`Proof.confirms`). */
export const confirms = (specification: Specification, givens: FactId[], g: Graph, key: FactId): boolean =>
    confirmsWhere(specification, givens, g, key, () => true);

/** The check of `Proof.includes`, which the replicator runs on the reader's proof (`Proof.confirmsIncludes`). */
export const confirmsIncludes = (specification: Specification, givens: FactId[], g: Graph, key: FactId): boolean =>
    confirmsWhere(specification, givens, g, key, (d, l) => !isInput(d, l));

/* ---------------- The read's feeds (JinagaSpec/Content.lean) ---------------- */

/** The facts the proof binds to the feed's givens (`Proof.feedGivens`). */
export function feedGivens(proof: Proof, feed: Specification): FactId[] {
    const env = bindGivens(proof.specification, proof.givens);
    return feed.given.map(l => env.get(l.label.name)).filter((id): id is FactId => id !== undefined);
}

/** A specification's feeds: `buildFeeds` of it renamed first (`Specification.feeds`). */
export const specificationFeeds = (s: Specification): Specification[] => feedsOf(withDistinctLabels(s) as any) as any;

/**
 * The proof's feeds: `buildFeeds` of its specification, renamed first, each
 * run with the facts the proof binds to its givens (`Proof.feeds`).
 */
export const feeds = (proof: Proof): Proof[] =>
    specificationFeeds(proof.specification).map(f => ({ specification: f, givens: feedGivens(proof, f) }));
