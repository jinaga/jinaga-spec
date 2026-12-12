// The replicator's check that a specification yields a fact (RR-3, RR-4),
// ported line for line from JinagaSpec/Content.lean (`Proof.feeds`,
// `Proof.confirms`), with the naive evaluator it reads with (`evalMatches`,
// JinagaSpec/Semantics.lean).
//
// A read's feeds are those of its specification's feed form: placed onto
// its givens (`placeGivens`, ./place-givens.ts), renamed apart
// (`withDistinctLabels`, ./distinct-labels.ts) and collapsed, then cut at
// what each condition depends on (`dependentFeedsOf`, ./feed-builder.ts),
// each run with the facts the proof binds to the givens it uses.
//
// `confirms`: for each specification and child specification of the proof,
// with every given held, and each label it projects: bind the label to the
// fact and look for a solution. A label that is a given is bound already, so
// the given must be the fact. A label that is an unknown is pinned to the
// fact (`l = __f`, keeping its match's own conditions) and the matches are
// reordered to start at the pin (`reorderInverse`, ./inverse-candidates.ts),
// so the read walks from the fact to the givens. Proved equal to
// `Proof.yields` for every proof whose specification and child
// specifications are well formed (`confirms_eq_yields`). The replicator runs
// it on a rule's user query, for the reader, and on a rule descendant's key
// specification, for the content key (./content-store.ts). `bound` checks
// the proof is well formed first, which also refuses conditions on a given,
// which `confirms`, like Lean's `Specification`, does not read.

import { pinLabel, reorderInverse } from "./inverse-candidates.ts";
import { descendants, isJoined, projectedLabels } from "./well-formed.ts";
import type { Condition, Label, Match, PathCondition, Specification } from "./well-formed.ts";
import { grantCtx, grantPairsOf, walkFeedsBy, writtenFeedsOf } from "./feed-builder.ts";
import { placeGivens } from "./place-givens.ts";
import { withDistinctLabels } from "./distinct-labels.ts";
import { collapseSpecification } from "./established.ts";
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
 * projected label that some solution binds to `key` (`Proof.confirms`): the
 * check of `Proof.yields`.
 */
export const confirms = (specification: Specification, givens: FactId[], g: Graph, key: FactId): boolean =>
    descendants(specification).some(d => {
        const env = bindGivens(d, givens);
        return d.given.every(l => has(g, env, l.label)) &&
            projectedLabels(d.projection).some(l => bindsResult(d, g, env, key, l));
    });

/* ---------------- The read's feeds (JinagaSpec/Content.lean) ---------------- */

/** The facts the proof binds to the feed's givens (`Proof.feedGivens`). */
export function feedGivens(proof: Proof, feed: Specification): FactId[] {
    const env = bindGivens(proof.specification, proof.givens);
    return feed.given.map(l => env.get(l.label.name)).filter((id): id is FactId => id !== undefined);
}

/**
 * A specification's feeds: cut G, each excluding feed cut at its host naming
 * its grants, so that a grant travels with what it grants, renamed first
 * (`Specification.feeds`, jinaga-spec#165 T18b).
 */
export const specificationFeeds = (s: Specification): Specification[] => {
    const r = withDistinctLabels(s) as any;
    return [...walkFeedsBy({ grant: grantCtx(r) }, r)] as any;
};

/**
 * A feed of cut G is served when it is joined, or is a grant product: a
 * product only because it carries a grant, the dependent cut's feed at its
 * place being joined (`servedPair`).
 */
export const servedPair = ([f, d]: [Specification, Specification]): boolean => isJoined(f) || isJoined(d);

/** The served feeds of a specification (`Specification.servedFeeds`): what a rule establishes. */
export const servedFeeds = (s: Specification): Specification[] =>
    grantPairsOf(withDistinctLabels(s) as any).filter(servedPair).map(([f]) => f) as any;

/**
 * A writing's feeds, cut in the order it is written, renamed first
 * (`Specification.writtenFeeds`). No decision reads them since
 * jinaga-spec#165 T15; jinaga.js's `buildFeeds` still cuts this way.
 */
export const writtenFeeds = (s: Specification): Specification[] => writtenFeedsOf(withDistinctLabels(s) as any) as any;

/**
 * The specification a read or a rule is built from: renamed apart, then its repeated conditions collapsed
 * (`Specification.collapsed`, jinaga-spec#143).
 */
export const collapsed = (s: Specification): Specification => collapseSpecification(withDistinctLabels(s) as any);

/**
 * The form a read or a rule is cut from (`Specification.feedForm`,
 * jinaga-spec#165 T15): placed onto its givens (./place-givens.ts), then
 * renamed apart and collapsed.
 */
export const feedForm = (s: Specification): Specification => collapsed(placeGivens(s));

/**
 * The proof's feeds: those of its specification's feed form
 * (`Specification.feedForm`), each run with the facts the proof binds to its
 * givens (`Proof.feeds`).
 */
export const feeds = (proof: Proof): Proof[] => [...lazyFeeds(proof)];

/**
 * The proof's feeds, lazily, in the order of `feeds`: the walk yields each
 * one as it is built (`walkFeedsBy`, JinagaSpec/Walk.lean), so a check that
 * stops at the first feed it refuses builds no feed after it
 * (jinaga-spec#144).
 */
export function* lazyFeeds(proof: Proof): Generator<Proof> {
    const form = withDistinctLabels(feedForm(proof.specification)) as any;
    for (const f of walkFeedsBy({ grant: grantCtx(form) }, form) as Generator<any>)
        yield { specification: f, givens: feedGivens(proof, f) };
}
