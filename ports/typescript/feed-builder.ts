// A reference implementation of `buildFeeds` (JinagaSpec/Feeds.lean), in the
// shape of jinaga.js's `Specification`, written to be ported into jinaga.js's
// src/specification/feed-builder.ts.
//
//   PORT=./feed-builder.ts npm run --silent feeds
//
// These are chapter 12's ordinary, excluding and restoring feeds, derived from
// its requirements: a replica reads what the replicator reads; tuples are never
// inserted behind a bookmark, so a feed has one level of negative condition; and
// a new client is not sent the details of an entity whose exclusion nothing has
// cancelled.
//
// Walk a level's matches, each joined with its positive conditions. At each
// negative condition, every feed so far
//   - emits an excluding feed: itself, then the condition's level, and stops;
//   - goes on filtered by the condition's level; and
//   - goes on restored: through the condition's level, then the level of one of
//     that level's own negative conditions, walked the same way.
//
// A feed that completes the specification, filtered or restored, then goes on
// to each child specification of the projection, walked the same way after it.
// An excluding feed stops before, so a child's facts are deferred with the rest
// of an excluded entity's details.
//
// It differs from jinaga.js's buildFeeds in three places, each a vector:
//   - a restoring feed drops the negative conditions of the fact it restores
//     (`not-exists-cancelled-twice`, `not-exists-cancelled-by-second`);
//   - a positive condition inside a negative one joins its level
//     (`exists-inside-not-exists`); and
//   - an excluding feed is not filtered, since what it would filter out a
//     restoring feed delivers anyway.

// It refuses a specification that is not well formed (`isWellFormedDeep`), or
// one of whose feeds or child specifications is not connected
// (`isConnectedDeep`): the hypotheses of the theorems. A specification that
// repeats a label is renamed first (`withDistinctLabels`, ./distinct-labels.ts),
// so the feeds are those of the renamed specification.

import { withDistinctLabels } from "./distinct-labels.ts";
import { declaredMatches } from "./canonical.ts";
import { freeIn, isConnectedDeep, isWellFormed, usedGivens } from "./well-formed.ts";

type Label = { name: string; type: string };
type Role = { name: string; predecessorType: string };
type PathCondition = { type: "path"; rolesLeft: Role[]; labelRight: string; rolesRight: Role[] };
type ExistentialCondition = { type: "existential"; exists: boolean; matches: Match[] };
type Condition = PathCondition | ExistentialCondition;
type Match = { unknown: Label; conditions: Condition[] };
type Given = { label: Label; conditions?: ExistentialCondition[] };
type Component = { type: "specification"; name: string; matches: Match[]; projection: Projection } |
    { type: "fact" | "field" | "hash" | "time"; name: string; label: string };
type Projection = { type: "composite"; components: Component[] } | { type: "fact" | "field" | "hash" | "time"; label: string };
type Specification = { given: Given[]; matches: Match[]; projection: Projection };

const isPath = (c: Condition): c is PathCondition => c.type === "path";
export const negatives = (m: Match): Match[][] =>
    m.conditions.flatMap(c => c.type === "existential" && !c.exists ? [c.matches] : []);

/**
 * Join every positive condition's matches into the level, right after the
 * match that holds it. What remains on each match is its path conditions and
 * its negative conditions.
 */
export function flatten(matches: Match[]): Match[] {
    return matches.flatMap(m => [
        { unknown: m.unknown, conditions: m.conditions.filter(c => isPath(c) || !c.exists) },
        ...flatten(m.conditions.flatMap(c => c.type === "existential" && c.exists ? c.matches : []))
    ]);
}

export const paths = (m: Match): Match => ({ unknown: m.unknown, conditions: m.conditions.filter(isPath) });

/** A negative condition's level: its matches, positives joined, path conditions only. */
export const level = (matches: Match[]): Match[] => flatten(matches).map(paths);

/** The negative conditions of a level, with its positive conditions joined. */
export const negativesOf = (matches: Match[]): Match[][] => flatten(matches).flatMap(negatives);

/**
 * Add a condition to the last match of the feed. Every label a filter names is
 * bound by then.
 */
export function addLast(condition: Condition, feed: Match[]): Match[] {
    return feed.map((m, i) => i === feed.length - 1 ? { ...m, conditions: [...m.conditions, condition] } : m);
}

/** Some match of the partial feed walks a successor edge (`walksSuccessor`). */
export const walksSuccessor = (ms: Match[]): boolean =>
    ms.some(m => m.conditions.some(c => isPath(c) && c.rolesLeft.length > 0));

/**
 * Some match of the level, or of one of its negative conditions at any depth,
 * walks a successor edge (`deepWalks`): whether a walk through it can add a
 * feed that walks one.
 */
const deepWalks = (matches: Match[]): boolean =>
    walksSuccessor(level(matches)) || negativesOf(matches).some(deepWalks);

/** A projection's child specifications. */
export const children = (projection: Projection): { matches: Match[]; projection: Projection }[] =>
    projection.type === "composite"
        ? projection.components.flatMap(c => c.type === "specification" ? [{ matches: c.matches, projection: c.projection }] : [])
        : [];

/** Some child specification, at any depth, can add a feed that walks a successor edge (`projectionGrows`). */
const projectionGrows = (projection: Projection): boolean =>
    children(projection).some(c => deepWalks(c.matches) || projectionGrows(c.projection));

/** Every label a condition names from outside itself (`Condition.freeLabels`). */
export const freeLabels = (c: Condition): string[] =>
    c.type === "path" ? [c.labelRight] : freeIn(c.matches.map(m => m.unknown.name), c.matches);

/** The match names the other's unknown, so it is written after it (`Match.needs`). */
export const needs = (m: Match, m2: Match): boolean =>
    m.conditions.some(c => freeLabels(c).includes(m2.unknown.name));

/**
 * The matches of `before` that `m` needs, directly or through others of them,
 * in their order (`needed`). Each names only matches before it, so one pass
 * from the last decides each.
 */
export const needed = (m: Match, before: Match[]): Match[] =>
    before.reduceRight<Match[]>((acc, h) => [m, ...acc].some(x => needs(x, h)) ? [h, ...acc] : acc, []);

/**
 * For each match `flatten` joins into the level, in its order, the labels of
 * the matches whose conditions every writing walks before its own: after
 * `outer`, the matches of its level before it that it needs, with every label
 * they declare, and at each enclosing level, the match that holds it and what
 * that one's are (`priorMatches`).
 */
const prior = (outer: string[], before: Match[], matches: Match[]): string[][] =>
    matches.flatMap((m, i) => {
        const p = [...outer, ...needed(m, [...before, ...matches.slice(0, i)]).flatMap(h => declaredMatches([h]))];
        return [p, ...m.conditions.flatMap(c => c.type === "existential" && c.exists ? prior([...p, m.unknown.name], [], c.matches) : [])];
    });

/**
 * Each negative condition of the level, in the order of `negativesOf`, with
 * the label of the match it is written on and the labels of the matches whose
 * conditions every writing walks before it (`holdersOf`).
 */
export const holdersOf = (matches: Match[]): [string, string[]][] => {
    const fl = flatten(matches), es = prior([], [], matches);
    return fl.flatMap((x, i) => negatives(x).map(() => [x.unknown.name, es[i]] as [string, string[]]));
};

/**
 * What an excluding feed at a unit's negative condition holds before the
 * condition's level (`Cut`): the unit (`host`); `baseOf(seed)`, the level's
 * context, the matches before the unit that `seed` needs with their
 * conditions' states, and the unit's matches; the matches the conditions
 * still to walk are written on, with the matches they depend on; and the
 * unit's conditions walked so far, each with the match it is written on and
 * its state: filtered (`undefined`) or restored, with what the restoration
 * added.
 */
type State = [string, Match[], Match[] | undefined];
export type Cut = { holders: [string, string[]][]; states: State[]; host: Match; baseOf: (seed: Match) => Match[] };

/** A condition's state, on what an excluding feed holds so far (`Cut.state`). */
const cutState = (feed: Match[], [, ns, restored]: State): Match[] =>
    restored === undefined ? addLast({ type: "existential", exists: false, matches: level(ns) }, feed) : [...feed, ...restored];

/**
 * The states the excluding feed at the next condition holds: those of the
 * conditions walked so far written on a match it depends on (`Cut.held`).
 */
const cutHeld = (c: Cut): State[] => {
    const around = (c.holders[0] ?? ["", []])[1];
    return c.states.filter(([h]) => around.includes(h));
};

/** The base at `seed`, then the states held (`Cut.feedAt`). */
const cutFeedAt = (c: Cut, seed: Match): Match[] => cutHeld(c).reduce(cutState, c.baseOf(seed));

/** Cut at what the condition depends on: everything the unit needs (`Cut.feed`). */
export const cutFeed = (c: Cut): Match[] => cutFeedAt(c, c.host);

/**
 * The unit `m` as an excluding feed at one of its conditions holds it, cut at
 * what that condition's own paths need (`Cut.seed`, jinaga-spec#165 T16): the
 * path conditions of the unit's matches, and the negative conditions `ns`.
 */
const cutSeed = (m: Match, ns: Match[][]): Match => ({
    unknown: m.unknown,
    conditions: [...level([m]).flatMap(x => x.conditions), ...ns.map((matches): Condition => ({ type: "existential", exists: false, matches }))]
});

/**
 * What the excluding feed at the condition `N` holds before its level, cut at
 * what the condition's own paths need (`Cut.ownFeed`, a candidate): the base at
 * what the unit's paths, `N` and the conditions whose states it holds need.
 */
const cutOwnFeed = (c: Cut, N: Match[]): Match[] =>
    cutFeedAt(c, cutSeed(c.host, [N, ...cutHeld(c).map(([, ns]) => ns)]));

/** The cut after the next condition, in the state `restored` (`Cut.next`). */
export const cutNext = (c: Cut, ns: Match[], restored: Match[] | undefined): Cut =>
    ({ ...c, holders: c.holders.slice(1), states: [...c.states, [(c.holders[0] ?? ["", []])[0], ns, restored]] });

/* ---------------- Grants (jinaga-spec#165, T18) ---------------- */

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
export const beforeIn = (L: Match[], m: Match): Match[] => {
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

/** The match `m`, naming each of `gs` in a path condition (`Match.withGrants`): only `needed` reads it. */
const withGrants = (m: Match, gs: Match[]): Match => ({
    unknown: m.unknown,
    conditions: [...m.conditions, ...gs.map((p): Condition => ({ type: "path", rolesLeft: [], labelRight: p.unknown.name, rolesRight: [] } as any))],
});

/**
 * Where an excluding feed is cut (`Cutting`): at the whole feed so far, as
 * written; at what its condition depends on; at what its condition's own
 * paths need (a candidate, jinaga-spec#165 T16); or at what it depends on and
 * at the host's grants written before it (cut G, T18b).
 */
export type Cutting = "written" | "dependent" | "own" | { grant: GrantCtx };

/** The excluding feed at `ns` before its level (`cutAt`). */
const cutAt = (dep: Cutting, c: Cut, Q: Match[], ns: Match[]): Match[] =>
    dep === "written" ? Q : dep === "own" ? cutOwnFeed(c, ns) : cutFeed(c);

/** What the cut of the unit `m`, after `before`, is taken at (`Cutting.hostOf`). */
export const hostOfCut = (dep: Cutting, before: Match[], m: Match): Match =>
    typeof dep === "object" ? withGrants(m, grants(dep.grant, [...before, m], m)) : m;

/** The matches before a unit, each as its cut is taken at (`Cutting.hostsOf`). */
export const hostsOfCut = (dep: Cutting, L: Match[]): Match[] => L.map((x, i) => hostOfCut(dep, L.slice(0, i), x));

/*
 * The walk (`levelWalk`, `negWalk`, `projectionWalk`, JinagaSpec/Walk.lean):
 * `levelFeeds`, `negFeeds` and `projectionFeeds`, yielding only the feeds that
 * walk a successor edge, lazily, and entering a branch only when it yields one
 * (`levelWalk_ne_nil`, `negWalk_ne_nil`). `k` walks what follows, and `kg`
 * says whether it can add a feed that walks one. It makes the feeds in the
 * same order (`walkFeeds_eq`).
 *
 * `dependent` says where an excluding feed is cut (`Cutting`, jinaga-spec#156).
 * With "own" (`ownFeeds`, jinaga-spec#165 T16, a candidate), it is cut at what
 * its condition's own paths need (`cutOwnFeed`). With "dependent"
 * (`dependentFeeds`), it is cut at what its condition depends on: the level's
 * context `X` (a child specification's parent feed whole, or the excluding
 * feed a restoration goes on from), the matches before the unit that it needs
 * (`needed`) with every condition's state, the unit's matches, and the states
 * of the unit's conditions written on a match the condition's depends on (`priorMatches`).
 * Without it, at the feed so far, as written: reads (`buildFeeds`, until
 * jinaga-spec#156 moves them) and writings (`writtenFeeds`, a rule's), as
 * jinaga.js does.
 */
type Walk = (feed: Match[]) => Generator<Match[][]>;

/**
 * How many partial feeds the walk has built: one at each match of a level,
 * at each negative condition it visits (the excluding feed), and at each
 * filtered branch it enters. The feed vectors pin it (`built`).
 */
export const counter = { built: 0 };

/*
 * The walk is run for several cuts at once (`deps`), yielding, at each place,
 * each cut's feed there: only the excluding feeds and their contexts (`Xs`)
 * differ between cuts, and whether a branch is entered reads neither, so the
 * places line up (`levelFeeds_length`). A feed is yielded when the first
 * cut's walks a successor edge. With one cut it is the walk of that cut
 * (`walk`); with cut G and the dependent cut, each feed of cut G beside the
 * dependent cut's at its place (`grantPairs`).
 */
function* levelWalk(deps: Cutting[], k: Walk, kg: boolean, Xs: Match[][], P: Match[], before: Match[], matches: Match[]): Generator<Match[][]> {
    if (matches.length === 0) { yield* k(P); return; }
    const [m, ...rest] = matches;
    counter.built++;
    const cuts = deps.map((dependent, i): Cut => {
        const hosts = hostsOfCut(dependent, before);
        const baseOf = (seed: Match): Match[] => {
            const keep = needed(seed, hosts).flatMap(h => declaredMatches([h]));
            return [...Xs[i], ...P.filter(x => keep.includes(x.unknown.name)), ...level([m])];
        };
        return { holders: holdersOf([m]), states: [], host: hostOfCut(dependent, before, m), baseOf };
    });
    yield* negWalk(deps, Q => levelWalk(deps, k, kg, Xs, Q, [...before, m], rest), kg || deepWalks(rest), cuts, [...P, ...level([m])], negativesOf([m]));
}

function* negWalk(deps: Cutting[], k: Walk, kg: boolean, cs: Cut[], Q: Match[], negs: Match[][]): Generator<Match[][]> {
    if (negs.length === 0) { yield* k(Q); return; }
    const [ns, ...rest] = negs;
    const after = kg || rest.some(deepWalks);
    const lvl = level(ns);
    const Es = deps.map((dependent, i) => [...cutAt(dependent, cs[i], Q, ns), ...lvl]);
    const R = [...Q, ...lvl];
    counter.built++;
    if (walksSuccessor(Es[0])) yield Es;
    if (walksSuccessor(Q) || after) {
        counter.built++;
        yield* negWalk(deps, k, kg, cs.map(c => cutNext(c, ns, undefined)), addLast({ type: "existential", exists: false, matches: lvl }, Q), rest);
    }
    for (const canceller of negativesOf(ns))
        if (walksSuccessor(R) || after || deepWalks(canceller))
            yield* levelWalk(deps, Q2 => negWalk(deps, k, kg, cs.map(c => cutNext(c, ns, Q2.slice(Q.length))), Q2, rest), after, Es, R, [], canceller);
}

/**
 * A positive feed, if it walks a successor edge, then the walk of each child
 * specification after it that yields a feed, each going on to the child's own
 * projection. An excluding feed never reaches here, so it carries no child's
 * facts. A child's excluding feeds hold the parent feed whole.
 */
const projectionWalk = (deps: Cutting[], projection: Projection): Walk => function* (P) {
    if (walksSuccessor(P)) yield deps.map(() => P);
    for (const c of children(projection))
        if (walksSuccessor(P) || deepWalks(c.matches) || projectionGrows(c.projection))
            yield* levelWalk(deps, projectionWalk(deps, c.projection), projectionGrows(c.projection), deps.map(() => P), P, [], c.matches);
};

/** The partial feeds of a specification the walk builds for each of `deps`, place by place. */
const walkBy = (deps: Cutting[], specification: Specification): Generator<Match[][]> =>
    levelWalk(deps, projectionWalk(deps, specification.projection), projectionGrows(specification.projection),
        deps.map(() => []), [], [], specification.matches);

/** The partial feeds of a specification the walk builds: each one a feed (`walk`). */
export function* walk(dependent: Cutting, specification: Specification): Generator<Match[]> {
    for (const [F] of walkBy([dependent], specification)) yield F;
}

/**
 * Each feed of cut G of the form `t`, beside the feed the dependent cut takes
 * at the same place of the walk (`grantPairs`, JinagaSpec/Content.lean).
 */
export const grantPairsOf = (t: Specification): [Specification, Specification][] =>
    [...walkBy([{ grant: grantCtx(t) }, "dependent"], t)].map(([F, D]) => [asFeed(t.given, F), asFeed(t.given, D)]);

/** Matches as a feed of `given`: with the givens they use, and no projection. */
export const asFeed = (given: { label: Label }[], matches: Match[]): Specification => ({
    given: usedGivens(given, matches).map(g => ({ label: g.label, conditions: [] })),
    matches,
    projection: { type: "composite", components: [] }
});

/**
 * The feeds of a specification, with no check of its input, lazily, as the
 * walk yields them, whichever `Cutting` (`walkFeedsBy`).
 */
export function* walkFeedsBy(dependent: Cutting, specification: Specification): Generator<Specification> {
    for (const matches of walk(dependent, specification)) yield asFeed(specification.given, matches);
}

/** A specification's feeds, lazily, cut as written (`walkFeeds`): jinaga.js's `buildFeeds`. A read's feeds are `dependentFeedsOf` of its feed form (jinaga-spec#165 T15). */
export const walkFeeds = (specification: Specification): Generator<Specification> => walkFeedsBy("written", specification);

/** A read's feeds, with no check of its input (`walkFeeds`, `buildFeeds`). */
export const feedsOf = (specification: Specification): Specification[] => [...walkFeeds(specification)];

/**
 * The feeds of a writing, cut in the order it is written (`writtenFeeds`):
 * theorem 5 (`dependentFeeds_written`) relates them to `dependentFeedsOf`.
 */
export const writtenFeedsOf = (specification: Specification): Specification[] => [...walkFeedsBy("written", specification)];

/**
 * A read's feeds cut at what each condition depends on (`dependentFeeds`,
 * jinaga-spec#156), with no check of its input.
 */
export const dependentFeedsOf = (specification: Specification): Specification[] => [...walkFeedsBy("dependent", specification)];

/**
 * A read's feeds cut at what each condition's own paths need (`ownFeeds`,
 * jinaga-spec#165 T16): a candidate, not production. Checked on the feed
 * vectors.
 */
export const ownFeedsOf = (specification: Specification): Specification[] => [...walkFeedsBy("own", specification)];

/*
 * Canonical placement (`Specification.place`, JinagaSpec/Place.lean,
 * jinaga-spec#156 option B). Every existential condition, negative or
 * positive, at every level, moves to the last match of its level that it
 * names, in the order written, or to the first if it names none. Which match
 * it was written on is never read, so every placement of a level's conditions
 * is placed alike up to the order of the conditions on a match; the same feed
 * keys, as sets, on the vectors (not proved).
 */

/** Where a condition goes among the matches of its level (`hostOf`). */
const hostOf = (ms: Match[], c: Condition): number => {
    const named = freeLabels(c);
    return ms.reduce((h, m, i) => named.includes(m.unknown.name) ? i : h, 0);
};

/** Each existential condition of the level moved to its host (`rehost`). */
const rehost = (ms: Match[]): Match[] => {
    const cs = ms.flatMap(m => m.conditions.filter(c => !isPath(c)));
    return ms.map((m, i) => ({ unknown: m.unknown, conditions: [...m.conditions.filter(isPath), ...cs.filter(c => hostOf(ms, c) === i)] }));
};

/** Each match with the matches of its existential conditions placed (`placeIn`). */
const placeIn = (ms: Match[]): Match[] =>
    ms.map(m => ({ unknown: m.unknown, conditions: m.conditions.map(c => isPath(c) ? c : { ...c, matches: placeLevel(c.matches) }) }));

/** A level placed, at every depth (`placeLevel`). */
export const placeLevel = (ms: Match[]): Match[] => rehost(placeIn(ms));

const placeProjection = (p: Projection): Projection => p.type !== "composite" ? p : {
    type: "composite",
    components: p.components.map(c => c.type === "specification" ? { ...c, matches: placeLevel(c.matches), projection: placeProjection(c.projection) } : c)
};

/** The specification placed (`Specification.place`). */
export const place = (s: Specification): Specification =>
    ({ given: s.given, matches: placeLevel(s.matches), projection: placeProjection(s.projection) });

/**
 * The feeds of option B (`placedFeeds`, jinaga-spec#156): placed, then cut at
 * what each condition depends on. Checked on the feed vectors; a read's and
 * a rule's feeds are cut from `placeGivens` instead (jinaga-spec#165 T15).
 */
export const placedFeedsOf = (specification: Specification): Specification[] => dependentFeedsOf(place(specification));

export function buildFeeds(specification: Specification): Specification[] {
    // The theorems assume every descendant is well formed (`isWellFormedDeep`).
    // jinaga.js's assertWellFormed does not look inside a child specification.
    if (!isWellFormed(specification as any))
        throw new Error("The specification is not well formed: a label is out of scope, redeclared, or reserved.");
    // The theorems are about a specification whose givens carry no conditions.
    // Conditions on givens are reduced to a match first (`reduceGivenConditions`),
    // and renamed after (jinaga/jinaga-spec#71).
    if (specification.given.some(g => (g.conditions ?? []).length > 0))
        throw new Error("Reduce the conditions on the givens first (reduceGivenConditions): feeds are built from a specification whose givens have none.");
    // Joining positive conditions into one level would bind a label that two
    // sibling conditions both declare twice, and a child specification's feeds
    // bind its parent's labels too. The theorems assume each descendant
    // declares each label once (`DistinctLabels`, JinagaSpec/Feeds.lean); the
    // renaming establishes it and reads the same (`withDistinctLabels_reads`,
    // jinaga/jinaga-spec#71).
    specification = withDistinctLabels(specification as any) as Specification;
    // No feed is a product of two chains (`ConnectedDescendants`,
    // JinagaSpec/Connected.lean, jinaga/jinaga-spec#55). Checked after renaming:
    // the check reads a label by name, so before it two declarations that share
    // one would count as one label (`two-chains-share-a-name`).
    if (!isConnectedDeep(specification as any))
        throw new Error("The specification is not connected: a feed, or a child specification, joins givens that nothing joins to each other, or a feed is joined only by a negative condition.");
    return feedsOf(specification);
}
