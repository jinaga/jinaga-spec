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
import { isConnectedDeep, isWellFormed, usedGivens } from "./well-formed.ts";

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
function flatten(matches: Match[]): Match[] {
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
const children = (projection: Projection): { matches: Match[]; projection: Projection }[] =>
    projection.type === "composite"
        ? projection.components.flatMap(c => c.type === "specification" ? [{ matches: c.matches, projection: c.projection }] : [])
        : [];

/** Some child specification, at any depth, can add a feed that walks a successor edge (`projectionGrows`). */
const projectionGrows = (projection: Projection): boolean =>
    children(projection).some(c => deepWalks(c.matches) || projectionGrows(c.projection));

/*
 * The walk (`levelWalk`, `negWalk`, `projectionWalk`, JinagaSpec/Walk.lean):
 * `levelFeeds`, `negFeeds` and `projectionFeeds`, yielding only the feeds that
 * walk a successor edge, lazily, and entering a branch only when it yields one
 * (`levelWalk_ne_nil`, `negWalk_ne_nil`). `k` walks what follows, and `kg`
 * says whether it can add a feed that walks a successor edge. It makes
 * `buildFeeds`' feeds in the same order (`walkFeeds_eq`).
 */
type Walk = (feed: Match[]) => Generator<Match[]>;

/**
 * How many partial feeds the walk has built: one at each match of a level,
 * at each negative condition it visits (the excluding feed), and at each
 * filtered branch it enters. The feed vectors pin it (`built`).
 */
export const counter = { built: 0 };

function* levelWalk(k: Walk, kg: boolean, P: Match[], matches: Match[]): Generator<Match[]> {
    if (matches.length === 0) { yield* k(P); return; }
    const [m, ...rest] = matches;
    counter.built++;
    yield* negWalk(Q => levelWalk(k, kg, Q, rest), kg || deepWalks(rest), [...P, ...level([m])], negativesOf([m]));
}

function* negWalk(k: Walk, kg: boolean, Q: Match[], negs: Match[][]): Generator<Match[]> {
    if (negs.length === 0) { yield* k(Q); return; }
    const [ns, ...rest] = negs;
    const after = kg || rest.some(deepWalks);
    const lvl = level(ns);
    const E = [...Q, ...lvl];
    counter.built++;
    if (walksSuccessor(E)) yield E;
    if (walksSuccessor(Q) || after) {
        counter.built++;
        yield* negWalk(k, kg, addLast({ type: "existential", exists: false, matches: lvl }, Q), rest);
    }
    for (const canceller of negativesOf(ns))
        if (walksSuccessor(E) || after || deepWalks(canceller))
            yield* levelWalk(Q2 => negWalk(k, kg, Q2, rest), after, E, canceller);
}

/**
 * A positive feed, if it walks a successor edge, then the walk of each child
 * specification after it that yields a feed, each going on to the child's own
 * projection. An excluding feed never reaches here, so it carries no child's
 * facts.
 */
const projectionWalk = (projection: Projection): Walk => function* (P) {
    if (walksSuccessor(P)) yield P;
    for (const c of children(projection))
        if (walksSuccessor(P) || deepWalks(c.matches) || projectionGrows(c.projection))
            yield* levelWalk(projectionWalk(c.projection), projectionGrows(c.projection), P, c.matches);
};

/** The partial feeds of a specification the walk builds: each one a feed (`walkFeeds`). */
export const walk = (specification: Specification): Generator<Match[]> =>
    levelWalk(projectionWalk(specification.projection), projectionGrows(specification.projection), [], specification.matches);

/** Matches as a feed of `given`: with the givens they use, and no projection. */
export const asFeed = (given: { label: Label }[], matches: Match[]): Specification => ({
    given: usedGivens(given, matches).map(g => ({ label: g.label, conditions: [] })),
    matches,
    projection: { type: "composite", components: [] }
});

/** The feeds of a specification, with no check of its input, lazily, as the walk yields them (`walkFeeds`). */
export function* walkFeeds(specification: Specification): Generator<Specification> {
    for (const matches of walk(specification)) yield asFeed(specification.given, matches);
}

/** The feeds of a specification, with no check of its input (`walkFeeds`, `buildFeeds`). */
export const feedsOf = (specification: Specification): Specification[] => [...walkFeeds(specification)];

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
