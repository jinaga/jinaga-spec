// A reference port of the content store in JinagaSpec/Content.lean: the
// replicator's write and read endpoints, over a policy the caller supplies.
// It is a template for a replicator's implementation, and what
// run-content-vectors.ts runs the content vectors against. The proved
// properties are SEC-1 to SEC-5 (JinagaSpec/Proofs/Content.lean).
//
// A reader may have a fact's content when (jinaga-spec#82):
//
// 1. the proof is consistent with the distribution rules: its specification
//    has at least one feed (`buildFeeds` of it renamed first, `feeds`,
//    ./content-proof.ts), and every feed has the skeleton (./skeleton.ts) of
//    some feed of some rule's share specification, and, with each of that
//    feed's givens given the fact of the feed's given at the same skeleton
//    fact (`assignmentOf`), the rule's user query yields the reader, or the
//    rule has none. Different
//    feeds may be covered by different rules; no feeds is refused.
// 2. the proof includes the fact: some result binds it to a projected label
//    whose skeleton fact is not an input, neither a given nor an alias of one
//    by its first path condition (`confirmsIncludes`, ./content-proof.ts).
//
// A read checks its proof itself: the givens' count, `isWellFormed`
// (./well-formed.ts, every child specification included) and
// `isConnectedDeep` for RR-1 (`Proof.bound`, `read_badRequest`), then
// `confirmsIncludes`, proved to be `Proof.includes` on every proof that passes
// (`confirmsIncludes_eq_includes`). RR-1 also refuses a proof with conditions
// on a given (`hasGivenConditions`): Lean's `Specification` has none, so no
// theorem covers one, and jinaga.js evaluates them, so ignoring them would
// serve a reader they exclude. A user query is checked the same way
// (`bound`, then `confirms`); one with conditions on a given is not bound, so
// it authorizes nothing. A save is a batch, stored only if it is fresh
// (`isFresh`, JinagaSpec/Content.lean), which the cache's invalidation needs
// (./content-cache.ts), and names no predecessor outside the store and the
// batch (`isClosed`), so the store holds every predecessor of each fact it
// holds (`Replicator.run_closed`).

import { confirms, confirmsIncludes, feeds, specificationFeeds } from "./content-proof.ts";
import { assignmentOf, skeletonOf, skeletonsEqual } from "./skeleton.ts";
import { isConnectedDeep, isWellFormed } from "./well-formed.ts";
import type { Specification } from "./well-formed.ts";

export type FactId = number;
export type User = number;

export interface Fact {
    id: FactId;
    type: string;
    predecessors: { role: string; id: FactId }[];
}

export interface Proof {
    specification: any;
    givens: FactId[];
}

export interface Policy {
    /** The hash of an object's bytes. */
    hash(bytes: string): string;
    /** The fact's content hash field, or undefined if its type is not content-bearing (MD-1). */
    contentHash(fact: Fact): string | undefined;
    /** The object meets the declared constraints (MD-2). */
    fits(fact: Fact, bytes: string): boolean;
    /** The authorization rules let the user create the fact (RW-4). */
    mayCreate(user: User, store: Fact[], fact: Fact): boolean;
    /** The distribution rules (RR-3). */
    rules: Rule[];
}

/**
 * A distribution rule, `share(share).with(user)`: the feeds of the share
 * specification may be read by the users its user query projects, run with
 * the same givens. A rule with no user query (`null`) shares with everyone.
 */
export interface Rule {
    share: any;
    user: any | null;
}

export type Code =
    | "ok" | "stored" | "already_stored" | "bad_request" | "unauthenticated"
    | "forbidden" | "not_uploaded" | "fact_missing" | "too_large" | "unprocessable" | "undecided";

export interface Response { status: number; code: Code; bytes?: string }

const status: Record<Code, number> = {
    ok: 200, stored: 201, already_stored: 200, bad_request: 400, unauthenticated: 401,
    forbidden: 403, not_uploaded: 404, fact_missing: 404, too_large: 413, unprocessable: 422, undecided: 409
};
export const respond = (code: Code, bytes?: string): Response =>
    bytes === undefined ? { status: status[code], code } : { status: status[code], code, bytes };

/**
 * Some given carries conditions. A child specification has its parent's givens
 * (`descendants`, ./well-formed.ts), so this covers every depth.
 */
export const hasGivenConditions = (specification: Specification): boolean =>
    specification.given.some(g => (g.conditions ?? []).length > 0);

/**
 * Every given is bound, no given carries conditions, every descendant is
 * well formed, and the specification is connected (RR-1, `Proof.bound`).
 * Lean's `Specification` cannot express
 * conditions on a given, so `bound` refuses them rather than ignore them; a
 * later extension could reduce them to a match instead (`reduceGivenConditions`,
 * proved to keep what a replica reads by `read_reduceGivenConditions`).
 */
export const bound = (proof: Proof): boolean =>
    proof.givens.length === proof.specification.given.length && !hasGivenConditions(proof.specification) &&
    isWellFormed(proof.specification) && isConnectedDeep(proof.specification);

/**
 * The ways the rule may cover the feed: each feed of its share specification
 * whose skeleton equals the feed's, with the assignment of the feed's given
 * facts to that feed's givens the equal skeletons fix (`Rule.matchesOf`).
 */
export function matchesOf(rule: Rule, feed: Proof): [any, [number, FactId][]][] {
    const t = skeletonOf(feed.specification);
    return specificationFeeds(rule.share).flatMap(f => {
        const s = skeletonOf(f);
        const a = skeletonsEqual(s, t) ? assignmentOf(feed.givens, s, t) : undefined;
        return a === undefined ? [] : [[f, a] as [any, [number, FactId][]]];
    });
}

/**
 * The rule's user query, run with the facts the assignment gives the share
 * specification's givens, matched to the rule feed's givens by name; none if
 * the rule has no user query, or the assignment misses a given (`Rule.userProof`).
 */
export function userProof(rule: Rule, ruleFeed: any, a: [number, FactId][]): Proof | undefined {
    if (rule.user === null) return undefined;
    const givens: FactId[] = [];
    for (const l of rule.share.given) {
        const i = ruleFeed.given.findIndex((g: any) => g.label.name === l.label.name);
        const x = i === -1 ? undefined : a.find(([j]) => j === i)?.[1];
        if (x === undefined) return undefined;
        givens.push(x);
    }
    return { specification: rule.user, givens };
}

/** The user queries that may cover one of the proof's feeds, with their givens (`Policy.userProofs`). */
export const userProofs = (rules: Rule[], proof: Proof): Proof[] =>
    feeds(proof).flatMap(f => rules.flatMap(r => matchesOf(r, f).flatMap(([g, a]) => {
        const q = userProof(r, g, a);
        return q === undefined ? [] : [q];
    })));

/** Some feed of the rule's share specification has the feed's skeleton (`Rule.shares`). Reads no store. */
export const shares = (rule: Rule, feed: any): boolean =>
    specificationFeeds(rule.share).some(f => skeletonsEqual(skeletonOf(f), skeletonOf(feed)));

/** No stored fact has the id of a fact of the batch, or names one as a predecessor (`isFresh`). */
export const isFresh = (store: Fact[], batch: Fact[]): boolean =>
    batch.every(b => store.every(x => x.id !== b.id && x.predecessors.every(p => p.id !== b.id)));

/** Every predecessor a fact of the batch names is in the store or the batch (`isClosed`). */
export const isClosed = (store: Fact[], batch: Fact[]): boolean =>
    batch.every(b => b.predecessors.every(p => [...store, ...batch].some(x => x.id === p.id)));

/** A save stores the batch only if it is fresh and closed (`Graph.accepts`). */
export const accepts = (store: Fact[], batch: Fact[]): boolean => isFresh(store, batch) && isClosed(store, batch);

export class ContentStore {
    readonly store: Fact[] = [];
    /** Objects by content key, never by content hash (ST-1). */
    readonly objects = new Map<FactId, string>();

    constructor(protected readonly policy: Policy) {}

    /** Store the batch if it is fresh and closed; otherwise leave the store as it is. */
    save(batch: Fact[]) {
        if (accepts(this.store, batch)) this.store.push(...batch);
    }

    /**
     * The rule covers the feed for the user: for some match, the rule shares
     * with everyone, or its user query is bound and yields the user (`Rule.covers`).
     */
    covers(rule: Rule, user: User, feed: Proof): boolean {
        return matchesOf(rule, feed).some(([f, a]) => {
            if (rule.user === null) return true;
            const q = userProof(rule, f, a);
            return q !== undefined && bound(q) && confirms(q.specification, q.givens, this.store, user);
        });
    }

    /** The proof has a feed, and some rule covers each one (`Policy.distributes`). */
    distributes(user: User, proof: Proof): boolean {
        const fs = feeds(proof);
        return fs.length > 0 && fs.every(f => this.policy.rules.some(r => this.covers(r, user, f)));
    }

    /**
     * Reactive (RR-6, `Policy.reactive`): the rules do not let the user run the
     * proof now, but it has a feed, and every feed has the skeleton of some
     * rule's feed. Derived from the same rules as admission, never from objects.
     */
    reactive(user: User, proof: Proof): boolean {
        const fs = feeds(proof);
        return !this.distributes(user, proof) && fs.length > 0 &&
            fs.every(f => this.policy.rules.some(r => shares(r, f.specification)));
    }

    /** The rules let the user read `key` with the bound proof: what `read` asks. */
    protected admits(user: User, key: FactId, proof: Proof): boolean {
        return this.distributes(user, proof) && confirmsIncludes(proof.specification, proof.givens, this.store, key);
    }

    /** `PUT /content/{key}`. */
    write(user: User | null, key: FactId, bytes: string): Response {
        const P = this.policy;
        if (user === null) return respond("unauthenticated");
        const fact = this.store.find(f => f.id === key);
        if (fact === undefined) return respond("fact_missing");
        // The writer is checked before anything about the fact or its object is answered.
        if (!P.mayCreate(user, this.store, fact)) return respond("forbidden");
        const hash = P.contentHash(fact);
        if (hash === undefined) return respond("unprocessable");
        // The constraints before the hash: an oversized stream is aborted before its hash is known (RW-6).
        if (!P.fits(fact, bytes)) return respond("too_large");
        if (P.hash(bytes) !== hash) return respond("unprocessable");
        if (this.objects.has(key)) return respond("already_stored");
        this.objects.set(key, bytes);
        return respond("stored");
    }

    /** `POST /content/{key}/read`. */
    read(user: User | null, key: FactId, proof: Proof): Response {
        if (user === null) return respond("unauthenticated");
        if (!bound(proof)) return respond("bad_request");
        // Checked before the object is looked up, so the answer to a reader the
        // rules do not admit does not depend on what is stored (RR-5).
        if (!this.admits(user, key, proof)) return respond("forbidden");
        const bytes = this.objects.get(key);
        return bytes === undefined ? respond("not_uploaded") : respond("ok", bytes);
    }
}
