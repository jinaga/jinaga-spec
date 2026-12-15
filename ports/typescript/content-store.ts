// A reference port of the content store in JinagaSpec/Content.lean: the
// replicator's write and read endpoints, over a policy the caller supplies.
// It is a template for a replicator's implementation, and what
// run-content-vectors.ts runs the content vectors against. The proved
// properties are T4 (`read_returned`), T5 (`admits_erase`), T7 for content
// (`content_own`) and SEC-2 to SEC-5 (JinagaSpec/Proofs/Content.lean,
// JinagaSpec/Proofs/Projections.lean, JinagaSpec/Proofs/Serve.lean).
//
// A reader may have a fact's content when some rule returns it
// (jinaga-spec#88, `Policy.admits`):
//
// 1. some descendant of the proof's specification (itself, or a child
//    specification with its parent's matches) has the canonical form of some
//    descendant of a rule's share specification (`correspondences`,
//    ./canonical.ts): the same facts, conditions and tuple, whatever the
//    labels, their order, or an alias merged by hand;
// 2. under the assignment of the proof's given facts to the rule's givens
//    that correspondence fixes, the rule's user query yields the reader, or
//    the rule has none (`names`); and
// 3. under that assignment, the rule descendant's own matches have a
//    solution, every condition applied, that binds one of its unknowns to the
//    key (`keyProof`, checked with `confirms`).
//
// Not an ancestor of such a fact, nor a given, nor a fact bound only inside a
// condition. A proof no rule matches is refused, whatever its feeds; the
// proof's own projection plays no part (T5).
//
// A read checks its proof itself: the givens' count, `isWellFormed`
// (./well-formed.ts, every child specification included), `isRootedDeep`,
// `isConnectedEach` of the placed form, every feed joined and the givens
// named once, for RR-1
// (`Proof.bound`, `isBindable`, `read_badRequest`). RR-1 also
// refuses a proof with conditions on a given (`hasGivenConditions`): Lean's
// `Specification` has none, so no theorem covers one, and jinaga.js evaluates
// them, so ignoring them would serve a reader they exclude. A user query is
// checked with `runnable` (well formed, connected and rooted as written; it is
// never cut into feeds), then `confirms`; one that is not runnable
// authorizes nothing. A rule's descendant is checked only by `isKeyRunnable`,
// its key specification well formed, not connected: the read evaluates it and
// never serves it as feeds, and the order its matches are written in, which
// decides whether its feeds are joined, is not part of its meaning
// (`returns_indistinguishable`, jinaga-spec#94). A policy is checked once,
// when it is loaded (`checkPolicy`, `loadPolicy`, jinaga-spec#101); the
// handlers still check what they run, since they run on any policy.
//
// The fact read (./fact-read.ts) still decides by feeds: every feed of the
// proof has the canonical form of a rule's feed, tuple included, under whose
// assignment the rule names the reader (`distributes`). A read and a rule are
// cut alike (jinaga-spec#165 T15): placed onto their givens, renamed apart,
// collapsed (`feedForm`, ./content-proof.ts), and cut at what each condition
// depends on. A rule keeps each feed of its cut that is joined (`ruleFeeds`),
// one of each class kept when the policy is loaded (`established`,
// jinaga-spec#134).
//
// A save stores the facts of the batch the store does not hold, each once
// (`newIn`, JinagaSpec/Content.lean), if they name no predecessor outside the
// store and themselves (`isClosed`) and collide with no fact (`isIdsUnique`).
// So the store holds every predecessor of each fact it holds
// (`Replicator.run_closed`), and what a save adds is fresh, which the cache's
// invalidation needs (./content-cache.ts).

import { bindGivens, confirms, evalMatches, feedForm, feeds, lazyFeeds, specificationFeeds } from "./content-proof.ts";
import type { Env } from "./content-proof.ts";
import { assignment, correspondences, usedGiven } from "./canonical.ts";
import { candidates, establish, lazyRequest, requestCorrespondences } from "./established.ts";
import { descendants, givensNamedOnce, isConnectedEach, isJoined, isWellFormed } from "./well-formed.ts";
import { withDistinctLabels } from "./distinct-labels.ts";
import { isGrantsBefore, isGrantsOutside } from "./grant.ts";
import { isRootedDeep } from "./writings.ts";
import { placeGivens } from "./place-givens.ts";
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
 * A distribution rule, `share(share).with(user)`: the share specification may
 * be read by the users its user query projects, run with the same givens. A
 * rule with no user query (`null`) shares with everyone.
 */
export interface Rule {
    share: any;
    user: any | null;
}

export type Code =
    | "ok" | "stored" | "already_stored" | "bad_request" | "unauthenticated"
    | "forbidden" | "not_uploaded" | "fact_missing" | "too_large" | "unprocessable" | "undecided";

/**
 * A reader: a user, or `null` for an anonymous reader, with no token
 * (jinaga-spec#118). Only a rule with no user query names an anonymous reader.
 */
export type Reader = User | null;

/** A 401 carries the challenge `WWW-Authenticate: Bearer` (jinaga-spec#118). */
export interface Response { status: number; code: Code; bytes?: string; wwwAuthenticate?: "Bearer" }

/** A feed request's answer (`FeedResponse`, JinagaSpec/Serve.lean). */
export type FeedResponse =
    | { status: 200; code: "ok"; tuples: FactId[][] }
    | { status: 400; code: "bad_request" }
    | { status: 401; code: "unauthenticated"; wwwAuthenticate: "Bearer" }
    | { status: 403; code: "forbidden" };

/** A refusal: 401, with the challenge, to an anonymous reader, and 403 to a user (`refused`). */
export const refused = (user: Reader): { status: 401; code: "unauthenticated"; wwwAuthenticate: "Bearer" } | { status: 403; code: "forbidden" } =>
    user === null ? { status: 401, code: "unauthenticated", wwwAuthenticate: "Bearer" } : { status: 403, code: "forbidden" };

const status: Record<Code, number> = {
    ok: 200, stored: 201, already_stored: 200, bad_request: 400, unauthenticated: 401,
    forbidden: 403, not_uploaded: 404, fact_missing: 404, too_large: 413, unprocessable: 422, undecided: 409
};
export const respond = (code: Code, bytes?: string): Response =>
    code === "unauthenticated" ? { status: 401, code, wwwAuthenticate: "Bearer" }
    : bytes === undefined ? { status: status[code], code } : { status: status[code], code, bytes };

/**
 * The proof has a feed, and `check` admits each one (`Policy.shares`,
 * `Policy.distributes`), read lazily: the feeds are built and checked in
 * turn, and the first one refused refuses the proof, before any feed after
 * it is built (jinaga-spec#144).
 */
export function everyFeed(proof: Proof, check: (feed: Proof) => boolean): boolean {
    let some = false;
    for (const f of lazyFeeds(proof)) {
        if (!check(f)) return false;
        some = true;
    }
    return some;
}

/**
 * Some given carries conditions. A child specification has its parent's givens
 * (`descendants`, ./well-formed.ts), so this covers every depth.
 */
export const hasGivenConditions = (specification: Specification): boolean =>
    specification.given.some(g => (g.conditions ?? []).length > 0);

/**
 * What the feed endpoint checks of a feed (`Specification.isFeedBindable`): every
 * descendant well formed; placed onto its givens (the form its feeds are cut
 * from), the whole connected; every match at any depth with a path
 * condition; every feed of its feed form joined (jinaga-spec#165 T15b), a
 * feed that carries a grant included (T18b); no two givens sharing a name
 * (`givensNamedOnce`); and, of its feed form, each grant written before what
 * it grants (`isGrantsBefore`) and none as a positive condition on its host
 * (`isGrantsOutside`). The placed form is then well formed and rooted too
 * (jinaga-spec#165 T15a), so it is not checked again.
 */
export const isFeedBindable = (s: Specification): boolean => {
    if (!(isWellFormed(s) && isConnectedEach(placeGivens(s)) && isRootedDeep(s))) return false;
    const form = withDistinctLabels(feedForm(s)) as any;
    return specificationFeeds(feedForm(s)).every(f => isJoined(f)) && givensNamedOnce(s) && isGrantsBefore(form) && isGrantsOutside(form);
};

/**
 * What binding a read checks (`Specification.isBindable`): the read passes the
 * feed endpoint's check, and so does each of its feeds, so a bound read never
 * has a feed that endpoint refuses (`Replicator.feed_of_bound`).
 */
export const isBindable = (s: Specification): boolean =>
    isFeedBindable(s) && specificationFeeds(feedForm(s)).every(isFeedBindable);

/**
 * What a user query is checked for before it is run
 * (`Specification.isRunnable`): every descendant well formed, connected and
 * rooted, as written. A user query is run, never cut into feeds.
 */
export const isRunnable = (s: Specification): boolean => isWellFormed(s) && isConnectedEach(s) && isRootedDeep(s);

/** A user query with facts for its givens, runnable (`Proof.runnable`). */
export const runnable = (proof: Proof): boolean =>
    proof.givens.length === proof.specification.given.length && !hasGivenConditions(proof.specification) &&
    isRunnable(proof.specification);

/**
 * Every given is bound, no given carries conditions, and the specification
 * is bindable (RR-1, `Proof.bound`, `isBindable`; `isRootedDeep`, jinaga-spec#101).
 * Lean's `Specification` cannot express
 * conditions on a given, so `bound` refuses them rather than ignore them; a
 * later extension could reduce them to a match instead (`reduceGivenConditions`,
 * proved to keep what a replica reads by `read_reduceGivenConditions`).
 */
export const bound = (proof: Proof): boolean =>
    proof.givens.length === proof.specification.given.length && !hasGivenConditions(proof.specification) &&
    isBindable(proof.specification);

/** A feed with facts for its givens, which the feed endpoint serves (`Proof.feedBound`). */
export const feedBound = (proof: Proof): boolean =>
    proof.givens.length === proof.specification.given.length && !hasGivenConditions(proof.specification) &&
    isFeedBindable(proof.specification);

/**
 * The rule's user query, run with the facts `a` gives the share
 * specification's givens, by name; none if the rule has no user query, or `a`
 * leaves one of them unbound (`Rule.userProof`).
 */
export function userProof(rule: Rule, a: Env): Proof | undefined {
    if (rule.user === null) return undefined;
    const givens: FactId[] = [];
    for (const l of rule.share.given) {
        const x = a.get(l.label.name);
        if (x === undefined) return undefined;
        givens.push(x);
    }
    return { specification: rule.user, givens };
}

/**
 * The rule's share specification can be cut (`Rule.isCuttable`,
 * jinaga-spec#165 T15): every descendant is well formed and every match at
 * any depth has a path condition, the loader's first two checks. Placed onto
 * its givens it is then too (jinaga-spec#165 T15a).
 */
export const isCuttable = (rule: Rule): boolean => isWellFormed(rule.share) && isRootedDeep(rule.share);

/** Each rule's cut, feeds and established feeds, computed once per rule object: a constant of the policy. */
const cutOf = new WeakMap<Rule, Specification[]>(), feedsOfRule = new WeakMap<Rule, Specification[]>(),
    establishedOf = new WeakMap<Rule, Specification[]>();

/**
 * Every feed of the rule (`Rule.cut`): its share specification's feed form
 * cut G, products included; none when it cannot be cut. What `tupled` reads.
 */
export const cut = (rule: Rule): Specification[] => {
    let fs = cutOf.get(rule);
    if (!fs) cutOf.set(rule, fs = isCuttable(rule) ? specificationFeeds(feedForm(rule.share)) : []);
    return fs;
};

/** The rule's feeds (`Rule.feeds`): its cut, each feed kept when it is joined. */
export const ruleFeeds = (rule: Rule): Specification[] => {
    let fs = feedsOfRule.get(rule);
    if (!fs) feedsOfRule.set(rule, fs = cut(rule).filter(f => isJoined(f)));
    return fs;
};

/**
 * The rule's established feeds (`Rule.established`, jinaga-spec#134): one
 * feed of each class, two being one class when they use the same
 * givens and are equivalent with each given paired with itself
 * (./established.ts). Computed once per rule, when the policy is loaded.
 */
export const established = (rule: Rule): Specification[] => {
    let fs = establishedOf.get(rule);
    if (!fs) establishedOf.set(rule, fs = establish(ruleFeeds(rule)));
    return fs;
};

/**
 * The ways the rule may cover the feed: for each established feed the
 * pre-checks leave (`candidates`) and each correspondence of the feed to it,
 * found by labelling its request (`requestCorrespondences`), every one, the
 * facts it gives that feed's givens (`Rule.assignments`). Only the assignments
 * some correspondence fixes are tried, never every one that matches by type
 * (jinaga/jinaga.js#477).
 */
export const assignments = (rule: Rule, feed: Proof): Env[] => {
    const r = lazyRequest(feed.specification);
    return candidates(established(rule), feed.specification, r).flatMap(f => requestCorrespondences(feed.specification, f, r())
        .map(gamma => assignment(gamma, bindGivens(feed.specification, feed.givens))));
};

/** Some established feed of the rule the pre-checks leave is one with the feed (`Rule.shares`). Reads no store. */
export const shares = (rule: Rule, feed: Specification): boolean => {
    const r = lazyRequest(feed);
    return candidates(established(rule), feed, r).some(f => requestCorrespondences(feed, f, r()).length > 0);
};

/** What the content read runs of a rule's descendant: its matches, projecting every unknown (`Specification.keySpec`). */
export const keySpec = (d: Specification): Specification => ({
    given: usedGiven(d).map(label => ({ label, conditions: [] })),
    matches: d.matches,
    projection: { type: "composite", components: d.matches.map(m => ({ type: "fact", name: m.unknown.name, label: m.unknown.name } as any)) }
});

/**
 * The check on a rule's descendant before the content read runs it: its key
 * specification is well formed (`Specification.isKeyRunnable`). Invariant
 * under writing the matches in any order the scope allows, the conditions in
 * any order, and the unknowns under any legal names. A rule `checkRule`
 * accepts has every descendant well formed, which asks more.
 */
export const isKeyRunnable = (d: Specification): boolean => isWellFormed(keySpec(d));

/** Why a loader refuses a rule (`RuleRefusal`). */
export type RuleRefusal = "notWellFormed" | "notRooted" | "userNotBound" | "grantAfter" | "grantInside";

/**
 * The rule's user query, if any, is one `bound` passes with the share
 * specification's givens (`Rule.userBound`): otherwise it counts for nothing,
 * and the rule names nobody.
 */
export const userBound = (rule: Rule): boolean =>
    rule.user === null || runnable({ specification: rule.user, givens: rule.share.given.map(() => 0) } as Proof);

/**
 * The loader's check of a rule (`Rule.check`, jinaga-spec#101): the first
 * refusal, in the order a loader runs them; or null. `Rule.check_eq_none`
 * proves it accepts exactly the rules whose share specification's
 * descendants are well formed and rooted, whose user query is bound, and
 * whose share's feed form writes each grant before what it grants and none
 * as a positive condition on its host (jinaga-spec#165 T18b); T6 on the
 * content read assumes the first two. No check refuses a rule for its size
 * (jinaga-spec#113, #134).
 */
export function checkRule(rule: Rule): RuleRefusal | null {
    // Conditions on a given, which Lean's `Specification` cannot express, are
    // refused here as `bound` refuses them in a proof.
    if (!isWellFormed(rule.share) || hasGivenConditions(rule.share)) return "notWellFormed";
    if (!isRootedDeep(rule.share)) return "notRooted";
    if (!userBound(rule)) return "userNotBound";
    const form = withDistinctLabels(feedForm(rule.share)) as any;
    if (!isGrantsBefore(form)) return "grantAfter";
    if (!isGrantsOutside(form)) return "grantInside";
    return null;
}

/** The first rule the loader refuses, by index, and why; null if the policy loads (`Policy.check`). */
export function checkPolicy(rules: Rule[]): { rule: number; refusal: RuleRefusal } | null {
    for (let i = 0; i < rules.length; i++) {
        const refusal = checkRule(rules[i]);
        if (refusal !== null) return { rule: i, refusal };
    }
    return null;
}

/**
 * Load a policy, as a replicator does once at startup: refuse it, naming the
 * rule and why, if `checkPolicy` refuses a rule. The handlers below run on any
 * policy, as `Replicator.read` does; the theorems that assume a valid policy
 * (`admits_local`, `read_local`) cover only one loaded this way.
 */
export function loadPolicy(policy: Policy): Policy {
    const refused = checkPolicy(policy.rules);
    if (refused !== null)
        throw new Error(`Distribution rule ${refused.rule} is refused: ${refused.refusal}.`);
    return policy;
}

/** `keySpec(d)`, run with the facts `a` gives its givens; none if `a` leaves one unbound (`Specification.keyProof`). */
export function keyProof(d: Specification, a: Env): Proof | undefined {
    const givens: FactId[] = [];
    for (const l of usedGiven(d)) {
        const x = a.get(l.name);
        if (x === undefined) return undefined;
        givens.push(x);
    }
    return { specification: keySpec(d), givens };
}

/**
 * The ways the rule's share specification matches the proof: for each
 * descendant of the proof's specification, each descendant of the share
 * specification, and each correspondence of the one to the other, the rule's
 * descendant and the facts that correspondence gives its givens
 * (`Rule.contentMatches`).
 */
export const contentMatches = (rule: Rule, proof: Proof): [Specification, Env][] =>
    descendants(proof.specification).flatMap(d => descendants(rule.share).flatMap(d2 =>
        correspondences(d, d2).map(gamma => [d2, assignment(gamma, bindGivens(d, proof.givens))] as [Specification, Env])));

/** The user queries the content decision runs: for each rule and each way it matches the proof (`Policy.userProofs`). */
export const userProofs = (rules: Rule[], proof: Proof): Proof[] =>
    rules.flatMap(r => contentMatches(r, proof).flatMap(([, a]) => { const q = userProof(r, a); return q ? [q] : []; }));

/** The rules' own specifications the content decision runs (`Policy.keyProofs`). */
export const keyProofs = (rules: Rule[], proof: Proof): Proof[] =>
    rules.flatMap(r => contentMatches(r, proof).flatMap(([d, a]) => { const q = keyProof(d, a); return q ? [q] : []; }));

/**
 * No stored fact has the id of a fact of the batch, or names one as a
 * predecessor (`isFresh`). A save does not check it: what it stores is fresh
 * on every store a history builds (`Replicator.save_fresh`).
 */
export const isFresh = (store: Fact[], batch: Fact[]): boolean =>
    batch.every(b => store.every(x => x.id !== b.id && x.predecessors.every(p => p.id !== b.id)));

/** Every predecessor a fact of the batch names is in the store or the batch (`isClosed`). */
export const isClosed = (store: Fact[], batch: Fact[]): boolean =>
    batch.every(b => b.predecessors.every(p => [...store, ...batch].some(x => x.id === p.id)));

/** The same fact: its id, type and predecessors, in order (`DecidableEq Fact`). */
export const sameFact = (a: Fact, b: Fact): boolean =>
    a.id === b.id && a.type === b.type && a.predecessors.length === b.predecessors.length &&
    a.predecessors.every((p, i) => p.role === b.predecessors[i].role && p.id === b.predecessors[i].id);

/**
 * The facts of the batch a save stores: each fact the store does not hold,
 * once, in the order of the batch (`Graph.newIn`). jinaga.js's
 * `MemoryStore.save` skips a fact it holds or has seen earlier in the batch.
 */
export const newIn = (store: Fact[], batch: Fact[]): Fact[] => {
    const kept = batch.filter(b => !store.some(x => sameFact(x, b)));
    return kept.filter((b, i) => kept.findIndex(x => sameFact(x, b)) === i);
};

/**
 * No fact of the store or the batch other than a fact of the batch has its
 * id (`isIdsUnique`): two different facts with one id are a collision.
 */
export const isIdsUnique = (store: Fact[], batch: Fact[]): boolean =>
    batch.every(b => [...store, ...batch].every(x => x.id !== b.id || sameFact(x, b)));

/**
 * A save stores the new facts only if each predecessor they name is stored or
 * among them, and none collides with a stored fact or another of them
 * (`Graph.accepts`): so the store holds each fact once
 * (`Replicator.run_nodup`), which the store-order theorems assume.
 */
export const accepts = (store: Fact[], fresh: Fact[]): boolean =>
    isClosed(store, fresh) && isIdsUnique(store, fresh);

export class ContentStore {
    readonly store: Fact[] = [];
    /** Objects by content key, never by content hash (ST-1). */
    readonly objects = new Map<FactId, string>();

    constructor(protected readonly policy: Policy) {}

    /** Store the facts of the batch the store does not hold, if it accepts them; otherwise nothing. */
    save(batch: Fact[]) {
        const fresh = newIn(this.store, batch);
        if (accepts(this.store, fresh)) this.store.push(...fresh);
    }

    /**
     * The rule, with its share specification's givens given the facts of
     * `a`, names the reader: it shares with everyone, or the reader is a user
     * its user query, runnable, yields (`Rule.names`). An anonymous reader is
     * named only by a rule with no user query.
     */
    names(rule: Rule, user: Reader, a: Env): boolean {
        if (rule.user === null) return true;
        const q = userProof(rule, a);
        return user !== null && q !== undefined && runnable(q) && confirms(q.specification, q.givens, this.store, user);
    }

    /** Some feed of the rule's share specification is one with the feed, and the rule names the reader under its assignment (`Rule.covers`). */
    covers(rule: Rule, user: Reader, feed: Proof): boolean {
        return assignments(rule, feed).some(a => this.names(rule, user, a));
    }

    /**
     * The facts tupled for the user (`Policy.Tupled`, JinagaSpec/Proofs/Serve.lean):
     * those of every tuple of a feed of a rule's cut (`cut`), run with givens
     * under which the rule names the user. The assignments tried give each
     * given a stored fact of its type. The user query is asked with
     * `confirms`, which is `Proof.yields` on a runnable query (`confirms_eq_yields`).
     */
    tupled(user: Reader): FactId[] {
        const out = new Set<FactId>();
        for (const rule of this.policy.rules) {
            let envs: Env[] = [new Map()];
            for (const l of [...rule.share.given].reverse())
                envs = envs.flatMap(e => this.store.filter(f => f.type === l.label.type).map(f => new Map(e).set(l.label.name, f.id)));
            const feeds = cut(rule);
            for (const a of envs) {
                const q = userProof(rule, a);
                if (rule.user !== null && !(user !== null && q !== undefined && confirms(q.specification, q.givens, this.store, user))) continue;
                for (const f of feeds)
                    for (const t of this.tuples({ specification: f, givens: f.given.map((l: any) => a.get(l.label.name)!) }))
                        t.forEach(x => out.add(x));
            }
        }
        return [...out];
    }

    /** Relevant(u, G) (`Policy.Relevant`): the facts tupled for the user, and their ancestors. */
    relevant(user: Reader): FactId[] {
        const out = new Set<FactId>(this.tupled(user));
        const todo = [...out];
        while (todo.length > 0) {
            const id = todo.pop();
            const f = this.store.find(x => x.id === id);
            for (const p of f?.predecessors ?? []) if (!out.has(p.id)) { out.add(p.id); todo.push(p.id); }
        }
        return [...out].sort((a, b) => a - b);
    }

    /** A feed's tuples: the facts each solution binds to its unknowns, in order (`Specification.tuples`). */
    tuples(feed: Proof): FactId[][] {
        const s = feed.specification;
        return evalMatches(this.store, bindGivens(s, feed.givens), s.matches)
            .map(e => s.matches.flatMap(m => e.get(m.unknown.name) ?? []));
    }

    /**
     * A page of the feed, run with its givens: 400 if it is not bound
     * (`feedBound`); 403 to every reader if no rule has a feed
     * one with it (`shares`, which reads no store); its tuples, if some rule
     * covers it for the reader; otherwise 403 to a user and 401 to an
     * anonymous reader (`Replicator.feed`, JinagaSpec/Serve.lean).
     */
    feed(user: Reader, feed: Proof): FeedResponse {
        if (!feedBound(feed)) return { status: 400, code: "bad_request" };
        if (!this.policy.rules.some(r => shares(r, feed.specification))) return { status: 403, code: "forbidden" };
        if (!this.policy.rules.some(r => this.covers(r, user, feed))) return refused(user);
        return { status: 200, code: "ok", tuples: this.tuples(feed) };
    }

    /** Each feed of the proof, as the feed endpoint answers the reader. */
    feeds(user: Reader, proof: Proof): FeedResponse[] {
        return feeds(proof).map(f => this.feed(user, f));
    }

    /** The proof has a feed, and each is one with some rule's feed (`Policy.shares`): the shape test, which reads no store. */
    shares(proof: Proof): boolean {
        return everyFeed(proof, f => this.policy.rules.some(r => shares(r, f.specification)));
    }

    /** The proof has a feed, and some rule covers each one (`Policy.distributes`): the fact read's check. */
    distributes(user: Reader, proof: Proof): boolean {
        return everyFeed(proof, f => this.policy.rules.some(r => this.covers(r, user, f)));
    }

    /**
     * The rule returns `key` to the user through the proof: some way it
     * matches the proof names the user, and under that assignment the rule's
     * descendant has a solution that binds an unknown to `key` (`Rule.returns`).
     */
    returns(rule: Rule, user: Reader, key: FactId, proof: Proof): boolean {
        return contentMatches(rule, proof).some(([d, a]) => {
            if (!this.names(rule, user, a) || !isKeyRunnable(d)) return false;
            const q = keyProof(d, a);
            return q !== undefined && confirms(q.specification, q.givens, this.store, key);
        });
    }

    /**
     * Reactive (RR-6, `Policy.reactive`): some rule's share specification
     * matches the proof, but no way it does names the user now. Derived from
     * the same rules as admission, never from objects. An anonymous reader is
     * never Reactive: no save changes which rules name it.
     */
    reactive(user: Reader, proof: Proof): boolean {
        const rules = this.policy.rules;
        return user !== null && this.matches(proof) &&
            !rules.some(r => contentMatches(r, proof).some(([, a]) => this.names(r, user, a)));
    }

    /** Some rule's share specification matches the proof (`Policy.matches`): the shape test, which reads no store. */
    matches(proof: Proof): boolean {
        return this.policy.rules.some(r => contentMatches(r, proof).length > 0);
    }

    /** Some rule with a user query matches the proof (`Policy.matchesNamed`): whether a token could help. Reads no store. */
    matchesNamed(proof: Proof): boolean {
        return this.policy.rules.some(r => r.user !== null && contentMatches(r, proof).length > 0);
    }

    /** Some rule returns `key` to the user through the bound proof (`Policy.admits`): what `read` asks. */
    protected admits(user: Reader, key: FactId, proof: Proof): boolean {
        return this.policy.rules.some(r => this.returns(r, user, key, proof));
    }

    /** `PUT /content/{key}`. */
    write(user: Reader, key: FactId, bytes: string): Response {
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

    /** `POST /content/{key}/read`, by a user or an anonymous reader. */
    read(user: Reader, key: FactId, proof: Proof): Response {
        if (!bound(proof)) return respond("bad_request");
        // No rule matching reads no store and no token: 403 to every reader.
        if (!this.matches(proof)) return respond("forbidden");
        // Checked before the object is looked up, so the answer to a reader the
        // rules do not admit does not depend on what is stored (RR-5).
        // 401 only where a token could help: some rule with a user query matches (`admits_token_useless`).
        if (!this.admits(user, key, proof)) return this.matchesNamed(proof) ? refused(user) : respond("forbidden");
        const bytes = this.objects.get(key);
        return bytes === undefined ? respond("not_uploaded") : respond("ok", bytes);
    }
}
