// The feed endpoint's streams (jinaga-spec#102), ported line for line from
// JinagaSpec/Wake.lean.
//
// A reader subscribes to a feed. The stream is answered at once, as the feed
// endpoint answers (`feed`, ./content-store.ts, `Replicator.feed`), and stays
// open whatever the answer: a reader the rules refuse now may be named later.
// A batch the store accepts wakes the stream (`wakesFeed`) when
//
// 1. it may change the feed's tuples (`tuplesMayChange`): one of the feed's
//    givens arrives in it, or an inverse of the feed projecting every unknown
//    (`tupleSpec`) has a candidate (`candidates`, ./content-cache.ts); or
// 2. it may change whether a rule whose feeds correspond to the feed names the
//    reader: the rule's user query, under the assignment that correspondence
//    fixes (`feedUserProofs`), has a candidate row naming the reader
//    (`mayChange`, the cache's own test). A removal of the reader's
//    membership is a candidate of a negative existential condition, so it
//    wakes the stream, and so does its restore.
//
// A feed that is not bound (`feedBound`: well formed, connected, the right number
// of givens) is answered 400 on every store, so no batch wakes its stream. A
// woken stream answers `feed` on the store with the batch, the same
// distribution check as every page.
//
// Proved: a batch that would change a page wakes the stream (`feed_wakes`);
// every answer a stream sends is the feed endpoint's then (`stream_served`),
// so T1 holds of it (`stream_relevant`); and after any history every open
// stream's last answer is the page the feed endpoint gives now
// (`stream_current`).

import { ContentStore, accepts, assignments, feedBound, newIn, userProof } from "./content-store.ts";
import type { Fact, FeedResponse, Proof, Reader, Rule } from "./content-store.ts";
import { bindGivens } from "./content-proof.ts";
import type { Graph } from "./content-proof.ts";
import { candidates, mayChange } from "./content-cache.ts";
import type { Specification } from "./well-formed.ts";

/** The specification, projecting every unknown: its rows are a page's tuples (`Specification.tupleSpec`). */
export const tupleSpec = (s: Specification): Specification => ({
    ...s,
    projection: { type: "composite", components: s.matches.map(m => ({ type: "fact", name: m.unknown.name, label: m.unknown.name } as any)) }
});

/**
 * The user queries the feed endpoint runs for the feed: each rule's, under each assignment by which it may
 * cover it (`Policy.feedUserProofs`): `assignments`, the list `covers` iterates, over the rule's
 * established feeds, one of each class of the feeds of every writing of the rule that connects them
 * (`established`, jinaga-spec#104, jinaga-spec#134).
 */
export const feedUserProofs = (rules: Rule[], feed: Proof): Proof[] =>
    rules.flatMap(r => assignments(r, feed).flatMap(a => { const q = userProof(r, a); return q ? [q] : []; }));

/** Saving the batch may change the feed's tuples (`Proof.tuplesMayChange`). */
export function tuplesMayChange(feed: Proof, g: Graph, batch: Fact[]): boolean {
    const s = tupleSpec(feed.specification);
    const env = bindGivens(feed.specification, feed.givens);
    return batch.some(b => s.given.some(l => env.get(l.label.name) === b.id)) ||
        candidates(s, env, g, batch).length > 0;
}

/** Saving the batch wakes the user's stream of the feed (`Policy.wakesFeed`). */
export const wakesFeed = (rules: Rule[], g: Graph, batch: Fact[], user: Reader, feed: Proof): boolean =>
    feedBound(feed) && (tuplesMayChange(feed, g, batch) ||
        (user !== null && feedUserProofs(rules, feed).some(q => mayChange(q, g, batch, user))));

/** An open stream: the request that opened it, its reader and feed, and the last answer sent (`Subscription`). */
export interface Subscription { id: number; user: Reader; feed: Proof; last: FeedResponse }

/** An answer a request sends to a stream. */
export interface StreamAnswer { stream: number; answer: FeedResponse }

export class FeedStreams extends ContentStore {
    subs: Subscription[] = [];
    count = 0;

    /** Which streams the batch wakes; a test may override it with a mutant. */
    protected wakes(batch: Fact[], x: Subscription): boolean {
        return wakesFeed(this.policy.rules, this.store, batch, x.user, x.feed);
    }

    /** The page a woken stream sends; a test may override it with a mutant. */
    protected answer(x: Subscription): FeedResponse {
        return this.feed(x.user, x.feed);
    }

    /** Subscribe: answered at once, and kept open (`Streams.step`, `subscribe`). */
    subscribe(user: Reader, feed: Proof): StreamAnswer[] {
        const x: Subscription = { id: this.count++, user, feed, last: this.feed(user, feed) };
        this.subs.push(x);
        return [{ stream: x.id, answer: x.last }];
    }

    /** A batch the store accepts wakes each stream it may change, and answers it on the store with the batch (`Streams.step`, `save`). */
    save(batch: Fact[]): StreamAnswer[] {
        this.count++;
        const fresh = newIn(this.store, batch);
        if (!accepts(this.store, fresh)) return [];
        const woken = this.subs.filter(x => this.wakes(fresh, x));
        super.save(batch);
        for (const x of woken) x.last = this.answer(x);
        return woken.map(x => ({ stream: x.id, answer: x.last }));
    }
}
