// The content store with a cache of read decisions (NF-2), ported line for
// line from JinagaSpec/ContentCache.lean.
//
// A decision is cached per user, proof (specification and givens) and content
// key. A save drops every entry whose decision the facts it adds may change: for
// some rule's own specification the decision runs (`Policy.keyProofs`) and the
// key, or for some rule's user query (`Policy.userProofs`) and the user, some
// specification or child specification has an inverse candidate
// (`candidates`, JinagaSpec/Reorder.lean; ./inverse-candidates.ts) that names
// that fact (`Proof.mayChange`, `Policy.invalidates`). A revocation is a
// negative existential condition, and a restore one nested in it, so both are
// found.
//
// Proved: after any history of saves, uploads and reads, the cached store
// answers every read as the uncached one does (`cached_read`), so every read,
// cached or not, satisfies T4 at that moment (`cached_read_returned`).
// The proof needs what a save adds to be fresh, which it is on the closed
// store every history builds: a save adds only the facts the store does not
// hold (`newIn`), and only if none collides with a stored fact (`accepts`,
// `fresh_of_accepts`).
//
// The reactive hold (RR-6), ported from JinagaSpec/ContentHold.lean: `hold`
// is a read that, while Reactive (`reactive`), waits up to a number of ticks
// (none: 409 at once).
// A save wakes only the held reads whose entry it invalidates, the same test
// the cache uses, which is the same as re-evaluating every held read
// (`wake_on_invalidates`). A woken read no longer Reactive is answered as
// `read` answers it then, the object looked up then (`held_live`); the tick
// its deadline names answers 409, and a hold for 0 ticks gets 409 at once
// (`held_expires`). Whether a read is held reads only the fact store (`held_noninterference`).

import { ContentStore, accepts, bound, keyProofs, newIn, respond, userProofs } from "./content-store.ts";
import type { Fact, FactId, Proof, Reader, Response } from "./content-store.ts";
import { bind, bindGivens, evalMatches, has } from "./content-proof.ts";
import type { Env, Graph } from "./content-proof.ts";
import { buildInverses, pinLabel, reorderInverse } from "./inverse-candidates.ts";
import { descendants, projectedLabels } from "./well-formed.ts";
import type { Specification } from "./well-formed.ts";

export type Row = (FactId | undefined)[];

/** The rows the specification reads (`Specification.evaluate`). */
export const evaluate = (s: Specification, g: Graph, env: Env): Row[] =>
    evalMatches(g, env, s.matches).map(e => projectedLabels(s.projection).map(l => e.get(l)));

/** Nothing until every given is held (`Specification.read`). */
export const read = (s: Specification, g: Graph, env: Env): Row[] =>
    s.given.every(l => has(g, env, l.label)) ? evaluate(s, g, env) : [];

/** The givens' bindings, and the new fact as `__f` (`pinEnv`). */
export function pinEnv(s: Specification, env: Env, f: Fact): Env {
    const restricted: Env = new Map([...env].filter(([n]) => s.given.some(l => l.label.name === n)));
    return bind(restricted, pinLabel, f.id);
}

/**
 * The results a batch might have changed (`candidates`): for each fact, every
 * result if it is one of the givens (it was not stored, so nothing was read),
 * and otherwise each inverse reordered to start at it; all read on the store
 * that holds the whole batch.
 */
export function candidates(s: Specification, env: Env, g: Graph, batch: Fact[]): Row[] {
    const now = [...g, ...batch];
    const inverses = buildInverses(s as any).map(reorderInverse);
    return batch.flatMap(f => s.given.some(l => env.get(l.label.name) === f.id)
        ? read(s, now, env)
        : inverses.flatMap(i => evaluate(i as any, now, pinEnv(s, env, f))));
}

/** Saving the batch may change whether the proof yields `k` (`Proof.mayChange`). */
export const mayChange = (p: Proof, g: Graph, batch: Fact[], k: FactId): boolean =>
    descendants(p.specification).some(d =>
        candidates(d, bindGivens(d, p.givens), g, batch).some(row => row.includes(k)));

interface Entry { user: Reader; proof: Proof; key: FactId; admitted: boolean }

/** A read that asked to be held: request `id`, answered 409 at the tick numbered `deadline` if still held. */
interface Held { id: number; user: Reader; key: FactId; proof: Proof; deadline: number }

/** An answer to a read that asked to be held, by its request's id. */
export type Answer = Response & { hold: number };

const keyOf = (user: Reader, key: FactId, proof: Proof): string =>
    JSON.stringify([user, key, proof.specification, proof.givens]);

export class CachedContentStore extends ContentStore {
    readonly cache = new Map<string, Entry>();

    /** The decision `read` would compute: cached, or computed and cached (`Cached.admits`). */
    protected admits(user: Reader, key: FactId, proof: Proof): boolean {
        const k = keyOf(user, key, proof);
        const cached = this.cache.get(k);
        if (cached !== undefined) return cached.admitted;
        const admitted = super.admits(user, key, proof);
        this.cache.set(k, { user, proof, key, admitted });
        return admitted;
    }

    /** May the batch change the entry's decision? (`Policy.invalidates`) */
    private invalidates(batch: Fact[], e: Entry): boolean {
        return keyProofs(this.policy.rules, e.proof).some(q => mayChange(q, this.store, batch, e.key)) ||
            (e.user !== null && userProofs(this.policy.rules, e.proof).some(q => mayChange(q, this.store, batch, e.user!)));
    }

    held: Held[] = [];
    now = 0;

    /** The read is held: bound, and Reactive (`Policy.holds`), which an anonymous reader never is. Reads only the fact store. */
    private holds(user: Reader, proof: Proof): boolean {
        return bound(proof) && this.reactive(user, proof);
    }

    private answer(h: Held): Answer {
        return { hold: h.id, ...this.read(h.user, h.key, h.proof) };
    }

    /**
     * A batch the store accepts drops every entry it may invalidate, then is
     * stored (`Cached.step`), and answers the held reads it wakes that are no
     * longer held (`Holding.step`).
     */
    save(batch: Fact[]): Answer[] {
        const fresh = newIn(this.store, batch);
        if (!accepts(this.store, fresh)) return [];
        for (const [k, e] of [...this.cache]) if (this.invalidates(fresh, e)) this.cache.delete(k);
        const woken = new Set(this.held.filter(h =>
            this.invalidates(fresh, { user: h.user, proof: h.proof, key: h.key, admitted: false })));
        super.save(batch);
        const answered = this.held.filter(h => woken.has(h) && !this.holds(h.user, h.proof));
        this.held = this.held.filter(h => !answered.includes(h));
        return answered.map(h => this.answer(h));
    }

    /** `POST /content/{key}/read`, held for up to `ticks` ticks while Reactive (RR-6). */
    hold(id: number, user: Reader, key: FactId, proof: Proof, ticks: number): Answer[] {
        if (!this.holds(user, proof)) return [{ hold: id, ...this.read(user, key, proof) }];
        if (ticks === 0) return [{ hold: id, ...respond("undecided") }];
        this.held.push({ id, user, key, proof, deadline: this.now + ticks });
        return [];
    }

    /** Time passes: every held read whose deadline this tick reaches is answered 409. */
    tick(): Answer[] {
        this.now++;
        const expired = this.held.filter(h => h.deadline <= this.now);
        this.held = this.held.filter(h => h.deadline > this.now);
        return expired.map(h => ({ hold: h.id, ...respond("undecided") }));
    }
}
