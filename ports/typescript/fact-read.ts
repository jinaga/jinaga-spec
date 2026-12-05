// The fact read, `POST /read` (jinaga-spec#83), ported line for line from
// JinagaSpec/FactRead.lean (`Specification.reaches`,
// `Specification.projectsOutputs`, `Replicator.readFacts`), with the results
// a replica reads (`Specification.readsOf`, JinagaSpec/Semantics.lean).
//
// A read is admitted only when
//
// 1. the proof is consistent with the distribution rules (`distributes`,
//    ./content-store.ts): at least one feed, and every feed has the canonical
//    form of some rule's feed, tuple included (./canonical.ts), under whose
//    assignment the rule's user query yields the reader, or which has none; and
// 2. every label the projection names, as a fact, a field, a hash or a time,
//    at every depth of child specification, is not an input (`isInput`,
//    ./canonical.ts: neither a given nor an unknown its matches equate with
//    one), or is reached by a path condition `m->roles = l` of a projected
//    label `m` of the same descendant that is not one (`projectsOutputs`).
//
// Then every fact it returns is bound to a label that is not an input, or is
// an ancestor of such a fact (`readFacts_authorized`). The second check reads
// only the specification, so a refusal it causes is final and reveals nothing
// about the store. A read with no feeds is refused,
// whatever the rules (`readFacts_feedless`). A banned reader of a
// specification whose result applies the ban is admitted and reads no rows.
//
// A result holds the fact a field or a hash is read from, as the Lean model
// does: a server returns the field's value or the hash in its place.
//
// The reader may be anonymous (`null`, jinaga-spec#118): a refused read is
// 403 to a user and 401, with `wwwAuthenticate: "Bearer"`, to an anonymous
// reader (`refused`). `/load` (`load`, JinagaSpec/Serve.lean's
// `Replicator.load`) returns only what pages served to the same reader named.

import { ContentStore, bound, refused } from "./content-store.ts";
import type { Fact, FactId, FeedResponse, Proof, Reader } from "./content-store.ts";
import { bindGivens, evalMatches, has } from "./content-proof.ts";
import type { Env, Graph } from "./content-proof.ts";
import { isInput } from "./canonical.ts";
import { descendants, projectedLabels } from "./well-formed.ts";
import type { Projection, Specification } from "./well-formed.ts";

/**
 * One of `m`'s own path conditions is `m->roles = l`, walking nothing from
 * `l`: on every solution, `l`'s fact is `m`'s or an ancestor of it
 * (`Specification.reaches`).
 */
export const reaches = (d: Specification, m: string, l: string): boolean =>
    d.matches.some(mt => mt.unknown.name === m && mt.conditions.some(c =>
        c.type === "path" && c.labelRight === l && c.rolesRight.length === 0));

/**
 * Every projected label, at every depth, names a fact that is not an input,
 * or is reached from a projected label of the same descendant that does
 * (`Specification.projectsOutputs`).
 */
export const projectsOutputs = (s: Specification): boolean =>
    descendants(s).every(d => {
        const labels = projectedLabels(d.projection);
        return labels.every(l => !isInput(d, l) || labels.some(m => !isInput(d, m) && reaches(d, m, l)));
    });

/** A result: the facts its projection names, and each child specification's results. */
export interface Result { row: (FactId | null)[]; children: Result[][] }

const childrenOf = (projection: Projection) => projection.type !== "composite" ? [] :
    projection.components.flatMap(c => c.type === "specification" ? [c] : []);

/** The result read from the solution `env` (`Projection.resultsAt`). */
const resultsAt = (g: Graph, projection: Projection, env: Env): Result => ({
    row: projectedLabels(projection).map(l => env.get(l) ?? null),
    children: childrenOf(projection).map(c => evalMatches(g, env, c.matches).map(e => resultsAt(g, c.projection, e)))
});

/** What a replica reads: nothing until every given is held (`Specification.readsOf`). */
export const readsOf = (s: Specification, g: Graph, env: Env): Result[] =>
    s.given.every(l => has(g, env, l.label)) ? evalMatches(g, env, s.matches).map(e => resultsAt(g, s.projection, e)) : [];

export type ReadResponse =
    | { status: 200; code: "ok"; results: Result[] }
    | { status: 400; code: "bad_request" }
    | { status: 401; code: "unauthenticated"; wwwAuthenticate: "Bearer" }
    | { status: 403; code: "forbidden" };

export class FactReader extends ContentStore {
    /** The structural check (`projectsOutputs`); a test may override it with a mutant. */
    protected projectsOutputs(s: Specification): boolean {
        return projectsOutputs(s);
    }

    /** `POST /read` (`Replicator.readFacts`), by a user or an anonymous reader. */
    readFacts(user: Reader, proof: Proof): ReadResponse {
        if (!bound(proof)) return { status: 400, code: "bad_request" };
        // The checks that read no store and no token: 403 to every reader (`readFacts_final`).
        if (!(this.shares(proof) && this.projectsOutputs(proof.specification))) return { status: 403, code: "forbidden" };
        if (!this.distributes(user, proof)) return refused(user);
        const s = proof.specification;
        return { status: 200, code: "ok", results: readsOf(s, this.store, bindGivens(s, proof.givens)) };
    }

    /** The facts named by the pages served, each with its reader (`Served`, JinagaSpec/Serve.lean). */
    served: [Reader, FactId][] = [];

    /** Serve a page of the feed to the reader, and record the facts it names (`Session.serve`). */
    serve(user: Reader, feed: Proof): FeedResponse {
        const answer = this.feed(user, feed);
        if (answer.status === 200) this.served = [...answer.tuples.flat().map(x => [user, x] as [Reader, FactId]), ...this.served];
        return answer;
    }

    /** Whether a reader may load what a page served to the recorded reader named; a test may override it with a mutant. */
    protected loads(recorded: Reader, user: Reader): boolean {
        return recorded === user;
    }

    /**
     * `/load` (`Replicator.load`): the facts of `ids` that a page served to
     * the same reader named, or ancestors of one. The record is keyed by the
     * reader: an anonymous reader loads only what was served anonymously, and
     * a user nothing that was (jinaga-spec#118). `Graph.ancestorsOf`'s rounds
     * of predecessors, as a set.
     */
    load(user: Reader, ids: FactId[]): Fact[] {
        const reach = new Set(this.served.filter(([u]) => this.loads(u, user)).map(([, x]) => x));
        for (let i = 0; i <= this.store.length; i++)
            for (const y of [...reach])
                for (const p of this.store.find(f => f.id === y)?.predecessors ?? []) reach.add(p.id);
        return this.store.filter(x => ids.includes(x.id) && reach.has(x.id));
    }
}
