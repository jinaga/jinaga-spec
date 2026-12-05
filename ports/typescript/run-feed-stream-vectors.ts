// Runs the stream vectors (vectors/feed-stream/) against the feed endpoint's streams.
//
//   npm run --silent feed-stream
//   PORT=./my-feed-stream.ts npm run --silent feed-stream
//
// The streams under test are feed-stream.ts's, or the module PORT names,
// which must export a `FeedStreams` class of the same shape: constructed with
// a policy whose `rules` are the vector's, with `subscribe(user, feed)` and
// `save(batch)`, each returning the answers it sends as `{ stream, answer }`,
// where `stream` is the index of the step that subscribed. Every step's
// answers must equal its `expected`, the tuples compared as a set. A `user`
// of `null` is an anonymous reader (jinaga-spec#118).
//
// The reference streams also run with each mutant below in place of their
// wake-up rule or their page, and each mutant must fail some vector: the
// vectors' `catches` in Lean (StreamCases.lean), here.
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { bound, refused, shares, userProof } from "./content-store.ts";
import type { Fact, FeedResponse, Policy, Proof, Reader, Rule } from "./content-store.ts";
import { bindGivens, specificationFeeds } from "./content-proof.ts";
import { assignment, correspondences } from "./canonical.ts";
import type { Env, Graph } from "./content-proof.ts";
import { evaluate, pinEnv, read } from "./content-cache.ts";
import type { Row } from "./content-cache.ts";
import { FeedStreams as Reference, feedUserProofs, tupleSpec } from "./feed-stream.ts";
import type { Subscription } from "./feed-stream.ts";
import { buildInverses, buildInversesFor, reorderInverse } from "./inverse-candidates.ts";
import { descendants } from "./well-formed.ts";
import type { Specification } from "./well-formed.ts";

const here = dirname(fileURLToPath(import.meta.url));
const vectorsDir = join(resolve(process.env.VECTORS ?? join(here, "../../vectors")), "feed-stream");
const { FeedStreams } = await import(pathToFileURL(resolve(process.env.PORT ?? join(here, "feed-stream.ts"))).href);

const policyOf = (v: any): Policy => ({
    hash: b => b, contentHash: () => undefined, fits: () => false, mayCreate: () => false,
    rules: v.rules.map((r: any) => ({ share: r.share, user: r.user }))
});

const canonical = (answer: any) => answer.tuples === undefined ? answer :
    { ...answer, tuples: [...new Set((answer.tuples as number[][]).map(t => JSON.stringify(t)))].sort() };
const canonicalAll = (answers: any[]) => answers.map(a => ({ stream: a.stream, answer: canonical(a.answer) }));

const vectors = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()
    .map(file => JSON.parse(readFileSync(join(vectorsDir, file), "utf8")));

/** Each vector the streams fail, with what went wrong. */
function failures(Streams: any): string[] {
    const out: string[] = [];
    for (const v of vectors) {
        const streams = new Streams(policyOf(v));
        v.steps.forEach((step: any, i: number) => {
            const actual = canonicalAll(step.save ? streams.save(step.save)
                : streams.subscribe(step.subscribe.user, { specification: v.feed, givens: step.subscribe.givens }));
            const expected = canonicalAll(step.expected);
            if (!isDeepStrictEqual(actual, expected))
                out.push(`${v.name} step ${i}: ${JSON.stringify(actual)}, expected ${JSON.stringify(expected)}`);
        });
    }
    return out;
}

/** `candidates` (./content-cache.ts), from the inverses `inverses` builds. */
function candidatesWith(inverses: (s: Specification) => Specification[], s: Specification, env: Env, g: Graph,
    batch: Fact[]): Row[] {
    const now = [...g, ...batch];
    const reordered = inverses(s).map(reorderInverse);
    return batch.flatMap(f => s.given.some(l => env.get(l.label.name) === f.id)
        ? read(s, now, env)
        : reordered.flatMap(i => evaluate(i, now, pinEnv(s, env, f))));
}

/** `feedUserProofs` from the feeds of each rule in the order it is written, as before jinaga-spec#104. */
const writtenOrderUserProofs = (rules: Rule[], feed: Proof): Proof[] =>
    rules.flatMap(r => specificationFeeds(r.share).flatMap(f => correspondences(feed.specification, f)
        .map(gamma => assignment(gamma, bindGivens(feed.specification, feed.givens))))
        .flatMap(a => { const q = userProof(r, a); return q ? [q] : []; }));

/** `wakesFeed` (./feed-stream.ts), with one rule changed. */
const wakesWith = (o: { users?: boolean; inverses?: (s: Specification) => Specification[]; anyReader?: boolean;
    gate?: boolean; every?: boolean; userProofs?: (rules: Rule[], feed: Proof) => Proof[] }) => class extends Reference {
    protected wakes(batch: Fact[], x: Subscription): boolean {
        const s = tupleSpec(x.feed.specification);
        const env = bindGivens(x.feed.specification, x.feed.givens);
        return (o.gate === false || bound(x.feed)) && (o.every === true ||
            batch.some(b => s.given.some(l => env.get(l.label.name) === b.id)) ||
            candidatesWith(buildInverses, s, env, this.store, batch).length > 0 ||
            (o.users !== false && (o.userProofs ?? feedUserProofs)(this.policy.rules, x.feed).some(q =>
                descendants(q.specification).some(d =>
                    candidatesWith(o.inverses ?? buildInverses, d, bindGivens(d, q.givens), this.store, batch)
                        .some(row => o.anyReader === true || (x.user !== null && row.includes(x.user)))))));
    }
};

/** Each refusal of the feed endpoint answered as `refuse` answers (jinaga-spec#118). */
const withRefusal = (refuse: () => FeedResponse) => class extends Reference {
    feed(user: Reader, feed: Proof): FeedResponse {
        const answer = super.feed(user, feed);
        return answer.status === 401 || answer.status === 403 ? refuse() : answer;
    }
};

const mutants: [string, any][] = [
    ["wake only on the feed's own inverses", wakesWith({ users: false })],
    ["wake on a user query's gained results only", wakesWith({ inverses: s => buildInversesFor(true, s) })],
    ["serve a woken page without the distribution check", class extends Reference {
        protected answer(x: Subscription): FeedResponse { return { status: 200, code: "ok", tuples: this.tuples(x.feed) }; }
    }],
    ["wake on every batch", wakesWith({ every: true })],
    ["wake on a user query's candidates for any reader", wakesWith({ anyReader: true })],
    ["answer a feed that is not bound as one that is", class extends Reference {
        feed(user: Reader, feed: Proof): FeedResponse {
            if (!this.policy.rules.some(r => shares(r, feed.specification))) return { status: 403, code: "forbidden" };
            if (!this.policy.rules.some(r => this.covers(r, user, feed))) return refused(user);
            return { status: 200, code: "ok", tuples: this.tuples(feed) };
        }
    }],
    ["wake a stream of a feed that is not bound", wakesWith({ gate: false })],
    ["wake on the user queries of a rule's feeds in the order it is written", wakesWith({ userProofs: writtenOrderUserProofs })],
    ["a rule with a user query names an anonymous reader", class extends Reference {
        names(rule: Rule, user: Reader, a: Env) { return user === null || super.names(rule, user, a); }
    }],
    ["refuse an anonymous subscriber 403", withRefusal(() => ({ status: 403, code: "forbidden" }))],
    ["refuse a user 401", withRefusal(() => ({ status: 401, code: "unauthenticated", wwwAuthenticate: "Bearer" }))],
    ["refuse an anonymous subscriber 401 a feed no rule has", class extends Reference {
        feed(user: Reader, feed: Proof): FeedResponse {
            const answer = super.feed(user, feed);
            return user === null && answer.status === 403 ? { status: 401, code: "unauthenticated", wwwAuthenticate: "Bearer" } : answer;
        }
    }]
];

const problems = failures(FeedStreams);
for (const p of problems) console.log(`FAIL ${p}`);
console.log(`${vectors.length - new Set(problems.map(p => p.split(" ")[0])).size} of ${vectors.length} stream vectors pass`);
// The mutant family with nothing changed is the reference.
let missed = failures(wakesWith({})).length === 0 ? 0 : 1;
if (missed > 0) console.log("FAIL the mutant family with nothing changed fails a vector");
for (const [label, Mutant] of mutants) {
    if (failures(Mutant).length === 0) { missed++; console.log(`FAIL no stream vector catches the mutant "${label}"`); }
}
console.log(`${mutants.length - missed} of ${mutants.length} stream mutants caught`);
process.exit(problems.length === 0 && missed === 0 ? 0 : 1);
