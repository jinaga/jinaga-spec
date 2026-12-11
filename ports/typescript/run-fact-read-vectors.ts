// Runs the fact read vectors (vectors/fact-read/) against a fact reader.
//
//   npm run --silent fact-read
//   PORT=./my-fact-read.ts npm run --silent fact-read
//
// The reader under test is fact-read.ts, or the module PORT names, which must
// export a `FactReader` class of the same shape: constructed with a policy
// whose `rules` are the vector's, with `save(batch)`,
// `readFacts(user, proof)` and `feeds(user, proof)`. Every read's answer must
// equal `expected`; the results are compared as sets at every depth, as
// `resultsToJson` (Vectors.lean) writes them. `feeds(user, proof)` answers
// each feed of the read's specification, in `buildFeeds`' order, as the feed
// endpoint answers the same user (`Replicator.feed`); each must equal the
// step's `feeds[i].expected`, the tuples compared as a set.
//
// A `load` step asks `load(user, ids)` (`Replicator.load`) for the facts the
// pages served to the same reader name, or their ancestors: every feed of each
// earlier read is served with `serve(user, feed)` (`Session.serve`). The ids
// it returns, sorted, must equal `expected`. A `user` of `null` is an
// anonymous reader (jinaga-spec#118), refused with 401 and
// `wwwAuthenticate: "Bearer"` where no rule with no user query admits it.
//
// The reference reader also runs with each mutant below in place of its
// structural check, or of its distribution check, and each mutant must fail
// some vector: the vectors' `catches` in Lean (FactReadCases.lean), here.
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import type { Policy, Proof, Rule } from "./content-store.ts";
import { checkPolicy, checkRule, cut, established, everyFeed, isPlaceable, shares } from "./content-store.ts";
import { bindGivens, collapsed, feeds, specificationFeeds, writtenFeeds } from "./content-proof.ts";
import { establish } from "./established.ts";
import { FactReader as Reference, reaches } from "./fact-read.ts";
import type { Result } from "./fact-read.ts";
import { assignment, bijections, canonical, correspondences, equivalent, isInput, usedGiven } from "./canonical.ts";
import type { Pairs } from "./canonical.ts";
import { descendants, isJoined, projectedLabels } from "./well-formed.ts";
import type { Match, Projection, Specification } from "./well-formed.ts";
import { normalize } from "./writings.ts";

/** A value as JSON writes it: no undefined fields. */
const asJson = (value: unknown) => JSON.parse(JSON.stringify(value));

const here = dirname(fileURLToPath(import.meta.url));
const vectorsDir = join(resolve(process.env.VECTORS ?? join(here, "../../vectors")), "fact-read");
const { FactReader } = await import(pathToFileURL(resolve(process.env.PORT ?? join(here, "fact-read.ts"))).href);

const policyOf = (v: any): Policy => ({
    hash: b => b, contentHash: () => undefined, fits: () => false, mayCreate: () => false,
    rules: v.rules.map((r: any) => ({ share: r.share, user: r.user }))
});

/** A result, as a string that ignores the order of, and repeats among, child results. */
const key = (r: Result): string =>
    JSON.stringify([r.row, r.children.map(rs => [...new Set(rs.map(key))].sort())]);
const canonical = (answer: any) => answer.results === undefined ? answer :
    { ...answer, results: [...new Set((answer.results as Result[]).map(key))].sort() };
const canonicalFeed = (answer: any) => answer.tuples === undefined ? answer :
    { ...answer, tuples: [...new Set((answer.tuples as number[][]).map(t => JSON.stringify(t)))].sort() };

const vectors = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()
    .map(file => JSON.parse(readFileSync(join(vectorsDir, file), "utf8")));

/** Each vector a reader fails, with what went wrong. */
function failures(Reader: any): string[] {
    const out: string[] = [];
    for (const v of vectors) {
        v.rules.forEach((r: any, i: number) => {
            if (isPlaceable(r) !== r.placeable) out.push(`${v.name} rule ${i}: isPlaceable is ${!r.placeable}`);
            if (checkRule(r) !== r.refusal) out.push(`${v.name} rule ${i}: checkRule is ${checkRule(r)}, expected ${r.refusal}`);
            if (!isDeepStrictEqual(asJson(normalize(r.share)), r.normalForm)) out.push(`${v.name} rule ${i}: another normal form`);
        });
        const first = v.rules.findIndex((r: any) => r.refusal !== null);
        if ((checkPolicy(v.rules)?.rule ?? -1) !== first) out.push(`${v.name}: checkPolicy names rule ${checkPolicy(v.rules)?.rule}, expected ${first}`);
        const reader = new Reader(policyOf(v));
        v.steps.forEach((step: any, i: number) => {
            if (step.save) { reader.save(step.save); return; }
            if (step.load) {
                const loaded = reader.load(step.load.user, step.load.ids).map((f: any) => f.id).sort((a: number, b: number) => a - b);
                if (!isDeepStrictEqual(loaded, step.expected))
                    out.push(`${v.name} step ${i}: loaded ${JSON.stringify(loaded)}, expected ${JSON.stringify(step.expected)}`);
                return;
            }
            const proof = { specification: v.specification, givens: step.read.givens };
            const actual = canonical(reader.readFacts(step.read.user, proof));
            const expected = canonical(step.expected);
            if (!isDeepStrictEqual(actual, expected))
                out.push(`${v.name} step ${i}: ${JSON.stringify(actual)}, expected ${JSON.stringify(expected)}`);
            const served = { givens: feeds(proof).map(f => f.givens), answers: reader.feeds(step.read.user, proof).map(canonicalFeed) };
            const feedsExpected = { givens: step.feeds.map((f: any) => f.givens), answers: step.feeds.map((f: any) => canonicalFeed(f.expected)) };
            if (!isDeepStrictEqual(served, feedsExpected))
                out.push(`${v.name} step ${i}: feeds ${JSON.stringify(served)}, expected ${JSON.stringify(feedsExpected)}`);
            // Each feed's page is served, and recorded for `/load` (`Session.serve`).
            for (const f of feeds(proof)) reader.serve(step.read.user, f);
        });
    }
    return out;
}

/** The labels a projection names as facts, ignoring fields, hashes and times. */
const factLabels = (p: Projection): string[] => p.type === "composite"
    ? p.components.flatMap(c => c.type === "fact" ? [c.label] : []) : p.type === "fact" ? [p.label] : [];

/** `projectsOutputs`, with one rule changed. */
const outputsWith = (o: { labels?: (p: Projection) => string[]; top?: boolean; witness?: boolean; reach?: boolean;
    input?: (d: Specification, l: string) => boolean }) => (s: Specification): boolean =>
    (o.top ? [s] : descendants(s)).every(d => {
        const labels = (o.labels ?? projectedLabels)(d.projection);
        const input = o.input ?? isInput;
        return labels.every(l => !input(d, l) || o.witness === false ||
            labels.some(m => !input(d, m) && (o.reach === false || reaches(d, m, l))));
    });

const withOutputs = (check: (s: Specification) => boolean) =>
    class extends Reference { protected projectsOutputs(s: Specification) { return check(s); } };

/**
 * `covers` (`Rule.covers`) and the shape test (`Policy.shares`), with the
 * correspondences of a feed to a rule feed, or the rule's feeds, changed.
 */
const coversWith = (corr: (s: Specification, t: Specification) => Pairs[],
    feedsOfRule: (rule: Rule) => Specification[] = established) => class extends Reference {
    shares(proof: Proof) {
        return everyFeed(proof, f => this.policy.rules.some(r => feedsOfRule(r).some(e => corr(f.specification, e).length > 0)));
    }
    covers(rule: Rule, user: number | null, feed: Proof) {
        return feedsOfRule(rule).some(f => corr(feed.specification, f).some(gamma =>
            this.names(rule, user, assignment(gamma, bindGivens(feed.specification, feed.givens)))));
    }
};

/** jinaga.js's `permutationsOf` (jinaga/jinaga.js#477): every assignment of the givens by type, once the feeds are equivalent. */
const everyAssignment = (s: Specification, t: Specification) =>
    equivalent(s, t) ? bijections(usedGiven(s), usedGiven(t)) : [];

/** jinaga.js's alias (jinaga/jinaga.js#478): a path condition with no roles that is not its match's first is dropped. */
const dropAliases = (ms: Match[]): Match[] => ms.map(m => m.conditions.length === 0 ? m : {
    unknown: m.unknown,
    conditions: [m.conditions[0], ...m.conditions.slice(1)
        .filter(c => c.type !== "path" || c.rolesLeft.length > 0 || c.rolesRight.length > 0)
        .map(c => c.type === "existential" ? { ...c, matches: dropAliases(c.matches) } : c)]
});
const withoutAliases = (s: Specification): Specification => ({ ...s, matches: dropAliases(s.matches) });

/** A rule's feeds from some of its writings (jinaga-spec#104). */
/** A rule's established feeds from other feeds (`ruleFeedsOf`). */
const ruleFeedsOf = (fs: (rule: Rule) => Specification[]) => coversWith(correspondences, rule => establish(fs(rule)));

/** Each refusal of the fact read and the feed endpoint answered as `refuse` answers the reader. */
const withRefusal = (refuse: (user: number | null) => any) => class extends Reference {
    readFacts(user: number | null, proof: Proof) {
        const answer = super.readFacts(user, proof);
        return answer.status === 401 || answer.status === 403 ? refuse(user) : answer;
    }
    feed(user: number | null, feed: Proof) {
        const answer = super.feed(user, feed);
        return answer.status === 401 || answer.status === 403 ? refuse(user) : answer;
    }
};
const unauthenticated = { status: 401, code: "unauthenticated", wwwAuthenticate: "Bearer" } as const;
const forbidden = { status: 403, code: "forbidden" } as const;

/** `names` (`Rule.names`), with an anonymous reader read otherwise (jinaga-spec#118). */
const namesAnonymous = (names: (rule: Rule, named: boolean) => boolean, as: number | null = null) => class extends Reference {
    names(rule: Rule, user: number | null, a: any) {
        return user === null ? names(rule, super.names(rule, as, a)) : super.names(rule, user, a);
    }
};

/** `load` (`Replicator.load`), letting a reader load what `loads` says. */
const withLoads = (loads: (recorded: number | null, user: number | null) => boolean) => class extends Reference {
    protected loads(recorded: number | null, user: number | null) { return loads(recorded, user); }
};

const mutants: [string, any][] = [
    ["admit a proof with no feeds", class extends Reference {
        shares(proof: any) { return feeds(proof).length === 0 || super.shares(proof); }
        distributes(user: number | null, proof: any) { return feeds(proof).length === 0 || super.distributes(user, proof); }
    }],
    ["admit a projected input when any projected label is not one", withOutputs(outputsWith({ reach: false }))],
    ["decide whether a label is an input by its name",
        withOutputs(outputsWith({ input: (d, l) => d.given.some(g => g.label.name === l) }))],
    ["return every projected fact", withOutputs(outputsWith({ witness: false }))],
    ["ignore fields and hashes", withOutputs(outputsWith({ labels: factLabels }))],
    ["check the top-level specification only", withOutputs(outputsWith({ top: true }))],
    ["admit when some feed is covered", class extends Reference {
        shares(proof: Proof) { return feeds(proof).some(f => this.policy.rules.some(r => shares(r, f.specification))); }
        distributes(user: number | null, proof: Proof) {
            return feeds(proof).some(f => this.policy.rules.some(r => this.covers(r, user, f)));
        }
        feeds(user: number | null, proof: Proof) {
            return feeds(proof).map(f => this.distributes(user, proof)
                ? { status: 200 as const, code: "ok" as const, tuples: this.tuples(f) } : this.feed(user, f));
        }
    }],
    ["try every type-matching assignment of the givens", coversWith(everyAssignment)],
    ["drop a zero-role path condition on a known unknown",
        coversWith((s, t) => correspondences(withoutAliases(s), withoutAliases(t)),
            rule => established({ ...rule, share: withoutAliases(rule.share) }))],
    ["cut a rule as it is written", ruleFeedsOf(rule => writtenFeeds(rule.share).filter(f => isJoined(f)))],
    ["cut a rule without placing its givens",
        ruleFeedsOf(rule => specificationFeeds(collapsed(rule.share)).filter(f => isJoined(f)))],
    ["keep a rule's product feeds", ruleFeedsOf(cut)],
    ["keep one rule feed of each isomorphism class, ignoring which of the rule's givens each given is",
        coversWith(correspondences, rule => cut(rule).filter(f => isJoined(f)).filter(canonical)
            .reduce((kept: Specification[], f) => kept.some(e => equivalent(e, f)) ? kept : [...kept, f], []))],
    ["take only the first correspondence", coversWith((s, t) => correspondences(s, t).slice(0, 1))],
    ["a rule with a user query names an anonymous reader", namesAnonymous(() => true)],
    ["read an anonymous reader as Alice", namesAnonymous((_, named) => named, 100)],
    ["refuse every anonymous read 401", class extends withRefusal(u => u === null ? unauthenticated : forbidden) {
        readFacts(user: number | null, proof: Proof) { return user === null ? unauthenticated : super.readFacts(user, proof); }
        feed(user: number | null, feed: Proof) { return user === null ? unauthenticated : super.feed(user, feed); }
    }],
    ["refuse an anonymous reader 403", withRefusal(() => forbidden)],
    ["refuse a user 401", withRefusal(() => unauthenticated)],
    ["refuse an anonymous reader 401 a proof projectsOutputs or Policy.shares refuses", class extends Reference {
        readFacts(user: number | null, proof: Proof) {
            const answer = super.readFacts(user, proof);
            return user === null && answer.status === 403 ? unauthenticated : answer;
        }
    }],
    ["refuse an anonymous reader 401 a proof Policy.shares refuses", class extends Reference {
        shares(_proof: Proof) { return true; }
    }],
    ["refuse an anonymous reader the rules do not let read 401 before checking the proof", class extends Reference {
        readFacts(user: number | null, proof: Proof) {
            return user === null && !this.distributes(user, proof) ? unauthenticated : super.readFacts(user, proof);
        }
    }],
    ["let every user load a page served to an anonymous reader", withLoads((recorded, user) => recorded === user || recorded === null)],
    ["let an anonymous reader load every page", withLoads((recorded, user) => recorded === user || user === null)]
];

const problems = failures(FactReader);
for (const p of problems) console.log(`FAIL ${p}`);
console.log(`${vectors.length - new Set(problems.map(p => p.split(" ")[0])).size} of ${vectors.length} fact read vectors pass`);
// The mutant families with nothing changed are the reference.
let missed = failures(withOutputs(outputsWith({}))).length === 0 &&
    failures(coversWith(correspondences)).length === 0 ? 0 : 1;
if (missed > 0) console.log("FAIL the mutant family with nothing changed fails a vector");
for (const [label, Mutant] of mutants) {
    if (failures(Mutant).length === 0) { missed++; console.log(`FAIL no fact read vector catches the mutant "${label}"`); }
}
console.log(`${mutants.length - missed} of ${mutants.length} fact read mutants caught`);
process.exit(problems.length === 0 && missed === 0 ? 0 : 1);
