// Runs the fact read vectors (vectors/fact-read/) against a fact reader.
//
//   npm run --silent fact-read
//   PORT=./my-fact-read.ts npm run --silent fact-read
//
// The reader under test is fact-read.ts, or the module PORT names, which must
// export a `FactReader` class of the same shape: constructed with a policy
// whose `rules` are the vector's, with `save(batch)` and
// `readFacts(user, proof)`. Every read's answer must equal `expected`; the
// results are compared as sets at every depth, as `resultsToJson`
// (Vectors.lean) writes them.
//
// The reference reader also runs with each mutant below in place of its
// structural check, or of its distribution check, and each mutant must fail
// some vector: the vectors' `catches` in Lean (FactReadCases.lean), here.
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { bound, userProof } from "./content-store.ts";
import type { Policy, Proof, Rule } from "./content-store.ts";
import { confirms, feeds, specificationFeeds } from "./content-proof.ts";
import { permutationsOf, withoutIdentities } from "./jinaga-skeleton.ts";
import { FactReader as Reference, reaches } from "./fact-read.ts";
import type { Result } from "./fact-read.ts";
import { assignmentOf, isInput, skeletonOf, skeletonsEqual } from "./skeleton.ts";
import type { Skeleton } from "./skeleton.ts";
import { descendants, projectedLabels } from "./well-formed.ts";
import type { Projection, Specification } from "./well-formed.ts";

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

const vectors = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()
    .map(file => JSON.parse(readFileSync(join(vectorsDir, file), "utf8")));

/** Each vector a reader fails, with what went wrong. */
function failures(Reader: any): string[] {
    const out: string[] = [];
    for (const v of vectors) {
        const reader = new Reader(policyOf(v));
        v.steps.forEach((step: any, i: number) => {
            if (step.save) { reader.save(step.save); return; }
            const actual = canonical(reader.readFacts(step.read.user, { specification: v.specification, givens: step.read.givens }));
            const expected = canonical(step.expected);
            if (!isDeepStrictEqual(actual, expected))
                out.push(`${v.name} step ${i}: ${JSON.stringify(actual)}, expected ${JSON.stringify(expected)}`);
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

/** `covers` (`Rule.covers`), with the assignments tried and the skeleton comparison changed. */
const coversWith = (assign: (start: number[], r: Skeleton, t: Skeleton) => [number, number][][],
    eq: (r: Skeleton, t: Skeleton) => boolean) => class extends Reference {
    covers(rule: Rule, user: number, feed: Proof) {
        const t = skeletonOf(feed.specification);
        return specificationFeeds(rule.share).some(f => {
            const s = skeletonOf(f);
            return eq(s, t) && assign(feed.givens, s, t).some(a => {
                if (rule.user === null) return true;
                const q = userProof(rule, f, a);
                return q !== undefined && bound(q) && confirms(q.specification, q.givens, this.store, user);
            });
        });
    }
};
const oneAssignment = (start: number[], r: Skeleton, t: Skeleton) => { const a = assignmentOf(start, r, t); return a ? [a] : []; };

const mutants: [string, any][] = [
    ["admit a proof with no feeds", class extends Reference {
        distributes(user: number, proof: any) { return feeds(proof).length === 0 || super.distributes(user, proof); }
    }],
    ["admit a projected input when any projected label is not one", withOutputs(outputsWith({ reach: false }))],
    ["decide whether a label is an input by its name",
        withOutputs(outputsWith({ input: (d, l) => d.given.some(g => g.label.name === l) }))],
    ["return every projected fact", withOutputs(outputsWith({ witness: false }))],
    ["ignore fields and hashes", withOutputs(outputsWith({ labels: factLabels }))],
    ["check the top-level specification only", withOutputs(outputsWith({ top: true }))],
    ["try every type-matching assignment of the givens", coversWith(permutationsOf, skeletonsEqual)],
    ["drop a zero-role path condition on a known unknown",
        coversWith(oneAssignment, (r, t) => skeletonsEqual(withoutIdentities(r), withoutIdentities(t)))]
];

const problems = failures(FactReader);
for (const p of problems) console.log(`FAIL ${p}`);
console.log(`${vectors.length - new Set(problems.map(p => p.split(" ")[0])).size} of ${vectors.length} fact read vectors pass`);
// The mutant families with nothing changed are the reference.
let missed = failures(withOutputs(outputsWith({}))).length === 0 &&
    failures(coversWith(oneAssignment, skeletonsEqual)).length === 0 ? 0 : 1;
if (missed > 0) console.log("FAIL the mutant family with nothing changed fails a vector");
for (const [label, Mutant] of mutants) {
    if (failures(Mutant).length === 0) { missed++; console.log(`FAIL no fact read vector catches the mutant "${label}"`); }
}
console.log(`${mutants.length - missed} of ${mutants.length} fact read mutants caught`);
process.exit(problems.length === 0 && missed === 0 ? 0 : 1);
