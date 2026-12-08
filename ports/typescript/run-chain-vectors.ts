// Runs the chain vectors (vectors/chain/, jinaga-spec#165, T1) and the polar
// chain vectors (vectors/polar-chain/, T2) against chain.ts.
//
//   npm run --silent chain
//
// Each vector is a specification, its givens' conditions included, and the
// refusals of the chain rule (a vector with `chain`) or the polar chain rule
// (a vector with `polarChain`) on it after `reduceGivenConditions`. The port's
// reduction must give the vector's `reduced`, its renaming the vector's
// `renamed`, and its refusals the vector's `errors`, in order. Whether the
// feeds cut as written have the canonical keys must be
// `writtenEqualsCanonical`. On each chain apart, it checks the theorems of
// Proofs/ChainFeeds.lean against the port's feed builder: the feeds cut as
// written are the feeds in canonical order (`chain_canonFeeds`), and none is
// a product (`chain_bridged`); `polarChain_tier` for a polar chain. On a chain not apart (`reused-label`), the
// feeds may differ, and renamed apart it is a chain apart whose feeds are the
// canonical ones (`chain_tier_renamed`).
//
// Mutants of the rule, here and not in the port, each of which some vector
// must catch (the Lean generator checks the same, `chainMutants` and
// `polarMutants`, Vectors.lean).
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { canonFeedsOf } from "./canon-order.ts";
import { isApart, readKey } from "./established.ts";
import { withDistinctLabels } from "./distinct-labels.ts";
import { chainErrorsBy, conditionedChainErrors, conditionedPolarChainErrors } from "./chain.ts";
import { freeLabels, writtenFeedsOf } from "./feed-builder.ts";
import { reduceGivenConditions } from "./inverse-candidates.ts";
import { isBridged } from "./well-formed.ts";
import type { Condition, Match, Projection, Specification } from "./well-formed.ts";

const here = dirname(fileURLToPath(import.meta.url));
const read = (dir: string) => {
    const vectorsDir = resolve(here, "../../vectors", dir);
    return readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()
        .map(file => JSON.parse(readFileSync(join(vectorsDir, file), "utf8")));
};

type Mutant = {
    polar?: boolean; childMayJoinGiven?: boolean; joinAnyEarlier?: boolean; pathAnywhere?: boolean; noClause3?: boolean;
    negativesOnly?: boolean; positivesOnly?: boolean; negativeFirst?: boolean; positiveFirst?: boolean;
    flattenedNegatives?: boolean; emptyExistential?: boolean; lastEnclosing?: boolean; beforeReduction?: boolean;
};

const pathsOf = (cs: Condition[]) => cs.flatMap(c => c.type === "path" ? [c] : []);

function mutantMatches(mu: Mutant, targets: string[], earlier: string[], ms: Match[]): boolean {
    if (ms.length === 0) return true;
    const [{ unknown: u, conditions: cs }, ...rest] = ms;
    const ps = pathsOf(cs);
    const allowed = mu.joinAnyEarlier ? [...targets, ...earlier] : targets;
    const c1 = mu.pathAnywhere
        ? ps.length === 1 && allowed.includes(ps[0].labelRight)
        : cs.length > 0 && cs[0].type === "path" && allowed.includes(cs[0].labelRight) && pathsOf(cs.slice(1)).length === 0;
    const es = cs.flatMap(c => c.type === "path" ? [] : [c]);
    const pos = es.filter(e => e.exists).length;
    // The negative conditions of the match, and, `flattenedNegatives`, of the
    // matches its positive conditions lift into its level.
    const neg = es.filter(e => !e.exists).length + (mu.flattenedNegatives
        ? es.filter(e => e.exists).flatMap(e => e.matches.flatMap(m => m.conditions.filter(c => c.type !== "path" && !c.exists))).length
        : 0);
    const order = JSON.stringify(es.map(e => e.exists));
    const c3 = mu.noClause3 || (
        mu.negativesOnly ? neg <= 1
        : mu.positivesOnly ? pos <= 1
        : mu.polar ? pos <= 1 && neg <= 1 &&
            (!mu.negativeFirst || order !== "[true,false]") && (!mu.positiveFirst || order !== "[false,true]")
        : es.length <= 1);
    const c2 = es.every(e => (mu.emptyExistential || e.matches.length > 0) &&
        freeLabels(e).every(l => l === u.name) && mutantMatches(mu, [u.name], [], e.matches));
    return c1 && c2 && c3 && mutantMatches(mu, [u.name], [...earlier, u.name], rest);
}

function mutantProjection(mu: Mutant, givens: string[], enc: string[], last: string[], p: Projection): boolean {
    const children = p.type === "composite" ? p.components.flatMap(c => c.type === "specification" ? [c] : []) : [];
    return children.every(c => {
        let t = mu.lastEnclosing ? last : (enc.length === 0 ? givens : enc);
        if (mu.childMayJoinGiven) t = [...t, ...givens];
        const names = c.matches.map(m => m.unknown.name);
        return mutantMatches(mu, t, [], c.matches) &&
            mutantProjection(mu, givens, [...enc, ...names], names.length === 0 ? last : [names[names.length - 1]], c.projection);
    });
}

function mutantIsChain(mu: Mutant, s0: Specification): boolean {
    const s = mu.beforeReduction ? { ...s0, given: s0.given.map(g => ({ label: g.label })) } : reduceGivenConditions(s0);
    const gs = s.given.map(g => g.label.name);
    const names = s.matches.map(m => m.unknown.name);
    return mutantMatches(mu, gs, [], s.matches) &&
        mutantProjection(mu, gs, names, names.length === 0 ? gs : [names[names.length - 1]], s.projection);
}

const chainMutants: [string, Mutant][] = [
    ["a child's first match may join a given", { childMayJoinGiven: true }],
    ["a match may join any earlier match of its level", { joinAnyEarlier: true }],
    ["the path condition may be written after an existential condition", { pathAnywhere: true }],
    ["no limit on a match's existential conditions", { noClause3: true }],
    ["clause 3 counts negative conditions only (the issue's text)", { negativesOnly: true }],
    ["an existential condition may have no match", { emptyExistential: true }],
    ["a child joins the last match of the level enclosing it (variant B)", { lastEnclosing: true }],
    ["checked before the givens' conditions are reduced", { beforeReduction: true }]
];

const polarMutants: [string, Mutant][] = [
    ["the first tier's clause 3: one existential condition", {}],
    ["no limit on a match's existential conditions", { polar: true, noClause3: true }],
    ["any number of positive conditions (the issue's T2)", { polar: true, negativesOnly: true }],
    ["any number of negative conditions", { polar: true, positivesOnly: true }],
    ["the negative condition must be written first", { polar: true, negativeFirst: true }],
    ["the positive condition must be written first", { polar: true, positiveFirst: true }],
    ["count the negative conditions a positive one lifts into the level", { polar: true, flattenedNegatives: true }]
];

let failures = 0;
const fail = (msg: string) => { failures++; console.log(`FAIL ${msg}`); };
const strip = (s: Specification) => ({ ...s, given: s.given.map(g => ({ label: g.label, conditions: g.conditions ?? [] })) });

function run(polar: boolean, vectors: any[], mutants: [string, Mutant][]) {
    const tier = (s: Specification) => chainErrorsBy(polar, s).length === 0;
    const expected = (v: any): boolean => polar ? v.polarChain : v.chain;
    const conditioned = polar ? conditionedPolarChainErrors : conditionedChainErrors;
    for (const v of vectors) {
        const reduced = reduceGivenConditions(v.specification);
        if (!isDeepStrictEqual(strip(reduced), strip(v.reduced))) fail(`${v.name}: the reduction differs`);
        const errors = conditioned(v.specification);
        if (!isDeepStrictEqual(errors, v.errors)) fail(`${v.name}: refusals ${JSON.stringify(errors)}, expected ${JSON.stringify(v.errors)}`);
        if (tier(reduced) !== expected(v)) fail(`${v.name}: in the tier is not ${expected(v)}`);
        if (isApart(reduced) !== v.apart) fail(`${v.name}: apart is not ${v.apart}`);
        if (mutantIsChain({ polar }, v.specification) !== expected(v)) fail(`${v.name}: the unmutated rule decides it otherwise`);
        // isChain_polar.
        if (chainErrorsBy(false, reduced).length === 0 && chainErrorsBy(true, reduced).length !== 0) fail(`${v.name}: a chain and not a polar chain`);
        const keys = (fs: Specification[]) => JSON.stringify(fs.map(f => readKey(f)));
        if ((keys(writtenFeedsOf(reduced as any)) === keys(canonFeedsOf(structuredClone(reduced)))) !== v.writtenEqualsCanonical)
            fail(`${v.name}: the feeds cut as written are canonical: ${!v.writtenEqualsCanonical}`);
        const renamed = withDistinctLabels(structuredClone(reduced) as any) as Specification;
        if (!isDeepStrictEqual(strip(renamed), strip(v.renamed))) fail(`${v.name}: the renaming differs`);
        if (expected(v) && v.apart) {
            // chain_canonFeeds and chain_bridged.
            if (!isDeepStrictEqual(writtenFeedsOf(reduced as any), canonFeedsOf(reduced))) fail(`${v.name}: the feeds cut as written are not canonical`);
            if (!isBridged(reduced)) fail(`${v.name}: a feed is a product`);
        }
        if (expected(v) && !v.apart) {
            // polarChain_tier_renamed: renamed apart, in the tier apart, with the canonical feeds.
            if (!tier(renamed) || !isApart(renamed) || keys(writtenFeedsOf(renamed as any)) !== keys(canonFeedsOf(structuredClone(reduced))))
                fail(`${v.name}: renamed apart, not in the tier apart with the canonical feeds`);
        }
    }
    for (const [label, mu] of mutants) {
        const catches = vectors.filter(v => mutantIsChain(mu, v.specification) !== expected(v)).map(v => v.name);
        if (catches.length === 0) fail(`no vector catches the ${polar ? "polar chain" : "chain"} mutant "${label}"`);
        else console.log(`${polar ? "polar chain" : "chain"} mutant "${label}": caught by ${catches.join(", ")}`);
    }
}

const chainVectors = read("chain");
const polarVectors = read("polar-chain");
run(false, chainVectors, chainMutants);
// The chain vectors that are chains are polar chains, with no refusals.
run(true, [...polarVectors, ...chainVectors.filter(v => v.chain).map(v => ({ ...v, polarChain: true }))], polarMutants);
if (failures > 0) { console.log(`${failures} chain vector failures`); process.exit(1); }
console.log(`${chainVectors.length} chain vectors and ${polarVectors.length} polar chain vectors pass`);
