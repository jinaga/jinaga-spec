// Runs the context-chain vectors (vectors/context-chain/) against
// context-chain.ts (jinaga-spec#165, T4).
//
//   npm run --silent context-chain
//
// Each vector is a specification, its givens' conditions included, and the
// refusals of the context-chain rule on it after `reduceGivenConditions`. The
// port's reduction must give the vector's `reduced`, its renaming the
// vector's `renamed`, its sort (`sortPaths`) the vector's `sorted`, and its
// refusals the vector's `errors`, in order. Whether the feeds cut as written,
// and the feeds of the sorted specification cut as written, are the feeds in
// canonical order must be `writtenEqualsCanonical` and
// `sortedEqualsCanonical`. On each context chain apart, it checks the theorems
// of Proofs/ContextChainFeeds.lean against the port's feed builder: sorted and
// cut as written, the feeds are the feeds in canonical order
// (`contextChain_canonFeeds`), and none is a product (`contextChain_bridged`).
// On a chain or polar chain, sorting only moves each match's positive
// condition after its negative one, at every depth
// (`Specification.ChainBy.sortPaths`; on a chain of the first tier that
// changes nothing, `Specification.Chain.positivesLast_eq`).
//
// Mutants of the rule, here and not in the port, each of which some vector
// must catch (the Lean generator checks the same, `contextChainMutants`,
// Vectors.lean).
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { canonFeedsOf } from "./canon-order.ts";
import { isApart, readKey } from "./established.ts";
import { withDistinctLabels } from "./distinct-labels.ts";
import { isPolarChain } from "./chain.ts";
import { conditionedContextChainErrors, contextChainErrors, isContextChain, sortPaths } from "./context-chain.ts";
import { freeLabels, writtenFeedsOf } from "./feed-builder.ts";
import { reduceGivenConditions } from "./inverse-candidates.ts";
import { isBridged } from "./well-formed.ts";
import type { Component, Condition, Match, PathCondition, Projection, Specification } from "./well-formed.ts";

// `Specification.positivesLast` (Proofs/PositivesLast.lean): each match's
// positive condition moved after the rest, at every depth.
const isPositive = (c: Condition): boolean => c.type !== "path" && c.exists;
const posLastIn = (ms: Match[]): Match[] => ms.map(m => {
    const cs = m.conditions.map(c => c.type === "path" ? c : { ...c, matches: posLastIn(c.matches) });
    return { ...m, conditions: [...cs.filter(c => !isPositive(c)), ...cs.filter(isPositive)] };
});
const posLastProjection = (p: Projection): Projection => p.type !== "composite" ? p : {
    ...p,
    components: p.components.map((c: Component) => c.type !== "specification" ? c :
        { ...c, matches: posLastIn(c.matches), projection: posLastProjection(c.projection) })
};
const positivesLast = (s: Specification): Specification =>
    ({ ...s, matches: posLastIn(s.matches), projection: posLastProjection(s.projection) });

const here = dirname(fileURLToPath(import.meta.url));
const vectorsDir = resolve(here, "../../vectors/context-chain");
const vectors = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()
    .map(file => JSON.parse(readFileSync(join(vectorsDir, file), "utf8")));

type Mutant = {
    laterJoinsContext?: boolean; keyGate?: boolean; repeatedPath?: boolean; pathFirst?: boolean;
    onePath?: boolean; hostOnly?: boolean; childNoContext?: boolean; noClause3?: boolean; oneExistential?: boolean;
};

const pathsOf = (cs: Condition[]): PathCondition[] => cs.flatMap(c => c.type === "path" ? [c] : []);
const nodup = (ps: PathCondition[]) => ps.every((p, i) => ps.findIndex(q => isDeepStrictEqual(p, q)) === i);

function mutantMatches(mu: Mutant, ctx: string[], extra: string[], targets: string[], earlier: string[], ms: Match[]): boolean {
    if (ms.length === 0) return true;
    const [{ unknown: u, conditions: cs }, ...rest] = ms;
    const ps = pathsOf(cs);
    const firstNonPath = cs.findIndex(c => c.type !== "path");
    const c1 = ps.some(p => targets.includes(p.labelRight)) &&
        ps.every(p => targets.includes(p.labelRight) || extra.includes(p.labelRight)) &&
        (mu.repeatedPath || nodup(ps)) && (!mu.onePath || ps.length === 1) &&
        (!mu.pathFirst || firstNonPath < 0 || cs.slice(firstNonPath).every(c => c.type !== "path"));
    const es = cs.flatMap(c => c.type === "path" ? [] : [c]);
    const c3 = mu.noClause3 || (mu.oneExistential ? es.length <= 1
        : es.filter(e => e.exists).length <= 1 && es.filter(e => !e.exists).length <= 1);
    const inner = [...(mu.hostOnly ? [] : ctx), ...(mu.keyGate ? earlier : []), u.name];
    const c2 = es.every(e => e.matches.length > 0 && freeLabels(e).every(l => inner.includes(l)) &&
        mutantMatches(mu, inner, inner, [u.name], [], e.matches));
    return c1 && c2 && c3 && mutantMatches(mu, ctx, mu.laterJoinsContext ? ctx : [], [u.name], [...earlier, u.name], rest);
}

function mutantProjection(mu: Mutant, givens: string[], enc: string[], p: Projection): boolean {
    const children = p.type === "composite" ? p.components.flatMap(c => c.type === "specification" ? [c] : []) : [];
    return children.every(c => {
        const ctx = [...givens, ...enc];
        return mutantMatches(mu, ctx, mu.childNoContext ? [] : ctx, enc.length === 0 ? givens : enc, [], c.matches) &&
            mutantProjection(mu, givens, [...enc, ...c.matches.map(m => m.unknown.name)], c.projection);
    });
}

function mutantIsContextChain(mu: Mutant, s0: Specification): boolean {
    const s = reduceGivenConditions(s0);
    const gs = s.given.map(g => g.label.name);
    return mutantMatches(mu, gs, gs, gs, [], s.matches) && mutantProjection(mu, gs, s.matches.map(m => m.unknown.name), s.projection);
}

const mutants: [string, Mutant][] = [
    ["a later match may join the context", { laterJoinsContext: true }],
    ["an existential condition may join an earlier match of its host's level (the key gate)", { keyGate: true }],
    ["a path condition may be written twice", { repeatedPath: true }],
    ["the path conditions must be written first (T1)", { pathFirst: true }],
    ["a match has one path condition (T1)", { onePath: true }],
    ["an existential condition joins its host only (T1)", { hostOnly: true }],
    ["a child joins only what it may join first", { childNoContext: true }],
    ["no limit on a match's existential conditions", { noClause3: true }],
    ["at most one existential condition on a match (T1)", { oneExistential: true }]
];

let failures = 0;
const fail = (msg: string) => { failures++; console.log(`FAIL ${msg}`); };
const strip = (s: Specification) => ({ ...s, given: s.given.map(g => ({ label: g.label, conditions: g.conditions ?? [] })) });
const canonical = (s: Specification, t: Specification) =>
    isDeepStrictEqual(writtenFeedsOf(structuredClone(t) as any), canonFeedsOf(structuredClone(s)));

for (const v of vectors) {
    const reduced = reduceGivenConditions(v.specification);
    if (!isDeepStrictEqual(strip(reduced), strip(v.reduced))) fail(`${v.name}: the reduction differs`);
    const errors = conditionedContextChainErrors(v.specification);
    if (!isDeepStrictEqual(errors, v.errors)) fail(`${v.name}: refusals ${JSON.stringify(errors)}, expected ${JSON.stringify(v.errors)}`);
    if (isContextChain(reduced) !== v.contextChain || isDeepStrictEqual(contextChainErrors(reduced), []) !== v.contextChain)
        fail(`${v.name}: context chain is not ${v.contextChain}`);
    if (isApart(reduced) !== v.apart) fail(`${v.name}: apart is not ${v.apart}`);
    if (mutantIsContextChain({}, v.specification) !== v.contextChain) fail(`${v.name}: the unmutated rule decides it otherwise`);
    const sorted = sortPaths(reduced);
    if (!isDeepStrictEqual(strip(sorted), strip(v.sorted))) fail(`${v.name}: the sort differs`);
    if (!isDeepStrictEqual(sortPaths(sorted), sorted)) fail(`${v.name}: sorting twice is not sorting once`);
    if (canonical(reduced, reduced) !== v.writtenEqualsCanonical) fail(`${v.name}: the feeds cut as written are canonical: ${!v.writtenEqualsCanonical}`);
    if (canonical(reduced, sorted) !== v.sortedEqualsCanonical) fail(`${v.name}: the feeds sorted are canonical: ${!v.sortedEqualsCanonical}`);
    const renamed = withDistinctLabels(structuredClone(reduced) as any) as Specification;
    if (!isDeepStrictEqual(strip(renamed), strip(v.renamed))) fail(`${v.name}: the renaming differs`);
    if (isPolarChain(reduced) && (!v.contextChain || !isDeepStrictEqual(strip(sorted), strip(positivesLast(reduced)))))
        fail(`${v.name}: a chain not a context chain whose sort only moves positive conditions last`);
    if (v.contextChain && v.apart) {
        // contextChain_canonFeeds and contextChain_bridged.
        if (!canonical(reduced, sorted)) fail(`${v.name}: sorted, the feeds cut as written are not canonical`);
        if (!isBridged(reduced)) fail(`${v.name}: a feed is a product`);
    }
    if (v.contextChain && !v.apart) {
        // contextChain_tier_renamed.
        const keys = (fs: Specification[]) => JSON.stringify(fs.map(f => readKey(f)));
        if (!isContextChain(renamed) || !isApart(renamed) ||
            keys(writtenFeedsOf(sortPaths(renamed) as any)) !== keys(canonFeedsOf(structuredClone(reduced))))
            fail(`${v.name}: renamed apart, not a context chain apart with the canonical keys`);
    }
}
for (const [label, mu] of mutants) {
    const catches = vectors.filter(v => mutantIsContextChain(mu, v.specification) !== v.contextChain).map(v => v.name);
    if (catches.length === 0) fail(`no vector catches the context-chain mutant "${label}"`);
    else console.log(`context-chain mutant "${label}": caught by ${catches.join(", ")}`);
}
if (failures > 0) { console.log(`${failures} context-chain vector failures`); process.exit(1); }
console.log(`${vectors.length} context-chain vectors pass`);
