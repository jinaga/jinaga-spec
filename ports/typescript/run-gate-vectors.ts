// Runs the gate vectors (vectors/gate/) against gate.ts (jinaga-spec#165, T3).
//
//   npm run --silent gate
//
// Each vector is a specification with conditions on its givens, and the
// refusals of the third tier on it. The port's gate must give the vector's
// `gated`, its renaming the vector's `renamed`, and its refusals the vector's
// `errors`, in order. Against the port's feed builder it checks `gate_tier`:
// renamed apart, a chain through its gate has no product feed and its feeds
// cut as written have the canonical keys; and, checked not proved, that the
// gate keeps the reduction's feed keys. On the chain vectors without
// conditions on a given, the third tier decides as the first
// (`gateChain_of_chain`).
//
// Mutants of the tier, here and not in the port, each of which some vector
// must catch (the Lean generator checks the same, `gateMutants`, Vectors.lean).
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { canonFeedsOf } from "./canon-order.ts";
import { isApart, readKey } from "./established.ts";
import { withDistinctLabels } from "./distinct-labels.ts";
import { isChain } from "./chain.ts";
import { gateChainErrors, gateGivenConditions, inGateTier, isGateChain } from "./gate.ts";
import { writtenFeedsOf } from "./feed-builder.ts";
import { reduceGivenConditions } from "./inverse-candidates.ts";
import { relabel, relabelMatches } from "./writings.ts";
import { isBridged } from "./well-formed.ts";
import type { Specification } from "./well-formed.ts";

const here = dirname(fileURLToPath(import.meta.url));
const read = (dir: string) => readdirSync(dir).filter(f => f.endsWith(".json")).sort()
    .map(file => JSON.parse(readFileSync(join(dir, file), "utf8")));
const vectors = read(resolve(here, "../../vectors/gate"));
const chainVectors = read(resolve(here, "../../vectors/chain"));

const keys = (fs: Specification[]) => JSON.stringify(fs.map(f => readKey(f)));
const renamedOf = (s: Specification) => withDistinctLabels(structuredClone(s) as any) as Specification;
/** `gate_tier`'s conclusion: no product feed, and the renamed read's feeds cut as written have the canonical keys. */
const conclusion = (s: Specification) =>
    isBridged(s) && keys(writtenFeedsOf(renamedOf(s) as any)) === keys(canonFeedsOf(structuredClone(s)));

/** The gate with the given named by the gate in a part only (`gatePartly`). */
function gatePartly(conds: boolean, body: boolean, proj: boolean, s: Specification): Specification {
    const first = s.given.find(g => (g.conditions ?? []).length > 0);
    if (!first) return s;
    const x = reduceGivenConditions(s).matches[0].unknown.name;
    const σ = (l: string) => l === first.label.name ? x : l;
    const conditions = s.given.flatMap(g => g.conditions ?? []);
    const renamed = relabel(σ, s);
    return {
        given: s.given.map(g => ({ label: g.label, conditions: [] })),
        matches: [
            {
                unknown: { name: x, type: first.label.type },
                conditions: [{ type: "path", rolesLeft: [], labelRight: first.label.name, rolesRight: [] },
                    ...(conds ? conditions.map(c => ({ ...c, matches: relabelMatches(σ, c.matches) })) : conditions)]
            },
            ...(body ? renamed.matches : s.matches)
        ],
        projection: proj ? renamed.projection : s.projection
    };
}

/** The match after the first read as joining the first if it joins any given, or the first's given (`afterGateJoins`). */
function afterGateJoins(anyGiven: boolean, s: Specification): Specification {
    const [gate, next, ...rest] = s.matches;
    if (!gate || !next || next.conditions.length === 0 || next.conditions[0].type !== "path") return s;
    const pc = next.conditions[0];
    const q = gate.conditions[0];
    const gs = q?.type !== "path" ? [] : anyGiven ? s.given.map(g => g.label.name) : [q.labelRight];
    if (!gs.includes(pc.labelRight)) return s;
    return { ...s, matches: [gate, { ...next, conditions: [{ ...pc, labelRight: gate.unknown.name }, ...next.conditions.slice(1)] }, ...rest] };
}

type Mutant = { normalize: (s: Specification) => Specification; accepts: (s: Specification) => boolean };
const mutants: [string, Mutant][] = [
    ["the checker reads the given as the gate; feeds from the reduction (teach the checkers)",
        { normalize: reduceGivenConditions, accepts: isGateChain }],
    ["the issue's exemption, literally: the reduction, the match after the gate may join its given",
        { normalize: reduceGivenConditions, accepts: s => isChain(afterGateJoins(false, reduceGivenConditions(s))) }],
    ["the moved conditions name the gate, the matches and projection still the given; the checker reads the given as the gate",
        { normalize: s => gatePartly(true, false, false, s), accepts: isGateChain }],
    ["child specifications still name the given",
        { normalize: s => gatePartly(true, true, false, s), accepts: s => isChain(gatePartly(true, true, false, s)) }],
    ["the match after the gate may join any given",
        { normalize: gateGivenConditions, accepts: s => isChain(afterGateJoins(true, gateGivenConditions(s))) }],
    ["checked on the reduction (the first tier)",
        { normalize: reduceGivenConditions, accepts: s => isChain(reduceGivenConditions(s)) }]
];

let failures = 0;
const fail = (msg: string) => { failures++; console.log(`FAIL ${msg}`); };
const strip = (s: Specification) => ({ ...s, given: s.given.map(g => ({ label: g.label, conditions: g.conditions ?? [] })) });

for (const v of vectors) {
    const gated = gateGivenConditions(v.specification);
    if (!isDeepStrictEqual(strip(gated), strip(v.gated))) fail(`${v.name}: the gate differs`);
    if (!isDeepStrictEqual(strip(gatePartly(true, true, true, v.specification)), strip(gated))) fail(`${v.name}: gatePartly(true, true, true) is not the gate`);
    const errors = gateChainErrors(v.specification);
    if (!isDeepStrictEqual(errors, v.errors)) fail(`${v.name}: refusals ${JSON.stringify(errors)}, expected ${JSON.stringify(v.errors)}`);
    if (isGateChain(v.specification) !== v.gateChain) fail(`${v.name}: gateChain is not ${v.gateChain}`);
    if (isApart(gated) !== v.apart) fail(`${v.name}: apart is not ${v.apart}`);
    if ((keys(writtenFeedsOf(gated as any)) === keys(canonFeedsOf(structuredClone(gated)))) !== v.writtenEqualsCanonical)
        fail(`${v.name}: the feeds cut as written are canonical: ${!v.writtenEqualsCanonical}`);
    if (isBridged(gated) !== v.bridged) fail(`${v.name}: bridged is not ${v.bridged}`);
    const reduced = reduceGivenConditions(v.specification);
    if (isBridged(reduced) !== v.reducedBridged) fail(`${v.name}: the reduction's bridged is not ${v.reducedBridged}`);
    if ((keys(canonFeedsOf(structuredClone(gated))) === keys(canonFeedsOf(structuredClone(reduced)))) !== v.keysAsReduced)
        fail(`${v.name}: the gate keeps the reduction's keys: ${!v.keysAsReduced}`);
    const renamed = renamedOf(gated);
    if (!isDeepStrictEqual(strip(renamed), strip(v.renamed))) fail(`${v.name}: the renaming differs`);
    if (inGateTier(v.specification) !== isChain(renamed)) fail(`${v.name}: inGateTier is not the chain rule renamed apart`);
    // gate_tier, from the client's one check.
    if (inGateTier(v.specification) && !conclusion(gated)) fail(`${v.name}: renamed apart a chain, its feeds a product or not canonical`);
}
// gateChain_of_chain: without conditions on a given, the third tier is the first.
for (const v of chainVectors)
    if (v.specification.given.every((g: any) => (g.conditions ?? []).length === 0) && isGateChain(v.specification) !== v.chain)
        fail(`chain vector ${v.name}: through the gate, decided otherwise`);
for (const [label, mu] of mutants) {
    const catches = vectors.filter(v => mu.accepts(v.specification) !== v.gateChain ||
        (mu.accepts(v.specification) && !conclusion(mu.normalize(v.specification)))).map(v => v.name);
    if (catches.length === 0) fail(`no vector catches the gate mutant "${label}"`);
    else console.log(`gate mutant "${label}": caught by ${catches.join(", ")}`);
}
if (failures > 0) { console.log(`${failures} gate vector failures`); process.exit(1); }
console.log(`${vectors.length} gate vectors pass`);
