// Random chains (jinaga-spec#165, T1): the evidence for what docs/findings.md,
// "The first tier: chains", argues and does not prove. Each is a chain apart by
// construction (fresh labels); on each, the feeds cut as written must equal
// the canonical ones (proved, chain_canonFeeds) and the dependent ones
// (argued), and be bridged (proved, chain_bridged).
//
//   cd ports/typescript && npx tsx ../../scripts/measure-tiers/random-chains.mts 2000 7
//
// Arguments: how many specifications, and the seed. Prints the counts.
import { isDeepStrictEqual } from "node:util";
import { writtenFeedsOf, dependentFeedsOf } from "../../ports/typescript/feed-builder.ts";
import { canonFeedsOf } from "../../ports/typescript/canon-order.ts";
import { isChain } from "../../ports/typescript/chain.ts";
import { isBridged, isWellFormed } from "../../ports/typescript/well-formed.ts";
import { isApart } from "../../ports/typescript/established.ts";
let seed = Number(process.argv[3] ?? 1);
const rand = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed / 2147483648; };
const below = (n: number) => Math.floor(rand() * n);
const pick = <T,>(xs: T[]) => xs[below(xs.length)];
let fresh = 0;
const types = ["A", "B", "C"];
type L = [string, string];
const path = ([p, pt]: L) => ({ type: "path", rolesLeft: [{ name: pt.toLowerCase(), predecessorType: pt }], labelRight: p, rolesRight: [] });
function genChain(depth: number, targets: L[], n: number): any[] {
    let prev = targets; const out: any[] = [];
    for (let i = 0; i < n; i++) {
        const type = pick(types), name = `x${fresh++}`;
        const cs: any[] = [path(pick(prev))];
        if (depth < 3 && below(2) === 0) cs.push({ type: "existential", exists: below(3) === 0, matches: genChain(depth + 1, [[name, type]], below(2) + 1) });
        out.push({ unknown: { name, type }, conditions: cs }); prev = [[name, type]];
    }
    return out;
}
function genProj(givens: L[], enc: L[], labels: string[], depth: number): any {
    const comps: any[] = labels.map(l => ({ type: "fact", name: l, label: l }));
    for (let i = below(3); i > 0; i--) {
        const ms = genChain(1, enc.length ? enc : givens, below(2) + 1);
        const enc2: L[] = [...enc, ...ms.map(m => [m.unknown.name, m.unknown.type] as L)];
        const names = ms.map(m => m.unknown.name);
        comps.push({ type: "specification", name: `k${fresh++}`, matches: ms,
            projection: depth === 0 ? genProj(givens, enc2, names, 1) : { type: "composite", components: names.map(l => ({ type: "fact", name: l, label: l })) } });
    }
    return { type: "composite", components: comps };
}
const n = Number(process.argv[2] ?? 300);
let stats = { notChain: 0, canonDiff: 0, deferDiff: 0, unbridged: 0, feeds: 0, specs: 0 };
for (let i = 0; i < n; i++) {
    fresh = 0;
    const givens: L[] = below(3) === 0 ? [["p1", "R"], ["p2", "A"]] : [["p1", "R"]];
    const ms = genChain(0, givens, below(3));
    const s: any = { given: givens.map(([name, type]) => ({ label: { name, type }, conditions: [] })), matches: ms,
        projection: genProj(givens, ms.map((m: any) => [m.unknown.name, m.unknown.type] as L), ms.map((m: any) => m.unknown.name), 0) };
    if (!isChain(s) || !isWellFormed(s) || !isApart(s)) { stats.notChain++; continue; }
    stats.specs++;
    const w = writtenFeedsOf(s);
    stats.feeds += w.length;
    if (!isDeepStrictEqual(w, canonFeedsOf(structuredClone(s)))) stats.canonDiff++;
    if (!isDeepStrictEqual(w, dependentFeedsOf(s))) { stats.deferDiff++; if (stats.deferDiff <= 2) console.log(JSON.stringify(s)); }
    if (!isBridged(s)) stats.unbridged++;
}
console.log(JSON.stringify(stats));
