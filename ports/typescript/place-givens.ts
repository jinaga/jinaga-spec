/**
 * Placement onto the givens (`Specification.placeGivens`,
 * JinagaSpec/PlaceGivens.lean, jinaga-spec#165 T14), ported line for line.
 *
 * Each level is placed first (`place`, feed-builder.ts): every existential
 * condition on the last match of its level it names, or on the first if it
 * names none. Then each top-level condition that names no top-level match is
 * lifted onto a gate, `x: T [x = g, conditions]`, one per given, in the givens'
 * order, before the matches. Its given is the first that the level's path
 * conditions join and that the condition's own path conditions name; with
 * none, the condition stays. Proven to keep what a replica reads, child
 * specifications included, on a well-formed read (every descendant), on a
 * graph that holds each fact once (for rows in order and as often; as sets,
 * on any graph) (`placeGivens_readsOf`, `placeGivens_reads`). Every
 * replica store holds each fact once (`Replicator.run_nodup`).
 * Reads and rules are cut from it (`feedForm`, ./content-proof.ts,
 * jinaga-spec#165 T15).
 */
import { freeLabels, paths, place } from "./feed-builder.ts";
import { usedGivens } from "./well-formed.ts";
import type { Condition, Label, Match, Specification } from "./well-formed.ts";
import { labelsIn, relabelMatches } from "./writings.ts";

/** The first `k` of `given`, `given2`, `given3`, ... not in `used` (`freshLabels`). */
export function freshLabels(used: string[], k: number): string[] {
    const out: string[] = [];
    for (let i = 1; out.length < k; i++) {
        const x = i === 1 ? "given" : `given${i}`;
        if (!used.includes(x)) out.push(x);
    }
    return out;
}

/** The given a top-level condition is lifted onto, if any (`givenHost`). */
export function givenHost(given: { label: Label }[], ms: Match[], c: Condition): Label | undefined {
    if (c.type === "path") return undefined;
    if (ms.some(m => freeLabels(c).includes(m.unknown.name))) return undefined;
    return usedGivens(usedGivens(given, ms.map(paths)), c.matches.map(paths))[0]?.label;
}

const sameLabel = (a: Label | undefined, b: Label) => a !== undefined && a.name === b.name && a.type === b.type;

/** The gate of the first link whose given is `l`, or `l` (`gateLabel`). */
const gateLabel = (links: [Label, string][]) => (l: string): string => links.find(([g]) => g.name === l)?.[1] ?? l;

/**
 * Each condition `givenHost` places onto a gate bound to its given, and the
 * gate named in the matches where they named its given (`Specification.liftGivens`,
 * jinaga-spec#165 T18).
 */
export function liftGivens(s: Specification): Specification {
    const host = (c: Condition) => givenHost(s.given, s.matches, c);
    const lifted = s.matches.flatMap(m => m.conditions.filter(c => host(c) !== undefined));
    const onto = s.given.filter(g => lifted.some(c => sameLabel(host(c), g.label)));
    const xs = freshLabels([...s.given.map(g => g.label.name), ...labelsIn(s)], onto.length);
    const gates: Match[] = onto.map((g, i) => ({
        unknown: { name: xs[i], type: g.label.type },
        conditions: [{ type: "path", rolesLeft: [], labelRight: g.label.name, rolesRight: [] } as Condition,
            ...lifted.filter(c => sameLabel(host(c), g.label))]
    }));
    const kept = s.matches.map(m => ({ unknown: m.unknown, conditions: m.conditions.filter(c => host(c) === undefined) }));
    return { ...s, matches: [...gates, ...relabelMatches(gateLabel(onto.map((g, i) => [g.label, xs[i]])), kept)] };
}

/** The specification placed onto its givens (`Specification.placeGivens`). */
export const placeGivens = (s: Specification): Specification => liftGivens(place(s));
