// The third tier (jinaga-spec#165, T3): a port of JinagaSpec/Gate.lean, line
// for line. No mutants here: they are in run-gate-vectors.ts.
//
// `reduceGivenConditions` moves the conditions on a given `g` onto a new first
// match, the gate `x: T [x = g, ...]`, after which `x` and `g` name one fact.
// `gateGivenConditions` reduces, and names the gate wherever the given it is
// bound to was named: in the moved conditions, the matches and the
// projection, child specifications included. Only the gate's `x = g` still
// names `g`. It reads what the reduction reads (`read_gateGivenConditions`).
// The third tier is the chain rule on the specification through its gate.

import { chainErrors, type ChainError } from "./chain.ts";
import { reduceGivenConditions } from "./inverse-candidates.ts";
import { relabel, relabelMatches } from "./writings.ts";
import { givensNamedOnce, isWellFormed, type Specification } from "./well-formed.ts";
import { isChain } from "./chain.ts";
import { withDistinctLabels } from "./distinct-labels.ts";

/** The label `y` in place of `g`, and every other label as it is (`substLabel`). */
const substLabel = (g: string, y: string) => (l: string): string => l === g ? y : l;

/**
 * Reduce the conditions on the givens onto a gate, and name the gate wherever
 * the given it is bound to was named (`gateGivenConditions`). Its label is
 * `reduceGivenConditions`' (`givenConditionsLabel`).
 */
export function gateGivenConditions(s: Specification): Specification {
    const first = s.given.find(g => (g.conditions ?? []).length > 0);
    if (!first) return s;
    const x = reduceGivenConditions(s).matches[0].unknown.name;
    const σ = substLabel(first.label.name, x);
    const conditions = s.given.flatMap(g => g.conditions ?? []);
    const body = relabel(σ, s);
    return {
        given: s.given.map(g => ({ label: g.label, conditions: [] })),
        matches: [
            {
                unknown: { name: x, type: first.label.type },
                conditions: [
                    { type: "path", rolesLeft: [], labelRight: first.label.name, rolesRight: [] },
                    ...conditions.map(c => ({ ...c, matches: relabelMatches(σ, c.matches) }))
                ]
            },
            ...body.matches
        ],
        projection: body.projection
    };
}

/** The located refusals of the third tier: the chain rule's, through the gate (`gateChainErrors`). */
export const gateChainErrors = (s: Specification): ChainError[] => chainErrors(gateGivenConditions(s));

/**
 * Through its gate, a chain (`isGateChain`). It does not rename apart: as for
 * `isChain`, a chain through its gate whose sibling conditions reuse a label
 * is not apart, and its feeds cut as written can differ from the canonical
 * ones (`given-condition-shares-a-name`). The caller renames, or uses
 * `inGateTier`.
 */
export const isGateChain = (s: Specification): boolean => gateChainErrors(s).length === 0;

/**
 * The third tier, as a client checks it (`inGateTier`), everything `gate_tier`
 * assumes: through the gate, every descendant well formed (`isWellFormed` is
 * deep), the givens named once, and, renamed apart (`withDistinctLabels`), a chain.
 */
export function inGateTier(s: Specification): boolean {
    const gated = gateGivenConditions(s);
    return isWellFormed(gated) && givensNamedOnce(gated) && isChain(withDistinctLabels(structuredClone(gated) as any) as Specification);
}
