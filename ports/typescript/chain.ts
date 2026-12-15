// The chain rule (jinaga-spec#165, T1) and the polar chain rule (T2): a port
// of JinagaSpec/Chain.lean, line for line. No mutants here: they are in
// run-chain-vectors.ts.
//
// A specification is a chain when, after `reduceGivenConditions`, each of its
// levels is a chain of matches, each joined to the one before it:
//   1. A match's first condition is a path condition, and its only one. (First
//      is for the proof that a chain is in canonical order, `inCanonOrder_chain`;
//      no input is known on which the feeds differ without it.) It
//      joins the match before it in its level; the first match of a level
//      joins a given (the specification's own matches), an unknown of any
//      enclosing level (a child's; a given if no enclosing level has a match),
//      or the match the condition is written on (an existential condition's).
//   2. An existential condition has a match, and names, from outside itself,
//      the match it is written on and no other.
//   3. A match has at most one existential condition, of either polarity.
// A polar chain (T2) relaxes clause 3 only:
//   3'. A match has at most one positive and at most one negative existential
//       condition, in either order.

import { freeLabels } from "./feed-builder.ts";
import { reduceGivenConditions } from "./inverse-candidates.ts";
import type { Condition, Label, Match, PathCondition, Projection, Specification } from "./well-formed.ts";

/** The clause of the chain rule a refusal breaks (`ChainClause`). */
export type ChainClause = "joinsBefore" | "namesOnlyHost" | "oneExistential" | "onePerPolarity";

/** A refusal (`ChainError`): the clause, the label of the match it is located at, and the labels at fault. */
export type ChainError = { clause: ChainClause; label: string; names: string[] };

/** `pathsOf` (CanonOrder.lean). */
const pathsOf = (cs: Condition[]): PathCondition[] => cs.flatMap(c => c.type === "path" ? [c] : []);

/** Clause 1 on a match (`joinsFirst`): its first condition is a path condition that joins one of `targets`, and it has no other. */
const joinsFirst = (targets: string[], cs: Condition[]): boolean =>
    cs.length > 0 && cs[0].type === "path"
        ? targets.includes(cs[0].labelRight) && pathsOf(cs.slice(1)).length === 0
        : false;

/** The number of existential conditions among the conditions (`existentialCount`). */
const existentialCount = (cs: Condition[]): number => cs.filter(c => c.type !== "path").length;

/** The number of existential conditions of the polarity `e` among the conditions (`polarCount`). */
const polarCount = (e: boolean, cs: Condition[]): number => cs.filter(c => c.type !== "path" && c.exists === e).length;

/** Clause 3 on a match's conditions (`oneExistential`): at most one existential condition, or, `polar`, at most one of each polarity. */
const oneExistential = (polar: boolean, cs: Condition[]): boolean =>
    polar ? polarCount(true, cs) <= 1 && polarCount(false, cs) <= 1 : existentialCount(cs) <= 1;

/** The clause 3 a refusal names (`clause3`). */
const clause3 = (polar: boolean): ChainClause => polar ? "onePerPolarity" : "oneExistential";

/** The refusals of a level whose first match may join `targets` (`matchesErrors`). */
function matchesErrors(polar: boolean, targets: string[], ms: Match[]): ChainError[] {
    if (ms.length === 0) return [];
    const [{ unknown: u, conditions: cs }, ...rest] = ms;
    return [
        ...(joinsFirst(targets, cs) ? [] : [{ clause: "joinsBefore" as const, label: u.name, names: pathsOf(cs).map(p => p.labelRight) }]),
        ...(oneExistential(polar, cs) ? [] : [{ clause: clause3(polar), label: u.name, names: [] }]),
        ...conditionsErrors(polar, u.name, cs),
        ...matchesErrors(polar, [u.name], rest)
    ];
}

/** The refusals of the existential conditions written on the match `host` (`conditionsErrors`). */
function conditionsErrors(polar: boolean, host: string, cs: Condition[]): ChainError[] {
    if (cs.length === 0) return [];
    const [c, ...rest] = cs;
    if (c.type === "path") return conditionsErrors(polar, host, rest);
    const free = freeLabels(c);
    return [
        ...(c.matches.length > 0 && free.every(l => l === host) ? [] : [{ clause: "namesOnlyHost" as const, label: host, names: free.filter(l => l !== host) }]),
        ...matchesErrors(polar, [host], c.matches),
        ...conditionsErrors(polar, host, rest)
    ];
}

/** What a child specification's first match may join (`childTargets`). */
const childTargets = (givens: string[], enclosing: string[]): string[] => enclosing.length === 0 ? givens : enclosing;

/** The refusals of the child specifications of a projection (`projectionErrors`). */
function projectionErrors(polar: boolean, givens: string[], enclosing: string[], p: Projection): ChainError[] {
    const children = p.type === "composite"
        ? p.components.flatMap(c => c.type === "specification" ? [c] : [])
        : [];
    return children.flatMap(c => [
        ...matchesErrors(polar, childTargets(givens, enclosing), c.matches),
        ...projectionErrors(polar, givens, [...enclosing, ...c.matches.map(m => m.unknown.name)], c.projection)
    ]);
}

/** The located refusals of the chain rule, or, `polar`, the polar chain rule (`chainErrorsBy`), of a specification whose givens carry no conditions. */
export function chainErrorsBy(polar: boolean, s: Specification): ChainError[] {
    const gs = s.given.map(g => g.label.name);
    return [...matchesErrors(polar, gs, s.matches), ...projectionErrors(polar, gs, s.matches.map(m => m.unknown.name), s.projection)];
}

/** `chainErrors`. */
export const chainErrors = (s: Specification): ChainError[] => chainErrorsBy(false, s);

/** `polarChainErrors`. */
export const polarChainErrors = (s: Specification): ChainError[] => chainErrorsBy(true, s);

/** The chain rule on a specification whose givens may carry conditions: read after they are reduced (`ConditionedSpecification.chainErrors`). */
export const conditionedChainErrors = (s: Specification): ChainError[] => chainErrors(reduceGivenConditions(s));

/** `ConditionedSpecification.polarChainErrors`. */
export const conditionedPolarChainErrors = (s: Specification): ChainError[] => polarChainErrors(reduceGivenConditions(s));

/**
 * A chain (`isChain`). The tier is `isApart && isChain`, on the specification
 * reduced (`reduceGivenConditions`) and renamed apart (`withDistinctLabels`,
 * which makes it apart if its descendants are well formed and its givens named
 * once): a chain that is not apart, its sibling conditions reusing a label, can
 * have feeds cut as written that differ from the canonical ones
 * (`chain_tier_renamed`, vector `reused-label`).
 */
export const isChain = (s: Specification): boolean => chainErrors(s).length === 0;

/** A polar chain (`isPolarChain`): the second tier is `isApart && isPolarChain`, read as the first (`polarChain_tier_renamed`). */
export const isPolarChain = (s: Specification): boolean => polarChainErrors(s).length === 0;

/** Each match's conditions that `p` selects, given the match's unknown, moved
 * after its others, each part in its order, at every depth (`lastIn`). */
export const lastIn = (p: (u: Label, c: Condition) => boolean, ms: Match[]): Match[] => ms.map(({ unknown, conditions }) => {
    const cs = conditions.map(c => c.type === "path" ? c : { ...c, matches: lastIn(p, c.matches) });
    return { unknown, conditions: [...cs.filter(c => !p(unknown, c)), ...cs.filter(c => p(unknown, c))] };
});

const lastProjection = (p: (u: Label, c: Condition) => boolean, q: Projection): Projection =>
    q.type !== "composite" ? q : {
        type: "composite", components: q.components.map(c => c.type !== "specification" ? c :
            { ...c, matches: lastIn(p, c.matches), projection: lastProjection(p, c.projection) })
    };

/** The specification with each match's conditions that `p` selects moved
 * last, at every depth and in every child specification (`Specification.lastBy`). */
export const lastBy = (p: (u: Label, c: Condition) => boolean, s: Specification): Specification =>
    ({ ...s, matches: lastIn(p, s.matches), projection: lastProjection(p, s.projection) });
