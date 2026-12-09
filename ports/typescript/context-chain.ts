// The context-chain rule (jinaga-spec#165, T4): a port of
// JinagaSpec/ContextChain.lean, line for line. No mutants here: they are in
// run-context-chain-vectors.ts.
//
// A specification is a context chain when, after `reduceGivenConditions`, each
// of its levels is a chain of matches that may also join the level's context:
//   1. Each match joins the match before it in its level, by a path
//      condition, and by no other; the first match of a level joins one of
//      the level's targets (a given; for a child, an unknown of an enclosing
//      level, or a given if none has a match; for an existential condition,
//      the match it is written on), and may also join the level's context:
//      the givens, the unknowns of the enclosing levels of a child, and, for
//      an existential condition, the context of the level it is in and the
//      match it is written on. No path condition is written twice on a match,
//      and they may be written in any order.
//   2. An existential condition has a match, and names, from outside itself,
//      the match it is written on and the context, and nothing else.
//   3. A match has at most one existential condition of each polarity
//      (T2's clause 3'). The fifth tier (T5) drops this clause: any number
//      of existential conditions on a match, in any order
//      (`contextChainErrorsBy(true, ·)`). Its feeds are cut as written, not
//      sorted, and are not claimed canonical.
//
// The sixth tier (T6, forks, `forkErrors`, `tierErrorsBy(true, true, ·)`)
// widens clause 1: every later match of a level joins a match in scope, an
// earlier match of its level or, in a condition or a child, a match of its
// context (the host, the earlier matches of the host's level, the enclosing
// unknowns), not a given; any further path condition joins anything in scope;
// an existential condition's first match joins its host, and the condition may
// also name the earlier matches of its host's level. With `forks`, a level's
// `ctx` is the givens.
//
// A context chain's feeds cut as written, once each match's path conditions
// are sorted as the canonical order sorts them and its positive condition
// moved after its negative one (`sortPaths`), are its feeds in canonical order.

import { freeLabels } from "./feed-builder.ts";
import { reduceGivenConditions } from "./inverse-candidates.ts";
import { compareKeys, indexIn, listKey, roleKey } from "./label.ts";
import type { Key } from "./label.ts";
import type { ChainError } from "./chain.ts";
import type { Component, Condition, Match, PathCondition, Projection, Specification } from "./well-formed.ts";

/** `pathsOf` (CanonOrder.lean). */
const pathsOf = (cs: Condition[]): PathCondition[] => cs.flatMap(c => c.type === "path" ? [c] : []);

type Role = PathCondition["rolesLeft"][number];
const sameRoles = (a: Role[], b: Role[]): boolean =>
    a.length === b.length && a.every((r, i) => r.name === b[i].name && r.predecessorType === b[i].predecessorType);
/** Structural equality of path conditions, field by field, as Lean's `DecidableEq` compares them. */
const samePath = (p: PathCondition, q: PathCondition): boolean =>
    p.labelRight === q.labelRight && sameRoles(p.rolesLeft, q.rolesLeft) && sameRoles(p.rolesRight, q.rolesRight);

/** No path condition written twice. */
const pathsNodup = (ps: PathCondition[]): boolean => ps.every((p, i) => ps.findIndex(q => samePath(p, q)) === i);

/**
 * Clause 1 on a match (`joinsContext`): some path condition joins one of
 * `targets`, each joins one of `targets` or `extra`, and none is written twice.
 */
const joinsContext = (targets: string[], extra: string[], cs: Condition[]): boolean => {
    const ps = pathsOf(cs);
    return ps.some(p => targets.includes(p.labelRight)) &&
        ps.every(p => targets.includes(p.labelRight) || extra.includes(p.labelRight)) && pathsNodup(ps);
};

/** The number of existential conditions of the polarity `e` among the conditions (`polarCount`). */
const polarCount = (e: boolean, cs: Condition[]): number => cs.filter(c => c.type !== "path" && c.exists === e).length;

/** Clause 3 on a match's conditions (`oneExistential true`): at most one existential condition of each polarity. */
const onePerPolarity = (cs: Condition[]): boolean => polarCount(true, cs) <= 1 && polarCount(false, cs) <= 1;

/**
 * The refusals of a level whose context is `ctx`, whose next match joins one of
 * `targets` and may also join `extra` (`ctxMatchesErrors`). Unless `forks`, a
 * later match joins the one before it and nothing else; with `forks`, `ctx`
 * is the givens, and it joins a match in scope (what `extra` holds past the
 * givens) and may join anything in scope (`extra`).
 */
function matchesErrors(several: boolean, forks: boolean, ctx: string[], extra: string[], targets: string[], ms: Match[]): ChainError[] {
    if (ms.length === 0) return [];
    const [{ unknown: u, conditions: cs }, ...rest] = ms;
    return [
        ...(joinsContext(targets, extra, cs) ? [] : [{ clause: "joinsBefore" as const, label: u.name, names: pathsOf(cs).map(p => p.labelRight) }]),
        ...(several || onePerPolarity(cs) ? [] : [{ clause: "onePerPolarity" as const, label: u.name, names: [] }]),
        ...conditionsErrors(several, forks, ctx, forks ? extra : ctx, u.name, cs),
        ...matchesErrors(several, forks, ctx, forks ? [...extra, u.name] : [],
            forks ? [...extra, u.name].slice(ctx.length) : [u.name], rest)
    ];
}

/**
 * The refusals of the existential conditions written on the match `host` of a
 * level whose conditions may name `scope` (`ctxConditionsErrors`); each
 * condition's level has the context `[...ctx, host]`, or with `forks` the
 * givens `ctx`.
 */
function conditionsErrors(several: boolean, forks: boolean, ctx: string[], scope: string[], host: string, cs: Condition[]): ChainError[] {
    if (cs.length === 0) return [];
    const [c, ...rest] = cs;
    if (c.type === "path") return conditionsErrors(several, forks, ctx, scope, host, rest);
    const inner = [...scope, host];
    const free = freeLabels(c);
    return [
        ...(c.matches.length > 0 && free.every(l => inner.includes(l)) ? [] : [{ clause: "namesOnlyHost" as const, label: host, names: free.filter(l => !inner.includes(l)) }]),
        ...matchesErrors(several, forks, forks ? ctx : [...ctx, host], inner, [host], c.matches),
        ...conditionsErrors(several, forks, ctx, scope, host, rest)
    ];
}

/** What a child specification's first match must join (`childTargets`, Chain.lean). */
const childTargets = (givens: string[], enclosing: string[]): string[] => enclosing.length === 0 ? givens : enclosing;

/** The child specifications of a projection. */
const childrenOf = (p: Projection) => p.type === "composite"
    ? p.components.flatMap(c => c.type === "specification" ? [c] : [])
    : [];

/** The refusals of the child specifications of a projection (`ctxProjectionErrors`). */
function projectionErrors(several: boolean, forks: boolean, givens: string[], enclosing: string[], p: Projection): ChainError[] {
    return childrenOf(p).flatMap(c => [
        ...matchesErrors(several, forks, forks ? givens : [...givens, ...enclosing], [...givens, ...enclosing],
            childTargets(givens, enclosing), c.matches),
        ...projectionErrors(several, forks, givens, [...enclosing, ...c.matches.map(m => m.unknown.name)], c.projection)
    ]);
}

/**
 * The located refusals of a tier from the fourth to the sixth
 * (`tierErrorsBy`), of a specification whose givens carry no conditions:
 * clause 3 checked unless `several`, forks refused unless `forks`.
 */
export function tierErrorsBy(several: boolean, forks: boolean, s: Specification): ChainError[] {
    const gs = s.given.map(g => g.label.name);
    return [...matchesErrors(several, forks, gs, gs, gs, s.matches), ...projectionErrors(several, forks, gs, s.matches.map(m => m.unknown.name), s.projection)];
}

/**
 * The located refusals of the context-chain rule, clause 3 checked unless
 * `several` (`contextChainErrorsBy`), of a specification whose givens carry
 * no conditions. With `several`, the fifth tier's.
 */
export const contextChainErrorsBy = (several: boolean, s: Specification): ChainError[] => tierErrorsBy(several, false, s);

/** The sixth tier's refusals (`forkErrors`): forks, and any number of existential conditions on a match. */
export const forkErrors = (s: Specification): ChainError[] => tierErrorsBy(true, true, s);

/** The fourth tier's refusals (`contextChainErrors`). */
export const contextChainErrors = (s: Specification): ChainError[] => contextChainErrorsBy(false, s);

/** The rule on a specification whose givens may carry conditions: read after they are reduced (`ConditionedSpecification.contextChainErrorsBy`). */
export const conditionedContextChainErrorsBy = (several: boolean, s: Specification): ChainError[] =>
    contextChainErrorsBy(several, reduceGivenConditions(s));
export const conditionedContextChainErrors = (s: Specification): ChainError[] => conditionedContextChainErrorsBy(false, s);

/** A context chain, clause 3 checked unless `several` (`isContextChainBy`). The fifth tier is `isApart && isContextChainBy(true, ·)`, renamed apart first. */
export const isContextChainBy = (several: boolean, s: Specification): boolean => contextChainErrorsBy(several, s).length === 0;

/** A forked specification, the sixth tier (`isForked`). The tier is `isApart && isForked`, renamed apart first; its feeds are cut as written. */
export const isForked = (s: Specification): boolean => forkErrors(s).length === 0;

/** The sixth tier on a specification whose givens may carry conditions. */
export const conditionedForkErrors = (s: Specification): ChainError[] => forkErrors(reduceGivenConditions(s));

/** A context chain (`isContextChain`). The tier is `isApart && isContextChain`, renamed apart first, as for chains. */
export const isContextChain = (s: Specification): boolean => isContextChainBy(false, s);

/* ---------------- The normalization ---------------- */

/** The order of a match's path conditions (`pathSortKey`, CanonOrder.lean). */
const pathSortKey = (ctx: string[], pc: PathCondition): Key =>
    [indexIn(pc.labelRight, ctx) ?? ctx.length, ...listKey(roleKey, pc.rolesLeft), ...listKey(roleKey, pc.rolesRight)];

/** The items sorted by their key, stably (`List.mergeSort`). */
const sortBy = <T>(key: (x: T) => Key, xs: T[]): T[] =>
    xs.map(x => [key(x), x] as [Key, T]).sort((a, b) => compareKeys(a[0], b[0])).map(([, x]) => x);

const names = (ms: Match[]): string[] => ms.map(m => m.unknown.name);

const isPositive = (c: Condition): boolean => c.type !== "path" && c.exists;

/** The conditions, the positive ones moved last, keeping their order (`positivesLast`, Chain.lean). */
const positivesLast = (cs: Condition[]): Condition[] => [...cs.filter(c => !isPositive(c)), ...cs.filter(isPositive)];

/**
 * Each match of a level, `C` its context followed by the level's unknowns:
 * its path conditions sorted and written first, then its negative existential
 * conditions, then its positive ones, their levels sorted in turn (`sortIn`,
 * `sortExistentials`).
 */
const sortIn = (C: string[], ms: Match[]): Match[] =>
    ms.map(m => ({
        unknown: m.unknown,
        conditions: [...sortBy(pc => pathSortKey(C, pc), pathsOf(m.conditions)),
            ...positivesLast(m.conditions.flatMap(c => c.type === "path" ? [] :
                [{ ...c, matches: sortIn([...C, ...names(c.matches)], c.matches) }]))]
    }));

/** The child specifications of a projection sorted, `ctx` the givens and the enclosing unknowns (`sortProjection`). */
const sortProjection = (ctx: string[], p: Projection): Projection =>
    p.type !== "composite" ? p : {
        ...p,
        components: p.components.map((c: Component) => c.type !== "specification" ? c :
            { ...c, matches: sortIn([...ctx, ...names(c.matches)], c.matches), projection: sortProjection([...ctx, ...names(c.matches)], c.projection) })
    };

/**
 * **The path conditions sorted** (`Specification.sortPaths`): each match's
 * path conditions written first, in the order the canonical order puts them
 * (their other end's place in the context, the givens then the unknowns of
 * each enclosing level as written, then their roles), then its negative
 * condition, then its positive one, at every depth.
 */
export const sortPaths = (s: Specification): Specification => {
    const gs = s.given.map(g => g.label.name);
    const C = [...gs, ...names(s.matches)];
    return { ...s, matches: sortIn(C, s.matches), projection: sortProjection(C, s.projection) };
};
