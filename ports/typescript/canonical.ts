// Canonical forms, ported line for line from JinagaSpec/Canonical.lean
// (jinaga/jinaga-spec#88). Two specifications are equivalent when they have
// the same canonical form: the same facts, related by the same path
// conditions, with the same givens and the same facts in the tuple, whatever
// their labels are called, in whatever order their matches and conditions are
// written, and whether an alias is written as a separate label or merged by
// hand. The distribution rules compare a reader's feed with a rule's feed
// (./content-store.ts, `covers`), and a reader's specification with a rule's
// (`contentMatches`), by this relation. It replaces jinaga.js's skeleton
// comparison, which numbers facts in walk order (jinaga/jinaga.js#362), drops
// an identity (jinaga/jinaga.js#478), tries every assignment of givens of a
// type (jinaga/jinaga.js#477), ignores the tuple, and flattens conditions
// into matches.
//
// A level is a list of matches: the specification's own, or those of one
// existential condition, inside the labels of the levels around it (`outer`).
// Its form merges the facts its equalities (`x = y`) join, unless a class
// joins two outer labels or two types; records the level's facts (`nodes`),
// the outer facts an unknown was merged into (`typed`), the path conditions
// between the facts (`edges`), and the forms of its existential conditions.
// The correspondences of two specifications are the bijections of their givens
// under which the two forms have one canonical key (`canon`, the procedure of
// ./label.ts), each inside its givens in the bijection's order. In Lean, that
// is proved to be exactly the bijections under which some bijection of the
// nodes relates the forms (`mem_correspondences`). An implementation may
// decide the relation any other way that yields the same correspondences of
// givens, in the same order.

import { canonicalLeaf, colours, invariant, compareKeys, indexIn, listKey, nameKey, roleKey, sortKeys, targetCell } from "./label.ts";
import type { CGraph, Key } from "./label.ts";
import { usedGivens } from "./well-formed.ts";
import type { Condition, Label, Match, PathCondition, Specification } from "./well-formed.ts";

export type Pairs = [string, string][];
type Edge = [string, PathCondition];

/** The canonical form of a level (`Form`). */
export interface Form { exists: boolean; nodes: Label[]; typed: Label[]; edges: Edge[]; conds: Form[] }

export const labelEq = (a: Label, b: Label) => a.name === b.name && a.type === b.type;
export const rolesEq = (a: PathCondition["rolesLeft"], b: PathCondition["rolesLeft"]) =>
    a.length === b.length && a.every((r, i) => r.name === b[i].name && r.predecessorType === b[i].predecessorType);
const edgeEq = (a: Edge, b: Edge) => a[0] === b[0] && a[1].labelRight === b[1].labelRight &&
    rolesEq(a[1].rolesLeft, b[1].rolesLeft) && rolesEq(a[1].rolesRight, b[1].rolesRight);

/** `List.eraseDups`: the first of each run of equal items. */
export const eraseDups = <T>(xs: T[], eq: (a: T, b: T) => boolean = (a, b) => a === b): T[] =>
    xs.reduce((acc: T[], x) => acc.some(y => eq(x, y)) ? acc : [...acc, x], []);

const nodup = (xs: string[]) => new Set(xs).size === xs.length;

/* ---------------- Merging ---------------- */

/** The equalities the level's matches state: `x = y`, a path condition on the unknown `x` with no roles. */
export const equalities = (ms: Match[]): Pairs =>
    ms.flatMap(m => m.conditions.flatMap(c => c.type === "path" && c.rolesLeft.length === 0 && c.rolesRight.length === 0
        ? [[m.unknown.name, c.labelRight] as [string, string]] : []));

/** One step of the closure: the labels and every label an equality joins to one of them. */
const linked = (eqs: Pairs, xs: string[]): string[] =>
    [...xs, ...eqs.flatMap(([a, b]) => xs.includes(a) ? [b] : xs.includes(b) ? [a] : [])];

/** The labels the equalities join to `x`: one step for each equality, and one more. */
export function closure(eqs: Pairs, x: string): string[] {
    let xs = [x];
    for (let i = 0; i < eqs.length + 1; i++) xs = linked(eqs, xs);
    return xs;
}

/**
 * The label the level merges its unknown `x` into: the one outer label of its
 * class, or else its first unknown, if the class has one type and at most one
 * outer label; otherwise `x` itself (`mergeTarget`).
 */
function mergeTarget(outer: Label[], locals: Label[], eqs: Pairs, x: string): string {
    const c = closure(eqs, x);
    const os = outer.filter(l => c.includes(l.name));
    const ls = locals.filter(l => c.includes(l.name));
    if (ls.length === 0) return x;
    const l = ls[0];
    return [...os, ...ls].every(o => o.type === l.type) && os.length <= 1 ? (os.length > 0 ? os[0].name : l.name) : x;
}

/** A path condition with no roles between a fact and itself (`Edge.trivial`). */
const trivial = (e: Edge) => e[1].rolesLeft.length === 0 && e[1].rolesRight.length === 0 && e[0] === e[1].labelRight;

/** `z` is one of the level's unknowns (`isLocalIn`). */
const isLocalIn = (ms: Match[], z: string) => ms.some(m => m.unknown.name === z);

/** The label the level merges each of its unknowns into (`levelTarget`). */
const levelTarget = (outer: Label[], ms: Match[], x: string) =>
    mergeTarget(outer, ms.map(m => m.unknown), equalities(ms), x);

/** The fact a label stands for, inside the level (`levelRep`). */
function levelRep(rep: (n: string) => string, outer: Label[], ms: Match[], z: string): string {
    if (!isLocalIn(ms, z)) return rep(z);
    const t = levelTarget(outer, ms, z);
    return isLocalIn(ms, t) ? t : rep(t);
}

/** Each unknown as the fact it stands for, with its type: merged into an unknown (`nodes`), or into an outer label. */
const levelFacts = (rep: (n: string) => string, outer: Label[], ms: Match[], nodes: boolean): Label[] =>
    eraseDups(ms.flatMap(m => isLocalIn(ms, levelTarget(outer, ms, m.unknown.name)) === nodes
        ? [{ ...m.unknown, name: levelRep(rep, outer, ms, m.unknown.name) }] : []), labelEq);

/** The level's path conditions, between the facts their labels stand for, less those merging made trivial. */
const levelEdges = (rep: (n: string) => string, outer: Label[], ms: Match[]): Edge[] =>
    eraseDups(ms.flatMap(m => m.conditions.flatMap(c => c.type === "path"
        ? [[levelRep(rep, outer, ms, m.unknown.name), { ...c, labelRight: levelRep(rep, outer, ms, c.labelRight) }] as Edge]
        : [])).filter(e => !trivial(e)), edgeEq);

/** The form of the level `ms`, with the flag `e`, inside the labels `outer` (`levelForm`). */
export function levelForm(e: boolean, rep: (n: string) => string, outer: Label[], ms: Match[]): Form {
    return {
        exists: e, nodes: levelFacts(rep, outer, ms, true), typed: levelFacts(rep, outer, ms, false),
        edges: levelEdges(rep, outer, ms),
        conds: condForms(z => levelRep(rep, outer, ms, z), [...outer, ...ms.map(m => m.unknown)], ms)
    };
}

/** The forms of the existential conditions of the matches (`condForms`). */
const condForms = (rep: (n: string) => string, outer: Label[], ms: Match[]): Form[] =>
    ms.flatMap(m => m.conditions.flatMap((c: Condition) => c.type === "existential" ? [levelForm(c.exists, rep, outer, c.matches)] : []));

/* ---------------- Equivalence ---------------- */

/** Every bijection of `xs` onto `ys` that keeps types, as pairs of names (`bijections`). */
export function bijections(xs: Label[], ys: Label[]): Pairs[] {
    if (xs.length === 0) return ys.length === 0 ? [[]] : [];
    const [x, ...rest] = xs;
    return eraseDups(ys.filter(y => y.type === x.type), labelEq).flatMap(y => {
        const i = ys.findIndex(z => labelEq(z, y));
        return bijections(rest, [...ys.slice(0, i), ...ys.slice(i + 1)]).map(b => [[x.name, y.name] as [string, string], ...b]);
    });
}

/** `lam` pairs labels new to `pi`, each once on each side (`fresh`). */
export const fresh = (lam: Pairs, pi: Pairs) => nodup(lam.map(p => p[0])) && nodup(lam.map(p => p[1])) &&
    lam.every(([a, b]) => pi.every(([c, d]) => a !== c && b !== d));

const related = (pi: Pairs, a: string, b: string) => pi.some(([c, d]) => c === a && d === b);
const labelRelated = (pi: Pairs) => (l: Label, m: Label) => related(pi, l.name, m.name) && l.type === m.type;

/** The same path condition under `pi`, as written or from its other end (`edgeRelated`). */
const edgeRelated = (pi: Pairs) => (e: Edge, f: Edge) =>
    (related(pi, e[0], f[0]) && related(pi, e[1].labelRight, f[1].labelRight) &&
        rolesEq(e[1].rolesLeft, f[1].rolesLeft) && rolesEq(e[1].rolesRight, f[1].rolesRight)) ||
    (related(pi, e[0], f[1].labelRight) && related(pi, e[1].labelRight, f[0]) &&
        rolesEq(e[1].rolesLeft, f[1].rolesRight) && rolesEq(e[1].rolesRight, f[1].rolesLeft));

/** Each item of `xs` is related to some item of `ys`, and each of `ys` to some of `xs` (`sameUnder`). */
const sameUnder = <A, B>(r: (a: A, b: B) => boolean, xs: A[], ys: B[]) =>
    xs.every(x => ys.some(y => r(x, y))) && ys.every(y => xs.some(x => r(x, y)));

/** The condition `c` has a counterpart `c2` with the same flag, under `pi` extended by a bijection of their nodes. */
const condRelated = (pi: Pairs) => (c: Form, c2: Form) =>
    bijections(c.nodes, c2.nodes).some(lam => fresh(lam, pi) && equiv([...lam, ...pi], c, c2));

/** `F` and `G` are one form under the correspondence `pi` (`Form.equiv`). */
export function equiv(pi: Pairs, F: Form, G: Form): boolean {
    return F.exists === G.exists && sameUnder(labelRelated(pi), F.nodes, G.nodes) &&
        sameUnder(labelRelated(pi), F.typed, G.typed) && sameUnder(edgeRelated(pi), F.edges, G.edges) &&
        sameUnder(condRelated(pi), F.conds, G.conds);
}

/* ---------------- Specifications ---------------- */

/** Every label the matches declare, at any depth (`declaredMatches`). */
export const declaredMatches = (ms: Match[]): string[] =>
    ms.flatMap(m => [m.unknown.name, ...m.conditions.flatMap(c => c.type === "existential" ? declaredMatches(c.matches) : [])]);

/** Every path condition names a label in scope (`isScopedMatches`). */
function isScopedMatches(scope: string[], ms: Match[]): boolean {
    for (const m of ms) {
        const inner = [m.unknown.name, ...scope];
        if (!m.conditions.every(c => c.type === "path" ? scope.includes(c.labelRight) : isScopedMatches(inner, c.matches)))
            return false;
        scope = inner;
    }
    return true;
}

/** Each label is declared once, none in `scope`, and every label named is in scope (`bindsOnceDeep`). */
const bindsOnceDeep = (scope: string[], ms: Match[]) =>
    nodup(declaredMatches(ms)) && declaredMatches(ms).every(n => !scope.includes(n)) && isScopedMatches(scope, ms);

/** The givens of the specification that its matches use (`Specification.usedGiven`). */
export const usedGiven = (s: Specification): Label[] => usedGivens(s.given, s.matches).map(g => g.label);

/** The specification can be put in canonical form (`Specification.canonical`). */
export const canonical = (s: Specification) =>
    nodup(usedGiven(s).map(l => l.name)) && bindsOnceDeep(usedGiven(s).map(l => l.name), s.matches);

/** The specification's canonical form: its matches, inside the givens they use (`Specification.form`). */
export const form = (s: Specification): Form => levelForm(true, n => n, usedGiven(s), s.matches);

/* ---------------- Canonical labelling of a form ---------------- */

const id = (k: Key): Key => k;

/** How a level's key writes the label `x`, its nodes ordered `o` inside the labels `outer` (`formNum`). */
const formNum = (outer: string[], o: string[]) => (x: string): Key => {
    const i = indexIn(x, o);
    if (i !== undefined) return [1, i];
    const j = indexIn(x, outer);
    return j !== undefined ? [0, j] : [2, ...nameKey(x)];
};

/** An edge's key, from whichever end gives the lesser key (`formEdgeKey`). */
const formEdgeKey = (num: (x: string) => Key) => (e: Edge): Key => {
    const k1 = listKey(id, [num(e[0]), listKey(roleKey, e[1].rolesLeft), listKey(roleKey, e[1].rolesRight), num(e[1].labelRight)]);
    const k2 = listKey(id, [num(e[1].labelRight), listKey(roleKey, e[1].rolesRight), listKey(roleKey, e[1].rolesLeft), num(e[0])]);
    return compareKeys(k1, k2) <= 0 ? k1 : k2;
};

/** Two keys are one key. */
const keyEq = (a: Key, b: Key) => compareKeys(a, b) === 0;

/** The keys, sorted, each once (`setKey`). */
const setKey = (ks: Key[]): Key =>
    listKey(id, eraseDups(sortKeys(ks), keyEq));

/** The type of the node `x` (`nodeType`). */
const nodeType = (ns: Label[], x: string): string => ns.find(l => l.name === x)?.type ?? "";

/** No colour for any node (`noColour`). */
export const noColour = (_: string): number[] => [];

/** A node's type and colour (`nodeKey`). */
const nodeKey = (col: (x: string) => number[], ns: Label[], x: string): Key =>
    [...nameKey(nodeType(ns, x)), ...listKey(n => [n], col(x))];

/** The key of a level under the order `o` of its nodes (`levelKey`). */
export const levelKey = (outer: string[], col: (x: string) => number[], o: string[], e: boolean, ns: Label[], ts: Label[], es: Edge[],
    conds: Key[]): Key => [
    e ? 1 : 0, ...listKey(x => nodeKey(col, ns, x), o),
    ...setKey(ts.map(l => [...formNum(outer, o)(l.name), ...nameKey(l.type)])), ...setKey(es.map(formEdgeKey(formNum(outer, o)))),
    ...setKey(conds)];

/**
 * The graph refinement reads of a form inside the labels `outer`, each node coloured by `col` as well as its type,
 * the nodes `p` individualized (`formGraph`).
 */
export const formGraph = (outer: string[], col: (x: string) => number[], F: Form, p: string[]): CGraph => ({
    nodes: [...new Set([...outer, ...F.nodes.map(l => l.name)])],
    colour: x => {
        const i = indexIn(x, p);
        if (i !== undefined) return [0, i];
        const j = indexIn(x, outer);
        return j !== undefined ? [1, j] : [2, ...nodeKey(col, F.nodes, x)];
    },
    edges: [...F.typed.map(l => [l.name, [1, ...nameKey(l.type)], l.name] as [string, Key, string]),
        ...F.edges.flatMap(e => [
            [e[0], [0, ...listKey(roleKey, e[1].rolesLeft), ...listKey(roleKey, e[1].rolesRight)], e[1].labelRight],
            [e[1].labelRight, [0, ...listKey(roleKey, e[1].rolesRight), ...listKey(roleKey, e[1].rolesLeft)], e[0]]] as [string, Key, string][])],
});

/**
 * The canonical order of a form's nodes inside the labels `outer`, each node coloured by `col` as well as its type
 * (by default, by its type alone), and its key (`Form.canon`).
 */
export function canon(outer: string[], F: Form, col: (x: string) => number[] = noColour): [string[], Key] {
    const key = (o: string[]): Key =>
        levelKey(outer, col, o, F.exists, F.nodes, F.typed, F.edges, F.conds.map(c => canon([...outer, ...o], c)[1]));
    const names = F.nodes.map(l => l.name);
    return canonicalLeaf((p, r) => targetCell(colours(formGraph(outer, col, F, p)), r),
        p => invariant(formGraph(outer, col, F, p)), key, names) ?? [names, key(names)];
}

/**
 * Each correspondence of `s`'s used givens to `t`'s under which the two are
 * equivalent: a bijection `gamma` of the givens that keeps types, under which
 * the two forms have one canonical key, each taken inside its givens in
 * `gamma`'s order (`canon`); empty unless both can be put in canonical form
 * (`Specification.correspondences`).
 */
export function correspondences(s: Specification, t: Specification): Pairs[] {
    if (!(canonical(s) && canonical(t))) return [];
    const F = form(s), G = form(t);
    return bijections(usedGiven(s), usedGiven(t)).filter(gamma =>
        keyEq(canon(gamma.map(p => p[0]), F)[1], canon(gamma.map(p => p[1]), G)[1]));
}

/** The specifications are equivalent (`Specification.equivalent`). */
export const equivalent = (s: Specification, t: Specification) => correspondences(s, t).length > 0;

/**
 * The facts a correspondence `gamma` gives the givens of the second
 * specification: each takes the fact `env` binds to the given of the first it
 * corresponds to (`assignment`).
 */
export const assignment = <F>(gamma: Pairs, env: Map<string, F>): Map<string, F> => {
    const out = new Map<string, F>();
    const seen = new Set<string>();
    for (const [a, b] of gamma) {
        if (seen.has(b)) continue;
        seen.add(b);
        if (env.has(a)) out.set(b, env.get(a)!);
    }
    return out;
};

/**
 * The label is an input of the specification: a given, or an unknown its own
 * matches equate with one (`x = d`, directly or through other unknowns), in
 * either order of its conditions (`Specification.isInput`).
 */
export const isInput = (s: Specification, l: string) =>
    closure(equalities(s.matches), l).some(x => s.given.some(g => g.label.name === x));
