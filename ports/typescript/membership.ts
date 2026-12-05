// A port of JinagaSpec/Membership.lean (jinaga-spec#116, S4), line for line:
// is a feed one of a rule's? A rule's feeds are those of every connected
// writing of its share specification (`writingFeeds`, ./content-store.ts,
// jinaga-spec#104). There can be exponentially many, and deciding whether a
// feed is one of them is NP-hard (docs/findings.md, "A rule's feeds have no
// polynomial characterization"). For a rule whose normal form is in the
// fragment (`isSearchFragment`: flat matches, negative conditions on one match
// of path conditions to their owner, no child specification, every label
// declared once and none a given's), the search below decides without listing
// them; any other rule is decided by the definition (`writingCorrespondences`).
//
// 1. Embed the requested feed's form, node by node, into the rule's matches
//    of the same types, so that every edge is one of the rule's
//    (`embedNodes`), each node next to one already placed (`nodeOrder`).
// 2. Plan a writing (`flatPlan`): cut at the negative condition the embedding
//    touches, if any, with the touched matches before it and the negative
//    conditions the feed's filters account for.
// 3. Check (`flatCheck`): one of the writing's feeds corresponds to the
//    requested feed; if the writing is one the check does not cover, the
//    definition decides.
//
// Lean proves `correspondencesOf` equal to the definition's correspondences
// (`Rule.correspondencesOf_eq`). How often the search falls back to the
// definition in the fragment is measured (`check-feeds membership-coverage`),
// not bounded. The rule's normal form is computed once per rule object
// (`normalFormOf`).

import { bijections, canonical, equiv, form, fresh, levelForm, usedGiven } from "./canonical.ts";
import type { Pairs } from "./canonical.ts";
import { specificationFeeds, bindGivens } from "./content-proof.ts";
import type { Env } from "./content-proof.ts";
import { negatives } from "./feed-builder.ts";
import { descendants, isWellFormed } from "./well-formed.ts";
import type { Component, Condition, Label, Match, PathCondition, Projection, Role, Specification } from "./well-formed.ts";
import { cuts, firstOrder, isPlainCondition, needs, normalize } from "./writings.ts";
import { assignment, correspondences } from "./canonical.ts";
import { isFeedable, writingFeedsOf } from "./content-store.ts";
import type { Proof, Rule } from "./content-store.ts";

type Edge = [string, PathCondition];

const same = (a: unknown, b: unknown) => JSON.stringify(a) === JSON.stringify(b);
const labelEq = (a: Label, b: Label) => a.name === b.name && a.type === b.type;
const rolesEq = (a: Role[], b: Role[]) =>
    a.length === b.length && a.every((r, i) => r.name === b[i].name && r.predecessorType === b[i].predecessorType);
const pathEq = (a: PathCondition, b: PathCondition) =>
    a.labelRight === b.labelRight && rolesEq(a.rolesLeft, b.rolesLeft) && rolesEq(a.rolesRight, b.rolesRight);
const lookup = <B>(xs: [string, B][], k: string): B | undefined => xs.find(p => p[0] === k)?.[1];
const range = (n: number) => [...Array(n).keys()];
/** `List.erase`: without the first item equal to `x`. */
const erase = <T>(xs: T[], x: T, eq: (a: T, b: T) => boolean = (a, b) => a === b): T[] => {
    const i = xs.findIndex(y => eq(y, x));
    return i < 0 ? xs : [...xs.slice(0, i), ...xs.slice(i + 1)];
};
/** `List.eraseDups`: the first of each run of equal items. */
const eraseDups = <T>(xs: T[], eq: (a: T, b: T) => boolean = (a, b) => a === b): T[] =>
    xs.filter((x, i) => xs.findIndex(y => eq(x, y)) === i);
const findSome = <T, A>(xs: T[], f: (x: T) => A | undefined): A | undefined => {
    for (const x of xs) { const a = f(x); if (a !== undefined) return a; }
    return undefined;
};

/* ---------------- Writing a plan ---------------- */

/** The level's key: the name of its first match's unknown (`levelKey`). */
const levelKey = (ms: Match[]): string | undefined => ms[0]?.unknown.name;

/** An existential condition's key: its level's (`Condition.key`). */
const conditionKey = (c: Condition): string | undefined => c.type === "existential" ? levelKey(c.matches) : undefined;

/** Where to cut a writing (`Plan`). */
export interface Plan { levelCuts: [string, string][]; condCuts: [string, string][]; matchesBefore: string[]; condsBefore: string[] }

const emptyPlan: Plan = { levelCuts: [], condCuts: [], matchesBefore: [], condsBefore: [] };

/** An order of `n` items that `cutOrders` lists (`planOrder`). */
export function planOrder(needsAt: (i: number, j: number) => boolean, cutsAt: (i: number) => boolean, n: number,
    cut: number | undefined, before: (i: number) => boolean): number[] | undefined {
    const first = (xs: number[]) => firstOrder(needsAt, xs.length, xs);
    const ahead = (i: number) => i !== (cut ?? n) && before(i);
    if (cut !== undefined && cut < n && cutsAt(cut)) {
        const a = first(range(n).filter(ahead));
        if (a === undefined) return undefined;
        const b = first(erase(range(n).filter(i => !ahead(i)), cut));
        return b === undefined ? undefined : [...a, cut, ...b];
    }
    return first(range(n));
}

const idxOf = <T>(xs: T[], x: T): number | undefined => { const i = xs.indexOf(x); return i < 0 ? undefined : i; };

/** The writing of the level `ms` the plan picks (`writeLevel`). */
function writeLevel(p: Plan, ms: Match[]): Match[] | undefined {
    const ws = writeMatches(p, ms);
    if (ws === undefined) return undefined;
    const k = levelKey(ms);
    const c = k === undefined ? undefined : lookup(p.levelCuts, k);
    const o = planOrder((i, j) => needs(ms[i], ms[j]), i => cuts(ms[i]), ms.length,
        c === undefined ? undefined : idxOf(ms.map(m => m.unknown.name), c),
        i => p.matchesBefore.includes(ms[i].unknown.name));
    return o === undefined ? undefined : o.flatMap(i => ws[i] === undefined ? [] : [ws[i]]);
}

/** Each match, its conditions written as the plan says (`writeMatches`). */
function writeMatches(p: Plan, ms: Match[]): Match[] | undefined {
    const out: Match[] = [];
    for (const m of ms) {
        const cs = writeConditions(p, m.unknown.name, m.conditions);
        if (cs === undefined) return undefined;
        out.push({ unknown: m.unknown, conditions: cs });
    }
    return out;
}

/** The conditions of the match `owner` as `conditionWritings` writes them (`writeConditions`). */
function writeConditions(p: Plan, owner: string, cs: Condition[]): Condition[] | undefined {
    const ws = writeExistentials(p, cs);
    if (ws === undefined) return undefined;
    const plain = ws.filter(w => isPlainCondition(w[0])), others = ws.filter(w => !isPlainCondition(w[0]));
    const k = lookup(p.condCuts, owner);
    const o = planOrder(() => false, () => true, others.length,
        k === undefined ? undefined : idxOf(others.map(w => conditionKey(w[0])), k),
        i => { const key = conditionKey(others[i][0]); return key !== undefined && p.condsBefore.includes(key); });
    return o === undefined ? undefined :
        [...cs.filter(c => c.type === "path"), ...[...plain, ...o.flatMap(i => others[i] === undefined ? [] : [others[i]])].map(w => w[1])];
}

/** Each existential condition, with its writing (`writeExistentials`). */
function writeExistentials(p: Plan, cs: Condition[]): [Condition, Condition][] | undefined {
    const out: [Condition, Condition][] = [];
    for (const c of cs) {
        if (c.type === "path") continue;
        const ms = writeLevel(p, c.matches);
        if (ms === undefined) return undefined;
        out.push([c, { ...c, matches: ms }]);
    }
    return out;
}

function writeProjection(p: Plan, q: Projection): Projection | undefined {
    if (q.type !== "composite") return q;
    const cs = writeComponents(p, q.components);
    return cs === undefined ? undefined : { type: "composite", components: cs };
}

function writeComponents(p: Plan, cs: Component[]): Component[] | undefined {
    const out: Component[] = [];
    for (const c of cs) {
        if (c.type !== "specification") { out.push(c); continue; }
        const ms = writeLevel(p, c.matches);
        if (ms === undefined) return undefined;
        const q = writeProjection(p, c.projection);
        if (q === undefined) return undefined;
        out.push({ ...c, matches: ms, projection: q });
    }
    return out;
}

/** The writing of the normal form `n` the plan picks (`writeSpec`). */
export function writeSpec(p: Plan, n: Specification): Specification | undefined {
    const ms = writeLevel(p, n.matches);
    if (ms === undefined) return undefined;
    const q = writeProjection(p, n.projection);
    return q === undefined ? undefined : { ...n, matches: ms, projection: q };
}

/* ---------------- Checking a correspondence ---------------- */

/** `lam` is one of `bijections xs ys`, checked without listing them (`isBijection`). */
function isBijection(xs: Label[], ys: Label[], lam: Pairs): boolean {
    if (xs.length === 0) return ys.length === 0 && lam.length === 0;
    if (lam.length === 0) return false;
    const [x, ...rest] = xs, [[a, b], ...more] = lam;
    const y = eraseDups(ys.filter(z => z.type === x.type), labelEq).find(z => z.name === b);
    return a === x.name && y !== undefined && isBijection(rest, erase(ys, y, labelEq), more);
}

/** `gamma` is one of `correspondences(s, t)`, under `lam` (`Specification.correspondsUnder`). */
export const correspondsUnder = (s: Specification, t: Specification, gamma: Pairs, lam: Pairs): boolean =>
    canonical(s) && canonical(t) && isBijection(usedGiven(s), usedGiven(t), gamma) &&
    isBijection(form(s).nodes, form(t).nodes, lam) && fresh(lam, gamma) && equiv([...lam, ...gamma], form(s), form(t));

const isWellFormedDeep = (s: Specification) => descendants(s).every(d => isWellFormed(d as any));

/** The path condition `(a, pc)`, written on either end, is one of `edges` (`edgeIn`). */
const edgeIn = (edges: Edge[], a: string, pc: PathCondition): boolean =>
    edges.some(([a2, pc2]) => (a2 === a && pathEq(pc2, pc)) ||
        (a2 === pc.labelRight && pc2.labelRight === a && rolesEq(pc2.rolesLeft, pc.rolesRight) && rolesEq(pc2.rolesRight, pc.rolesLeft)));

/** The path conditions between `x` and the labels `phi` maps hold of the rule when `x` is `u` (`fits`). */
const fits = (ruleEdges: Edge[], feedEdges: Edge[], phi: Pairs, x: string, u: string): boolean =>
    feedEdges.every(([a, pc]) => {
        const img = (y: string) => y === x ? u : lookup(phi, y);
        if (a !== x && pc.labelRight !== x) return true;
        const a2 = img(a), b2 = img(pc.labelRight);
        return a2 === undefined || b2 === undefined || edgeIn(ruleEdges, a2, { ...pc, labelRight: b2 });
    });

/* ---------------- The fragment the search decides exactly ---------------- */

/** A path condition with roles: not an equality (`PathCondition.hasRoles`). */
const hasRoles = (pc: PathCondition): boolean => !(pc.rolesLeft.length === 0 && pc.rolesRight.length === 0);

/**
 * A condition of the match `owner` in the fragment: a path condition with
 * roles, or a negative existential condition on one match whose conditions
 * are path conditions with roles to `owner` (`Condition.isFlat`).
 */
const isFlat = (owner: string, c: Condition): boolean =>
    c.type === "path" ? hasRoles(c) :
    !c.exists && c.matches.length === 1 &&
        c.matches[0].conditions.every(d => d.type === "path" && hasRoles(d) && d.labelRight === owner);

/** Every label the matches declare, at any depth (`declaredMatches`). */
const declaredMatches = (ms: Match[]): string[] =>
    ms.flatMap(m => [m.unknown.name, ...m.conditions.flatMap(c => c.type === "existential" ? declaredMatches(c.matches) : [])]);

/** The specification has child specifications (`Projection.children`). */
const hasChildren = (q: Projection): boolean => q.type === "composite" && q.components.some(c => c.type === "specification");

/**
 * The fragment the search decides (`Specification.isSearchFragment`): matches
 * whose conditions are `isFlat`, no child specification, every label declared
 * once, none a given's.
 */
export const isSearchFragment = (n: Specification): boolean => {
    const declared = declaredMatches(n.matches);
    return n.matches.every(m => m.conditions.every(c => isFlat(m.unknown.name, c))) && !hasChildren(n.projection) &&
        eraseDups(declared).length === declared.length && !declared.some(x => n.given.some(g => g.label.name === x));
};

/** Every match of the fragment, with the owner of the negative condition it is in, if any (`flatSites`). */
const flatSites = (ms: Match[]): Site[] =>
    ms.flatMap(m => [[m, undefined] as [Match, string | undefined],
        ...negatives(m).flat().map(x => [x, m.unknown.name] as [Match, string | undefined])]);

/** The path conditions of the matches, each on its match (`pathEdges`). */
const pathEdges = (ms: Match[]): Edge[] =>
    ms.flatMap(m => m.conditions.flatMap(c => c.type === "path" ? [[m.unknown.name, c] as Edge] : []));

/** The edges between `x` and the labels `placed` (`edgeCount`). */
const edgeCount = (edges: Edge[], placed: string[], x: string): number =>
    edges.filter(([a, pc]) => (a === x && placed.includes(pc.labelRight)) || (pc.labelRight === x && placed.includes(a))).length;

/** The nodes, each next the first with the most edges to those before it (`nodeOrder`). */
function nodeOrder(edges: Edge[], fuel: number, placed: string[], xs: Label[]): Label[] {
    if (xs.length === 0) return [];
    if (fuel === 0) return xs;
    const best = xs.slice(1).reduce((b, c) => edgeCount(edges, placed, c.name) > edgeCount(edges, placed, b.name) ? c : b, xs[0]);
    return [best, ...nodeOrder(edges, fuel - 1, [best.name, ...placed], erase(xs, best, labelEq))];
}

/** Each one-to-one map of the nodes `xs` to the sites of their types under which every edge fits, handed to `k` (`embedNodes`). */
function embedNodes<A>(sites: Match[], ruleEdges: Edge[], feedEdges: Edge[], k: (phi: Pairs) => A | undefined,
    xs: Label[], phi: Pairs): A | undefined {
    if (xs.length === 0) return k(phi);
    const [x, ...rest] = xs;
    return findSome(sites.filter(m => m.unknown.type === x.type && !phi.some(p => p[1] === m.unknown.name) &&
        fits(ruleEdges, feedEdges, phi, x.name, m.unknown.name)),
        m => embedNodes(sites, ruleEdges, feedEdges, k, rest, [[x.name, m.unknown.name], ...phi]));
}

/** What the check of one embedding says (`Verdict`): a feed that corresponds, or a writing the definition decides. */
type Verdict = "found" | "unknown";

/** The plan an embedding gives in the fragment (`flatPlan`). */
const flatPlan = (rootKey: string | undefined, touched: string[], c: [string, string] | null, keep: string[]): Plan =>
    c === null ? emptyPlan :
    { levelCuts: rootKey === undefined ? [] : [[rootKey, c[0]]], matchesBefore: touched, condCuts: [c], condsBefore: keep };

type Site = [Match, string | undefined];

/** Where the feed the embedding maps to stops (`flatCut`): `null` for nowhere, a cut, or `undefined` for none the search covers. */
function flatCut(sites: Site[], touched: string[]): [string, string] | null | undefined {
    const stops = sites.filter(([m, o]) => o !== undefined && touched.includes(m.unknown.name));
    if (stops.length === 0) return null;
    if (stops.length === 1) return [stops[0][1]!, stops[0][0].unknown.name];
    return undefined;
}

/** The negative conditions of `o` other than the cut `x` to write before it (`flatKeep`). */
const flatKeep = (sites: Site[], F: ReturnType<typeof form>, pi: Pairs, c: [string, string] | null): string[] =>
    c === null ? [] : sites.filter(([t, o]) => o === c[0] && t.unknown.name !== c[1] &&
        F.conds.some(d => {
            const tf = levelForm(false, z => z, [], [t]);
            return bijections(d.nodes, tf.nodes).some(lam2 => fresh(lam2, pi) && equiv([...lam2, ...pi], d, tf));
        })).map(([t]) => t.unknown.name);

/** The verdict on the writing of `n` the plan `p` gives (`flatCheck`). */
function flatCheck(n: Specification, f: Specification, gamma: Pairs, lam: Pairs, p: Plan): Verdict | undefined {
    const W = writeSpec(p, n);
    if (W === undefined) return "unknown";
    const feeds = isWellFormedDeep(W) && isFeedable(W) ? specificationFeeds(W) : undefined;
    if (feeds === undefined || !feeds.every(canonical)) return "unknown";
    return feeds.some(f2 => correspondsUnder(f, f2, gamma, lam)) ? "found" : undefined;
}

/** The verdict of the embedding `phi` of the feed's form into the fragment `n` (`flatVerdict`). */
function flatVerdict(n: Specification, f: Specification, gamma: Pairs, phi: Pairs): Verdict | undefined {
    const sites = flatSites(n.matches);
    const lam: Pairs = form(f).nodes.map(x => [x.name, lookup(phi, x.name) ?? x.name]);
    const touched = lam.map(p => p[1]);
    const c = flatCut(sites, touched);
    if (c === undefined) return undefined;
    return flatCheck(n, f, gamma, lam,
        flatPlan(levelKey(n.matches), touched, c, flatKeep(sites, form(f), [...lam, ...gamma], c)));
}

/** The search in the fragment (`flatSearch`). */
function flatSearch(n: Specification, f: Specification, gamma: Pairs): Verdict | undefined {
    const F = form(f);
    const sites = flatSites(n.matches).map(([m]) => m);
    return embedNodes(sites, pathEdges(sites), F.edges, phi => flatVerdict(n, f, gamma, phi),
        nodeOrder(F.edges, F.nodes.length, [], F.nodes), gamma);
}

/**
 * Some feed of a connected writing of the fragment `n` corresponds to `f`
 * under `gamma` (`Specification.flatCorresponds`): the search's verdict, and
 * the definition where it meets a writing it does not cover.
 */
export function flatCorresponds(n: Specification, f: Specification, gamma: Pairs): boolean {
    if (!canonical(f)) return false;
    const v = flatSearch(n, f, gamma);
    return v === "found" ||
        (v === "unknown" && writingFeedsOf(n).some(f2 => correspondences(f, f2).some(g => same(g, gamma))));
}

/* ---------------- Deciding ---------------- */

/** Every one-to-one map of `xs` into `ys` that keeps types (`injections`). */
export function injections(xs: Label[], ys: Label[]): Pairs[] {
    if (xs.length === 0) return [[]];
    const [x, ...rest] = xs;
    return eraseDups(ys.filter(y => y.type === x.type), labelEq).flatMap(y =>
        injections(rest, erase(ys, y, labelEq)).map(g => [[x.name, y.name] as [string, string], ...g]));
}

/** Each rule's normal form, computed once per rule object. */
const normalForms = new WeakMap<Rule, Specification>();
export const normalFormOf = (rule: Rule): Specification => {
    let n = normalForms.get(rule);
    if (!n) normalForms.set(rule, n = normalize(rule.share));
    return n;
};

/** The correspondences the definition gives, over every writing (`Rule.writingCorrespondences`). */
export const writingCorrespondences = (rule: Rule, f: Specification): Pairs[] => {
    const n = normalFormOf(rule);
    return injections(usedGiven(f), n.given.map(g => g.label))
        .filter(gamma => writingFeedsOf(n).some(f2 => correspondences(f, f2).some(g => same(g, gamma))));
};

/**
 * The correspondences of the feed's givens to the rule's under which some
 * writing has it (`Rule.correspondencesOf`): by the search for a normal form
 * in the fragment, by the definition otherwise. Lean proves them the
 * definition's (`Rule.correspondencesOf_eq`).
 */
export const correspondencesOf = (rule: Rule, f: Specification): Pairs[] => {
    const n = normalFormOf(rule);
    const fragment = isSearchFragment(n);
    return injections(usedGiven(f), n.given.map(g => g.label)).filter(gamma => fragment
        ? flatCorresponds(n, f, gamma)
        : writingFeedsOf(n).some(f2 => correspondences(f, f2).some(g => same(g, gamma))));
};

/** `Rule.assignments`, by the search (`Rule.searchAssignments`). */
export const searchAssignments = (rule: Rule, feed: Proof): Env[] =>
    correspondencesOf(rule, feed.specification).map(gamma => assignment(gamma, bindGivens(feed.specification, feed.givens)));

/** `Rule.shares`, by the search (`Rule.searchShares`). */
export const searchShares = (rule: Rule, f: Specification): boolean => correspondencesOf(rule, f).length > 0;
