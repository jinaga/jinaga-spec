// Established feeds, ported line for line from JinagaSpec/Established.lean
// (jinaga-spec#134).
//
// A rule's feeds are the feeds of every connected writing of its share
// specification (`writingFeeds`, ./content-store.ts). The replicator
// enumerates them once, when it loads the policy, and keeps one of each class
// (`establish`): two writing feeds are one class when they use the same
// givens and their forms are equivalent with each given paired with itself,
// which one canonical key per feed decides (`feedKey`). A rule's given is its
// own colour, as a requested feed's given is coloured by its start fact: two
// writing feeds equivalent only with two of the rule's givens swapped are two
// established feeds, since the rule's user query reads its givens by name.
//
// A request tests the feed against the established feeds the counts check
// leaves (`countsAgree`). Once one passes, the feed is collapsed (`collapse`,
// `request`, built once, `lazyRequest`): each repeated typed fact, path
// condition and condition dropped, innermost first. Then it keeps those no smaller than the request (`size`), then those whose
// colour-refinement histogram is the request's (`histogramsAgree`):
// `candidates`. It labels the request against each and keeps every
// correspondence, not the first (`requestCorrespondences`; ./content-store.ts,
// `assignments`). In Lean, that is proved to admit exactly what every writing
// feed admits, under every correspondence (`Rule.covers_iff`), no pre-check
// to refuse a correspondence (`Rule.mem_candidates`), and the request's cost
// to be bounded by the established feeds (`Rule.request_cost`).

import { bijections, canon, canonical, eraseDups, form, formEdgeKey, formGraph, formNum, keyEq, labelEq, noColour, rolesEq,
    sameUnder, usedGiven } from "./canonical.ts";
import type { Form, Pairs } from "./canonical.ts";
import { compareKeys, invariant } from "./label.ts";
import type { Key } from "./label.ts";
import type { Label, Specification } from "./well-formed.ts";

type Edge = Form["edges"][number];

/** A rule's feed as an established feed: its used givens, and its canonical key inside them, in that order (`Specification.feedKey`). */
export const feedKey = (f: Specification): [Label[], Key] => {
    const gs = usedGiven(f);
    return [gs, canon(gs.map(l => l.name), form(f))[1]];
};

const sameKey = ([gs, k]: [Label[], Key], [hs, l]: [Label[], Key]) =>
    gs.length === hs.length && gs.every((g, i) => g.name === hs[i].name && g.type === hs[i].type) && compareKeys(k, l) === 0;

/** The first of each key, of the canonical feeds (`establish`, `firstOfKeys`). */
export function establish(fs: Specification[]): Specification[] {
    const seen: [Label[], Key][] = [], out: Specification[] = [];
    for (const f of fs.filter(canonical)) {
        const k = feedKey(f);
        if (seen.some(s => sameKey(s, k))) continue;
        seen.push(k);
        out.push(f);
    }
    return out;
}

/** Two path conditions have the same roles, as written or from the other end (`rolesRelated`). */
const rolesRelated = (e: Edge, f: Edge) =>
    (rolesEq(e[1].rolesLeft, f[1].rolesLeft) && rolesEq(e[1].rolesRight, f[1].rolesRight)) ||
    (rolesEq(e[1].rolesLeft, f[1].rolesRight) && rolesEq(e[1].rolesRight, f[1].rolesLeft));

/** The same items, as many of each (`List.isPerm`). */
const isPerm = (xs: string[], ys: string[]) => {
    const a = [...xs].sort(), b = [...ys].sort();
    return a.length === b.length && a.every((x, i) => x === b[i]);
};

/** The counts of two forms agree: types as many of each, roles as a set, conditions as a set (`Form.countsAgree`). */
export const formCountsAgree = (F: Form, G: Form): boolean =>
    isPerm(F.nodes.map(l => l.type), G.nodes.map(l => l.type)) && sameUnder(rolesRelated, F.edges, G.edges) &&
    sameUnder(formCountsAgree, F.conds, G.conds);

/** The counts check of a requested feed against an established feed (`Specification.countsAgree`). */
export const countsAgree = (f: Specification, e: Specification): boolean =>
    isPerm(usedGiven(f).map(l => l.type), usedGiven(e).map(l => l.type)) && formCountsAgree(form(f), form(e));

/**
 * The established feeds the counts check, then the size check, then the histogram check leave for the requested
 * feed (`Rule.candidates`). The request `r` is built only once some established feed passes the counts check, as
 * `Rule.candidates` reads it only after: a request no established feed counts as is refused before it is collapsed.
 */
export const candidates = (established: Specification[], f: Specification, r: () => Form = lazyRequest(f)): Specification[] =>
    established.filter(e => countsAgree(f, e) && size(r()) <= size(form(e)) && histogramsAgree(f, e, r()));

/* ---------------- The request (jinaga-spec#134, phase 2) ---------------- */

/** The items but those whose key one before them has: the first of each key (`firstOfKeys`). */
export function firstOfKeys<T>(key: (x: T) => Key, xs: T[]): T[] {
    const seen: Key[] = [], out: T[] = [];
    for (const x of xs) {
        const k = key(x);
        if (seen.some(s => keyEq(s, k))) continue;
        seen.push(k);
        out.push(x);
    }
    return out;
}

/**
 * The collapsed form inside the labels `outer` (`Form.collapse`): its typed facts each once, its path conditions
 * the first of each edge key, and its conditions, each collapsed inside its nodes and `outer`, the first of each
 * canonical key there.
 */
export function collapse(outer: string[], F: Form): Form {
    const names = F.nodes.map(l => l.name);
    const N = [...names, ...outer];
    return {
        exists: F.exists, nodes: F.nodes, typed: eraseDups(F.typed, labelEq),
        edges: firstOfKeys(formEdgeKey(formNum(outer, names)), F.edges),
        conds: firstOfKeys(c => canon(N, c)[1], F.conds.map(c => collapse(N, c))),
    };
}

/** The size of a form: one for each level, fact, typed fact and path condition, at every depth (`Form.size`). */
export const size = (F: Form): number =>
    1 + F.nodes.length + F.typed.length + F.edges.length + F.conds.reduce((n, c) => n + size(c), 0);

/** The request of a requested feed: its form, collapsed inside its used givens (`Specification.request`). */
export const request = (f: Specification): Form => collapse(usedGiven(f).map(l => l.name), form(f));

/** `request(f)`, built the first time it is read and kept. */
export function lazyRequest(f: Specification): () => Form {
    let r: Form | undefined;
    return () => r ??= request(f);
}

/** A form's colour-refinement histogram inside the labels `outer` (`Form.histogram`). */
export const histogram = (outer: string[], F: Form): Key => invariant(formGraph(outer, noColour, F));

/** The histogram check of `f`, its request `r`, against `e` (`Specification.histogramsAgree`). */
export const histogramsAgree = (f: Specification, e: Specification, r: Form = request(f)): boolean =>
    bijections(usedGiven(f), usedGiven(e)).some(gamma =>
        keyEq(histogram(gamma.map(p => p[0]), r), histogram(gamma.map(p => p[1]), form(e))));

/** The correspondences of `f` to `e`, labelling `f`'s request (`Specification.requestCorrespondences`). */
export function requestCorrespondences(f: Specification, e: Specification, r: Form = request(f)): Pairs[] {
    if (!(canonical(f) && canonical(e))) return [];
    const G = form(e);
    return bijections(usedGiven(f), usedGiven(e)).filter(gamma =>
        keyEq(canon(gamma.map(p => p[0]), r)[1], canon(gamma.map(p => p[1]), G)[1]));
}
