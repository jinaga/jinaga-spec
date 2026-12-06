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
// A request tests a feed against the established feeds the counts check
// leaves (`candidates`, `countsAgree`), and keeps every correspondence to
// each, not the first (./content-store.ts, `assignments`). In Lean, that is
// proved to admit exactly what every writing feed admits, under every
// correspondence (`Rule.covers_iff`), and the counts check is proved never to
// refuse an equivalence (`countsAgree_of_correspondence`).

import { canon, canonical, form, usedGiven } from "./canonical.ts";
import type { Form } from "./canonical.ts";
import { compareKeys } from "./label.ts";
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

const rolesEq = (a: Edge[1]["rolesLeft"], b: Edge[1]["rolesLeft"]) =>
    a.length === b.length && a.every((r, i) => r.name === b[i].name && r.predecessorType === b[i].predecessorType);

/** Two path conditions have the same roles, as written or from the other end (`rolesRelated`). */
const rolesRelated = (e: Edge, f: Edge) =>
    (rolesEq(e[1].rolesLeft, f[1].rolesLeft) && rolesEq(e[1].rolesRight, f[1].rolesRight)) ||
    (rolesEq(e[1].rolesLeft, f[1].rolesRight) && rolesEq(e[1].rolesRight, f[1].rolesLeft));

const sameUnder = <A, B>(r: (a: A, b: B) => boolean, xs: A[], ys: B[]) =>
    xs.every(x => ys.some(y => r(x, y))) && ys.every(y => xs.some(x => r(x, y)));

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

/** The established feeds the counts check leaves for the requested feed (`Rule.candidates`). */
export const candidates = (established: Specification[], f: Specification): Specification[] =>
    established.filter(e => countsAgree(f, e));
