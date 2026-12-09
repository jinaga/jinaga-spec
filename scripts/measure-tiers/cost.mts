// The cost of a feed, as the sixth tier measures it (jinaga-spec#165, T6;
// docs/tiers.md, "The excess of the written cut"). A path condition
// `u.L = r.R` with no roles on the left makes `u` a function of `r` (`u` is
// `r` followed up `R`), and one with no roles on the right makes `r` a
// function of `u`. Of a list of matches and the labels `det0` already bound
// (a feed's givens), K is the least number of its unknowns that, with
// `det0`, determine all of them through those functions: the dimension of the
// product its tuples range over. A feed of K = 1 has at most as many tuples
// as the facts one unknown ranges over; each further unit of K multiplies
// them by another fan-out.
const isPath = (c: any) => c.type === "path";

function closure(edges: [string, string][], start: Set<string>): Set<string> {
    const s = new Set(start);
    for (let changed = true; changed;) {
        changed = false;
        for (const [a, b] of edges) if (s.has(a) && !s.has(b)) { s.add(b); changed = true; }
    }
    return s;
}

function edgesOf(ms: any[]): [string, string][] {
    const e: [string, string][] = [];
    for (const m of ms) for (const c of m.conditions) if (isPath(c)) {
        if (c.rolesLeft.length === 0) e.push([c.labelRight, m.unknown.name]);
        if (c.rolesRight.length === 0) e.push([m.unknown.name, c.labelRight]);
    }
    return e;
}

function* subsets(xs: string[], k: number, from = 0): Generator<string[]> {
    if (k === 0) { yield []; return; }
    for (let i = from; i <= xs.length - k; i++) for (const r of subsets(xs, k - 1, i + 1)) yield [xs[i], ...r];
}

/** K of a list of matches (path conditions only) after `det0`; -1 past 20 undetermined unknowns. */
export function costOf(ms: any[], det0: string[]): number {
    const own = ms.map((m: any) => m.unknown.name);
    const e = edgesOf(ms);
    const base = closure(e, new Set(det0));
    const free = own.filter((x: string) => !base.has(x));
    if (free.length > 20) return -1;
    for (let k = 0; k <= free.length; k++)
        for (const S of subsets(free, k))
            if (own.every((x: string) => closure(e, new Set([...base, ...S])).has(x))) return k;
    return free.length;
}

/** K of a feed: its matches after its givens. */
export const feedCost = (f: any): number => costOf(f.matches, f.given.map((g: any) => g.label.name));

/**
 * The excess of the written cut over the cut at what each condition depends
 * on, feed by feed (the two walks list the same feeds in the same order):
 * how many written feeds have a larger K than the dependent one, and the
 * largest difference. Null when the two lists differ in length.
 */
export function excessOf(written: any[], dependent: any[]): { n: number; max: number } | null {
    if (written.length !== dependent.length) return null;
    let n = 0, max = 0;
    written.forEach((f: any, i: number) => {
        // costOf gives -1 for a feed too large to measure: such a pair has no
        // excess to compare, rather than a difference of a sentinel.
        const w = feedCost(f), dep = feedCost(dependent[i]);
        if (w < 0 || dep < 0) return;
        const d = w - dep;
        if (d > 0) { n++; max = Math.max(max, d); }
    });
    return { n, max };
}
