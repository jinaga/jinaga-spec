// Canonical labelling (Label.lean, jinaga-spec#114): individualization and
// refinement, its three choices fixed so that every implementation computes
// the same canonical form, byte for byte.
//
//   1. Refinement (`colours`): colour refinement (1-WL). A name's colour
//      becomes its rank among the signatures: its colour, then each edge from
//      it once, its label followed by the colour at its other end, sorted.
//   2. Target cell (`targetCell`): the first smallest cell of two or more, in
//      colour order; when every cell is one name, the one of least colour.
//   3. Leaf order (`explore`, `canonicalLeaf`): the leaf of least key.
//
// Pruning skips a branch whose first leaf has the key of a leaf already found
// at the node; it never changes the result (`explore_complete`).

/** A key: a list of numbers, compared item by item, a key before every longer one it starts. */
export type Key = number[];

/** Keys compared item by item, a key before every longer one it starts (Lean's `List` order on `Nat`). */
export const compareKeys = (a: Key, b: Key): number => {
    for (let i = 0; i < Math.min(a.length, b.length); i++) if (a[i] !== b[i]) return a[i] - b[i];
    return a.length - b.length;
};

/** The list, each item written out by `key`: `1` before each, `0` after the last (`listKey`). */
export const listKey = <T>(key: (x: T) => Key, xs: T[]): Key => {
    const out: Key = [];
    for (const x of xs) out.push(1, ...key(x));
    out.push(0);
    return out;
};

/** A name as its characters' code points (`nameKey`). */
export const nameKey = (n: string): Key => listKey((c: string) => [c.codePointAt(0)!], Array.from(n));

/** The keys, sorted (`sortKeys`). */
export const sortKeys = (ks: Key[]): Key[] => [...ks].sort(compareKeys);

/** Where `x` first is in `xs`, if it is there (`indexIn`). */
export const indexIn = (x: string, xs: string[]): number | undefined => {
    const i = xs.indexOf(x);
    return i >= 0 ? i : undefined;
};

/** The item of `x :: xs` with the least key; the first of them, if several (`minByKey`). */
export const minByKey = <T>(key: (x: T) => Key, x: T, xs: T[]): T =>
    xs.reduce((m, y) => compareKeys(key(m), key(y)) <= 0 ? m : y, x);

/** The renaming that takes the `i`th of `o2` to the `i`th of `o1`, and keeps every other name (`alignWith`). */
export const alignWith = (o1: string[], o2: string[]) => (x: string): string => {
    const i = indexIn(x, o2);
    return i === undefined ? x : (o1[i] ?? x);
};

/** Colours by name; a name the table lacks is `0` (`lookup`). */
export type Table = Map<string, number>;
export const lookup = (t: Table, x: string): number => t.get(x) ?? 0;

/** A coloured graph (`CGraph`): names, each with a colour, and labelled edges between them. */
export type CGraph = { nodes: string[]; colour: (x: string) => Key; edges: [string, Key, string][] };

/** Each name with its rank by its key: how many of the names have a smaller key (`rankBy`). */
export const rankBy = (keys: [string, Key][]): Table => {
    const t: Table = new Map();
    for (const [x, k] of keys) if (!t.has(x)) t.set(x, keys.filter(([, k2]) => compareKeys(k2, k) < 0).length);
    return t;
};

/** Each edge from each name, once each (`(G.edges.filter (·.1 == x)).eraseDups`). */
const edgesFrom = (G: CGraph): Map<string, [Key, string][]> => {
    const out = new Map<string, [Key, string][]>(), seen = new Set<string>();
    for (const e of G.edges) {
        const id = JSON.stringify(e);
        if (seen.has(id)) continue;
        seen.add(id);
        if (!out.has(e[0])) out.set(e[0], []);
        out.get(e[0])!.push([e[1], e[2]]);
    }
    return out;
};

/** What `x` is in a round of refinement under the colours `c` (`CGraph.signature`). */
const signature = (from: Map<string, [Key, string][]>, c: Table, x: string): Key =>
    [lookup(c, x), ...listKey((k: Key) => k, sortKeys((from.get(x) ?? []).map(([l, y]) => [...l, lookup(c, y)])))];

/** How many colours the table gives (`colourCount`). */
const colourCount = (c: Table): number => {
    const values = new Set(c.values());
    let n = 0;
    for (let i = 0; i < c.size; i++) if (values.has(i)) n++;
    return n;
};

/** The refinement (`CGraph.colours`, `CGraph.refineFrom`): ranked colours, refined at most a round for each node. */
export const colours = (G: CGraph): Table => {
    const from = edgesFrom(G);
    let c = rankBy(G.nodes.map(x => [x, G.colour(x)]));
    for (let n = G.nodes.length; n > 0; n--) {
        const c2 = rankBy(G.nodes.map(x => [x, signature(from, c, x)]));
        if (colourCount(c2) <= colourCount(c)) break;
        c = c2;
    }
    return c;
};

/** What the target cell is chosen by, for the cell of `u` among `r` (`cellKey`). */
const cellKey = (c: Table, r: string[], u: string): Key => {
    const size = r.filter(v => lookup(c, v) === lookup(c, u)).length;
    return size >= 2 ? [0, size, lookup(c, u)] : [1, lookup(c, u)];
};

/** The target cell among the names `r` not yet individualized, coloured `c` (`targetCell`). */
export const targetCell = (c: Table, r: string[]): string[] => {
    const keys = r.map(u => [u, cellKey(c, r, u)] as [string, Key]);
    return keys.filter(([, k]) => keys.every(([, k2]) => compareKeys(k, k2) <= 0)).map(([u]) => u);
};

export type Cell = (p: string[], r: string[]) => string[];

/** The leaf below `p`, the names `r` left: each time, the first name of the target cell (`firstLeaf`). */
export const firstLeaf = (cell: Cell, n: number, p: string[], r: string[]): string[] => {
    while (n > 0 && r.length > 0) {
        const u = cell(p, r)[0];
        if (u === undefined) return p;
        p = [...p, u]; r = r.filter(x => x !== u); n--;
    }
    return p;
};

/** The search (`explore`): the leaves found below `p`, the names `r` left, each with its key. */
export function explore(cell: Cell, key: (o: string[]) => Key, n: number, p: string[], r: string[]): [string[], Key][] {
    if (r.length === 0) return [[p, key(p)]];
    if (n === 0) return [];
    let found: [string[], Key][] = [];
    for (const u of cell(p, r)) {
        const rest = r.filter(x => x !== u);
        if (found.length === 0) { found = explore(cell, key, n - 1, [...p, u], rest); continue; }
        const k = key(firstLeaf(cell, n - 1, [...p, u], rest));
        if (found.some(([, k2]) => compareKeys(k2, k) === 0)) continue;
        found = [...found, ...explore(cell, key, n - 1, [...p, u], rest)];
    }
    return found;
}

/** The canonical leaf: of the leaves the search finds, the one of least key (`canonicalLeaf`). */
export const canonicalLeaf = (cell: Cell, key: (o: string[]) => Key, domain: string[]): [string[], Key] | undefined => {
    const [l, ...ls] = explore(cell, key, domain.length, [], domain);
    return l === undefined ? undefined : minByKey(e => e[1], l, ls);
};
