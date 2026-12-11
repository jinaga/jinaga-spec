// What each cut costs and delivers (jinaga-spec#165, T7; docs/tiers.md,
// "T7: the dependent cut", "What each cut costs and delivers"). For a
// specification written one way, it compares K (cost.mts) feed by feed, and
// builds seeded random graphs typed to it and compares, for the feeds cut as
// written (`buildFeeds`) and cut at what each condition depends
// on (`dependentFeedsOf`), the distinct facts the feeds' rows bind and the
// rows themselves, evaluated by the port's semantics (`evalMatches`,
// ports/typescript/content-proof.ts).
//
// A graph varies two things. `p` is the co-occurrence of sibling witnesses:
// a host fact that has a successor of one type also has one of each later
// sibling type with probability p (p = 0: mutually exclusive), and one of a
// sibling type with no earlier sibling present with probability 1/2.
// `fanout` is the most successors of one type a host gets (each 1..fanout).
// The snapshot model: the whole graph is read at once. A replica that
// already holds a fact keeps it, so in a stream the written cut withholds
// only witnesses that arrive after the first condition's witness; a snapshot
// overstates its saving.
import { randomFrom } from "./random.mts";
import { feedCost } from "./cost.mts";

type Edge = { from: string; role: string; to: string };
type Fact = { id: number; type: string; predecessors: { role: string; id: number }[] };

/** Every role the specification walks, as an edge from a type to its predecessor type, and every label's type. */
function edgesOf(spec: any): { edges: Edge[]; types: Map<string, string> } {
  const edges: Edge[] = [], types = new Map<string, string>();
  for (const g of spec.given) types.set(g.label.name, g.label.type);
  const walk = (start: string, roles: any[]) => {
    let t = start;
    for (const r of roles) { edges.push({ from: t, role: r.name, to: r.predecessorType }); t = r.predecessorType; }
  };
  const matches = (ms: any[]) => { for (const m of ms) types.set(m.unknown.name, m.unknown.type); for (const m of ms) for (const c of m.conditions) cond(m, c); };
  const cond = (m: any, c: any) => {
    if (c.type === "path") { walk(m.unknown.type, c.rolesLeft); walk(types.get(c.labelRight) ?? "?", c.rolesRight); }
    else matches(c.matches);
  };
  const projection = (p: any) => { if (p?.type === "composite") for (const c of p.components) if (c.type === "specification") { matches(c.matches); projection(c.projection); } };
  matches(spec.matches); projection(spec.projection);
  const seen = new Set<string>();
  return { edges: edges.filter(e => { const k = `${e.from}.${e.role}.${e.to}`; if (seen.has(k)) return false; seen.add(k); return true; }), types };
}

/**
 * A graph typed to the specification. Where its types form a cycle, the role
 * that closes it is left off: a fact never has a predecessor of a type
 * ordered after its own. A role from a type to itself points, half the
 * time, at an earlier fact of that type.
 */
export function graphOf(spec: any, seed: number, p: number, fanout: number, cap = 80): Fact[] {
  const { rand, below } = randomFrom(seed);
  const { edges } = edgesOf(spec);
  const all = new Set<string>([...spec.given.map((g: any) => g.label.type), ...edges.flatMap(e => [e.from, e.to])]);
  const out = (t: string) => edges.filter(e => e.from === t);
  // Predecessor types first.
  const order: string[] = [], seen = new Set<string>();
  const visit = (t: string) => {
    if (seen.has(t)) return;
    seen.add(t);
    for (const e of out(t)) visit(e.to);
    order.push(t);
  };
  for (const t of all) visit(t);
  const facts: Fact[] = [];
  const ofType = (t: string) => facts.filter(f => f.type === t);
  // Each host's successor types, in order: siblings.
  const before = (a: string, b: string) => order.indexOf(a) < order.indexOf(b);
  const hostEdge = (t: string) => out(t).find(e => before(e.to, t));
  for (const t of order) {
    const h = hostEdge(t);
    if (!h) { for (let i = 0; i < 2; i++) facts.push({ id: facts.length + 1, type: t, predecessors: [] }); continue; }
    const siblings = order.filter(s => hostEdge(s)?.to === h.to);
    const k = siblings.indexOf(t);
    for (const host of ofType(h.to)) {
      const earlier = siblings.slice(0, k).some(s => facts.some(f => f.type === s && f.predecessors.some(q => q.id === host.id)));
      const pr = k === 0 ? 0.7 : earlier ? p : 0.5;
      if (rand() >= pr) continue;
      const n = 1 + below(fanout);
      for (let i = 0; i < n && facts.length < cap; i++) {
        const predecessors = [{ role: h.role, id: host.id }];
        for (const e of out(t)) if (e !== h && before(e.to, t)) { const c = ofType(e.to); if (c.length > 0) predecessors.push({ role: e.role, id: c[below(c.length)].id }); }
        // A role from a type to itself: half the time, an earlier fact of the type.
        for (const e of out(t)) if (e.to === t) { const c = ofType(t); if (c.length > 0 && rand() < 0.5) predecessors.push({ role: e.role, id: c[below(c.length)].id }); }
        facts.push({ id: facts.length + 1, type: t, predecessors });
      }
    }
  }
  return facts;
}

/** The givens, bound as `delivered` binds them. */
export function givensOf(spec: any, g: Fact[]): Map<string, number> {
  const givens = new Map<string, number>(), used = new Set<number>();
  for (const gv of spec.given) {
    const f = g.find(x => x.type === gv.label.type && !used.has(x.id)) ?? g.find(x => x.type === gv.label.type);
    if (f) { givens.set(gv.label.name, f.id); used.add(f.id); }
  }
  return givens;
}

/** The distinct facts the feeds' rows bind to their unknowns, and the number of rows. */
export function delivered(evalMatches: any, spec: any, feeds: any[], g: Fact[]): { facts: Set<number>; rows: number } {
  const facts = new Set<number>(); let rows = 0;
  const givens = new Map<string, number>();
  // Distinct givens of one type bind distinct facts, where the graph has them.
  const used = new Set<number>();
  for (const gv of spec.given) {
    const f = g.find(x => x.type === gv.label.type && !used.has(x.id)) ?? g.find(x => x.type === gv.label.type);
    if (f) { givens.set(gv.label.name, f.id); used.add(f.id); }
  }
  for (const f of feeds) {
    const env = new Map<string, number>();
    for (const gv of f.given) { const id = givens.get(gv.label.name); if (id !== undefined) env.set(gv.label.name, id); }
    for (const e of evalMatches(g, env, f.matches)) {
      rows++;
      for (const m of f.matches) { const id = e.get(m.unknown.name); if (id !== undefined) facts.add(id); }
    }
  }
  return { facts, rows };
}

export const PS = [0, 0.5, 1];
export const FANOUTS = [1, 2, 3];

/** Compare the two cuts of one writing on its graphs, counting into `bump` and `maxS` under `tag`. */
export function compareCuts(port: { buildFeeds: any; dependentFeedsOf: any; evalMatches: any; isLinked: any; level: any; ownFeedsOf?: any; withhold?: any }, w: any, seed: number,
    tag: string, bump: (k: string) => void, maxS: (k: string, n: number) => void) {
  const written = port.buildFeeds(structuredClone(w)), dependent = port.dependentFeedsOf(structuredClone(w));
  // K, feed by feed, where the two walks list the same number of feeds (then
  // in the same order); where they do not, counted as kLengthsDiffer.
  bump(`${tag}:writings`);
  // Each dependent feed joined (`tierBy_linked`, for the written cut).
  if (!dependent.every((f: any) => port.isLinked(port.level(f.matches)))) {
    bump(`${tag}:dependentNotLinked`); if (process.env.LIST) console.log("NOT LINKED", tag, JSON.stringify(w));
  }
  if (written.length !== dependent.length) bump(`${tag}:kLengthsDiffer`);
  else written.forEach((f: any, i: number) => {
    const kw = feedCost(f), kd = feedCost(dependent[i]);
    // -1: past 20 undetermined unknowns, not measured.
    if (kw < 0 || kd < 0) { bump(`${tag}:kUnmeasured`); return; }
    const d = kw - kd;
    if (d > 0) bump(`${tag}:kWrittenHigher`);
    if (d < 0) { bump(`${tag}:kDependentHigher`); if (process.env.LIST) console.log("K HIGHER", tag, JSON.stringify(w)); }
  });
  for (const p of PS) for (const fanout of FANOUTS) {
    const g = graphOf(w, seed * 31 + Math.round(p * 10) * 7 + fanout, p, fanout);
    const a = delivered(port.evalMatches, w, written, g), b = delivered(port.evalMatches, w, dependent, g);
    const k = `${tag}:p=${p}`;
    bump(`${k}:graphs`);
    const fa = a.facts.size, fb = b.facts.size;
    // One cut sending nothing while the other sends something is counted on
    // its own; ratios are taken only over a positive denominator.
    const cmp = (what: string, w: number, d: number) => {
      if (w < d) { bump(`${k}:${what}WrittenFewer`); if (w === 0) bump(`${k}:${what}WrittenNone`); else maxS(`${k}:max${what}DependentOverWritten%`, Math.round(100 * d / w)); }
      if (w > d) { bump(`${k}:${what}WrittenMore`); if (d === 0) bump(`${k}:${what}DependentNone`); else maxS(`${k}:max${what}WrittenOverDependent%`, Math.round(100 * w / d)); }
    };
    cmp("facts", fa, fb); cmp("rows", a.rows, b.rows);
    // WITHHOLD=1 (jinaga-spec#165 T18): whether each cut withholds the details
    // of every excluded entity (`withhold.ts`), and whether the facts the
    // dependent cut sends beyond the written cut's are details.
    if (port.withhold) {
      const W = port.withhold, env = givensOf(w, g);
      const r = W.reached(W.withholdForm(structuredClone(w)), g, env);
      for (const [cut, fs] of [["written", written], ["dependent", dependent], ["own", port.ownFeedsOf(structuredClone(w))]] as const)
        if (!W.withholdsOn(fs, g, env, (x: number) => r.has(x))) {
          bump(`${k}:${cut}DoesNotWithhold`);
          if (process.env.LIST) console.log("NOT WITHHELD", cut, tag, JSON.stringify(w), JSON.stringify(g));
        }
      const extra = [...b.facts].filter(x => !a.facts.has(x));
      if (extra.length > 0) {
        bump(`${k}:dependentSendsMore`);
        if (extra.some(x => !r.has(x))) bump(`${k}:dependentSendsMoreDetails`);
      }
    }
    if ([...a.facts].some(x => !b.facts.has(x))) { bump(`${k}:writtenNotSubsetOfDependent`); if (process.env.LIST) console.log("NOT SUBSET", tag, JSON.stringify(w), JSON.stringify(g)); }
    if ([...b.facts].some(x => !a.facts.has(x))) bump(`${k}:dependentNotSubsetOfWritten`);
  }
}
