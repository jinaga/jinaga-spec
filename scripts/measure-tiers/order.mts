// Measures the order dependence of the fifth tier (jinaga-spec#165, T5;
// docs/tiers.md, "The cost of order dependence" and "Distribution"). Usage,
// from ports/typescript:
//
//   npx tsx ../../scripts/measure-tiers/order.mts <port-dir> <n-random> <seed> [corpus.jsonl ...]
//
// It reads each corpus line ({ corpus, source, spec }, as run.sh writes them,
// and t5-hand.jsonl beside this script), then generates <n-random> random
// specifications from <seed>: context chains whose matches carry several
// existential conditions, some isomorphic up to renaming and order, some an
// alias (a roleless join) away from another, some a change deep inside. A
// specification is measured if the port's `buildFeeds` accepts it after
// `reduceGivenConditions` and, renamed apart, the T5 check does
// (`contextChainErrorsBy(true, ·)`); it is tagged T4 if the T4 check accepts it
// too, else T5only, and +alias if a condition holds a roleless join.
//
// For each, over its writings — each match's existential conditions in every
// order at every depth, paths first, up to 5,000; otherwise the writing, its
// conditions reversed, its path conditions last and eight random orders — it
// counts:
//   specs, readKeySetVaries (the set of `readKey`s of `buildFeeds` cut as
//   written differs between writings), maxDistinctReadKeySets,
//   moreKeysThanCanon / fewerKeysThanCanon (some writing asks for more or fewer
//   distinct keys than `canonFeedsOf`), notLinked (some writing has a feed
//   that is not joined) and notProductFree (a level is a product);
//   dependentVaries: the same as readKeySetVaries with each excluding feed cut
//   at what its condition depends on (`dependentFeedsOf`);
//   and the distribution model, which reads a request as the replicator
//   does, collapsed and renamed apart (`Specification.readKeys`):
//   requestVaries (those keys differ between writings), and then
//   ruleAsWrittenRefuses (some writing asks for a key that another writing,
//   taken as the rule's share specification cut as written, does not
//   establish, as a rule whose feeds are built as written would refuse it),
//   establishedRefuses (some writing asks for a key outside `Rule.established`:
//   the feeds of every writing of the rule, `writings`, ./writings.ts), and
//   establishedSkipped (more than 6 existential conditions: the rule's
//   writings are not enumerated). A specification with more than 10
//   existential conditions is counted (specs, skipped) and not measured.
// With DELIVER=1 it counts only what each cut costs (K) and delivers on
// seeded graphs, on the first six writings (./deliver.mts), by tag and
// co-occurrence p.
// Prints the counts as JSON, by tag; LIST=1 also prints each varying source.
//
// The sixth tier (T6, forks; docs/tiers.md): a specification the T6 check
// accepts (`forkErrors`) and the T5 check refuses is tagged T6only. With
// MATCHES=1, the writings also reorder each level's matches, at every depth,
// every order that keeps the writing in its reading's own tier (T4's check for
// a T4 reading, T5's for T5only, T6's for T6only; a level of more than 6
// matches keeps its order), so that a fork's branches are written either way.
// Past 5,000 writings the sample adds sixteen random match reorders (each with
// its conditions shuffled), kept if they stay in the tier, and the reading is
// counted as sampled; excessExhaustive and excessEveryWritingExhaustive count
// only the readings whose writings were all enumerated. For
// each writing it also measures the excess of the written cut (cost.mts):
// excess (some writing has a feed cut as written whose K is larger than the
// same feed cut at what its condition depends on), excessEveryWriting (every
// writing has one: no order removes it), maxExcess, and
// dependentLengthDiffers (the two cuts list different numbers of feeds).
// With GEN=forks, the random specifications are forked ones: every match
// hangs from a target or an earlier match of its level (in a condition or a
// child, a later one sometimes from a match of its context), some with an extra
// join to an earlier match or the context, some with existential conditions
// that name an earlier match of their host's level.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { randomFrom } from "./random.mts";

const [portDir, nRandomS, seedS, ...corpora] = process.argv.slice(2);
const imp = (f: string) => import(pathToFileURL(join(portDir, f)).href);
const { buildFeeds, dependentFeedsOf, ownFeedsOf, level } = await imp("feed-builder.ts");
const withhold = process.env.WITHHOLD ? await imp("withhold.ts") : undefined;
const { canonFeedsOf } = await imp("canon-order.ts");
const { readKey, collapseSpecification } = await imp("established.ts");
const { reduceGivenConditions } = await imp("inverse-candidates.ts");
const { withDistinctLabels } = await imp("distinct-labels.ts");
const { contextChainErrors, contextChainErrorsBy, forkErrors } = await imp("context-chain.ts");
const { excessOf } = await import("./cost.mts");
const { compareCuts } = await import("./deliver.mts");
const { evalMatches } = await imp("content-proof.ts");
const { isProductFree, isLinked, isWellFormed } = await imp("well-formed.ts");
const { writings } = await imp("writings.ts");
const clone = (x: any) => structuredClone(x);

/* ---------------- Random context chains with several conditions on a match ---------------- */

const { below, pick } = randomFrom(Number(seedS));
const MATCHES = !!process.env.MATCHES;
let fresh = 0, budget = 0;
const TYPES = ["A", "B"];
const alias = (p: string) => ({ type: "path", rolesLeft: [], labelRight: p, rolesRight: [] });
const path = (p: string, pt: string, role?: string) =>
  ({ type: "path", rolesLeft: [{ name: role ?? pt.toLowerCase(), predecessorType: pt }], labelRight: p, rolesRight: [] });

function genCond(host: [string, string], d: number, given: [string, string]): any {
  const ms: any[] = []; let prev = host;
  for (let i = 0, n = below(4) === 0 ? 2 : 1; i < n && budget > 0; i++) {
    budget--;
    let type = pick(TYPES); const name = `x${fresh++}`;
    let cs: any[];
    if (below(5) === 0) { type = prev[1]; cs = [alias(prev[0])]; }
    else cs = [path(prev[0], prev[1], i === 0 && below(5) === 0 ? "alt" : undefined)];
    if (i === 0 && below(8) === 0) cs.push(path(given[0], given[1]));
    cs.push(...genConds([name, type], d + 1, given));
    ms.push({ unknown: { name, type }, conditions: cs }); prev = [name, type];
  }
  if (ms.length === 0) { budget = 0; ms.push({ unknown: { name: `x${fresh++}`, type: "A" }, conditions: [path(host[0], host[1])] }); }
  return { type: "existential", exists: below(2) === 0, matches: ms };
}
function renameFresh(c: any): any {
  const map = new Map<string, string>();
  const walk = (x: any): any => {
    if (Array.isArray(x)) return x.map(walk);
    if (!x || typeof x !== "object") return x;
    if (x.unknown) map.set(x.unknown.name, `x${fresh++}`);
    const o: any = {};
    for (const k of Object.keys(x)) o[k] = walk(x[k]);
    if (o.unknown) o.unknown = { ...o.unknown, name: map.get(x.unknown.name) };
    if (o.type === "path" && map.has(o.labelRight)) o.labelRight = map.get(o.labelRight);
    return o;
  };
  return walk(c);
}
function shuffleDeep(c: any): any {
  for (const m of c.matches) {
    const ps = m.conditions.filter((x: any) => x.type === "path"), ex = m.conditions.filter((x: any) => x.type !== "path");
    for (let i = ex.length - 1; i > 0; i--) { const j = below(i + 1); [ex[i], ex[j]] = [ex[j], ex[i]]; }
    ex.forEach(shuffleDeep);
    m.conditions = below(2) === 0 ? [...ps, ...ex] : [...ex, ...ps];
  }
  return c;
}
function mutateDeep(c: any): any {
  c = clone(c);
  let cur = c, parent: any = null;
  for (;;) {
    const m = cur.matches[cur.matches.length - 1];
    const ex = m.conditions.filter((x: any) => x.type !== "path");
    if (ex.length === 0) {
      const r = below(3);
      if (r === 0) m.unknown.type = m.unknown.type === "A" ? "B" : "A";
      else if (r === 1 && parent) cur.exists = !cur.exists;
      else m.conditions.push({ type: "existential", exists: below(2) === 0,
        matches: [{ unknown: { name: `x${fresh++}`, type: "A" }, conditions: [path(m.unknown.name, m.unknown.type)] }] });
      return renameFresh(c);
    }
    parent = cur; cur = pick(ex);
  }
}
function aliasOf(c: any): any {
  c = renameFresh(shuffleDeep(clone(c)));
  const last = c.matches[c.matches.length - 1];
  c.matches.push({ unknown: { name: `x${fresh++}`, type: last.unknown.type }, conditions: [alias(last.unknown.name)] });
  return c;
}
function genConds(host: [string, string], d: number, given: [string, string]): any[] {
  if (d > 3 || budget <= 0) return [];
  const out: any[] = [];
  const k = d === 1 ? 1 + below(3) : below(3) === 0 ? 1 + below(2) : 0;
  for (let i = 0; i < k && budget > 0; i++) {
    if (out.length > 0 && below(3) === 0) {
      const src = pick(out), r = below(4);
      out.push(r === 0 ? renameFresh(shuffleDeep(clone(src))) : r === 1 ? aliasOf(src) : mutateDeep(src));
    } else out.push(genCond(host, d, given));
  }
  return out;
}
function genSpec(): any {
  fresh = 0; budget = 9;
  const given: [string, string] = ["g", "R"];
  const top: any[] = []; let prev = given;
  const n = 1 + below(2);
  for (let i = 0; i < n; i++) {
    const type = i === 0 ? "T" : "U", name = `t${i}`;
    top.push({ unknown: { name, type },
      conditions: [path(prev[0], prev[1]), ...(i === n - 1 || below(2) === 0 ? genConds([name, type], 1, given) : [])] });
    prev = [name, type];
  }
  return { given: [{ label: { name: "g", type: "R" }, conditions: [] }], matches: top,
    projection: { type: "fact", label: top[top.length - 1].unknown.name } };
}

/* ---------------- Random forked specifications (GEN=forks) ---------------- */

type L = [string, string];
const FTYPES = ["A", "B", "C"];
const succ = ([p, pt]: L) => path(p, pt);
const pred = ([p]: L, t: string) => ({ type: "path", rolesLeft: [], labelRight: p, rolesRight: [{ name: t.toLowerCase(), predecessorType: t }] });
const hang = (l: L, t: string) => below(10) < 7 ? succ(l) : pred(l, t);
function genForkLevel(depth: number, targets: L[], ctx: L[], n: number): any[] {
  const out: any[] = [], names: L[] = [];
  for (let i = 0; i < n; i++) {
    const type = pick(FTYPES), name = `x${fresh++}`;
    // A later match in a condition or a child may hang from its context's
    // matches (the host, its level's earlier matches, the enclosing unknowns), never a given.
    const inScope = ctx.filter(([l]) => l.startsWith("x"));
    const on: L = i === 0 ? pick(targets) : depth > 0 && inScope.length && below(4) === 0 ? pick(inScope)
      : (below(2) ? names[names.length - 1] : pick(names));
    const cs: any[] = [hang(on, type)];
    if (below(5) === 0) {
      const pool = i === 0 ? ctx : [...names, ...ctx];
      const l = pool.length ? pick(pool) : undefined;
      if (l && l[0] !== on[0]) cs.push(succ(l));
    }
    for (let k = depth < 3 ? below(3) : 0; k > 0; k--) if (below(2) === 0) {
      const inner = genForkLevel(depth + 1, [[name, type]], [...ctx, ...names, [name, type]], below(2) + 1);
      if (below(5) === 0 && names.length) inner[0].conditions.push(succ(pick(names)));
      cs.push({ type: "existential", exists: below(3) === 0, matches: inner });
    }
    out.push({ unknown: { name, type }, conditions: cs }); names.push([name, type]);
  }
  return out;
}
function genForkSpec(): any {
  fresh = 0;
  const givens: L[] = below(3) === 0 ? [["p1", "R"], ["p2", "A"]] : [["p1", "R"]];
  const ms = genForkLevel(0, givens, givens, below(4) + 1);
  const enc: L[] = ms.map((m: any) => [m.unknown.name, m.unknown.type]);
  const comps: any[] = enc.map(([l]) => ({ type: "fact", name: l, label: l }));
  for (let c = below(3); c > 0; c--) {
    const cm = genForkLevel(1, enc, [...givens, ...enc], below(3) + 1);
    comps.push({ type: "specification", name: `k${fresh++}`, matches: cm,
      projection: { type: "composite", components: cm.map((m: any) => ({ type: "fact", name: m.unknown.name, label: m.unknown.name })) } });
  }
  return { given: givens.map(([name, type]) => ({ label: { name, type }, conditions: [] })), matches: ms,
    projection: { type: "composite", components: comps } };
}

/* ---------------- Writings: each match's existential conditions reordered ---------------- */

function writing(s: any, mode: "rev" | "rand" | "pathsLast"): any {
  const t = clone(s);
  const visit = (ms: any[]) => ms.forEach((m: any) => {
    m.conditions.forEach((c: any) => { if (c.type !== "path") visit(c.matches); });
    const ps = m.conditions.filter((c: any) => c.type === "path"), ex = m.conditions.filter((c: any) => c.type !== "path");
    if (mode === "rev") m.conditions = [...ps, ...[...ex].reverse()];
    else if (mode === "pathsLast") m.conditions = [...ex, ...ps];
    else {
      const a = [...m.conditions];
      for (let i = a.length - 1; i > 0; i--) { const j = below(i + 1); [a[i], a[j]] = [a[j], a[i]]; }
      m.conditions = a;
    }
  });
  visit(t.matches);
  return t;
}
function* perms<T>(xs: T[]): Generator<T[]> {
  if (xs.length <= 1) { yield xs; return; }
  for (let i = 0; i < xs.length; i++) for (const p of perms([...xs.slice(0, i), ...xs.slice(i + 1)])) yield [xs[i], ...p];
}
// Each level's matches shuffled, at the top, in every existential condition and in every child.
function matchReorder(s: any): any {
  const t = clone(s);
  const shuffle = (a: any[]) => { for (let i = a.length - 1; i > 0; i--) { const j = below(i + 1); [a[i], a[j]] = [a[j], a[i]]; } };
  const visit = (ms: any[]) => { shuffle(ms); ms.forEach((m: any) => m.conditions.forEach((c: any) => { if (c.type !== "path") visit(c.matches); })); };
  const proj = (p: any) => { if (p.type === "composite") p.components.forEach((c: any) => { if (c.type === "specification") { visit(c.matches); proj(c.projection); } }); };
  visit(t.matches); proj(t.projection);
  return t;
}
function allWritings(s: any, cap: number, keep: (t: any) => boolean): any[] | null {
  const levelW = (ms: any[]): any[][] | null => {
    if (MATCHES && ms.length > 1 && ms.length <= 6) {
      const out: any[][] = [];
      for (const p of perms(ms)) { const w = levelW1(p); if (!w) return null; out.push(...w); if (out.length > cap) return null; }
      return out;
    }
    return levelW1(ms);
  };
  const levelW1 = (ms: any[]): any[][] | null => {
    let acc: any[][] = [[]];
    for (const m of ms) {
      const ps = m.conditions.filter((c: any) => c.type === "path"), ex = m.conditions.filter((c: any) => c.type !== "path");
      const exW: any[][] = [];
      for (const c of ex) { const w = levelW(c.matches); if (!w) return null; exW.push(w.map(ms2 => ({ ...c, matches: ms2 }))); }
      const variants: any[] = [];
      for (const perm of perms(exW.map((_, i) => i))) {
        let combos: any[][] = [[]];
        for (const i of perm) { combos = combos.flatMap(cmb => exW[i].map(w => [...cmb, w])); if (combos.length > cap) return null; }
        for (const cmb of combos) variants.push({ unknown: m.unknown, conditions: [...ps, ...cmb] });
        if (variants.length > cap) return null;
      }
      acc = acc.flatMap(a => variants.map(v => [...a, v]));
      if (acc.length > cap) return null;
    }
    return acc;
  };
  const projW = (p: any): any[] | null => {
    if (!MATCHES || p.type !== "composite") return [p];
    let acc: any[][] = [[]];
    for (const c of p.components) {
      let vs: any[] = [c];
      if (c.type === "specification") {
        const ms = levelW(c.matches), ps = projW(c.projection);
        if (!ms || !ps) return null;
        vs = ms.flatMap(m => ps.map(q => ({ ...c, matches: m, projection: q })));
      }
      acc = acc.flatMap(a => vs.map(v => [...a, v]));
      if (acc.length > cap) return null;
    }
    return acc.map(cs => ({ ...p, components: cs }));
  };
  const w = levelW(s.matches), ps = projW(s.projection);
  if (!w || !ps || w.length * ps.length > cap) return null;
  // Only the writings that keep the reading in its own tier: a reordering that
  // puts a match before the one it hangs from is not a writing of that read.
  const all = w.flatMap(ms => ps.map(p => ({ ...s, matches: ms, projection: p })));
  return MATCHES ? all.filter(t => keep(clone(t))) : all;
}

/* ---------------- The measurement ---------------- */

const stats: Record<string, number> = {};
const bump = (k: string) => { stats[k] = (stats[k] ?? 0) + 1; };
const maxS = (k: string, n: number) => { stats[k] = Math.max(stats[k] ?? 0, n); };
const keys = (fs: any[]): Set<string> => new Set<string>(fs.map(readKey));
const setKey = (k: Set<string>) => JSON.stringify([...k].sort());
const aliasIn = (ms: any[], d: number): boolean => ms.some((m: any) => m.conditions.some((c: any) =>
  c.type === "path" ? d > 0 && c.rolesLeft.length === 0 && c.rolesRight.length === 0 : aliasIn(c.matches, d + 1)));
const existentialCount = (ms: any[]): number => ms.reduce((n: number, m: any) => n + m.conditions.reduce((k: number, c: any) =>
  c.type === "path" ? k : k + 1 + existentialCount(c.matches), 0), 0);
// A rule's feeds as the replicator compares them: its share specification renamed apart, collapsed, cut as written.
const ruleKeys = (w: any) => keys(buildFeeds(withDistinctLabels(collapseSpecification(withDistinctLabels(clone(w))))));

function check(spec: any, corpus: string, source: string) {
  let red: any;
  try { red = reduceGivenConditions(clone(spec)); if (!isWellFormed(red)) return; buildFeeds(clone(red)); } catch { return; }
  const ren = withDistinctLabels(clone(red));
  if (forkErrors(ren).length > 0) return;
  const tier = contextChainErrors(ren).length === 0 ? "T4" : contextChainErrorsBy(true, ren).length === 0 ? "T5only" : "T6only";
  const tag = `${corpus}/${tier}${aliasIn(ren.matches, 0) ? "+alias" : ""}`;
  bump(`${tag}:specs`);
  if (existentialCount(ren.matches) > 10) { bump(`${tag}:skipped`); return; }
  if (!isProductFree(clone(ren))) bump(`${tag}:notProductFree`);
  const canon = keys(canonFeedsOf(clone(red)));
  // Each reading's writings are filtered by its own tier's check, not by T6's.
  const keep = (t: any) => (tier === "T4" ? contextChainErrors(t) : tier === "T5only" ? contextChainErrorsBy(true, t) : forkErrors(t)).length === 0;
  const exhaustive = allWritings(ren, 5000, keep);
  if (!exhaustive) bump(`${tag}:sampled`);
  // Past the cap, a sample: conditions reordered and, with MATCHES, matches
  // reordered too, keeping only the reorders that stay in the reading's tier.
  const ws = exhaustive ?? [ren, writing(ren, "rev"), writing(ren, "pathsLast"),
    ...Array.from({ length: 8 }, () => writing(ren, "rand")),
    ...(MATCHES ? Array.from({ length: 16 }, () => writing(matchReorder(ren), "rand")).filter(t => keep(clone(t))) : [])];
  // DELIVER=1: only what each cut costs and delivers, on the first six writings
  // (deliver.mts); graph evaluation is exponential in a feed's length.
  if (process.env.DELIVER) {
    ws.slice(0, 6).forEach((w, i) => compareCuts({ buildFeeds, dependentFeedsOf, evalMatches, isLinked, level, ownFeedsOf, withhold }, w, Number(seedS) * 1000 + i,
      tag.replace(/\+alias$/, ""), bump, maxS));
    return;
  }
  const sets = new Set<string>(), dep = new Set<string>();
  let more = false, fewer = false, notLinked = false, excessAny = false, excessAll = true, maxExcess = 0, lenDiff = false;
  for (const w of ws) {
    const fs = buildFeeds(clone(w));
    const ex = excessOf(fs, dependentFeedsOf(clone(w)));
    // A writing whose cuts differ in length has no excess to compare, so
    // excess in every writing is not shown.
    if (!ex) { lenDiff = true; excessAll = false; }
    else { if (ex.n > 0) excessAny = true; else excessAll = false; maxExcess = Math.max(maxExcess, ex.max); }
    if (!fs.every((f: any) => isLinked(level(f.matches)))) notLinked = true;
    const k = keys(fs);
    sets.add(setKey(k));
    if (k.size > canon.size) more = true;
    if (k.size < canon.size) fewer = true;
    dep.add(setKey(keys(dependentFeedsOf(clone(w)))));
  }
  maxS(`${tag}:maxDistinctReadKeySets`, sets.size);
  maxS(`${tag}:writings`, ws.length);
  if (excessAny) bump(`${tag}:excess`);
  if (excessAny && excessAll) bump(`${tag}:excessEveryWriting`);
  if (excessAny && excessAll && exhaustive) bump(`${tag}:excessEveryWritingExhaustive`);
  if (excessAny && exhaustive) bump(`${tag}:excessExhaustive`);
  if (excessAny) maxS(`${tag}:maxExcess`, maxExcess);
  if (lenDiff) bump(`${tag}:dependentLengthDiffers`);
  if (excessAny && process.env.LIST) console.log("EXCESS", `${corpus}:${source}`, maxExcess, excessAll ? "every writing" : "");
  if (notLinked) bump(`${tag}:notLinked`);
  if (more) bump(`${tag}:moreKeysThanCanon`);
  if (fewer) bump(`${tag}:fewerKeysThanCanon`);
  if (dep.size > 1) bump(`${tag}:dependentVaries`);
  if (sets.size > 1) bump(`${tag}:readKeySetVaries`);
  if (sets.size > 1 && process.env.LIST) console.log("VARIES", `${corpus}:${source}`, sets.size);
  // The replicator reads a request, as a rule's share specification, collapsed (`Specification.readKeys`).
  const R = ws.map(ruleKeys);
  if (new Set(R.map(setKey)).size <= 1) return;
  bump(`${tag}:requestVaries`);
  if (R.some(r => R.some(k => [...k].some(x => !r.has(x))))) bump(`${tag}:ruleAsWrittenRefuses`);
  if (existentialCount(ren.matches) > 6) { bump(`${tag}:establishedSkipped`); return; }
  const established = new Set<string>();
  for (const w of writings(collapseSpecification(clone(ren)))) for (const k of ruleKeys(w)) established.add(k);
  if (R.some(k => [...k].some(x => !established.has(x)))) {
    bump(`${tag}:establishedRefuses`);
    if (process.env.LIST) console.log("ESTABLISHED REFUSES", `${corpus}:${source}`);
  }
}

for (const f of corpora) for (const line of readFileSync(f, "utf8").split("\n")) {
  if (!line.trim()) continue;
  const o = JSON.parse(line);
  try { check(o.spec, o.corpus, o.source); } catch (e: any) { bump("error"); console.error(o.source, e.message); }
}
for (let i = 0; i < Number(nRandomS); i++) {
  try { check(process.env.GEN === "forks" ? genForkSpec() : genSpec(), "random", `${seedS}#${i}`); } catch (e: any) { bump("error"); console.error(`random#${i}`, e.message); }
}
console.log(JSON.stringify(Object.fromEntries(Object.entries(stats).sort()), null, 1));
