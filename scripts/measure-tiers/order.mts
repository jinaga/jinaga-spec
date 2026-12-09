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
// Prints the counts as JSON, by tag; LIST=1 also prints each varying source.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { randomFrom } from "./random.mts";

const [portDir, nRandomS, seedS, ...corpora] = process.argv.slice(2);
const imp = (f: string) => import(pathToFileURL(join(portDir, f)).href);
const { buildFeeds, dependentFeedsOf, level } = await imp("feed-builder.ts");
const { canonFeedsOf } = await imp("canon-order.ts");
const { readKey, collapseSpecification } = await imp("established.ts");
const { reduceGivenConditions } = await imp("inverse-candidates.ts");
const { withDistinctLabels } = await imp("distinct-labels.ts");
const { contextChainErrors, contextChainErrorsBy } = await imp("context-chain.ts");
const { isProductFree, isLinked, isWellFormed } = await imp("well-formed.ts");
const { writings } = await imp("writings.ts");
const clone = (x: any) => structuredClone(x);

/* ---------------- Random context chains with several conditions on a match ---------------- */

const { below, pick } = randomFrom(Number(seedS));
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
function allWritings(s: any, cap: number): any[] | null {
  const levelW = (ms: any[]): any[][] | null => {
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
  const w = levelW(s.matches);
  return w ? w.map(ms => ({ ...s, matches: ms })) : null;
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
  if (contextChainErrorsBy(true, ren).length > 0) return;
  const tag = `${corpus}/${contextChainErrors(ren).length === 0 ? "T4" : "T5only"}${aliasIn(ren.matches, 0) ? "+alias" : ""}`;
  bump(`${tag}:specs`);
  if (existentialCount(ren.matches) > 10) { bump(`${tag}:skipped`); return; }
  if (!isProductFree(clone(ren))) bump(`${tag}:notProductFree`);
  const canon = keys(canonFeedsOf(clone(red)));
  const ws = allWritings(ren, 5000) ?? [ren, writing(ren, "rev"), writing(ren, "pathsLast"),
    ...Array.from({ length: 8 }, () => writing(ren, "rand"))];
  const sets = new Set<string>(), dep = new Set<string>();
  let more = false, fewer = false, notLinked = false;
  for (const w of ws) {
    const fs = buildFeeds(clone(w));
    if (!fs.every((f: any) => isLinked(level(f.matches)))) notLinked = true;
    const k = keys(fs);
    sets.add(setKey(k));
    if (k.size > canon.size) more = true;
    if (k.size < canon.size) fewer = true;
    dep.add(setKey(keys(dependentFeedsOf(clone(w)))));
  }
  maxS(`${tag}:maxDistinctReadKeySets`, sets.size);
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
  try { check(genSpec(), "random", `${seedS}#${i}`); } catch (e: any) { bump("error"); console.error(`random#${i}`, e.message); }
}
console.log(JSON.stringify(Object.fromEntries(Object.entries(stats).sort()), null, 1));
