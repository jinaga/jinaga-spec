// Runs specifications through jinaga.js and jinaga-server and prints what each does.
//
//   npx tsx probe.mts <check> <path>
//
// <path> is a vector directory (every *.json with a `specification`), one vector
// JSON file, or a .jinaga file holding specification text.
//
// Checks:
//   wellformed    jinaga.js validateSpecification and wellFormedErrors (together,
//                 what assertWellFormed checks), and the parser for text
//   disconnected  jinaga.js detectDisconnectedSpecification
//   feeds         jinaga.js buildFeeds, printed as specification text
//   sql           jinaga-server sqlFromFeed on each feed (FEEDS=jinaga: jinaga.js's
//                 buildFeeds; default: the vector's expected.feeds, else buildFeeds);
//                 SHOW=1 prints each feed and its SQL
//   canonical     jinaga.js's skeleton comparison against the port's canonical
//                 forms (ports/typescript/canonical.ts): each feed of the port's
//                 feeds (content-proof.ts) of the specification, against each feed
//                 of a vector's rules' share specifications; reports each pair
//                 where jinaga.js's skeletons are equal and the forms are not
//                 equivalent, or the other way around. SHOW=1 prints each pair
//   rule          jinaga.js's registration of each of a vector's distribution
//                 rules (DistributionRules.combine, which builds the rule's
//                 feeds and refuses one it cannot build); reports each rule
//                 jinaga.js refuses, with its error
//   read          a fact read vector's steps (vectors/fact-read/), answered as
//                 jinaga-server's POST /read answers them (jinaga/jinaga-server#321):
//                 jinaga.js's DistributionEngine.canDistributeToAll on buildFeeds,
//                 run on a MemoryStore holding the vector's facts, then every
//                 projected result; reports each read whose status differs from
//                 the vector's, with the results jinaga.js returned
//   intersect     a fact read vector's steps, answered as jinaga-server's feeds
//                 answer a subscription (`verifyDistributionOrIntersect`, then
//                 `feedPreVerified` on each branch's feeds): for each read the
//                 vector refuses, jinaga.js's intersectForSubscribe, then every
//                 feed of every branch read from the MemoryStore with the user
//                 as `distributionUser`; reports each refused read whose
//                 intersected feeds hold a fact that is not a given, the
//                 reader, or in a tuple the vector's `feeds` serve the reader.
//                 jinaga-server's router is not run
//   purge         a purge vector's specification (vectors/purge/), cut by
//                 jinaga.js's buildFeeds, which reads no purge condition, and
//                 its feeds read on the vector's graph by the port
//                 (grant.ts's deliverAll, the reference semantics, not
//                 jinaga.js's MemoryStore); reports each fact they deliver
//                 that the purge form does not permit (`permitted`), and each
//                 trigger the vector's feeds send that they do not
//   purge-guard   a purge vector's specification checked by jinaga.js's
//                 testSpecificationForCompliance (src/purge/purgeCompliance.ts,
//                 which FactManager runs before a read and jinaga-server's
//                 router before /read and /feeds) under the vector's purge
//                 conditions; reports each vector where jinaga.js admits a
//                 read the spec's guarded-read check refuses
//                 (`expected.guardedRead`), or refuses one it admits
//   purge-save    a purge vector's graph saved into a jinaga.js MemoryStore
//                 through PurgeManager.triggerPurge, as FactManager runs it
//                 after each save, one fact per save in three orders: the
//                 graph's, the triggers last, and the triggers (with their
//                 ancestors) first, so the rest arrive late. Reports each
//                 order after which the store holds a fact the purge of the
//                 vector's root removes (`expected.kept`), or lacks one it keeps.
//                 With PG set to a Postgres connection string, the store is
//                 jinaga-server's PostgresStore (schema from its setup.sql,
//                 recreated per order) and the PurgeManager its jinaga
//                 package's, as JinagaServer wires them
//
// Exits 1 if any specification reports a problem: for `wellformed` on a
// directory of ill-formed vectors, that is the expected result.
//
// JINAGA_JS and JINAGA_SERVER default to sibling checkouts of jinaga-spec.
// Run it from ports/typescript (for tsx), passing this script's path.
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const root = resolve(dirname(fileURLToPath(import.meta.url)), "../../../..");
const jsDir = resolve(process.env.JINAGA_JS ?? join(root, "../jinaga.js"));
const serverDir = resolve(process.env.JINAGA_SERVER ?? join(root, "../jinaga-server"));
const [check, target] = process.argv.slice(2);
if (!check || !target) {
  console.error("usage: probe.mts <wellformed|disconnected|feeds|sql|canonical|rule|read|intersect|feedhash|purge|purge-guard|purge-save> <dir|vector.json|spec.jinaga>");
  process.exit(2);
}

const js = await import(pathToFileURL(join(jsDir, "src/index.ts")).href);
const parse = (text: string) => {
  const p = new js.SpecificationParser(text);
  p.skipWhitespace();
  const spec = p.parseSpecification();
  p.expectEnd();
  return spec;
};

type Item = { name: string; spec: any; text?: string; feeds?: any[]; rules?: any[]; steps?: any[]; feed?: any; vector?: any };
function load(path: string): Item[] {
  if (statSync(path).isDirectory())
    return readdirSync(path).filter(f => f.endsWith(".json")).sort().flatMap(f => load(join(path, f)));
  const raw = readFileSync(path, "utf8");
  if (!path.endsWith(".json")) return [{ name: path, spec: parse(raw), text: raw }];
  const v = JSON.parse(raw);
  if (v.feed) return [{ name: path, spec: v.feed, feed: v }];
  return v.specification ? [{ name: path, spec: v.specification, feeds: v.expected?.feeds,
    rules: v.policy?.rules ?? v.rules, steps: v.steps, vector: v }] : [];
}

const describe = (s: any) => js.describeSpecification(s, 0).trim();
let problems = 0;
const report = (name: string, msg: string) => { problems++; console.log(`${name}: ${msg}`); };

let sqlFromFeed: any, maps: any, serverJinaga: any;
if (check === "sql") {
  if (!existsSync(join(serverDir, "src/postgres/specification-sql.ts")))
    throw new Error(`no jinaga-server checkout at ${serverDir}`);
  ({ sqlFromFeed } = await import(pathToFileURL(join(serverDir, "src/postgres/specification-sql.ts")).href));
  maps = await import(pathToFileURL(join(serverDir, "src/postgres/maps.ts")).href);
  serverJinaga = await import(pathToFileURL(join(serverDir, "node_modules/jinaga/dist/index.js")).href);
}

let computeFeedHash: any, computeStringHash: any;
if (check === "feedhash") {
  ({ computeFeedHash } = await import(pathToFileURL(join(jsDir, "src/specification/feed-cache.ts")).href));
  ({ computeStringHash } = await import(pathToFileURL(join(jsDir, "src/util/encoding.ts")).href));
}
// The spec's identity in jinaga.js's primitives: `urlSafe(computeStringHash(serialization))`
// (`feed-cache.ts`'s `urlSafe`), not `computeObjectHash` of the key, whose canonical JSON writes
// a top-level array as an object.
const urlSafe = (h: string) => h.replace(/\+/g, "-").replace(/\//g, "_").replace(/=/g, "");
const checkIdentity = (name: string, serialization: string | null, identity: string | null) => {
  if (serialization === null) return;
  const theirs = urlSafe(computeStringHash(serialization));
  if (theirs !== identity) report(name, `urlSafe(computeStringHash(serialization)) is ${theirs}, the vector's identity ${identity}`);
};
// jinaga.js's identity of a feed vector's feed: `computeFeedHash`, or the error it throws.
const feedHash = (spec: any, start: any) => {
  try { return computeFeedHash(spec, start); }
  catch (e: any) { return `throws "${e.message}"`; }
};

let deliverAll: any;
if (check === "purge") ({ deliverAll } = await import(pathToFileURL(join(root, "ports/typescript/grant.ts")).href));

let testSpecificationForCompliance: any;
if (check === "purge-guard") ({ testSpecificationForCompliance } = await import(pathToFileURL(join(jsDir, "src/purge/purgeCompliance.ts")).href));

let PurgeManager: any, newStore: () => Promise<any> = async () => new js.MemoryStore();
if (check === "purge-save" && process.env.PG) {
  const { createRequire } = await import("node:module");
  const req = createRequire(join(serverDir, "package.json"));
  ({ PurgeManager } = req("jinaga/dist/managers/PurgeManager.js"));
  const { Pool } = req("pg");
  const { PostgresStore } = await import(pathToFileURL(join(serverDir, "src/postgres/postgres-store.ts")).href);
  // setup.sql names schema public, so each schedule drops and recreates it.
  // That destroys whatever the database holds: run it only against a
  // throwaway database, and say so with PG_RESET_PUBLIC=1.
  if (process.env.PG_RESET_PUBLIC !== "1") {
    console.error("purge-save with PG drops and recreates schema public in that database; point PG at a throwaway database and set PG_RESET_PUBLIC=1");
    process.exit(2);
  }
  const pool = new Pool({ connectionString: process.env.PG });
  const setup = readFileSync(join(serverDir, "setup.sql"), "utf8");
  newStore = async () => {
    await pool.query("DROP SCHEMA IF EXISTS public CASCADE; CREATE SCHEMA public;");
    await pool.query(setup);
    return new PostgresStore(pool, "public");
  };
  process.on("beforeExit", () => pool.end());
}
else if (check === "purge-save") ({ PurgeManager } = await import(pathToFileURL(join(jsDir, "src/managers/PurgeManager.ts")).href));

let port: any, portFeeds: any;
if (check === "canonical") {
  port = await import(pathToFileURL(join(root, "ports/typescript/canonical.ts")).href);
  ({ specificationFeeds: portFeeds } = await import(pathToFileURL(join(root, "ports/typescript/content-proof.ts")).href));
}
// jinaga.js's `skeletonsEqual` (src/distribution/distribution-engine.ts), which
// it does not export: facts, edges and the top-level not-exists conditions'
// edges, each equal as sets (`compareSets`: the same length, and every item of
// the first equal to some item of the second).
const sameSet = <T>(a: T[], b: T[], eq: (x: T, y: T) => boolean) => a.length === b.length && a.every(x => b.some(y => eq(x, y)));
const sameJson = (x: any, y: any) => JSON.stringify(x) === JSON.stringify(y);
const factEq = (x: any, y: any) => x.factIndex === y.factIndex && x.factType === y.factType;
const skeletonsEqual = (r: any, t: any) => sameSet(r.facts, t.facts, factEq) && sameSet(r.edges, t.edges, sameJson) &&
  sameSet(r.notExistsConditions, t.notExistsConditions, (c: any, d: any) => sameSet(c.edges, d.edges, sameJson));

// A fact of a vector, as jinaga.js stores it: its id as its hash.
const ref = (type: string, id: number) => ({ type, hash: String(id) });
function envelope(f: any, types: Map<number, string>) {
  const predecessors: any = {};
  for (const p of f.predecessors) {
    const r = ref(types.get(p.id) ?? "", p.id);
    predecessors[p.role] = predecessors[p.role] === undefined ? r : [predecessors[p.role], r].flat();
  }
  return { fact: { type: f.type, hash: String(f.id), predecessors, fields: {} }, signatures: [] };
}

// A fact read vector's saves replayed into a jinaga.js MemoryStore under its
// rules, and `onRead` called at each read with the step's index.
async function replay(rules: any[] | undefined, steps: any[] | undefined,
    onRead: (step: any, i: number, store: any, engine: any, types: Map<number, string>) => Promise<void>) {
  const store = new js.MemoryStore();
  const distribution = (rules ?? []).reduce((d: any, r: any) => js.DistributionRules.combine(d, r.share, r.user),
    js.DistributionRules.empty);
  const engine = new js.DistributionEngine(distribution, store);
  const types = new Map<number, string>();
  for (const [i, step] of (steps ?? []).entries()) {
    if (step.save) {
      for (const f of step.save) types.set(f.id, f.type);
      await store.save(step.save.map((f: any) => envelope(f, types)));
    }
    // A `load` step (`Replicator.load`, jinaga-spec#118) asks nothing of the engine.
    else if (step.read) await onRead(step, i, store, engine, types);
  }
}
const userOf = (step: any) => step.read.user === null ? null : ref("Jinaga.User", step.read.user);

const items = load(resolve(target));
for (const { name, spec, text, feeds, rules, steps, feed, vector } of items) {
  try {
    switch (check) {
      case "wellformed": {
        const errors = [...js.validateSpecification(spec), ...js.wellFormedErrors(spec)];
        if (errors.length) report(name, `rejected ${JSON.stringify(errors)}`);
        else console.log(`${name}: validateSpecification and wellFormedErrors accept it`);
        if (text) console.log(`${name}: parser accepts it`);
        break;
      }
      case "disconnected": {
        const r = js.detectDisconnectedSpecification(spec);
        if (r) report(name, `disconnected ${JSON.stringify(r)}`);
        break;
      }
      case "feeds": {
        const fs = js.buildFeeds(spec);
        console.log(`${name}: ${fs.length} feeds`);
        for (const f of fs) console.log(describe(f) + "\n");
        break;
      }
      case "sql": {
        const types = serverJinaga.getAllFactTypes(spec).reduce(
          (m: any, t: string, i: number) => maps.addFactType(m, t, i + 1), maps.emptyFactTypeMap());
        const roles = serverJinaga.getAllRoles(spec).reduce((m: any, role: any, i: number) => {
          const id = maps.getFactTypeId(types, role.successorType);
          return id ? maps.addRole(m, id, role.name, i + 100) : m;
        }, maps.emptyRoleMap());
        const fs = process.env.FEEDS === "jinaga" || !feeds
          ? js.buildFeeds(spec)
          : feeds.map((f: any) => f.specification);
        for (const f of fs) {
          const start = f.given.map((g: any) => js.dehydrateReference({ type: g.label.type, key: "value" }));
          try {
            const q = sqlFromFeed(f, start, "public", "", 100, types, roles);
            if (process.env.SHOW) console.log(`${name}:\n${describe(f)}\n${q?.sql ?? JSON.stringify(q)}\n`);
          }
          catch (e: any) { report(name, `sqlFromFeed throws "${e.message}" on\n${describe(f)}`); }
        }
        break;
      }
      case "canonical": {
        let n = 0;
        for (const f of portFeeds(spec)) for (const [i, r] of (rules ?? []).entries()) for (const g of portFeeds(r.share)) {
          n++;
          const theirs = skeletonsEqual(js.skeletonOfSpecification(g), js.skeletonOfSpecification(f));
          const ours = port.equivalent(f, g);
          if (process.env.SHOW) console.log(`${name}: rule ${i}: skeletons ${theirs ? "equal" : "differ"}, forms ${ours ? "equivalent" : "differ"}\n${describe(f)}\n${describe(g)}\n`);
          if (theirs !== ours) report(name, `rule ${i}: jinaga.js's skeletons ${theirs ? "equal" : "differ"}, the forms ${ours ? "are equivalent" : "differ"}, on\n${describe(f)}\nand the rule feed\n${describe(g)}`);
        }
        console.log(`${name}: ${n} pairs of feeds compared`);
        break;
      }
      case "feedhash": {
        // jinaga.js's `computeFeedHash` on a feed identity vector
        // (vectors/feed-identity/): whether a pair is one identity, against `same`.
        if (!feed) break;
        checkIdentity(name, feed.serialization, feed.identity);
        if (feed.otherFeed !== undefined) checkIdentity(`${name} (other)`, feed.otherSerialization, feed.otherIdentity);
        const mine = feedHash(spec, feed.start);
        if (feed.otherFeed === undefined) { console.log(`${name}: ${mine}; the spec: ${feed.identity ?? "no identity"}`); break; }
        const theirs = feedHash(feed.otherFeed, feed.otherStart);
        console.log(`${name}: ${mine} / ${theirs}`);
        if ((mine === theirs) !== feed.same)
          report(name, `jinaga.js gives ${mine === theirs ? "one identity" : "two identities"}, the spec ${feed.same ? "one" : "two"}`);
        break;
      }
      case "rule": {
        for (const [i, r] of (rules ?? []).entries()) {
          try {
            js.DistributionRules.combine(js.DistributionRules.empty, r.share, r.user);
            console.log(`${name}: rule ${i}: registered`);
          } catch (e: any) {
            report(name, `rule ${i}: refused: ${e.message}`);
          }
        }
        break;
      }
      case "read": {
        await replay(rules, steps, async (step, i, store, engine) => {
          const namedStart: any = {};
          spec.given.forEach((g: any, j: number) => { namedStart[g.label.name] = ref(g.label.type, step.read.givens[j]); });
          const decided = await engine.canDistributeToAll(js.buildFeeds(spec), namedStart, userOf(step));
          const status = decided.type === "success" ? 200 : 403;
          const facts = status === 200
            ? JSON.stringify(await store.read(spec.given.map((g: any) => namedStart[g.label.name]), spec), (k, x) =>
                k === "hash" ? Number(x) : x)
            : "";
          if (status !== step.expected.status)
            report(name, `step ${i}: jinaga-server answers ${status} ${facts}, the spec ${step.expected.status}`);
        });
        break;
      }
      case "intersect": {
        await replay(rules, steps, async (step, i, store, engine, types) => {
          if (step.expected.status === 200) return;
          const start = spec.given.map((g: any, j: number) => ref(g.label.type, step.read.givens[j]));
          const user = userOf(step);
          const { branches, intersected } = await engine.intersectForSubscribe(start, spec, user);
          if (!intersected) return;
          const served = new Set<string>();
          for (const b of branches) for (const feed of js.buildFeeds(b.specification)) {
            if (process.env.SHOW) console.log(describe(feed));
            // A feed keeps only the givens it uses, as jinaga-server's `feedPreVerified` passes them.
            const named = new Map(b.specification.given.map((g: any, j: number) => [g.label.name, b.start[j]]));
            for (const r of await store.read(feed.given.map((g: any) => named.get(g.label.name)), feed))
              for (const t of Object.values(r.tuple) as any[]) served.add(`${t.type} ${t.hash}`);
          }
          for (const s of start) served.delete(`${s.type} ${s.hash}`);
          if (user) served.delete(`${user.type} ${user.hash}`);
          // What the spec's own feed endpoint serves the reader for this read (the vector's `feeds`).
          for (const f of step.feeds ?? []) for (const t of f.expected.tuples ?? []) for (const id of t)
            served.delete(`${types.get(id)} ${id}`);
          if (served.size > 0)
            report(name, `step ${i}: the spec refuses the read, and jinaga.js's intersected feeds hold ${[...served].sort().join(", ")}, which the spec's feeds do not serve the reader`);
        });
        break;
      }
      case "purge": {
        if (!vector?.purgeConditions) break;
        const env = new Map<string, number>(Object.entries(vector.givens) as [string, number][]);
        const theirs = new Set<number>(deliverAll(js.buildFeeds(spec), vector.graph, env));
        const ours = new Set<number>(vector.expected.delivered);
        console.log(`${name}: jinaga.js's feeds deliver ${JSON.stringify([...theirs].sort((a, b) => a - b))}, the vector's ${JSON.stringify([...ours])}`);
        const leaked = [...theirs].filter(x => !vector.expected.permitted.includes(x));
        if (leaked.length) report(name, `jinaga.js's feeds deliver ${JSON.stringify(leaked)}, which the purge form does not permit`);
        const held = vector.expected.triggers.filter((x: number) => ours.has(x) && !theirs.has(x));
        if (held.length) report(name, `jinaga.js's feeds withhold the triggers ${JSON.stringify(held)}, which the vector's feeds send`);
        break;
      }
      case "purge-guard": {
        if (!vector?.purgeConditions) break;
        const failures: string[] = testSpecificationForCompliance(spec, vector.purgeConditions.map((pc: any) => pc.specification));
        const guarded: boolean = vector.expected.guardedRead;
        console.log(`${name}: jinaga.js ${failures.length ? "refuses" : "admits"} the read, the spec's isGuardedRead is ${guarded}`);
        if (guarded && failures.length) report(name, `jinaga.js refuses a guarded read: ${failures.join(" ").replace(/\s+/g, " ")}`);
        if (!guarded && !failures.length) report(name, `jinaga.js admits a read the spec does not guard (${vector.givenUp})`);
        break;
      }
      case "purge-save": {
        if (!vector?.purgeConditions) break;
        const graph: any[] = vector.graph;
        const types = new Map<number, string>(graph.map((f: any) => [f.id, f.type]));
        const preds = new Map<number, number[]>(graph.map((f: any) => [f.id, f.predecessors.map((p: any) => p.id)]));
        const ancestors = (ids: number[]) => {
          const seen = new Set<number>();
          const walk = (id: number) => { if (!seen.has(id)) { seen.add(id); (preds.get(id) ?? []).forEach(walk); } };
          ids.forEach(walk);
          return seen;
        };
        const triggers: number[] = vector.expected.triggers;
        const early = ancestors(triggers);
        const orders: [string, any[]][] = [
          ["in order", graph],
          ["triggers last", [...graph.filter(f => !triggers.includes(f.id)), ...graph.filter(f => triggers.includes(f.id))]],
          ["triggers first", [...graph.filter(f => early.has(f.id)), ...graph.filter(f => !early.has(f.id))]]];
        const pcs = vector.purgeConditions.map((pc: any) => pc.specification);
        for (const [label, facts] of orders) {
          const store = await newStore();
          const purge = new PurgeManager(store, pcs);
          for (const f of facts) {
            const added = await store.save([envelope(f, types)]);
            await purge.triggerPurge(added);
          }
          const held = new Set<number>((await store.whichExist(graph.map((f: any) => ref(f.type, f.id))))
            .map((r: any) => Number(r.hash)));
          const extra = [...held].filter(x => !vector.expected.kept.includes(x));
          const missing = vector.expected.kept.filter((x: number) => !held.has(x));
          console.log(`${name}, ${label}: ${process.env.PG ? "jinaga-server's PostgresStore" : "jinaga.js's MemoryStore"} holds ${JSON.stringify([...held].sort((a, b) => a - b))}, the purge keeps ${JSON.stringify(vector.expected.kept)}`);
          if (extra.length) report(name, `${label}: the store holds ${JSON.stringify(extra)}, which the purge of ${vector.root} removes`);
          if (missing.length) report(name, `${label}: the store lacks ${JSON.stringify(missing)}, which the purge of ${vector.root} keeps`);
        }
        break;
      }
      default:
        throw new Error(`unknown check ${check}`);
    }
  } catch (e: any) {
    report(name, `throws "${e.message}"`);
  }
}
console.log(`${items.length} specification(s), ${problems} problem(s)`);
if (problems > 0) process.exitCode = 1;
