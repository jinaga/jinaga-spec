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
//                 buildFeeds; default: the vector's expected.feeds, else buildFeeds)
//   skeleton      jinaga.js skeletonOfSpecification against the port's skeletonOf
//                 (ports/typescript/skeleton.ts), on each feed of the port's feeds
//                 (content-proof.ts) of the specification and of a content vector's
//                 rules' share specifications; SHOW=1 prints each feed and its skeleton.
//                 A feed whose skeletons differ only by the spec's identity edges
//                 (`e = d` on a known unknown, which jinaga.js drops:
//                 jinaga/jinaga.js#478, a deliberate divergence) is reported as
//                 that divergence, not as a problem
//   read          a fact read vector's steps (vectors/fact-read/), answered as
//                 jinaga-server's POST /read answers them (jinaga/jinaga-server#321):
//                 jinaga.js's DistributionEngine.canDistributeToAll on buildFeeds,
//                 run on a MemoryStore holding the vector's facts, then every
//                 projected result; reports each read whose status differs from
//                 the vector's, with the results jinaga.js returned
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
  console.error("usage: probe.mts <wellformed|disconnected|feeds|sql|skeleton|read> <dir|vector.json|spec.jinaga>");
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

type Item = { name: string; spec: any; text?: string; feeds?: any[]; rules?: any[]; steps?: any[] };
function load(path: string): Item[] {
  if (statSync(path).isDirectory())
    return readdirSync(path).filter(f => f.endsWith(".json")).sort().flatMap(f => load(join(path, f)));
  const raw = readFileSync(path, "utf8");
  if (!path.endsWith(".json")) return [{ name: path, spec: parse(raw), text: raw }];
  const v = JSON.parse(raw);
  return v.specification ? [{ name: path, spec: v.specification, feeds: v.expected?.feeds,
    rules: v.policy?.rules ?? v.rules, steps: v.steps }] : [];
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

let port: any, portFeeds: any, withoutIdentities: any;
if (check === "skeleton") {
  port = await import(pathToFileURL(join(root, "ports/typescript/skeleton.ts")).href);
  ({ withoutIdentities } = await import(pathToFileURL(join(root, "ports/typescript/jinaga-skeleton.ts")).href));
  ({ specificationFeeds: portFeeds } = await import(pathToFileURL(join(root, "ports/typescript/content-proof.ts")).href));
}
// jinaga.js's skeleton in the port's shape, outputs dropped (equality does not read them).
const notExistsOf = (c: any): any => ({ edges: c.edges.map(edgeOf), notExists: c.notExistsConditions.map(notExistsOf) });
const edgeOf = (e: any) => ({ index: e.edgeIndex, predecessor: e.predecessorFactIndex, successor: e.successorFactIndex, role: e.roleName });
const skeletonOf = (k: any) => ({ facts: k.facts.map((f: any) => ({ index: f.factIndex, type: f.factType })),
  inputs: k.inputs.map((i: any) => ({ factIndex: i.factIndex, inputIndex: i.inputIndex })),
  edges: k.edges.map(edgeOf), notExists: k.notExistsConditions.map(notExistsOf) });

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

const items = load(resolve(target));
for (const { name, spec, text, feeds, rules, steps } of items) {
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
          try { sqlFromFeed(f, start, "public", "", 100, types, roles); }
          catch (e: any) { report(name, `sqlFromFeed throws "${e.message}" on\n${describe(f)}`); }
        }
        break;
      }
      case "skeleton": {
        const specs = [["specification", spec], ...(rules ?? []).map((r: any, i: number) => [`rule ${i} share`, r.share])];
        let n = 0;
        for (const [what, s] of specs) for (const f of portFeeds(s)) {
          n++;
          const theirs = JSON.stringify(skeletonOf(js.skeletonOfSpecification(f)));
          const ours = JSON.stringify(port.skeletonOf(f));
          if (process.env.SHOW) console.log(`${what}:\n${describe(f)}\n${theirs}`);
          if (theirs === ours) continue;
          if (theirs === JSON.stringify(withoutIdentities(port.skeletonOf(f))))
            console.log(`${name}: ${what}: differs only by identity edges (jinaga/jinaga.js#478) on\n${describe(f)}`);
          else report(name, `${what}: skeletons differ on\n${describe(f)}\njinaga.js ${theirs}\nport      ${ours}`);
        }
        console.log(`${name}: ${n} feed skeletons compared`);
        break;
      }
      case "read": {
        const store = new js.MemoryStore();
        const distribution = (rules ?? []).reduce((d: any, r: any) => js.DistributionRules.combine(d, r.share, r.user),
          js.DistributionRules.empty);
        const engine = new js.DistributionEngine(distribution, store);
        const types = new Map<number, string>();
        let i = 0;
        for (const step of steps ?? []) {
          i++;
          if (step.save) {
            for (const f of step.save) types.set(f.id, f.type);
            await store.save(step.save.map((f: any) => envelope(f, types)));
            continue;
          }
          const namedStart: any = {};
          spec.given.forEach((g: any, j: number) => { namedStart[g.label.name] = ref(g.label.type, step.read.givens[j]); });
          const user = step.read.user === null ? null : ref("Jinaga.User", step.read.user);
          const decided = await engine.canDistributeToAll(js.buildFeeds(spec), namedStart, user);
          const status = decided.type === "success" ? 200 : 403;
          const facts = status === 200
            ? JSON.stringify(await store.read(spec.given.map((g: any) => namedStart[g.label.name]), spec), (k, x) =>
                k === "hash" ? Number(x) : x)
            : "";
          if (status !== step.expected.status)
            report(name, `step ${i - 1}: jinaga-server answers ${status} ${facts}, the spec ${step.expected.status}`);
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
