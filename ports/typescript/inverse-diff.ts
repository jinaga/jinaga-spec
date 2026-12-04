// Compares jinaga.js's invertSpecification with the Lean port (JinagaSpec/Inverse.lean).
//
//   lake exe check-inverse dump inverse-dump.json [seed]
//   JINAGA_JS=/path/to/jinaga.js npx tsx inverse-diff.ts inverse-dump.json
//
// Each specification's inverses are printed in the same text form on both sides
// and compared as sets, since jinaga.js deduplicates and the port does not.
//
// jinaga.js's `invertSpecification` first refuses a specification its
// `detectDisconnectedSpecification` refuses (jinaga/jinaga.js#442), which is
// `isConnectedDeep` (`Connected.lean`); `Inverse.lean` checks only
// `isConnected`, since every endpoint refuses a disconnected specification
// before it inverts one (jinaga/jinaga-spec#74). So a specification
// `isConnectedDeep` (./well-formed.ts) refuses must be refused by jinaga.js as
// disconnected, whatever the port's inversion does with it, and every other
// specification must get the same inverses or the same refusal.
//
// Two differences are counted, not failed, each until its jinaga.js issue
// closes (jinaga/jinaga-spec#95):
//
// * jinaga/jinaga.js#450: the port inverts a specification with a given no
//   match uses (jinaga/jinaga-spec#60); jinaga.js turns every given into a
//   match, and `shakeTree` throws for it.
// * jinaga/jinaga.js#463: `detectDisconnectedSpecification` reads jinaga.js's
//   own feeds (`feedsOf`), which walk a match's conditions in written order,
//   where `buildFeeds` (`Feeds.lean`) joins a match's positive conditions
//   before its negative ones. So the two refuse different specifications
//   (`docs/findings.md`, "jinaga.js refuses by its own feeds"). Where the two
//   checks disagree the inverses are not compared.
import { readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { isConnectedDeep, usedGivens } from "./well-formed.ts";

const here = dirname(fileURLToPath(import.meta.url));
const jinagaJs = resolve(process.env.JINAGA_JS ?? join(here, "../../../jinaga.js"));
const { invertSpecification } = await import(pathToFileURL(join(jinagaJs, "src/specification/inverse.ts")).href);
const { detectDisconnectedSpecification } = await import(pathToFileURL(join(jinagaJs, "src/specification/UnionFind.ts")).href);
const { Trace } = await import(pathToFileURL(join(jinagaJs, "src/util/trace.ts")).href);
Trace.off();

const indent = (depth: number) => "    ".repeat(depth);
const roles = (rs: any[]) => rs.map(r => `->${r.name}: ${r.predecessorType}`).join("");

function describeMatch(depth: number, m: any): string {
    return `${indent(depth)}${m.unknown.name}: ${m.unknown.type} [\n` +
        m.conditions.map((c: any) => describeCondition(m.unknown.name, depth + 1, c)).join("") +
        `${indent(depth)}]\n`;
}

function describeCondition(unknown: string, depth: number, c: any): string {
    if (c.type === "path") {
        return `${indent(depth)}${unknown}${roles(c.rolesLeft)} = ${c.labelRight}${roles(c.rolesRight)}\n`;
    }
    return `${indent(depth)}${c.exists ? "" : "!"}E {\n` +
        c.matches.map((m: any) => describeMatch(depth + 1, m)).join("") +
        `${indent(depth)}}\n`;
}

function describeInverse(inverse: any): string {
    const given = inverse.inverseSpecification.given[0];
    return `${inverse.operation}\n` +
        describeMatch(0, { unknown: given.label, conditions: given.conditions }) +
        inverse.inverseSpecification.matches.map((m: any) => describeMatch(1, m)).join("");
}

const entries = JSON.parse(readFileSync(process.argv[2], "utf8"));
const message = (error: string) => error.split(" with types")[0].split(" detected")[0];
let agree = 0, refused = 0, unusedGiven = 0, feedOrder = 0;
const disagreements: string[] = [];
for (const { specification, inverses } of entries) {
    let ts: string[] | { error: string };
    try {
        ts = invertSpecification(specification).map(describeInverse);
    } catch (e: any) {
        ts = { error: e.message };
    }
    const lean = inverses;
    let jinagaConnected = true;
    try { detectDisconnectedSpecification(specification); } catch { jinagaConnected = false; }
    if (isConnectedDeep(specification) !== jinagaConnected) {
        feedOrder++;
    } else if (!jinagaConnected) {
        // Refused before inversion. `detectDisconnectedSpecification` threw, so `ts` is its error.
        refused++;
    } else if (Array.isArray(lean) && Array.isArray(ts)
        ? new Set(lean).size === new Set(ts).size && lean.every((d: string) => ts.includes(d))
        : !Array.isArray(lean) && !Array.isArray(ts) && message(lean.error) === message(ts.error)) {
        agree++;
    } else if (Array.isArray(lean) && !Array.isArray(ts) && ts.error.includes("are not connected to the rest of the graph") &&
        usedGivens(specification.given, specification.matches).length < specification.given.length) {
        unusedGiven++;
    } else {
        disagreements.push(JSON.stringify({ specification, lean, ts }, null, 2));
    }
}
console.log(`${agree} of ${entries.length} specifications: the port's inverses equal jinaga.js's; ` +
    `${refused} more are disconnected (isConnectedDeep), and jinaga.js refuses them before inverting; ` +
    `jinaga.js refuses ${unusedGiven} more for an unused given (jinaga/jinaga.js#450), ` +
    `and its connectivity check disagrees with isConnectedDeep on ${feedOrder} (jinaga/jinaga.js#463)`);
if (disagreements.length > 0) {
    console.log(`FAIL: ${disagreements.length} disagree. First:\n${disagreements[0]}`);
    process.exit(1);
}
