// Runs the membership vectors (vectors/membership/) against membership.ts
// (jinaga-spec#116).
//
//   npm run --silent membership
//   npx tsx run-membership-vectors.ts DIR    # check-feeds membership-timing's instances
//
// Each vector is a rule's share specification and a requested feed. The
// port's dispatch (`correspondencesOf`: the search for a rule in the
// fragment, the definition otherwise) must find exactly `correspondences`:
// the maps of the feed's givens to the rule's normal form's under which some
// feed of a connected writing of the rule is one with the requested feed; and
// the port's normal form must be `normalForm`.
//
// The dispatch also runs with each fragment mutant below, which trusts the
// search on rules outside `isSearchFragment`, and each mutant must fail some
// vector: the vectors' `catches` in Lean (MembershipCases.lean), here.
//
// An instance `check-feeds membership-timing dump DIR` writes carries
// `expected` instead: whether the rule shares the feed. Its rule's normal form
// is asked for within `normalizeFuel` (`normalizeWithin`), as a loader would,
// and timed; the fragment search (`flatCorresponds`) runs on the share
// specification as written, as Lean's timing does. The time each step takes is printed.
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { usedGiven } from "./canonical.ts";
import { normalizeFuel } from "./content-store.ts";
import { correspondencesOf, declaredMatches, flatCorresponds, hasChildren, hasRoles, injections, normalFormOf } from "./membership.ts";
import type { Condition, Specification } from "./well-formed.ts";
import { normalizeWithin } from "./writings.ts";

/** The value as JSON would carry it. */
const asJson = (value: unknown) => JSON.parse(JSON.stringify(value));

const here = dirname(fileURLToPath(import.meta.url));
const vectorsDir = process.argv[2] ? resolve(process.argv[2]) : resolve(here, "../../vectors/membership");
const vectors = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()
    .map(file => JSON.parse(readFileSync(join(vectorsDir, file), "utf8")));

/** A fragment wider than `isSearchFragment`. */
interface FragmentMutant { positive?: boolean; equalities?: boolean; children?: boolean; repeats?: boolean }

/** `isSearchFragment`, with `mu`'s change. */
const isSearchFragmentWith = (mu: FragmentMutant) => (n: Specification): boolean => {
    const roles = (c: Condition) => c.type === "path" && (mu.equalities || hasRoles(c));
    const isFlat = (owner: string, c: Condition) => c.type === "path" ? roles(c) :
        (!c.exists || !!mu.positive) && c.matches.length === 1 &&
            c.matches[0].conditions.every(d => roles(d) && d.type === "path" && d.labelRight === owner);
    const declared = declaredMatches(n.matches);
    return n.matches.every(m => m.conditions.every(c => isFlat(m.unknown.name, c))) &&
        (!!mu.children || !hasChildren(n.projection)) && (!!mu.repeats || new Set(declared).size === declared.length) &&
        !declared.some(x => n.given.some(g => g.label.name === x));
};

const fragmentMutants: [string, FragmentMutant][] = [
    ["positive conditions in the fragment", { positive: true }],
    ["equalities in the fragment", { equalities: true }],
    ["child specifications in the fragment", { children: true }],
    ["repeated labels in the fragment", { repeats: true }],
];

/** `correspondencesOf`, dispatching by `mu`'s fragment. */
const correspondencesWith = (mu: FragmentMutant, rule: any, f: Specification) => {
    const n = normalFormOf(rule);
    return isSearchFragmentWith(mu)(n)
        ? injections(usedGiven(f), n.given.map(g => g.label)).filter(gamma => flatCorresponds(n, f, gamma))
        : correspondencesOf(rule, f);
};

const problems: string[] = [];
const caught = new Map<string, string[]>(fragmentMutants.map(([label]) => [label, []]));
for (const v of vectors) {
    const t0 = performance.now();
    if (v.expected !== undefined) {
        const normal = normalizeWithin(normalizeFuel, v.share);
        const t1 = performance.now();
        const shares = injections(usedGiven(v.feed), v.share.given.map((g: any) => g.label))
            .some(gamma => flatCorresponds(v.share, v.feed, gamma));
        const t2 = performance.now();
        if (shares !== v.expected) problems.push(`${v.name}: shares ${shares}, expected ${v.expected}`);
        console.log(`  ${v.name}: ${normal ? "normal form" : "refused by the cost check after"} ${(t1 - t0).toFixed(0)} ms, search on the share specification ${(t2 - t1).toFixed(0)} ms`);
        continue;
    }
    const rule = { share: v.share, user: null } as any;
    if (!isDeepStrictEqual(asJson(normalFormOf(rule)), v.normalForm)) problems.push(`${v.name}: another normal form`);
    const t1 = performance.now();
    const found = correspondencesOf(rule, v.feed);
    const t2 = performance.now();
    if (!isDeepStrictEqual(found, v.correspondences))
        problems.push(`${v.name}: found ${JSON.stringify(found)}, expected ${JSON.stringify(v.correspondences)}`);
    console.log(`  ${v.name}: normal form ${(t1 - t0).toFixed(0)} ms, search ${(t2 - t1).toFixed(0)} ms`);
    // A Hamiltonian instance is in the fragment, so no mutant changes its dispatch.
    if (v.expectedBy !== "definition") continue;
    if (!isDeepStrictEqual(correspondencesWith({}, rule, v.feed), v.correspondences))
        problems.push(`${v.name}: the fragment mutant family with nothing changed differs`);
    for (const [label, mu] of fragmentMutants)
        if (!isDeepStrictEqual(correspondencesWith(mu, rule, v.feed), v.correspondences)) caught.get(label)!.push(v.name);
}
for (const p of problems) console.log(`FAIL ${p}`);
console.log(`${vectors.length - new Set(problems.map(p => p.split(":")[0])).size} of ${vectors.length} membership vectors pass`);
let missed = 0;
if (process.argv[2] === undefined) {
    for (const [label, by] of caught) {
        if (by.length === 0) { missed++; console.log(`FAIL no membership vector catches the fragment mutant "${label}"`); }
        else console.log(`  fragment mutant "${label}": caught by ${by.join(", ")}`);
    }
    console.log(`${fragmentMutants.length - missed} of ${fragmentMutants.length} membership fragment mutants caught`);
}
process.exit(problems.length === 0 && missed === 0 ? 0 : 1);
