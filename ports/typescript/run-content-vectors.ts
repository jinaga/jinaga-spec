// Runs the content vectors (vectors/content/) against a content store.
//
//   npm run --silent content
//   PORT=./my-content-store.ts npm run --silent content
//
// The store under test is content-store.ts, or the module PORT names, which
// must export a `ContentStore` class of the same shape; and the cached store,
// content-cache.ts or the module CACHE_PORT names, which must export a
// `CachedContentStore`. A cache never changes an answer (`cached_read`), so
// both must give every vector's expected responses. Each vector's policy is
// data (vectors/README.md): the harness below turns it into a `Policy`, whose
// distribution rules are the vector's `rules`, each a share specification and
// a user query (null: shared with everyone). The store checks each proof
// itself, with `bound`, and decides by the rules' own specifications
// (`admits`, ./content-store.ts).
//
// Every write's and read's response must equal `expected`, every hold's,
// tick's and save's answers to held reads must equal `answers` (none, if
// absent), and the objects stored at the end must equal `expected.objects`.
// The cached store also holds (RR-6); the uncached one skips the cases with
// `hold` or `tick` steps. A vector with `factReads` is also read with the fact
// reader (./fact-read.ts) on the store its steps end with, under its rules and
// under the same rules written another way (`rewritten`): each read's answer
// must equal `expected`, and each reader's Relevant(u, G) (`relevant` of the
// store) must equal `relevant`, under both (jinaga-spec#104). Each rule's
// `placeable` must equal the port's `isPlaceable` (`Rule.isPlaceable`):
// whether its share specification, placed onto its givens, is well formed and
// rooted at every depth, which `admits_local` (T6) asks of every rule; and its `refusal` the port's
// `checkRule` (`Rule.check`), the loader's check, null for a rule it accepts,
// and `checkPolicy` must name the first rule refused (jinaga-spec#101);
// and `normalForm` the port's
// `normalize` of its share specification (`Specification.normalize`), unknowns
// named canonically.
import { deepStrictEqual } from "node:assert";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import type { Fact, FactId, Policy, Proof } from "./content-store.ts";
import { checkPolicy, checkRule, isClosed, isIdsUnique, isPlaceable, newIn } from "./content-store.ts";
import { FactReader } from "./fact-read.ts";
import { normalize } from "./writings.ts";

/** A value as JSON writes it: no undefined fields. */
const asJson = (value: unknown) => JSON.parse(JSON.stringify(value));

const here = dirname(fileURLToPath(import.meta.url));
const vectorsDir = join(resolve(process.env.VECTORS ?? join(here, "../../vectors")), "content");
const { ContentStore } = await import(pathToFileURL(resolve(process.env.PORT ?? join(here, "content-store.ts"))).href);
const { CachedContentStore } = await import(pathToFileURL(resolve(process.env.CACHE_PORT ?? join(here, "content-cache.ts"))).href);

/** The vector's policy. */
function policyOf(v: any): Policy {
    const content = new Map<FactId, { hash: string; maxLength: number }>(
        v.policy.content.map((c: any) => [c.fact, { hash: c.hash, maxLength: c.maxLength }]));
    return {
        hash: bytes => "#" + bytes,
        contentHash: fact => content.get(fact.id)?.hash,
        fits: (fact, bytes) => [...bytes].length <= (content.get(fact.id)?.maxLength ?? -1),
        mayCreate: (user, _, fact) => v.policy.writers.some((w: any) => w.user === user && w.fact === fact.id),
        rules: v.policy.rules.map((r: any) => ({ share: r.share, user: r.user }))
    };
}

const vectors = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()
    .map(file => JSON.parse(readFileSync(join(vectorsDir, file), "utf8")));

const holds = (v: any) => v.steps.some((step: any) => step.hold || step.tick);

function run(Store: any, label: string): number {
    let passed = 0, failures = 0, skipped = 0;
    for (const v of vectors) {
        const store = new Store(policyOf(v));
        // A store that does not hold (`hold`, RR-6) skips the cases with holds.
        if (holds(v) && typeof store.hold !== "function") { skipped++; continue; }
        const problems: string[] = [];
        v.policy.rules.forEach((r: any, i: number) => {
            if (isPlaceable(r) !== r.placeable) problems.push(`rule ${i}: isPlaceable is ${!r.placeable}`);
            if (checkRule(r) !== r.refusal) problems.push(`rule ${i}: checkRule is ${checkRule(r)}, expected ${r.refusal}`);
            try { deepStrictEqual(asJson(normalize(r.share)), r.normalForm); } catch { problems.push(`rule ${i}: another normal form`); }
        });
        const first = v.policy.rules.findIndex((r: any) => r.refusal !== null);
        if ((checkPolicy(v.policy.rules)?.rule ?? -1) !== first)
            problems.push(`checkPolicy names rule ${checkPolicy(v.policy.rules)?.rule}, expected ${first}`);
        const expectAnswers = (i: number, actual: any, expected: any) => {
            try { deepStrictEqual(actual ?? [], expected ?? []); }
            catch { problems.push(`step ${i}: answers ${JSON.stringify(actual)}, expected ${JSON.stringify(expected ?? [])}`); }
        };
        v.steps.forEach((step: any, i: number) => {
            let actual;
            if (step.save) {
                const fresh = newIn(store.store, step.save);
                try { deepStrictEqual(fresh.map(b => b.id), step.new); }
                catch { problems.push(`step ${i}: newIn is ${JSON.stringify(fresh.map(b => b.id))}, expected ${JSON.stringify(step.new)}`); }
                if (isClosed(store.store, fresh) !== step.closed) problems.push(`step ${i}: isClosed is ${!step.closed}`);
                if (isIdsUnique(store.store, fresh) !== step.idsUnique) problems.push(`step ${i}: isIdsUnique is ${!step.idsUnique}`);
                // A save adds exactly its new facts, or nothing (`Replicator.run_save`).
                const before = store.store.map((b: Fact) => b.id);
                const answers = store.save(step.save as Fact[]);
                try { deepStrictEqual(store.store.map((b: Fact) => b.id), step.closed && step.idsUnique ? [...before, ...step.new] : before); }
                catch { problems.push(`step ${i}: the save stored ${JSON.stringify(store.store.map((b: Fact) => b.id).slice(before.length))}`); }
                if (typeof store.hold === "function") expectAnswers(i, answers, step.answers);
                return;
            }
            if (step.tick) { expectAnswers(i, store.tick(), step.answers); return; }
            if (step.hold) {
                const proof: Proof = { specification: v.specification, givens: step.hold.givens };
                expectAnswers(i, store.hold(i, step.hold.user, step.hold.key, proof, step.hold.ticks), step.answers);
                return;
            }
            if (step.write) actual = store.write(step.write.user, step.write.key, step.write.bytes);
            else {
                const proof: Proof = { specification: v.specification, givens: step.read.givens };
                actual = store.read(step.read.user, step.read.key, proof);
            }
            try { deepStrictEqual(actual, step.expected); }
            catch { problems.push(`step ${i}: ${JSON.stringify(actual)}, expected ${JSON.stringify(step.expected)}`); }
        });
        for (const rules of v.factReads ? [v.policy.rules, v.rewritten] : []) {
            const reader = new FactReader(policyOf({ ...v, policy: { ...v.policy, rules } }));
            for (const step of v.steps) if (step.save) reader.save(step.save);
            for (const { read, expected } of v.factReads) {
                const actual = reader.readFacts(read.user, { specification: v.specification, givens: read.givens });
                try { deepStrictEqual(actual, expected); }
                catch { problems.push(`fact read ${JSON.stringify(read)}: ${JSON.stringify(actual)}, expected ${JSON.stringify(expected)}`); }
            }
            for (const { user, facts } of v.relevant) {
                try { deepStrictEqual(reader.relevant(user), facts); }
                catch { problems.push(`relevant to ${user}: ${JSON.stringify(reader.relevant(user))}, expected ${JSON.stringify(facts)}`); }
            }
        }
        const objects = [...store.objects].map(([key, bytes]) => ({ key, bytes }));
        try { deepStrictEqual(objects, v.expected.objects); }
        catch { problems.push(`objects ${JSON.stringify(objects)}, expected ${JSON.stringify(v.expected.objects)}`); }
        if (problems.length === 0) passed++;
        else { failures++; console.log(`FAIL ${label} ${v.name}: ${problems.join("; ")}`); }
    }
    console.log(`${passed} of ${passed + failures} content vectors pass, ${label}` +
        (skipped > 0 ? ` (${skipped} with holds skipped: it does not hold)` : ""));
    return failures;
}

/*
 * Port-only cases: conditions on a given. Lean's `Specification` has no
 * conditions on its givens, so the oracle cannot generate a vector with them;
 * jinaga.js's specification type has them, and evaluates them. The store must
 * not ignore them: a reader's proof with them is refused with 400 (RR-1,
 * `bound`), and a user query with them is not bound, so authorizes nothing.
 * Each case runs `upload-then-read` to its end, where its own proof is
 * served, with the group then archived, which the conditions exclude.
 */
const archived = (given: string, type: string) => ({ type: "existential", exists: false, matches: [{
    unknown: { name: "a", type: "Archived" },
    conditions: [{ type: "path", rolesLeft: [{ name: "subject", predecessorType: type }], labelRight: given, rolesRight: [] }] }] });
const withArchived = (s: any) => ({ ...s, given: s.given.map((g: any) =>
    ({ ...g, conditions: [archived(g.label.name, g.label.type)] })) });

function runGivenConditions(Store: any, label: string): number {
    const v = vectors.find(v => v.name === "upload-then-read");
    const last = v.steps[v.steps.length - 1].read;
    if (v.steps[v.steps.length - 1].expected.code !== "ok") throw new Error("upload-then-read no longer ends served");
    const rules = v.policy.rules;
    const cases: { name: string; rules: any; specification: any; expected: any }[] = [
        { name: "reader's proof has conditions on a given", rules,
          specification: withArchived(v.specification), expected: { status: 400, code: "bad_request" } },
        { name: "user query has conditions on a given", rules: rules.map((r: any) => ({ ...r, user: withArchived(r.user) })),
          specification: v.specification, expected: { status: 403, code: "forbidden" } }
    ];
    let failures = 0;
    for (const c of cases) {
        const store = new Store(policyOf({ ...v, policy: { ...v.policy, rules: c.rules } }));
        for (const step of v.steps) {
            if (step.save) store.save(step.save);
            else if (step.write) store.write(step.write.user, step.write.key, step.write.bytes);
        }
        store.save([{ id: 50, type: "Archived", predecessors: [{ role: "subject", id: last.givens[0] }] }]);
        const actual = store.read(last.user, last.key, { specification: c.specification, givens: last.givens });
        try { deepStrictEqual(actual, c.expected); }
        catch { failures++; console.log(`FAIL ${label} given conditions, ${c.name}: ${JSON.stringify(actual)}, expected ${JSON.stringify(c.expected)}`); }
    }
    console.log(`${cases.length - failures} of ${cases.length} port-only given-condition cases pass, ${label}`);
    return failures;
}

const failures = run(ContentStore, "uncached") + run(CachedContentStore, "cached") +
    runGivenConditions(ContentStore, "uncached") + runGivenConditions(CachedContentStore, "cached");
process.exit(failures === 0 ? 0 : 1);
