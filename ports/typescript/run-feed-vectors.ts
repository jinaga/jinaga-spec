// Runs the feed vectors (vectors/feeds/) against jinaga.js.
//
//   JINAGA_JS=/path/to/jinaga.js npm run --silent feeds
//   JINAGA_JS=/path/to/jinaga.js PORT=./feed-builder.ts npm run --silent feeds
//
// For each vector:
//
// 1. The vector's feeds, read by jinaga.js's own MemoryStore (`feed`, as the
//    replicator serves `GET /feeds/{hash}`), deliver the vector's facts. This
//    shows that jinaga.js reads feeds as the reference semantics does. It must
//    pass.
// 2. The implementation under test, `buildFeeds` from jinaga.js's
//    src/specification/feed-builder.ts, or from PORT:
//    a. its feeds equal the vector's, structurally and in order, and
//    b. a replica holding what its feeds deliver, with their predecessors,
//       reads the vector's results, its child specifications' included at
//       every depth (`feeds_cover`), and
//    c. they deliver no fact the vector's feeds do not: a new client is not
//       sent what the specification defers (`feeds_defer`).
//    With PORT all must pass, and a port that exports `walk` and `counter`
//    must build as many partial feeds as `built`, walking the specification
//    renamed apart. Against jinaga.js, 2b must pass except on the
//    vectors named in `jinagaMisses`, and 2a and 2c are reported.
// 3. Cut at what each condition depends on (jinaga-spec#156): with PORT, its
//    `dependentFeedsOf` makes the vector's `dependentFeeds`, and, for a vector
//    with another order (`reordered`), the two orders' feeds have the same keys
//    (`reorderedSameKeys`) cut that way and as written
//    (`reorderedSameKeysAsWritten`). Against jinaga.js, whose `buildFeeds` cuts
//    as written, the two orders' keys must agree with
//    `reorderedSameKeysAsWritten`, and differ from `reorderedSameKeys` only on
//    the vectors named in `jinagaCutsAsWritten`.
//    With PORT, its `placedFeedsOf` also makes the vector's `placedFeeds`
//    (option B: placed, then cut so), and, for a vector with its conditions
//    written on other matches (`moved`), the two writings' feeds have the same
//    keys placed (`movedSameKeys`) and unplaced (`movedSameKeysUnplaced`).
//    With PORT, its `ownFeedsOf` makes the vector's `ownFeeds`: cut at what
//    each condition's own paths need (jinaga-spec#165 T16, a candidate).
// 4. Withholding (jinaga-spec#165 T18): with PORT only, what the read's
//    placed form reaches is the vector's `reached`, each cut's feeds withhold
//    and send as `withholds` and `withholdSends` say, and each cut of the
//    placed form passes `withholdChecks` as the vector says. Against
//    jinaga.js nothing about withholding is checked or reported: run
//    scripts/measure-tiers/order.mts with WITHHOLD=1 for that.
import { deepStrictEqual } from "node:assert";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { isHostedDeep, withDistinctLabels } from "./distinct-labels.ts";
import { feedKey, feedKeyPairs, isApart, readKey } from "./established.ts";
import { isReorderOf } from "./writings.ts";
import { deliver as deliverFeed, reached, withholdChecks, withholdForm, withholdsOn } from "./withhold.ts";
import { canonFeedsOf, isWritingOf } from "./canon-order.ts";
import { grantFeedsOf, isGrantsBefore, isGrantsOutside, permitted, withholdPChecks, withholdsPOn } from "./grant.ts";

const here = dirname(fileURLToPath(import.meta.url));
const jinagaJs = resolve(process.env.JINAGA_JS ?? join(here, "../../../jinaga.js"));
const vectorsDir = join(resolve(process.env.VECTORS ?? join(here, "../../vectors")), "feeds");
const load = (path: string) => import(pathToFileURL(join(jinagaJs, path)).href);

const { MemoryStore } = await load("src/memory/memory-store.ts");
const { Trace } = await load("src/util/trace.ts");
Trace.off();
const strict = process.env.PORT !== undefined;
const implementation = strict
    ? await import(pathToFileURL(resolve(process.env.PORT!)).href)
    : await load("src/specification/feed-builder.ts");

/**
 * The vectors jinaga.js's `buildFeeds` is expected to miss a result on. None:
 * misses of the feeds themselves were fixed by jinaga/jinaga.js#429 and #432
 * (docs/findings.md), and the refusal of `random-2`, whose given `p2` no match
 * uses, by jinaga/jinaga.js#442 and #443.
 */
const jinagaMisses = new Set<string>();

/**
 * The vectors whose two orders jinaga.js's `buildFeeds` gives feeds of
 * different keys, where cut at what each condition depends on they have the
 * same (jinaga-spec#156; recorded in docs/findings.md, not filed): jinaga.js
 * cuts an excluding feed at the whole feed so far, as written
 * (src/specification/feeds.ts, `addExclusion` and `addConditions`).
 */
const jinagaCutsAsWritten = new Set<string>(["archived-or-deleted", "deleted-and-archived-documents", "deleted-or-archived", "restoration-cut-from-its-condition", "tagged-documents", "tagged-documents-tag-first", "tagged-documents-typed"]);

/** Whether two lists of feeds have the same keys (`Specification.feedKey`). */
const sameKeys = (a: any[], b: any[]) => sameSet(a.map(f => feedKeyPairs(feedKey(f))), b.map(f => feedKeyPairs(feedKey(f))));

const normalize = (value: unknown) => JSON.parse(JSON.stringify(value ?? null));
const key = (row: unknown) => JSON.stringify(row);
const sameSet = (a: unknown[], b: unknown[]) => {
    const as = new Set(a.map(key)), bs = new Set(b.map(key));
    return as.size === bs.size && [...as].every(x => bs.has(x));
};

const idOf = (reference: any): number => Number(reference.hash.slice(1));

/** A store holding the given facts of the vector's graph. Fact ids become hashes. */
async function storeOf(v: any, ids: Set<number>) {
    const typeOf = new Map<number, string>(v.graph.map((f: any) => [f.id, f.type]));
    const ref = (id: number) => ({ type: typeOf.get(id), hash: `h${id}` });
    const store = new MemoryStore();
    await store.save(v.graph.filter((f: any) => ids.has(f.id)).map((f: any) => {
        const predecessors: any = {};
        for (const p of f.predecessors) (predecessors[p.role] ??= []).push(ref(p.id));
        return { fact: { type: f.type, hash: `h${f.id}`, predecessors, fields: {} }, signatures: [] };
    }));
    return { store, ref };
}

/** The facts `ids` name, and all their predecessors. */
function closure(v: any, ids: number[]): Set<number> {
    const byId = new Map<number, any>(v.graph.map((f: any) => [f.id, f]));
    const out = new Set<number>();
    const visit = (id: number) => {
        if (out.has(id)) return;
        out.add(id);
        for (const p of byId.get(id)?.predecessors ?? []) visit(p.id);
    };
    ids.forEach(visit);
    return out;
}

/** Every fact the feeds deliver on the vector's graph, read as the replicator reads them. */
async function deliver(v: any, feeds: any[]): Promise<number[]> {
    const { store, ref } = await storeOf(v, new Set(v.graph.map((f: any) => f.id)));
    const ids: number[] = [];
    for (const feed of feeds) {
        const start = feed.given.map((g: any) => ref(v.givens[g.label.name]));
        const { tuples } = await store.feed(structuredClone(feed), start, "");
        for (const t of tuples) ids.push(...t.facts.map(idOf));
    }
    return [...new Set(ids)].sort((a, b) => a - b);
}

/**
 * A result with its child specifications' results, as a key that does not
 * depend on their order or on repeats, at any depth: results are compared as
 * sets (`Projection.Reads`).
 */
function nestedKey(r: { row: unknown[]; children: any[][] }): string {
    return JSON.stringify([r.row, r.children.map(rs => [...new Set(rs.map(nestedKey))].sort())]);
}

/** A result jinaga.js's runner projects, in the vector's form: its row, and each child specification's results. */
function nested(projection: any, r: any): { row: unknown[]; children: any[][] } {
    const components: any[] = projection.type === "composite" ? projection.components : [projection];
    return {
        row: components.filter(c => c.type !== "specification").map(c => r.tuple[c.label] ? idOf(r.tuple[c.label]) : null),
        children: components.filter(c => c.type === "specification").map(c => r.result[c.name].map((x: any) => nested(c.projection, x)))
    };
}

/** What a replica holding these facts, their predecessors and the givens reads. */
async function readReplica(v: any, ids: number[]): Promise<{ rows: unknown[]; nested: string[] }> {
    const givenIds = Object.values(v.givens) as number[];
    const { store, ref } = await storeOf(v, closure(v, [...ids, ...givenIds]));
    const start = v.specification.given.map((g: any) => ref(v.givens[g.label.name]));
    const results = await store.read(start, structuredClone(v.specification));
    return {
        rows: results.map((r: any) => v.rowLabels.map((l: string) => r.tuple[l] ? idOf(r.tuple[l]) : null)),
        nested: results.map((r: any) => nestedKey(nested(v.specification.projection, r)))
    };
}

/** The replica reads the vector's results, and its child specifications' results at every depth. */
const readsExpected = (v: any, read: { rows: unknown[]; nested: string[] }) =>
    sameSet(read.rows, v.expected.results) &&
    (v.expected.nestedResults === undefined || sameSet(read.nested, v.expected.nestedResults.map(nestedKey)));

let failures = 0;
let structural = 0, covered = 0, bounded = 0, total = 0;
const report: string[] = [];
for (const file of readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()) {
    const v = JSON.parse(readFileSync(join(vectorsDir, file), "utf8"));
    total++;
    const expectedFeeds = v.expected.feeds.map((f: any) => f.specification);
    const givenIds = new Set(Object.values(v.givens) as number[]);

    // 1. jinaga.js reads the vector's feeds as the reference semantics does.
    const delivered = (await deliver(v, expectedFeeds)).filter(id => !givenIds.has(id) || v.expected.delivered.includes(id));
    if (!sameSet(delivered, v.expected.delivered)) {
        failures++;
        console.log(`FAIL ${v.name}: jinaga.js's MemoryStore delivers ${JSON.stringify(delivered)} from the vector's feeds, expected ${JSON.stringify(v.expected.delivered)}`);
    }

    // 2. The implementation under test.
    // A buildFeeds that refuses the vector builds no feeds, which cover nothing.
    let feeds: any[] = [];
    let refused: string | undefined;
    try { feeds = normalize(implementation.buildFeeds(structuredClone(v.specification))); }
    catch (e: any) { refused = e.message; }
    let same = true;
    try { deepStrictEqual(feeds, normalize(expectedFeeds)); } catch { same = false; }
    // The port's walk builds as many partial feeds as the vector says
    // (`built`): a walk that builds every one and then filters does not.
    if (strict) {
        implementation.counter.built = 0;
        for (const _ of implementation.walk("written", withDistinctLabels(structuredClone(v.specification)))) { /* count */ }
        if (implementation.counter.built !== v.expected.built) {
            failures++;
            console.log(`FAIL ${v.name}: the walk builds ${implementation.counter.built} partial feeds, expected ${v.expected.built}`);
        }
    }
    if (same) structural++;
    // 3. Cut at what each condition depends on.
    if (strict) {
        // The hypothesis of `dependentFeeds_defer_hosted`, checked as the port
        // checks it, on the read and on the read renamed apart, which is what
        // `dependentFeeds_defer_hosted_renamed` assumes. That renaming keeps
        // hosting is not proved, so each vector checks it.
        if (isHostedDeep(v.specification) !== v.expected.hosted) {
            failures++;
            console.log(`FAIL ${v.name}: isHostedDeep is not ${v.expected.hosted}`);
        }
        if (isHostedDeep(withDistinctLabels(structuredClone(v.specification))) !== v.expected.hosted) {
            failures++;
            console.log(`FAIL ${v.name}: renaming apart changes isHostedDeep`);
        }
        const dependent = (s: any) => normalize(implementation.dependentFeedsOf(withDistinctLabels(structuredClone(s))));
        try { deepStrictEqual(dependent(v.specification), normalize(v.expected.dependentFeeds.map((f: any) => f.specification))); }
        catch { failures++; console.log(`FAIL ${v.name}: dependent feeds differ from the vector's`); }
        const own = (s: any) => normalize(implementation.ownFeedsOf(withDistinctLabels(structuredClone(s))));
        try { deepStrictEqual(own(v.specification), normalize(v.expected.ownFeeds.map((f: any) => f.specification))); }
        catch { failures++; console.log(`FAIL ${v.name}: own-paths feeds differ from the vector's`); }
        if (v.expected.reordered !== undefined) {
            const written = (s: any) => normalize(implementation.buildFeeds(structuredClone(s)));
            if (sameKeys(dependent(v.specification), dependent(v.expected.reordered)) !== v.expected.reorderedSameKeys ||
                sameKeys(written(v.specification), written(v.expected.reordered)) !== v.expected.reorderedSameKeysAsWritten) {
                failures++; console.log(`FAIL ${v.name}: the other order's feed keys do not agree as the vector says`);
            }
        }
        // Other orders of a read apart (`dependentReadKeys_reorders`): each
        // apart and a reordering as the vector says, and with the
        // read's dependent feed keys exactly when the vector says so.
        const readKeysOf = (s: any) => implementation.dependentFeedsOf(structuredClone(s)).map(readKey);
        const writtenReadKeysOf = (s: any) => implementation.writtenFeedsOf(structuredClone(s)).map(readKey);
        for (const w of v.expected.reorderings ?? []) {
            const t = w.specification;
            if (isApart(t) !== w.apart || isReorderOf(v.specification, t) !== w.reorderOf ||
                sameSet(readKeysOf(v.specification), readKeysOf(t)) !== w.sameReadKeys ||
                sameSet(writtenReadKeysOf(v.specification), writtenReadKeysOf(t)) !== w.sameReadKeysAsWritten) {
                failures++; console.log(`FAIL ${v.name}: the order ${w.text} does not agree with the vector`);
            }
        }
        // Withholding (jinaga-spec#165 T18, ./withhold.ts): what the read's
        // placed form reaches; whether each cut of the read renamed apart, and
        // production's (the dependent cut of the placed form), deliver the same
        // facts from the part of the graph that keeps only that, and what each
        // sends; and whether each cut of the placed form passes the
        // sufficient check. Only with PORT: jinaga.js is not gated on
        // withholding.
        {
            const s = withDistinctLabels(structuredClone(v.specification));
            const t = withholdForm(structuredClone(v.specification));
            const env = new Map<string, number>(Object.entries(v.givens).map(([n, id]) => [n, id as number]));
            const r = reached(t, v.graph, env);
            if (!sameSet([...r], v.expected.reached)) {
                failures++; console.log(`FAIL ${v.name}: the read reaches ${JSON.stringify([...r].sort((a, b) => a - b))}, expected ${JSON.stringify(v.expected.reached)}`);
            }
            const cuts: [string, (s: any) => any[]][] = [["feeds", (s: any) => implementation.buildFeeds(s)],
                ["dependentFeeds", (s: any) => implementation.dependentFeedsOf(s)], ["ownFeeds", (s: any) => implementation.ownFeedsOf(s)]];
            const sent: [string, any[]][] = [...cuts.map(([name, cut]) => [name, cut(structuredClone(s))] as [string, any[]]),
                ["feedFormFeeds", implementation.dependentFeedsOf(structuredClone(t))]];
            for (const [name, feeds] of sent) {
                if (withholdsOn(feeds, v.graph, env, (x: number) => r.has(x)) !== v.expected.withholds[name]) {
                    failures++; console.log(`FAIL ${v.name}: ${name} ${v.expected.withholds[name] ? "does not withhold" : "withholds"}, unlike the vector`);
                }
                const sends = [...new Set(feeds.flatMap((f: any) => [...deliverFeed(f, v.graph, env)]))];
                if (!sameSet(sends, v.expected.withholdSends[name])) {
                    failures++; console.log(`FAIL ${v.name}: ${name} sends ${JSON.stringify(sends.sort((a, b) => a - b))}, expected ${JSON.stringify(v.expected.withholdSends[name])}`);
                }
            }
            // What the placed form permits, cut G, what it sends, and whether
            // production's feeds and cut G's withhold what is not permitted
            // (./grant.ts, `WithholdsP` at the vector's graph).
            const p = permitted(t, v.graph, env);
            if (!sameSet([...p], v.expected.permitted)) {
                failures++; console.log(`FAIL ${v.name}: the read permits ${JSON.stringify([...p].sort((a, b) => a - b))}, expected ${JSON.stringify(v.expected.permitted)}`);
            }
            const G = grantFeedsOf(structuredClone(v.specification));
            try { deepStrictEqual(normalize(G), normalize(v.expected.grantFeeds.map((f: any) => f.specification))); }
            catch { failures++; console.log(`FAIL ${v.name}: cut G's feeds differ from the vector's`); }
            if (isGrantsBefore(t) !== v.expected.grantsBefore) {
                failures++; console.log(`FAIL ${v.name}: the read ${v.expected.grantsBefore ? "fails" : "passes"} isGrantsBefore, unlike the vector`);
            }
            if (isGrantsOutside(t) !== v.expected.grantsOutside) {
                failures++; console.log(`FAIL ${v.name}: the read ${v.expected.grantsOutside ? "fails" : "passes"} isGrantsOutside, unlike the vector`);
            }
            const gSends = [...new Set(G.flatMap((f: any) => [...deliverFeed(f, v.graph, env)]))];
            if (!sameSet(gSends, v.expected.grantSends)) {
                failures++; console.log(`FAIL ${v.name}: cut G sends ${JSON.stringify(gSends.sort((a, b) => a - b))}, expected ${JSON.stringify(v.expected.grantSends)}`);
            }
            for (const [name, feeds] of [["feedFormFeeds", implementation.dependentFeedsOf(structuredClone(t))], ["grantFeeds", G]] as [string, any[]][]) {
                if (withholdsPOn(t, feeds, v.graph, env, () => false) !== v.expected.withholdsP[name]) {
                    failures++; console.log(`FAIL ${v.name}: ${name} ${v.expected.withholdsP[name] ? "does not withhold" : "withholds"} what is not permitted, unlike the vector`);
                }
            }
            if (withholdPChecks(t, G) !== v.expected.withholdPChecks) {
                failures++; console.log(`FAIL ${v.name}: cut G ${v.expected.withholdPChecks ? "fails" : "passes"} withholdPChecks, unlike the vector`);
            }
            // The sufficient check of `withholds_of_checks`, of each cut of the placed form.
            for (const [name, cut] of cuts) {
                if (withholdChecks(t, cut(structuredClone(t))) !== v.expected.withholdChecks[name]) {
                    failures++; console.log(`FAIL ${v.name}: ${name} ${v.expected.withholdChecks[name] ? "fails" : "passes"} withholdChecks, unlike the vector`);
                }
            }
        }
        // Placed, then cut at what each condition depends on (option B).
        const placed = (s: any) => normalize(implementation.placedFeedsOf(withDistinctLabels(structuredClone(s))));
        try { deepStrictEqual(placed(v.specification), normalize(v.expected.placedFeeds.map((f: any) => f.specification))); }
        catch { failures++; console.log(`FAIL ${v.name}: placed feeds differ from the vector's`); }
        if (v.expected.moved !== undefined &&
            (sameKeys(placed(v.specification), placed(v.expected.moved)) !== v.expected.movedSameKeys ||
             sameKeys(dependent(v.specification), dependent(v.expected.moved)) !== v.expected.movedSameKeysUnplaced ||
             isReorderOf(v.specification, v.expected.moved) !== v.expected.movedIsReorder)) {
            failures++; console.log(`FAIL ${v.name}: the moved writing's feed keys do not agree as the vector says`);
        }
        // In canonical order, then cut as written (./canon-order.ts).
        const canon = (s: any) => normalize(canonFeedsOf(structuredClone(s)));
        try { deepStrictEqual(canon(v.specification), normalize(v.expected.canonFeeds.map((f: any) => f.specification))); }
        catch { failures++; console.log(`FAIL ${v.name}: feeds in canonical order differ from the vector's`); }
        for (const [other, same] of [[v.expected.reordered, v.expected.reorderedSameKeysCanon], [v.expected.moved, v.expected.movedSameKeysCanon], [v.expected.rewritten, v.expected.rewrittenSameKeysCanon]])
            if (other !== undefined && sameKeys(canon(v.specification), canon(other)) !== same) {
                failures++; console.log(`FAIL ${v.name}: another writing's feed keys in canonical order do not agree as the vector says`);
            }
        for (const [other, writing] of [[v.expected.reordered, v.expected.reorderedIsWriting], [v.expected.moved, v.expected.movedIsWriting], [v.expected.rewritten, v.expected.rewrittenIsWriting]])
            if (other !== undefined && isWritingOf(v.specification, other) !== writing) {
                failures++; console.log(`FAIL ${v.name}: whether the other is a writing (isWritingOf) differs from the vector's`);
            }
    } else if (!strict && v.expected.reordered !== undefined) {
        const keysAgree = sameKeys(feeds, normalize(implementation.buildFeeds(structuredClone(v.expected.reordered))));
        if (keysAgree !== v.expected.reorderedSameKeysAsWritten) {
            failures++; report.push(`FAIL ${v.name}: jinaga.js's two orders ${keysAgree ? "agree" : "differ"} in feed keys, which the spec's cut as written does not`);
        } else if (keysAgree !== v.expected.reorderedSameKeys) {
            if (!jinagaCutsAsWritten.has(v.name)) failures++;
            report.push(`${jinagaCutsAsWritten.has(v.name) ? "expected" : "FAIL"} ${v.name}: jinaga.js cuts as written, so its two orders differ in feed keys (jinaga-spec#156)`);
        } else if (jinagaCutsAsWritten.has(v.name)) {
            report.push(`${v.name}: jinaga.js's two orders now agree in feed keys; remove it from jinagaCutsAsWritten`);
        }
    }
    // Deferral: a new client is sent nothing the vector's feeds do not send.
    const sent = await deliver(v, feeds).catch(() => [] as number[]);
    const extra = sent.filter(id => !givenIds.has(id) && !v.expected.delivered.includes(id));
    if (extra.length === 0) bounded++;
    else if (strict) { failures++; console.log(`FAIL ${v.name}: sends ${JSON.stringify(extra)}, which the vector's feeds withhold`); }
    // A feed the store cannot read covers nothing.
    const results = refused !== undefined ? `buildFeeds threw: ${refused}`
        : await deliver(v, feeds).then(ids => readReplica(v, ids), (e: Error) => `an error: ${e.message}`);
    const covers = typeof results !== "string" && readsExpected(v, results);
    if (covers) covered++;
    if (strict) {
        if (!same) { failures++; console.log(`FAIL ${v.name}: feeds differ from the vector's`); }
        if (!covers) { failures++; console.log(`FAIL ${v.name}: a replica reads ${JSON.stringify(results)}, expected ${JSON.stringify(v.expected.nestedResults ?? v.expected.results)}`); }
    } else if (!covers) {
        if (!jinagaMisses.has(v.name)) failures++;
        report.push(`${jinagaMisses.has(v.name) ? "expected" : "FAIL"} ${v.name}: a replica of jinaga.js's feeds reads ${JSON.stringify(results)}, expected ${JSON.stringify(v.expected.nestedResults ?? v.expected.results)}`);
    } else if (jinagaMisses.has(v.name)) {
        report.push(`${v.name}: jinaga.js's feeds now cover it; remove it from jinagaMisses`);
    }
}
for (const line of report) console.log(line);
console.log(`${total} feed vectors: ${structural} with the vector's feeds, ${covered} covered, ${bounded} sending no more than the vector's (${strict ? process.env.PORT : "jinaga.js"})`);
process.exit(failures === 0 ? 0 : 1);
