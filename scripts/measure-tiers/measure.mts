// Measures the tiers of jinaga-spec#165 on a corpus (run.sh drives it). Usage:
//   tsx measure.mts <port-dir> <corpus.jsonl> <out.json> [budget-ms]
// Each corpus line: { id, corpus, source, spec }.
//
// For each specification, after `reduceGivenConditions`: whether the port's
// `buildFeeds` accepts it, whether its feeds are product-free and bridged and
// cut as written agree with the canonical order (by `readKey`, in a worker
// with a time budget), the refusals of the chain rule (`chain`, the first
// tier, ../../ports/typescript/chain.ts) and of the polar chain rule
// (`polarChain`, the second), the refusals of the third tier (`gate`,
// gate.ts; with conditions on a given, the feed facts again on the
// specification through its gate, `gated`), the refusals of the context-chain
// rule on the specification renamed apart (`contextChain`, the fourth tier,
// context-chain.ts) and, where it accepts, whether the renamed specification's
// path conditions sorted (`sortPaths`) and cut as written give the canonical
// feeds (`ctxSorted`) and their keys (`ctxKeys`), the refusals of the fifth
// tier (`several`, `contextChainErrorsBy(true, ·)`) and, where it accepts,
// whether every feed of the renamed specification cut as written is joined
// (`t5Linked`) and whether its keys are the canonical ones as a set
// (`t5Keys`), the refusals of the sixth tier (`forks`, `forkErrors`) and,
// where it accepts, whether every feed cut as written is joined (`t6Linked`),
// whether its keys are the canonical ones as a set (`t6Keys`), and the excess
// of the written cut over the cut at what each condition depends on
// (`t6Excess`, cost.mts), and where each refusal is (`forkKinds`) and whether
// a refused one's written feeds and levels are all joined (`t6RefusedJoined`),
// and, for the stages after them, the reasons the phase-0 classifier
// (`walkReasons`) refuses it under each relaxation (`tiers`). The classifier
// reads the specification renamed apart.
import { appendFileSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const [portDir, corpusPath, outPath] = process.argv.slice(2);
const imp = (f: string) => import(pathToFileURL(join(portDir, f)).href);
const { buildFeeds } = await imp("feed-builder.ts");
const { isWellFormed, isProductFree, isBridged, isConnectedDeep } = await imp("well-formed.ts");
const { canonFeedsOf } = await imp("canon-order.ts");
const { readKey } = await imp("established.ts");
const { reduceGivenConditions } = await imp("inverse-candidates.ts");
const { withDistinctLabels } = await imp("distinct-labels.ts");
const { conditionedChainErrors, conditionedPolarChainErrors } = await imp("chain.ts");
const { gateChainErrors, gateGivenConditions } = await imp("gate.ts");
const { contextChainErrors, contextChainErrorsBy, forkErrors, sortPaths } = await imp("context-chain.ts");
const { dependentFeedsOf } = await imp("feed-builder.ts");
const { excessOf } = await import("./cost.mts");
const { level } = await imp("feed-builder.ts");
const { isLinked } = await imp("well-formed.ts");
const { writtenFeedsOf } = await imp("feed-builder.ts");
const { isDeepStrictEqual } = await import("node:util");

type Opts = { pos: boolean; gate: boolean; extra: boolean; neg: boolean; fork: boolean; many: boolean; child: "A" | "B" };
const none: Opts = { pos: false, gate: false, extra: false, neg: false, fork: false, many: false, child: "A" };

type Ctx = {
    kind: "top" | "child" | "exist";
    givens: string[];
    enclosing: string[];     // unknowns of enclosing levels (A)
    anchor: string[];        // what a first match may join under B (or top: givens; exist: host)
    context: string[];       // labels a match may name besides its level under "extra"
    host?: string;
    gate?: { label: string; given: string }; // set at top level when the specification was reduced
};

const isPath = (c: any) => c.type === "path";
function freeIn(inner: string[], matches: any[]): string[] {
    const out: string[] = [];
    let scope = [...inner];
    for (const m of matches) {
        scope = [...scope, m.unknown.name];
        for (const c of m.conditions) {
            if (isPath(c)) { if (!scope.includes(c.labelRight)) out.push(c.labelRight); }
            else out.push(...freeIn(scope, c.matches));
        }
    }
    return out;
}

function checkLevel(ms: any[], ctx: Ctx, o: Opts, reasons: string[], projection?: any) {
    const names: string[] = [];
    ms.forEach((m: any, i: number) => {
        const paths = m.conditions.filter(isPath);
        const exs = m.conditions.filter((c: any) => !isPath(c));
        let allowed: string[];
        if (i === 0) {
            if (ctx.kind === "top") allowed = ctx.givens;
            else if (ctx.kind === "exist") allowed = [ctx.host!];
            else allowed = o.child === "A" ? (ctx.enclosing.length ? ctx.enclosing : ctx.givens) : ctx.anchor;
        } else allowed = o.fork ? [...names] : [names[i - 1]];
        // Gate: the top-level match after the gate may join the gate's given (alias
        // of the gate). The issue's stage 3 exempts only that match, so nested
        // levels, which also see the gate among their enclosing unknowns, do not.
        if (o.gate && ctx.gate && ctx.kind === "top" && i === 1 && names[0] === ctx.gate.label)
            allowed = [...allowed, ctx.gate.given];
        const main = paths.findIndex((p: any) => allowed.includes(p.labelRight));
        const tag = `${ctx.kind}${i === 0 ? "-first" : ""}`;
        if (paths.length === 0) reasons.push(`C1:no-path(${tag})`);
        else if (main < 0) {
            const r = paths[0].labelRight;
            const kind = names.includes(r) ? "earlier-match" : ctx.givens.includes(r) ? "given"
                : ctx.gate && r === ctx.gate.label ? "gate" : ctx.host === r ? "host" : "context";
            reasons.push(`C1:joins-${kind}-not-allowed(${tag})`);
        }
        paths.forEach((p: any, j: number) => {
            if (j === (main < 0 ? 0 : main)) return;
            const r = p.labelRight;
            const outside = ctx.givens.includes(r) || ctx.context.includes(r) || (ctx.gate && r === ctx.gate.given);
            if (outside) { if (!o.extra) reasons.push(`C1:extra-join-given-or-context(${tag})`); }
            else reasons.push(`C1:second-join-in-level/key-gate(${tag})`);
        });
        const pos = exs.filter((c: any) => c.exists).length, neg = exs.length - pos;
        const okCount = o.many || (o.pos && o.neg) ? true
            : o.pos ? neg <= 1 : o.neg ? pos <= 1 : pos + neg <= 1;
        if (!okCount) reasons.push(neg > 1 ? (pos ? "C3:several-neg+pos" : "C3:several-negative")
            : pos > 1 ? "C3:several-positive" : "C3:pos-and-neg");
        for (const c of exs) {
            const free = freeIn([m.unknown.name], c.matches);
            const isGate = ctx.gate && m.unknown.name === ctx.gate.label;
            for (const f of free) {
                if (f === m.unknown.name) continue;
                if (o.gate && isGate && f === ctx.gate!.given) continue;
                const outside = ctx.givens.includes(f) || ctx.context.includes(f);
                if (outside && o.extra) continue;
                reasons.push(outside ? `C2:names-given-or-context(${c.exists ? "pos" : "neg"})` : `C2:names-earlier-match(${c.exists ? "pos" : "neg"})`);
            }
            checkLevel(c.matches, { kind: "exist", givens: ctx.givens, enclosing: ctx.enclosing, anchor: [m.unknown.name],
                context: [...ctx.context, m.unknown.name], host: m.unknown.name, gate: ctx.gate }, o, reasons);
        }
        names.push(m.unknown.name);
    });
    if (projection && projection.type === "composite") {
        for (const comp of projection.components) {
            if (comp.type !== "specification") continue;
            const anchor = names.length ? [names[names.length - 1]] : ctx.anchor;
            const enclosing = [...ctx.enclosing, ...names];
            checkLevel(comp.matches, { kind: "child", givens: ctx.givens, enclosing, anchor,
                context: [...ctx.context, ...names], gate: ctx.gate }, o, reasons, comp.projection);
        }
    }
}

function walkReasons(s: any, gate: Ctx["gate"], o: Opts): string[] {
    const reasons: string[] = [];
    const givens = s.given.map((g: any) => g.label.name);
    checkLevel(s.matches, { kind: "top", givens, enclosing: [], anchor: givens, context: [], gate }, o, reasons, s.projection);
    return [...new Set(reasons)];
}

const tiers: Record<string, Partial<Opts>> = {
    strict: {},
    pos: { pos: true },
    gate: { gate: true },
    extra: { extra: true },
    neg: { neg: true },
    fork: { fork: true },
    many: { many: true },
    all: { pos: true, gate: true, extra: true, neg: true, fork: true, many: true },
};

const budget = Number(process.argv[5] ?? 30000);
import { Worker } from "node:worker_threads";
const here = new URL(".", import.meta.url).pathname;
let worker: Worker | undefined;
// Each request carries a sequence number, and only the response that echoes
// the current one is accepted: a worker terminated on a timeout can still
// deliver a late result, which must not be read as the next row's.
let seq = 0;
let pending: { seq: number; resolve: (v: any) => void } | undefined;
async function startWorker() {
    const w = new Worker(join(here, "feedwork.mts"), { workerData: { portDir } });
    worker = w;
    await new Promise<void>(res => {
        w.on("message", (m: any) => {
            if (m.ready) { res(); return; }
            if (worker === w && pending && m.i === pending.seq) pending.resolve(m.r);
        });
    });
}
async function feedFacts(reduced: any): Promise<any> {
    if (!worker) await startWorker();
    const mine = ++seq;
    return await new Promise(res => {
        const t = setTimeout(() => {
            pending = undefined; worker!.terminate(); worker = undefined;
            res({ timeout: true, productFree: null, bridged: null, agree: null });
        }, budget);
        pending = { seq: mine, resolve: (r) => { clearTimeout(t); pending = undefined; res(r); } };
        worker!.postMessage({ i: mine, reduced });
    });
}
const rows: any[] = [];
// Where a sixth-tier refusal is (`forkKinds`): the kind of level its match is
// in (top, child, condition), whether it is the level's first match, and, for
// a later match, whether any of its path conditions joins a match in scope:
// an earlier match of its level or, in a condition or a child, a match of its
// context (the host, the earlier matches of the host's level, the enclosing
// unknowns). Renamed apart, a label names one match within a descendant, but
// sibling child specifications may share one, and an error names only its
// label: a label at several places is classified at each, and reported as
// ambiguous if the places disagree.
function forkKind(spec: any, e: any): string {
    const where = new Map<string, { kind: string; index: number; inScope: string[] }[]>();
    const walk = (kind: string, ms: any[], context: string[]) => ms.forEach((m: any, i: number) => {
        const earlier = ms.slice(0, i).map((x: any) => x.unknown.name);
        where.set(m.unknown.name, [...(where.get(m.unknown.name) ?? []), { kind, index: i, inScope: [...context, ...earlier] }]);
        for (const c of m.conditions)
            if (c.type !== "path") walk("condition", c.matches, [...context, ...earlier, m.unknown.name]);
    });
    const walkProjection = (p: any, enc: string[]) => {
        if (p?.type !== "composite") return;
        for (const c of p.components) if (c.type === "specification") {
            walk("child", c.matches, enc);
            walkProjection(c.projection, [...enc, ...c.matches.map((m: any) => m.unknown.name)]);
        }
    };
    walk("top", spec.matches, []);
    walkProjection(spec.projection, spec.matches.map((m: any) => m.unknown.name));
    if (e.clause === "namesOnlyHost") return "condition names a label out of its scope";
    const ws = where.get(e.label);
    if (!ws) return e.clause;
    const kinds = new Set(ws.map(w =>
        e.names.length === 0 ? `${w.kind}: a match with no path condition`
        : w.index === 0 ? `${w.kind}: first match joins none of its targets`
        : e.names.some((n: string) => w.inScope.includes(n))
            ? `${w.kind}: later match joins a label out of scope`
            : `${w.kind}: later match joins no match in scope`));
    return kinds.size === 1 ? [...kinds][0] : "ambiguous: sibling children share the label";
}

for (const line of readFileSync(corpusPath, "utf8").split("\n")) {
    if (!line.trim()) continue;
    const { id, corpus, source, spec } = JSON.parse(line);
    const r: any = { id, corpus, source };
    const hadGivenConds = spec.given.some((g: any) => (g.conditions ?? []).length > 0);
    r.givenConditions = hadGivenConds;
    let reduced: any;
    try { reduced = reduceGivenConditions(structuredClone(spec)); } catch (e: any) { r.error = "reduce: " + e.message; rows.push(r); continue; }
    try { r.wellFormed = isWellFormed(reduced); } catch { r.wellFormed = false; }
    try { buildFeeds(structuredClone(reduced)); r.accepted = true; }
    catch (e: any) { r.accepted = false; r.refusal = String(e.message).slice(0, 80); }
    if (r.accepted) Object.assign(r, await feedFacts(reduced));
    r.chain = conditionedChainErrors(structuredClone(spec)).map((e: any) => e.clause);
    r.polarChain = conditionedPolarChainErrors(structuredClone(spec)).map((e: any) => e.clause);
    // The third tier: the chain rule through the gate (gate.ts). Where the
    // gate changes the specification, its feed facts are measured on it.
    r.gate = gateChainErrors(structuredClone(spec)).map((e: any) => e.clause);
    if (r.accepted && hadGivenConds) r.gated = await feedFacts(gateGivenConditions(structuredClone(spec)));
    const renamed = withDistinctLabels(structuredClone(reduced));
    r.contextChain = contextChainErrors(structuredClone(renamed)).map((e: any) => e.clause);
    if (r.accepted && r.contextChain.length === 0 && !r.timeout) {
        const canon = canonFeedsOf(structuredClone(reduced));
        const sorted = writtenFeedsOf(sortPaths(structuredClone(renamed)));
        r.ctxSorted = isDeepStrictEqual(sorted, canon);
        r.ctxKeys = isDeepStrictEqual(sorted.map((f: any) => readKey(f)), canon.map((f: any) => readKey(f)));
    }
    r.several = contextChainErrorsBy(true, structuredClone(renamed)).map((e: any) => e.clause);
    if (r.accepted && r.several.length === 0 && !r.timeout) {
        const written = buildFeeds(structuredClone(renamed));
        r.t5Linked = written.every((f: any) => isLinked(level(f.matches)));
        const keySet = (fs: any[]) => JSON.stringify([...new Set(fs.map((f: any) => JSON.stringify(readKey(f))))].sort());
        r.t5Keys = keySet(written) === keySet(canonFeedsOf(structuredClone(reduced)));
    }
    const forkErrs = forkErrors(structuredClone(renamed));
    r.forks = forkErrs.map((e: any) => e.clause);
    r.forkKinds = forkErrs.map((e: any) => forkKind(renamed, e));
    if (r.accepted && r.forks.length > 0 && !r.timeout)
        r.t6RefusedJoined = buildFeeds(structuredClone(renamed)).every((f: any) => isLinked(level(f.matches))) &&
            isProductFree(structuredClone(renamed));
    if (r.accepted && r.forks.length === 0 && !r.timeout) {
        const written = buildFeeds(structuredClone(renamed));
        r.t6Linked = written.every((f: any) => isLinked(level(f.matches)));
        const keySet = (fs: any[]) => JSON.stringify([...new Set(fs.map((f: any) => JSON.stringify(readKey(f))))].sort());
        r.t6Keys = keySet(written) === keySet(canonFeedsOf(structuredClone(reduced)));
        r.t6Excess = excessOf(written, dependentFeedsOf(structuredClone(renamed)));
    }
    const gate = hadGivenConds ? { label: renamed.matches[0].unknown.name, given: renamed.matches[0].conditions[0].labelRight } : undefined;
    r.tiers = {};
    for (const child of ["A", "B"] as const)
        for (const [name, t] of Object.entries(tiers))
            r.tiers[`${name}${child}`] = walkReasons(renamed, gate, { ...none, ...t, child });
    rows.push(r);
}
writeFileSync(outPath, JSON.stringify(rows, null, 1));
console.log(`${rows.length} rows -> ${outPath}`);
await worker?.terminate();
