// Runs the normal form vectors (vectors/normal-form/) against writings.ts and
// content-store.ts.
//
//   npm run --silent normal-form
//
// Each vector is a share specification. The port's normal form (`normalize`)
// must equal `normalForm` byte for byte, its key (`specKey`) `key`, and the
// identity of the canonical key of its form (`canon`) `canonicalIdentity`. A pair carries a second
// specification, `other`, with its normal form and keys, `same`: whether
// the two are one writing, so have one normal form, and the correspondences
// of their givens (`correspondences`); where the other is the
// specification renamed, `renaming` and whether it is legal
// (`isLegalRenaming`), the hypothesis of `normalize_relabel`.
//
// The mutants of the procedure (Label.lean's three choices), here and not in
// the spec:
//   - refinement that ignores roles must give another normal form on
//     `roles-chain`, and numbering in written order on `tied-unknowns-b-first`;
//   - another target-cell rule must give another normal form or canonical
//     identity: the first largest cell another normal form on `path-tree`, the
//     first non-trivial cell (nauty's) another canonical identity on
//     `lopsided-tree`. The rule is a choice every implementation must make
//     alike. With the spec's rule the family must give the port's normal form
//     and identity on every vector, so that no kill is vacuous;
//   - the leaf of least `leafKey` alone, with no trace before it (the order
//     before invariant pruning), must give another normal form on
//     `cycle-family-1`: the trace is part of the canonical key;
// The mutants run on the vectors of at most `mutantUnknowns` unknowns.
//   - search without pruning (every leaf, the least `fullKey`) must give the
//     same normal form on every vector it runs on: pruning never changes the
//     result (`canonicalLeaf_least`). It runs only on vectors of at most
//     `leafCap` leaves.
import { createHash } from "node:crypto";
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import type { Specification } from "./well-formed.ts";
import { canon, canonical, correspondences, form, formGraph, levelKey, noColour, usedGiven } from "./canonical.ts";
import type { Form } from "./canonical.ts";
import { keyText } from "./feed-identity.ts";
import { canonicalLeaf, colours, compareKeys, firstLeaf, fullKey, invariant, lookup, minByKey, targetCell } from "./label.ts";
import type { Cell, Key, Table } from "./label.ts";
import type { LEdge } from "./writings.ts";
import { eraseProjection, isLegalRenaming, leafKey, named, relabel, renamingOf, normalize, specCell, specEdges, specGraph, specInv, specKey, unknowns } from "./writings.ts";

/** The value as JSON would carry it. */
const asJson = (value: unknown) => JSON.parse(JSON.stringify(value));

const here = dirname(fileURLToPath(import.meta.url));
const vectorsDir = resolve(here, "../../vectors/normal-form");
const vectors = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()
    .map(file => JSON.parse(readFileSync(join(vectorsDir, file), "utf8")));

const problems: string[] = [];
/** A key's identity: SHA-512 of its `keyText`, URL-safe base64. */
const identityOf = (k: Key): string => createHash("sha512").update(keyText(k), "utf8").digest("base64url");
/** The identity of the canonical key of the specification's form inside its used givens, in the order declared;
 * `null` unless it can be put in canonical form (`Specification.canonKey`, `Canonical.lean`). */
const canonIdentity = (s: Specification): string | null =>
    canonical(s) ? identityOf(canon(usedGiven(s).map(l => l.name), form(s))[1]) : null;
const check = (name: string, s: Specification, normalForm: unknown, key: Key, canonicalIdentity: string | null) => {
    const n = normalize(s);
    if (!isDeepStrictEqual(asJson(n), normalForm)) problems.push(`${name}: another normal form`);
    if (!isDeepStrictEqual(specKey(n), key)) problems.push(`${name}: another key`);
    if (canonIdentity(s) !== canonicalIdentity) problems.push(`${name}: another canonical key`);
};
for (const v of vectors) {
    check(v.name, v.share, v.normalForm, v.key, v.canonicalIdentity);
    if (v.other === undefined) continue;
    check(`${v.name} (other)`, v.other, v.otherNormalForm, v.otherKey, v.otherCanonicalIdentity);
    if (isDeepStrictEqual(v.key, v.otherKey) !== v.same) problems.push(`${v.name}: same is ${v.same}, the keys say otherwise`);
    if (!isDeepStrictEqual(correspondences(v.share, v.other), v.correspondences)) problems.push(`${v.name}: other correspondences`);
    if (v.renaming === undefined) continue;
    // The other is the specification renamed; a legal renaming keeps the normal form.
    const rho = renamingOf(v.renaming);
    if (isLegalRenaming(v.share, rho) !== v.legalRenaming) problems.push(`${v.name}: isLegalRenaming is not ${v.legalRenaming}`);
    if (!isDeepStrictEqual(asJson(relabel(rho, v.share)), v.other)) problems.push(`${v.name}: other is not the specification renamed`);
}
for (const p of problems) console.log(`FAIL ${p}`);
console.log(`${vectors.length - new Set(problems.map(p => p.split(/[: ]/)[0])).size} of ${vectors.length} normal form vectors pass`);

/* ---------------- Mutants ---------------- */

/** Every leaf below `p`, the names `r` left, without pruning; `undefined` past `cap` leaves. */
function leaves(cell: Cell, p: string[], r: string[], cap: number): string[][] | undefined {
    if (r.length === 0) return [p];
    const out: string[][] = [];
    for (const u of cell(p, r)) {
        const below = leaves(cell, [...p, u], r.filter(x => x !== u), cap - out.length);
        if (below === undefined) return undefined;
        out.push(...below);
        if (out.length > cap) return undefined;
    }
    return out;
}

/** The leaf of least `key` of `ls` (`minByKey`). */
const least = (key: (o: string[]) => Key, ls: string[][]): string[] => {
    const ks = ls.map(o => [o, key(o)] as [string[], Key]);
    return minByKey(e => e[1], ks[0], ks.slice(1))[0];
};

/** The specification with its projection erased, as `normalize` numbers it. */
const erased = (s0: Specification): Specification => ({ ...s0, projection: eraseProjection(s0.projection) });

/** The normal form, the search run with the target cell `cellOf` and the invariant `invOf` give. */
const normalizeWith = (cellOf: (s: Specification) => Cell, invOf: (s: Specification) => (p: string[]) => Key) =>
    (s0: Specification): Specification => {
        const s = erased(s0);
        return named(s, canonicalLeaf(cellOf(s), invOf(s), leafKey(s), unknowns(s))![0]);
    };

/** Past this many leaves the search without pruning is not run (N3: it would take minutes). */
const leafCap = 1000;

/** The leaf of least key (`fullKey`) of every leaf, no pruning; `undefined` past `leafCap` leaves. */
const unpruned = (s0: Specification): Specification | undefined => {
    const s = erased(s0);
    const ls = leaves(specCell(s), [], unknowns(s), leafCap);
    return ls && named(s, least(o => fullKey(specInv(s), leafKey(s), o), ls));
};

/** The search before invariant pruning: the leaf of least `leafKey` alone, with no trace before it. The
 * first leaves are those of the cell's own order (`firstLeaf` with a constant invariant). */
function exploreNoTrace(cell: Cell, key: (o: string[]) => Key, n: number, p: string[], r: string[]): [string[], Key][] {
    if (r.length === 0) return [[p, key(p)]];
    if (n === 0) return [];
    let found: [string[], Key][] = [];
    for (const u of cell(p, r)) {
        const rest = r.filter(x => x !== u);
        if (found.length > 0) {
            const k = key(firstLeaf(cell, () => [], n - 1, [...p, u], rest));
            if (found.some(([, k2]) => compareKeys(k2, k) === 0)) continue;
        }
        found = [...found, ...exploreNoTrace(cell, key, n - 1, [...p, u], rest)];
    }
    return found;
}
const noTrace = (s0: Specification): Specification => {
    const s = erased(s0);
    const [l, ...ls] = exploreNoTrace(specCell(s), leafKey(s), unknowns(s).length, [], unknowns(s));
    return named(s, minByKey(e => e[1], l, ls)[0]);
};

/** Each path edge's label without its roles: `1` or `2` alone. */
const withoutRoles = (es: LEdge[]): LEdge[] => es.map(([x, l, y]) => [x, l[0] === 1 || l[0] === 2 ? [l[0]] : l, y]);
const ignoreRoles = (s: Specification): Cell => {
    const edges = withoutRoles(specEdges(s));
    return (p, r) => targetCell(colours(specGraph(s, edges, p)), r);
};
const ignoreRolesInv = (s: Specification) => {
    const edges = withoutRoles(specEdges(s));
    return (p: string[]) => invariant(specGraph(s, edges, p));
};

/** A target-cell rule (`cellRule`, `LabelMutants.lean`): the names whose cell has the least key, a cell of two or
 * more keyed `0`, then `rank` of its size among `r.length` names, then its colour; a cell of one `1` and its colour. */
const cellRule = (rank: (n: number, size: number) => number[]) => (c: Table, r: string[]): string[] => {
    const cellKey = (u: string): Key => {
        const size = r.filter(v => lookup(c, v) === lookup(c, u)).length;
        return size >= 2 ? [0, ...rank(r.length, size), lookup(c, u)] : [1, lookup(c, u)];
    };
    return r.filter(u => r.every(v => compareKeys(cellKey(u), cellKey(v)) <= 0));
};
/** The first largest cell of two or more, in colour order. */
const largestCell = cellRule((n, size) => [n - size]);
/** The first cell of two or more in colour order, whatever its size: nauty's first non-trivial cell. */
const firstNonTrivialCell = cellRule(() => []);
const cellOf = (rule: (c: Table, r: string[]) => string[]) => (s: Specification): Cell => {
    const edges = specEdges(s);
    return (p, r) => rule(colours(specGraph(s, edges, p)), r);
};

/** `canon`'s key with the target-cell rule `rule`, no node coloured. */
const canonWith = (rule: (c: Table, r: string[]) => string[]) => function go(outer: string[], F: Form): Key {
    const key = (o: string[]): Key =>
        levelKey(outer, noColour, o, F.exists, F.nodes, F.typed, F.edges, F.conds.map(c => go([...outer, ...o], c)));
    const names = F.nodes.map(l => l.name);
    const graph = (p: string[]) => formGraph(outer, noColour, F, p);
    return (canonicalLeaf((p, r) => rule(colours(graph(p)), r), p => invariant(graph(p)), key, names) ?? [names, key(names)])[1];
};
/** `canonIdentity` with the target-cell rule `rule`. */
const canonIdentityWith = (rule: (c: Table, r: string[]) => string[]) => (s: Specification): string | null =>
    canonical(s) ? identityOf(canonWith(rule)(usedGiven(s).map(l => l.name), form(s))) : null;

/** The unknowns numbered in the order they are written. */
const writtenOrder = (s0: Specification): Specification => {
    const s = erased(s0);
    return named(s, unknowns(s));
};

/** The mutants run on the vectors of at most this many unknowns: a mutant search has no invariant
 * pruning to keep it polynomial, and on the cycle families (`cycle-family-2` and up) it takes minutes. */
const mutantUnknowns = 20;
const small = (v: { share: Specification; other?: Specification }) =>
    [v.share, ...(v.other ? [v.other] : [])].every(s => unknowns(s).length <= mutantUnknowns);

/** What a mutant's output is compared on: the normal form, as `normalize` gives it, or the canonical identity,
 * as `canonIdentity` does; `undefined` where the mutant gives up. As Lean's `catches` and `catchesByKey`. */
type Output = ["normal form", (s: Specification) => Specification | undefined] | ["identity", (s: Specification) => string | null];

/** The vectors on which a mutant gives another output of its kind, and those it is not run on: past
 * `mutantUnknowns` unknowns, or where it gives up (`undefined`). */
const differs = ([kind, f]: Output) => {
    const skipped: string[] = vectors.filter(v => !small(v)).map(v => v.name);
    const found = vectors.filter(small).filter(v => {
        const pairs: [Specification, unknown][] = [[v.share, kind === "normal form" ? v.normalForm : v.canonicalIdentity],
            ...(v.other === undefined ? [] : [[v.other, kind === "normal form" ? v.otherNormalForm : v.otherCanonicalIdentity]] as [Specification, unknown][])];
        const outs = pairs.map(([s, expected]) => [f(s), expected] as const);
        if (outs.some(([out]) => out === undefined)) skipped.push(v.name);
        return outs.some(([out, expected]) => out !== undefined && !isDeepStrictEqual(asJson(out), expected));
    }).map(v => v.name);
    return { found, skipped };
};

/** The mutant family with nothing varied is the port's procedure on every vector, so that a stale copy of it
 * cannot make a mutant's kill vacuous: the counterpart of `Procedure.normalize_default` and
 * `Procedure.canonKey_default` (`LabelMutants.lean`). */
const stale = vectors.flatMap(v => [v.share, ...(v.other ? [v.other] : [])].map(s => [v.name, s] as const))
    .filter(([, s]) => canonIdentityWith(targetCell)(s) !== canonIdentity(s) ||
        !isDeepStrictEqual(asJson(normalizeWith(cellOf(targetCell), specInv)(s)), asJson(normalize(s))))
    .map(([name]) => name);
for (const name of stale) console.log(`FAIL ${name}: the mutant family with nothing varied is not the procedure`);

/** Each mutant, what it is compared on, and the vector that must catch it; `undefined` for one that must give the
 * same normal form on every vector it runs on. */
const mutants: [string, Output, string | undefined][] = [
    ["refinement that ignores roles", ["normal form", normalizeWith(ignoreRoles, ignoreRolesInv)], "roles-chain"],
    ["another target-cell rule (the first largest cell)", ["normal form", normalizeWith(cellOf(largestCell), specInv)],
        "path-tree"],
    ["another target-cell rule (the first non-trivial cell)", ["identity", canonIdentityWith(firstNonTrivialCell)],
        "lopsided-tree"],
    ["numbering in written order", ["normal form", writtenOrder], "tied-unknowns-b-first"],
    ["least specKey only (no trace)", ["normal form", noTrace], "cycle-family-1"],
    [`search without pruning (vectors of at most ${leafCap} leaves)`, ["normal form", unpruned], undefined],
];
let missed = 0;
for (const [label, output, killer] of mutants) {
    const { found, skipped } = differs(output);
    if (killer === undefined ? found.length > 0 : !found.includes(killer)) {
        missed++;
        console.log(killer !== undefined ? `FAIL the normal form vector ${killer} does not catch the mutant "${label}" by its ${output[0]}`
            : `FAIL the mutant "${label}" changes the normal form of ${found.join(", ")}`);
    } else console.log(killer !== undefined
        ? `  "${label}" caught by ${killer}${found.length > 1 ? ` and ${found.length - 1} more` : ""}, by its ${output[0]}`
        : `  "${label}" gives the same normal form on every vector it runs on (not run on ${skipped.join(", ")})`);
}
console.log(`${mutants.length - missed} of ${mutants.length} normal form mutants behave as required`);
process.exit(problems.length === 0 && missed === 0 && stale.length === 0 ? 0 : 1);
