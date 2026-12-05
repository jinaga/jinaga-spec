// Runs the normal form vectors (vectors/normal-form/) against writings.ts and
// content-store.ts.
//
//   npm run --silent normal-form
//
// Each vector is a share specification. The port's normal form (`normalize`)
// must equal `normalForm` byte for byte, and its key (`specKey`) `key`; the
// search leaves the fuel as it is (`normalizeWithin`). A pair carries a second
// specification, `other`, with its normal form and key, and `same`: whether
// the two are one writing, so have one normal form; where the other is the
// specification renamed, `renaming` and whether it is legal
// (`isLegalRenaming`), the hypothesis of `normalize_relabel`.
//
// The mutants of the procedure (Label.lean's three choices), here and not in
// the spec:
//   - refinement that ignores roles, and numbering in written order, must each
//     give another normal form on some vector;
//   - another target-cell rule (the first largest cell) must give another
//     canonical form on some vector: the rule is a choice every implementation
//     must make alike;
//   - search without pruning must give the same normal form on every vector:
//     pruning never changes the result (`explore_complete`).
import { isDeepStrictEqual } from "node:util";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import type { Specification } from "./well-formed.ts";
import { colours, compareKeys, firstLeaf, lookup, minByKey, targetCell } from "./label.ts";
import type { Cell, Key, Table } from "./label.ts";
import type { LEdge } from "./writings.ts";
import { eraseProjection, isLegalRenaming, leafKey, named, relabel, renamingOf, normalize, normalizeWithin, specCell, specEdges, specGraph, specKey, unknowns } from "./writings.ts";
import { fuelLeft, normalizeFuel } from "./content-store.ts";

/** The value as JSON would carry it. */
const asJson = (value: unknown) => JSON.parse(JSON.stringify(value));

const here = dirname(fileURLToPath(import.meta.url));
const vectorsDir = resolve(here, "../../vectors/normal-form");
const vectors = readdirSync(vectorsDir).filter(f => f.endsWith(".json")).sort()
    .map(file => JSON.parse(readFileSync(join(vectorsDir, file), "utf8")));

const problems: string[] = [];
const check = (name: string, s: Specification, normalForm: unknown, key: Key) => {
    const n = normalize(s);
    if (!isDeepStrictEqual(asJson(n), normalForm)) problems.push(`${name}: another normal form`);
    if (!isDeepStrictEqual(specKey(n), key)) problems.push(`${name}: another key`);
    const found = normalizeWithin(normalizeFuel, s);
    if (!found || !isDeepStrictEqual(asJson(found[0]), normalForm) || found[1] !== normalizeFuel)
        problems.push(`${name}: normalizeWithin gives another normal form, or takes fuel`);
};
for (const v of vectors) {
    check(v.name, v.share, v.normalForm, v.key);
    if (fuelLeft(normalizeFuel, { share: v.share } as any) !== normalizeFuel) problems.push(`${v.name}: the rule takes fuel`);
    if (v.other === undefined) continue;
    check(`${v.name} (other)`, v.other, v.otherNormalForm, v.otherKey);
    if (isDeepStrictEqual(v.key, v.otherKey) !== v.same) problems.push(`${v.name}: same is ${v.same}, the keys say otherwise`);
    if (v.renaming === undefined) continue;
    // The other is the specification renamed; a legal renaming keeps the normal form.
    const rho = renamingOf(v.renaming);
    if (isLegalRenaming(v.share, rho) !== v.legalRenaming) problems.push(`${v.name}: isLegalRenaming is not ${v.legalRenaming}`);
    if (!isDeepStrictEqual(asJson(relabel(rho, v.share)), v.other)) problems.push(`${v.name}: other is not the specification renamed`);
}
for (const p of problems) console.log(`FAIL ${p}`);
console.log(`${vectors.length - new Set(problems.map(p => p.split(/[: ]/)[0])).size} of ${vectors.length} normal form vectors pass`);

/* ---------------- Mutants ---------------- */

/** The search with pruning or without (`explore`, Label.lean), as the mutants need it. */
function exploreWith(prune: boolean, cell: Cell, key: (o: string[]) => Key, n: number, p: string[], r: string[]): [string[], Key][] {
    if (r.length === 0) return [[p, key(p)]];
    if (n === 0) return [];
    let found: [string[], Key][] = [];
    for (const u of cell(p, r)) {
        const rest = r.filter(x => x !== u);
        if (prune && found.length > 0) {
            const k = key(firstLeaf(cell, n - 1, [...p, u], rest));
            if (found.some(([, k2]) => compareKeys(k2, k) === 0)) continue;
        }
        found = [...found, ...exploreWith(prune, cell, key, n - 1, [...p, u], rest)];
    }
    return found;
}

/** The normal form, its unknowns numbered by the canonical leaf of `cell`'s search (`Specification.leastNamed`). */
const normalizeWith = (prune: boolean, cellOf: (s: Specification) => Cell) => (s0: Specification): Specification => {
    const s = { ...s0, projection: eraseProjection(s0.projection) };
    const [l, ...ls] = exploreWith(prune, cellOf(s), leafKey(s), unknowns(s).length, [], unknowns(s));
    return named(s, minByKey(e => e[1], l, ls)[0]);
};

/** Each path edge's label without its roles: `1` or `2` alone. */
const withoutRoles = (es: LEdge[]): LEdge[] => es.map(([x, l, y]) => [x, l[0] === 1 || l[0] === 2 ? [l[0]] : l, y]);
const ignoreRoles = (s: Specification): Cell => {
    const edges = withoutRoles(specEdges(s));
    return (p, r) => targetCell(colours(specGraph(s, edges, p)), r);
};

/** The first largest cell of two or more, in colour order; the target-cell mutant. */
const largestCell = (c: Table, r: string[]): string[] => {
    const size = (u: string) => r.filter(v => lookup(c, v) === lookup(c, u)).length;
    const big = r.filter(u => r.every(v => size(u) > size(v) || (size(u) === size(v) && lookup(c, u) <= lookup(c, v))));
    return big.length > 0 ? big : targetCell(c, r);
};
const largestCellOf = (s: Specification): Cell => {
    const edges = specEdges(s);
    return (p, r) => largestCell(colours(specGraph(s, edges, p)), r);
};

/** The unknowns numbered in the order they are written. */
const writtenOrder = (s0: Specification): Specification => {
    const s = { ...s0, projection: eraseProjection(s0.projection) };
    return named(s, unknowns(s));
};

/** A mutant's normal forms of every vector's specifications. */
const differs = (f: (s: Specification) => Specification) => vectors.filter(v =>
    !isDeepStrictEqual(asJson(f(v.share)), v.normalForm) ||
    (v.other !== undefined && !isDeepStrictEqual(asJson(f(v.other)), v.otherNormalForm))).map(v => v.name);

const mutants: [string, (s: Specification) => Specification, boolean][] = [
    ["refinement that ignores roles", normalizeWith(true, ignoreRoles), true],
    ["another target-cell rule (the first largest cell)", normalizeWith(true, largestCellOf), true],
    ["numbering in written order", writtenOrder, true],
    ["search without pruning", normalizeWith(false, specCell), false],
];
let missed = 0;
for (const [label, f, caught] of mutants) {
    const found = differs(f);
    if ((found.length > 0) !== caught) {
        missed++;
        console.log(caught ? `FAIL no normal form vector catches the mutant "${label}"`
            : `FAIL the mutant "${label}" changes the normal form of ${found.join(", ")}`);
    } else console.log(caught ? `  "${label}" caught by ${found.join(", ")}` : `  "${label}" gives the same normal form on every vector`);
}
console.log(`${mutants.length - missed} of ${mutants.length} normal form mutants behave as required`);
process.exit(problems.length === 0 && missed === 0 ? 0 : 1);
