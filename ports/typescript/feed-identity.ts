// A feed's identity, ported line for line from JinagaSpec/FeedIdentity.lean
// (jinaga/jinaga-spec#115). A replicator hands each feed an identity that the
// client sends back to read it, and that other replicators and jinaga.js's
// own distribution must compute alike, byte for byte. It relates exactly the
// feeds distribution treats as one: two feeds of one canonical form
// (./canonical.ts) with the same start facts under a correspondence of their
// givens.
//
// The key of a feed: for each ordering of the givens its matches use, listed
// in the order of their types and start facts (`candidates`), the givens'
// types and start facts followed by the canonical key of the feed's form
// inside them in that order (`keyIn`); the least of those (`key`). The
// identity is the key written as a JSON array of numbers with no spaces
// (`keyText`), hashed with SHA-512, in URL-safe base64 without padding
// (`identity`). In jinaga.js's primitives that is
// `urlSafe(computeStringHash(text))`, not `computeObjectHash(key)`, whose
// canonical JSON writes a top-level array as an object.

import { createHash } from "node:crypto";
import { isDeepStrictEqual } from "node:util";
import { canon, canonical, form } from "./canonical.ts";
import { compareKeys, listKey, minByKey, nameKey } from "./label.ts";
import type { Key } from "./label.ts";
import { usedGivens } from "./well-formed.ts";
import type { Label, Match, Specification } from "./well-formed.ts";

/** A fact as the wire names it (`FactRef`). */
export interface FactRef { type: string; hash: string }

/** Each given with the fact it starts from, and the matches (`Feed`). */
export interface Feed { given: [Label, FactRef][]; matches: Match[] }

/** The feed as a specification with no projection (`Feed.spec`). */
export const feedSpec = (f: Feed): Specification =>
    ({ given: f.given.map(([l]) => ({ label: l, conditions: [] })), matches: f.matches, projection: { type: "composite", components: [] } });

/**
 * The feed of `s` from `start`: none if a given has no fact, or `s` cannot be put in canonical form (`Feed.of`).
 * jinaga.js's givens carry conditions, which Lean's `Specification` does not: a feed's givens have none once
 * they are reduced (`reduceGivenConditions`), so a given with conditions is refused here, not dropped.
 */
export function feedOf(s: Specification, start: Record<string, FactRef>): Feed | undefined {
    if (s.given.some(g => (g.conditions ?? []).length > 0)) return undefined;
    if (!s.given.every(g => Object.hasOwn(start, g.label.name))) return undefined;
    const f: Feed = { given: s.given.map(g => [g.label, start[g.label.name]]), matches: s.matches };
    return canonical(feedSpec(f)) ? f : undefined;
}

/** The givens the matches use, with their start facts (`Feed.used`). */
export const used = (f: Feed): [Label, FactRef][] =>
    usedGivens(f.given.map(([label, ref]) => ({ label, ref })), f.matches).map(g => [g.label, g.ref]);

export const refKey = (r: FactRef): Key => [...nameKey(r.type), ...nameKey(r.hash)];

export const entryKey = ([type, ref]: [string, FactRef]): Key => [...nameKey(type), ...refKey(ref)];

export const typeAndStart = ([l, ref]: [Label, FactRef]): [string, FactRef] => [l.type, ref];

/** Every order of the items (`orderings`). */
export function orderings<T>(l: T[]): T[][] {
    if (l.length === 0) return [[]];
    return l.flatMap(y => {
        const i = l.findIndex(x => isDeepStrictEqual(x, y));
        return orderings([...l.slice(0, i), ...l.slice(i + 1)]).map(p => [y, ...p]);
    });
}

/** The items come in the order of their keys (`sortedBy`). */
export const sortedBy = <T>(key: (x: T) => Key, l: T[]): boolean =>
    l.every((a, i) => i + 1 >= l.length || compareKeys(key(a), key(l[i + 1])) <= 0);

/**
 * The orderings of `l` in the order of `key`, built directly (`sortedOrderings`): the items of the least
 * key, in each order, followed by each such ordering of the rest.
 */
export function sortedOrderings<T>(key: (x: T) => Key, l: T[]): T[][] {
    if (l.length === 0) return [[]];
    const k = key(minByKey(key, l[0], l.slice(1)));
    const rest = sortedOrderings(key, l.filter(x => compareKeys(key(x), k) !== 0));
    return orderings(l.filter(x => compareKeys(key(x), k) === 0)).flatMap(o => rest.map(q => [...o, ...q]));
}

/** The orderings of the used givens by type and start fact (`Feed.candidates`). */
export const candidates = (f: Feed): [Label, FactRef][][] =>
    sortedOrderings(e => entryKey(typeAndStart(e)), used(f));

/** The key with the used givens in the order `o` (`Feed.keyIn`). */
export const keyIn = (f: Feed, o: [Label, FactRef][]): Key =>
    [...listKey(entryKey, o.map(typeAndStart)), ...canon(o.map(([l]) => l.name), form(feedSpec(f)))[1]];

/** The least of the keys; the first, if several (`leastKey`). */
export const leastKey = (ks: Key[]): Key => ks.length === 0 ? [] : minByKey(k => k, ks[0], ks.slice(1));

/** The key of a feed (`Feed.key`). */
export const key = (f: Feed): Key => leastKey(candidates(f).map(o => keyIn(f, o)));

/** A key as a JSON array of decimal numbers, with no spaces (`keyText`). */
export const keyText = (k: Key): string => "[" + k.join(",") + "]";

/** The text the identity hashes (`Feed.text`). */
export const text = (f: Feed): string => keyText(key(f));

/** The identity: the text's SHA-512, URL-safe base64 with no padding. */
export const identity = (f: Feed): string => createHash("sha512").update(text(f), "utf8").digest("base64url");
