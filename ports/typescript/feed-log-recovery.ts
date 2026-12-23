// Crash recovery for the feed log, ported line for line from
// JinagaSpec/FeedLogRecovery.lean.
//
// A durable high-water mark m: every committed fact with id <= m has had its
// log work committed. A save is outstanding from its issue, with a floor (the
// largest fact id known committed then); its result makes its fact pending.
// A pending fact's work is: query its inverses at the committed graph and the
// instance's generation, commit the removal call, commit the append call,
// each writing only into the generation queried. m advances to the least of
// `known`, every outstanding floor and every pending fact less one. A crash
// loses the process's memory; recovery sets `known` to the largest committed
// fact id and makes every committed fact above m pending.
//
// Proved (Proofs/FeedLogRecovery.lean): once quiet, a reader may be served
// exactly the feed's results over the committed facts (`quiet_exact`); m's
// meaning holds in every state (`high_safe`); every reachable log is one the
// merged append reaches (`reach_log`), so its theorems hold; a reader is
// served every result tuple after a crash (`recovered_delivered`).
//
// The ghosts `done` and `saved` of the Lean model are not ported, except
// `saved`, which stands for the saves' results in flight.

import { append, Db, page, Row } from "./feed-log.ts";

export interface Tuple {
    facts: number[];
    witnesses: number[][];
}

export type Feed = Tuple[];

/** The largest of the numbers, 0 for none. */
export function top(xs: number[]): number {
    return xs.reduce((a, b) => Math.max(a, b), 0);
}

/** Every fact of `xs` is committed (in `g`) at or below horizon `h`. */
export function within(g: number[], h: number, xs: number[]): boolean {
    return xs.every(x => g.includes(x) && x <= h);
}

function excluded(g: number[], h: number, t: Tuple): boolean {
    return t.witnesses.some(w => within(g, h, w));
}

function holds(g: number[], h: number, t: Tuple): boolean {
    return within(g, h, t.facts) && !excluded(g, h, t);
}

function select(f: Feed, p: (t: Tuple) => boolean): number[] {
    return f.flatMap((t, i) => p(t) ? [i] : []);
}

export function results(f: Feed, g: number[]): number[] {
    return select(f, t => holds(g, top(g), t));
}

export function adds(f: Feed, g: number[], i: number, h: number): number[] {
    return select(f, t => t.facts.includes(i) && holds(g, h, t));
}

export function removes(f: Feed, g: number[], i: number, h: number): number[] {
    return select(f, t => within(g, h, t.facts) && t.witnesses.some(w => w.includes(i) && within(g, h, w)));
}

/** A removal call: each tuple marked removed. */
export function removeAll(d: Db, ts: number[]): Db {
    return ts.reduce((d, t) => ({ ...d, removed: [t, ...d.removed] }), d);
}

export function backfill(f: Feed, g: number[]): Db {
    return append({ mark: 0, rows: [], removed: [] }, results(f, g));
}

export type Phase =
    | { kind: "fresh" }
    | { kind: "queried"; h: number; gen: number }
    | { kind: "removed"; h: number; gen: number };

export interface Proc {
    known: number;
    outstanding: [number, number][];
    work: [number, Phase][];
}

export function bound(p: Proc): number {
    return [...p.outstanding.map(e => e[1]), ...p.work.map(e => e[0] - 1)]
        .reduceRight((acc, x) => Math.min(x, acc), p.known);
}

function phaseOf(p: Proc, i: number): Phase | undefined {
    return p.work.find(e => e[0] === i)?.[1];
}

function setPhase(p: Proc, i: number, ph: Phase): Proc {
    return { ...p, work: p.work.map(e => e[0] === i ? [i, ph] as [number, Phase] : e) };
}

interface Reader {
    bookmark: number;
    snap: Db | null;
    got: Row[];
}

const emptyProc = (): Proc => ({ known: 0, outstanding: [], work: [] });

export type Event =
    | { issue: { save: number } }
    | { save: { save: number; fact: number } }
    | { ret: { save: number } }
    | { query: { fact: number } }
    | { remove: { fact: number } }
    | { append: { fact: number } }
    | { fail: { fact: number } }
    | { advance: {} }
    | { crash: {} }
    | { recover: {} }
    | { reinit: {} }
    | { snap: { reader: number } }
    | { read: { reader: number; limit: number } };

export class FeedLogRecovery {
    db: Db;
    readers = new Map<number, Reader>();
    facts: number[] = [];
    high = 0;
    gen = 0;
    start = 0;
    up = true;
    proc: Proc = emptyProc();
    /** The saves committed whose result has not come back. */
    saved: [number, number][] = [];

    constructor(readonly feed: Feed) {
        this.db = backfill(feed, []);
    }

    reader(r: number): Reader {
        return this.readers.get(r) ?? { bookmark: 0, snap: null, got: [] };
    }

    /** The tuples a reader may be served, in position order of first holding. */
    served(): number[] {
        return this.db.rows.map(r => r.tup).filter(t => !this.db.removed.includes(t));
    }

    step(e: Event): void {
        const f = this.feed;
        if ("issue" in e) {
            const k = e.issue.save;
            if (this.up && !this.proc.outstanding.some(o => o[0] === k) && !this.saved.some(o => o[0] === k)) {
                this.proc = { ...this.proc, outstanding: [...this.proc.outstanding, [k, this.proc.known]] };
            }
        } else if ("save" in e) {
            const { save: k, fact: i } = e.save;
            if (this.proc.outstanding.some(o => o[0] === k) && !this.saved.some(o => o[0] === k) && top(this.facts) < i) {
                this.facts = [...this.facts, i];
                this.saved = [...this.saved, [k, i]];
            }
        } else if ("ret" in e) {
            const k = e.ret.save;
            const outstanding = this.proc.outstanding.filter(o => o[0] !== k);
            const found = this.saved.find(o => o[0] === k);
            if (found !== undefined) {
                const i = found[1];
                this.saved = this.saved.filter(o => o[0] !== k);
                this.proc = { known: Math.max(this.proc.known, i), outstanding, work: [...this.proc.work, [i, { kind: "fresh" }]] };
            } else {
                this.proc = { ...this.proc, outstanding };
            }
        } else if ("query" in e) {
            const i = e.query.fact;
            if (phaseOf(this.proc, i)?.kind === "fresh") {
                this.proc = setPhase(this.proc, i, { kind: "queried", h: top(this.facts), gen: this.gen });
            }
        } else if ("remove" in e) {
            const i = e.remove.fact;
            const ph = phaseOf(this.proc, i);
            if (ph?.kind === "queried") {
                this.proc = setPhase(this.proc, i, { kind: "removed", h: ph.h, gen: ph.gen });
                if (ph.gen === this.gen) {
                    this.db = removeAll(this.db, removes(f, this.facts, i, ph.h));
                }
            }
        } else if ("append" in e) {
            const i = e.append.fact;
            const ph = phaseOf(this.proc, i);
            if (ph?.kind === "removed") {
                this.proc = { ...this.proc, work: this.proc.work.filter(w => w[0] !== i) };
                if (ph.gen === this.gen) {
                    this.db = append(this.db, adds(f, this.facts, i, ph.h));
                }
            }
        } else if ("fail" in e) {
            this.proc = setPhase(this.proc, e.fail.fact, { kind: "fresh" });
        } else if ("advance" in e) {
            if (this.up) {
                this.high = Math.max(this.high, bound(this.proc));
            }
        } else if ("crash" in e) {
            this.up = false;
            this.proc = emptyProc();
            this.saved = [];
        } else if ("recover" in e) {
            if (!this.up) {
                this.up = true;
                this.proc = {
                    known: top(this.facts),
                    outstanding: [],
                    work: this.facts.filter(i => this.high < i).map(i => [i, { kind: "fresh" }] as [number, Phase])
                };
            }
        } else if ("reinit" in e) {
            this.db = backfill(f, this.facts);
            this.readers = new Map();
            this.gen = this.gen + 1;
            this.start = top(this.facts);
        } else if ("snap" in e) {
            this.readers.set(e.snap.reader, { ...this.reader(e.snap.reader), snap: this.db });
        } else {
            const rd = this.reader(e.read.reader);
            const [p, b] = page(rd.snap ?? this.db, rd.bookmark, e.read.limit);
            this.readers.set(e.read.reader, { bookmark: b, snap: null, got: [...rd.got, ...p] });
        }
    }
}
