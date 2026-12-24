// A feed log appended in one transaction (jinaga-spec#158), ported line for
// line from JinagaSpec/FeedLog.lean.
//
// One transaction per append, at read committed: lock the instance's row
// (held until commit), leave out the tuples already in the log, insert the
// rest at W + 1, W + 2, …, set W to the last, commit. A rollback undoes the
// insert and W, so it leaves no gap. Readers read, in one snapshot, the tuples
// with bookmark < position <= W that are not removed, a page at a time.
//
// The state is what is committed (`Db`), who holds the lock and what it will
// append (`holder`), and the readers. A `begin` while another writer holds
// the lock does nothing: that writer waits, and begins again later.
//
// Proved (Proofs/FeedLog.lean): positions are 1 … W in commit order, with no
// gap (`reach_dense`); no row appears at or below a W already reached
// (`no_late_publication`); every row at or below a reader's bookmark was
// served to it, unless removed (`caught`); a reader that keeps reading
// receives every committed row (`delivered`); and what readers see is what
// they see of #158's three transactions (`merged_refines`).
//
// `FeedLog158` is the rolling upgrade (`State158.step`): #158's reserve,
// insert, complete and abort, and the merged writer, which appends only when
// N = W + 1 (nothing reserved) and refuses otherwise. Proved: it keeps
// positions and tuples unique and every reader caught up (`inv158_reach`),
// and a state with N = W + 1 is one the merged theorems hold from
// (`merged_switch`).

export interface Row {
    pos: number;
    tup: number;
}

export interface Db {
    mark: number;
    rows: Row[];
    removed: number[];
}

/** Insert one tuple at the next position, unless it already holds one. */
export function push(d: Db, t: number): Db {
    if (d.rows.some(r => r.tup === t)) {
        return d;
    }
    return { ...d, mark: d.mark + 1, rows: [...d.rows, { pos: d.mark + 1, tup: t }] };
}

/** Steps 2 to 4 of an append, as the transaction commits them. */
export function append(d: Db, ts: number[]): Db {
    return ts.reduce(push, d);
}

/** The rows a reader at bookmark `b` may be served, in position order. */
export function visible(d: Db, b: number): Row[] {
    return d.rows
        .filter(r => b < r.pos && r.pos <= d.mark && !d.removed.includes(r.tup))
        .sort((x, y) => x.pos - y.pos);
}

/** One page after bookmark `b`, and the next bookmark. */
export function page(d: Db, b: number, limit: number): [Row[], number] {
    const rs = visible(d, b);
    if (limit < rs.length) {
        const p = rs.slice(0, limit);
        return [p, p.length > 0 ? p[p.length - 1].pos : b];
    }
    return [rs, d.mark];
}

export interface Reader {
    bookmark: number;
    snap: Db | null;
    got: Row[];
}

function readerOf(rs: Map<number, Reader>, r: number): Reader {
    return rs.get(r) ?? { bookmark: 0, snap: null, got: [] };
}

/** A read finishing: the reader takes the page and its bookmark. */
function read(rd: Reader, current: Db, limit: number): Reader {
    const [p, b] = page(rd.snap ?? current, rd.bookmark, limit);
    return { bookmark: b, snap: null, got: [...rd.got, ...p] };
}

export type Event =
    | { begin: { writer: number; tuples: number[] } }
    | { commit: { writer: number } }
    | { abort: { writer: number } }
    | { remove: { tuple: number } }
    | { snap: { reader: number } }
    | { read: { reader: number; limit: number } };

export class FeedLog {
    db: Db = { mark: 0, rows: [], removed: [] };
    holder: { writer: number; tuples: number[] } | null = null;
    private readers = new Map<number, Reader>();

    /** What a read answers before it is taken: its page and next bookmark. */
    pageOf(r: number, limit: number): [Row[], number] {
        const rd = readerOf(this.readers, r);
        return page(rd.snap ?? this.db, rd.bookmark, limit);
    }

    step(e: Event): void {
        if ("begin" in e) {
            if (this.holder === null) {
                this.holder = { writer: e.begin.writer, tuples: e.begin.tuples };
            }
        } else if ("commit" in e) {
            if (this.holder !== null && this.holder.writer === e.commit.writer) {
                this.db = append(this.db, this.holder.tuples);
                this.holder = null;
            }
        } else if ("abort" in e) {
            if (this.holder !== null && this.holder.writer === e.abort.writer) {
                this.holder = null;
            }
        } else if ("remove" in e) {
            this.db = { ...this.db, removed: [e.remove.tuple, ...this.db.removed] };
        } else if ("snap" in e) {
            this.readers.set(e.snap.reader, { ...readerOf(this.readers, e.snap.reader), snap: this.db });
        } else {
            this.readers.set(e.read.reader, read(readerOf(this.readers, e.read.reader), this.db, e.read.limit));
        }
    }
}

// ---- The rolling upgrade: #158's three transactions and the merged writer ----

export interface Reservation {
    first: number;
    last: number;
    committed: boolean;
}

export interface Db158 {
    next: number;
    pending: Reservation[];
    log: Db;
}

/** W = min(P) - 1, or N - 1 with nothing pending (#158 §4). */
export function watermark(next: number, pending: Reservation[]): number {
    return pending.length > 0 ? Math.min(...pending.map(r => r.first)) - 1 : next - 1;
}

/** Resolve the reservation at `first`, and move W. */
export function resolve(d: Db158, first: number): Db158 {
    const pending = d.pending.filter(r => r.first !== first);
    return { ...d, pending, log: { ...d.log, mark: Math.max(d.log.mark, watermark(d.next, pending)) } };
}

/** Insert tuples at positions p, p + 1, …, skipping a tuple that already holds a row. */
export function placeRows(rows: Row[], p: number, ts: number[]): Row[] {
    return ts.reduce<[Row[], number]>(([rs, q], t) =>
        [rs.some(r => r.tup === t) ? rs : [...rs, { pos: q, tup: t }], q + 1], [rows, p])[0];
}

export type Event158 =
    | { reserve: { count: number } }
    | { insert: { first: number; tuples: number[] } }
    | { complete: { first: number } }
    | { abort: { first: number } }
    | { append: { tuples: number[] } }
    | { remove: { tuple: number } }
    | { snap: { reader: number } }
    | { read: { reader: number; limit: number } };

export class FeedLog158 {
    db: Db158 = { next: 1, pending: [], log: { mark: 0, rows: [], removed: [] } };
    private readers = new Map<number, Reader>();

    pageOf(r: number, limit: number): [Row[], number] {
        const rd = readerOf(this.readers, r);
        return page(rd.snap ?? this.db.log, rd.bookmark, limit);
    }

    step(e: Event158): void {
        const d = this.db;
        if ("reserve" in e) {
            const c = e.reserve.count;
            if (c !== 0) {
                this.db = { ...d, next: d.next + c, pending: [...d.pending, { first: d.next, last: d.next + c - 1, committed: false }] };
            }
        } else if ("insert" in e) {
            const { first, tuples } = e.insert;
            if (d.pending.some(r => r.first === first && !r.committed && r.last + 1 === first + tuples.length)) {
                this.db = {
                    ...d,
                    log: { ...d.log, rows: placeRows(d.log.rows, first, tuples) },
                    pending: d.pending.map(r => r.first === first ? { ...r, committed: true } : r)
                };
            }
        } else if ("complete" in e) {
            if (d.pending.some(r => r.first === e.complete.first && r.committed)) {
                this.db = resolve(d, e.complete.first);
            }
        } else if ("abort" in e) {
            if (d.pending.some(r => r.first === e.abort.first && !r.committed)) {
                this.db = resolve(d, e.abort.first);
            }
        } else if ("append" in e) {
            if (d.next === d.log.mark + 1) {
                const log = append(d.log, e.append.tuples);
                this.db = { ...d, next: log.mark + 1, log };
            }
        } else if ("remove" in e) {
            this.db = { ...d, log: { ...d.log, removed: [e.remove.tuple, ...d.log.removed] } };
        } else if ("snap" in e) {
            this.readers.set(e.snap.reader, { ...readerOf(this.readers, e.snap.reader), snap: d.log });
        } else {
            this.readers.set(e.read.reader, read(readerOf(this.readers, e.read.reader), d.log, e.read.limit));
        }
    }
}
