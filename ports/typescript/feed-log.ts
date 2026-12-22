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
// served to it, unless removed (`reach_caught`); a reader that keeps reading
// receives every committed row (`delivered`); and what readers see is what
// they see of #158's three transactions (`merged_refines`).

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

/** The rows a reader at bookmark `b` may be served, in order. */
export function visible(d: Db, b: number): Row[] {
    return d.rows.filter(r => b < r.pos && r.pos <= d.mark && !d.removed.includes(r.tup));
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

    reader(r: number): Reader {
        return this.readers.get(r) ?? { bookmark: 0, snap: null, got: [] };
    }

    /** What a read answers before it is taken: its page and next bookmark. */
    pageOf(r: number, limit: number): [Row[], number] {
        const rd = this.reader(r);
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
            this.readers.set(e.snap.reader, { ...this.reader(e.snap.reader), snap: this.db });
        } else {
            const rd = this.reader(e.read.reader);
            const [p, b] = this.pageOf(e.read.reader, e.read.limit);
            this.readers.set(e.read.reader, { bookmark: b, snap: null, got: [...rd.got, ...p] });
        }
    }
}
