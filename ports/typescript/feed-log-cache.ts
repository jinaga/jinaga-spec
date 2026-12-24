// A per-process watermark cache in front of the feed log, ported line for
// line from JinagaSpec/FeedLogCache.lean.
//
// Each process keeps at most one entry (g, w) for the instance: a generation
// and a watermark read from a committed snapshot. A read from bookmark (g, p)
// with an entry (g, w) and p >= w returns no tuples and (g, p) unchanged,
// without the database. Otherwise it reads the database (from 0 if the log is
// of another generation now), having taken a token, the process's count of
// invalidations, and offers what it read when it returns: refused if the
// process invalidated since the token or is not listening, and within a
// generation the entry keeps the higher watermark. A process invalidates
// after its own commits, before its save returns (`done`); on each
// notification of another process's commit, delivered in commit order after
// any delay (`deliver`); and when its listener comes up or drops.
//
// Proved (Proofs/FeedLogCache.lean): the log and its readers end exactly as
// without the cache, the reads the cache answered left out (`stutters`); once
// a save returns or a notification arrives, the cache answers no bookmark
// below the mark that commit left (`done_fresh`, `deliver_fresh`); it answers
// one below the current mark only while that mark's notification is on its
// way (`stale_in_flight`); within a generation the entry never falls
// (`refill_mono`); and it answers only a bookmark of its own generation
// (`answers_le`).
//
// The Lean model's notification queue carries each commit's mark and a floor
// per process; both are ghosts the proofs read. Here the queue keeps only its
// length's worth of entries, and there is no floor.
import { Db, Row, append, page } from "./feed-log.ts";

export interface Bookmark {
    generation: number;
    position: number;
}

export interface Inst {
    gen: number;
    db: Db;
}

/** A read of `v` from bookmark `b`: from b's position in v's generation, else from 0. */
export function instPage(v: Inst, b: Bookmark, limit: number): [Row[], Bookmark] {
    const [rows, next] = page(v.db, b.generation === v.gen ? b.position : 0, limit);
    return [rows, { generation: v.gen, position: next }];
}

export interface Proc {
    live: boolean;
    seq: number;
    entry: Bookmark | null;
    queue: number;
}

/** Whether the cache answers a read from `b`, with no tuples and `b`. */
export function answers(c: Proc, b: Bookmark): boolean {
    return c.live && c.entry !== null && c.entry.generation === b.generation && c.entry.position <= b.position;
}

/** Drop the entry, and refuse the offers of reads begun before now. */
function invalidate(c: Proc): Proc {
    return { ...c, seq: c.seq + 1, entry: null };
}

/** What a read with token `t` read, offered. */
export function offer(c: Proc, t: number, m: Bookmark): Proc {
    if (c.live && t === c.seq) {
        const e = c.entry;
        return { ...c, entry: e !== null && e.generation === m.generation && m.position <= e.position ? e : m };
    }
    return c;
}

export type CacheEvent =
    | { begin: { process: number; tuples: number[] } }
    | { commit: { process: number } }
    | { abort: { process: number } }
    | { evict: { process: number } }
    | { remove: { tuple: number } }
    | { done: { process: number } }
    | { deliver: { process: number } }
    | { listen: { process: number } }
    | { deaf: { process: number } }
    | { token: { process: number; reader: number } }
    | { stmt: { reader: number; limit: number } }
    | { offer: { reader: number } }
    | { read: { process: number; reader: number; limit: number } };

interface CReader {
    bookmark: Bookmark;
    got: Row[];
}

interface Pending {
    proc: number;
    seq: number;
    read: Bookmark | null;
}

const emptyDb = (): Db => ({ mark: 0, rows: [], removed: [] });

export class FeedLogCache {
    inst: Inst = { gen: 0, db: emptyDb() };
    holder: { process: number; tuples: number[] } | null = null;
    private readers = new Map<number, CReader>();
    private procs = new Map<number, Proc>();
    private pending = new Map<number, Pending>();

    private reader(r: number): CReader {
        return this.readers.get(r) ?? { bookmark: { generation: 0, position: 0 }, got: [] };
    }

    private proc(p: number): Proc {
        return this.procs.get(p) ?? { live: false, seq: 0, entry: null, queue: 0 };
    }

    private mark(): Bookmark {
        return { generation: this.inst.gen, position: this.inst.db.mark };
    }

    /** Reader `r` reads the database. */
    private readAt(r: number, limit: number): void {
        const rd = this.reader(r);
        const [rows, bookmark] = instPage(this.inst, rd.bookmark, limit);
        this.readers.set(r, { bookmark, got: [...rd.got, ...rows] });
    }

    /** A commit that changed the instance notifies every listening process. */
    private notify(before: Inst): void {
        if (this.inst === before) {
            return;
        }
        for (const [p, c] of this.procs) {
            if (c.live) {
                this.procs.set(p, { ...c, queue: c.queue + 1 });
            }
        }
    }

    /** What a read or a statement answers before it is taken: page, next bookmark, whether cached. */
    answerOf(e: CacheEvent): [Row[], Bookmark, boolean] | undefined {
        if ("read" in e) {
            const b = this.reader(e.read.reader).bookmark;
            if (answers(this.proc(e.read.process), b)) {
                return [[], b, true];
            }
            return [...instPage(this.inst, b, e.read.limit), false];
        }
        if ("stmt" in e) {
            return [...instPage(this.inst, this.reader(e.stmt.reader).bookmark, e.stmt.limit), false];
        }
        return undefined;
    }

    step(e: CacheEvent): void {
        if ("begin" in e) {
            if (this.holder === null) {
                this.holder = { process: e.begin.process, tuples: e.begin.tuples };
            }
        } else if ("commit" in e) {
            if (this.holder !== null && this.holder.process === e.commit.process) {
                const before = this.inst;
                const db = append(this.inst.db, this.holder.tuples);
                this.holder = null;
                if (db !== this.inst.db) {
                    this.inst = { ...this.inst, db };
                }
                this.notify(before);
            }
        } else if ("abort" in e) {
            if (this.holder !== null && this.holder.process === e.abort.process) {
                this.holder = null;
            }
        } else if ("evict" in e) {
            if (this.holder === null) {
                const before = this.inst;
                this.inst = { gen: this.inst.gen + 1, db: emptyDb() };
                this.notify(before);
            }
        } else if ("remove" in e) {
            this.inst = { ...this.inst, db: { ...this.inst.db, removed: [e.remove.tuple, ...this.inst.db.removed] } };
        } else if ("done" in e) {
            this.procs.set(e.done.process, invalidate(this.proc(e.done.process)));
        } else if ("deliver" in e) {
            const c = this.proc(e.deliver.process);
            if (c.queue > 0) {
                this.procs.set(e.deliver.process, invalidate({ ...c, queue: c.queue - 1 }));
            }
        } else if ("listen" in e || "deaf" in e) {
            const p = "listen" in e ? e.listen.process : e.deaf.process;
            const c = this.proc(p);
            this.procs.set(p, { live: "listen" in e, seq: c.seq + 1, entry: null, queue: 0 });
        } else if ("token" in e) {
            this.pending.set(e.token.reader, { proc: e.token.process, seq: this.proc(e.token.process).seq, read: null });
        } else if ("stmt" in e) {
            const mark = this.mark();
            this.readAt(e.stmt.reader, e.stmt.limit);
            const q = this.pending.get(e.stmt.reader);
            if (q !== undefined) {
                this.pending.set(e.stmt.reader, { ...q, read: mark });
            }
        } else if ("offer" in e) {
            const q = this.pending.get(e.offer.reader);
            if (q !== undefined && q.read !== null) {
                this.procs.set(q.proc, offer(this.proc(q.proc), q.seq, q.read));
                this.pending.delete(e.offer.reader);
            }
        } else {
            const { process: p, reader: r, limit } = e.read;
            const c = this.proc(p);
            if (!answers(c, this.reader(r).bookmark)) {
                const mark = this.mark();
                this.readAt(r, limit);
                this.procs.set(p, offer(c, c.seq, mark));
            }
        }
    }
}
