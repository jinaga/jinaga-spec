/-!
# A feed log appended in one transaction (jinaga-spec#158)

jinaga-server keeps, for a feed instance read often, a log of its tuples at
positions of their own (`src/postgres/feed-log.ts`). Readers page it by
position, and a page is the tuples after the reader's bookmark and at or below
the published watermark `W`. #158 appends in three transactions: reserve
positions under a lock on the instance's row, insert the tuples without the
lock, then resolve the reservation and move `W` to the largest position below
which nothing is pending. This file states the protocol that folds the three
into one, and `Proofs/FeedLog.lean` proves it safe.

## The merged protocol

One transaction, at read committed, per append:

1. `SELECT … FROM feed_log_instance WHERE … FOR UPDATE`: lock the instance's
   row. The lock is held until the transaction commits or rolls back, and a
   writer that finds it held waits, then reads the row as the holder
   committed it.
2. Leave out the tuples that already hold a position in the log (the unique
   key on the tuple). Every positioned insert into the log holds this lock, so
   the check is exact.
3. Insert the rest at `W + 1, W + 2, …`, in order.
4. Set `W` to the last position inserted.
5. Commit, which releases the lock. A rollback undoes steps 3 and 4, so it
   leaves no gap.

Since the positions of the log are `1 … W` with no gap, the next unallocated
position is `W + 1`, and the log keeps one counter, not two: `N` and the
pending reservations of #158 are not needed while every writer takes this
path.

Readers are unchanged: one statement, so one snapshot, returns the tuples
with `bookmark < position ≤ W` that are not removed, at most a page of them,
and the next bookmark (the last position of a full page, else `W`). A removal
is a transaction of its own that records the tuple removed whether or not its
row has been inserted yet (the tombstone of `feed-log.ts`).

## The model

`Db` is what is committed: `W`, the rows in commit order, and the removed
tuples. A writer's uncommitted work is invisible to every other transaction,
so the state keeps only who holds the lock and what it will append
(`holder`). Nothing else changes the rows or `W` while the lock is held, so
the positions the holder reads in step 3 are the ones it commits; `commit`
computes them then. A step whose transaction must wait (`begin` while another
writer holds the lock) does nothing: the writer is not scheduled, and tries
again in a later step.

A reader's read is two steps, `snap` and `read`, so that writers can commit
between the snapshot and the statement that reads it. `read` with no snapshot
reads the committed state as it is. An event list is an interleaving of every
writer's, remover's and reader's steps, and the theorems quantify over all of
them.

Tuples are numbers (a tuple's identity, the hashes of its facts), and so are
writers and readers.
-/
namespace JinagaSpec.FeedLog

/-- A tuple at a position of the log. -/
structure Row where
  pos : Nat
  tup : Nat
  deriving DecidableEq, Repr

/-- What is committed: the watermark `W`, the rows in commit order, and the
tuples removed. -/
structure Db where
  mark : Nat := 0
  rows : List Row := []
  removed : List Nat := []
  deriving DecidableEq, Repr

/-- Insert one tuple at the next position, unless it already holds one. -/
def Db.push (d : Db) (t : Nat) : Db :=
  if d.rows.any (·.tup == t) then d
  else { d with mark := d.mark + 1, rows := d.rows ++ [⟨d.mark + 1, t⟩] }

/-- Steps 2 to 4 of an append, as the transaction commits them. -/
def Db.append (d : Db) (ts : List Nat) : Db := ts.foldl Db.push d

/-- The rows a reader at bookmark `b` may be served, in position order (the
statement's `ORDER BY position`): after the bookmark, at or below the
watermark, not removed. -/
def Db.visible (d : Db) (b : Nat) : List Row :=
  (d.rows.filter fun r => b < r.pos && r.pos ≤ d.mark && !d.removed.contains r.tup).mergeSort
    fun x y => x.pos ≤ y.pos

/-- One page after bookmark `b`, and the next bookmark (#158 §5.5,
`pageOf` in `reservations.ts`). A full page moves the bookmark to its last
position; a short one exhausts the readable interval and moves it to `W`. -/
def Db.page (d : Db) (b limit : Nat) : List Row × Nat :=
  let rs := d.visible b
  if limit < rs.length then
    let p := rs.take limit
    (p, (p.getLast?.map (·.pos)).getD b)
  else (rs, d.mark)

/-- A reader: its bookmark, the snapshot of an open read, and every row it
has been served, in order. -/
structure Reader where
  bookmark : Nat := 0
  snap : Option Db := none
  got : List Row := []

/-- The page a read returns: of the reader's snapshot, or of `current` with
none, and the next bookmark. -/
def Reader.page (rd : Reader) (current : Db) (limit : Nat) : List Row × Nat :=
  (rd.snap.getD current).page rd.bookmark limit

/-- A read finishing: the reader takes the page and its bookmark. -/
def Reader.read (rd : Reader) (current : Db) (limit : Nat) : Reader :=
  { bookmark := (rd.page current limit).2, snap := none, got := rd.got ++ (rd.page current limit).1 }

/-- The readers, with reader `r` replaced by `rd`. -/
def setReader (rs : Nat → Reader) (r : Nat) (rd : Reader) : Nat → Reader :=
  fun q => if q = r then rd else rs q

/-- The steps of an interleaving. -/
inductive Event where
  /-- A writer locks the instance's row to append these tuples. -/
  | begin (w : Nat) (ts : List Nat)
  | commit (w : Nat)
  /-- Rollback, or the writer's connection lost: Postgres rolls back. -/
  | abort (w : Nat)
  /-- A tuple excluded (a removal transaction). -/
  | remove (t : Nat)
  /-- A reader's snapshot is taken. -/
  | snap (r : Nat)
  /-- A reader's page is read, from its snapshot. -/
  | read (r : Nat) (limit : Nat)
  deriving Repr

structure State where
  db : Db := {}
  /-- The writer holding the instance row's lock, and the tuples it appends. -/
  holder : Option (Nat × List Nat) := none
  readers : Nat → Reader := fun _ => {}

/-- Whether `w` holds the lock. -/
def State.holds (s : State) (w : Nat) : Bool :=
  s.holder.any (·.1 == w)

def State.step (s : State) : Event → State
  | .begin w ts => if s.holder.isNone then { s with holder := some (w, ts) } else s
  | .commit w =>
    match s.holder with
    | some (h, ts) => if h = w then { s with db := s.db.append ts, holder := none } else s
    | none => s
  | .abort w => if s.holds w then { s with holder := none } else s
  | .remove t => { s with db := { s.db with removed := t :: s.db.removed } }
  | .snap r => { s with readers := setReader s.readers r { s.readers r with snap := some s.db } }
  | .read r limit => { s with readers := setReader s.readers r ((s.readers r).read s.db limit) }

def State.run (s : State) (es : List Event) : State := es.foldl State.step s

/-- A state some interleaving reaches from the empty log. -/
def Reach (s : State) : Prop := ∃ es, s = ({} : State).run es

/-! ## The three-transaction protocol of #158, and the rolling upgrade

The same log appended as #158 §5 does, each of its transactions one step:
`reserve` allocates `count` positions from `N` and records them pending;
`insert` writes a reservation's tuples, skipping any already in the log (the
unique key), and records the committed outcome; `complete` and `abort`
resolve a reservation and move `W` as far as the pending ones allow. The
readers are the same, reading `log`.

`append` is the merged writer during a rolling upgrade, while writers of
#158 may still run on the same instance. Under the instance's lock it reads
`N` and `W`, and appends as the merged protocol does only when `N = W + 1`,
which holds exactly when nothing is reserved (`idle_iff`); it keeps `N` at
`W + 1`. Otherwise it refuses, and jinaga-server evicts the instance (not
modelled). A reservation stranded by a crash is drained by `complete` when
its insert committed and by `abort` when it did not.

`inv158_reach` (`Proofs/FeedLog.lean`) proves #158's invariant over every
interleaving of both kinds of writer, `merged_switch` that a state with
`N = W + 1` is one the merged protocol's theorems hold from, and
`merged_refines` that what readers see of the merged protocol, they can see
of #158. -/

/-- A reservation: its first and last position, and whether its tuples have
committed. -/
structure Reservation where
  first : Nat
  last : Nat
  committed : Bool := false
  deriving DecidableEq, Repr

structure Db158 where
  next : Nat := 1
  pending : List Reservation := []
  log : Db := {}

/-- `W = min(P) - 1`, or `N - 1` with nothing pending (#158 §4). -/
def watermark (next : Nat) (pending : List Reservation) : Nat :=
  match (pending.map (·.first)).min? with
  | some m => m - 1
  | none => next - 1

/-- Resolve the reservation at `first`, and move `W`. -/
def Db158.resolve (d : Db158) (first : Nat) : Db158 :=
  let pending := d.pending.filter (·.first != first)
  { d with pending, log := { d.log with mark := max d.log.mark (watermark d.next pending) } }

/-- Insert tuples at positions `p, p + 1, …`, one each, skipping a tuple that
already holds a row (the unique key): its position stays empty. -/
def placeRows (rows : List Row) (p : Nat) : List Nat → List Row
  | [] => rows
  | t :: ts => placeRows (if rows.any (·.tup == t) then rows else rows ++ [⟨p, t⟩]) (p + 1) ts

inductive Event158 where
  | reserve (count : Nat)
  | insert (first : Nat) (ts : List Nat)
  | complete (first : Nat)
  | abort (first : Nat)
  /-- The merged writer, in one transaction under the instance's lock. -/
  | append (ts : List Nat)
  | remove (t : Nat)
  | snap (r : Nat)
  | read (r : Nat) (limit : Nat)

structure State158 where
  db : Db158 := {}
  readers : Nat → Reader := fun _ => {}

def State158.step (s : State158) : Event158 → State158
  | .reserve c =>
    if c = 0 then s else
      let r : Reservation := { first := s.db.next, last := s.db.next + c - 1 }
      { s with db := { s.db with next := s.db.next + c, pending := s.db.pending ++ [r] } }
  | .insert first ts =>
    if s.db.pending.any fun r => r.first == first && !r.committed && r.last + 1 == first + ts.length then
      let log := { s.db.log with rows := placeRows s.db.log.rows first ts }
      let pending := s.db.pending.map fun r => if r.first == first then { r with committed := true } else r
      { s with db := { s.db with log := log, pending := pending } }
    else s
  | .complete first =>
    if s.db.pending.any fun r => r.first == first && r.committed then { s with db := s.db.resolve first } else s
  | .abort first =>
    if s.db.pending.any fun r => r.first == first && !r.committed then { s with db := s.db.resolve first } else s
  | .append ts =>
    if s.db.next = s.db.log.mark + 1 then
      let log := s.db.log.append ts
      { s with db := { s.db with next := log.mark + 1, log } }
    else s
  | .remove t => { s with db := { s.db with log := { s.db.log with removed := t :: s.db.log.removed } } }
  | .snap r => { s with readers := setReader s.readers r { s.readers r with snap := some s.db.log } }
  | .read r limit => { s with readers := setReader s.readers r ((s.readers r).read s.db.log limit) }

def State158.run (s : State158) (es : List Event158) : State158 := es.foldl State158.step s

/-- The merged protocol's state a #158 state is, once nothing is reserved. -/
def State158.merged (s : State158) : State := { db := s.db.log, readers := s.readers }

/-! ## Lock order

A save can append to several instances, and other transactions lock several
rows too. The rows locked are of two tables, ranked in one order: instance
rows by `instance_id`, then tuple rows by `(instance_id, hashes)`. A lock is
a number, its rank in that order. A transaction is ordered when it waits for
a lock only while holding locks before it; `ordered_no_cycle` shows that then
no transactions wait for one another in a cycle.

The merged append is ordered: it locks its instance rows in `instance_id`
order, then inserts tuples in `(instance_id, hashes)` order. So is a removal,
which inserts its tombstones in `(instance_id, hashes)` order and locks no
instance row. jinaga-server's eviction at `8fec256` (`evictWhere`) is not: it
marks instance rows evicted with one `UPDATE` and deletes their tuples with
one `DELETE`, each in scan order. It must lock the instance rows with
`SELECT … ORDER BY instance_id FOR UPDATE` before the `UPDATE`, and the tuple
rows with `SELECT … ORDER BY instance_id, hashes FOR UPDATE` before the
`DELETE`. -/

/-- A transaction's locks: those it holds, and the one it waits for. -/
structure Locks where
  held : List Nat
  waits : Nat

/-- It took its locks in order: each it holds comes before the one it waits for. -/
def Locks.Ordered (t : Locks) : Prop := ∀ l ∈ t.held, l < t.waits

/-- `t` waits for a lock `u` holds. -/
def Locks.WaitsFor (t u : Locks) : Prop := t.waits ∈ u.held

end JinagaSpec.FeedLog
