import JinagaSpec.FeedLog

/-!
# A per-process watermark cache in front of the feed log

jinaga-server answers a caught-up read of a feed log from a cache of the
log's published watermark, kept in each process, without a database
connection (`src/feeds/feed-log/watermark-cache.ts`, used by
`src/postgres/feed-log.ts`). This file states that protocol over one log
instance, and `Proofs/FeedLogCache.lean` proves it.

## The protocol

Each process keeps, for the instance, at most one entry `(g, w)`: a
generation and a watermark read from a committed snapshot of the instance.

1. *Answer.* A read from bookmark `(g, p)` with an entry `(g, w)` and
   `p ≥ w` returns no tuples and the bookmark `(g, p)` unchanged, with no
   database access. Otherwise it reads the database as `FeedLog.lean`'s
   readers do (one statement), from position `p` if the log is still of
   generation `g` and from 0 if not.
2. *Token.* A read that goes to the database takes a token (the process's
   count of invalidations) before its statement, and offers the generation
   and watermark its statement read once it returns. The offer is refused if
   the process invalidated since the token, or is not listening. An offer of
   the entry's generation and a lower watermark keeps the entry.
3. *Own writes.* An append or an eviction in this process invalidates (drops
   the entry and counts an invalidation) after its transaction commits and
   before its save returns (`done`).
4. *Other writes.* Every transaction that moves the instance's watermark or
   generation sends a notification as it commits. Each listening process
   receives them in commit order, after an arbitrary delay (`deliver`), and
   invalidates on each.
5. *The listener.* A process keeps an entry only while its listening
   connection is up. When it comes up (`listen`) and when it drops (`deaf`),
   the process drops its entry and counts an invalidation, so that no read
   begun before can refill it; while it is down the notifications sent to it
   are lost.

Eviction and re-initialization are one transaction (`evict`): the
generation moves on, the log starts empty, and the backfill appends as any
writer does. jinaga-server's evicted and initializing states, in which
reads go to the fallback, are not modelled.

## The model

`Base` is the log without the cache: what is committed, the writer holding
the instance's lock, and the readers, each with a bookmark of a generation
and every row it has been served. Every read reads the database. `CState`
is the same log with a cache in each process: `Base` plus each process's
`Proc` and each reader's open read (`Pending`). An event list is an
interleaving of the writers', the readers' and the listeners' steps, and the
theorems quantify over all of them.

`Proc.queue` and `Proc.floor` are ghosts: jinaga-server's notification
names the instance, not the mark its commit left, and no process records a
floor. The proofs read them; no step's behavior depends on them.

jinaga-server keeps one entry per instance, an invalidation count per
instance and an epoch for the whole cache. With one instance these are one
count: a refusal by epoch is a refusal by count (`listen` and `deaf`
count an invalidation), and its `prune` only refuses more offers.
-/
namespace JinagaSpec.FeedLog

/-- A log bookmark: a generation of the instance and a position in it. Also
an instance's mark (its generation and watermark), and a cache entry. -/
structure Bookmark where
  gen : Nat := 0
  pos : Nat := 0
  deriving DecidableEq, Repr

/-- Generation first, then position. -/
instance : LE Bookmark := ⟨fun a b => a.gen < b.gen ∨ a.gen = b.gen ∧ a.pos ≤ b.pos⟩

instance (a b : Bookmark) : Decidable (a ≤ b) := inferInstanceAs (Decidable (_ ∨ _))

/-- A committed instance: its generation and its log. -/
structure Inst where
  gen : Nat := 0
  db : Db := {}
  deriving DecidableEq

/-- The instance's generation and watermark. -/
def Inst.mark (v : Inst) : Bookmark := ⟨v.gen, v.db.mark⟩

/-- A read of `v` from bookmark `b`: from `b`'s position if `b` is of `v`'s
generation, else from the start (`readLog`: "a position of another
generation means nothing here"). -/
def Inst.page (v : Inst) (b : Bookmark) (limit : Nat) : List Row × Bookmark :=
  let p := v.db.page (if b.gen = v.gen then b.pos else 0) limit
  (p.1, ⟨v.gen, p.2⟩)

/-- A reader: its bookmark, and every row it has been served, in order. -/
structure CReader where
  bookmark : Bookmark := {}
  got : List Row := []

/-- The steps of an interleaving. Writers and listeners are processes. -/
inductive CEvent where
  /-- Process `p`'s append locks the instance's row. -/
  | begin (p : Nat) (ts : List Nat)
  /-- It commits, and notifies. -/
  | commit (p : Nat)
  | abort (p : Nat)
  /-- Process `p` evicts and re-initializes the instance in one transaction,
  which waits for the lock, and notifies. -/
  | evict (p : Nat)
  | remove (t : Nat)
  /-- Process `p`'s save returns: it invalidates after its commits. -/
  | done (p : Nat)
  /-- The oldest notification sent to process `p` reaches its listener. -/
  | deliver (p : Nat)
  /-- Process `p`'s listening connection comes up. -/
  | listen (p : Nat)
  /-- It drops. -/
  | deaf (p : Nat)
  /-- Reader `r`'s read in process `p` missed the cache, and takes a token. -/
  | token (p r : Nat)
  /-- Its statement reads the database. -/
  | stmt (r limit : Nat)
  /-- It returns, and offers what it read. -/
  | offer (r : Nat)
  /-- A whole read of reader `r` in process `p`: answered by the cache, or a
  token, a statement and an offer with nothing between them. -/
  | read (p r limit : Nat)
  deriving Repr

/-- The log without the cache. -/
structure Base where
  inst : Inst := {}
  /-- The process holding the instance row's lock, and the tuples it appends. -/
  holder : Option (Nat × List Nat) := none
  readers : Nat → CReader := fun _ => {}

/-- Reader `r` reads the database. -/
def Base.readAt (b : Base) (r limit : Nat) : Base :=
  let rd := b.readers r
  let p := b.inst.page rd.bookmark limit
  { b with readers := setAt b.readers r { bookmark := p.2, got := rd.got ++ p.1 } }

/-- A step of the log without the cache: every read reads the database, and
the cache's own steps change nothing. -/
def Base.step (b : Base) : CEvent → Base
  | .begin p ts => if b.holder.isNone then { b with holder := some (p, ts) } else b
  | .commit p =>
    match b.holder with
    | some (h, ts) => if h = p then { b with inst := { b.inst with db := b.inst.db.append ts }, holder := none } else b
    | none => b
  | .abort p => if b.holder.any (·.1 == p) then { b with holder := none } else b
  | .evict _ => if b.holder.isNone then { b with inst := { gen := b.inst.gen + 1 } } else b
  | .remove t => { b with inst := { b.inst with db := { b.inst.db with removed := t :: b.inst.db.removed } } }
  | .stmt r limit | .read _ r limit => b.readAt r limit
  | _ => b

def Base.run (b : Base) (es : List CEvent) : Base := es.foldl Base.step b

/-- One process's cache. -/
structure Proc where
  /-- Its listening connection is up. -/
  live : Bool := false
  /-- Its invalidations so far: a read's token. -/
  seq : Nat := 0
  entry : Option Bookmark := none
  /-- Ghost: the notifications sent to its listener and not yet delivered,
  oldest first, each the mark its commit left. -/
  queue : List Bookmark := []
  /-- Ghost: the committed mark at its latest invalidation. -/
  floor : Bookmark := {}

/-- Whether the cache answers a read from `b`, with no tuples and `b`. -/
def Proc.answers (c : Proc) (b : Bookmark) : Bool :=
  c.live && c.entry.any fun e => e.gen == b.gen && e.pos ≤ b.pos

/-- Drop the entry, and refuse the offers of reads begun before now. -/
def Proc.invalidate (c : Proc) (cur : Bookmark) : Proc :=
  { c with seq := c.seq + 1, entry := none, floor := cur }

/-- What a read with token `t` read, offered: refused if the process
invalidated since `t` or is not listening; within a generation, the entry
keeps the higher watermark. -/
def Proc.offer (c : Proc) (t : Nat) (m : Bookmark) : Proc :=
  if c.live && t == c.seq then
    { c with entry := some (match c.entry with
      | some e => if e.gen = m.gen && m.pos ≤ e.pos then e else m
      | none => m) }
  else c

/-- A reader's open read: its process, its token, and the mark its statement
read. -/
structure Pending where
  proc : Nat
  seq : Nat
  read : Option Bookmark := none

structure CState where
  base : Base := {}
  procs : Nat → Proc := fun _ => {}
  pending : Nat → Option Pending := fun _ => none

/-- The committed mark. -/
def CState.cur (s : CState) : Bookmark := s.base.inst.mark

/-- A commit: if it changed the instance, every listening process is sent a
notification. -/
def CState.commits (s : CState) (e : CEvent) : CState :=
  let b := s.base.step e
  { s with
    base := b
    procs := if b.inst = s.base.inst then s.procs else fun q =>
      if (s.procs q).live then { s.procs q with queue := (s.procs q).queue ++ [b.inst.mark] } else s.procs q }

def CState.step (s : CState) (e : CEvent) : CState :=
  match e with
  | .commit _ | .evict _ => s.commits e
  | .done p => { s with procs := setAt s.procs p ((s.procs p).invalidate s.cur) }
  | .deliver p =>
    match (s.procs p).queue with
    | [] => s
    | _ :: q => { s with procs := setAt s.procs p ({ s.procs p with queue := q }.invalidate s.cur) }
  | .listen p =>
    let c := s.procs p
    { s with procs := setAt s.procs p { c with live := true, seq := c.seq + 1, entry := none, queue := [] } }
  | .deaf p =>
    let c := s.procs p
    { s with procs := setAt s.procs p { c with live := false, seq := c.seq + 1, entry := none, queue := [] } }
  | .token p r => { s with pending := setAt s.pending r (some ⟨p, (s.procs p).seq, none⟩) }
  | .stmt r _ =>
    { s with base := s.base.step e, pending := setAt s.pending r ((s.pending r).map fun x => { x with read := some s.cur }) }
  | .offer r =>
    match s.pending r with
    | some ⟨p, t, some m⟩ => { s with procs := setAt s.procs p ((s.procs p).offer t m), pending := setAt s.pending r none }
    | _ => s
  | .read p r _ =>
    if (s.procs p).answers (s.base.readers r).bookmark then s
    else { s with base := s.base.step e, procs := setAt s.procs p ((s.procs p).offer (s.procs p).seq s.cur) }
  | _ => { s with base := s.base.step e }

def CState.run (s : CState) (es : List CEvent) : CState := es.foldl CState.step s

/-- A state some interleaving reaches from the empty log. -/
def CReach (s : CState) : Prop := ∃ es, s = ({} : CState).run es

/-- `es'` is `es` with some whole reads left out. -/
inductive Skips : List CEvent → List CEvent → Prop where
  | nil : Skips [] []
  | keep (e : CEvent) {es es'} : Skips es es' → Skips (e :: es) (e :: es')
  | skip (p r limit : Nat) {es es'} : Skips es es' → Skips (.read p r limit :: es) es'

end JinagaSpec.FeedLog
