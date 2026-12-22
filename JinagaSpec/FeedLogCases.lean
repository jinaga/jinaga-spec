import JinagaSpec.FeedLogCache

/-!
# Named interleavings of the merged feed-log append (jinaga-spec#158)

Each case is an interleaving of writers, removals and readers on one feed
log (`FeedLog.lean`). `lake exe vectors` writes one vector per case
(`vectors/feed-log/`): the events, and for each `read` the page it returns and
the bookmark it moves to. Each case names the mutants of the protocol
(`feedLogMutants`, `FeedLogMutants.lean`) it must catch, and the generator
refuses a case that does not catch them, or a set of cases that leaves a
mutant uncaught.
-/
namespace JinagaSpec.FeedLog

/-- A named interleaving of events `ε`: those of the merged protocol
(`Event`) or of the rolling upgrade (`Event158`). -/
structure Case (ε : Type) where
  name : String
  description : String
  source : String := "jinaga-spec#158"
  events : List ε
  /-- Labels of the mutants (`feedLogMutants`, `upgradeMutants`,
  `cacheMutants`) this case must catch. -/
  catches : List String

/-- The answers of a machine's events, in order: a read its page and next
bookmark, any other event nothing. -/
def answersOf {σ ε α : Type} (init : σ) (step : σ → ε → σ) (answer : σ → ε → Option α)
    (es : List ε) : List (Option α) :=
  (es.foldl (fun (out, s) e => (out ++ [answer s e], step s e)) (([] : List (Option α)), init)).1

def State.answer (s : State) : Event → Option (List Row × Nat)
  | .read r limit => some ((s.readers r).page s.db limit)
  | _ => none

def State158.answer (s : State158) : Event158 → Option (List Row × Nat)
  | .read r limit => some ((s.readers r).page s.db.log limit)
  | _ => none

def answers : List Event → List (Option (List Row × Nat)) := answersOf {} State.step State.answer

def answers158 : List Event158 → List (Option (List Row × Nat)) := answersOf {} State158.step State158.answer

open Event in
def cases : List (Case Event) := [
  { name := "commit-order"
    description := "Writer 1 locks to append tuple 1, writer 2 tries to append tuple 2 and waits, and its commit does nothing. A reader reads, writer 1 commits, writer 2 locks and commits, and the reader reads both, in commit order. With positions allocated outside the lock, writer 2's tuple commits first, above writer 1's position, and the reader's bookmark passes writer 1's tuple before it commits (jinaga-server#203)."
    events := [begin 1 [1], begin 2 [2], commit 2, read 0 10, commit 1, begin 2 [2], commit 2, read 0 10]
    catches := ["sequence"] },
  { name := "publish-at-begin"
    description := "A writer locks to append tuple 1, a reader reads while the transaction is open, the writer commits, and the reader reads again. Publishing the watermark before the tuples commit moves the reader's bookmark past a position whose tuple it never receives."
    events := [begin 1 [1], read 0 10, commit 1, read 0 10]
    catches := ["publishAtBegin"] },
  { name := "unlock-before-commit"
    description := "Writer 1 locks to append tuple 1 and writer 2 to append tuple 2 while writer 1's transaction is open; both commit; a reader reads one row at a time. Released before commit, the lock lets writer 2 read the watermark writer 1 has not committed, so both tuples take position 1, and the reader's second read skips one."
    events := [begin 1 [1], begin 2 [2], commit 1, commit 2, begin 2 [2], commit 2, read 0 1, read 0 1, read 0 1]
    catches := ["unlockBeforeCommit"] },
  { name := "abort-leaves-no-gap"
    description := "A writer locks to append tuple 1 and rolls back; another appends tuple 2, which takes position 1. A position allocated from a sequence is not rolled back, so tuple 2 takes position 2 and position 1 stays a permanent gap."
    events := [begin 1 [1], abort 1, begin 2 [2], commit 2, read 0 10]
    catches := ["sequence"] },
  { name := "snapshot"
    description := "A reader's snapshot is taken, a writer appends tuple 1 and commits, the reader's page is read from the snapshot, and it reads again. Read in two statements, rows first and then the watermark, the page has no rows and the bookmark moves past tuple 1."
    events := [snap 0, begin 1 [1], commit 1, read 0 10, read 0 10]
    catches := ["twoStatements"] },
  { name := "appended-twice"
    description := "The backfill of an initializing log and a writer both append tuple 1 (feed-log.ts, initialize). The unique key keeps one, so the reader receives it once; a second append of the same tuple in one batch is skipped too."
    events := [begin 1 [1, 2], commit 1, begin 2 [1, 3, 3], commit 2, read 0 10]
    catches := ["noDedup"] },
  { name := "remove-before-insert"
    description := "A save that excludes tuple 1 removes it before the save that completes it appends it. The removal is recorded whether or not the row exists, so the row is inserted removed and no reader receives it; tuple 2 still takes position 2."
    events := [remove 1, begin 1 [1, 2], commit 1, read 0 10]
    catches := ["noTombstone"] },
  { name := "remove-after-read"
    description := "A reader receives tuples 1 and 2; tuple 1 is then removed, and tuple 3 appended. The reader's next read returns tuple 3 only, and a new reader receives tuples 2 and 3: removal changes no position."
    events := [begin 1 [1, 2], commit 1, read 0 10, remove 1, begin 1 [3], commit 1, read 0 10, read 1 10]
    catches := [] },
  { name := "pages"
    description := "Five tuples appended by two writers in turn, read two at a time while a third writer's transaction is open. A full page moves the bookmark to its last position, a short one to the watermark."
    events := [begin 1 [1, 2, 3], commit 1, begin 2 [4, 5], commit 2, begin 3 [6], read 0 2, read 0 2, read 0 2, commit 3, read 0 2]
    catches := [] }
]

open Event158 in
/-- Interleavings of the rolling upgrade: #158's writers and the merged
writer on one instance (`State158.step`). Written to `vectors/feed-log-upgrade/`. -/
def upgradeCases : List (Case Event158) := [
  { name := "stranded-reservation"
    description := "Tuples 1 to 4 are reserved, inserted and completed, so W = 4, and a reader reads them. Tuples 5 and 6 are reserved and inserted, and the writer dies before it resolves: N = 7, and positions 5 and 6 hold committed rows above W. The merged writer, asked to append tuple 9, finds N ≠ W + 1 and refuses (jinaga-server evicts). Appended at W + 1 instead, tuple 9 would take position 5 beside tuple 5, and a reader reading one row would move its bookmark to 5 past tuple 9 for good. Completing the stranded reservation drains it: W = 6 = N - 1, and the merged writer appends tuple 9 at 7."
    events := [reserve 4, insert 1 [1, 2, 3, 4], complete 1, read 0 10, reserve 2, insert 5 [5, 6], append [9],
      read 0 1, complete 5, read 0 10, append [9], read 0 10]
    catches := ["unguarded"] },
  { name := "rolling-upgrade"
    description := "The merged writer appends tuples 1 and 2. A writer of #158 reserves positions 3 and 4, so the merged writer refuses tuple 3; the reservation is aborted, leaving positions 3 and 4 empty below W = 4, and the merged writer appends tuple 3 at 5. Another writer of #158 reserves position 6 and inserts tuple 4; a reader reads to W = 5; the reservation completes, and the merged writer appends tuples 4 and 5, of which only 5 is new, at 7."
    events := [append [1, 2], reserve 2, append [3], abort 3, append [3], reserve 1, insert 6 [4], read 0 10,
      complete 6, append [4, 5], read 0 10]
    catches := [] }
]

/-- What a read answers with a watermark cache: its page, its next bookmark,
and whether the cache answered it. A statement's page is the database's. -/
def CState.answer (s : CState) : CEvent → Option (List Row × Bookmark × Bool)
  | .read p r limit =>
    let b := (s.base.readers r).bookmark
    if (s.procs p).answers b then some ([], b, true)
    else let x := s.base.inst.page b limit; some (x.1, x.2, false)
  | .stmt r limit => let x := s.base.inst.page (s.base.readers r).bookmark limit; some (x.1, x.2, false)
  | _ => none

def cacheAnswers : List CEvent → List (Option (List Row × Bookmark × Bool)) :=
  answersOf {} CState.step CState.answer

open CEvent in
/-- Interleavings of the watermark cache (`CState.step`): process 0 serves
the readers, process 1 is another process writing. Written to
`vectors/feed-log-cache/`. -/
def cacheCases : List (Case CEvent) := [
  { name := "delayed-until-delivered"
    source := "jinaga-server watermark-cache.ts"
    description := "Process 1 appends tuples 1 and 2, and its notification reaches process 0. Reader 0 reads them from the database, and process 0 caches watermark 2; the reader's next read is answered from the cache. Process 1 appends tuple 3; until its notification reaches process 0 the cache still answers, with no tuples and the bookmark unchanged (a delay, not a skip). Once it arrives, the next read goes to the database and returns tuple 3."
    events := [listen 0, begin 1 [1, 2], commit 1, done 1, deliver 0, read 0 0 10, read 0 0 10,
      begin 1 [3], commit 1, done 1, read 0 0 10, deliver 0, read 0 0 10]
    catches := [] },
  { name := "own-write"
    source := "jinaga-server watermark-cache.ts"
    description := "Process 0 caches watermark 0 and appends tuple 1 itself. A read between its commit and the return of its save may still be answered from the cache; once the save returns, the next read goes to the database and returns tuple 1, though the notification has not reached process 0's listener."
    events := [listen 0, read 0 0 10, begin 0 [1], commit 0, read 0 0 10, done 0, read 0 0 10]
    catches := [] },
  { name := "cache-below-bookmark"
    source := "jinaga-server watermark-cache.ts"
    description := "Reader 0 reads tuples 1 and 2, and process 0 caches watermark 2. Reader 1, at the start of the log, reads: the cache does not answer a bookmark below its watermark, and the reader receives tuples 1 and 2. A cache that answered with its watermark as the bookmark would move reader 1 past both."
    events := [listen 0, begin 1 [1, 2], commit 1, done 1, deliver 0, read 0 0 10, read 0 1 10]
    catches := ["advanceBookmark"] },
  { name := "refill-after-notification"
    source := "jinaga-server watermark-cache.ts"
    description := "Reader 0's read takes its token and reads watermark 0. Process 1 appends tuple 1, and its notification reaches process 0 before the read returns, so the read's offer of watermark 0 is refused. Reader 0 reads again, from the database, and receives tuple 1. Without the token, the stale watermark is cached after the notification that should have dropped it, and the read is answered empty until some later notification."
    events := [listen 0, token 0 0, stmt 0 10, begin 1 [1], commit 1, done 1, deliver 0, offer 0, read 0 0 10]
    catches := ["noToken"] },
  { name := "invalidate-after-commit"
    source := "jinaga-server watermark-cache.ts"
    description := "Process 0 locks to append tuple 1, reader 0 reads watermark 0 while the transaction is open, and process 0 caches it; the append commits and its save returns. The next read goes to the database and returns tuple 1. Invalidated before the commit instead, the cache keeps the watermark read in between, and the read is answered empty after the save has returned, until the notification reaches process 0's own listener."
    events := [listen 0, begin 0 [1], read 0 0 10, commit 0, done 0, read 0 0 10]
    catches := ["invalidateBeforeCommit"] },
  { name := "listener-down"
    source := "jinaga-server watermark-cache.ts"
    description := "Process 0 caches watermark 1. Its listening connection drops, process 1 appends tuple 2, and the notification is lost; the connection comes back. The cache was dropped with the connection, so reader 0's next read goes to the database and returns tuple 2. A cache kept while the listener was down answers that read empty, and keeps answering until some unrelated notification."
    events := [listen 0, begin 1 [1], commit 1, done 1, deliver 0, read 0 0 10, deaf 0,
      begin 1 [2], commit 1, done 1, listen 0, read 0 0 10]
    catches := ["keepWhileDeaf"] },
  { name := "generation"
    source := "jinaga-server watermark-cache.ts"
    description := "Reader 0 reads tuples 1 and 2 of generation 0. Process 1 evicts and re-initializes the log, which appends tuple 5 at generation 1, position 1, and both notifications reach process 0. Reader 1 reads from generation 0's start, restarts at generation 1, receives tuple 5, and process 0 caches generation 1, watermark 1. Reader 0's bookmark, generation 0 at 2, is past that watermark, but of another generation: the cache does not answer it, and the reader restarts and receives tuple 5."
    events := [listen 0, begin 1 [1, 2], commit 1, done 1, deliver 0, read 0 0 10, evict 1, done 1,
      begin 1 [5], commit 1, done 1, deliver 0, deliver 0, read 0 1 10, read 0 0 10]
    catches := ["answerAcrossGeneration"] },
  { name := "refill-keeps-higher"
    source := "jinaga-server watermark-cache.ts"
    description := "Reader 0's read takes its token and reads tuple 1 at watermark 1. Process 1 appends tuple 2, whose notification has not reached process 0. Reader 1 reads from the database and process 0 caches watermark 2; then reader 0's read returns and offers watermark 1, and the cache keeps 2. Reader 0's next read, from position 1, goes to the database and returns tuple 2. A cache that took the lower offer would answer it empty until the notification arrives."
    events := [listen 0, begin 1 [1], commit 1, done 1, deliver 0, token 0 0, stmt 0 10, begin 1 [2], commit 1,
      done 1, read 0 1 10, offer 0, read 0 0 10]
    catches := ["lowerOnRefill"] }
]

end JinagaSpec.FeedLog
