import JinagaSpec.FeedLog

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
  /-- Labels of the mutants (`feedLogMutants`, `upgradeMutants`) this case must catch. -/
  catches : List String

/-- The answers of a machine's events, in order: a read its page and next
bookmark, any other event nothing. -/
def answersOf {σ ε : Type} (init : σ) (step : σ → ε → σ) (answer : σ → ε → Option (List Row × Nat))
    (es : List ε) : List (Option (List Row × Nat)) :=
  (es.foldl (fun (out, s) e => (out ++ [answer s e], step s e)) (([] : List (Option (List Row × Nat))), init)).1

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

end JinagaSpec.FeedLog
