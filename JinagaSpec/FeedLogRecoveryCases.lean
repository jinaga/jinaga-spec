import JinagaSpec.FeedLogRecovery

/-!
# Named interleavings of the feed log's crash recovery

Each case is a feed and an interleaving of saves, log work, crashes,
recoveries and re-initializations (`FeedLogRecovery.lean`). `lake exe vectors`
writes one vector per case (`vectors/feed-log-recovery/`): the feed, the
events, and what is committed at the end: the rows, the removed tuples, `m`,
and the tuples a reader may be served. Every case ends with the process live
and nothing outstanding or pending, so the generator also checks
`quiet_exact` on it: what a reader may be served is the feed's results over
the committed facts. Each case names the mutants (`recoveryMutants`,
`FeedLogMutants.lean`) it must catch.
-/
namespace JinagaSpec.FeedLog.Recovery

structure RCase where
  name : String
  description : String
  feed : Feed
  events : List Event
  /-- Labels of the mutants (`recoveryMutants`) this case must catch. -/
  catches : List String

/-- What is committed at the end: the facts, the rows, the removed tuples, and `m`;
and reader 0's bookmark and every row served to it. -/
abbrev Outcome := List Nat × List FeedLog.Row × List Nat × Nat × Nat × List FeedLog.Row

def State.outcome (s : State) : Outcome :=
  (s.facts, s.db.rows, s.db.removed, s.high, (s.readers 0).bookmark, (s.readers 0).got)

/-- The tuples a reader may be served, in position order of first holding. -/
def State.served (s : State) : List Nat :=
  (s.db.rows.map (·.tup)).filter (!s.db.removed.contains ·)

def outcome (c : RCase) : Outcome := ((init c.feed).run c.feed c.events).outcome

/-- The log work of fact `i`, start to finish. -/
def work (i : Nat) : List Event := [.generation i, .query i, .remove i, .append i]

/-- Save `k` issued, committing fact `i`, and its result back. -/
def saved (k i : Nat) : List Event := [.issue k, .save k i, .ret k]

open _root_.JinagaSpec.FeedLog.Recovery.Event in
def recoveryCases : List RCase := [
  { name := "crash-before-work"
    description := "Fact 1 is saved and its result comes back; the process dies before its log work. Recovery reruns every committed fact above m = 0, so the log gains tuple 0. Without recovery, as jinaga-server is today, the log stays ready without it."
    feed := [⟨[1], []⟩]
    events := saved 1 1 ++ [crash, fence, recover] ++ work 1 ++ [advance]
    catches := ["noRecovery"] },
  { name := "out-of-order-return"
    description := "Saves 1 and 2 are issued and commit facts 1 and 2 in that order, but save 2's result comes back first and its log work completes. m may not pass fact 1, whose save is outstanding with floor 0, though no fact pending in memory is below 2. The process dies. Recovery reruns facts 1 and 2. Advanced to the largest id it knows, or to the largest completed, m would be 2, and recovery would skip fact 1."
    feed := [⟨[1], []⟩, ⟨[2], []⟩]
    events := [issue 1, issue 2, save 1 1, save 2 2, ret 2] ++ work 2 ++ [advance, crash, fence, recover] ++
      work 1 ++ work 2 ++ [advance]
    catches := ["noFloor", "maxCompleted"] },
  { name := "out-of-order-completion"
    description := "Facts 1 and 2 are saved and both results come back; fact 2's log work completes first. m stays at 0, below pending fact 1. The process dies; recovery reruns both. Advanced to the largest completed id, m would be 2, and fact 1's tuple would be lost."
    feed := [⟨[1], []⟩, ⟨[2], []⟩]
    events := saved 1 1 ++ saved 2 2 ++ work 2 ++ [advance, crash, fence, recover] ++ work 1 ++ work 2 ++ [advance]
    catches := ["maxCompleted"] },
  { name := "mark-before-commit"
    description := "Fact 1's inverses are queried and m advances while its calls have not committed. Counted done once queried, fact 1 would be at or below m, and recovery after the crash would skip it."
    feed := [⟨[1], []⟩]
    events := saved 1 1 ++ [generation 1, query 1, advance, crash, fence, recover] ++ work 1 ++ [advance]
    catches := ["earlyMark", "noRecovery"] },
  { name := "replay-removal"
    description := "Tuple 0 holds fact 1 and is excluded by fact 2. Fact 1's work completes and m = 1. Fact 2 is saved, and the process dies before its work. Recovery reruns fact 2, removal included, so tuple 0 is removed. A recovery that replayed only appends would leave it served."
    feed := [⟨[1], [[2]]⟩]
    events := saved 1 1 ++ work 1 ++ [advance] ++ saved 2 2 ++ [crash, fence, recover] ++ work 2 ++ [advance]
    catches := ["noRemoveReplay"] },
  { name := "replay-dedupe"
    description := "Fact 1's work completes, and the process dies before m advances. Recovery reruns fact 1: its tuple already holds position 1, so the append inserts nothing. Without the unique key it would take position 2 as well, and a reader would receive it twice."
    feed := [⟨[1], []⟩]
    events := saved 1 1 ++ work 1 ++ [crash, fence, recover] ++ work 1 ++ [advance]
    catches := ["noDedup"] },
  { name := "crash-between-calls"
    description := "Tuple 0 holds fact 1 and is excluded by fact 2 (a queue item and its completion); tuple 1 holds fact 2. Fact 1's inverses are queried before fact 2 commits, so its add returns tuple 0. Fact 2's work completes, marking tuple 0 removed before its row exists (a tombstone). Fact 1's removal commits and the process dies before its append. Recovery reruns facts 1 and 2 at the current graph, where fact 1's add no longer returns tuple 0. The log ends with tuple 1 served and tuple 0 not, as in any order of the calls."
    feed := [⟨[1], [[2]]⟩, ⟨[2], []⟩]
    events := saved 1 1 ++ [generation 1, query 1] ++ saved 2 2 ++ work 2 ++ [remove 1, crash, fence, recover] ++ work 1 ++ work 2 ++ [advance]
    catches := [] },
  { name := "failed-call-retried"
    description := "Fact 1's removal commits, its append fails and rolls back. The work starts over and completes; nothing is evicted, and m advances past fact 1 only then."
    feed := [⟨[1], []⟩]
    events := saved 1 1 ++ [generation 1, query 1, remove 1, fail 1, advance] ++ work 1 ++ [advance]
    catches := ["failDone"] },
  { name := "stale-generation"
    description := "Tuple 0 holds fact 1 and is excluded by fact 2. Fact 1's inverses are queried, returning tuple 0. Fact 2's work completes. The instance is evicted and initialized again over facts 1 and 2: tuple 0 is not in the backfill. Fact 1's calls then come, of the old generation, and write nothing. Written into the new generation, as jinaga-server's calls are today, tuple 0 would be served though fact 2 excludes it."
    feed := [⟨[1], [[2]]⟩]
    events := saved 1 1 ++ [generation 1, query 1] ++ saved 2 2 ++ work 2 ++ [reinit, remove 1, append 1, advance]
    catches := ["noGeneration"] },
  { name := "reader-across-crash"
    description := "Tuple 0 holds fact 1, tuple 1 fact 2. Fact 2's work completes first, so tuple 1 takes position 1, and reader 0 reads to bookmark 1. The process dies with fact 1's work undone. Recovery reruns fact 1: tuple 0 takes position 2, above the reader's bookmark though its fact id is lower, and the reader's next read serves it."
    feed := [⟨[1], []⟩, ⟨[2], []⟩]
    events := saved 1 1 ++ saved 2 2 ++ work 2 ++ [read 0 10, crash, fence, recover] ++ work 1 ++ work 2 ++ [advance, read 0 10]
    catches := ["noRecovery"] },
  { name := "evict-at-startup"
    description := "Facts 1 and 2 are saved; fact 1's work completes, and the process dies. At startup the log is evicted and initialized again, and recovery reruns fact 2 into the new generation, where its tuple is already in the backfill, and fact 1, which m = 0 does not cover."
    feed := [⟨[1], []⟩, ⟨[2], []⟩]
    events := saved 1 1 ++ work 1 ++ saved 2 2 ++ [crash, fence, recover, reinit] ++ work 1 ++ work 2 ++ [advance]
    catches := [] },
  { name := "lost-reply"
    description := "Save 1 commits fact 1, but its reply is lost, so the process learns only that it failed. It keeps the floor and looks fact 1 up by hash, finds it, and makes it pending. Fact 2 is then saved and both are worked. Dropped without the lookup, as jinaga-server does today, save 1's floor goes, m passes fact 1 once fact 2 returns, and tuple 0 is never logged, with no crash."
    feed := [⟨[1], []⟩, ⟨[2], []⟩]
    events := [issue 1, save 1 1, lost 1] ++ saved 2 2 ++ work 1 ++ work 2 ++ [advance]
    catches := ["dropLost"] },
  { name := "failed-save"
    description := "Save 1 fails before it commits. The lookup finds nothing, and the floor is dropped; the save can no longer commit. Fact 2 is saved and worked, and m reaches 2."
    feed := [⟨[1], []⟩, ⟨[2], []⟩]
    events := [issue 1, lost 1, save 1 1] ++ saved 2 2 ++ work 2 ++ [advance]
    catches := [] },
  { name := "late-commit-fenced"
    description := "Save 1 is issued and the process dies before it commits. At startup the epoch is bumped, then recovery reads known = 0. Save 1's insert, of the old epoch, reaches the save lock only now and is refused. Admitted, it would commit fact 1 where no live process knows of it: once fact 2 returns, m passes it, and tuple 0 is never logged."
    feed := [⟨[1], []⟩, ⟨[2], []⟩]
    events := [issue 1, crash, fence, recover, save 1 1] ++ saved 2 2 ++ work 2 ++ [advance]
    catches := ["noFence"] },
  { name := "late-commit-before-fence"
    description := "Save 1 is issued and the process dies. Recovery cannot start before the fence, and save 1's insert commits fact 1 while the epoch is still its own. The fence then bumps the epoch, and recovery reads known = 1 and reruns fact 1. Reading known before the bump, recovery would miss fact 1, committed in the window between."
    feed := [⟨[1], []⟩, ⟨[2], []⟩]
    events := [issue 1, crash, recover, save 1 1, fence, recover] ++ saved 2 2 ++ work 1 ++ work 2 ++ [advance]
    catches := ["fenceAfterRead"] },
  { name := "deploy"
    description := "Facts 1 and 2 are saved, fact 1's work completes, and the process dies, before m exists. Deployment evicts the log and initializes it again over facts 1 and 2, then sets m = 2; recovery reruns nothing. Setting m without the eviction would leave fact 2's tuple out for good."
    feed := [⟨[1], []⟩, ⟨[2], []⟩]
    events := saved 1 1 ++ saved 2 2 ++ work 1 ++ [crash, deploy, fence, recover, advance]
    catches := ["deployNoEvict"] },
  { name := "generation-noted-before-reinit"
    description := "Tuple 0 holds fact 1 and is excluded by fact 2. Fact 1's work notes generation 0. Fact 2 is saved and worked, and the instance is initialized again. Fact 1's inverses are then queried, at the graph with fact 2, which is of generation 1; its calls carry generation 0 and write nothing, whatever that graph is."
    feed := [⟨[1], [[2]]⟩]
    events := saved 1 1 ++ [generation 1] ++ saved 2 2 ++ work 2 ++ [reinit, query 1, remove 1, append 1, advance]
    catches := [] }
]

end JinagaSpec.FeedLog.Recovery
