# jinaga-spec

A formal specification of Jinaga's specification language and the algorithms
that transform it, with machine-checked proofs that they are correct, and
conformance vectors that any implementation can run.

Plain-language explainers, with step-through examples of each check, property
and library error, are published at <https://jinaga.github.io/jinaga-spec/>
(sources in [`explainers/`](explainers/)).

Two algorithms are covered end to end:

- **The split** (`splitBeforeFirstSuccessor`), which cuts an authorization rule
  into a head that runs on the in-memory graph and a tail that runs on the store.
  `split_correct` proves it keeps the rule's meaning.
- **The inverse algorithm** (`candidates`), which says which results of a
  subscription a batch of new facts might have changed. `stream_correct` proves
  that a stream which re-checks those candidates after every batch holds exactly
  the specification's results. Its exact variant (`changes`) strengthens each
  inverse so that it reports adds and removes with no re-check, and
  `exact_stream_correct` proves a stream that applies them exact, when the
  projection names every top-level unknown.

A third:

- **Feeds** (`buildFeeds`), which a replica pages by bookmark to learn the facts
  a specification reads: chapter 12's ordinary, excluding and restoring feeds,
  each positive one extended with the feeds of the projection's child
  specifications, derived from three requirements, each proved. A child
  specification is a specification whose matches go on from its parent's, so
  every requirement holds of a specification's feeds because it holds of each
  of its descendants' (`mem_buildFeeds`). A replica holding what they deliver
  reads what the replicator reads, the child specifications' results included
  at every depth (`feeds_cover`), and every replica that holds the givens
  reads a result from each solution (`reads_of_solution`). A tuple is never
  inserted behind a bookmark (`feed_antitone`). And a new client is not sent
  the details of an entity whose exclusion nothing has cancelled, a child
  specification's facts about it included (`feeds_defer`). No feeds do better:
  any that are consistent and append-only send, on some graph, the details of
  an entity whose one delete stands (`exact_deferral_impossible`). Paging by bookmark loses nothing while the graph grows,
  provided ids increase in commit order (`Cursor.lean`;
  jinaga/jinaga-server#203), and a replica that saves a page's facts before
  its bookmark is caught up at every point between (`Caught.mono`). So a replica that pages every feed to an empty
  page converges (`feed_converges`). A specification one of whose feeds would
  be a product of two chains, or joined only through a negative condition, is
  refused (`isConnectedDeep`).

**Status.** It began as a spike to find out whether this approach keeps the
definitions readable, the proofs tractable, and the ports checkable. It does,
and the libraries now port from it:

- **`jinaga.js`** runs the proven inverse algorithm
  (`src/specification/inverse-candidates.ts`) and refuses ill-formed
  specifications where they enter.
- **`jinaga.net`** has ported both (`InverseCandidates.cs`,
  `WellFormedSpecification.cs`), and runs a pinned copy of the vectors in its
  tests.

## What is here

| | |
|---|---|
| `JinagaSpec/Syntax.lean`, `Semantics.lean`, `Split.lean` | The definitions: the language, what it means over a fact graph (`evaluate`, and `read`, what a replica reads), and the shared plumbing a split's result evaluates through. Written to be read next to the TypeScript. |
| `JinagaSpec/WellFormed.lean` | `isWellFormed`: an executable check of the preconditions every theorem assumes, proved to agree with `WellFormed`. |
| `JinagaSpec/Hoist.lean` | `splitBeforeFirstSuccessor`: the split. Reaches into existential conditions at any depth, hoisting a predecessor walk into the head wherever doing so is sound. |
| `JinagaSpec/Store.lean` | The graph a rule runs on while its fact is under authorization, and the boundary `tailReadsGiven` decides. |
| `JinagaSpec/Candidates.lean`, `Reorder.lean` | `candidates`: the inverses of a specification, each reordered to start at the new fact. |
| `JinagaSpec/Exact.lean` | `changes`: the exact inverses, which report adds and removes from one read each, and a stream that applies them. |
| `JinagaSpec/Feeds.lean`, `Cursor.lean` | `buildFeeds`: the ordinary, excluding and restoring feeds of a specification, and what they deliver; `dependentFeeds`: the same with each excluding feed cut at what its condition depends on (jinaga-spec#156); `ownFeeds`: cut at what each condition's own paths need (`Cut.ownFeed`, jinaga-spec#165 T16, a candidate, not production); paging a feed by bookmark, as jinaga-server does. |
| `JinagaSpec/FeedLog.lean`, `FeedLogCases.lean` | A feed instance's log appended in one transaction that holds the instance row's lock to commit (jinaga-spec#158), its readers paging by position, and #158's three-transaction append beside it. `Proofs/FeedLog.lean` proves the merged append safe over every interleaving (positions `1 … W` with no gap, no late publication, every row at or below a bookmark served, `delivered`), a behavior of the three transactions (`merged_refines`), and free of lock cycles under one lock order. |
| `JinagaSpec/FeedLogRecovery.lean`, `FeedLogRecoveryCases.lean` | Crash recovery for the feed log: a durable high-water mark `m`, advanced to the least of the facts known committed, every outstanding save's floor and every pending fact less one; a failed save's facts are looked up before its floor is dropped; at startup an epoch fence refuses a dead process's late inserts, then every committed fact above `m` is rerun through the same calls, each writing only the generation it noted before its queries. `Proofs/FeedLogRecovery.lean` proves, over every interleaving of saves, out-of-order returns and completions, lost replies, failed calls, crashes, late commits, recoveries, re-initializations and deployment, that a quiet log serves exactly the feed's results over the committed facts (`quiet_exact`), `m`'s meaning (`high_safe`), the merged append's invariants (`reach_log`), delivery to every reader across a crash (`recovered_delivered`), the fence (`admitted_awaited`) and an advance computed early (`early_advance`). |
| `JinagaSpec/FeedLogCache.lean` | A per-process cache of the log's watermark (jinaga-server's `watermark-cache.ts`): a caught-up read answered with no tuples and its bookmark unchanged, refilled by reads that took a token, invalidated after the process's own commits, on each notification, and with the listener. `Proofs/FeedLogCache.lean` proves the readers end as without the cache, the answered reads left out (`stutters`), and bounds the delay by the save's return or the notification's delivery (`done_fresh`, `deliver_fresh`, `stale_in_flight`). |
| `JinagaSpec/Proofs/DependentWalk.lean`, `DependentRel.lean`, `DependentNeeded.lean`, `DependentUnit.lean`, `Dependent.lean`, `DependentFeeds.lean` | The dependent cut does not depend on the writing (jinaga-spec#156): every writing apart that reorders a read's matches and conditions has related `dependentFeeds` (`dependentFeeds_reorders`) and the same keys (`dependentReadKeys_reorders`), and so has the own-paths cut (T17: `ownFeeds_reorders`, `ownReadKeys_reorders`), both from `cutFeeds_reorders`, where an excluding feed's seed stands in for its unit (`needed_seedOf_corr`); `Specification.isReorderOf` decides the writing relation. `DependentFeeds.lean` also proves every dependent feed of a read apart canonical (`dependentFeeds_canonical`), each binding a label once (`dependentFeeds_nodup`), and the forms renamed first (`docs/tiers.md`, T9). |
| `JinagaSpec/Proofs/DependentCover.lean` | The dependent cut serves the read (`docs/tiers.md`, T8): a replica holding what `dependentFeeds` delivers reads the read, under `feeds_cover`'s hypotheses (`dependentFeeds_cover`, through `cutInv_cut`: each excluding feed keeps what its condition names, `LevelCtx.unitBy`), and every dependent feed of a tier apart is joined (`tierBy_dependent_linked`); with `Dependent.lean`'s `Deep`, each dependent feed keeps some of a written feed (`cut_partner`). The same for the own-paths cut (T16): `ownFeeds_cover`, `tierBy_own_linked`, and in `DependentFeeds.lean` `ownFeeds_canonical`, `ownFeeds_nodup`. Not proved: relabel and legal (`buildFeeds_relabel`/`_legal` for this cut); theorem 5 is T12's, the page T11's. |
| `JinagaSpec/Proofs/DependentDefer.lean` | The dependent cut defers what depends on an excluded entity (`docs/tiers.md`, T10): a dependent feed that binds a label of a match needing `m`, directly or through others, passes `m`'s negative conditions (`dependentFeeds_defer`, and `dependentFeeds_defer_renamed`). For a hosted read (each condition's first match joins the match it is written on, `isHostedDeep`; a tier's read is one) with only the givens bound, `feeds_defer`'s positional statement holds too (`dependentFeeds_defer_hosted`, `dependentFeeds_defer_tier`); for a read that is not hosted, or with another label bound, it can fail (vectors `dependent-positional-deferral`, `dependent-positional-deferral-bound`). Both statements come from generic ones (`cutFeeds_keeps`, `cutFeeds_defer_hosted`) that the own-paths cut reads too (T17): an own feed that binds a label of `m` and of a later match passes `m`'s conditions (`ownFeeds_defer`), and the hosted positional form holds (`ownFeeds_defer_hosted`, `ownFeeds_defer_tier`). The dependency form fails for the own cut (vector `own-defer-through-a-sibling-condition`), and the own cut sends the facts of a match needing an excluded one only through a negative condition, hosted or not, which the dependent cut withholds (vector `own-defer-hosted-deleted-folder`). The maintainer decided that withholding the details of an excluded entity is a requirement, so the own cut stays a candidate, not fit to switch; its generic proofs remain. |
| `JinagaSpec/Proofs/Monotone.lean` | Convergence, the first of the user's priorities for feeds (`docs/status.md`, T18): monotone cover (`MonotoneCover`), a replica holding what the feeds delivered on any earlier graph and what they deliver now reads what the replicator reads. Production has it (`Specification.feeds_monotone`, from `Specification.feedForm_cover`), as does every dependent or own-paths cut (`cutFeeds_monotone`). It rules out a cut whose excluding feeds guard each other (`check-feeds` mutant "keep every partner, with its states", caught on `withhold-closed-group-item`). |
| `JinagaSpec/Withhold.lean`, `Proofs/Withhold.lean`, `Proofs/WithholdContexts.lean` | Feeds withhold the details of an excluded entity (`docs/tiers.md`, T18): what a read's placed form reaches through entities it does not exclude (`Specification.reached`: rows guarded by every negative condition of their level, and witness contexts), and `Withholds`, each feed delivering from any part of a graph that keeps that what it delivers from the graph. Proved from contexts that back each feed (`withholds_of_backed`), and from the sound check `withholdChecks` (`withholds_of_checks`, `Specification.feeds_withholds`), with the rule side a corollary (`Rule.feedsBy_withholds`); a read's contexts are witness-closed (`contexts_witnessClosed`). The dependent cut of the placed form passes the check on every vector; the written cut fails it on `withhold-product-revoked-membership` (as does jinaga.js), the own-paths cut on `own-defer-hosted-deleted-folder`. The product and given-condition guarantees hold only while the partner or item has no negative condition of its own: production leaked around an excluded row's guard on four marked vectors, which the statement approves. Fix A closed `withhold-frozen-group` and `withhold-closed-group-item`; two leaks remain, `withhold-product-deleted-document` and `withhold-revoked-grant-on-the-match`; cut G sends them too, and since T18b each read is refused (`isGrantsBefore`, `isGrantsOutside`). Known gaps, decided: `withhold-deleted-again`, and `withhold-purge-sibling-condition`, which T19's guard closes under purge conditions. That every dependent feed passes the check is open. |
| `JinagaSpec/Grant.lean`, `JinagaSpec/GrantFeeds.lean`, `Proofs/Grant.lean` | Grants and cut G (`docs/tiers.md`, T18, design (d), adopted): *a grant travels with what it grants*. A match's grants are the matches of its level that join a given it and what it needs do not reach, a gate counting as its given; of two that each join a given the other does not, the one written first (`GrantCtx.grants`). What a read permits (`Specification.permitted`, statement P): a witness of a match's negative condition with what the match permits with it, guarded by their negative conditions: the matches it needs, its grants wherever they are written, and, transitively, what each of those needs and its grants (`GrantCtx.hostNeeds`, reading neither the cut nor, beyond a pure product, the written order); `WithholdsP` and its decision `withholdsPOn`. Cut G (`Cutting.grant`, `Specification.grantFeeds`, T18b): the dependent cut taken at each unit naming its grants written before it (`Cutting.hostOf`, `Cutting.hostsOf`), so its excluding feeds hold the grants in the walk's own states. `Specification.isGrantsBefore` decides that each grant of a host of an excluding feed is written before it. Proved of G (`Proofs/Grant.lean`): cover, monotone cover, the page, hosted deferral, canonical feeds, nodup, tier-linked and `Rule.grantShares_read`; order is false of it. P follows from the sound check `withholdPChecks` (`withholdsP_of_checks`); what a read permits binds, with each host, its grants, the grants of the matches it needs and what those need (`GrantCtx.hostNeeds`: a grant travels with what it grants, down the chain). The check's witness contexts are the plain contexts of what the read permits, each holding the host's grants (`Specification.permittedContextsBy`, T18c). Production passes the check on every bound read screened: the feed cases, the established reads, probe C and the random grant reads; that it always does is checked, not proved. `JinagaSpec/GrantCheck.lean`, `Proofs/GrantCheck.lean`: the two refusals, in `Proof.bound` and `Rule.check` (`grantAfter`, `grantInside`): a grant written after what it grants (`isGrantsBefore`), and one written as a positive condition on its host (`isGrantsOutside`). Production since T18b (`Specification.feeds`, `Rule.cut`; `Rule.feeds` keeps the joined feeds, and a read with a product feed is refused: no grant product is served; a read is bound only when each of its feeds passes the check the feed endpoint makes, so `/feeds` serves every feed of a bound read, `Replicator.feed_of_bound`); order is false of it and theorem 5 is not proved of it (`docs/tiers.md`, T18b). Statement P takes a purge condition's labels (`pg`) since T19. Ported in `ports/typescript/feed-builder.ts` (`grantCtx`), `grant.ts`, `content-proof.ts` and `content-store.ts`. |
| `JinagaSpec/Purge.lean`, `PurgeCases.lean`, `Proofs/Purge.lean`, `Proofs/DependentGuard.lean` | Purge conditions (jinaga-spec#20; `docs/tiers.md`, T19): a root's purge condition guards the root's other conditions, and its trigger is always sent. `PurgeCondition`, `Condition.isPurgeOn`; `Specification.purgeOrdered` walks each match's purge conditions first (`Specification.lastBy`, `Chain.lean`, with T2's `positivesLast`; its lemmas in `Proofs/LastBy.lean`), and the cut's `guardTrips` (`Feeds.lean`) makes each other condition on the match hold the purge condition's state. `Specification.feedsUnder` (cut G under purge conditions) has cover, monotone cover, the page, canonical feeds and labels once, and is production's cut with none (`feedsUnder_nil`). `Graph.triggers`, `Graph.purge`; purged facts are not in feeds (`purge_withheld`; `feedsUnder_purge`, where the feeds pass `withholdPChecks` under the purge tags, checked of `feedsUnder` and not proved, and the purge spares what the read permits, `purgeSpares`, `purgeSpares_iff`), a hypothesis per graph that no check on the read's text implies (seven negative vectors; a sound check needs the model's roles). Vectors `vectors/purge/`, port `ports/typescript/purge.ts`, mutants in `check-feeds purge`. The replicator's policy does not carry purge conditions yet. Purge on save is screened there too: it keeps purged facts out of every store and feed, but convergence after the replica's purge, and arrival-order independence of #20's purge, are false (counterexamples asserted). So is trigger fetching (a replica reads each held root's purge condition) with a store of facts alone; a purge record per root passes every screen (`check-feeds trigger`). T19 lands with no purge guarantee in production. T19b first tried purge records and stopped on who may read a record (`reachSmallest`, `check-feeds purge`); they were dropped for guarded reads and purge on save (`docs/tiers.md`, T19b): `savePurged` (`Graph.roots`, `Graph.purgeRoots`), and the checks `Specification.isGuardedRead` (`Match.isGuardedBy`: `Match.carriesPurge`, `Condition.passesRoot` for a path through a root type, and no root type inside a condition but a purge condition; `isRootType`), `PurgeCondition.isShaped`, `PurgeCondition.isTopped` (`namesUp`, `toppedFrom`), `isUnchained` (no trigger is a root) and the graph's `Graph.sparesTriggers` (a purge removes another root's trigger only with that root), each proved to decide its hypothesis (`isGuardedRead_iff`, `Match.isGuardedBy_iff`, `Match.carriesPurge_iff`, `isRootType_iff`, `isShaped_iff`, `namesUp_iff`, `toppedFrom_iff`, `isTopped_iff`, `isUnchained_iff`, `sparesTriggers_iff`) and ported. Trigger delivery (`deliversTriggers`, under `isUnchained`; its proof is blocked on a guard-feed lemma), the store in any arrival order, pair convergence and the bounded oracle are screened, not proved (`check-feeds guarded seeds n`; 20 seeds in `check-feeds purge`); the vectors outside the guarantee say what they give up (`givenUp`). `lake exe measure-purge` (`MeasurePurge.lean`) measures what the check refuses in the established reads and two random corpora. |
| `JinagaSpec/Proofs/DependentPage.lean` | The page of the dependent cut (`docs/tiers.md`, T11) and of the own-paths cut (T17): a replica holding what the feeds of the cut deliver finds, for each of them, the solutions the replicator finds (`cutFeeds_local`, with `dependentFeeds_local` and `ownFeeds_local` its corollaries), because each filter of a feed is backed by the excluding feed at its condition, whose cut keeps only what comes before the filter (`excluding_backs`, `eval_backs`), each excluding feed being its cut's feed at a seed (`cutAt_seedOf`). |
| `JinagaSpec/Proofs/DependentFocus.lean`, `DependentWritten.lean` | Theorem 5 for the dependent cut (`docs/tiers.md`, T12): every dependent feed of a read apart has the read key of a feed cut as written of some writing of the read, itself apart (`dependentFeeds_written`, `dependentFeeds_written_renamed`). Not that a rule cut as written that shares the read has that feed (vector `dependent-unestablished-writing`); the rule side is cut dependently since T15. The writing puts before each condition only what it depends on (`focusL`), where the two cuts agree (`exclusions_written`). |
| `JinagaSpec/Proofs/DependentRule.lean`, `Joined.lean` | The rule side (`docs/tiers.md`, T13, T15, T18b): a rule's feeds are the joined feeds of its share specification's feed form cut G (`Rule.feeds`, `Rule.cut`, `Specification.feedForm`: placed onto its givens, renamed apart, collapsed). A cuttable rule whose share has the read's feed form shares each of the read's joined, canonical feeds (`Rule.shares_read`, `Rule.sharesBy_read` for any cut), and a policy holding it admits the read (`Policy.shares_read`, `Policy.shares_bound` for a bound read). In another order this is false of cut G (`grant-pure-product-membership-first`); the dependent and own-paths cuts' rules share a reordering (`Rule.sharesBy_read_reorders`, `Rule.ownShares_read_reorders`). Joinedness does not depend on the writing (`isJoined_levelRel`), since `isConnected` is graph connectivity (`isConnected_iff`). A read with a product feed is refused (`dependent-product-only-when-cut-rule`, `placement-team-alerts`). |
| `JinagaSpec/PlaceGivens.lean`, `Proofs/PlaceGivens.lean`, `Proofs/PlacedForm.lean` | Placement onto the givens (`docs/tiers.md`, T14, T15a): each level placed, then each top-level condition that names no match lifted onto a gate bound to a given the level joins. It keeps every descendant well formed, rooted and hosted, and keeps `Specification.Apart`; distinct labels only when the givens are named once (T15a). It reads the same rows and results, child specifications included, on a well-formed read (every descendant), on a graph that holds each fact once (for rows in order and as often; as sets, on any graph) (`placeGivens_readsOf`, `placeGivens_reads`). Every store a history builds holds each fact once (`Replicator.run_nodup`): a save drops the facts the store holds and the repeats in the batch, and stores the rest (`Replicator.run_save`, T15a). It removes the products of conditions that name only givens, and not family 2 (`placement-team-alerts`). Reads and rules are cut from it (`Specification.feedForm`, T15b). |
| `JinagaSpec/Connected.lean` | `isConnectedDeep`: the check that no feed is a product of two chains, which `buildFeeds` needs (`isConnectedDeep_iff`); `isConnectedEach`, its first half, each descendant connected, which `Proof.bound` asks of the placed form and `Specification.isRunnable` of a user query (`isConnectedEach_iff`). |
| `JinagaSpec/Maintain.lean` | A stream that re-checks candidates after each batch. |
| `JinagaSpec/GivenConditions.lean` | Conditions on a given, and their reduction to a match. |
| `JinagaSpec/Canonical.lean`, `CanonKey.lean`, `Content.lean`, `FactRead.lean`, `Serve.lean`, `Wake.lean` | Distribution (jinaga-spec#88): canonical forms of a specification and what their canonical key decides (`CanonKey.lean`, jinaga-spec#114), the content store and its read decided by the rules' own specifications, the fact read decided per feed, the feed endpoint and `/load`, and what wakes a feed's stream (jinaga-spec#102). |
| `JinagaSpec/NormalForm.lean` | The normal form of a specification: its unknowns named canonically, its matches and conditions sorted, its projections dropped, the same for every legal renaming and reordering (jinaga-spec#104). |
| `JinagaSpec/Writings.lean` | The writings of a specification in the orders its scope allows whose cuts its feeds need, from its normal form (jinaga-spec#104). The canonical order reads them; a rule's feeds no longer do: since jinaga-spec#165 T15b a rule is cut once, from its placed form (`Rule.cut`). |
| `JinagaSpec/Chain.lean`, `ChainCases.lean`, `PolarCases.lean` | The first two tiers of specifications (jinaga-spec#165, `docs/tiers.md`): `isChain`, each level a chain of matches joined to the one before it, with a refusal located at the clause it breaks, and `isPolarChain`, which lets a match carry one positive and one negative existential condition; `Proofs/Chain.lean` proves the checks decide `Specification.Chain` and `Specification.PolarChain`, and `Proofs/ChainFeeds.lean` that an apart chain's or polar chain's feeds cut as written are its feeds in canonical order and none is a product (`chain_tier`, `polarChain_tier`), as corollaries of the fourth tier's theorems (a chain is a context chain, sorted as written with its positive conditions last), using `Proofs/PositivesLast.lean`: the written cut reads positive conditions only in their own order (`buildFeeds_positivesLast`). |
| `JinagaSpec/Gate.lean`, `GateCases.lean` | The third tier (jinaga-spec#165, `docs/tiers.md`): a condition on one given, through a gate. `gateGivenConditions` reduces the givens' conditions onto a gate and names the gate wherever the given was named; `Proofs/Gate.lean` proves it reads the reduction's rows (`read_gateGivenConditions`), that the check decides the tier (`isGateChain_iff`), the first tier's theorem through the gate from the client's one check `inGateTier` (`gate_tier`), `Chain ⊆ T3` (`gateChain_of_chain`), and that the gate has no fan-out (`gate_binds_given`). |
| `JinagaSpec/ContextChain.lean`, `ContextChainCases.lean` | The fourth tier (jinaga-spec#165, `docs/tiers.md`): `isContextChain`, a chain whose first match of each level may also join the level's context and whose matches may carry one existential condition of each polarity (it contains the second tier), and `Specification.sortPaths`, which sorts each match's path conditions as the canonical order does and moves its positive condition last; `Proofs/ContextChain.lean` proves the check decides `Specification.ContextChain` and a chain or polar chain is one, and `Proofs/ContextChainFeeds.lean`, the one canonical-order argument and hooked walk of the chain tiers, that an apart context chain's feeds, sorted and cut as written, are its feeds in canonical order and none is a product (`contextChain_tier`). |
| `Proofs/SeveralConditions.lean` | The fifth tier (jinaga-spec#165, `docs/tiers.md`): `isContextChainBy true`, a context chain whose matches may carry any number of existential conditions in any order. The check and its walk are general (`CtxLevel several`, `Hangs`), so the fourth tier's theorems are its `several = false` case. Proved: in every writing, the feeds cut as written are joined (`contextChainBy_linked`), no level is a product (`contextChainBy_productFree`), every match is rooted (`contextChainBy_rooted`), so the feeds cover the read (`contextChainBy_cover`); `contextChains_tier` and `contextChains_tier_renamed` collect them from the checks. Which feeds a writing asks for can depend on the order of its negative conditions; nothing is claimed of the canonical feeds. These are now corollaries of the sixth tier's. |
| `Proofs/Forks.lean` | The sixth tier (jinaga-spec#165, `docs/tiers.md`): `isForked`, in which every later match of a level joins some match in scope that is not a given (an earlier match of its level or, in a condition or a child, a match of its context), any further join reaches anything in scope, and an existential condition may name the earlier matches of its host's level. One predicate holds the fourth to the sixth tiers (`LevelBy several forks`, `Specification.TierBy`, `tierErrorsBy`), so the fifth tier's theorems are its `forks = false` case. Proved, in every writing that keeps it forked: the feeds cut as written are joined (`tierBy_linked`), no level is a product (`tierBy_productFree`), every match is rooted (`tierBy_rooted`), so the feeds cover the read (`tierBy_cover`); `forked_tier` and `forked_tier_renamed` collect them from the checks. The written cut can cost more than the cut at what each condition depends on (measured, not refused). |
| `JinagaSpec/Inverse.lean` | A port of `jinaga.js`'s earlier `invertSpecification`, kept to measure what the proven algorithm replaced. |
| `JinagaSpec/Established.lean`, `EstablishedCases.lean` | A rule's established feeds (jinaga-spec#134): one writing feed of each class, kept when the policy is loaded (`establish`, keyed by the used givens and the canonical key with each given its own colour), and what a request runs before computing correspondences: the counts check (`Specification.countsAgree`), the request collapsed (`Specification.request`, `Form.collapse`), the size check and the histogram check (`Specification.histogramsAgree`). The cases are the `vectors/established/` vectors. |
| `JinagaSpec/Proofs/` | The proofs. `Hoist.lean` and `Store.lean` for the split, `Stream.lean`, `Exact.lean` and `GivenConditions.lean` for the inverse algorithm, `Cover.lean`, `Defer.lean`, `Children.lean` and `Contested.lean` for feeds; `Canonical.lean`, `Serve.lean` (T1, T2, T3, T7), `Content.lean` (T4), `Projections.lean` (T5), `Noninterference.lean` and `Page.lean` (T6), and `Wake.lean` (the stream's wake-up rule, live and safe) for distribution, `CanonKey.lean` for one canonical key making one form (`canonKey_sound`), `NormalForm.lean` for the normal form being the same for every legal renaming and reordering, `Collapse.lean` for the collapsed request meaning what the feed means and being no larger than any feed it corresponds to (`Form.collapse_equiv`, `Form.collapse_size`), `Repeated.lean` for a read's repeated conditions being collapsed without changing what it reads (`Specification.collapsed_reads`), `Relabel.lean` for a legal renaming commuting with building feeds and collapsing (`buildFeeds_legal`, `Specification.collapse_relabel`), `ReadClass.lean` for the decisions reading only the keys of a read's feeds (`Policy.shares_readKeys`, `Policy.distributes_readKeys`) and a legal renaming keeping a feed's key (`Specification.LegalRenaming.readKey`), `DependentRule.lean` for a rule with the read's feed form sharing the read (`Rule.shares_read`, `Policy.shares_read`), and a reordering shared alike under the dependent and own-paths cuts (`Rule.sharesBy_read_reorders`), and `Established.lean` for the established feeds being one of each class of the rule's feeds, admitting what every writing feed does under every correspondence (`Rule.established_spec`, `Rule.covers_iff`), no pre-check refusing a correspondence (`Rule.mem_candidates`), and a request's cost being bounded by the established feeds (`Rule.request_cost`). |
| `JinagaSpec/Cascade/` | A model of `@jinaga/cascade-core`'s incremental pipeline: finite maps and JSON values (`CMap.lean`, `Json.lean`), the output tree and the protocol its events keep (`Tree.lean`), steps and their composition (`Step.lean`), the steps themselves (`Steps.lean`), the input (`Input.lean`), the output session (`Session.lean`), what each step declares can change (`Sig.lean`), the steps' caches (`Cache.lean`), `flatten` (`Flatten.lean`), the steps over ordered siblings (`Ordered.lean`), named sources and joins (`Sources.lean`), `enrich` (`Enrich.lean`), and a step below the root (`Within.lean`). |
| `JinagaSpec/Proofs/Cascade/` | The proofs that those steps are correct, that correct steps compose, and that a pipeline's output does not depend on the order its rows arrive. |
| `JinagaSpec/Cases.lean`, `InverseCases.lean`, `Vectors.lean` | Named cases, and the program that writes the vectors from the definitions. |
| `vectors/` | The generated conformance vectors: `split/`, `well-formed/`, `inverse/`, `cascade/`, `feeds/` and `purge/`, among others. Any port can read them; `vectors/README.md` gives the format. |
| `ports/typescript/` | Runs the vectors against `jinaga.js`, holds reference implementations of `isWellFormed`, of the inverse algorithm and of `buildFeeds`, and audits `jinaga.js`'s parser. |
| `Check.lean`, `CheckInverse.lean`, `CheckFeeds.lean` (with `CheckPurge.lean`, T19's purge screens, and `CheckFeedsMain.lean`, its `main`), `ContentMutants.lean` | The mutants: deliberately wrong versions of each algorithm, one per way of breaking a theorem. Each one's `mutants` mode, which `scripts/verify.sh` runs, checks that every mutant is caught by a named vector (`lake exe vectors` does the same for the content, fact read, stream and established feed mutants). |
| `docs/findings.md` | What each step turned up, in order. Read it after the theorems. |
| `docs/contracts.md` | What the split expects, who must provide it, and how to check a sequence of steps. |

## Try it

```
scripts/verify.sh
```

That builds and checks the proofs, confirms that every theorem rests only on the
standard axioms, confirms the vectors are current, checks that every mutant is
caught by a named vector, and runs the TypeScript ports if it finds `../jinaga.js`
(or `JINAGA_JS`). From a cold build it takes about seven to eight minutes
on two cores, most of it building the proofs and writing the vectors. A proved statement is not checked at random: a random
sample of the same definitions adds no evidence, so the randomized checks of
proved statements were removed (jinaga-spec#106). A mutant needs a named
vector that catches it. CI runs everything but the TypeScript step, which
depends on a `jinaga.js` checkout. It needs [`elan`](https://github.com/leanprover/elan); the
toolchain is pinned in `lean-toolchain`, and there is no other Lean dependency
(no Mathlib). To run it in Claude Code cloud sessions, see
[`docs/status.md`](docs/status.md#cloud-sessions).

## The split

An authorization rule is a specification. To evaluate one, `jinaga.js` cuts it
at its first match that the in-memory graph cannot run. The *head* before the
cut walks predecessors on the graph, reaching into the tail's existential
conditions, at any depth, not only the pivot's own top level, for every
predecessor walk of a label already in scope, hoisting it into the head
wherever doing so is sound. The *tail* after it runs against the store, once
per head result, seeded with only the facts the tail is given.

```lean
theorem split_correct (s : Specification) (hwf : WellFormed s) (g : Graph) (env : Env)
    (r : List (Option FactId)) :
    r ∈ (splitBeforeFirstSuccessor s).evaluate g env ↔ r ∈ s.evaluate g env
```

For every well-formed specification, every graph, and every assignment of the
givens, the split and the whole specification return the same results. It
depends only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

`WellFormed` is what a library checks once, where a specification enters (`docs/contracts.md`):

1. **Scoped.** Every label a path condition names is in scope: a given, an
   earlier match, or, inside an existential condition, the enclosing unknown.
2. **Well-named.** Every declared label is new, not already in scope, and ordinary,
   not reserved: a label that begins with `__` belongs to the split.
3. **Projected.** The projection names only givens and top-level unknowns.

The theorem is about sets of results. It does not claim the split returns them
in the same order or with the same multiplicity, which authorization does not
need (it asks whether any result is the user).

`split_correct` runs the head and the tail on the same graph. A rule does not:
it runs while its fact is being authorized, before that fact is saved, so the
store the tail runs on does not have it. `JinagaSpec/Store.lean` models this —
`Split.evaluateStore` is the runner's behaviour, and `tailReadsGiven` is the
model's name for exactly the shape that denies everyone — and two theorems say
the boundary is exact:

```lean
theorem store_denies (hwf : WellFormed s) (hg : s.given = [g0]) (hord : OrdinaryTypes s)
    (hclosed : store.closed) (hfnotin : ¬ InStore store f.id)
    (hfpred : ∀ p ∈ f.predecessors, InStore store p.2) (henv : env g0.name = some f.id)
    (h : tailReadsGiven (splitBeforeFirstSuccessor s) g0.name = true) :
    (splitBeforeFirstSuccessor s).evaluateStore store f env = []

theorem store_correct (hwf : WellFormed s) (hg : s.given = [g0]) (hord : OrdinaryTypes s)
    (hclosed : store.closed) (hfnotin : ¬ InStore store f.id)
    (hfpred : ∀ p ∈ f.predecessors, InStore store p.2) (henv : env g0.name = some f.id)
    (h : tailReadsGiven (splitBeforeFirstSuccessor s) g0.name = false) (r : List (Option FactId)) :
    r ∈ (splitBeforeFirstSuccessor s).evaluateStore store f env ↔
      r ∈ s.evaluate (Graph.authGraph store f) env
```

A rule with one given, whose tail reads that given, admits nobody
(`store_denies`). One that does not means, on the store, exactly what the whole
specification means on the graph that holds the given (`store_correct`). See
`docs/findings.md` for the retyping trick both proofs lean on.

`jinaga.js` refuses this shape where a rule is written:
`AuthorizationRuleSpecification`'s constructor throws `AuthorizationRuleError`
when the tail is given the rule's own given
([jinaga/jinaga.js#324](https://github.com/jinaga/jinaga.js/pull/324)). The
constructor must also refuse a rule that projects any type but `Jinaga.User` or
`Jinaga.Device`, the facts that stand for a caller's public key
(`docs/contracts.md`; jinaga/jinaga.js#525). The TypeScript port checks that it
throws exactly when `tailReadsGiven` is true of the split it runs or the
projected type is neither of those two.

Reaching into existential conditions at any depth, rather than only the
pivot's own top level, is what admits formulation D of jinaga/jinaga.js#231,
which a split confined to the pivot's own path conditions leaves with a tail
that reads the given. Not every such condition can be hoisted soundly — only
one at *positive* polarity, not enclosed by any negative existential, however
deep — and `split_correct` proves the split sound regardless, for every
well-formed specification, with no hypothesis beyond `WellFormed s`. Where
hoisting stops being sound, and the argument the proof turns on, are in
`docs/findings.md` — including an unsoundness the randomized check found in an
earlier version of the rule, one level of nesting deeper than the first
counterexample.

## The inverse algorithm and the stream

A subscription holds the results of a specification and updates them as facts
arrive. A replica saves facts in batches. For each fact of a batch, `candidates`
builds one inverse per way that fact can change a result, and reads each one,
starting at the fact, on the graph that holds the whole batch. The inverses
carry no "add" or "remove": they find *candidates*, and the stream keeps or
drops each candidate by reading the specification.

```lean
theorem stream_correct (s : Specification) (hwf : WellFormed s) (env : Env) :
    ∀ (bs : List (List Fact)) (g : Graph) (held : List Row),
      (∀ r, r ∈ held ↔ r ∈ s.read g env) →
      (∀ pre B post, bs = pre ++ B :: post → Fresh (g ++ pre.flatten) B) →
      ∀ r, r ∈ (bs.foldl (maintainStep (s.read · env) (candidates s env)) (g, held)).2 ↔
        r ∈ s.read (g ++ bs.flatten) env
```

Start from a held set equal to the result. After each batch, re-check its
candidates. The held set is then exactly the result, for every well-formed
specification, provided each batch is *fresh*: no stored fact has the id of a
fact in the batch, or names one as a predecessor. The facts within a batch may
name each other, in any order. The theorem rests on three results:

- `candidates_complete`: every result a batch adds or removes is a candidate.
- `maintain_correct`: re-checking covering candidates keeps the held set exact.
- `notify_correct`: notifying each fact of the batch in turn, in any order, is
  the same as re-checking all of them at once.

The result is `read`, what a replica reads: nothing until every given is a fact
it holds, then `evaluate`. When a given itself arrives in a batch, every result
read afterwards is a candidate. jinaga.js's `givenCandidateInverse` does exactly
this.

### Exact inverses

The re-check costs a second read per candidate. `changes` (`Exact.lean`) makes
the inverses themselves exact. An inverse for gained results re-attaches the
specification's top-level conditions, so every row it finds is in the new
result. An inverse for lost results comes in one variant per top-level
existential condition, flipped, so every solution it finds fails the
specification on the new graph. Neither says anything about the old graph:
adding a row the set holds, or removing one it lacks, changes nothing.

```lean
theorem exact_stream_correct (s : Specification) (hwf : WellFormed s) (hpu : ProjectsUnknowns s)
    (env : Env) :
    ∀ (bs : List (List Fact)) (g : Graph) (held : List Row),
      (∀ r, r ∈ held ↔ r ∈ s.read g env) →
      (∀ pre B post, bs = pre ++ B :: post → Fresh (g ++ pre.flatten) B) →
      ∀ r, r ∈ (bs.foldl (exactStep s env) (g, held)).2 ↔ r ∈ s.read (g ++ bs.flatten) env
```

The remove test is per solution, so it is exact for rows only when a row
determines its solution: when the projection names every top-level unknown
(`ProjectsUnknowns`, which the Bool check `projectsUnknowns` decides:
`projectsUnknowns_iff`). It rests on `adds_sound` and `removes_sound` (sound on
the new graph, with no freshness needed) and `changes_complete`.

A given may carry existential conditions, as in jinaga.js. `reduceGivenConditions`
moves them onto one new first match, `read_reduceGivenConditions` proves that
the reduced specification reads the same results, and `stream_correct_given`
carries the stream theorem over to it.

## Cascade pipelines

`@jinaga/cascade-core` maintains a tree of keyed arrays as rows arrive and
leave. Each pipeline step reacts to one input event at a time and emits events
for its output. jinaga/jinaga-cascade-core#29 showed the output could depend on
the order rows arrived: `groupBy` moved a row by removing it and adding it again
with the values it had at its first add.

The model addresses a node by its level and its key, and makes its parent a
value that changes (`placed`). `Tree.apply` is the protocol: it refuses adding
a node that exists or whose parent does not, removing a node that still has
children, a change whose old value is stale or equals the new one, and a move
to a missing parent.

A step is correct for a denotation `F` when its events take `F T` to `F T'`
for every event that takes the input from `T` to `T'`:

```lean
def Correct (S : Step) (F : Tree → Tree) : Prop :=
  ∀ (T : Tree) e T', T.WF → T.apply e = some T' →
    ∃ U, (F T).applyAll (S.handle T e) = some U ∧ U.Equiv (F T')

theorem andThen_correct (h₁ : Correct S₁ F₁) (hF₁ : Denotation F₁)
    (h₂ : Correct S₂ F₂) (hF₂ : Denotation F₂) : Correct (S₁.andThen S₂ F₁) (F₂ ∘ F₁)

theorem order_independent (hS : Correct S F) (hF : Denotation F) {T T₁ T₂ : Tree}
    {es₁ es₂ : List Event} (hT : T.WF)
    (h₁ : T.applyAll es₁ = some T₁) (h₂ : T.applyAll es₂ = some T₂) (h : T₁.Equiv T₂) :
    ∃ U₁ U₂, (F T).applyAll (run S T es₁) = some U₁ ∧ (F T).applyAll (run S T es₂) = some U₂ ∧
      U₁.Equiv U₂
```

Proved correct: `dropProperty` (`dropProperty_correct`, a denotation by
`dropProperty_denotation`), `defineProperty` (when its function reads only
the properties the caller lists), the aggregates (`aggregate_correct`, for any
function of the contributing children's values, and a denotation when that
function ignores their order: `sum` and `count`, and `min`, `max` and
`average`, `min_denotation`, `max_denotation`, `average_denotation`), `groupBy` at the root (`groupBy_correct`, where a
regroup is one `placed` event), and `filter` at the root (`filter_correct`,
which adds or removes a whole subtree when a row's visibility changes, and never
forwards the change that caused it).

`flatten` at the root (`Flatten.lean`, `flatten_correct`) replaces each root
row's parents and their children with one array of rows: a child, under its
parent's root row, with its parent's values for the inherited names. A parent's
change reaches each of its rows, a parent's move moves them, and a child that
moves takes on its new parent's values, which jinaga/jinaga-cascade-core#30
lost. `flatten_keeps` proves its descriptor rule: a row can move when its parent
or child can, and an inherited value changes when the parent's can or the child
can move. The TypeScript matches the model when the descriptors are complete:
the parent's declares every property its payload carries, and no child payload
carries one of those names.

`cumulativeSum` and `replaceToDelta` (`Ordered.lean`) give each node values
computed from its siblings in order: a running total, or the difference from
the node before it. Both overwrite some properties of one level with values
computed from the whole input (`overlay.F`); forwarding each event and then
changing each node whose value changed is correct whatever the values are
(`overlay_correct`). The order is a parameter, assumed to be a strict total order
on nodes with distinct keys. That is a condition on the TypeScript: its key
tie-break makes the comparison total, but comparing mixed types as strings can
make it intransitive (`2 < 10 < "11" < 2`). Under it, a node's predecessor does not depend on the
order of the tree (`replaceToDelta_denotation`), and both values are what the
TypeScript computes from its sorted list: the sum over a node's prefix
(`cumulativeSum_val_sorted`) and the node just before it (`predecessor_sorted`).

`pickByMin` and `pickByMax` are the same step one level up: each parent holds a
copy of the greatest of its children in the order, the top of the TypeScript's
heap (`pickBy_correct`, `pickBy_denotation`, `picked_sorted`). A later step sees
the copy as one value, and it survives a step, such as `flatten`, that removes
the node it was copied from.

Everything in the model is finite, as in the TypeScript. A value is JSON
(`Json.lean`): an integer, a string, a list, or a map; props are a map from
names to values; and a key is a value. A map is kept sorted by key with no key
repeated (`CMap.lean`), so maps with the same entries are equal whatever order
they were built in (`CMap.ext`). The model builds its maps that way, and a
caller's values are assumed canonical (`Json.Canonical`). Equality is structural
and decidable, so the model runs.

A pipeline can read more than one source (`Sources.lean`). Each source has its
own tree, and each runs its own pipeline (`lift_correct`). A join reads every
source and emits one tree's events, and composes with the pipelines before it
and the steps after it (`Join.after_correct`, `Join.andThen_correct`). Events
from different sources arrive in one stream, so `Join.order_independent` covers
how they interleave. `enrich` is a join (`enrich_correct`, `enrich_denotation`):
each primary row holds a copy of its matching secondary root row, with
everything below it, as one value (`Tree.copy`).

A step below the root, `.in(a)`, is a root step run on each root row's array `a`
as a tree of its own (`Within.lean`): the row is the view's *anchor*, and the
step's output goes back under it, its keys tagged with the anchor's so that two
rows' groups never share a key. `within_correct` holds for any root step that is
correct for a denotation taking the empty tree to itself, so `groupBy`, `filter`
and `flatten` below the root (`groupBy_within_correct`, `filter_within_correct`,
`flatten_within_correct`) follow from their root proofs, and a deeper scope is
one `within` inside another (`within_denotation`). A node that moves to a parent
under another anchor leaves one view and joins the other: the step removes its
subtree from the first, children first, and adds it to the second, parents
first.

`tiers_correct` composes five steps into
the pipeline that reproduced #29 without `enrich`.

The input (`Input.lean`) turns what a caller does into events. A child's key
is its parent's key and its own natural key (`nodeKey_inj`: composed keys are
unique). A child whose parent is not present is refused (`orphan_refused`,
jinaga/jinaga-cascade-core#31), and removing a row removes its subtree, children
first. `input_correct` proves the input's events are always accepted and take it
to exactly what it received; `ops_correct` and `ops_order_independent` carry the
pipeline theorems from events to operations, under one contract: a row is not
added twice.

The output session (`Session.lean`) keeps the nested keyed arrays React renders.
Events name only a node's parent, so the session keeps a placement index and
locates each event when it queues it; a flush runs the queue in one `setState`.
The arrays are modelled by their located entries: each node with its level and
its ancestors' keys, which is a nested keyed array up to the order of each
array. Nested arrays that hold a tree hold each node where the index locates it
(`located`), so an accepted event, located and run, leaves arrays that hold the
new tree (`session_apply`). The empty session has its invariant, queueing and
flushing keep it, and a flush drops no operation (`inv_empty`, `inv_enqueue`,
`inv_flush`). The index records a
placement before the operation is pushed, because the push can flush and the
flush can call back: `record_before_push` shows a child queued from that
callback is dropped if the placement is recorded after.

A step's descriptor declares which properties can change at each level and
which levels' nodes can move (`mutableProperties`, `mutablePlacement`), and the
output session and later steps subscribe only to what it declares
(jinaga/jinaga-cascade-core#30). `Sig.lean` models that part of a descriptor:
each step's `….sig` is its TypeScript descriptor transform, and `…_keeps` proves
the step emits only what its output signature declares (`dropProperty_keeps`,
`filter_keeps`, `flatten_keeps`, …). Keeping composes
(`andThen_keeps`), so a pipeline emits only declared events for what a caller
does (`ops_declared`), and a subscriber to its descriptor hears all of them
(`ops_heard`).

A step here reads its whole input tree. A TypeScript step keeps a smaller cache
and reads only that. `Cache.lean` models the caches of `groupBy` (each row's
grouping values, each group's size), the aggregates (each child's parent and
values, each parent's count and total) and `defineProperty` (the values it
knows, and its computed value). Each implements its step (`…_implements`): from
a cache that describes the input, it emits exactly the step's events, and its
new cache describes the new input. So over any input the protocol accepts the
cached step emits what the step emits (`implements_run`), and is correct
(`groupBy_cached_correct`, `aggregate_cached_correct`,
`defineProperty_cached_correct`). Like the TypeScript, an aggregate refreshes its snapshot
of a child only for the aggregated property, and `defineProperty` only for the
properties the caller lists; each needs the contract that what it computes reads
only those. The order in which a TypeScript step notifies listeners, which puts
a derived change before its cause, is not modelled: the two events touch different
nodes or properties, but that either order reaches the same tree is not proved.

## Reading the definitions

`Split.lean` and `Hoist.lean` are in a deliberately **portable subset**:
inductive types, total pure functions, structural recursion, and lists. No
tactics, no dependent types. A port should read line for line. Names match
TypeScript, with these exceptions:

| Lean | TypeScript |
|---|---|
| `matchList` (`matches` is reserved) | `matches` |
| `Match.mk unknown conditions` | `{ unknown, conditions }` |
| `Condition.existential «exists» matchList` | `ExistentialCondition` |
| `Env` | `ReferencesByName` |
| `evalMatches` | `FactGraph.executeMatches` |
| `Split.evaluate` | the head-then-tail evaluation in `AuthorizationRuleSpecification` |
| `Env.restrictTo names` | `startReferences(tuple, tail)` |
| `tailGivenAt` | `referencedLabels(tailMatches, inScope, projection)` |
| `splitLabel` | `splitLabel(i)` |
| `WellFormed` | what `SpecificationParser` and `validateSpecification` enforce |
| `Graph.authGraph` | the in-memory write batch, with the fact under authorization added |
| `Split.evaluateStore` | `AuthorizationRuleSpecification.isAuthorized`/`getAuthorizedPopulation`, running the tail on the store |
| `tailReadsGiven` | the check in `AuthorizationRuleSpecification`'s constructor that throws `AuthorizationRuleError` (jinaga/jinaga.js#324) |
| `splitBeforeFirstSuccessor` | `splitBeforeFirstSuccessor` (jinaga/jinaga.js#325) |
| `hoistMatches`, `hoistCondition` | `hoistMatches`, `hoistCondition`; jinaga.js numbers split labels by the length of the accumulator it builds up, where Lean threads an explicit `i : Nat` index |


## Conformance vectors

There are these kinds, among others, all generated from the definitions (`vectors/README.md`):

- `split/`: a specification, the split the oracle computes, and both in
  Jinaga's text form.
- `well-formed/`: a specification, whether it is well-formed, and whether its
  feeds and descendants are connected (`isConnectedDeep`).
- `inverse/`: a specification, a graph, a subscription's givens, and a fresh
  fact or batch. Each vector gives the rows gained and lost, the inverses and
  their reorderings, the candidates they find, and, where the projection names
  every top-level unknown, the exact inverses' adds and removes.
- `cascade/`: a `@jinaga/cascade-core` pipeline, the operations a caller
  performs, several orders to perform them in, and the output the model gives
  for all of them.
- `feed-log/`: an interleaving of writers, removals and readers on one feed
  log, with the page and bookmark each read returns (jinaga-spec#158).
- `feed-log-upgrade/`: the same for a rolling upgrade, #158's three
  transactions and the merged writer on one log (jinaga-spec#158).
- `feed-log-cache/`: an interleaving of writers in several processes,
  readers, notifications and listener failures on one log with a watermark
  cache in each process, with the page, bookmark and cache verdict each read
  returns.
- `feed-log-recovery/`: a feed and an interleaving of saves (returned, or
  failed and looked up), log work, crashes, late commits, fences, recoveries,
  re-initializations and deployment, with the committed facts, rows, removed
  tuples, high-water mark, tuples served and reader 0's rows at the end.

The inverse vectors are named cases plus fixed random seeds. `lake exe vectors`
refuses to write a set that leaves out any shape in its coverage list, which
includes nested and multi-match existential conditions, batches, a given
arriving, and a condition on a given.

`jinaga.js` passes every split and well-formedness vector. It passes the
inverse vectors except the two with a condition on a given, which wait on the
new label rule (jinaga/jinaga.js#371). Its port of `reduceGivenConditions`
lags jinaga-spec#165 T18, which names the gate in the matches where they named
its given: `run-inverse-vectors.ts` reports that on `given-condition-lost`
(`portLags`) rather than failing. `jinaga.net` runs a copy of the vectors
pinned at `07d5788`, from before the vectors for a given arriving and for
conditions on a given. `@jinaga/cascade-core` passes every cascade vector, in
every order.

## What is modelled, and what is not

Modelled: path conditions, positive and negative existential conditions at any
depth, multi-valued predecessor roles, fact and composite projections, several
givens, batches of facts, and a given that is not yet stored.

Conditions on givens are modelled for the inverse algorithm and the stream
(`GivenConditions.lean`), not for the split: the split's handling of a given's
conditions (`declaredLabelsInGivens`, added in the review of #311) has no
counterpart here.

Not yet: `field`/`hash`/`time` projections, and nested specification
projections. `jinaga.js` and `jinaga.net` observe a nested collection by
flattening it into a specification of its own, which is outside the proof.
See `docs/findings.md`.

## The limit of the guarantee

The proof covers the model in `JinagaSpec/`. The TypeScript is a separate
artifact. What connects them is the conformance corpus and a reading of the two
side by side. The vectors and the mutation check make a divergence
harder to hide, but they are not a proof about the TypeScript.

## Next

1. `jinaga.js` adopts the proven reduction of conditions on a given
   (jinaga/jinaga.js#371). `jinaga.net` re-pins its vectors and ports a
   replica's `read`, the given-arrival candidates, and that reduction.
2. A stream whose reads see later batches: prove it exact, or show that batches
   must be serialized (#13).
3. Conditions on givens in the split, the remaining projections, and nested
   collections.
4. Feeds: child specifications in projections. `jinaga.js` takes the corrections in
   `ports/typescript/feed-builder.ts`, and jinaga-server serializes saves so that
   ids increase in commit order (jinaga/jinaga-server#203). Distribution by
   canonical form (jinaga-spec#88) proves T1 to T7, with a read's and a rule's
   feeds cut alike from their feed forms (jinaga-spec#165 T15), placed onto their
   givens and cut at what each condition depends on. T6 on the content read holds
   for a policy the loader accepts, each rule's share well formed and rooted
   (`Rule.Cuttable`, `Rule.check`); placement keeps both
   (`Rule.Cuttable.placed`, jinaga-spec#165 T15a), so the placed form is not
   checked again.

## License

MIT. See `LICENSE`.
