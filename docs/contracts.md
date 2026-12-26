# Contracts between algorithms

An algorithm is correct only for the inputs it expects. `split_correct` is a
theorem about **well-formed** specifications. This document says what the split
expects, who is responsible for providing it, and how a library can make the
expectation true by construction. Where a postcondition is proved, it says
where. Where it is not, it says so, and the obligation stays with whoever
composes the steps.

## The split's contract

The split (`splitBeforeFirstSuccessor`, `JinagaSpec/Hoist.lean`) reaches into
the tail's existential conditions, at any depth, not only the pivot's own top
level, for a predecessor walk of a label already in scope, and hoists it into
the head wherever doing so is sound.

**Precondition** (`WellFormed`, `JinagaSpec/Proofs/Scoped.lean`; executable as
`isWellFormed`, `JinagaSpec/WellFormed.lean`):

1. **Scoped.** Every label a path condition names is in scope: a given, an
   earlier match, or, inside an existential condition, the enclosing unknown.
   In particular, a match never joins its own unknown.
2. **Well-named.** Every declared label is new, not already in scope (scope is
   lexical, so sibling existential conditions may reuse a name), and ordinary,
   not reserved. A label that begins with `__` is reserved for the split.
3. **Projected.** The projection names only givens and top-level unknowns.

**Postconditions.**

| | Status |
|---|---|
| The split returns the same results as the whole specification (as sets). | Proved: `split_correct`. |
| The split is total. It has a head, possibly with no matches, and a tail only when a match seeks successors. | By construction: `Split.head` is not optional. |
| The tail's path conditions and projection name only the tail's givens or labels the tail declares earlier, at any depth. | Proved: `hoist_tail_scoped`. |
| Every split label is reserved, so it differs from every label the specification declares. | Proved: `hoistMatches_reserved`, `isReserved_splitLabel`. |
| The head is deterministic (the graph can run it). | True by construction, **not proved**. |
| The head and tail are themselves `WellFormed`, so they can be split or transformed again. | **Not stated, not proved.** |
| A rule whose tail is not given the fact under authorization means the same on the store as the specification means. | Proved: `store_correct`. |
| A rule whose tail is given it admits nobody. | Proved: `store_denies`. |

The last two matter only if a head or tail is fed to another algorithm that
assumes well-formedness. Nothing does today.

## Make it true by construction

A precondition that every caller must remember is a precondition that will be
forgotten. Two moves remove the need to remember it.

1. **Check once, at the boundary where a specification enters.** `isWellFormed`
   decides the precondition exactly (`isWellFormed_iff`), so a specification that
   passes is split correctly (`split_correct_of_check`), and one the theorem
   covers is never rejected.
2. **Give the checked value a type.** A function that relies on the
   precondition takes the type that only the check can make. The compiler then
   enforces the precondition for every caller, and no internal function checks it
   again.

`jinaga.js` does both in pull requests
[#308](https://github.com/jinaga/jinaga.js/pull/308) and
[#311](https://github.com/jinaga/jinaga.js/pull/311):
`assertWellFormed` runs the check and returns a `WellFormedSpecification`, which
`splitBeforeFirstSuccessor` takes, and `AuthorizationRuleSpecification` calls it
once in its constructor. A test with `@ts-expect-error` shows the compiler
rejecting a specification that has not been checked.

The rule-level conditions of an authorization rule belong at the same boundary:
one given, and a projection of a single fact. The split does not need them, but
the evaluator does: it seeds the head from `head.given[0]`, which seeds every
given exactly when there is one. Checked once in the constructor, the evaluator
does not check them per call.

A third rule-level condition belongs at the same boundary: the tail must not
be given the rule's own given. A rule runs while its fact is being authorized,
before that fact is saved, so the store the tail runs on does not have it
(`JinagaSpec/Store.lean`, `docs/findings.md`). `tailReadsGiven` decides this
from the split alone, and `store_denies`/`store_correct` say it is exact: true
means the rule admits nobody, false means the store means what the graph means.

`jinaga.js` checks it in the same constructor, and throws
`AuthorizationRuleError` when it is true
([#324](https://github.com/jinaga/jinaga.js/pull/324)). The split it checks
reaches into existential conditions at any depth
([#325](https://github.com/jinaga/jinaga.js/pull/325)), so the rules it
refuses are those that seek successors of the given, or walk the given's
predecessors beneath a negative existential condition. Formulation D of
jinaga/jinaga.js#231, which walks the given's predecessors inside a positive
existential condition, is admitted. See `docs/findings.md` for the
commutation argument the proof turns on.

A fourth rule-level condition belongs at the same boundary: the rule projects a
`Jinaga.User` or a `Jinaga.Device`. A rule admits a caller by public key, and
those are the facts that stand for one. A rule that projects any other type
could never name a caller, so its author should learn of the mistake where the
rule is written, not when saves are refused. The split does not need this
condition: it is defined for any projected type, and its vectors project
several. `jinaga.js` does not check it yet
([#525](https://github.com/jinaga/jinaga.js/issues/525)).

`ports/typescript/run-vectors.ts` holds the constructor to the third and fourth
conditions together: on each split vector with one given and a fact projection,
it throws exactly when `tailReadsGiven` is true or the projected type is
neither of the two. The runner also loads each of those vectors with the
projected type replaced by `Jinaga.User` and by `Jinaga.Device`, so that neither
check can stand in for the other.

## Who can hand the split a specification

Traced in `jinaga.js` and the local `jinaga.net` checkout:

- **`splitBeforeFirstSuccessor` has one caller in `jinaga.js`**, the class
  `AuthorizationRuleSpecification` (`src/authorization/authorizationRules.ts`).
  `jinaga.net` has the same shape (`Authorization/AuthorizationRuleSpecification.cs`).
  The other local checkouts do not call it.
- **The class is not exported,** but the function is, so any package can call it.
  With the type above, a caller must obtain a `WellFormedSpecification` from
  `assertWellFormed` first.
- **The class is built in three places:** the model builder, the
  predecessor-selector builder, and the parser (`AuthorizationRules.loadFromDescription`).
  All three reach the constructor, so the check there covers each of them, and
  any future producer, without relying on any of them.

## Which producer establishes which condition

| | Scoped | Well-named | Projected |
|---|---|---|---|
| **Parser** | Enforced: a path's joined label must be in `labels`, which excludes the match's own unknown. | Enforced for *new* (`parseMatch`: "has already been used"). Scope is lexical. **Not enforced** for reserved. | **Not enforced.** `parseProjection` and `parseComponent` never look a label up. |
| **Model builder** | By construction, unverified. | By construction, unverified. | By construction, unverified. |
| **`validateSpecification`** | Not checked. | Not checked. | Not checked. |
| **`assertWellFormed`** | Checked. | Checked. | Checked. |

`npm run audit` in `ports/typescript` runs the parser and `validateSpecification`
over the well-formedness vectors. Six ill-formed vectors pass both: the three
projection violations and the three reserved-label violations. The check at the
boundary rejects them.

## Other algorithms that produce or transform specifications

These are exported from `jinaga.js` and are not modelled here:
`alphaTransform`, `intersectSpecificationWithDistribution`, `reduceSpecification`,
`buildFeeds`, and the inverse-specification builders. **None feeds the split in
the current code.** If any ever does, it must preserve `WellFormed`, and today
there is no statement, and no proof, that it does. For each, the obligation is
one of: a proof here, or a test in the implementation that its output is
well-formed for well-formed input.

## Checking a sequence of steps

For a pipeline `s0 → f1 → ... → fn → split`, the split's precondition holds if

1. the producer of `s0` establishes `WellFormed s0`,
2. each `fi` preserves it: `WellFormed x → WellFormed (fi x)`, and
3. so `WellFormed (fn (... (f1 s0)))` holds when the split runs.

A cell that is not proved is a runtime obligation, and the type above turns it
into one the compiler tracks: the pipeline must end in `assertWellFormed`.

| step | establishes or preserves | how it is known |
|---|---|---|
| producer | Scoped, Well-named, Projected | proved / enforced in code / **unverified** |
| `f1` | ... | ... |

## The tiers' contracts (jinaga-spec#165)

A tier is a syntactic check a client runs on a read before it builds feeds.
When the check passes, no feed the client cuts is a product, and the feeds
cover the read. Through T4 they also have the keys of the replicator's
`canonFeeds` (`Bridged`); from T5 on they are cut as written, and need not. Each
tier states its precondition as one Bool, so the client has no unstated
obligation. The steps run in this order, and the theorem is stated on that
order:

1. `reduceGivenConditions`: a given's conditions move onto a gate match.
2. For T3 only, `gateGivenConditions`: the gate's label replaces the given's
   everywhere after the gate.
3. `withDistinctLabels`: rename apart.
4. The tier's check.

| Tier | Precondition (Bool) | Theorem | Port |
|---|---|---|---|
| T1, chains | every descendant well formed (`isWellFormedDeep`), givens named once, and `isChain (withDistinctLabels s)` | `chain_tier_renamed` (and `chain_tier`, from `isApart s ∧ isChain s`) | `chainErrors`, `isChain` in `chain.ts`; the caller renames |
| T2, polar chains | the same three checks, with `isPolarChain (withDistinctLabels s)` | `polarChain_tier_renamed` (and `polarChain_tier`, from `isApart s ∧ isPolarChain s`) | `polarChainErrors`, `isPolarChain` (`chainErrorsBy`) in `chain.ts`; the caller renames |
| T3, a condition on a given | `inGateTier c`: the same three checks, made on `c.gated` | `gate_tier` | `inGateTier`, `gateChainErrors` in `gate.ts` |
| T4, context chains | the same three checks, with `isContextChain (withDistinctLabels s)`; the client cuts the feeds of `(withDistinctLabels s).sortPaths` as written | `contextChain_tier_renamed` (and `contextChain_tier`, from `isApart s ∧ isContextChain s`) | `contextChainErrors`, `isContextChain`, `sortPaths` in `context-chain.ts`; the caller renames |
| T5, several conditions | the same three checks, with `isContextChainBy true (withDistinctLabels s)`; the feeds are cut as written | `contextChains_tier_renamed`: every feed joined, `ProductFree s`, the matches rooted, but not the canonical keys (see below) | `contextChainErrorsBy(true, ·)`, `isContextChainBy(true, ·)` in `context-chain.ts`; the caller renames |
| T6, forks | the same three checks, with `isForked (withDistinctLabels s)`; the feeds are cut as written | `forked_tier_renamed`: every feed joined, `ProductFree s`, the matches rooted, but not the canonical keys (see below) | `forkErrors`, `isForked` (`tierErrorsBy`) in `context-chain.ts`; the caller renames |
| T7, the dependent cut | `isApart s` and, for the order statement, `isApart t` and `s.isReorderOf t`; the feeds are `dependentFeeds` | `dependentFeeds_reorders`: related feeds (`LevelRel id`) in every writing apart that reorders; `dependentReadKeys_reorders`: the same keys | `dependentFeedsOf` in `feed-builder.ts`, `isReorderOf` in `writings.ts`, `isApart` in `established.ts` |
| T8, the dependent cut serves the read | for cover, `feeds_cover`'s checks (`isWellFormedDeep`, `isDistinctLabelsDeep`, `isRootedMatches` of each descendant); for joins, `isApart s` and `isForked s` (or `isTierBy`); the feeds are `dependentFeeds` | `dependentFeeds_cover`: a replica holding what they deliver reads the read; `tierBy_dependent_linked`: every feed joined. Not proved for this cut: theorem 5 (since proved in T12, `dependentFeeds_written`), deferral (since proved in T10, `dependentFeeds_defer`; the positional form is false, `dependent-positional-deferral`), page (since proved in T11, `dependentFeeds_local`), relabel and legal (`buildFeeds_relabel`/`_legal` for this cut) | `dependentFeedsOf` in `feed-builder.ts`; the checks as for T6 |
| T9, the dependent cut is canonical | `isApart s`; for nodup, `isWellFormedDeep` and `isDistinctLabelsDeep`; renamed first, the written forms' checks, and for `dependentFeeds_canonical_renamed` `givensNamedOnce` (`hg`) | `dependentFeeds_canonical`: every feed canonical; `dependentFeeds_nodup`: each binds a label once; `dependentFeeds_nodup_renamed`, `dependentFeeds_cover_renamed`, `dependentFeeds_canonical_renamed`. Not proved: theorem 5 (since proved in T12, `dependentFeeds_written`), deferral (since proved in T10, `dependentFeeds_defer`; the positional form is false, `dependent-positional-deferral`), page (since proved in T11, `dependentFeeds_local`), relabel and legal (`buildFeeds_relabel`/`_legal` for this cut) | `dependentFeedsOf` in `feed-builder.ts`, `isApart` in `established.ts` |
| T10, the dependent cut defers | `isWellFormedDeep` and `isDistinctLabelsDeep`; renamed first, `isWellFormedDeep`; for the positional form, `isHostedDeep` (renamed first, of the renamed read; implied by `isTierBy`) and an environment binding only the givens, as `bindGivens` does | `dependentFeeds_defer`: a feed binding a label of a match that needs `m` passes `m`'s negative conditions; `dependentFeeds_defer_renamed`. `dependentFeeds_defer_hosted` (and `_renamed`, and `dependentFeeds_defer_tier`): `feeds_defer`'s positional statement for a hosted read. False for this cut: the positional form for a read that is not hosted (`dependent-positional-deferral`), or with a label but the givens bound (`dependent-positional-deferral-bound`). Not proved: theorem 5 (since proved in T12, `dependentFeeds_written`), page (since proved in T11, `dependentFeeds_local`), relabel and legal | `dependentFeedsOf` in `feed-builder.ts`; the checks as for T6 |
| T11, the dependent cut's page | `isWellFormedDeep` and `isRootedDeep`; the feeds are `dependentFeeds` of the renamed read | `dependentFeeds_local`: a replica holding what they deliver finds, for each feed, the replicator's solutions; `dependentFeeds_local_distinct`: the same for a read whose descendants declare each label once, not renamed. Not proved: theorem 5 (since proved in T12, `dependentFeeds_written`), relabel and legal | `dependentFeedsOf` in `feed-builder.ts`; the checks as for T6 |
| T12, theorem 5 for the dependent cut | `isApart s`; renamed first, `isWellFormedDeep` and `givensNamedOnce` | `dependentFeeds_written`: every dependent feed has the read key of a feed cut as written (`Specification.writtenFeeds`) of some writing apart that reorders the read; `dependentFeeds_written_renamed`. False: that the rule sharing the read has a feed of that key (`dependent-unestablished-writing`). Not proved: the same for a read whose dependent feeds are all joined (enumeration, #145; `isFeedable`; normalize and collapse; T13 later proved it for the candidate rule side, `Rule.dependentShares_read`, for reads whose dependent feeds are joined), relabel and legal, and that renaming keeps a read hosted | `dependentFeedsOf` in `feed-builder.ts`, `isApart` in `established.ts` |
| T13, the rule side from the dependent cut (candidate, as it stood; T15b restates its theorems for production and deletes these names) | the read's descendants well formed (`isWellFormedDeep`) and givens named once (`givensNamedOnce`); the rule passes `Rule.check` at load (its share well formed); the rule's share, its fact, field and hash projections dropped and collapsed, is the read so dropped and collapsed or a reordering of it (`isReorderOf` of those forms, not of the forms as written: `sibling-conditions-swapped-rule`); the rule's feeds are `Rule.dependentFeeds` | `Rule.dependentShares_read_reorders` (and `Rule.dependentShares_read` for equal collapsed forms): every joined dependent feed of the read is shared by `Rule.dependentEstablished`, no writing enumerated; `Policy.dependentShares_read`: the policy admits the proof under the pair when every dependent feed is joined; `Rule.dependentEstablished_spec`: nothing established is a product; `isJoined_levelRel`: joinedness does not depend on the writing; `Specification.dependentCut_erase`: fact, field and hash projections ignored. Not proved: renaming of the share (R1 for this side; checked). Lost against today's pair: a read whose written feeds are all joined but which has a product dependent feed (`dependent-product-only-when-cut-rule`). Nothing switched: `Policy.shares` and `Rule.writingFeeds` keep their meaning | `ruleDependentFeeds` in `content-store.ts`, `givensNamedOnce` in `well-formed.ts` |
| T14, placement onto the givens (wired in by T15b) | for rows, `isWellFormed`; for results with child specifications, `isWellFormedDeep`; for the lists, a graph that holds each fact once (`(G.map (·.id)).Nodup`), which every store a history builds is (`Replicator.run_nodup`) | `placeGivens_read`, `placeGivens_readsOf`: `Specification.placeGivens` reads the same rows and results, in order and as often; `Replicator.placeGivens_read`, `Replicator.placeGivens_readsOf`: the same on every store, with no graph hypothesis; `placeGivens_mem_read`, `placeGivens_reads`: the same as sets, on any graph; `place_read`, `place_readsOf` for `place` with no graph hypothesis. Not proved: that every descendant stays well formed (checked on the feed cases). False: that placed, the candidate pair admits every read today's pair admits (`placement-team-alerts`) | `placeGivens` in `place-givens.ts` |
| T15b, the switch (production) | the read: `Proof.bound` (`Specification.isBindable`: written `isWellFormedDeep` and `isRootedDeep`, placed `isConnectedEach` (each descendant connected; not `isConnectedDeep`, whose written-cut feeds the placed form is not cut into), every feed of the feed form `isJoined`, and `givensNamedOnce`; the placed form is then well formed and rooted, T15a); each user query `Specification.isRunnable` (`Rule.userBound`), not `isBindable`; each rule: `Rule.check` at load (share `isWellFormedDeep` and `isRootedDeep`, `Rule.Cuttable`; placed, the same holds, `Rule.Cuttable.placed`, T15a); the feeds are `Specification.feedForm`'s, cut by `dependentFeeds`, a rule keeping the joined ones (`Rule.feeds`) | `Rule.shares_read_reorders`, `Rule.shares_read`, `Policy.shares_read`, `Policy.shares_bound`: a rule whose placed share, fact, field and hash projections dropped and collapsed, reorders the read's shares every joined feed of it, no writing enumerated; `binds_local`, `admits_local`, `read_local`, `page_local` (T6), through `Specification.feedForm_tracks` and `cutFeeds_descendants`; `reads_relevant` (T3); `distributes_erase`, `Rule.established_erase` (T5); `Specification.feeds_reorders`; `Policy.cuttable_of_isValid`. T18b deletes `Rule.shares_read_reorders` and `Specification.feeds_reorders`, false of cut G for pure products, and restates the rest for equal feed forms. Not proved: renaming of the share, and that a rule written in another order distributes and is relevant alike (both checked). Lost against the written pair: reads with a product feed (`dependent-product-only-when-cut-rule`, `placement-team-alerts`), refused 400 by `Proof.bound` | `feedForm` in `content-proof.ts`; `isBindable`, `isCuttable`, `cut`, `ruleFeeds`, `checkRule` in `content-store.ts`; `givensNamedOnce` in `well-formed.ts` |
| T16, the own-paths cut (candidate, not production) | for cover, `feeds_cover`'s checks (`isWellFormedDeep`, `isDistinctLabelsDeep`, `isRootedMatches` of each descendant), the same as T8's; for canonicity, `isApart s`; for joins, `isApart s` and `isTierBy`; the feeds are `ownFeeds` | `ownFeeds_cover`: a replica holding what the own feeds deliver reads the same; `ownFeeds_canonical`, `ownFeeds_nodup`, `tierBy_own_linked`. T7's order statement, T10, T11 and the rule side: since proved in T17; deferral in the forms that hold. Fails: theorem 5 (`documents-unless-linked`, `own-paths-team-alerts`) | `ownFeedsOf`, `cutAt`, `cutOwnFeed` in `feed-builder.ts` |
| T17, the own-paths cut's guarantees (candidate, not production) | for the page, `feeds_local`'s checks (`isWellFormedDeep`, `isRootedDeep`), the same as T11's; the feeds are `ownFeeds` of the read renamed (`withDistinctLabels`) | `ownFeeds_local`: a replica holding what the own feeds deliver finds, for each own feed, the solutions the replicator finds; the dependent cut's `dependentFeeds_local` is a corollary of the same `cutFeeds_local`. For deferral, `feeds_cover`'s first two checks (and `isHostedDeep` or `isTierBy` for the positional form): `ownFeeds_defer` (a feed that binds a label of `m` and of a later match passes `m`'s conditions), `ownFeeds_defer_hosted`, `ownFeeds_defer_tier`, from the generic `cutFeeds_keeps` and `cutFeeds_defer_hosted`. For the order statement, `isApart` of both reads, the same as T7's: `ownFeeds_reorders` and `ownReadKeys_reorders`, from the generic `cutFeeds_reorders` and `cutReadKeys_reorders`. For the rule side, `Rule.shares_read_reorders`' checks (`Rule.isCuttable`, `isReorderOf` of the placed, erased, collapsed forms, `isWellFormedDeep`, distinct givens): `Rule.ownShares_read_reorders`, a rule's own feeds (`Rule.feedsBy .own`) share each joined own feed of the read, from the generic `Rule.sharesBy_read_reorders`. `ownFeeds_defer_renamed` for the renamed read the port cuts. False: the dependency form of `dependentFeeds_defer` (`own-defer-through-a-sibling-condition`). Lost: the own cut sends the facts of a match needing an excluded one only through a negative condition, hosted or not (`own-defer-hosted-deleted-folder`). Withholding the details of an excluded entity is a requirement (the maintainer's decision: access control, invisible purges, load), so the own cut stays a candidate, not fit to switch; its generic proofs remain. | `ownFeedsOf` in `feed-builder.ts` |
| T18, withholding | `withholdChecks t Fs` on `t = s.withholdForm` (the placed form, renamed apart): each context of `t` hygienic (`contextOK`) and witness-closed (`witnessClosed`, rows and witness contexts witnessed by smaller contexts), each feed backed by rows and witness contexts, its filters by contexts whose guards it holds the states of (`backedBy`), and hygienic (`feedOK`); for a rule, the check on its share's placed form and the feeds cut from it | `withholds_of_checks`: each feed delivers, from any part of a graph that keeps what the placed form reaches through entities it does not exclude, what it delivers from the graph (`Withholds`), for every graph; `withholds_of_backed` from the semantic hypotheses; `Specification.feeds_withholds`, `Rule.feedsBy_withholds`. The dependent cut of the placed form passes it on every vector and screened read; the written cut fails it on `withhold-product-revoked-membership`, the own cut on `own-defer-hosted-deleted-folder`. Known leaks the statement approves, both refused since T18b (`isGrantsBefore`, `isGrantsOutside`): `withhold-product-deleted-document`, `withhold-revoked-grant-on-the-match`; fix A closed `withhold-frozen-group` and `withhold-closed-group-item`. Known gaps: `withhold-deleted-again` (nested filters, a later stage), `withhold-purge-sibling-condition` (closed by T19's guard, under purge conditions). Not proved: that every dependent feed passes the check | `withholdChecks`, `withholdForm`, `reached`, `withholdsOn` in `withhold.ts` |
| T18, grants (design (d)) | `t = s.withholdForm`, `t.isGrantsBefore` and `t.isGrantsOutside` (T18b, both refused: in `Proof.bound` through `Specification.isBindable`, and in `Rule.check` as `grantAfter` and `grantInside`; decided by `isGrantsBefore_iff`, `isGrantsOutside_iff`; ported in `grant.ts`, `content-store.ts`; both at every level the walk cuts, restorations included (`Specification.grantLevels`); negative vectors `grant-written-after-proof`, `grant-on-host-proof`, `rule-grant-written-after`, `rule-grant-on-host`, `grant-after-in-restoration-proof`, `rule-grant-after-in-restoration`, and for a grant inside a positive condition beside a nested host's negative condition `withhold-revoked-grant-beside-a-nested-host`, `grant-beside-nested-host-proof`, `rule-grant-beside-nested-host`; the grant relation reads gates from every level, `grant-through-a-child-gate`); no self-exclusion check (G passes P on self-excluding reads too) | `withholdsP_of_checks`: feeds that pass `withholdPChecks t` satisfy `WithholdsP t`, each delivering only what `t` permits (`Specification.permitted`, each witness context extended by what the host permits with it: the matches it needs, its grants wherever written, and, transitively, theirs, `GrantCtx.hostNeeds`, which reads no cut) and the same facts from any part of a graph that keeps what is permitted (since T19 the part need not keep what witness levels bind). Production (cut G) passes the check on every bound feed case, established read and random grant read screened, and since T18c on every bound probe C read too (`grant-revoked-exemption`, `rand5.17` minimized; the check's witness contexts are the plain contexts of what the read permits, `Specification.permittedContextsBy`): checked, not proved. Of G, with no grant hypothesis: `grantFeeds_cover` and `_local` (every descendant `WellFormed`, `DistinctLabels`, `RootedMatches`; with `Fresh` and `Settled`, and for cover the givens held), `_monotone` (every descendant `WellFormed`, `DistinctLabels`, `RootedMatches`), `_canonical` (`Specification.Apart`), `_nodup` (every descendant `WellFormed`, `DistinctLabels`), `_defer_hosted` (every descendant `WellFormed`, `DistinctLabels`, `Hosted`, and only the givens bound), `tierBy_grant_linked` (`TierBy`, every descendant `WellFormed`, `DistinctLabels`), `Rule.grantShares_read` (a cuttable rule with the read's feed form, the feed joined and canonical). Production since T18b: `Specification.feeds_monotone`, `Rule.shares_read`, `Policy.shares_bound` (equal feed forms; order is false of cut G), `Rule.feeds` the joined feeds, every feed of a bound read joined. Known limits: depth 2 and below keep the existing rule; for a pure product the written order decides the grant (`grant-pure-product-document-first`) | `grantCtx`, `grants`, `hostNeeds`, `permitted`, `withholdsPOn`, `withholdPChecks` (with `permittedContextsBy`), `isGrantsBefore`, `isGrantsOutside`, `grantFeedsOf` in `grant.ts`; `grantCtx` in `feed-builder.ts`; `isBindable`, `ruleFeeds` in `content-store.ts` |
| T18b, every feed of a bound read served | the read: `Proof.bound`, whose `Specification.isBindable` asks the read and each feed of its feed form `Specification.isFeedBindable`, the check the feed endpoint makes (`Proof.feedBound`); decided by `Proof.bound_iff`, `Specification.isFeedBindable_iff`, `Proof.feedBound_iff`; ported in `content-store.ts` (`isBindable`, `isFeedBindable`, `feedBound`); negative vectors `feed-not-bindable-proof`, `joined-through-negation-proof` | `Proof.feedBound_of_bound`: each feed of a bound read, run with the facts the read gives its givens, is feed-bound; `Replicator.feed_of_bound`: `/feeds` answers none of them 400. Cost: 8 measured reads refused (`docs/tiers.md`, T18b) |
| T19, purge conditions | every descendant `isWellFormedDeep` and `isRootedDeep` (existing); `withholdPChecks t Fs pg` under the purge form's tags (`t = s.purgeForm pcs`, `pg = t.purgeTags pcs`; `withholdsP_of_checks`, any `pg`); for the purge of a root `r` on a graph, `purgeSpares t pg pcs g env r` (decided by `purgeSpares_iff`; ported in `purge.ts`; negative vectors `purge-unguarded-root`, `purge-positive-sibling`, `purge-root-as-given`, `purge-line-by-product`, `purge-in-negative`, `purge-untyped-descendant`, `purge-two-valued-role`, where `check-feeds purge` and `npm run purge` assert the feeds send a purged fact; no check on the read enforces it, and none on the read's text can: a sound one needs the model's roles, `docs/tiers.md` T19) | `feedsUnder_cover`, `_monotone`, `_local`, `_canonical`, `_nodup` (cut G of the purge form, each match's purge conditions walked first and guarding its other conditions, `guardTrips`); `feedsUnder_nil` (with no purge conditions it is `Specification.feeds`); `purge_withheld`: feeds satisfying `WithholdsP t Fs pg` deliver nothing the purge removes and the same facts from the purged graph; `feedsUnder_purge` from the check. Walking purge conditions first reads what the read reads and keeps its well-formedness: `lastBy_reads`, `lastBy_wellFormed`, `lastBy_rooted`, shared with T2's `positivesLast`. Not proved: hosted deferral and tier linkage of `feedsUnder`. The replicator's policy does not carry purge conditions yet. Purge on save (screened, not specified): the store keeps no purged fact and its feeds send none on every screened history, but convergence after the replica's purge and arrival-order independence of #20's purge are false (`check-feeds purge`; `docs/tiers.md`, T19). Trigger fetching (screened, not specified): with a store of facts alone, convergence or arrival-order independence is false for one purge condition; a purge record per root passes every screen, under purge conditions `isTopped` (test file) | `purgeForm`, `purgeTags`, `feedsUnder`, `triggers`, `purgeKeeps`, `purge`, `purgeSpares` in `purge.ts`; `lastBy` in `chain.ts`; `guardTrips` in `feed-builder.ts`; `purgeGuards` in `grant.ts` |

`isChain` alone is not enough: a chain that is not apart can have written
feeds whose keys differ from the canonical ones (`vectors/chain/reused-label`).
Renaming establishes apartness (`withDistinctLabels_apart`), which is why the
check reads the renamed specification. A refusal is located: `chainErrors`,
`polarChainErrors`, `gateChainErrors`, `contextChainErrors` and `forkErrors` name the clause, the match and the labels at fault.

The rows the gated specification reads are proved equal to the conditioned
specification's (`read_gateGivenConditions`). For child specifications this
is checked on vectors, not proved. `docs/tiers.md` holds each tier's
decisions and what each one admits.

T1 to T4 give the canonical feeds, so two writings of one read ask for the
same feeds. T5 does not: its feeds are joined, product-free and cover the
read in every writing, but which feeds a writing asks for depends on the
order of its negative existential conditions (`docs/tiers.md`, T5). A
replicator that admits a request by comparing its feeds with a rule's must
therefore accept every writing's feeds, or it may refuse one writing of a
read it accepts in another. `Rule.established`, which establishes a rule's
feeds over every writing of the rule, accepted every writing measured but
those of two reads with an ill-typed roleless join, which accept them once
retyped; that is measured (`scripts/measure-tiers/order.mts`), not proved
(`docs/tiers.md`, T5, distribution).

T6 adds forks: a later match joins any match in scope but a given, an
earlier match of its level or, in a condition or a child, of its context. Its
theorem is T5's, of every writing that keeps the specification forked, and
the same caveat applies: which feeds a writing asks for can depend on the
order of a level's matches too. It adds a cost no check refuses: an
excluding feed cut as written holds every match written before the
condition's host, so on a fork it can hold a branch the condition does not
name, and cost more (K, the unknowns a feed fans out over) than the same
feed cut at what the condition depends on (`docs/tiers.md`, T6, the excess).
A client that wants to warn its author can compare the feeds of
`buildFeeds` with those of `dependentFeedsOf` (`ports/typescript/feed-builder.ts`)
by `excessOf` (`scripts/measure-tiers/cost.mts`); nothing in the tier
requires it.

T7 is not a new check. It is the cut. Cutting each excluding feed at what its
condition depends on (`dependentFeeds`) makes the feeds of a read apart
independent of the order of its matches and conditions at every depth.
Every writing apart that only reorders has related feeds
(`dependentFeeds_reorders`), and the same keys
(`dependentReadKeys_reorders`; every dependent feed of a read apart is
canonical, `dependentFeeds_canonical`, T9).
So T5's and T6's caveat does not apply to the dependent cut, within
`Specification.Reorders`. A writing that moves a condition to another match
is not a reordering, and it can change the keys; `placedFeeds` addresses
that. Cover and joins are proved since (T8), and canonicity, nodup and the
renamed forms (T9), deferral (T10) and the page (T11); and theorem 5
(T12): each dependent feed has the key of a feed cut as written of some
writing apart that reorders the read. What the client cannot yet rely on:
that the rule which shares the read establishes each dependent feed (false
for some reads apart, vector `dependent-unestablished-writing`; T12 left it
open for reads whose dependent feeds are all joined, and T13 and T15b have
since proved it for the rule side cut from the rule's own feed form, for
reads whose placed, collapsed form reorders the rule's share's,
`Rule.shares_read_reorders`), and relabel and legal
(`buildFeeds_relabel`/`_legal` for this cut). Since T15b reads and rules are
both cut this way, from their feed forms (`Specification.feedForm`).

## What is not covered

Conditions on givens are modelled only for the inverse algorithm
(`GivenConditions.lean`), and the labels declared inside child specifications
in a projection only for feeds. There each child specification is a
specification of its own (`Specification.descendants`). `isWellFormed` checks
one specification, and `isWellFormedDeep` checks it and each descendant: the
hypothesis of the feeds theorems (`isWellFormedDeep_iff`), and what
`ports/typescript/well-formed.ts` and `feed-builder.ts` check. Feeds need one
more check, `isConnectedDeep` (`Connected.lean`, `isConnectedDeep_iff`): no
feed and no descendant is a product of two chains, and no feed is joined only
through a negative condition. A given no match uses is allowed
(jinaga-spec#60). `feed-builder.ts` runs
it after the other two. That every writing of a read has `canonFeeds` of the
same keys (`canonFeeds_writing`) asks one more: `Specification.givensNamedOnce`
(`givensNamedOnce_iff`, `givensNamedOnce` in `well-formed.ts`), no two givens
of one name, which `isWellFormedDeep` does not check. A read's feeds are those of its specification renamed apart
(`withDistinctLabels`) and its repeated conditions collapsed
(`Specification.collapsed`, jinaga-spec#143). The collapse's own theorems
that start from a specification as written (`collapse_readsOf`,
`collapsed_eq`) also take that each descendant declares each label once,
which `isDistinctLabelsDeep` checks (`isDistinctLabelsDeep_iff`); the
server's path never needs it, since the renaming establishes it. The content store's read admits a reader only if
some rule returns the key (`Policy.admits`, jinaga-spec#88): some descendant
of the presented specification has the canonical form (`Canonical.lean`) of
some descendant of the rule's share specification; under the assignment that
correspondence fixes, the rule's user query yields the reader (or the rule
has none); and the rule descendant's own matches, from that assignment, bind
an unknown to the key (`Specification.keyProof`). The presented
specification's projection plays no part (`admits_erase`). It checks
`Proof.bound` first (`Proof.bound_iff`): the given count, `isWellFormedDeep`
and `isRootedDeep` (every match at any depth has a path condition,
jinaga-spec#101), `isConnectedEach` of the specification placed onto its
givens, every feed of its feed form joined, and the givens named once
(`Specification.isBindable`);
of each user query, the same without the feeds (`Proof.runnable`); and
`isKeyRunnable` of each key specification, before reading it. The policy is
checked once, when a replicator loads it (`Policy.check`, `Rule.check`,
decided by `Rule.check_eq_none`; the port's `checkPolicy` and `loadPolicy`):
it is refused, naming the rule, unless every rule's share specification has
every descendant well formed and rooted, its user query is runnable
(`Rule.userBound`). `admits_local` and `read_local` assume every rule's
descendants well formed and rooted (`Rule.Cuttable`), which a policy it
accepts gives (`Policy.cuttable_of_isValid`); no other theorem asks anything
of the policy. `Specification.normalize_relabel` covers a legal renaming
only: a caller that renames a specification and expects its normal form to
stay checks `Specification.isLegalRenaming` (`isLegalRenaming_iff`; the
port's `isLegalRenaming` in `writings.ts`). Its check, `Proof.confirms`, assumes every descendant well
formed (`confirms_eq_yields`).
`ports/typescript/content-store.ts` runs the same checks (`bound`), and
also refuses a proof with conditions on a given, which Lean's `Specification`
cannot express (`hasGivenConditions`). A save stores the facts of the batch
the store does not hold, each once (`Graph.newIn`), if they pass `isClosed`,
every predecessor they name in the store or among them, and `isIdsUnique`,
no two different facts with one id; otherwise nothing
(`Graph.accepts_newIn`, `Replicator.run_save`). So the store is closed under
predecessors and holds each fact once after any history
(`Replicator.run_closed`, `Replicator.run_nodup`), and what a save adds is
fresh (`fresh_of_accepts`, `Replicator.save_fresh`), as the proof cache's
invalidation needs (`cached_read`); `isFresh` (`isFresh_iff`) remains the
check for `Fresh`, the hypothesis of `candidates_complete`.
`ContentStore.save` runs the same steps (`newIn`, `accepts`). `isWellFormed`
ignores conditions on givens. The reserved-label
rule makes the second harmless for the split's own labels: no declaration site,
modelled or not, can collide with a name it may not use.

## The fact read (`POST /read`, jinaga-spec#83)

`Replicator.readFacts` (`FactRead.lean`) answers a proof with the
specification's results, at every depth of child specification, a field or a
hash standing for the fact it is read from (`Component.labels`). It runs
these checks, in this order, and the port (`ports/typescript/fact-read.ts`,
`FactReader.readFacts`) runs the same:

| check | answer if it fails | what it establishes |
|---|---|---|
| a user | 401 | |
| `Proof.bound` | 400 | the given count, `isWellFormedDeep`, `isRootedDeep`, the placed form `isConnectedEach`, every feed of the feed form joined, `givensNamedOnce` (`Proof.bound_iff`), and of each user query the same without the feeds (`Proof.runnable`); every descendant `WellFormed`, the hypothesis of `projectsOutputs_sound`, and `RootedMatches`, the hypothesis T3 (`reads_relevant`) and `readFacts_local` read from it (jinaga-spec#101) |
| `Policy.distributes` | 403 | at least one feed; every feed has the canonical form of some rule's feed, tuple included (`Specification.correspondences`), different feeds possibly different rules, under whose assignment (the one the correspondence fixes) that rule's user query yields the reader, or the rule has none (`Policy.Consistent`, `distributes_consistent`) |
| `Specification.projectsOutputs` | 403 | every projected label, at every depth, is not an input (`Specification.isInput`: a given, or an unknown its matches equate with one), or is reached by a path condition `m->roles = l` from a projected label `m` of the same descendant that is not an input |

Requirements, each a theorem in `Proofs/FactRead.lean`:

1. **Soundness** (`readFacts_authorized`): results are returned only to a
   reader (a user or anonymous) whose proof is `Policy.Consistent`, and every fact any
   result names, as a fact, a field or a hash, at any depth, is bound to a
   projected label that is not an input (`Proof.Includes`), or
   is an ancestor of such a fact (`Graph.Ancestor`)
   (`Policy.FactReadAuthorized`).
2. **No feeds, no read** (`readFacts_feedless`): a bound proof with no feeds
   is refused.
3. **Structural refusals are final** (`readFacts_final`): a bound proof with
   no feeds, or with a feed whose canonical form no rule's feed has (`Policy.shares`),
   is refused on every store.
4. **Nothing else reads the store** (`readFacts_bound`): on a bound proof the
   answer is `Policy.distributes` and `projectsOutputs`, and the results; so
   any other refusal depends on the store only through the rules' user
   queries.

`projectsOutputs` is sufficient, not necessary: it refuses an ancestor of an
output reached only through an unprojected label, or from another
descendant's output. Deciding those would read the store, and a refusal would
reveal whether the result is empty. A banned reader is admitted and reads no
rows (`fact-read/ban-and-unban`).

## Remaining work

1. **`jinaga.net`:** the same check at the same boundary, and the split
   simplified to match. Filed as issues.
2. **State `WellFormed` postconditions** for the algorithms above, and prove them
   or test them.
3. **Prove the split's own output well-formed**, so a head or tail can be passed
   on.
4. **Model conditions on givens and the remaining projections.**
