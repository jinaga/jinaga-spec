# Tiers of specifications (jinaga-spec#165)

A specification's feeds can be computed in more than one way: cut as written
(`buildFeeds`, which jinaga.js and Jinaga.NET implement), or in canonical
order (`canonFeeds`, which the replicator defines, jinaga-spec#156). The two
agree on some specifications and not on others, and on some of them a feed
is a product. The tiers sort specifications by how much it costs to be sure
the two agree and that no feed is a product. Each tier is a syntactic check
a client can run without the feed builder, with a located refusal, and a
theorem about every specification it accepts.

This page holds the stage plan, the decisions taken for the first tier and
their reasons, and the expression record: how much of what people write each
tier accepts.

## Stages

| Stage | Tier | What it accepts | State |
|---|---|---|---|
| T1 | **Chain** (`isChain`, `JinagaSpec/Chain.lean`) | Each match joins the one before it, by its first and only path condition; an existential condition names only the match it is written on; at most one existential condition per match. | Proved (below). |
| T2 | **Polar chain** (`isPolarChain`, `JinagaSpec/Chain.lean`) | T1 with clause 3 relaxed: at most one positive and at most one negative existential condition on a match, in either order. The issue asked for any number of positive conditions; see below. | Proved (below). |
| T3 | **Gate chain** (`isGateChain`, `JinagaSpec/Gate.lean`) | One condition on one given: through the gate (`gateGivenConditions`: reduced onto a gate match, the gate named wherever the given was), a chain. | Proved (below). |
| T4 | **Context chain** (`isContextChain`, `JinagaSpec/ContextChain.lean`) | A chain whose first match of each level may also join the level's context (the givens, the enclosing unknowns, an existential condition's host and the context of its level), its path conditions in any order, none written twice, and, as in T2, at most one existential condition of each polarity on a match (T4 contains T2). Normalized by sorting each match's path conditions and moving its positive condition last (`Specification.sortPaths`). | Proved (below). |
| T5 | **Several conditions** (`isContextChainBy true`, `JinagaSpec/ContextChain.lean`) | T4 with clause 3 dropped: any number of existential conditions on a match, of either polarity, written in any order. Its feeds are cut as written, with no normalization; the order of a match's conditions can change them, and they are not claimed canonical. | Proved (below): no feed cut as written and no level is a product, in every writing; the feeds cover the read. |
| T6 | **Forks** (`isForked`, `JinagaSpec/ContextChain.lean`) | T5 with clause 1 widened: every later match of a level joins some match in scope, an earlier match of its level or, in a condition or a child, a match of its context, never only a given, and may also join anything in scope; an existential condition's first match joins its host, and the condition may name the earlier matches of its host's level (the key gate). Feeds cut as written; they can depend on the order of a level's matches too. No cost gate: the excess of the written cut is measured, not refused. | Proved (below): no feed cut as written and no level is a product, in every writing that keeps it forked; the feeds cover the read. |
| T7 | **Dependent cut** (`dependentFeeds`, `JinagaSpec/Feeds.lean`) | Not a new check: every read apart, each excluding feed cut at what its condition depends on (`Cut`) instead of as written. | Proved (below): every writing apart that only reorders (`Specification.Reorders`) has related dependent feeds, and the same keys when they are canonical. Cover and linkage: T8. |
| T8 | **Dependent cut covers** (`dependentFeeds_cover`, `JinagaSpec/Proofs/DependentCover.lean`) | Not a new check: T7's cut, every read apart. | Proved (below): the dependent feeds cover the read under `feeds_cover`'s hypotheses, and no dependent feed of a tier apart is a product. T8 did not prove canonicity of the dependent feeds, theorem 5 or the other feed theorems for this cut; T9 has since proved canonicity, T10 deferral, T11 the page and T12 theorem 5. |
| T16 | **Own-paths cut** (`ownFeeds`, `JinagaSpec/Feeds.lean`), a candidate | Not a new check, and not production: each excluding feed cut at what its condition's own paths need (`Cut.ownFeed`), not at everything its host needs through its other conditions. | Proved (below): cover under `dependentFeeds_cover`'s hypotheses, canonicity, labels once, no product in a tier. Theorem 5 fails, by design. T7, T10, T11 and the rule side screened, not proved (T17 has since proved each, deferral in the forms that hold). Admits team alerts. |
| T17 | **The own-paths cut's guarantees** (`Proofs/DependentPage.lean`) | Not a new check: T16's cut. | Proved (below): the page (`ownFeeds_local`), with the dependent cut's as a corollary of one generic theorem (`cutFeeds_local`); deferral of what a feed binds (`ownFeeds_defer`) and positionally of a hosted read (`cutFeeds_defer_hosted`); the order statement (`ownFeeds_reorders`, `ownReadKeys_reorders`, from `cutFeeds_reorders`); the rule side (`Rule.ownShares_read_reorders`, from `Rule.sharesBy_read_reorders`). False: deferral in the dependency form (`own-defer-through-a-sibling-condition`). Lost: a match needing an excluded one only through a negative condition is sent, hosted or not (`own-defer-hosted-deleted-folder`). The maintainer decided that withholding the details of an excluded entity is a requirement, so the own cut stays a candidate, not fit to switch; its generic proofs remain. |
| T18 | **Withholding** (`Withholds`, `JinagaSpec/Withhold.lean`; `Proofs/Withhold.lean`, `Proofs/WithholdContexts.lean`) | Not a new check on reads: a property of a cut's feeds. A feed delivers, from any part of a graph that keeps what the read's placed form reaches through entities it does not exclude (`Specification.reached`: rows guarded by every negative condition of their level, and witness contexts), what it delivers from the graph. | Proved (below): withholding from contexts that back each feed (`withholds_of_backed`), and the sound check `withholdChecks` (`withholds_of_checks`, `Specification.feeds_withholds`), the rule side as a corollary (`Rule.feedsBy_withholds`). The dependent cut of the placed form passes the check on every vector and 15,000 random reads (60,000 graphs); the written cut, and jinaga.js, send a match beside an excluded one (`withhold-product-revoked-membership`); the own cut fails on `own-defer-hosted-deleted-folder`. Production leaks, approved by the statement and open until G is production (T18b): a partner's or item's own negative condition opens a path around an excluded row's guard (two `withhold-*` vectors; fix A closed two more). Known gaps, decided: `withhold-deleted-again` (a later stage), `withhold-purge-sibling-condition` (T19). Open: that every dependent feed passes the check. |
| T19 | **Purge conditions** (`feedsUnder`, `JinagaSpec/Purge.lean`; `Proofs/Purge.lean`, `Proofs/DependentGuard.lean`) | Not a new check: cut G with a root's purge conditions (jinaga-spec#20) walked first and guarding the root's other conditions (`guardTrips`); its trigger is always sent. | Proved (below): cover, monotone cover, the page, canonical feeds and labels once of `feedsUnder`, production's cut with no purge conditions (`feedsUnder_nil`); purged facts are not in feeds (`purge_withheld`; `feedsUnder_purge`, under `withholdPChecks` under the purge tags, checked of `feedsUnder` and not proved, and `purgeSpares`, a hypothesis per graph). Rejected: the guard both ways (monotone cover fails) and reversed (P fails). False: that any check on the read's text implies `purgeSpares` (`purge-untyped-descendant`, `purge-two-valued-role`); a sound check needs the model's roles, which the replicator does not have. The replicator does not carry purge conditions yet. Purge on save with trigger fetching (screened): fails convergence or arrival order with any store of facts alone, even for one purge condition; a purge record per root passes every screen. Decided: T19 lands as it stands, with no purge guarantee in production; purge records are T19b. |
| T19b | **Guarded reads** (`Specification.isGuardedRead`, `JinagaSpec/Purge.lean`; `Proofs/Purge.lean`) | No given of a root type; each match of a root type, in the read and its child specifications, carries each purge condition on its type; no other condition holds a path through a root type; a match of a root type inside a condition only where every condition leading to it, and every condition beside those, is positive or a purge condition (`unitConditionsOk`). Purge conditions of #20's shape (`isShaped`), topped (`isTopped`) and unchained (`isUnchained`: no trigger is a root). Every replica purges each root on save (`savePurged`). | Proved: each check decides its hypothesis (`isGuardedRead_iff`, `Match.isGuardedBy_iff`, `unitConditionsOk_iff`, `isShaped_iff`, `isTopped_iff`, `isUnchained_iff`, `sparesTriggers_iff`). Screened, not proved: trigger delivery for guarded reads under unchained purge conditions (false without: `purge-trigger-is-root`; the proof is blocked on a guard-feed lemma); the store is `purgeRoots` in any arrival order under `sparesTriggers`, weakened to the roots a purge keeps; a guarded read and a secondary read given each root it returns converge under `sparesTriggers` and `purgeSpares`; a guarded read returns no root with a trigger. Purge records were tried first and dropped (who may read a record does not converge without per-reader state). |

Each later stage widens the one before; the expression record below says how
many specifications each would accept, measured with the phase-0
classifier's relaxations (`scripts/measure-tiers/measure.mts`, `tiers`).

## T1: chains

A specification is a **chain** when, after `reduceGivenConditions`, each of
its levels is a chain of matches, each joined to the one before it:

1. **Each match joins the one before it.** A match's first condition is a path
   condition, and it is its only path condition. It joins the match
   immediately before it in its level; the first match of a level joins a
   given (the specification's own matches), an unknown of any enclosing level
   (a child specification's; a given if no enclosing level has a match), or
   the match the condition is written on (an existential condition's).
2. **An existential condition names, from outside itself, the match it is
   written on, and no other**, and has a match.
3. **A match has at most one existential condition**, of either polarity.

`chainErrors` gives each refusal located at a match, with its clause
(`ChainClause`) and the labels at fault; `chainErrors_nil_iff` proves it
decides `Specification.Chain`, and `isChain_iff` the Bool. The port is
`ports/typescript/chain.ts`; the vectors are `vectors/chain/`.

**The tier is `isApart ∧ isChain`**, on the specification after
`reduceGivenConditions` and renaming apart. A client renames apart
(`withDistinctLabels`, as jinaga.js does before it builds feeds), which makes
a read apart when its descendants are well formed and its givens are named
once (`withDistinctLabels_apart`, a three-line lemma from
`withDistinctLabels_ready` and `withDistinctLabels_distinct`), and then
checks `isChain` (`chain_tier_renamed`). `isChain` alone is not enough: `g ←
a [!E {d ← a}] ← b [!E {d ← b}]`, whose sibling conditions both declare `d`, is
a chain and not apart, and its feeds cut as written have other keys than the
canonical ones (`reused-label`). Renamed apart, it is a chain apart.

**Proved** (`JinagaSpec/Proofs/Chain.lean`, `JinagaSpec/Proofs/ChainFeeds.lean`),
of every chain whose descendants are well formed and declare each label once
and whose givens are named once (`Specification.Apart`, decided by
`isApart`):

- `chain_tier`: `Bridged s` and `(buildFeeds s).map readKey = (canonFeeds
  s).map readKey`, from `isApart s` and `isChain s`.
- `chain_tier_renamed`: the same as a client checks it. If `s`'s descendants
  are well formed, its givens are named once, and `isChain (withDistinctLabels
  s)`, then `Bridged s` and the renamed read's feeds cut as written have the
  keys of `canonFeeds s`.
- `chain_canonFeeds`: `canonFeeds s = buildFeeds s`, the same list. This is
  stronger than the permutation of keys the issue asked for: a chain is
  already in canonical order (`Specification.inCanonOrder_chain`), whatever
  the labelling, with nothing to collapse.
- `chain_hookedFeeds`: every match of a feed in canonical order but the first
  has a path condition joining a match before it. So `chain_bridged`: no
  feed is a product.
- `chain_freeLabels`: clause 2 follows from clauses 1 and 3, but for the
  requirement that the condition have a match.

**Argued, not proved** (`docs/findings.md`, "The first tier: chains"):

- The cost of a feed: its tuples on a graph are at most the product, over its
  matches, of the most facts one fact joins along the path condition that
  hangs the match from an earlier one.
- Need-based deferral is positional deferral on a chain; checked as
  `dependentFeeds s = buildFeeds s` on every chain vector and on 2,000
  random chains apart (`scripts/measure-tiers/random-chains.mts`, seed 7).

**Not every feed is a chain.** The specification's levels are chains; its
feeds need not be. An excluding feed holds the feed so far and the
condition's level, which forks at the condition's host, and a child's level
forks at the unknown it joins: `g ← a ← b [!d]` with a child `c → a` has the
feed `{a, b, c}`, which forks at `a` (`child-joins-earlier`). What T1 buys is
that each feed hangs every match from an earlier one.

### Decisions, with their reasons

1. **The name.** `isChain` and `Specification.Chain`, in `JinagaSpec/Chain.lean`,
   ported to `ports/typescript/chain.ts`. The predicate is
   `Specification.Chain` because `JinagaSpec.Chain` already names a
   relation of `Proofs/CanonOrder.lean`. The name does not claim that feeds
   are chains (above).
2. **A child's first match may join any unknown of any enclosing level**
   (variant A), not only the last match of the level it hangs from
   (variant B). The rewrite of a fork as one child specification per branch
   hangs two children off two different matches of their parent (jinaga.net
   `MultiProjectionTest.cs:134`; also jinaga.js
   `parserProjectionLabelSpec.ts`, "Parser projection labels should
   accept"). Every enclosing unknown is in the context of the child's level,
   so its order is still forced. The mutant "a child joins the last match of
   the level enclosing it" is caught by `child-joins-earlier`.
3. **Clause 3 counts existential conditions of either polarity.** Two of them
   on one match need an order among themselves, which is T5's question. The
   issue's text says "at most one negative condition", which is inconsistent
   with its own table; this follows the table. The mutant that counts only
   negative conditions is caught by `negative-and-positive`.
4. **The predicate states clauses 1 and 3** and that each existential
   condition has a match; clause 2 is the lemma `chain_freeLabels`. The
   check keeps clause 2 (`ChainClause.namesOnlyHost`) so that a refusal is
   located at the condition, not at the first match inside it. Dropping
   clause 2's naming requirement from the check changes nothing, so it is not
   among the mutants.
5. **The check reads the specification after `reduceGivenConditions`**, so a
   condition on a given is never in T1: the match the reduction adds still
   carries the moved conditions, which name the given `g` and not the gate
   `given` they are now written on (clause 2), and the first match still
   joins `g`, not the gate (clause 1). `given-condition` and
   `given-condition-alone` pin this; the mutant checked before the reduction
   accepts both. That the moved conditions name `g` and not the gate is for
   T3 to deal with; T1 does not fix it.

Two requirements were added to the clauses as the issue states them, and
are reported as additions to the decisions:

- **The path condition comes first** (clause 1). **A proof-only clause**:
  it is needed by the proof that a chain is in canonical order
  (`inCanonOrder_chain`, which reads each match as `arrange` writes it, path
  conditions first). No input is known on which the feeds differ without
  it: on `path-not-first`, and on a path-last variant with positive and
  negative conditions and a child, the feeds cut as written have the
  canonical keys. It is kept because the proof uses it and it costs nothing
  in jinaga.js, whose parser already requires it (`matchStructureError`);
  CLAUDE.md lets a narrower statement stand while it is genuinely simpler to
  prove. Because the expression record counts every refusal, a later stage
  should try to remove it. Caught: `path-not-first`.
- **An existential condition has a match** (clause 2). An empty one on a
  match after the first is hosted, in canonical order, at the first match of
  the level, not where it is written, and the feeds differ
  (`empty-existential`, `writtenEqualsCanonical: false`).

### The hypothesis and its check

| Hypothesis | Check | Proof | Port | Negative vector |
|---|---|---|---|---|
| `s.Chain` | `isChain`, `chainErrors` | `isChain_iff`, `chainErrors_nil_iff` | `chain.ts` | `vectors/chain/`: one per clause (`names-earlier`, `child-joins-given`, `two-paths`, `path-not-first`; `names-second-outside`, `empty-existential`; `two-negatives`, `negative-and-positive`), and `given-condition` |
| `s.Apart` | `Specification.isApart`; established by renaming apart (`withDistinctLabels_apart`) from well-formed descendants and givens named once | `Specification.isApart_iff` | `isApart` (`established.ts`), `withDistinctLabels` (`distinct-labels.ts`) | `reused-label`: a chain, not apart, feeds cut as written not canonical; renamed apart, a chain apart |

## T2: polar chains

A **polar chain** (`Specification.PolarChain`, `isPolarChain`) is a chain
whose clause 3 is relaxed to:

3'. **A match has at most one positive and at most one negative existential
   condition**, in either order, each a polar chain from the match.

Clauses 1 and 2 are T1's. The check is T1's, with clause 3 a parameter
(`chainErrorsBy polar`; `chainErrors` is `chainErrorsBy false`,
`polarChainErrors` is `chainErrorsBy true`), and its refusal names
`onePerPolarity`. `polarChainErrors_nil_iff` and `isPolarChain_iff` prove it
decides the predicate. The port is `ports/typescript/chain.ts`
(`chainErrorsBy`); the vectors are `vectors/polar-chain/`.

**Proved** (`Proofs/Chain.lean`, `Proofs/ChainFeeds.lean`,
`Proofs/PositivesLast.lean`), of every polar chain apart:

- `polarChain_tier`: `Bridged s` and `(buildFeeds s).map readKey =
  (canonFeeds s).map readKey`, from `isApart s` and `isPolarChain s`;
  `polarChain_tier_renamed`, the same as a client checks it, after renaming
  apart.
- `chain_canonFeeds` (now over `ChainBy polar`): `canonFeeds s = buildFeeds
  s`, the same list. **No normalization is needed**, and nothing the client
  cannot compute: the canonical order of a polar chain is the chain as
  written with each match's positive condition moved after its negative one
  (`Specification.inCanonOrder_chainBy`: `s.inCanonOrder =
  s.positivesLast`), and the written cut reads a positive condition only
  by lifting it into its host's level, wherever on the match it is written
  (`buildFeeds_positivesLast`: `buildFeeds s.positivesLast = buildFeeds
  s`, for every specification, not only chains). Nothing collapses: a
  positive and a negative condition never share a repeat key
  (`repeatKey_flag`).
- `chain_hookedFeeds`, `chain_bridged` (over `ChainBy polar`): every match
  of a feed but the first joins a match before it. A positive condition's
  level is lifted into its host's level, hung from the host.
- `Specification.Chain.polar`, `isChain_polar`: every chain is a polar
  chain, so T1 is inside T2; `chain_tier` is now a corollary of
  `polarChain_tier`.

T1's `Specification.inCanonOrder_chain` (`s.inCanonOrder = s`) still holds,
now a corollary of `inCanonOrder_chainBy` and
`Specification.Chain.positivesLast_eq`: a T1 chain, with at most one
existential condition on a match, has its positive conditions last already.

**Argued, not proved: the cost of a positive condition.** A positive
condition is a filter in the specification (`∃`), but a feed carries its
level as joins: `flatten` lifts its matches into the host's level, so every
feed holding the host also holds the positive condition's matches, hung
from the host (`chain_hookedFeeds`). With T1's bound, a feed's tuples
multiply by the number of witnesses one host fact has along the positive
condition's path (one tuple per witness, where the read needs one), and
a feed holding the host forks there (the next match and the positive
condition's first both join the host). The positive condition adds no feed
of its own; each negative condition inside it adds its excluding and
restoring feeds. Measured with the port's written cut, with the positive
conditions dropped for comparison: `item [E {tag}, !E {del}]` (jinaga.js
`feedBuilderSpec.ts`, J169) has 2 feeds of 5 matches in all, against 2 of
3; the Account/Mirror/Freeze read (J158, a positive condition whose match
has a negative condition, beside a negative one) has 4 feeds of 12 matches,
against 2 of 3; J160, its variant with a second level, 6 of 20 against 3
of 5.

### Decisions, with their reasons

1. **At most one positive condition per match, not any number** (the
   issue's T2 row). Two positive conditions on one match need an order
   between them that a client can compute. The canonical order sorts them by
   their structure under the canonical labelling (`arrange`, `condSortKey`),
   and collapses a repeat; the written cut keeps their written order, which
   matters as soon as either has a negative condition inside (its excluding
   feed comes first). So `two-positives-sorted` (`E {c: Tag [!E {Untag}]},
   E {b: Tag [!E {Del}]}`: canonical order puts the `Del` one first, and
   exchanging the labels `b` and `c` does not change that, so the order comes
   from the canonical labelling, not the names) has feeds cut as written that
   differ from the canonical ones; written the other way round they agree.
   `two-positives-repeated` and `two-positives-repeated-inner` differ too:
   canonical order collapses the repeat, the written cut does not. A client
   would have to compute the canonical labelling to know the order: T5's
   question, not T2's. And no
   specification in any corpus writes two: every one T2 adds over T1 writes
   one positive condition beside one negative. The mutant that allows any
   number of positive conditions (the issue's T2) is caught by
   `two-positives-repeated`, `two-positives-repeated-inner`,
   `two-positives-sorted`, `two-positives-distinct` and
   `two-positives-and-negative`. `two-positives-distinct` (different
   shapes, no inner negatives) has feeds that agree; it is refused all the
   same, to keep clause 3' a count.
2. **Either order.** jinaga.js writes `item [E {tag}, !E {del}]`, positive
   first, and canonical order puts the negative first; the feeds agree
   (`buildFeeds_positivesLast`). The mutants requiring the negative first
   or the positive first are caught by `positive-then-negative` and
   `negative-then-positive`.
3. **Clause 3' counts the conditions written on the match**, not the
   negative conditions a positive one lifts into the level: in
   `positive-with-negative-beside-negative` (J158's shape) the flattened
   level has two negative conditions, on different matches, and the feeds
   agree. The mutant counting the lifted ones is caught by it and by
   `polar-inside-negative`.

### The hypothesis and its check

| Hypothesis | Check | Proof | Port | Negative vector |
|---|---|---|---|---|
| `s.PolarChain` | `isPolarChain`, `polarChainErrors` | `isPolarChain_iff`, `polarChainErrors_nil_iff` | `chain.ts` (`chainErrorsBy`, `isPolarChain`) | `vectors/polar-chain/`: clause 3' (`two-positives-repeated`, `two-positives-repeated-inner`, `two-positives-sorted`, `two-positives-distinct`, `two-negatives`, `two-positives-and-negative`, `two-negatives-inside-positive`); clauses 1 and 2 are T1's check, whose vectors are `vectors/chain/` |
| `s.Apart` | as T1 | `Specification.isApart_iff` | as T1 | `reused-label`; `polar-reused-label`, the reuse T2 newly allows (a positive and a negative condition on one match both declaring `b`): a polar chain, not apart, feeds cut as written not canonical; renamed apart, they agree |

## T3: a condition on a given, through a gate

`reduceGivenConditions` moves the conditions on a given `g` onto a new first
match, the **gate** `x: T [x = g, …]`. The gate's path condition walks no
role, so after it `x` and `g` name one fact. The reduction keeps both names:
the moved conditions still name `g`, not the gate they are written on, and
the match written first still joins `g`, not the gate. T1 refuses that
(`given-condition`, `given-condition-alone` in `vectors/chain/`), and the
existing checkers see a product that is not there: the gate and the first
match are each joined only to the given, which joins nothing, so on every
reduced vector with a condition on a given, and on 8 of the 10 jinaga.js
specifications with one that `buildFeeds` accepts, `isBridged` is false,
although the feeds' keys, which merge the alias, are the gated ones.

**The tier.** `gateGivenConditions` (`JinagaSpec/Gate.lean`) reduces, and
names the gate wherever the specification named the given it is bound to:
in the moved conditions, in the matches, and in the projection, child
specifications included. Only the gate's own `x = g` still names `g`. The
third tier is the chain rule on the result
(`ConditionedSpecification.GateChain`, decided by `gateChainErrors` and
`isGateChain_iff`). With one condition on one given, the gate is a match like
any other of a chain: it joins a given, and carries one existential condition
whose level is a chain from it. Several conditions, on one given or on
several, land on the one gate and are refused by clause 3, a later stage's
question; a condition that names another given is refused by clause 2.

**Proved** (`JinagaSpec/Proofs/Gate.lean`):

- `read_gateGivenConditions`: the gated specification reads the rows the
  conditioned one reads (`Specification.read`: the facts the projection
  names), with exactly the hypotheses of `read_reduceGivenConditions` (the
  reduction well formed, its label unused). Through `read_gate_eq_reduce`:
  the reduction's rows, from `evalMatches_subst` (naming a label by another
  bound alike changes no solution of matches that declare neither). Rows
  only: the gate also rewrites child specifications, and that their results
  are the reduction's is checked, not proved (below).
- `gate_tier`: the first tier's theorem from the client's one check,
  `inGateTier`: reduce and gate (`gateGivenConditions`); every descendant of
  the result well formed (`isWellFormedDeep`), the givens named once, and,
  renamed apart (`withDistinctLabels`), a chain. Then `Bridged c.gated`, and
  the renamed read's feeds cut as written are, key for key, the gated read's
  feeds in canonical order. Its hypotheses are T1's (`chain_tier_renamed`),
  all in the one Bool check: a client computes it with no replicator, and the
  port is `inGateTier` (`gate.ts`). `isGateChain` alone does not rename, as
  `isChain` does not.
- `gateChain_of_chain`, `gateGivenConditions_plain`: with no condition on a
  given the gate changes nothing, so `Chain ⊆ T3`.
- `gate_binds_given` (the cost of the gate): every solution of the gate binds
  it to the given's own fact. It adds no fan-out: in T1's argued bound on a
  feed's tuples, the gate's factor is one.

**Checked, not proved.** Through the gate, child specifications' results,
not only rows, are the reduction's: `readsOf` of the gated and the reduced
specification agree at every prefix of each case's graph (`checkGateCases`,
`Vectors.lean`; `given-condition-child`'s child joins the given). A proof
needs `evalMatches_subst` carried through `Projection.resultsAt`, with
well-formedness of every descendant to keep the gate's and the given's
labels undeclared at every depth; not attempted.

The gate keeps the reduction's feed keys:
`canonFeeds` of the gated and the reduced specification have the same
`readKey`s on every gate vector (`checkGateCases`, `Vectors.lean`;
`keysAsReduced`), and on all 17 specifications with a condition on a given
that `buildFeeds` accepts among jinaga.js's test suite and this repository's
vectors. So the gate changes no feed identity; a replicator that reduces
without the gate computes the same keys. A proof needs the canonical key to
merge a zero-role alias (`Form`), which is not attempted.

**Argued.** A gate's solutions number at most one per stored fact with the
given's id: one, if a replica stores a fact once.

### Decision: name the gate, do not teach the checkers

Two fixes were proposed: (a) substitute `x` for `g` after the reduction; (b)
teach `isLinked`, `Bridged` and the tier that `x = g` is a join. The
criteria, in order:

1. **Correctness, with the smallest hypotheses.** With (a), T3's theorem is
   T1's theorem on the gated specification, with no added hypothesis, and the
   normalization's soundness (`read_gateGivenConditions`) has exactly the
   hypotheses of the reduction's. With (b), the conclusion `Bridged` is false
   on the reduction of the simplest case: `isBridged` of the reduced
   `given-condition` is false. (b) holds only after `Linked` itself is
   redefined to merge zero-role aliases, a core definition behind
   `ProductFree`, `Bridged` and every theorem built on them
   (`Proofs/ProductFree.lean`, `BridgedWriting.lean`, `ChainFeeds.lean`). The
   issue's own proposal, exempting the gate from clause 1 for the match after
   it, is (b) in part: without substitution, the reduced `given-condition`
   is still refused by clause 2, and once accepted its feeds are not
   `Bridged`. The mutants below pin each.
2. **Degrees of freedom.** After the gate, `x` and `g` are two names for one
   fact: redundant state. (a) removes the redundancy, so nothing downstream
   (the chain rule, `Linked`, `buildFeeds`, the canonical order) needs to
   know about it. (b) keeps it and teaches each checker the alias, a
   coupling every later checker would inherit. The evidence agrees with the
   preference: the keys, computed on forms that already merge the alias, do
   not change under (a).
3. **Client autonomy.** (a) is a syntactic pass a client runs before it
   builds feeds: a label substitution after `reduceGivenConditions`, which
   jinaga.js (`inverse-candidates.ts`) and Jinaga.NET
   (`Pipelines/InverseCandidates.cs`) already implement, though neither
   applies it before building feeds. jinaga.js's `buildFeeds` drops a
   given's conditions, so no feed carries the facts they read
   (jinaga/jinaga.js#449, already open). The gate closes that only when the
   matches hang from the conditioned given: on `given-condition`, jinaga.js's
   `buildFeeds` on the gated specification gives a second feed that carries
   the `Close` facts (the conformance probe's `feeds`). On #449's own
   example, and its acceptance item 2 (`inverse/given-condition-gained`),
   the condition sits on a given no match uses: through the gate the gate and
   the match hang from two different givens, jinaga.js's `buildFeeds` throws
   "Disconnected specification detected", and `gateChainErrors` refuses it
   (`joinsBefore` at the match). That is the standing decision that a
   disconnected feed is refused, not reordered (jinaga-spec#55); the gate
   does not fix #449 there, and whether a later stage does is not checked.
4. **Proof cost.** (a) as a separate step cost one file
   (`Proofs/Gate.lean`, 186 lines, 1.3 s to check) and re-proves
   nothing: `reduceGivenConditions` and its theorems
   (`read_reduceGivenConditions`, `reduceGivenConditions_distinct`, the
   stream and inverse theorems) are unchanged, and so are the inverse
   vectors. Folding the substitution into `reduceGivenConditions` itself
   would remove the redundancy at its source, but changes the reduction's
   output and so the inverses built from it, which jinaga.js and Jinaga.NET
   check against the pinned inverse vectors: a ripple into two repositories,
   for no change in what is read or in any feed key. It is left as a later
   choice, recorded here. *Superseded by T18:* fix A folded the gate's name into
   `liftGivens` and `reduceGivenConditions`, so the reduction's output and
   its inverses changed after all (`given-condition-lost`); "unchanged" and
   "left as a later choice" describe T3 only.

**Mutants**, each caught by a named vector (`gateMutants`, `Vectors.lean`,
and again in `run-gate-vectors.ts`). A case catches a mutant that decides it
otherwise, or that accepts it while its feeds are a product or not canonical
(`gate_tier`'s conclusion, with today's `Bridged`). Both checks restate the
gate with flags (`gatePartly`), and check on every case that all flags on is
`gateGivenConditions`.

| Mutant | Caught by | Why it is wrong |
|---|---|---|
| (b): the checker reads `g` as the gate; feeds built from the reduction | `given-condition` and 5 others: `Bridged` false on the reduction | Criteria 1 and 2: it needs `Linked` redefined to see the alias, and keeps the redundant name. The "product" is the alias, which today's `Linked` cannot see; that is why the vector catches it, not a real fan-out. |
| The issue's exemption, literally: the reduction, the match after the gate may join `g` | `given-condition` and 5 others: refused (clause 2 still sees the moved conditions name `g`) | Exempting clause 1 alone admits nothing: the moved conditions always name the given. |
| The moved conditions name the gate, the matches and projection still `g`; the checker reads `g` as the gate | `given-condition` and 4 others: `Bridged` false on what it builds feeds from | As (b), for the matches: half the redundancy kept, and `Linked` cannot see the alias. |
| Child specifications still name `g` | `given-condition-child`: refused | Too strict: a child of the gated level must join an enclosing unknown, and `g` is a given. |
| The match after the gate may join any given | `given-condition-other-given`: a product | A real product: the gate and the match hang from two different givens. |
| Checked on the reduction (T1) | `given-condition` and 5 others: refused | T1 itself, the redundancy refused. |

The mutant that lets the match after the gate join any given accepts only
specifications whose feed `{x, t}` joins the gate and `t` through two
different givens: no specification of that shape in the corpora is accepted
by `buildFeeds` (jinaga.js's `disconnectedSpec.ts`, and
`inverse/given-condition-gained`).

### The hypotheses and their checks

| Hypothesis | Check | Proof | Port | Negative vector |
|---|---|---|---|---|
| `gate_tier`'s hypotheses, together | `inGateTier` (`isWellFormedDeep`, givens named once, `isChain` renamed apart, all on the gated specification) | `gate_tier` takes `inGateTier c = true` | `inGateTier` (`gate.ts`) | the rows below |
| `c.GateChain` | `isGateChain`, `gateChainErrors` | `isGateChain_iff`, `gateChainErrors_nil_iff` | `gate.ts` | `vectors/gate/`: `given-condition-other-given` (clause 1), `given-condition-names-other-given` (clause 2), `given-condition-two` (clause 3), `given-conditions-on-two-givens` (clauses 1 to 3) |
| `isChain (withDistinctLabels c.gated)`, descendants well formed, givens named once | as T1 (`isChain`, `isWellFormedDeep`, distinct givens), on `c.gated` | `isChain_iff`, `withDistinctLabels_apart` | `chain.ts`, `distinct-labels.ts` | `given-condition-shares-a-name`: through the gate, a chain not apart whose feeds differ; renamed apart, a chain apart |
| `read_gateGivenConditions`: the reduction well formed, its label unused | as `read_reduceGivenConditions` (`isWellFormed` on the reduction; `givenConditionsLabel_fresh`) | `isWellFormed_iff`, `givenConditionsLabel_fresh` | `well-formed.ts`, `inverse-candidates.ts` | the well-formedness vectors |

## T4: context chains

A specification is a **context chain** when, after `reduceGivenConditions`,
each of its levels is a chain whose first match may also join the level's
context:

1. **Each match joins the one before it, and the first may also join the
   context.** The first match of a level has a path condition joining one of
   its targets (as for chains) and may have others joining its context; each
   later match has path conditions joining the match before it, and no other.
   No path condition is written twice on a match, and they may be written in
   any order, before or after the existential condition.

   | Level | Targets | Context |
   |---|---|---|
   | The specification's matches | its givens | its givens |
   | A child specification | an unknown of an enclosing level, a given if none has a match | the givens and every enclosing unknown |
   | An existential condition on `h` | `h` | the context of the level holding `h`, and `h` |
2. **An existential condition names, from outside itself, the match it is
   written on and the context of its level, and no other**, and has a match.
3. **A match has at most one existential condition of each polarity** (T2's
   clause 3').

`contextChainErrors` gives each refusal located at a match, with the clauses
of `ChainClause`; `contextChainErrors_nil_iff` proves it decides
`Specification.ContextChain`, and `isContextChain_iff` the Bool. The port is
`ports/typescript/context-chain.ts`; the vectors are
`vectors/context-chain/`. A chain or polar chain is a context chain
(`Specification.ChainBy.contextChain`).

**The normalization is `Specification.sortPaths`.** It writes each match's
path conditions first, sorted by their other end's place in the context (the
givens, then the unknowns of each enclosing level, as written) and then by
their roles (`pathSortKey`), then its negative existential condition, then
its positive one, at every depth. A client computes it from the labels'
places and the role names: no labelling, no costs, no feed builder. It is
idempotent (`Specification.sortPaths_idem`), keeps a context chain one
(`Specification.ContextChain.sortPaths`), and on a chain or polar chain only
moves positive conditions last (`Specification.ChainBy.sortPaths`), which
changes nothing on a chain of the first tier
(`Specification.Chain.positivesLast_eq`).

**Proved** (`JinagaSpec/Proofs/ContextChain.lean`,
`JinagaSpec/Proofs/ContextChainFeeds.lean`), of every context chain apart:

- `contextChain_tier`: `Bridged s` and `(buildFeeds s.sortPaths).map readKey
  = (canonFeeds s).map readKey`, from `isApart s` and `isContextChain s`;
  `contextChain_tier_renamed`, the same from `isContextChain
  (withDistinctLabels s)`, as a client checks it.
- `contextChain_canonFeeds`: `canonFeeds s = buildFeeds s.sortPaths`, the same
  list, from `Specification.inCanonOrder_contextChain`: in canonical order,
  whatever the labelling, a context chain apart is its path conditions sorted
  (`canonBy_contextChain`), with nothing to collapse
  (`Specification.collapse_sortPaths`).
- `contextChain_hookedFeeds`: every match of a feed in canonical order but the
  first has a path condition joining a match before it, so
  `contextChain_bridged`: no feed is a product.
- `Specification.ChainBy.contextChain`, `Specification.ChainBy.sortPaths`:
  the first and second tiers' theorems follow
  (`JinagaSpec/Proofs/ChainFeeds.lean`).
- `ctx_freeLabels`: clause 2 follows from clauses 1 and 3, but for the
  requirement that the condition have a match.

**Argued, not proved: an extra join adds no fan-out.** Every match of a feed
is hung from an earlier one by a path condition (`contextChain_hookedFeeds`),
so T1's bound applies to those path conditions: a feed's tuples on a graph are
at most the product, over its matches, of the most facts one fact joins along
the path condition that hangs it. A join to the context is a further path
condition on a match already hung, between labels already bound: it can only
remove tuples. So a context chain's feed costs at most what the same feed
without its extra joins costs. This is the semantics of a conjunction, not a
theorem of this repository.

### Decisions, with their reasons

1. **Only the first match of a level joins the context** (variant V1).
   Letting any match join it (V2) accepts 9 more specifications of jinaga.js
   and 3 more of jinaga.net's tests, but a later match that joins the context
   is a second way into the level. The canonical order then starts from
   whichever of the two the costs and the labelling prefer, and the feeds of
   the sorted specification cut as written are not the canonical ones on
   jinaga.js `connectedDescendantsSpec.ts`, "J! ordered to reach c through
   x" (also jinaga.net `FeedBuilderTest.cs:336`) and on
   `documents-of-one-author`. That is a fork; it belongs with T6. Caught:
   `later-match-joins-the-context`, `documents-of-one-author`.
2. **The key gate is not in T4**: an existential condition's context is its
   host and the context of the host's level, not the other matches of that
   level. A second join within a level is a later stage's. On `key-gate`, the
   sorted feeds happen to be the canonical ones: the exclusion is a scope
   decision, not a counterexample.
3. **T1's "path condition first" is dropped.** The sort writes the path
   conditions where the canonical order puts them, so the requirement is no
   longer needed by the proof. The mutant that keeps it is caught by
   `path-after-existential`.
4. **No path condition written twice.** The canonical order keeps a repeated
   condition once (`Specification.collapse`), so the feeds cut as written
   would hold it twice (`repeated-path`, whose feeds' keys agree but whose
   feeds do not).
5. **The theorem states equal feeds of the sorted specification**, stronger
   than equal keys. Cut as written without the sort, the feeds differ in their
   text on `two-givens`, `unread` and `child-joins-context`, and their keys do
   not differ on any measured specification: the keys (`readKey`) do not read
   the order of a match's path conditions. A client that compares only keys
   could skip the sort; one that compares feeds cannot.
6. **One argument for all three tiers.** The canonical-order argument
   (`canonBy_contextChain`, through `levelOrder_ctx`, `arrange_ctx`,
   `ctx_hostOf` and `Specification.collapse_sortPaths`) and the walk that
   keeps feeds hooked (over `Hangs`) are proved once, in
   `Proofs/ContextChainFeeds.lean`, covering both relaxations: a level's first
   match may join its context (T4), and a match may carry a negative and a
   positive condition (T2). T1's and T2's results in `Proofs/ChainFeeds.lean`
   are corollaries, through `Specification.ChainBy.contextChain` and
   `Specification.ChainBy.sortPaths`: their own copies of the level order,
   `arrange`, hosting, collapse and the walk were deleted. The general file
   is the most general tier's, and the chain file imports it: a chain is a
   special case of a context chain, not the other way round, and the lemmas
   both need (`greedy_chain`, `Hooked`, `ApartFrom`, `repeatKey_flag`, ...)
   moved with it. Before: `ChainFeeds.lean` 1037 lines and
   `ContextChainFeeds.lean` 963; after: 225 and 1216.
7. **T4 contains T2** (stages accumulate). The general argument gives it for
   free: a polar pair is hosted on its match, sorted negative first by
   `arrange` as by `sortPaths`, never collapses (`repeatKey_flag`), and hangs
   (`LevelBy.hangs`). So clause 3 is T2's clause 3' and `sortPaths` moves the
   positive condition last. The mutant that keeps T1's clause 3 is caught by
   `unread-and-reacted`.

### What a client ports

`contextChainErrors` (with `reduceGivenConditions` and `withDistinctLabels`,
as for T1) and `sortPaths`: the place of a label in a list, the role-name key
of `pathSortKey`, and a stable sort. Then it cuts the feeds of the sorted
specification as written (`buildFeeds`). No canonical labelling and no
replicator is involved.

### The hypotheses and their checks

| Hypothesis | Check | Proof | Port | Negative vector |
|---|---|---|---|---|
| `s.ContextChain` | `isContextChain`, `contextChainErrors` | `isContextChain_iff`, `contextChainErrors_nil_iff` | `context-chain.ts` | `vectors/context-chain/`: `later-match-joins-the-context`, `documents-of-one-author`, `repeated-path` (clause 1), `key-gate` (clauses 1 and 2), `two-negatives` (clause 3') |
| `s.Apart` | as for T1 | `Specification.isApart_iff`, `withDistinctLabels_apart` | as for T1 | `chain/reused-label`; for T4, `context-chain/polar-reused-label` (a context chain not apart, whose feeds are canonical only renamed apart) |

## T5: several conditions on a match

A specification is a **context chain with several conditions**
(`Specification.ContextChainBy true`, decided by `isContextChainBy true`)
when it is a context chain without clause 3: clauses 1 and 2 are T4's, and a
match may carry any number of existential conditions, of either polarity,
written anywhere among its path conditions. The check is T4's with clause 3 a
parameter (`contextChainErrorsBy several`; `contextChainErrors` is
`contextChainErrorsBy false`), and its refusals are T4's but
`onePerPolarity`. The port is `contextChainErrorsBy(true, ·)` in
`ports/typescript/context-chain.ts`; the vectors are T4's, in
`vectors/context-chain/`, which now carry the fifth tier's fields.

**What changed in scope.** The first plan for T5 (the issue's row) was an
order the canonical order fixes, computed by the client, so that the feeds
cut as written are the canonical ones. A probe of a structural sort of a
match's conditions (not committed: `docs/findings.md`) found it to make them
so on every alias-free specification it tried, and to fail with a roleless
join inside a condition (`alias-in-condition`, below, a vector).
The user widened the scope instead: **T5 accepts that the order in which
existential conditions are written changes the set of feeds**, and proves
what holds for every order. The sort is kept as a measurement in
`docs/findings.md`, not as a theorem, and `condSortKey` is unchanged.

**Proved** (`JinagaSpec/Proofs/ContextChain.lean`,
`JinagaSpec/Proofs/ContextChainFeeds.lean`,
`JinagaSpec/Proofs/SeveralConditions.lean`):

- `contextChainErrorsBy_nil_iff`, `isContextChainBy_iff`: the check decides
  `Specification.ContextChainBy several`, for either tier; T4's
  `contextChainErrors_nil_iff` and `isContextChain_iff` are their `false`
  case, `Specification.ContextChain` being defined as `ContextChainBy false`.
- `Specification.ContextChain.several`: T4 is inside T5.
- `contextChainBy_linked`: **no feed cut as written is a product**,
  `∀ f ∈ buildFeeds s, Linked (level f.matchList)`, for every specification
  of either tier, with no other hypothesis. The predicate reads a match's
  conditions as a set (which path conditions, which existential conditions,
  how many of each polarity), so every writing of a T5 specification that
  only reorders conditions is one too, and the theorem holds of each.
- `contextChainBy_productFree`: no level is a product (`ProductFree`), of
  every apart specification of either tier.
- `contextChainBy_rooted`: every match at every depth has a path condition,
  the hypothesis `feeds_cover` adds; so `contextChainBy_cover`: a replica
  holding what the feeds deliver, with predecessors, reads what the
  replicator reads, child specifications included.
- Deferral needs no T5 theorem: `feeds_defer` holds of every apart read, so
  each feed binds only one descendant's labels and defers past its negative
  conditions.
- `contextChains_tier`, `contextChains_tier_renamed`: the first three from
  `isApart s` and `isContextChainBy true s`, and as a client checks them,
  after renaming apart.

The walk that keeps feeds hooked (`Hangs`, `Hangs.hooked`,
`Hangs.negatives`, `levelFeeds_hangs`) was generalized rather than copied:
`Hangs` now reads a match's existential conditions as a set, any number in
any order, path conditions anywhere, where it read a list of at most one of
each polarity written after the path conditions (`HangsTail`, deleted). T4's
`contextChain_hookedFeeds` is a corollary of `contextChainBy_hooked` of
`s.sortPaths`, and `contextChain_bridged` of `contextChainBy_linked`; and
`CtxMatches.hangs`, `CtxTail.hangs`, `HangsTail.posLast` and
`HangsProjection` were deleted, and later `CtxMatches`, `CtxTail` and
`CtxProjection` themselves (decision 2).

**Not claimed.** That the feeds are the canonical ones, or that two writings
have the same feeds. Both fail:

- `two-negatives` (`a [!E {Close}, !E {Lock}]`) has, written either way, the
  excluding feeds `{a, Close}` and `{a [!E {Close}], Lock}`, or `{a, Lock}`
  and `{a [!E {Lock}], Close}`: each excluding feed is cut at the feed so
  far, which carries the conditions written before it. `reversedKeysEqual`
  is false on it and on `three-negatives`, `negatives-reuse-label` (the same
  read, its unknowns both named `x`), `negative-beside-nested-negative` (whose
  two writings ask for 5 and 4 feeds) and `child-negatives` (two negative
  conditions in a child specification). It is true on
  `two-positives-and-negative`, `nested-negatives` and `alias-in-condition`:
  reversing their conditions keeps the keys, though their feeds cut as
  written are not the canonical ones.
- Cut as written, the feeds are not canonical on `two-positives-and-negative`,
  `nested-negatives` and `alias-in-condition` (`writtenEqualsCanonical`).

**The cost of order dependence**, measured with the port by
`scripts/measure-tiers/order.mts` (run by `scripts/measure-tiers/run.sh`, or
on its own: `cd ports/typescript && npx tsx ../../scripts/measure-tiers/order.mts
"$PWD" <n-random> <seed> [corpus.jsonl ...]`). For each specification T5
accepts, renamed apart: `buildFeeds` of each writing, its readKeys as a set,
over every writing that reorders each match's existential conditions at
every depth, up to 5,000, and otherwise the writing, its conditions
reversed, its path conditions last and eight random orders. A specification
with more than 10 existential conditions is not measured (skipped). Measured
on 2026-12-09, on the corpora of the expression record below, the 33
hand-built specifications in `scripts/measure-tiers/t5-hand.jsonl`, and 300
random specifications from each of the seeds 31 to 34
(`scripts/measure-tiers/random.mts`):

| Corpus | T5 only (not T4), measured | readKey set varies | Most distinct sets | A writing with more keys than canonical | A writing with fewer |
|---|---|---|---|---|---|
| jinaga.js test suite | 9 | 5 | 2 | 1 | 0 |
| jinaga.net tests | 0 | | | | |
| Docs | 0 | | | | |
| This repository's vectors | 57 (1 skipped) | 30 | 120 | 14 | 2 |
| Hand-built (`t5-hand.jsonl`) | 33 | 27 | 2 | 3 | 5 |
| Random, alias-free | 263 (4 skipped) | 109 | 18 | 51 | 30 |
| Random, with roleless joins in conditions | 500 (54 skipped) | 236 | 24 | 122 | 76 |

No writing of any of them had a feed or level that is a product: each of the
862 T5 specifications measured, in each writing, met `contextChains_tier`.
On every T4 specification measured (1,045: jinaga.js 307, jinaga.net's
tests 61, docs 27, vectors 271, random 379), no writing changed the readKey
set: T4's order dependence is in the text of the feeds, which `sortPaths`
removes. Cutting each excluding feed at what its condition depends on
instead (`dependentFeedsOf`, jinaga-spec#156) made the readKey set the same
for every writing of every specification measured, random ones included:
the dependence comes from the written cut.

**Distribution.** The repository models the replicator's decision as
`Policy.shares`/`Policy.distributes` over the request's feeds cut as written
(`Proof.feeds`), compared by canonical key with a rule's established feeds,
which are those of every writing of the rule's share specification
(`Rule.writingFeeds`, `Rule.established`); there is no model of
DistributionEngine's skeleton matching. A decision depends on the request
only through its readKeys (`Policy.shares_readKeys`), which read it collapsed
and renamed apart, so two writings whose readKeys differ can be decided
differently. Measured by the same script, reading each writing as the
replicator does: the readKeys vary between writings of 345 random
specifications (109 alias-free), 5 of jinaga.js's, 30 vectors and 29
hand-built ones. Against a rule taken as one writing whose feeds are only
that writing's (jinaga.js's DistributionEngine builds a rule's feeds as
written), every one of them has a writing the rule's feeds do not cover.
Against `Rule.established`, no writing of any of them was refused, but two
hand-built specifications whose positive conditions hold an ill-typed
roleless join (a match of type `A` joined to one of type `T` by no role;
in `t5-hand.jsonl`, with both retyped after them, whose writings all ask
for the same keys); the rule's writings were not
enumerated for 153 random specifications and 4 vectors with more than 6
existential conditions. Reordering conditions is therefore not a generator
of `SameRead` (`ReadClass.lean`, jinaga-spec#148) under the written cut.

### Decisions, with their reasons

1. **The order of a match's conditions may change the feeds** (the user's
   decision). The alternative, a client-computable sort, holds without
   roleless joins in conditions and fails with them (`alias-in-condition`,
   2 feeds against 3 canonical); keeping it would have excluded aliases from
   T5. With order dependence accepted, aliases are in T5: the theorems hold
   of them, and the measurement found no product.
2. **One predicate for T4 and T5**: `CtxLevel several` reads a match's
   existential conditions as a set and checks clause 3 only unless
   `several`, and `Specification.ContextChain` is `ContextChainBy false`.
   T4 first had its own family (`CtxMatches`, `CtxTail`, `CtxProjection`),
   whose tail spelled out the shape the canonical-order argument reads, and
   about 100 lines of bridges to `CtxLevel false`. Deleting it, the argument
   reads that shape from one lemma (`tail_shape`: no existential condition,
   one, or two of opposite polarities), and the lemmas that do not need it
   (`CtxLevel.get`, `levelOrder_ctx`, `ctx_hostOf`, `CtxLevel.sortIn`,
   `EachChild.sort`) hold for either tier. `ContextChain.lean` and its three
   proof files went from 1,882 lines to 1,787, and no T4 theorem's statement
   changed.
3. **Clauses 1 and 2 are kept.** The bridged theorem needs less (`Hangs`:
   each match joins the one before it or a target, each condition's level
   joins its host, extra joins anywhere), but T5 is T4 without clause 3, as
   the stages accumulate. Widening to `Hangs` is for a later stage (T6
   widened clause 1 and generalized `Hangs`; below).

### The hypotheses and their checks

| Hypothesis | Check | Proof | Port | Negative vector |
|---|---|---|---|---|
| `s.ContextChainBy true` | `isContextChainBy true`, `contextChainErrorsBy true` | `isContextChainBy_iff`, `contextChainErrorsBy_nil_iff` | `context-chain.ts` (`contextChainErrorsBy`, `isContextChainBy`) | `vectors/context-chain/`: `condition-joins-context`, `later-match-joins-only-the-context`, `condition-level-product` (refused, and a feed or level is a product); T4's clause 1 and 2 vectors |
| `s.Apart` | as for T1 | `Specification.isApart_iff`, `withDistinctLabels_apart` | as for T1 | `chain/reused-label`, `context-chain/polar-reused-label` |
| `RootedMatches` of each descendant (for `contextChainBy_cover`) | none needed: it follows from the tier (`contextChainBy_rooted`) | | | |

**Mutants** (`severalMutants`, `Vectors.lean`, and the runner), each caught
by a named vector; the three that widen the tier are caught where what they
accept has a product feed or level:

| Mutant | Caught by |
|---|---|
| T4's clause 3 kept | `two-negatives`, `three-negatives`, `negatives-reuse-label`, `negative-beside-nested-negative`, `child-negatives`, `two-positives-and-negative`, `nested-negatives`, `alias-in-condition` |
| An existential condition's first match may join the context instead of its host | `condition-joins-context` |
| A later match may join the context instead of the match before it | `later-match-joins-only-the-context`, `condition-level-product` (and T4's two later-join vectors) |
| An existential condition's level is not checked | `condition-joins-context`, `condition-level-product` |

## T6: forks

A specification is **forked** (`Specification.Forked`, decided by
`isForked`) when, after `reduceGivenConditions`, every match hangs from an
earlier one:

1. **Every match joins a match in scope.** The first match of a level joins
   one of its targets, as in T4. Every later match has a path condition
   joining *some* match in scope, not only the one before it: an earlier
   match of its level and, in an existential condition or a child
   specification, a match of its context too (the condition's host, the
   earlier matches of the host's level, the enclosing unknowns). A given is
   never enough: a later match that joins only givens is a product. Any
   further path condition may join anything in scope, givens included. No
   path condition is written twice on a match.
2. **An existential condition names, from outside itself, its host, the
   context, and the earlier matches of its host's level**, and has a match.
   Its first match joins its host.
3. Any number of existential conditions on a match, of either polarity, in
   any order (T5).

The feeds are cut as written (`buildFeeds`), as T5's, and may depend on the
order of a level's matches as well as of a match's conditions. So
`a [b->a] [c->a [!E {d->c}]]` (a tree: `b` and `c` both join `a`), the
diamond `item, tag->item, comment->item, link->tag, link->comment`, a later
match that also joins a given (`assignment->task, assignment->user = u`),
and the key gate (`!E { up: Update [up->record = r  up->location = l] }`,
whose match joins `l`, an earlier match of the level holding `r`) are
forked, and so are a condition's later match that joins only its host
(`condition-later-joins-host`) and a child's later match that joins only an
enclosing unknown (`child-later-joins-enclosing`). `a->g, b = g` (the later match joins a given and no match of its
level) is not: its feed `{a, b}` is a product (`fork-joins-given`, the T6
probe's H3).

The check is T5's with a second parameter (`tierErrorsBy several forks`;
`forkErrors` is `tierErrorsBy true true`, `contextChainErrorsBy several` is
`tierErrorsBy several false`), and its refusals are T5's. The port is
`forkErrors`/`isForked` in `ports/typescript/context-chain.ts`; the vectors
are T5's, in `vectors/context-chain/`, which now carry `forked`,
`forkErrors`, `rooted`, `feedSizes` and `dependentFeedSizes`.

**How the rule was generalized.** One predicate, `LevelBy several forks ctx
extra ts`, holds all three tiers; `CtxLevel several` is `LevelBy several
false`, and `Specification.ContextChainBy several` is
`Specification.TierBy several false`. A level carries its context `ctx`, its
scope `extra` and its targets `ts`. With `forks`, a match's scope grows by
the match (`extra ++ [u]`), and the next match's targets are the level's
matches in scope, what that scope holds past the context (`(extra ++
[u]).drop ctx.length`). In fork mode a level's context is the givens
throughout: an existential condition's level and a child's start with the
givens as `ctx` and every match in scope (the host's `extra` and the host;
the enclosing unknowns) in `extra`, so a later match's targets are its
level's earlier matches and its context's, and never a given. Without `forks`, `extra` is the context at the first
match and empty after it, and the targets are the match before: T4's and
T5's rule, unchanged (`bif` reduces definitionally, so their proofs read
the same terms). The top level starts with `extra = ctx`, and without
`forks` so does every level.

**Proved** (`JinagaSpec/Proofs/ContextChain.lean`,
`JinagaSpec/Proofs/ContextChainFeeds.lean`, `JinagaSpec/Proofs/Forks.lean`):

- `tierErrorsBy_nil_iff`, `isTierBy_iff`, and their cases
  `forkErrors_nil_iff`, `isForked_iff`: the check decides the tier, for
  every `several` and `forks`. T5's `contextChainErrorsBy_nil_iff` and
  `isContextChainBy_iff`, and so T4's, are their `forks = false` case.
- `Specification.ContextChainBy.forks`: a context chain of either tier is
  forked (T5 ⊆ T6), from `LevelBy.forks`.
- `tierBy_linked`: **no feed cut as written is a product**, for every
  specification of every tier from T4 to T6, every `several` and `forks`,
  with no other hypothesis. The predicate reads a match's conditions as a
  set, so it holds of every writing that reorders them, and of every
  writing that reorders a level's matches and keeps it forked.
- `tierBy_productFree`: no level of an apart specification is a product.
- `tierBy_rooted`: every match at every depth has a path condition; so
  `tierBy_cover`, through `feeds_cover`: a replica holding what the feeds
  deliver, with predecessors, reads what the replicator reads, child
  specifications included.
- `forked_tier`, `forked_tier_renamed`: the first three from `isApart s`
  and `isForked s`, and as a client checks them, after renaming apart.

T5's theorems (`contextChainBy_linked`, `contextChainBy_productFree`,
`contextChainBy_rooted`, `contextChainBy_cover`) are now one-line
corollaries of these, with their statements unchanged, and so are T4's,
T2's and T1's that rest on them. The walk generalized rather than copied:
`Hangs ts ms` now reads as `Hooked` does, a level's first match free when
`ts` is empty and joining `ts` otherwise, each later match joining `ts` or
an earlier match of the level (`Hangs (ts ++ [u])`), and an existential
condition's level hanging from everything accumulated, its host last
(`Hangs (ts ++ [u])` again); `LevelBy.hangs` gives
it from the tier, `childTargets_named` was deleted, `Hangs.rooted` became
`LevelBy.rooted` (a level that hangs from nothing has a free first match,
so rootedness is read from the tier), and
`levelsOf_hooked`/`projectionLevels_hooked` moved from
`SeveralConditions.lean` to `Forks.lean` and read `Hangs` too. The proof
files of the tiers (`Proofs/ContextChain.lean`,
`Proofs/ContextChainFeeds.lean`, `Proofs/SeveralConditions.lean`, and now
`Proofs/Forks.lean`) went from 1,561 lines to 1,744; `ContextChain.lean`
from 226 to 294.

**Not claimed.** That two writings have the same feeds, or that the feeds
cut as written are the canonical ones: as for T5. Nor that the written cut
is the cheapest: see the excess, below.

**The excess of the written cut.** An excluding feed is cut at the feed so
far, which holds every match written before the condition's host, whether
or not the condition depends on it. The dependent cut (`buildFeedsBy true`,
`dependentFeedsOf` in the port, jinaga-spec#156) cuts it at the matches the
condition reaches instead. The **excess** of a feed is its K, the least
number of unknowns that with the givens determine all of its facts
(`scripts/measure-tiers/cost.mts`), less the K of the same feed cut at what
its condition depends on. On every T4 specification measured the two cuts
agree. In a fork they need not:
`fork-excess-written-before` (the probe's H1), `a->g, b->a, c->a [!E
{d->c}]`, has the written feeds of 4 and 3 matches against the dependent
3 and 3 (`feedSizes`, `dependentFeedSizes`): the excluding feed holds `b`,
which `!E {d}` does not name, so a replica pays for every `b` of each `a`
to learn of a `d`. Written with `c` before `b`
(`fork-excess-written-after`, H2), the two cuts agree. The excess is not
only a fork's. A condition written after a negative condition that has a
nested negative is cut after the restoring feed, which continues with the
first condition's match: in T5's `negative-beside-nested-negative`, `g, a
[!E {d [!E {rs}]}] [!E {x}]`, the excluding feed of `!E {x}` holds `d` and
`rs` (feed sizes 4 against the dependent 2), and K counts `d` too
(`t5-hand.jsonl`'s `two-neg-inner-neg` are the same shape). Two negative
conditions with no nested negative have none: `two-negatives` has the same
feeds both ways.

**The cost, measured** by `scripts/measure-tiers/run.sh` on 2026-12-09
(the same jinaga.js `df939e5` and jinaga.net `7f2d1cd`; jinaga-server
`43f2ceb` for its docs; this branch's vectors, which add twelve
`context-chain/` vectors to T5's). Renamed apart, as the client checks it.
"Excess" counts the specifications with a feed cut as written costlier than
the same feed cut at what its condition depends on.

| Corpus | `buildFeeds` accepts | T5 accepts | T6 accepts | Gain over T5 | T6 keys ≠ canonical | T6 feed products | T6 level products | Excess (of them T6 gains) | Largest excess |
|---|---|---|---|---|---|---|---|---|---|
| jinaga.js test suite | 362 | 316 | 333 | +17 | 7 | 0 | 0 | 3 (1) | 1 |
| jinaga.net tests | 75 | 61 | 71 | +10 | 5 | 0 | 0 | 1 (1) | 1 |
| Docs | 29 | 27 | 27 | 0 | 0 | 0 | 0 | 0 | |
| Vectors, with T6's `context-chain/` | 573 | 329 | 422 | +93 | 51 | 0 | 0 | 13 (11) | 2 |

Every specification T5 accepts, T6 accepts. The jinaga.js gains are J92 and
J93 (`connectedDescendantsSpec.ts`), J107, J126 and J129
(`membershipSpecificationSpec.ts`), J135 (`querySpec.ts`), J181, J191 and
J192 (`feedBuilderSpec.ts`), J201 (`splitSpecificationSpec.ts`), J226
(`disconnectedSpec.ts`), J247 and J248
(`restoringFeedSiblingConditionsSpec.ts`), J277 and J278
(`nestedNotExistsFeedSpec.ts`), J307 (`joinedNotExistsRevisionSpec.ts`) and
J313 (`distributionRuleSpec.ts`); jinaga.net's are `InverseTest.cs:234`,
`DistributionRuleTest.cs:48`, `FeedBuilderTest.cs:316` and `:336`, four in
`MultiJoinTest.cs`, and `SpecificationTest.cs:961` and `:1699`. The excess
in jinaga.js is on J161 and J162 (T5 specifications: a negative condition
written after a negative that has a nested negative, each order of
`!E {freeze [!E {unfreeze}]}` and `!E {mirror [!E {retired}]}`) and J278; in jinaga.net on
`SpecificationTest.cs:961`. (The J numbers are positions in one capture of
jinaga.js's test suite; two runs can number neighbouring captures
differently.)

**What T6 refuses**, by where the refusal is (`forkKinds` in
`measure.mts`; a specification can be refused in more than one place), and
in brackets how many of those refused have every feed cut as written joined
and no level a product (`t6RefusedJoined`):

| Where | jinaga.js | jinaga.net tests | Docs | Vectors |
|---|---|---|---|---|
| An existential condition's first match joins none of its targets (not its host) | 18 (2) | 1 (1) | 1 | 44 (12) |
| A child's first match joins none of its targets | 6 (2) | 1 | 1 | 5 |
| A top-level later match joins no match in scope (only givens) | 5 | 2 | 0 | 110 (7) |
| A top-level first match joins no given | 0 | 0 | 0 | 12 (5) |
| A top-level match with no path condition | 0 | 0 | 0 | 4 (4) |
| A condition's later match joins no match in scope | 0 | 0 | 0 | 2 |
| A top-level later match joins a label out of scope | 0 | 0 | 0 | 1 |
| A condition names a label out of its scope | 0 | 0 | 0 | 1 (1) |

So not every refusal is a product. Of the specifications refused, 4 of
jinaga.js's 29 (J92, J93 and J98 in `connectedDescendantsSpec.ts`, J361 in
`getAllRolesSpec.ts`), 1 of jinaga.net's 4 (`FeedBuilderTest.cs:389`) and
28 of the vectors' 151 have every written feed joined and no level a
product. Among the vectors' top-level later matches, 7 of 110 are such:
`feeds/documents-unless-linked` (V275, a diamond closed by a later match),
`well-formed/deletion-joined-through-a-label` (V428),
`well-formed/bridged-reads-the-canonical-order` (V421),
`well-formed/rule-feed-not-joined` (V451),
`well-formed/product-through-a-positive-condition-hub-first` (V448) and
twice `feeds/random-children-2` (V349, V354). Admitting them needs more
than `Hooked` (`Proofs/ContextChainFeeds.lean`), which asks each match to
join a label bound before it: in V275, `d2` joins only the given `g`, and
the diamond `d1, d2` is closed only by `z`, a match of a condition on `d2`
that joins both.
**Order dependence and excess over writings**, by
`scripts/measure-tiers/order.mts` with `MATCHES=1`: each specification's
writings reorder each match's existential conditions and each level's
matches, at every depth, keeping only the writings that stay in the
specification's own tier: a T4 specification's reorders are filtered by
T4's check, a T5-only one's by T5's, a T6-only one's by T6's. Up to 5,000
writings are enumerated; past that, a sample: T5's (the writing, its
conditions reversed, its path conditions last, eight random condition
orders) and sixteen random match reorders, each with its conditions
shuffled, kept if they stay in the tier. Run on the corpora,
`t5-hand.jsonl` and `t6-hand.jsonl` (the probe's H1, H2, H3), and on 300
random forked specifications from each of the seeds 41 to 44 (`GEN=forks`:
every match hangs from a target or an earlier match, in a condition or a
child a later one sometimes from a match of its context, some with an
extra join to an earlier match or the context, some with conditions that
name an earlier match of their host's level). "Some writing" and "every
writing" count the specifications with excess in some and in every
writing; "every writing" is split into the specifications whose writings
were all enumerated and those sampled:

| Corpus | T6 only (not T5), measured | Sampled | readKey set varies | Most distinct sets | Excess, some writing (of them enumerated) | Excess, every writing (of them enumerated) | Largest excess |
|---|---|---|---|---|---|---|---|
| jinaga.js test suite | 17 | 0 | 2 | 3 | 1 (1) | 0 | 1 |
| jinaga.net tests | 10 | 0 | 6 | 4 | 1 (1) | 0 | 1 |
| Docs | 0 | | | | | | |
| Vectors | 92 | 0 | 18 | 6 | 18 (18) | 7 (7) | 2 |
| Hand-built (`t6-hand.jsonl`) | 2 | 0 | 2 | 2 | 2 (2) | 0 | 1 |
| Random forked | 826 (34 skipped) | 81 | 322 | 24 | 234 (199) | 61 (35) | 5 |

On the T5-only specifications of the same runs, all enumerated but 4
vectors with no excess, the excess is in some writing of 2 jinaga.js
specifications (in every writing of both), 3 vectors (1), 21 of the 29
hand-built ones of `t5-hand.jsonl` (16) and 10 of 31 random ones (none). On
every T4 specification measured (jinaga.js 307, jinaga.net 61, docs 27,
vectors 271, random 291) no writing had excess or changed the readKey set.
No writing of any specification measured had a feed or level that is a
product, and cutting each excluding feed at what its condition depends on
gave one readKey set for every writing of every specification: the order
dependence is the written cut's, as for T5. On two random specifications
the two cuts list different numbers of feeds, and their excess is not
counted. Against `Rule.established`, no writing of a T6-only specification
was refused (the rule's writings were not enumerated for 55 random ones
with more than 6 existential conditions); against a rule's feeds as
written, every one whose readKeys vary had a refused writing, as for T5.

So excess is common in random forks (234 of 826), rare in what people
write (2 of the 27 T6 gains in the tests, none in the docs), at most 5
unknowns, and removed by some other writing in most of the random
specifications that have it (173 of 234; 164 of the 199 whose writings
were all enumerated), and in every T6 gain of the tests (the vectors hold 7
that no writing frees of it, all enumerated). Of the 61 random ones with
excess in every writing, 26 were sampled: for those, "every writing" means
every writing sampled.

### Decisions, with their reasons

1. **No cost gate.** The rule refuses a specification for being a product,
   never for being costly: a feed with excess is joined and covers the
   read, so the replica that asks for it reads exactly, and refusing it
   would take away a read its author can write and run on their own
   replica. The excess is measured instead, as a cost the author should be
   warned of: it is the number of extra unknowns a feed fans out over, and
   it can be removed by writing a condition's host before the branches it
   does not name (when some writing has none), or by the dependent cut
   (jinaga-spec#156), which the replicator, not the client, would adopt.
2. **One parameterized predicate, not a fourth copy.** `LevelBy several
   forks` and `tierErrorsBy several forks` hold T4, T5 and T6, so every
   theorem from the check to the cover is proved once, and T5's and T4's
   statements are unchanged (`contextChainBy_linked` is `tierBy_linked`).
3. **A later match must join a match in scope, never only a given.**
   Joining only a given is a second way into the level that does not go
   through it: `fork-joins-given` (H3) is then a product, its feed and its
   level both, and so are `later-match-joins-only-the-context` and its
   condition form `condition-level-product`.
4. **An existential condition may name the earlier matches of its host's
   level** (the key gate, out of scope at T4). Its first match still joins
   its host, so its level hangs from the host, and the further joins are
   joins to the scope, which the walk carries (`fork-condition-names-earlier`,
   jinaga.js `joinedNotExistsRevisionSpec.ts`, J307).
5. **In an existential condition or a child specification, a later match
   may join a match of its context instead of one of its level**: the
   host, the host level's earlier matches, or the enclosing unknowns
   (`condition-later-joins-host`, `condition-later-joins-earlier`,
   `child-later-joins-enclosing`). Those matches are bound in the feed's
   prefix before the level starts, so the feed is joined through them and
   neither it nor the level is a product. The proof took this with no new
   hypothesis on any final theorem: a level's context in fork mode is the
   givens, its scope every match bound so far, and `Hangs` lets a
   condition's level hang from everything accumulated. A given stays
   excluded (decision 3).

### The hypotheses and their checks

| Hypothesis | Check | Proof | Port | Negative vector |
|---|---|---|---|---|
| `s.Forked` | `isForked`, `forkErrors` | `isForked_iff`, `forkErrors_nil_iff` | `context-chain.ts` (`forkErrors`, `isForked`, `conditionedForkErrors`) | `vectors/context-chain/`: `fork-joins-given` (H3, a product), `later-match-joins-only-the-context`, `condition-joins-context`, `condition-level-product` (each a product), `repeated-path` (refused, not a product) |
| `s.Apart` | as for T1 | `Specification.isApart_iff`, `withDistinctLabels_apart` | as for T1 | `chain/reused-label`, `context-chain/polar-reused-label` |
| `RootedMatches` of each descendant (for `tierBy_cover`) | none needed: it follows from the tier (`tierBy_rooted`) | | | |

**Mutants** (`forkMutants`, `Vectors.lean`, and the runner), each caught
by a named vector. Four widen the tier: three are caught where what they
accept has a product feed or level, and the fourth, a path condition
written twice, by `repeated-path`, which is not a product:

| Mutant | Caught by |
|---|---|
| A later match joins the match before it only (T5) | `child-later-joins-enclosing`, `condition-later-joins-earlier`, `condition-later-joins-host`, `documents-of-one-author`, `fork-condition-names-earlier`, `fork-diamond`, `fork-excess-written-after`, `fork-excess-written-before`, `fork-in-child`, `fork-in-condition`, `fork-later-joins-context`, `fork-tree`, `key-gate`, `later-match-joins-the-context` |
| A later match may join a given instead of a match in scope | `condition-level-product`, `fork-joins-given`, `later-match-joins-only-the-context` |
| A later match joins an earlier match of its own level, not a match of its context | `child-later-joins-enclosing`, `condition-later-joins-earlier`, `condition-later-joins-host` |
| An existential condition's first match may join anything in scope instead of its host | `condition-joins-context` |
| An existential condition's level is not checked | `condition-joins-context`, `condition-level-product` |
| An existential condition names only its host and the context (T5) | `condition-later-joins-earlier`, `fork-condition-names-earlier`, `key-gate` |
| A later match makes no join beyond its targets | `documents-of-one-author`, `fork-later-joins-context`, `later-match-joins-the-context` |
| A path condition may be written twice | `repeated-path` |

## T7: the dependent cut

T5 and T6 cut each excluding feed as written, so which feeds a writing asks
for depends on the order of its conditions and matches. This stage proves
that cutting each excluding feed at what its condition depends on
(`dependentFeeds = buildFeedsBy true`, `Cut`) removes that dependence, for
every read apart, with no tier check beyond `isApart`.

### The writing relation

`Specification.Reorders s t` (`JinagaSpec/NormalForm.lean`): the same
givens, and at every depth (the top level, each existential condition, each
child specification) the matches of each level in another order and the
conditions of each match in another order. Each condition stays on its
match. Both writings must be apart (`Specification.Apart`: every descendant
well formed, labels declared once, givens named once). Well-formedness puts
each match after the matches it names, so a writing that puts a match first
is not apart and is not covered. The relation is decided by
`Specification.isReorderOf` (the two sort alike, `Specification.sorted`;
`Specification.isReorderOf_iff`). It is symmetric and transitive
(`Specification.Reorders.symm`, `.trans`).

### What is proved (`Proofs/Dependent*.lean`)

* `dependentFeeds_reorders` (`Proofs/DependentFeeds.lean`): if
  `s.Apart`, `t.Apart` and `s.Reorders t`, each feed of `dependentFeeds s`
  is `asFeed s.given F` for some `F` with a partner `asFeed t.given F'` in
  `dependentFeeds t`, where `LevelRel id F F'`. The two feeds have the same
  matches, each with the same unknown and the same path conditions, and the
  same existential conditions, each with its matches written again, though
  possibly on another match of the feed. By symmetry this holds in both
  directions.
* `dependentReadKeys_reorders`: the two reads' dependent feeds have the same
  keys (`Specification.readKey`), as sets. T7 assumed every dependent feed
  of both canonical (`dependentCanonical`); T9 proved that of every read
  apart (`dependentFeeds_canonical`) and dropped the hypothesis and its
  check. `readKey_levelRel` is the step: two canonical
  feeds of one given list with related matches have one key
  (`Specification.sameFeed_of_levelRel`).
* Equality is as sets, not as lists. The statement says nothing of order or
  multiplicity: a writing walks its units in its own order, so it can emit
  its feeds, and each feed's matches, in another order. A renaming is not a
  reordering, so renaming is not in the statement; `Feed.key_rewrites`
  covers it for a feed's identity.

The proof goes level by level. A level's walk hands on the same completions
in every writing (`levelComp_corr`). A unit's excluding feed at a condition
is its cut's base, then the states of the conditions it depends on
(`unit_feed`). The base keeps exactly the blocks of the units the unit needs
(`keep_eq`), and those are the same units in every writing
(`needed_corr_imp`, through the closure `ReachIn` under `NoForward`). Every
condition a condition depends on is walked before it in every writing
(`trips_prec`). So the related state of each such condition can be chosen
in the other writing (`state_corr`, `Corr.transport`), and the restoring
feeds follow by induction on size (`exclusions_corr`). Projections and
children follow (`projectionFeeds_corr`).

### Decisions, with their reasons

* **`place` is not needed.** Under `Reorders` each condition stays on its
  match, so the cut reads the same host in every writing. Moving a
  condition to another match is not a reordering, and it does change the
  dependent keys: the moved vectors (`movedSameKeysUnplaced`, false on
  `documents-unless-linked`, `hidden-comment-on-a-deleted-document`,
  `repeated-condition-on-two-matches`) are the counterexample, and
  `placedFeeds` fixes them. The narrowest true statement for the dependent
  cut alone is the reordering one proved here.
* **Keys need canonicity.** A non-canonical feed has no key (`readKey` is
  `none`), and `LevelRel` does not count repetitions, so the key statement
  assumed it of both writings. On every vector, every dependent feed of an
  apart writing is canonical (55 of 55 writings). T9 proved it of every read
  apart (`dependentFeeds_canonical`), and the hypothesis went. As T7 left
  it, the walk carried `Hygiene` (`hygiene_units`, `hygiene_hist`,
  `hygiene_comp`), whose conjuncts are those of `Specification.canonical`
  but two: labels declared inside a feed's carried conditions, and scope
  against the givens the feed uses. The proof would carry those through
  `levelFeeds`, and show that a cut keeps every match a kept match names
  (`needed` is closed under free labels), so that dropping the others
  leaves the feed scoped.
* **Cover and linkage are not proved for the dependent cut.**
  `Proofs/Cover.lean` and `tierBy_linked` are stated for the written cut
  (`dep = false`). Cover uses the excluding feed in one place: `evd_neg`
  takes a condition's witness from the row of `Q ++ level N` that extends
  the excluded row (`Reached.emit`). For the dependent cut that feed is
  `c.feed ++ level N`, so the proof needs two invariants of the walk at each
  condition: every row of `Q` restricts to a row of `c.feed`, and `N` is
  scoped in the givens and `c.feed`'s labels. The second is the closure
  above. A restoration's context `X` is then that cut, and the invariants
  pass into its levels. `tierBy_linked` needs the cut hooked
  (`levelFeeds_hangs`): each kept match joins one kept before it or the
  context, again by the closure. Neither is proved here.
  At T7, `check-feeds dependent` (then run by `scripts/verify.sh`; T12 has
  since removed it) screened all three
  claims on random specifications apart (`genFeedSpec`, `genChildSpec`) and
  their apart reorderings, including those that reorder a level nested in
  a condition or a child specification's: on seeds 1 to 30, 500
  specifications each, 34,329 writings (2,487 forked), each on four random
  graphs with no extra facts and with some, with no counterexample to
  cover, canonicity or joins. Dropping one dependent feed breaks cover 315
  times on the 720 writings of seed 1 (300 specifications). On the measured corpora (`deliver.mts`), every dependent feed of
  every writing is joined (`dependentNotLinked` is 0), random forks
  included. Cover is also checked on every feed vector (`Vectors.lean`).
* **K and delivered facts are measured, not proved.** See below.

### What each cut costs and delivers

**K.** Feed by feed (the two walks list the same feeds in the same order), the
dependent cut's K is never above the written cut's where both are measured.
`deliver.mts` counts it on every writing it compares (below; random
specifications from seeds 51 and 52, 100 of each generator):

| Corpus | writings | feeds K W>D | feeds K W<D | cut lengths differ | K not measured |
|---|---|---|---|---|---|
| docs | 28 | 0 | 0 | 0 | 0 |
| hand-built | 90 | 55 | 0 | 0 | 0 |
| jinaga.js | 372 | 6 | 0 | 0 | 0 |
| jinaga.net | 80 | 1 | 0 | 0 | 0 |
| random | 699 | 182 | 0 | 0 | 0 |
| random forks | 626 | 472 | 0 | 4 | 66 |
| vectors | 700 | 119 | 0 | 0 | 0 |

That is measured, not proved. K is not measured on a feed with more than 20
undetermined unknowns (`costOf` returns -1), and a writing whose two cuts
list a different number of feeds is not compared.

**Delivered facts.** `scripts/measure-tiers/deliver.mts`, run by `run.sh`
through `order.mts` with `DELIVER=1`, evaluates each cut on seeded graphs.
For each specification and each of up to six writings (the ones `order.mts`
enumerates or samples), it builds graphs typed to the specification
(`mulberry32`, as in `random.mts`): two facts of each root type, then, for
each fact, successors of each type whose first role points at its type. A
fact gets successors of the first such type with probability 0.7, and of
each later one with probability p if it has successors of an earlier one
(else 1/2), so p sets how often sibling conditions' witnesses fall on one
host. It gets 1 to `fanout` successors of each type it gets any of. p is 0,
0.5 or 1 and the fan-out 1, 2 or 3. For each graph and each cut it counts
the distinct facts the feeds' rows bind (the union over feeds, by the port's
`evalMatches`) and the total rows. A count is one specification, writing and
graph; W is the written cut, D the dependent one.

| Corpus | p | graphs | facts W<D (W none) | facts W>D (D none) | rows W<D (W none) | rows W>D (D none) | max facts D/W | max facts W/D | max rows D/W | max rows W/D | W not ⊆ D |
|---|---|---|---|---|---|---|---|---|---|---|---|
| docs | 0 | 84 | 0 (0) | 0 (0) | 0 (0) | 0 (0) | - | - | - | - | 0 |
| docs | 0.5 | 84 | 0 (0) | 0 (0) | 0 (0) | 0 (0) | - | - | - | - | 0 |
| docs | 1 | 84 | 0 (0) | 0 (0) | 0 (0) | 0 (0) | - | - | - | - | 0 |
| hand-built | 0 | 270 | 1 (0) | 22 (0) | 46 (0) | 0 (0) | 150% | 150% | 300% | - | 22 |
| hand-built | 0.5 | 270 | 13 (1) | 6 (0) | 46 (1) | 9 (0) | 133% | 150% | 400% | 241% | 6 |
| hand-built | 1 | 270 | 2 (1) | 5 (0) | 35 (1) | 15 (0) | 150% | 150% | 400% | 215% | 5 |
| jinaga.js | 0 | 1116 | 0 (0) | 0 (0) | 0 (0) | 0 (0) | - | - | - | - | 0 |
| jinaga.js | 0.5 | 1116 | 4 (1) | 1 (0) | 11 (1) | 2 (0) | 207% | 167% | 300% | 112% | 1 |
| jinaga.js | 1 | 1116 | 14 (2) | 1 (0) | 21 (2) | 3 (0) | 200% | 109% | 300% | 133% | 1 |
| jinaga.net | 0 | 240 | 0 (0) | 0 (0) | 0 (0) | 0 (0) | - | - | - | - | 0 |
| jinaga.net | 0.5 | 240 | 0 (0) | 2 (0) | 0 (0) | 0 (0) | - | 133% | - | - | 2 |
| jinaga.net | 1 | 240 | 2 (1) | 4 (0) | 4 (1) | 0 (0) | 113% | 133% | 175% | - | 4 |
| random | 0 | 2097 | 40 (0) | 7 (0) | 186 (0) | 4 (0) | 800% | 173% | 1100% | 219% | 7 |
| random | 0.5 | 2097 | 51 (0) | 3 (0) | 182 (0) | 4 (0) | 433% | 150% | 900% | 123% | 3 |
| random | 1 | 2097 | 105 (0) | 5 (0) | 381 (0) | 8 (0) | 700% | 138% | 1100% | 150% | 7 |
| random forks | 0 | 1878 | 12 (8) | 1 (0) | 17 (8) | 0 (0) | 267% | 125% | 900% | - | 1 |
| random forks | 0.5 | 1878 | 19 (7) | 0 (0) | 25 (7) | 0 (0) | 300% | - | 1100% | - | 0 |
| random forks | 1 | 1878 | 32 (9) | 1 (0) | 40 (9) | 2 (0) | 267% | 133% | 800% | 300% | 2 |
| vectors | 0 | 2100 | 4 (0) | 2 (0) | 84 (0) | 3 (0) | 150% | 183% | 1300% | 153% | 2 |
| vectors | 0.5 | 2100 | 65 (10) | 13 (0) | 156 (10) | 3 (0) | 500% | 500% | 1600% | 200% | 13 |
| vectors | 1 | 2100 | 112 (9) | 22 (0) | 217 (9) | 20 (0) | 600% | 500% | 1600% | 300% | 24 |

In parentheses, the graphs where the cut with less sends nothing at all; the
ratios are taken only where it sends something. The dependent cut sends more
facts more often than the written cut, except on the hand-built
specifications at p = 0 and 1 and on jinaga.net's at p = 0.5 and 1, and more
rows more often on every corpus and p where the two differ. The written cut
sometimes sends nothing where the dependent cut sends something (up to 10 of
the vectors' graphs at one p); the dependent cut never does. The written cut
sends more facts in at most 8% of a corpus's graphs at one p (22 of the 270
hand-built at p = 0), the dependent cut in at most 5.3% (112 of the vectors'
2,100 at p = 1). On the vectors, jinaga.js and both random corpora, the
dependent cut's extra facts grow more frequent as p rises, since the written
cut's carried conditions remove more when sibling witnesses share a host; on
the hand-built ones they do not (1, 13 and 2 of 270). On every T4
specification measured the two cuts deliver the same facts and rows, and the
docs corpus has none past T4. Where the types a specification walks form a
cycle, the graph leaves off the role that closes it, except a role from a
type to itself, which points, half the time, at an earlier fact of the type.
Distinct givens of one type bind distinct facts where the graph has them.

**Neither cut delivers a superset of the other's facts.** The dependent cut
delivers more where the written cut carries an earlier condition into a
later feed: written, `a[!E y] x` sends `x` only for an `a` that no `y`
excludes, while the dependent cut's `a x` sends every `x`. It delivers less
where the written cut carries an earlier restoration along. The smallest
case the generator found (hand-built T5, p = 0): given `g:G`, read
`a:Item[g=g][!E{x:A[item=a][!E{w:B[a=x]}]}][!E{y:A[item=a][!E{z:A[b=y]}]}]`
on the graph `1:G 3:Item<g=1> 4:A<item=3> 5:B<a=4>`. After `!E x`'s
restoration through `w`, the written cut's feed for `!E y` is `a x w y`,
whose row `a=3 x=4 w=5 y=4` sends 5. The dependent cut's feed for `!E y` is
`a y`, and its restoring feed `a x w[!E y]` withholds 5 while `y=4`
stands. The written cut delivers {3, 4, 5}, the dependent {3, 4}. Both
replicas read no result, so 5 is not needed: the written cut sends it
because its cut, not its condition, holds `w`. So `written ⊆ dependent` is
false, and is not proved. A case built by hand shows the same through a
role from a type to itself: `a:Item[g=g][!E{y:A[item=a][!E{z:A[a=y]}]}][!E{x:A[item=a]}]`
on `1:G 2:G 3:Item<g=1> 4:Item<g=2> 5:A<item=3> 6:A<item=4,a=5>`, where
the written `a y z x` sends 6 and the dependent cut does not. Until
`graphOf` gave a fact a predecessor of its own type, the generator never
gave `z` a witness, so it did not exercise restorations through such a
role.

**A snapshot overstates the written cut's saving.** The measurement
evaluates each feed once, on the final graph. A feed's carried conditions
(`[!E y]` in `a[!E y] x`) filter its rows only against the facts present
then. Facts arrive in any order, and a fact a feed sent before its excluder
arrived stays sent. So the snapshot is a lower bound on what each cut
delivers over a history, and the bound is looser for the written cut, whose
feeds carry more such conditions. Where the table says W < D, the
difference over a history is at most that.

### The hypotheses and their checks

| Hypothesis | Check | Proof | Port | Negative vector |
|---|---|---|---|---|
| `s.Apart`, `t.Apart` | `isApart` | `Specification.isApart_iff` | `isApart` (`established.ts`) | the `reorderings` of `documents-of-one-author`, `documents-unless-linked`, `hidden-comment-in-a-folder` with `apart: false`: their dependent keys differ |
| `s.Reorders t` | `Specification.isReorderOf` | `Specification.isReorderOf_iff` | `isReorderOf` (`writings.ts`) | the `moved` writings (`movedIsReorder: false`, on `candidate-taken`, `documents-unless-linked`, `hidden-comment-on-a-deleted-document` and 3 more): a condition on another match, and on all six other dependent keys |

T7 also assumed `∀ f ∈ dependentFeeds s, f.canonical` (keys only), checked
by `dependentCanonical`. T9 proved it of every read apart
(`dependentFeeds_canonical`), and the check, its port and its vector field
went.

Each feed vector of a read apart lists up to eight other orders of it
(`Specification.reorderings`, `FeedCases.lean`): its top-level matches in
other orders, each with its conditions as written and reversed, and, up to
four, writings apart that reorder one level nested in a condition or one
level of a child specification, at any depth. Each carries `apart`,
`reorderOf`, `sameReadKeys` and
`sameReadKeysAsWritten`. Of the 49 feed vectors, 43 are of a read apart and
carry the list, 39 of them with at least one other order: 91 writings, 55
of them apart. All 55 have the read's dependent keys, and 23 of them have
other keys cut as written. The 36 that are not apart have other dependent
keys. `nested-level-reordered` reorders a restoration's level and
`child-level-reordered` a child specification's; each keeps the dependent
keys and changes the keys cut as written, and `random-children-2` reorders
a child's level too. The generator throws if a reordering is not a reorder
of the read (`isReorderOf`), or if an apart reordering has other
dependent keys. The port checks every flag, and `movedIsReorder` on each
`moved` writing.

**Mutants** (`depMutants`, `CheckFeeds.lean`). Each is caught by a named
vector, now also through the other orders:

| Mutant | Caught by (first named) |
|---|---|
| Cut at the whole feed so far, as written | `restoration-cut-from-its-condition`, `tagged-documents`, `tagged-documents-tag-first` and 9 more |
| A restoration's inner levels cut from the whole feed so far, not from the excluding feed at its condition (new) | `restoration-cut-from-its-condition` (new) |
| Keep every match of the level written before the unit (new) | `tagged-documents`, `tagged-documents-tag-first`, `tagged-documents-typed` and 3 more |
| Keep the states of every condition walked before (option 5) | `restoration-cut-from-its-condition`, `documents-unless-linked`, `repeated-condition-counted-twice` and 4 more |
| Only the matches the unit names, not those they need | `hidden-comment-in-a-folder` |
| Within a unit, keep only the enclosing matches' states | `needed-sibling-in-a-unit` |
| Only the top level cut at what each condition depends on; the levels of restorations and child specifications cut as written (new) | `nested-level-reordered`, `child-level-reordered`, `restoration-cut-from-its-condition` |

A port's `isReorderOf` that does not sort the matches of nested levels, or
of child specifications' levels, fails `nested-level-reordered` and
`child-level-reordered` (and `random-children-2`).

The other four dependent mutants are unchanged (`docs/findings.md`).

## T8: the dependent cut covers the read

T7 proved that the dependent cut (`dependentFeeds = buildFeedsBy true`) does
not depend on the writing, and left open whether it serves the read. This
stage proves that it covers the read and that its feeds of a forked read are
joined. Reads still cut as written.

### What is proved (`Proofs/DependentCover.lean`)

* `dependentFeeds_cover`: a replica `g` that holds the givens and every fact
  the dependent feeds deliver on `g ++ B` reads what `g ++ B` reads, the
  results of child specifications included. The hypotheses are exactly
  `feeds_cover`'s: each descendant `WellFormed`, `DistinctLabels` and
  `RootedMatches`, `B` fresh to `g`, `env` settled, the givens in `g`.
* `tierBy_dependent_linked`: if `s.TierBy several forks` and every
  descendant is `WellFormed` and `DistinctLabels` (both in `s.Apart`), every
  feed of `dependentFeeds s` is `Linked` (`isLinked`). For the forked tier
  that is `isForked`.
* The cover proof is one proof for both cuts. `feedsBy_cover`
  (`Proofs/Children.lean`) and `walk_cover` (`Proofs/Cover.lean`) take the cut
  as `dep : Bool` and ask one thing of it, `CutInv`: each excluding feed
  covers its condition where the cover argument reads it (`CutCovers`:
  every witness of the condition at a tuple of the feed so far is a tuple of
  the excluding feed). `cutInv_false` gives it for the written cut, where
  the excluding feed is the feed so far, so `feeds_cover` is now
  `feedsBy_cover` with `cutInv_false`, its statement unchanged.
  `cutInv_cut` gives it for the dependent cut.
* `cutInv_cut` rests on `LevelCtx.unit`. A unit's cut keeps some of the
  feed so far, in order, each match with its path conditions, and some of
  its existential conditions (`Sub`); it is scoped from the givens; and the
  condition is scoped after it (`CutOK`). Then every tuple of the feed so
  far restricts to a tuple of the cut (`restrict`), so the cut covers the
  condition (`CutOK.covers`). The cut is scoped because a kept unit uses no
  label of a unit dropped (`kept_scoped`): a label a match uses and does not
  declare is one it names freely (`used_free`), so the match needs that
  label's match (`needs_of_used`), and `needed` is closed under needing
  (`mem_needed`). `keep_eq` states what the cut keeps of the partial feed
  as a list: the blocks of the units the unit needs, in order.
* `cut_partner` (from `excluding_partner`, `walk_partner`): each
  dependent feed keeps some of a feed cut as written (`Sub`), and is scoped.
  Both theorems below rest on it.
* Rootedness (`RootedOnce.of_sub`): every dependent feed is rooted and
  binds each label once, none a given, which `feedsBy_cover` needs of every
  feed it reads, because the written feed it keeps some of is
  (`levelFeeds_rootedOnce`).
* Joins: a hooked feed keeps hooked under that (`hooked_sublist`, `hooked_of_sub`): a kept match's path
  condition names a match before it in the written feed, that label is in
  the kept feed's scope, and it is not a given, so it is a kept match before
  it. `tierBy_walk_hooked` gives the written feed hooked.

Not proved:

* That every dependent feed of a read apart is canonical, the hypothesis of
  `dependentReadKeys_reorders`. T8 did not prove it, because the canonical
  check reads labels declared at any depth (`bindsOnceDeep`) and the cover
  proof tracks only a feed's own matches; T8 screened it instead (ten seeds
  of 200 specifications, about 4,500 writings apart, no counterexample).
  Since proved in T9 (`dependentFeeds_canonical`), and the screen no longer
  checks it.
* Cover of a read with a match that has no path condition. `feeds_cover`
  does not claim it of the written cut either.
* The dependent cut's K against the written cut (measured in T7, never
  higher).

### Decisions, with their reasons

* **Cover proved for the cut, not reduced to the written cut.** Neither
  cut delivers a superset of the other's facts: on seed 1's 150
  specifications, the dependent feeds deliver a fact the written ones do not
  on 44 of 1,041 graphs, and the written ones one the dependent do not on 6
  (as T7 found with `deliver.mts`). An excluding feed that drops a match its
  condition does not need no longer delivers that match's facts, and one
  that drops a constraint can deliver facts the written feed would not. So
  cover of the dependent cut does not follow from the written cut's
  deliveries. The written proof reads an excluding feed in one place, where
  the first failing condition is checked; there it needs only that the feed
  covers the condition. That one requirement became `CutInv`, and
  everything else in `Proofs/Cover.lean` was generalized over `dep` without
  change of argument.
* **Joins reduced to the written cut.** The kept matches of a dependent
  feed are scoped, so each one's path condition names a kept match. That
  makes hookedness pass from the written feed to the dependent one, and the
  tier theorems' `Hangs` induction is not repeated for the new cut.
* **Rootedness of the segment in the walk's invariant; of each feed from
  its partner.** `CutInv.next`, which enters the next child segment, also
  received that segment's `RootedMatches`, which the cut's scoping was
  thought to need (`LevelCtx.rooted`). T9 found it unread and removed it:
  scoping needs no rootedness. That each dependent feed is rooted once
  is not carried in the invariant: a first draft proved it by its own walk
  (`walk_rootedOnce`, about 50 lines), and the simplification pass replaced
  that by `RootedOnce.of_sub` from the partner feed the joins proof already
  builds. In T9 `walk_rootedOnce` returned as a seven-line corollary of
  `levelFeeds_rootedOnce`, since the partner no longer carries rootedness.
* **`tierBy_dependent_linked` assumes the read well formed with distinct
  labels**, which `tierBy_linked` does not. The cut is computed from
  `needed`, which is the dependency closure only on scoped levels whose
  labels are declared once. Every read the replicator serves is apart, and
  `isApart` decides both.
* **The screen.** Cover and joins left `check-feeds dependent`. A guard
  that screened cover only on reads with an unrooted match ran on none of
  ~4,500 writings across ten seeds: the generator never makes one. So the
  screen then checked canonicity alone. T9 proved canonicity and aimed the
  screen at theorem 5, deferral and the page.

### Is the dependent cut fit to replace `buildFeeds` for reads?

Not yet. For what a replica needs to read, it is: the dependent feeds cover
the read under the hypotheses the written cut needs, and its feeds of a
forked read are joined. It does not depend on the writing (T7). But the
replicator also needs each read's dependent feed to be one some rule
establishes, and the other feed theorems proved of `buildFeeds`. Until
those hold for the dependent cut it should not replace `buildFeeds`:

* **Theorem 5** (jinaga-spec#156; `Content.lean`, the note on
  `Specification.writtenFeeds`): each dependent feed of a read has the key
  of a feed some writing of a rule writes. T8 checked it on every feed
  vector and did not prove it; its last step,
  `Specification.sameFeed_of_levelRel`, was proved. It was still open after
  T10. T12 has since proved it for some writing apart that reorders the
  read (`dependentFeeds_written`), not for the writings a rule's feeds are
  cut from (T12, "the rule side").
* **That every dependent feed of a read apart is canonical**, the hypothesis
  of `dependentReadKeys_reorders`. Proved in T9.
* **Deferral, page, nodup and renaming** for `dependentFeeds`, which
  `docs/status.md` lists as unproved under jinaga-spec#156: the analogues of
  `feeds_defer`, `feeds_local`, `buildFeeds_nodup`, and of the renamed forms
  through `withDistinctLabels` (`feeds_defer_renamed`, `feeds_cover_renamed`,
  `buildFeeds_nodup_renamed`). T9 proved nodup and the renamed forms of
  nodup, cover and canonicity. T10 proved deferral in its dependency form,
  and its renamed form; the positional form is false of this cut. T11
  proved the page (`dependentFeeds_local`).

Switching would change (as T10 left it):

* **A read's feeds, and with them what the replicator decides.**
  `Specification.feeds` (`Content.lean`) is `buildFeeds` of the read
  renamed; `Proof.feeds` and `Specification.readKeys` are built from it, and
  `Policy.shares` and `Policy.distributes` read `Proof.feeds`. Whether a
  read's dependent feed matches a rule's established feed then decides the
  read: that is theorem 5.
* **Not the rule side.** `Rule.writingFeeds` and `Rule.established` are
  built from `writtenFeeds`, its own definition (`buildFeedsBy false`,
  `Feeds.lean`), not from `buildFeeds`. Switching leaves them, and
  `content_own`, `content_equivalent` and `feed_own`, as they are
  (`docs/findings.md`: the rule side is unchanged by design).
* **Feed identities.** An excluding feed that drops matches has another
  `feedKey` and `readKey`, so every read with such a condition gets new feed
  hashes. Bookmarks for those feeds start over in jinaga.js and
  jinaga-server.
* **The theorems stated on `buildFeeds`.** These include `feeds_defer`,
  `feeds_local`, `feeds_cover_renamed`, `feeds_defer_renamed`,
  `buildFeeds_nodup` and `buildFeeds_nodup_renamed`, `tierBy_linked`,
  `tierBy_hooked`, `tierBy_cover`, `chain_tier`, `chain_canonFeeds`,
  `gate_tier`, `buildFeeds_consistent`/`appendOnly` (`Contested.lean`),
  `buildFeeds_relabel`/`legal`, `buildFeeds_positivesLast` and
  `mem_buildFeeds`. 22 files of `Proofs/` mention `buildFeeds`. Each would
  need restating for `dependentFeeds`, or a proof that it transfers. Cover
  (`dependentFeeds_cover`, `dependentFeeds_cover_renamed`), joins
  (`tierBy_dependent_linked`), nodup (`dependentFeeds_nodup`,
  `dependentFeeds_nodup_renamed`) and canonicity
  (`dependentFeeds_canonical`, `dependentFeeds_canonical_renamed`) now do.
  Deferral is restated, not transferred: `dependentFeeds_defer` and
  `dependentFeeds_defer_renamed` (T10) say what `feeds_defer` says of a
  match a feed's labels need, and `feeds_defer`'s positional statement is
  false of the dependent cut (`dependent-positional-deferral`). A theorem
  that cites `feeds_defer` for a match a feed does not need would lose it.
  The page (`feeds_local`) and the rest of the list do not transfer.
* **What `SameRead` decides.** `SameRead`'s generators are `collapse` and
  `rename`; its key theorem (`SameRead.readKeys`) reads
  `Specification.readKeys`, the written cut of the read collapsed and
  renamed apart.
  A reordering is not a generator (jinaga-spec#155), and need not be while
  reads cut as written, whose keys a reordering changes (23 of the 55 apart
  reorderings on the vectors). After a switch, `dependentReadKeys_reorders`
  is the statement a `ReadStep.reorder` would need, but adding it also needs
  reorders to commute with `collapse` and `withDistinctLabels`, which
  `Specification.readKeys` applies first; that is not proved.
* **The ports and vectors.** `walkFeeds` in `ports/typescript/feed-builder.ts`
  would call `walkFeedsBy(true, …)` (`dependentFeedsOf` exists). Each feed
  vector's expected feeds and keys would be regenerated, and jinaga.js's
  `buildFeeds` changed to match before its conformance job could pass.

### The hypotheses and their checks

No new hypothesis. `dependentFeeds_cover` uses `feeds_cover`'s, and
`tierBy_dependent_linked` uses `s.TierBy` and two of `s.Apart`'s three, all
with checks, ports and negative vectors already listed (T6 and the table
under T7).

**Mutants.** None of the eleven dependent mutants (`depMutants`,
`CheckFeeds.lean`) breaks cover: evaluated on every feed vector and on the
random screen's specifications, cover failed on none of them. They are
caught by the key, reordering and written-keys statements
(`depCaseCatches`), as in T7, and all eleven still are (`check-feeds
mutants`). So no mutant tests `dependentFeeds_cover`. The mutants drop
matches from a cut, which loosens a feed rather than starving it, and the
harness checks no cover; a mutant that breaks cover, and a cover check in
`depCaseCatches` to catch it, were not added.

## T9: the dependent cut is canonical, and binds each label once

T8 left the dependent cut short of replacing `buildFeeds` by theorem 5,
canonicity, and deferral, page, nodup and renaming. This stage proves
canonicity, nodup and the renamed forms, and screens what it does not prove.
Reads still cut as written.

### What is proved

* `dependentFeeds_canonical` (`Proofs/DependentFeeds.lean`):
  `s.Apart → ∀ f ∈ dependentFeeds s, f.canonical = true`. So
  `dependentReadKeys_reorders` drops its canonicity hypotheses:
  `s.Apart → t.Apart → s.Reorders t → ∀ k, k ∈ (dependentFeeds s).map readKey ↔
  k ∈ (dependentFeeds t).map readKey`.
* `dependentFeeds_nodup`: under `buildFeeds_nodup`'s hypotheses (each
  descendant `WellFormed` and `DistinctLabels`),
  `∀ f ∈ dependentFeeds s, (names f.matchList).Nodup`.
* The read renamed first, as a port builds its feeds
  (`withDistinctLabels`), under the hypotheses of the written forms:
  `dependentFeeds_nodup_renamed` (as `buildFeeds_nodup_renamed`),
  `dependentFeeds_cover_renamed` (as `feeds_cover_renamed`, with the
  dependent feeds' deliveries), and `dependentFeeds_canonical_renamed`
  (each descendant well formed and the givens named once, as
  `withDistinctLabels_apart`).
* The step: `cut_partner` now gives each dependent feed `F` a written
  partner `F'` with `Sub F F'`, `F` scoped from the givens, and
  `Deep G0 F []`: every label `F` declares, at any depth, declared once and
  none a given. `Deep` (`Proofs/Dependent.lean`) is `Hygiene` over
  `declaredMatches` rather than a feed's own labels; the walk's within
  lemmas (`walkQ_within`, `state_within`, `levelComp_within`,
  `unitComp_within`) were generalized from `names` to `declaredMatches`, and
  the old `names` forms follow by `names_within_declared`. `Sub` keeps a
  feed's existential conditions in order as well as its matches' paths, so
  a kept feed declares no more than its partner (`Sub.declared`, through
  `declaredMatches_perm'`). Scope is `walk_scoped`, the scoping half of T8's
  `LevelCtx`.

### Decisions, with their reasons

* **Rootedness was never read.** T8's `LevelCtx` carried `RootedMatches`
  of each segment (`ScopedRooted`), and `CutInv.next` received it. The
  scoping argument does not use it, so it went: `CutInv.next`, `walk_cover`
  and `feedsBy_cover` lose a hypothesis, `cut_partner` no longer
  assumes rootedness, and canonicity holds of every read apart, rooted or
  not. Cover still assumes each descendant rooted, as `feeds_cover` does;
  it now takes each written feed's `RootedOnce` from `walk_rootedOnce`, a
  corollary of `levelFeeds_rootedOnce`.
* **Canonicity carried through the partner, not the invariant.** `CutInv`
  is what cover needs of a cut; `Deep` is threaded through
  `excluding_partner` and `walk_partner` instead, which already walk both
  cuts together, and transferred from the written feed by `Sub.declared`.
* **The `dependentCanonical` check goes.** A randomized or vector check of
  a proved statement adds no evidence (jinaga-spec#106): the check, its port
  (`feed-builder.ts`, `run-feed-vectors.ts`), the vectors' field and its
  screen are removed.

### Not proved

* **Theorem 5**: each dependent feed of a read has the key of a feed of a
  writing of it. T9 did not prove it: its last step
  (`Specification.sameFeed_of_levelRel`) was proved, the simulation planned
  in `docs/findings.md` ("Theorem 5: the plan of its proof") was not
  started, and it was checked on every feed vector (`Vectors.lean`,
  `depCaseCatches`) and screened (below). T12 has since proved it
  (`dependentFeeds_written`).
* **Deferral** (`feeds_defer`). The positional statement, for an arbitrary
  `env`, is not expected to carry over: a dependent excluding feed at a
  later unit that does not need `m` does not bind `m`, so if `env` binds
  `m`'s label, `Passes` reads that binding. No counterexample was built;
  `genEnv` binds only givens, and on the screen the positional check flags
  no dependent feed. The
  statement to prove is the dependency form `violationsOn true` checks:
  a feed that binds a match needing `m`, directly or through others, binds
  `m` and passes each of `m`'s negative conditions. Its proof needs the
  converse of `CutCovers`: every tuple of the cut `cutAt true …` passes the
  conditions of each needed match whose states it keeps. Cover needed only
  the other direction, so no lemma of T8 gives it. T9 did not prove it;
  T10 has since proved it (`dependentFeeds_defer`), without that converse; the positional form is
  false of the dependent cut (`dependent-positional-deferral`), and holds of
  a hosted read, a tier's included, with only the givens bound
  (`dependentFeeds_defer_hosted`).
* **The page** (`feeds_local`). A dependent excluding feed `E ++ level N`
  needs `E`'s witnesses delivered, and a witness of a filter in `E` is
  delivered by the excluding feed at that condition only when that feed's
  cut is contained in `E`'s, which needs the matches a cut keeps to be closed
  under the cuts of their own conditions. T9 did not prove it; T11 has since
  proved it (`dependentFeeds_local`).
* `buildFeeds_relabel` and `buildFeeds_legal` for the dependent cut, and the
  rest of the theorems stated on `buildFeeds` (T8's list).

### The screen

At T9, `check-feeds dependent` (`CheckFeeds.lean`, then run by
`scripts/verify.sh` as `dependent 4 60`) drew specifications (`genFeedSpec`,
`genChildSpec`), renamed each apart, drew a graph (`genFeedGraph`) and givens
(`genEnv`), and failed on any dependent feed with the key of no written feed of a
writing (`writtenKeys`), any dependency-form deferral violation
(`violationsOn true`), or any feed that reads otherwise on a replica of
what the dependent feeds deliver (`pageHolds`, with no extra facts and with
all). Theorem 5 enumerates the writings, too many with child
specifications, so it was screened on every fourth specification, all
without children. On seeds 1 to 4: 4,896 dependent feeds, theorem 5 on 60
specifications, no failure, and no positional deferral flag. About 17
seconds. Aimed at the eleven dependent mutants on seed 1, it caught three
(`check-feeds dependent-mutants 1 60`, which prints each mutant's count)
("a needed match without the states of its conditions", "only the
condition's match of the unit, and those that enclose it", option 3); the
vectors caught all eleven. T10 has since proved deferral
(`dependentFeeds_defer`) and taken it off the screen; the positional form is false
(`dependent-positional-deferral`): the screen's positional flag saw no
failure on its draws, where a generator aimed at the case finds one (T10).
T12 has since proved theorem 5, all the screen still checked, and removed it.

### Is the dependent cut fit to replace `buildFeeds` for reads?

Not yet. Theorem 5 is what a replicator needs to match a read's dependent
feed to a rule's established feed, and at T9 it was checked, not proved. At
T9, deferral and the page were checked on every feed vector and screened,
not proved. T10 has since proved deferral in its dependency form, and
positionally for a hosted read with only the givens bound; T11 has since
proved the page (`dependentFeeds_local`); T12 has since proved theorem 5
(`dependentFeeds_written`), for some writing apart that reorders the read,
not for the writings a rule's feeds are cut from (T12, "the rule side").
What switching would change is listed under T8, as T10 left it.

### The hypotheses and their checks

No new hypothesis. `dependentFeeds_canonical` assumes `s.Apart`
(`isApart`, `Specification.isApart_iff`, `isApart` in `established.ts`;
negative vectors as for T1), and the nodup and renamed forms take the
written forms' hypotheses, each already with a check, port and negative
vector. One hypothesis went: `dependentReadKeys_reorders`' canonicity.

## T10: the dependent cut defers what depends on an excluded entity

T9 left theorem 5, deferral and the page open for the dependent cut. This
stage proves deferral in the form the screen checked, shows the positional
form false in general, proves it for a hosted read (a tier's read is one)
with only the givens bound, and leaves theorem 5 and the page open. Reads
still cut as written.

### What is proved (`Proofs/DependentDefer.lean`)

* `dependentFeeds_defer`: under `feeds_defer`'s hypotheses (each descendant
  `WellFormed` and `DistinctLabels`), for every graph `G` and environment
  `env`, each `f ∈ dependentFeeds s` has a descendant `d` such that `f`
  binds only labels `d` declares, and
  `∀ a m b x c, d.matchList = a ++ m :: b ++ x :: c → m ∈ needed x (a ++ m :: b) →
  (∃ y ∈ names (flatten [x]), y ∈ names f.matchList) →
  ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns`.
  A dependent feed that binds a label of a top-level match `x` (with its
  positive conditions joined) that needs `m`, directly or through others,
  sends a tuple only where each of `m`'s negative conditions is unwitnessed,
  or has a witness with a fact of one of its own negative conditions. This
  is the dependency form the screen checked (`violationsOn`). `env` is
  arbitrary, as in `feeds_defer`. `dependentFeeds_defer_renamed` is the
  same of the read renamed first.
* `dependentFeeds_defer_hosted`: `feeds_defer`'s statement, positional, of
  the dependent cut, for a hosted read. Hypotheses: `feeds_defer`'s;
  `∀ d ∈ s.descendants, Hosted d.matchList`, each existential condition, at
  any depth, having a first match with a path condition joining the match
  the condition is written on (decided by `isHostedDeep`,
  `isHostedDeep_iff`); and `∀ x, x ∉ s.given.map (·.name) → env x = none`,
  the environment binding no label but the givens. The givens' binding
  meets the last (`bindGivens_none`: `s.bindGivens facts` binds nothing
  else), so it is satisfiable, and it is how a replicator binds a read. The
  conclusion: every `f ∈ dependentFeeds s` has a descendant `d` whose
  labels it binds only from `d`'s, and
  `∀ a m b, d.matchList = a ++ m :: b → (∃ y ∈ names (flatten b), y ∈ names f.matchList) →
  ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns`.
  `dependentFeeds_defer_hosted_renamed` is the same of the read renamed
  first, hosting checked of the renamed read.
* `dependentFeeds_defer_tier`, the tiers' corollary: a read of a tier from
  the fourth to the sixth (`s.TierBy several forks`, decided by `isTierBy`)
  is hosted (`tierBy_hosted`), since each condition's level is a level from
  its host (`LevelBy.hosted`). Hosting is weaker: the read of
  `dependent-positional-deferral-hosted`, whose tag joins only the given,
  is hosted and in no tier, and the positional statement holds of it.
* The steps. `dependentFeeds_keeps` widens `dependentFeeds_defer`: the
  feed passes `m`'s conditions also when it binds a label of `m` itself
  (`walk_closed`'s `KeepsNeeded` takes either premise). A feed that binds
  no label of `m`'s level leaves each unbound, since the environment binds
  only givens, and in a hosted read each condition's first match joins one
  of them (`Hosted.negatives`), so the condition has no witness
  (`evalMatches_level_unbound`). `tierBy_descendants` generalizes
  `tierBy_rooted` to any property of match lists closed under appending;
  `EachChild.paths` replaces `EachChild.rooted`.
* Deferral's own steps: `passes_of_block` (a tuple at which a unit's block
  holds passes each of the unit's negative conditions), `excluding_prefix`
  (an excluding feed of a level is its context, then the blocks of the
  units its unit needs, then what the unit declares), `needs_closed` (what
  the unit, or a match it needs, needs is before the level or needed by the
  unit), and `walk_closed`.

### What is false

`feeds_defer`'s positional statement, for every read: if a feed binds any
label of a match after `m`, each of its tuples passes `m`'s negative
conditions. The boundary is hosting with only the givens bound, not the
tiers.

* `dependent-positional-deferral` (`FeedCases.lean`): a folder `a`, a
  document `d` of it excluded by an archive *of the folder*, and a tag `t`
  of the folder, after `d`, excluded by its own removal. The dependent
  excluding feed at the removal is `{a, t, x}`: `t` does not need `d`, so
  the cut drops `d`, and the feed sends the tag of an archived folder. It
  fails with `env` binding only the givens. The read is not hosted: the
  archive's first match `z` joins `a`, not its host `d` (so it is in no
  tier either: `tierErrorsBy true true` reports `joinsBefore` on `z`). It is
  `isHostedDeep`'s negative vector.
* `dependent-positional-deferral-bound`: the same read with the archive
  written on the document it names (`z->document = d`). It is hosted and
  forked, so with only the givens bound the positional statement holds.
  With `env` binding `d` to an archived document as well, the feed
  `{a, t, x}` does not bind `d`, its tuple reads `d` from the environment,
  and fails the archive. So the environment hypothesis is needed.

`check-feeds mutants` asserts, on each, that `buildFeeds` meets the
positional statement and `dependentFeeds` does not, at the environment
listed in `positionalMisses`, that the first is not hosted and the second
is, and that `dependent-positional-deferral-hosted` is hosted, not forked,
and meets the statement.

The picture across the tiers, for the positional statement of the
dependent cut:

* T4 and T5 (context chains), for any environment: an unproved argument.
  A later match of a level joins only the one before it, so each match
  after `m` in `m`'s level needs `m`, and a child specification's feeds
  keep the parent's feed, `m` included, as their context. So the
  dependency form would give the positional one with any labels bound. The
  reviewer checked a T4 read whose child `t` joins `a`, with `d` bound: the
  child's feed is `[a, d, t]`, and the positional statement holds. Not
  stated as a theorem; with only the givens bound,
  `dependentFeeds_defer_tier` covers these tiers.
* T6 (forks), only the givens bound: proved (`dependentFeeds_defer_tier`).
  Before the proof, the reviewer's generator aimed at the case (forked
  reads with a match that has negative conditions and a later match that
  does not need it; not committed) found no failure in 7,912 graphs over
  1,978 such reads, and the same generator with joins that leave the tiers
  found 846 failures in 22,240 graphs over reads that are not forked. Both
  counts were reproduced on this branch.
* T6, `env` binding `m`: false (`dependent-positional-deferral-bound`).
* Not hosted: false (`dependent-positional-deferral`). Hosted outside the
  tiers, only the givens bound: proved (`dependentFeeds_defer_hosted`).

The theorems that use `feeds_defer`, `canonFeeds_defer`
(`Proofs/CanonOrder.lean`) and `feeds_defer_renamed`
(`Proofs/DistinctLabels.lean`), state it for any environment. A switch
would restate them on `dependentFeeds_defer_hosted` for a hosted read with
the givens bound, which is how a read is bound, and on
`dependentFeeds_defer` otherwise. Whether anything that relies on them needs
the statement beyond that is not checked here.

**Renaming.** The renamed form takes `Hosted` of the renamed read. That
`withDistinctLabels` keeps a read hosted, or in its tier, is not proved.
`check-feeds mutants` checks that `isHostedDeep` agrees before and after
renaming on every feed case, and the TypeScript feed runner
(`run-feed-vectors.ts`) checks the same on every feed vector. The TypeScript T6 runner checks `isForked` of
the read before renaming (`run-context-chain-vectors.ts`). Once reads
switch to the dependent cut, a port that checks hosting before renaming
relies on that unproved preservation.

### Not proved

* **Theorem 5**, as T9 left it. T10 did not start the simulation planned
  in `docs/findings.md`, and found no shorter route through T7's
  `LevelRel` or T9's `cut_partner`. T12 has since proved it
  (`dependentFeeds_written`), through T7's `LevelRel`, not the simulation.
* **The page** (`feeds_local`). The filter step transfers: a witness on the
  replicator of a condition, at a tuple of the feed so far, extends the
  tuple's restriction to the cut (T8's `restrict`, through the cut's
  `Sub`) to a tuple of the excluding feed. What does not transfer is the
  excluding feed's own filters: `E ++ level N` reads the same on the replica
  only if each filter `E` keeps has its own cut inside `E`. That needs two
  closures. The part of the feed so far that the unit needs is closed under
  needing: `needs_closed` proves it, for any list of matches without
  repeats that names no later match (`NoForward`), so for a nested level
  too, which the walk scopes the same way. Open at T10: a condition a cut keeps
  has the matches it depends on kept by the same cut (`priorMatches` closed
  under its entries), and the assembly of the two into a walk invariant.
  A cut without the closure fails the page (`dependent-page-enclosing`,
  below). T11 has since proved both and the page (`dependentFeeds_local`).
* That `withDistinctLabels` preserves `Hosted` (above).
* `buildFeeds_relabel` and `buildFeeds_legal` for the dependent cut: not
  attempted.

### The screen

At T10, `check-feeds dependent` no longer checked deferral
(jinaga-spec#106): it screened theorem 5 and the page. T12 has since
removed it.

* **The page on drop-one replicas.** The screen checked the page on two
  replicas: the feeds' facts alone, and the whole graph. A cut that loses an
  enclosing match's state fails only on a replica between the two, so it
  then also checked, for each fact the feeds do not deliver, the whole graph
  without that fact and its successors (`dropOnes`, `pageExtras`), in the
  screen and on every feed vector (`depCaseCatches`).
* **A mutant that breaks closure (a).** "Within a unit, keep only the state
  of the match the condition is written in" (`keepsEnclosing := false`)
  keeps, for a condition's holder, only its direct enclosing match, not the
  chain `priorMatches` gives. Its minimal case is a T4 context chain,
  vector `dependent-page-enclosing`: on the replica of the feeds' facts with
  the X and without the Y, the X's excluding feed no longer filters on the
  A's zap, and reads a tuple the whole graph does not have. The page holds
  for it with no extra facts. `dependentFeeds` meets the page on every
  replica checked, and `writtenFeeds` on the replica with the X;
  `check-feeds mutants` asserts all of this. The
  TypeScript port checks cover, not the page, so the vector's page
  assertion is not ported; the port reads the vector's results (53 of 53).
* **Theorem 5 on child specifications.** Theorem 5 enumerated the writings
  of the whole read, too many with child specifications. A feed's matches
  come from one chain of child specifications, so the screen now takes the
  writings of each chain alone (`chainWrittenKeys`). That this equals
  `writtenKeys` is checked, not proved: on every feed vector (`check-feeds
  mutants`), and on 94 reads with children of `dependent 8 60` (a one-off
  run). The screen checks theorem 5 on every other read without children
  and on each read with children whose chains declare at most ten matches
  at each depth.

On seeds 1 to 4 (`dependent 4 60`): 4,896 dependent feeds, theorem 5 on
113 reads (60 before), no failure; 19.2 seconds, against 17.1 before the
drop-one replicas and the chains, measured on the same machine. Aimed at
the twelve dependent mutants (`dependent-mutants 1 60`) it catches five:
"a needed match without the states of its conditions" (4), "only the
condition's match of the unit, and those that enclose it" (9), "a child
specification's cut holds only what its unit needs of the parent feed" (1),
the new one (2), and option 3 (9). It caught three before. The vectors
catch all twelve.

**A targeted search (2026-12-10).** Before these changes, a search outside
the repository drew reads of the tiers and beyond with a generator aimed at
the page's and theorem 5's risky shapes, about 150,000 reads in all. Its
scripts are not in the repository; the drop-one replicas, the mutant and
`chainWrittenKeys` are the parts that moved into `CheckFeeds.lean`. What it
measured:

* the page: no failure over 39,854 graphs in T5, 190,894 in T6, and 34,052
  outside the tiers, each checked on the drop-one replicas and on random
  replicas;
* theorem 5: no failure over 2,035 risky reads in T5 (a dependent feed with
  a key no feed cut as written has), 11,415 in T6 and 9,569 outside the
  tiers, children included through `chainWrittenKeys`, which matched
  `writtenKeys` on all 382 reads where both were affordable;
* in T4 the dependent cut never differed from the cut as written, over
  15,335 reads;
* its generators find failures when there are some: the closure mutant
  failed the page 8 times, and the theorem-5 mutants failed 26, 144, 88,
  163 and 2 times;
* blind spots: the "top-only" mutant (only the top level cut at what each
  condition depends on) was not caught, and the reads were capped at about
  10 to 14 declared matches.

This was a screen, not a proof: T10 left theorem 5 and the page unproved.
T11 has since proved the page, and T12 theorem 5, removing the screen.

`buildFeeds`' mutants were gated on `violationsOn false`, weaker than
`feeds_defer`: it required the tuple to bind `m`'s prefix. They are now
gated on `positionalHolds`, `feeds_defer`'s conclusion (`caughtOn`,
`canonCaseCatches`), and every mutant is still caught; `violationsOn` keeps
only the dependency form.

### Is the dependent cut fit to replace `buildFeeds` for reads?

Not at T10: theorem 5 and the page were checked, not proved. Deferral holds
in the dependency form for every read, and positionally for a hosted read
with the givens bound. T11 has since proved the page, and T12 theorem 5;
see T12 for the list under T8 as it now stands.

### The hypotheses and their checks

| Hypothesis | Check | Port | Negative vector |
|---|---|---|---|
| each descendant well formed, labels distinct (`dependentFeeds_defer`, `_keeps`, `_hosted`) | `isWellFormedDeep`, `isDistinctLabelsDeep` | as for `feeds_defer` | as for `feeds_defer` |
| `∀ d ∈ s.descendants, Hosted d.matchList` (`dependentFeeds_defer_hosted`) | `isHostedDeep` (`isHostedDeep_iff`, through `hostedMatches_iff`) | `isHostedDeep` in `ports/typescript/distinct-labels.ts`, checked against each feed vector's `hosted` by `run-feed-vectors.ts` | `dependent-positional-deferral` (not hosted; the statement fails); positive: `dependent-positional-deferral-hosted` (hosted, in no tier; it holds) |
| `s.TierBy several forks` (`dependentFeeds_defer_tier`, a corollary) | `isTierBy several forks` (`isTierBy_iff`) | `tierErrorsBy`, `isForked` in `ports/typescript/context-chain.ts`, as for T6 | the context-chain vectors with `forked: false`, as for T6 |
| `env` binds no label but the givens | none needed: it is a property of how the read is bound, and `bindGivens_none` proves the givens' binding has it | — | `dependent-positional-deferral-bound` (`d` bound; the statement fails) |

## T11: the dependent cut's page

T10 left theorem 5 and the page open. This stage proves the page, with
`feeds_local`'s hypotheses and no other, and leaves theorem 5 open. Reads
still cut as written.

### What is proved (`Proofs/DependentPage.lean`)

* `dependentFeeds_local`: for `s` with each descendant `WellFormed` and
  `RootedMatches`, a replica `g` with `Fresh g B` against the replicator's
  graph `g ++ B`, an environment with `Settled B env`, and every fact the
  dependent feeds of the renamed read deliver on `g ++ B` outside `B`
  (`∀ id ∈ deliver (dependentFeeds (withDistinctLabels s)) (g ++ B) env, Outside B id`):
  `∀ f ∈ dependentFeeds (withDistinctLabels s), ∀ σ,
  σ ∈ evalMatches g env f.matchList ↔ σ ∈ evalMatches (g ++ B) env f.matchList`.
  These are `feeds_local`'s hypotheses, for the dependent feeds. No tier, no
  hosting, no environment hypothesis. `dependentFeeds_local_distinct` is
  the same for a read whose descendants each declare a label once, not
  renamed.
* The argument. A feed's filter, at a tuple of the feed before it, holds on
  the replicator if the excluding feed at that condition (`C ++ N`) has the
  witnesses the replicator has, and its cut `C` keeps only what comes before
  the filter (`Sub`, `restrict`): then each witness extends a tuple of `C`
  to one of `C ++ N`, which binds only delivered facts. `Backs Out A F`
  says this of every filter of `F` after `A`; `eval_backs` turns it into the
  page, given that every feed of `Out` binds only facts the replica holds
  (`feedsOf_settled`) and is scoped (`cut_partner`).
* Each dependent feed is backed (`excluding_backs`, `walk_backs`). An
  excluding feed is the context, the blocks of the units its unit needs,
  the unit's own level, and the states of the unit's conditions on the
  matches its condition depends on. Each of its filters is backed if the
  cut at that filter keeps only what this cut keeps. Two closures give it:
  (a) a condition this cut keeps depends on no match this cut drops
  (`around_closed`, `trips_closed`: of a unit's entries, one whose match
  another depends on has its dependencies among that one's); (b) what a
  needed unit needs is needed (`needed_trans`). The walk invariant is the
  mutual `unit_backs` and `blocks_backs`.

### The screen

At T11, `check-feeds dependent` no longer checked the page
(jinaga-spec#106): it screened theorem 5 only, until T12 removed it. `check-feeds mutants` keeps the vector
`dependent-page-enclosing` and its assertions: `dependentFeeds` meets the
page on every replica checked, and the mutant without closure (a)
(`keepsEnclosing := false`) fails on a drop-one replica, which meets
`Fresh` and the delivered-outside hypothesis, so the theorem rules it out.
What the screen lost: on `dependent-mutants 1 60` the counts are the same
with and without the page (4, 9, 1, 2 and 9 on the five it catches), so the
page caught no mutant theorem 5 did not. On seeds 1 to 4 (`dependent 4 60`):
4,896 dependent feeds, theorem 5 on 113 reads, no failure; 17.7 seconds,
against 19.1 with the page, measured on the same machine. T12 removed the
screen.

### Is the dependent cut fit to replace `buildFeeds` for reads?

Not yet: T11 checked theorem 5 and did not prove it; T12 has since proved
it. Cover, canonicity, nodup, deferral (dependency form, and positional for a hosted
read with the givens bound) and the page are proved. Relabel and legal are not attempted,
and that renaming keeps a read hosted is checked, not proved.

### The hypotheses and their checks

No new hypothesis: `dependentFeeds_local` takes `feeds_local`'s, each with
a check, port and negative vector as for `feeds_local` (`isWellFormedDeep`,
`isRootedDeep`). `Fresh`, `Settled` and the delivered-outside hypothesis
describe the replica, not the input.

## T12: theorem 5 for the dependent cut

T11 left theorem 5 open. This stage proves it, for every read apart, and
removes its screen. Reads still cut as written.

### What is proved (`Proofs/DependentFocus.lean`, `Proofs/DependentWritten.lean`)

* `dependentFeeds_written`: for `s` with `s.Apart`,
  `∀ f ∈ dependentFeeds s, ∃ w, s.Reorders w ∧ w.Apart ∧
  ∃ f' ∈ w.writtenFeeds, f'.readKey = f.readKey`. Each dependent feed of a
  read has the key of a feed cut as written of some writing apart that
  reorders the read, with `Specification.writtenFeeds` (the written cut of
  the writing renamed, here the writing itself, since it is apart). The
  writing is one the proof chooses, in `Reorders`; it need not be one the
  rule that shares the read has feeds of (below, "the rule side"). The
  hypothesis is the one `dependentFeeds_canonical` takes, and no other.
  `dependentFeeds_written_renamed` is the same for the read renamed first,
  under `dependentFeeds_canonical_renamed`'s hypotheses.
* The writing. At the condition's level, and at each enclosing
  restoration's level, the matches the unit needs come first, in their
  order, then the unit, then the rest (`neededFirst`). Inside the unit, at
  each depth, the positive condition that holds the condition comes first,
  and the condition comes first among its match's negative conditions
  (`focusL`, `focusU`). Then the cut as written puts before the condition
  only what it depends on (`Focused`): the dependent cut and the written cut
  agree there (`exclusions_written`), and at every other excluding feed and
  the projection's feeds they are related by T7's `LevelRel`.
  `readKey_levelRel` turns the relation into equal keys, both feeds being
  canonical (`dependentFeeds_canonical`, of the read and of the writing).
* Such a writing is a writing (`Corr RM`, so `Reorders` by
  `reorders_corr`), keeps scope (`KeepsScope`), and so is apart
  (`apart_written`).

### The screen

`check-feeds dependent` and `check-feeds dependent-mutants` are removed
(jinaga-spec#106), with `chainWrittenKeys` and its equality check: theorem
5 was all the screen still checked. `check-feeds mutants` keeps every
dependent mutant's vector, theorem 5's check on each feed vector
(`depCaseCatches`, through `writtenKeys`), and `Vectors.lean`'s.

What the screen lost: its last run (seeds 1 to 4, `dependent 4 60`) drew
4,896 dependent feeds and checked theorem 5 on 113 reads, no failure, in
16.5 seconds. On `dependent-mutants 1 60` it caught five of the twelve
dependent mutants (4, 9, 1, 2 and 9 reads); the vectors catch all twelve.
It also checked theorem 5 against `writtenKeys`' enumeration of the
writings, where the theorem quantifies over every writing (`Reorders`).
That the enumeration loses no feed up to key is jinaga-spec#145's open
claim: no randomized check runs it now, and every feed vector still
exercises it (`lake exe vectors` and `depCaseCatches` require each dependent
feed to have the key of a feed of an enumerated writing).

### Is the dependent cut fit to replace `buildFeeds` for reads?

Not yet. Theorem 5, cover, canonicity, nodup, deferral (the dependency
form, and the positional form for a hosted read with the givens bound) and
the page are proved. Open:

* **The rule side.** Theorem 5 gives a writing `w` the proof chooses, in
  `Reorders`. The rule's feeds (`Rule.writingFeeds`) are those of
  `R.share.normalize.collapsed.writings.filter isFeedable`. Three steps lay
  between, and T12 proved none:
  (a) the enumeration (`cutOrders`) loses no feed up to read key, the open
  claim of jinaga-spec#145 (`docs/findings.md`, "Open claims");
  (b) `isFeedable` keeps a writing with the feed: false without a
  joinedness hypothesis. Vector `dependent-unestablished-writing` (a read
  apart and rooted, in no tier) has a joined dependent feed {t, d} whose
  every writing has a product feed {t, f}; `check-feeds mutants` asserts that
  the rule sharing it establishes every feed `buildFeeds` cuts and not that
  one, while theorem 5 holds of it;
  (c) normalize and collapse.
  T12 left it open. T13 has since built a candidate rule side from the
  rule's own dependent cut (`Rule.dependentFeeds`), with no writing
  enumerated and joinedness asked of each feed, and proved that the rule
  sharing a read establishes each of the read's joined, canonical dependent
  feeds (`Rule.dependentShares_read`), also when the read's collapsed form
  reorders the rule's share's (`Rule.dependentShares_read_reorders`). Today's rule side is
  unchanged, so (a) to (c) still stand for it as written above (T13).
* `buildFeeds_relabel` and `buildFeeds_legal` for the dependent cut: not
  attempted. Theorem 5 does not give them: it relates a dependent feed to
  a written feed of another writing by key, not the feeds of a renamed read
  to the renamed feeds. They need the dependent cut's `needed` and
  `around` sets, computed from names, to commute with an injective
  renaming, an induction over `levelFeeds true` of its own.
* That `withDistinctLabels` preserves `Hosted` (T10): checked, not proved.
* jinaga-spec#155.

### The hypotheses and their checks

No new hypothesis: `s.Apart` is `isApart` (`Specification.isApart_iff`), the check, port
and negative vectors of T9. The renamed form takes
`dependentFeeds_canonical_renamed`'s, `isWellFormedDeep` and
`givensNamedOnce`.

## T13: the rule side, cut from the rule's own dependent cut

T12 left the rule side open: theorem 5 gives a writing the proof chooses,
and the rule's feeds are those of the writings it enumerates. T13 took
option B of jinaga-spec#165 rather than proving `cutOrders` complete
(jinaga-spec#145): it built a rule side from the rule's own dependent cut, so
no writing is enumerated, and proved that it establishes the feeds of every
read the rule shares. Nothing switched: `buildFeeds`, `Specification.feeds`,
`Proof.feeds`, `readKeys`, `Policy.shares` and `Rule.writingFeeds` kept
their meaning. The pair below is a candidate.

### The definitions (`Content.lean`, "The dependent cut on both sides")

* `Specification.dependentCut s := dependentFeeds (withDistinctLabels s)`.
* `Proof.dependentFeeds p`: `p.spec.collapsed.dependentCut`, as proofs.
* `Rule.dependentFeeds R := R.share.collapsed.dependentCut.filter isJoined`.
* `Rule.dependentEstablished R := establish R.dependentFeeds`, and
  `Rule.dependentShares`, the shape test over it (`sharesIn`, the test
  `Rule.shares` now also goes through).
* `Policy.dependentShares P p`: `p.dependentFeeds` is not empty and every
  one is shared by some rule.

`establish`, the candidate pre-checks (`candidatesIn`) and the shape test
(`sharesIn`) were made generic over the feeds, so the two rule sides share
one definition of each and one proof (`establish_spec`, `mem_candidatesIn`,
`correspondences_candidatesIn`, `sharesIn_establish_iff`), and
`Rule.established_spec`, `Rule.mem_candidates`,
`Rule.correspondences_candidates` and `Rule.shares_iff` are now instances.

### What is proved (`Proofs/DependentRule.lean`)

* `Rule.dependentShares_read`: for `R.share.collapsed = s.collapsed`, every
  `f ∈ s.collapsed.dependentCut` with `isJoined f` and `f.canonical` has
  `R.dependentShares f`. This is the closing theorem: the rule sharing a
  read establishes each of the read's joined dependent feeds.
* `Rule.dependentShares_read_reorders`: for a rule whose share, its fact,
  field and hash projections dropped and collapsed, is the read so dropped
  and collapsed in another order (`s.erase.collapsed.Reorders
  R.share.erase.collapsed`), the read's descendants and the share's well formed
  and the read's givens named once, every joined dependent feed of the read
  is shared. This is the case option B exists for: the rule matches a read
  written in another order, and no writing is enumerated. Canonicity is
  discharged (`Specification.dependentCut_canonical`, from T9's
  `dependentFeeds_canonical_renamed`).
* `Policy.dependentShares_read`: a policy holding such a rule admits the
  proof under the pair, when the proof has a dependent feed and each is
  joined.
* `isJoined_levelRel` (`Proofs/Joined.lean`): **joinedness does not depend
  on the writing**. Two feeds of the same givens related as a form reads
  them (`LevelRel id`: the same unknowns and path conditions, the same
  existential conditions, each written again, on any match of the level)
  are joined together or not at all. It rests on `isConnected_iff`:
  `isConnected`'s search, which runs as many rounds as there are labels,
  succeeds exactly when every two labels of the matches are joined by a
  path of their edges (`connectedOn_iff`; a round that reaches no new
  label reaches none after it, and the labels bound the rounds). The
  invariance then follows: the path conditions alone are the same in both
  feeds (`LevelRel.paths_same`), and once they join the outer labels, an
  existential condition joins its labels to whichever outer match it is
  written on (`LevelRel.joins`). Inside a condition, matches written again
  have the same labels and edges (`corr_conn`).
* `Rule.dependentFeeds_erase` and `Specification.dependentCut_erase`: the
  dependent cut ignores fact, field and hash projections, the rule's and the
  read's (from `buildFeedsBy_erase`, generalized from `buildFeeds_erase`;
  well-formedness survives the erasure, `Specification.wellFormed_erase`).
* `Rule.dependentEstablished_spec`: every dependent established feed is a
  canonical, joined dependent feed of the rule, so no product feed is ever
  established; every canonical dependent feed of the rule has one of the
  same feed among them. `Rule.dependentShares_iff` is the shape test, as
  `Rule.shares_iff`.
* `Specification.dependentCut_reorders`: of two specifications, well formed
  with the first's givens named once, whose collapsed forms reorder each
  other, each dependent feed of the first has a partner in the second's of
  the same key and joined alike (T7's `dependentFeeds_reorders`,
  `readKey_levelRel` and `isJoined_levelRel`). This is why no writing need be
  enumerated.

The equality form, `Rule.dependentShares_read`, stays: it takes no
well-formedness, only the feed's canonicity. The reordering form needs the
share well formed, which `Rule.check` gives every loaded rule, so it does
not subsume the equality form at no cost. T13's first form for a read apart
(`Rule.dependentShares_read_apart`) is gone: the reordering form covers it,
for a rule that loads.

Each hypothesis, and what goes wrong without it:

| Hypothesis | Without it |
|---|---|
| `R.share.collapsed = s.collapsed` | the rule shares another specification |
| `isJoined f` | the product feed {t, f} of `dependent-unestablished-writing`: the filter drops it, so it is never established |
| `f.canonical` | a feed of a read that names a given twice (well formed, `givensNamedOnce` false), or of one with a label out of scope (not well formed), is joined but not canonical, and not shared; probe-checked |
| `∀ d ∈ s.descendants, WellFormed d` (`_reorders`) | the label out of scope, above |
| givens named once (`_reorders`) | the given named twice, above |
| `s.erase.collapsed.Reorders R.share.erase.collapsed` (`_reorders`) | the rule shares another specification. It is stated of the collapsed forms, not of the forms as written: `sibling-conditions-swapped-rule` reorders the read as written (`isReorderOf`), but its two conditions both declare `y`, so renamed apart the copies are named differently and the collapsed forms are not reorderings. The candidate admits that read through the renaming, which is not proved |
| `∀ d ∈ R.share.descendants, WellFormed d` (`_reorders`) | a share in an order its scope does not allow: each of the 20 feed cases whose top-level matches, reversed, are not well formed (`hidden-comment-in-a-folder` among them) has a joined dependent feed the reversed rule does not share. `Rule.check` refuses such a rule at load |
| `p.dependentFeeds ≠ []` (policy) | `Policy.dependentShares` refuses an empty proof, as `Policy.shares` does |
| every dependent feed joined (policy) | `dependent-unestablished-writing-rule`: refused under the pair for {t, f} alone |

### Decisions, with their reasons

Four probes, each named here and below:

* **Probe A (rule sides):** 249 reads, every feed case and `genFeedSpec`
  seeds 1 to 3 with at most seven matches, each shared by a rule written as
  the read and as reorderings of it. Per rule side it counted the reads with
  a joined, canonical dependent feed the rule's established feeds do not
  share: it measured shared feeds, not admitted reads.
* **Probe L (`Linked`):** 113 reads, comparing `isJoined` with `isLinked` on
  their dependent feeds.
* **Probe B (relations):** 298 reads, the feed cases and `genFeedSpec` seeds
  1 to 3, well formed with givens named once, at most seven matches; below,
  "What normalize gives today's rule side".
* **Probe C (admission):** 469 reads, the feed cases and `genFeedSpec` seeds
  1 to 5, at most seven matches, each shared by a rule written as the read;
  below, "What a two-sided switch would change".

* **Joinedness per feed, not per rule (or per writing).** Asking it of the
  whole rule (refuse every feed when one is a product) missed 17 reads,
  among them `dependent-unestablished-writing`, whose {t, d} is joined while
  {t, f} is not (probe A). Today's `isFeedable` asks it per writing, which is
  why it misses that read.
* **`isJoined`, not `Linked`.** `Linked` (ProductFree.lean) has a
  semantic lemma (`isLinked_iff`) but ignores givens: it would refuse
  `tagged-documents`, whose projection feed {d, t} is joined only through
  the given. In probe L, 106 dependent feeds of 48 of the 113 reads are
  joined but not linked.
* **Collapse first.** Without it, a rule whose share repeats a positive
  condition keeps a feed the read's collapsed cut lacks, and the read's
  is missed: one random read, now the vector
  `dependent-rule-repeated-positive-condition`.
* **No normalize.** Cutting the collapsed normal form missed 35 reads of
  probe A (39 with the rule reordered): the normal form is not a writing,
  and need not be well formed. Cutting each writing of the normal form
  missed none, but enumerates the writings and needs a relabel proof for the
  dependent cut, not attempted. Collapse with `withDistinctLabels` is
  enough for reorderings of the collapsed forms, since `dependentCut_reorders`
  does there the work normalize did; it does not cover renaming, nor a
  reordering that only the forms as written share (above).
* **No rooted filter.** `Rule.check` refuses a rule that is not rooted, or
  not well formed, when the policy loads.
* In probe A, the chosen side left no joined, canonical dependent feed of a
  read unshared, with the rule written as the read or reordered; that
  measured shared feeds, not admitted reads (a read with a product dependent
  feed is refused all the same, below). The joinedness of key-equal feeds
  across reorderings never differed (T13 later proved it,
  `isJoined_levelRel`); under a legal renaming of the unknowns, the keys of
  its 389 renamed feeds differed 0 times.

### The mutants

`check-feeds mutants` reports "rule side", and fails unless each is caught by
a named vector. A mutant is caught when some joined, canonical dependent feed
of a read is not shared by the mutant's established feeds of the rule sharing
it, or when the mutant establishes a feed that is not joined. The same loop
asserts the real rule side never fails, over every feed case, with the rule
written as the read, renamed, with its projections erased, as its
reordering, and as its reordering renamed.

| Mutant | Caught by |
|---|---|
| joinedness per rule | `dependent-unestablished-writing` |
| no collapse | `dependent-rule-repeated-positive-condition` |
| cut the collapsed normal form | `hidden-comment-in-a-folder`, and others |
| cut as written, per feed | `dependent-positional-deferral`, and others |
| no joinedness filter | `dependent-unestablished-writing` (establishes {t, f}) |
| today's `Rule.writingFeeds` | `dependent-unestablished-writing` |

`check-feeds mutants` also asserts, on `dependent-unestablished-writing`,
that `R.dependentShares` holds of every joined dependent feed while today's
established feeds miss one.

### Vectors and port

The established vectors `tagged-documents-read`,
`tagged-documents-tag-first-read` and the new
`dependent-unestablished-writing-rule`, `dependent-product-only-when-cut-rule`
and `sibling-conditions-swapped-rule` carry `dependentEstablishedFeeds` and
`dependentRuleReadAdmitted`. The port's `ruleDependentFeeds`
(`content-store.ts`) cuts the same way, and `run-established-vectors.ts`
compares both fields: 39 of 39 pass. `check-feeds mutants` asserts what the
last two record.

### What a two-sided switch would change

Switching reads to `Proof.dependentFeeds` and rules to
`Rule.dependentEstablished` together:

* **Some reads go from admitted to refused.** A read whose feeds cut as
  written are all joined, but one of whose dependent feeds is a product, is
  admitted by today's pair and refused by the candidate pair. Two vectors
  record it, both with `readAdmitted` true and `dependentRuleReadAdmitted`
  false: `dependent-unestablished-writing-rule`, and
  `dependent-product-only-when-cut-rule`, the smaller, found in review. In
  it, `z` joins `a` to `y` in every written feed, and the comment's excluding
  feed cut at what it depends on, {a, y, m, c}, does not need `z`: a product.
  In probe C, 424 rules loaded and 422 proofs were bound; 420 reads were
  admitted by both pairs, one by today's alone (the feed case
  `dependent-unestablished-writing`), and none by the candidate's alone. No
  random read of probe C was lost: the loss needs a match only a written
  order brings into a feed.
* **What `Proof.bound` does is a choice.** `Proof.bound` runs
  `isConnectedDeep`, which asks that every feed `buildFeeds` cuts be joined.
  `Replicator.read` refuses an unbound proof with 400 before it reads any
  rule, and `content_own`/`content_equivalent` are stated of the proofs it
  lets through.
  - If `isConnectedDeep` switches to the dependent cut, the reads above are
    refused with 400 at bind time, so `Replicator.read` answers them
    differently, though `content_own` and `content_equivalent` carry over as
    stated.
  - If it does not, a proof can be bound with a product dependent feed:
    `Policy.dependentShares_read`'s `hj` (every dependent feed joined) is
    then not enforced at bind time, and such a read passes binding and is
    refused at distribution.

  Which of the two to take is the user's decision; T13 does not take it.
* **Content storage carries over.** `content_own` and `content_equivalent`
  read `Policy.admits` and `contentMatches`, which follow descendants, not
  feeds: unchanged, for the proofs `Proof.bound` lets through (above).
* **Restated, mechanically.** `feed_own`, `Rule.covers_iff`,
  `mem_assignments`, `Policy.distributes_iff`, `request_cost` and
  `candidates_larger` name `Rule.writingFeeds` or `Rule.established`. Each
  is restated with `R.dependentFeeds`; their proofs go through the generic
  `establish_spec`, `correspondences_candidatesIn` and
  `sharesIn_establish_iff` already shared.
* **No longer by construction.** `Rule.established_normalize`,
  `Rule.established_rewrites`, `covers_normalize`, `shares_normalize` and
  the `Policy.*_rewrite` theorems (R1: a rule's feeds do not depend on how
  its share is written) hold today because normalize erases the writing.
  For the dependent side, reordering of the collapsed forms is proved
  (`Rule.dependentShares_read_reorders`), and so are dropped projections
  (`Specification.dependentCut_erase`); renaming is not (below, "What
  normalize gives today's rule side").
* **T6 noninterference** (`binds_local`, `page_local`) uses
  `mem_connectedWritings` and that flat feeds are writing feeds. It would be
  re-proved with T8's `dependentFeeds_local`, `collapsed_rooted`, and that
  the flat feeds of the collapsed share are joined. The per-feed filter may
  drop a product flat feed from `Tupled`.
* `Tupled`, `Relevant` and T1 read `Rule.writingFeeds`, and every feed's
  identity and hash would change.

### What normalize gives today's rule side, and what the candidate keeps

Today's rule side cuts the writings of `R.share.normalize` (`erase`, then
`leastNamed`), and the read's own feeds are compared by key. So a rule
matches a read related to its share by:

| Relation | Today's | The candidate |
|---|---|---|
| Matches and conditions reordered, at every depth | by construction (`Rule.established_rewrites`) | proved for reorderings of the collapsed forms, `Rule.dependentShares_read_reorders`. Sibling conditions that declare one label can reorder as written and not once collapsed (`sibling-conditions-swapped-rule`): such a pair needs the renaming |
| A condition repeated, collapsed | collapse, both sides | collapse, both sides; which copy is kept is a renaming and reordering of the other, so it needs the renaming too |
| Fact, field and hash projections | erased by `normalize` | proved ignored, on the rule's side and the read's (`Specification.dependentCut_erase`, and `_reorders` is stated with them dropped) |
| Unknowns renamed legally | by construction (`leastNamed`) | checked, not proved |
| A condition written on another match (`moved`) | not a relation `normalize` erases | not either |

The probe of the reordering question (298 reads: the feed cases and
`genFeedSpec` seeds 1 to 3, well formed with givens named once, at most
seven matches) compared, per relation, the candidate's established keys of
the rule written each way and whether they share the read's joined
dependent feeds, against today's established keys. Reordered (366 pairs),
renamed (298), projections erased (298), renamed and reordered (298): the
candidate missed none and its keys never changed, and today's never
changed either. Moved (6 feed cases) and repeated (2): both sides change on
every moved case and on `repeated-condition-counted-twice`, which are not
relations either side keeps. So on probe B no relation today's keeps is
lost; the one the candidate keeps unproved is renaming, which
`check-feeds mutants` checks on every feed case. That is about relations
between a rule and a read: it is not that every read today's pair admits,
the candidate admits. Reads with a product dependent feed are lost (above,
"What a two-sided switch would change").

### Not proved

* Renaming for the candidate (R1 under a legal renaming of the share's
  unknowns): needs the dependent cut's `needed` and `around` sets to commute
  with an injective renaming (`buildFeeds_relabel` for the dependent cut),
  not attempted. Checked on every feed case and on probe B's 298 reads.
  The reorderings that only the forms as written share
  (`sibling-conditions-swapped-rule`) wait on it too.
* A read with a product dependent feed is refused under the candidate pair,
  even when today's pair admits it because every feed cut as written is
  joined (`dependent-unestablished-writing-rule`,
  `dependent-product-only-when-cut-rule`). Today's pair refuses a read only
  for a product among its written feeds; the candidate refuses for a product
  among its dependent feeds, which can arise where no written feed has one.

### The hypotheses and their checks

No new check. Well-formedness of descendants is `isWellFormedDeep`
(`isWellFormedDeep_iff`); givens named once is `givensNamedOnce`
(`givensNamedOnce_iff`, port `givensNamedOnce` in `well-formed.ts`); both
have T9's and T12's negative vectors. `isJoined` is the filter itself, run
by the rule side (port `isJoined`), not a hypothesis on the input. Canonicity
is discharged by those two (`dependentCut_canonical`). The rule's own
well-formedness (`_reorders`' `ht`) and rootedness are `Rule.check`'s, at
load. `Reorders` between the two forms, projections dropped and collapsed,
is `isReorderOf` of them (`Specification.isReorderOf_iff`).

## T14: placement onto the givens

T13 left reads that the candidate pair refuses because one of their
dependent feeds is a product. T14 asked whether a normal form for where a
condition is written removes some of them. It defined placement onto the
givens, proved that it keeps what a replica reads, and measured what it buys
the candidate pair. Nothing switched: reads and rules are cut as written, as
before.

### The definitions (`PlaceGivens.lean`)

* `Specification.place` (option B of jinaga-spec#156, `Place.lean`, already
  defined): every existential condition, at every level, on the last match
  of its level that it names, or on the first if it names none. On a well
  formed level, the last match a condition names is its earliest binder
  within the level.
* `Specification.liftGivens`: each top-level existential condition that
  names no top-level match goes onto a gate `x: T [x = g, conditions]`,
  bound to a given `g`. There is one gate per given, in the givens' order,
  before the matches. The given is the first one that the level's path
  conditions join (`usedGivens given (ms.map Match.paths)`) and the
  condition's own path conditions name (`givenHost`). With no such given,
  the condition stays where `place` put it. The gates' labels are the first
  of `given`, `given2`, ... that the specification does not name
  (`freshLabels`).
* `Specification.placeGivens s := s.place.liftGivens`.

### Decisions, with their reasons

* **Earliest, not latest.** `relocateConditions` (`Inverse.lean`, as
  jinaga.js's `inverse.ts`) moves a condition to the later of where it is
  written and its binder, so it only ever moves conditions later. Latest is
  not a normal form: a condition written later than its binder stays there,
  so two writings that differ only in where it is written keep different
  feeds, and example 1 as written keeps its product. The mutant that puts
  every condition on the level's last match is caught by four vectors.
* **Gates at the top level only.** Only the top level has givens to bind.
  A nested level, or a child specification's, keeps `place`'s first match
  for a condition that names none of its matches. Moving a condition out of
  its existential condition changes what it means: a mutant that does is
  caught by the feed vector `nested-condition-on-an-outer-match`. Moving a
  condition out of a child specification would filter the parent's rows.
* **One gate per given, not one gate.** `reduceGivenConditions` puts every
  condition on one gate, bound to the first given that has any. Here that
  binds a condition to a given it does not name, and its feed is a product
  (`placement-sprint-board-archived`).
* **The gate's given is joined by the level.** A gate bound to a given that
  only the condition names joins nothing else, so the projection feed is a
  product (`placement-quarter-freeze`). The first draft made that choice,
  and `Rule.check` refused one random rule of probe C for it.

### What is proved (`Proofs/PlaceGivens.lean`)

* `placeGivens_read (hwf : WellFormed s) (hG : (G.map (·.id)).Nodup)`: the
  placed specification reads the same rows, in the same order and with the
  same multiplicity, on a graph that holds each fact once.
* `placeGivens_mem_read hwf`: the same rows as a set, on any graph.
* `placeGivens_readsOf (h : ∀ d ∈ s.descendants, WellFormed d) hG`: the same
  for results with child specifications, as lists. `placeGivens_reads h`
  gives `Specification.Reads`, as sets, on any graph.
* What lies between: `liftGivens_read` and `liftGivens_readsOf` state that
  the gates repeat the whole list `n` times, for some `0 < n`, and once on a
  graph that holds each fact once.
* `Replicator.placeGivens_read` and `Replicator.placeGivens_readsOf`: on the
  store of any history, the lists, with no hypothesis on the graph. The store
  holds each fact once (`Replicator.run_nodup`): since T15a a save drops the
  facts it holds and the repeats in a batch (`Graph.newIn`).
* `place_read` and `place_readsOf` prove the same for `place` alone, with no
  hypothesis on the graph. `wellFormed_place` proves that `place` keeps the
  top level well formed.

The steps of the proof:

* A level reads as its path conditions, filtered at each solution by its
  existential conditions (`evalMatches_paths_filter`). So moving existential
  conditions among a level's matches keeps the list of solutions
  (`evalMatches_rehost`, `evalMatches_placeLevel`).
* A condition that names only givens is a test of the givens
  (`evalMatches_strip`).
* A gate has one solution for each copy of the given's fact while its
  conditions hold, and so one on a graph that holds each fact once
  (`evalMatches_gate`, `evalMatches_gates`). Each binds only its
  fresh label, and binding a label that nothing names changes nothing that
  is read (`evalMatches_bind_fresh`, `resultsAt_bind_fresh`).
* `evalMatches_liftGivens` puts these together, and both `liftGivens_read`
  and `liftGivens_readsOf` follow from it.

Each hypothesis is needed:

* **Well-formedness.** The last match a condition names is its earliest
  binder, and its truth does not depend on its host, only when every label
  it names is in scope.
* **`hG`, for the lists only.** The gate `x = g` has one solution per fact
  whose id is `g`'s. On a graph that holds a fact twice, the gate has two
  solutions and every row is read twice. The sets are the same, so
  `placeGivens_mem_read` and `placeGivens_reads` do without it. No history
  builds such a graph (`Replicator.run_nodup`).

### What placement buys the candidate pair

Each example is decided with the rule written as the read. `bound` is
`Proof.bound`, today is `Policy.shares`, and candidate is
`Policy.dependentShares`.

| Example | Written | `place` | `placeGivens` |
|---|---|---|---|
| 1, sprint board (`placement-sprint-board`) | refused: {t, f} is a product | admitted: the freeze moves to the plan | admitted: the freeze moves to a gate on the sprint |
| 1', the plan written last | refused, not bound | refused: the freeze's earliest binder is the task | admitted (still not bound) |
| 3, catalog (`placement-catalog`) | refused | admitted | admitted |
| 3', the product written first | refused | refused | admitted |
| 2, team alerts (`placement-team-alerts`) | refused | refused | refused |

Example 2 is family 2, and placement does not fix it. The resolution names
the alert and the project, both unknowns, and it is already on its earliest
binder. Its feed {p, t, m, d} does not need the assignment that joins the
project to the team, written or placed.

Probe C covered 470 reads: the feed cases, and `genFeedSpec` seeds 1 to 5
(120 each), with at most seven matches and well formed. Each rule was
written as its read.

| Form | Loaded | Bound | Both pairs | Today's only | Candidate's only | Neither |
|---|---|---|---|---|---|---|
| written | 425 | 423 | 421 | 1 (`dependent-unestablished-writing`) | 0 | 1 (`predecessors-only`) |
| `place` | 425 | 423 | 422 | 0 | 0 | 1 |
| `placeGivens` | 425 | 424 | 423 | 0 | 0 | 1 |

* The read bound only under `placeGivens` is `rand1.1`: a condition that
  names only a given is written on the first match, where its feed was a
  product.
* No form lost well-formedness on any read.

**False: "the candidate pair admits, placed, every read today's pair
admits."**

* `placement-team-alerts` (example 2) and `productOnlyWhenCut` (T13's
  `dependent-product-only-when-cut-rule`) are both bound and admitted by
  today's pair. The candidate pair refuses each, written and placed: each
  product feed comes from a condition that names an unknown.
* What placement buys is the family of conditions that name only givens,
  and conditions written later than their earliest binder. That is
  measured, not proved.

### The mutants

`check-feeds mutants` reports "placement onto the givens", and fails unless
each mutant is caught by a named vector.

* The four admission mutants are caught when the candidate pair decides an
  established `placed` vector differently, the rule written as the read.
* The boundary mutant is caught when a feed vector reads other rows.

The same loop asserts, on every feed case, that `placeGivens` keeps the
rows and keeps a well-formed read well formed. It also asserts that
`placeGivens` is the lift family's own member (`liftWith`) on every feed
case and placed read.

| Mutant | Caught by |
|---|---|
| no gates, each level placed only | `placement-sprint-board-plan-last`, `placement-catalog-product-first` |
| every condition on the level's last match (latest) | `placement-sprint-board`, `-archived`, `placement-quarter-freeze`, `placement-catalog` |
| one gate, on the first given that takes one (`reduceGivenConditions`) | `placement-sprint-board-archived` |
| a gate on the first given the condition names, joined or not | `placement-quarter-freeze` |
| a condition moved out of its existential condition | `nested-condition-on-an-outer-match` (feed vector) |

### Vectors and port

* **Established vectors.** Eight, with `placed`. Each carries `placedShare`,
  `placedRead` and `placedDependentRuleReadAdmitted`.
  - Examples 1 and 3 as written: refused (`dependentRuleReadAdmitted`
    false), admitted placed.
  - 1' and 3': admitted only with gates.
  - Example 2: still refused.
  - Two vectors tell the gate's given apart.
  - `placement-label-taken` labels the plan `given`, so the gate takes
    `given2` (`freshLabels`).
* **Feed vector.** `nested-condition-on-an-outer-match` is new.
* **Port.** `ports/typescript/place-givens.ts` ports `freshLabels`,
  `givenHost`, `liftGivens` and `placeGivens` line for line.
  `run-established-vectors.ts` compares the placed forms and the decision:
  47 of 47 pass.

### Placement and `relocateConditions`

They are not the same function. Over the lists `relocateConditions` is
applied to, the inverse vectors' and 1,200 random specifications
(`genSpec 3`, seeds 1 to 3), 3,340 lists in all:

| Outcome | Lists |
|---|---|
| identical | 2,189 |
| conditions on the same matches, in another order | 98 |
| differ only below the top level (`place` also places nested levels) | 419 |
| some top-level condition on another match | 634 |

Where they differ at the top level, `place` puts the condition earlier.
This is argued from the two definitions, not measured: the probe did not
count the direction.

* on its binder, where `relocateConditions` keeps it where it was written;
* or on the first match, for a condition that names none.

On the inverse vectors, 42 of 43 lists are identical. In
`given-condition-lost`, on the list `[t, p1, given]`, the archive condition
names only `p1`. `relocateConditions` keeps it on `given`, and `place` puts
it on `p1`. So the inverses are not restated through `place`. The port and
jinaga.js are unchanged.

### What wiring placement in would change

* **Both sides would place.** The read's dependent feeds would be cut from
  `s.placeGivens` (then collapsed), and the rule's from
  `share.placeGivens`. The vectors decide it that way. Placing only the
  read gives feeds with gates that no established feed of the unplaced rule
  has.
* **What a replica reads is unchanged**, as a list, on the store of any
  history (`Replicator.placeGivens_readsOf`). `content_own` and `content_equivalent`
  follow descendants, whose results are those of the written form.
* **Whether `Proof.bound` reads the placed or the written form is a
  choice.**
  - If it reads the written form, `isConnectedDeep` still refuses 1', 3'
    and `rand1.1`, though the candidate pair admits their placed forms.
  - If it reads the placed form, they are bound. The bound count of probe C
    goes from 423 to 424.
  - The consistent choice is the form the feeds are cut from: the placed
    one. Then T7 to T13 are applied to the placed form. Their hypotheses are
    checked on it, since that `placeGivens` keeps every descendant well
    formed is not proved (below).
  - T14 does not take the decision.
* **Feed identities change.** They change for every read that has a lifted
  or moved condition. The gates' labels and given paths enter the feeds.
* **Inverses and jinaga.js stay as they are.** The inverses are computed
  from the written form, and jinaga.js's `relocateConditions` keeps the
  latest binder. jinaga.js cuts as written until it is ported.

### Not proved

* **Well-formedness of every descendant of `placeGivens`, and apartness.**
  `wellFormed_place` proves the top level for `place`. The rest was checked
  on every feed case by `check-feeds mutants`, until T15a proved it.
* **What placement buys, as a theorem.** It is measured above, with the
  counterexamples to the general claim.

### The hypotheses and their checks

| Hypothesis | Check | Port | Negative vector |
|---|---|---|---|
| `WellFormed s` | `isWellFormed` (`isWellFormed_iff`) | `isWellFormed` | the existing well-formedness vectors |
| `∀ d ∈ s.descendants, WellFormed d` | `isWellFormedDeep` (`isWellFormedDeep_iff`) | `isWellFormed` | the existing well-formedness vectors |
| `(G.map (·.id)).Nodup` | met by every store a history builds (`Replicator.run_nodup`) | `newIn` and `isIdsUnique` in `content-store.ts` | `batch-ids-not-unique`, `batch-repeats-a-fact`, and `doubledGiven` |

The graph hypothesis is on the replica's store, not on the specification,
and the store meets it. As T14 left it, a save refused whole a batch in which
two facts shared an id, including one fact listed twice, as freshness
refused a batch that named a fact the store held. T15a replaces both
refusals: a save drops the facts the store holds and the repeats
(`Graph.newIn`), and refuses only a collision (`isIdsUnique g D`, in
`Graph.accepts`; see T15a). So no two facts of a
store share an id (`Replicator.run_nodup`), and `Replicator.placeGivens_read`
and `Replicator.placeGivens_readsOf` state the lists with no hypothesis on
the graph. `Replicator.run_idsUnique`, which the store-order theorems use,
is now a corollary.

Before T14, `isIdsUnique` accepted two copies of one fact, so a batch that
listed a fact twice was stored twice. No theorem relied on it: refusing it
changed the statement of none, and no vector. On such a graph the written
form reads a row twice only when a match ranges over the doubled fact, but
placement doubles every row, since a gate ranges over the given's copies.
`check-feeds mutants` records both halves (`doubledGiven`):
`(g: T) { u: U [u->g = g, !E { e: E [e->g = g] }] } => u` on the graph
`[fg, fg, fu]` reads `[[some 2]]` written and placed by `place`, and
`[[some 2], [some 2]]` placed onto the givens; and the save `[fg, fg]` stores
nothing. (T15a changes the save: it now drops the repeat and stores `fg`
once, and `doubledGiven` checks that.)

## T15a: what placement keeps, and a save that drops what it holds

Groundwork for switching reads and rules to the dependent cut with
placement onto the givens (jinaga-spec#165). Two parts: the hypotheses of
T7 to T13 that the placed form must still meet, and the save that drops the
facts a store already holds (maintainer decision 4, widened by the
maintainer to stored facts).

### Placement keeps the dependent cut's hypotheses (`Proofs/Place.lean`, `Proofs/PlaceGivens.lean`, `Proofs/PlacedForm.lean`)

Each of T7 to T13's hypotheses on the read, checked against
`Specification.placeGivens`:

| Hypothesis | Kept by `placeGivens` | Theorem |
|---|---|---|
| every descendant well formed | yes | `wellFormed_placeGivens_descendants` (via `wellFormed_place_descendants`, `wellFormed_liftGivens_descendants`) |
| every descendant rooted (`RootedMatches`) | yes | `rooted_placeGivens_descendants` (via `rooted_place_descendants`, `rooted_liftGivens_descendants`) |
| every descendant `DistinctLabels` | only when the givens are named once (`givensNamedOnce`); counterexample below | `distinct_placeGivens_descendants` |
| givens named once, and the two above: `Specification.Apart` | yes | `Specification.Apart.placeGivens` |
| every descendant `Hosted` (`dependentFeeds_defer_hosted`) | yes | `hosted_placeGivens_descendants` |

`DistinctLabels` is not kept when a given is named twice:
`(g: T, g: T) { u: U [u->g = g, !E { e: E [e->g = g] }] } => u` has every
descendant well formed, rooted and declaring each label once, but placed onto
its givens it declares `["given", "e", "given2", "e", "u"]`: the lifted
condition lands on a gate for each copy of `g`. `check-feeds mutants` checks
this (`givenNamedTwice`, beside `doubledGiven`). So
`distinct_placeGivens_descendants` takes the givens named once
(`givensNamedOnce`), which `Specification.Apart` carries and
`Rule.dependentShares_read_reorders` already requires (`hg`). T11's
`dependentFeeds_local_distinct` does not require it, and needs no theorem
from placement for it: the dependent cut renames apart before it cuts
(`Specification.dependentCut` is `dependentFeeds (withDistinctLabels s)`),
and every descendant of a renamed specification declares each label once,
with no hypothesis (`withDistinctLabels_distinct`). Every other hypothesis
is kept.

`Hosted` holds for a simpler reason than the others: a hosted condition
names its host match, which in a well-formed level is the last match it
names, so `place` leaves it where it is (`hostOf_hosted`), and a hosted top
level has nothing to lift (`liftGivens_hosted`: `t.liftGivens = t`). So on
the specifications the deferral theorem covers, placement onto the givens is
`place` alone. `place` still moves conditions: in
`(g: T) { u: U [!E { e: E [e->u = u] }, u->g = g] } => u` it sorts the path
condition ahead of the existential one.

`TierBy` and the tier predicates were not examined: the deferral theorem
(`dependentFeeds_defer_hosted`) needs only `Hosted`, and the tiers are
corollaries.

The `declaredIn*` lemmas, `scopeAfter_eq`, `rootedMatches_iff` and
`flatMap_append_perm` had copies in two files each; each now lives once
(`Proofs/Basic.lean`, `Proofs/Flat.lean`, `Proofs/Place.lean`).
`wellNamedMatches_antitone` is a corollary of `wellNamedMatches_widen`, which
also covers names a level does not declare.

`check-feeds mutants` no longer screens that `placeGivens` keeps the feed
cases well formed (jinaga-spec#106: a proved statement). It still checks
that it keeps their results on the cases' graphs, beyond
`placeGivens_read`'s hypotheses, and that it is the lift mutant family's
member (`liftWith`).

### A save drops what the store holds (`Content.lean`, `Proofs/ContentCache.lean`)

`Replicator.step` on `.save B` takes the facts of `B` the store does not
hold, each once, in the order of `B` (`Graph.newIn`, `List.eraseDups` after a
filter), and stores them if they name no predecessor outside the store and
themselves (`isClosed`) and none collides (`isIdsUnique g D`: no fact of the
store or of `D` other than `b` itself has `b`'s id); otherwise it stores
nothing. jinaga.js's `MemoryStore.save` (`src/memory/memory-store.ts`) skips
a fact it holds or has seen earlier in the batch, and stores the rest. It
matches by reference (`factReferenceEquals`: type and hash). On one type
and hash for two different facts it keeps the first, where the model
refuses the batch; on one hash for two types it stores both, where the
model, whose id is the hash, refuses. Either needs a forged or colliding
hash.

The requirement, as a theorem: `Graph.accepts_newIn`. On a closed store that
holds each fact once, the save stores its new facts exactly when the batch
*as sent* is closed and collision-free (`isClosed g B && isIdsUnique g B`).
`Replicator.run_save` states it for every store a history builds. So
dropping neither hides a collision nor refuses a batch for repeating a fact.

Where the dropping lives: in `Replicator.step`, and in the three steps that
use the batch (`Cached.step`, `Holding.step`, `Streams.step`), each on the
same `newIn`. It drops a fact equal to a stored or earlier one, not one with
the same id: dropping by id would swallow a collision (mutant below). One
check for collisions covers the store and the batch together; the separate
freshness check is gone. On a closed store, what a save adds is fresh
(`fresh_of_accepts`): a stored fact with a new fact's id would be that fact,
which the batch no longer holds, and a stored fact names only stored facts.
`isFresh` stays, as the check for the hypothesis `Fresh` of the inverse and
stream theorems (`isFresh_iff`).

| Theorem | Statement | Hypotheses |
|---|---|---|
| `Graph.accepts_newIn` | `g.accepts (g.newIn B) = (isClosed g B && isIdsUnique g B)` | `Closed g`, `g.IdsUnique` |
| `Replicator.run_save` | after any history, a save stores the new facts exactly when the batch is closed and collision-free, else nothing | none |
| `Replicator.save_fresh` | a save stores nothing or the new facts, which are fresh | `Closed r.store` |
| `fresh_of_accepts` | what a save adds is fresh | `Closed g` |
| `Replicator.run_closed`, `run_nodup`, `run_idsUnique` | the store is closed, and holds each fact once, under its own id | none |
| `Holding.run_closed`, `Streams.run_closed` | the same for the hold's and the streams' stores | none |
| `wake_on_invalidates`, `held_live`, `stream_sends` | as before, with the batch the save adds (`newIn`) | `stream_sends`: `Closed s.replicator.store` |

`Replicator.placeGivens_read` and `_readsOf` still hold with no graph
hypothesis.

### The hypotheses and their checks

| Hypothesis | Check | Port | Negative vector |
|---|---|---|---|
| `Closed g` | `isClosed [] g` (`isClosed_iff`) | `isClosed` | none: no history builds a store that is not closed (`run_closed`); `batch-not-closed` shows a batch that would break it refused |
| `g.IdsUnique` | `isIdsUnique [] g` (`isIdsUnique_nil`) | `isIdsUnique` | none: no history builds one (`run_idsUnique`); `batch-ids-not-unique` shows the batches that would break it refused |
| `∀ d ∈ s.descendants, WellFormed d` (placement theorems) | `isWellFormedDeep` | `isWellFormed` | the existing well-formedness vectors |
| `Specification.Apart s` | `isApart` (`isApart_iff`, T8) | as T8 | as T8 |
| `∀ d ∈ s.descendants, Hosted d.matchList` | `isHostedDeep` (`isHostedDeep_iff`, T10) | as T10 | as T10 |

### The mutants

Each is in `ContentMutants.lean` and caught by a named content vector. A
mutant that stores a fact twice answers every request as the specification
does (reads compare as sets), so the check also compares the store a
mutant ends with; the vectors record what each save adds (`new`), and the
port's runner checks its store grows by exactly that.

| Mutant | Breaks | Caught by |
|---|---|---|
| refuse a batch that repeats a fact the store holds (the old freshness check) | `run_save` | `batch-repeats-stored` |
| store again a fact the store holds | `run_nodup` | `batch-repeats-stored` |
| refuse a batch that lists a fact twice (the old `isIdsUnique`) | `run_save` | `batch-repeats-a-fact` |
| store a fact the batch lists twice, twice | `run_nodup` | `batch-repeats-a-fact` |
| drop the facts whose ids are stored or earlier in the batch, swallowing a collision | `run_save` | `batch-ids-not-unique` |
| store a batch that gives one id to two facts | `run_idsUnique` | `batch-ids-not-unique` |

### Vectors

Every content vector changed: each save step records `new`, the ids of the
facts it adds, in place of `fresh`. No save's outcome changed in an existing
vector: none re-sent a stored fact or listed one twice except the two
below. `batch-not-fresh` is replaced by `batch-repeats-stored` (a batch
re-sending group A and the plan with the plan's revision now stores the
revision; before, it was refused whole). `batch-repeats-a-fact` is new
(`[plan, plan]` stores the plan once). `batch-ids-not-unique` adds a later
batch whose document collides with the stored plan, refused whole. The
stream and fact read vectors did not change.

### Not proved

* That a replicator dropping what it holds converges with one that does not
  hear the repeat: a statement about several replicas, out of this model.
* `TierBy` under placement (not needed by the deferral theorem).

## T15b: the switch

T13 defined a rule side cut from the rule's own dependent cut, and T14
placement onto the givens; neither was wired in. T15b makes them
production. A read and a rule are cut alike, from the same form, and the
writings are no longer enumerated.

### The definitions (`Content.lean`)

* `Specification.feedForm s := s.placeGivens.collapsed`: placed onto the
  givens (T14), renamed apart, collapsed (jinaga-spec#143).
* `Specification.feeds s := dependentFeeds (withDistinctLabels s)`: cut at
  what each condition depends on (jinaga-spec#156). `Proof.feeds` and
  `Specification.readKeys` read `p.spec.feedForm.feeds`.
* `Specification.isBindable`: the written form `isWellFormedDeep` and
  `isRootedDeep`, the placed form `isConnectedEach` (each descendant
  connected over the givens it uses, renamed apart), every feed of the
  feed form joined, and the givens named once (`givensNamedOnce`).
  `Proof.bound` asks it. `isConnectedEach` is
  `isConnectedDeep` without its second conjunct, that the feeds cut as
  written be joined: the placed form is not cut as written.
* `Specification.isRunnable`: `isWellFormedDeep`, `isConnectedEach` and
  `isRootedDeep` of the written form. A user query is run, never cut into
  feeds, so `Rule.userBound` asks this, not `isBindable`, and `Rule.names`
  runs a user proof only when it is runnable (`Proof.runnable`).
* `Rule.isCuttable`: the share is well formed and rooted at every depth.
  `Rule.cut` is the share's feed form's feeds when it is, none
  otherwise; `Rule.feeds := R.cut.filter isJoined`;
  `Rule.established := establish R.feeds`. `Policy.Tupled` reads `R.cut`,
  products included, since a joined feed's filters read the excluding feeds
  behind them.
* `Rule.check` refuses `notWellFormed`, `notRooted` and `userNotBound`;
  `notConnectable` is gone, and no check replaces it (below, "After T15a").
* Deleted: `Rule.writingFeeds`, `Rule.connectedWritings`,
  `Specification.isFeedable`, `Rule.isConnectable`, `Specification.readsAs`,
  and the T13 candidates (`dependentCut`, `Proof.dependentFeeds`,
  `Rule.dependentFeeds`, `Rule.dependentEstablished`, `Rule.dependentShares`,
  `Policy.dependentShares`). `Specification.writtenFeeds` and
  `Specification.writings` stay: theorem 5 (`dependentFeeds_written`) and
  the vectors' other orders read them, and jinaga.js still cuts as written.

### Decisions, with their reasons

* **Placement is part of determination.** Both sides are placed before they
  are cut. Placing one side only gives feeds with gates that no established
  feed of the other has; the mutants "place the read only" and "place the
  rule only" are caught by `placement-sprint-board`.
* **`Proof.bound` checks connectedness on the placed form**, the form the
  feeds are cut from (T14's recommendation), and only connectedness. That
  placement keeps every descendant well formed and rooted is T15a's
  (`Proofs/PlacedForm.lean`, `Proofs/PlaceGivens.lean`), so those two are
  checked on the written form, as `Rule.check` and jinaga.js's parser
  check them (below, "After T15a"). Connectedness is not checked as
  `isConnectedDeep`, which would also ask that the placed form's feeds cut
  as written be joined: no feed is cut so, and asking it refused with 400
  reads the feeds serve (below, "Vectors whose decision changes").
* **A rule keeps each joined feed, per feed.** A product the rule's cut has
  costs that feed only, not the whole rule (as `isFeedable` cost a writing).
  The mutant "drop the rule if any feed is a product" is caught by
  `dependent-product-only-when-cut-rule` (`check-feeds mutants`).
* **Tupled reads the whole cut.** Products included, so T3 and T6 hold for
  a reader whose rows are filtered by an excluding feed that is a product.

### What is proved

* T6 (`Proofs/Noninterference.lean`): `binds_local` now goes through
  `Specification.feedForm_tracks` (`Proofs/FeedFormTracks.lean`): every
  descendant of a rule's share is tracked, through placement, lifting,
  renaming and collapse (`Tracks`, `Proofs/DistinctLabels.lean`), by a
  descendant of the renamed feed form, and `cutFeeds_descendants`
  (`Proofs/DependentCover.lean`) covers each descendant with feeds of the
  cut. The hypothesis that the share is canonical is gone; `binds_local`,
  `admits_local` and `read_local` take each rule's descendants well formed
  and the rule cuttable (`Rule.Cuttable`), which a policy the loader
  accepts gives (`Policy.cuttable_of_isValid`). `page_local` holds via
  `dependentFeeds_local`, with nothing asked of the rules.
* T3 (`Proofs/ReadsRelevant.lean`): `reads_relevant`, via
  `placeGivens_reads`, `collapsed_reads` and `dependentFeeds_cover_renamed`.
* T5 (`Proofs/Projections.lean`): `Specification.placeGivens_erase`
  (placement commutes with dropping fact, field and hash projections, for a
  written form well formed at every depth), `Rule.established_erase`,
  `distributes_erase` (the read's descendants well formed, `hwf`, and every
  rule cuttable, `hR`).
* The rule side (`Proofs/DependentRule.lean`): `Rule.shares_read`,
  `Rule.shares_read_reorders` (the read's placed form, projections dropped
  and collapsed, reorders the rule's: every joined feed of the read is
  shared, no writing enumerated), `Policy.shares_read`,
  `Specification.feeds_reorders`, `Specification.feeds_canonical`.
* Restated for the production definitions and re-proved, unchanged in
  statement: `feed_own`, `Rule.covers_iff`, `Rule.mem_assignments`,
  `Policy.distributes_iff`, `Rule.request_cost`, `Rule.candidates_larger`,
  `content_own`, `content_equivalent`, and the closing theorem.
* R1: what normalize gave the old rule side is restated in part: that a
  rule shares each joined feed of a read written in another order
  (`Rule.shares_read_reorders`, `Specification.feeds_reorders`), and
  projections (T5 above). That a rule written in another order decides
  alike, and renaming, are checked, not proved (below).

### Vectors whose decision changes

Against the written pair (`readAdmitted` before T15b):

| Vector | Before | After | Why |
|---|---|---|---|
| `tagged-documents-tag-first-read` | refused | admitted | cut at what the deletion depends on, its feed is {d, x} |
| `placement-sprint-board-plan-last` (1') | refused | admitted, and bound | the freeze moves to a gate on the sprint |
| `placement-catalog-product-first` (3') | refused | admitted, and bound | the verification moves to a gate on the customer |
| `dependent-product-only-when-cut-rule` | admitted | refused | the comment's feed {a, y, m, c} is a product |
| `placement-team-alerts` (2) | admitted | refused | the retraction's feed {p, t, m, c} is a product, placed or not |
| content `rule-without-connected-order` | refused at load (`notConnectable`) | loads | placeable; the rule keeps its joined ban feed and drops the product |

An earlier draft of this step, reviewed at 12b5046, checked the placed form
with `isConnectedDeep`. Its second conjunct asks that the placed form's
feeds cut as written be joined, and for 1', 3' and
`placement-sprint-board-archived` they are not, so `Proof.bound` refused
the three with 400 at every endpoint, though their established vectors were
admitted: the archived sprint board was an undocumented loss. With
`isConnectedEach` the three are bound. The fact read vectors
`sprint-board-plan-last-placed` and `sprint-board-archived-placed` read 1'
and the archived sprint board under their own rules: 200.

`dependent-unestablished-writing-rule`, a loss under T13's unplaced
candidate pair, is admitted: placement lifts the freeze onto a gate.
Examples 1 and 3 were admitted by the written pair and stay admitted; they
were gains against the unplaced candidate pair only. Feed tuples change in
the fact read vector `ban-and-unban` (the placed form holds a gate), with
the same answers. Four fact read vectors are new: `sprint-board-placed`,
`team-alerts-product`, `sprint-board-plan-last-placed` and
`sprint-board-archived-placed`; and one content vector,
`user-query-with-a-product-feed`, whose rule's user query has a product
feed and loads. The request vector `symmetric-marks` now requests
the complete feed with its marks written in reverse order, since the feed
it requested before, cut as written, is not one a read now requests.

Probe C again (T14's 470 reads: the feed cases and `genFeedSpec` seeds 1 to
5, each rule written as its read), with the production definitions: every
rule loads (470; 425 before, the old loader refused 45 as not connectable),
425 proofs are bound (423 before: `rand1.1`, a condition that names only a
given written on the first match, is connected only placed, and
`rand4.104`'s placed form is connected though its feeds cut as written are
not joined; the draft's `isConnectedDeep` bound 424, refusing `rand4.104`),
and 424 are admitted (422 before; `predecessors-only` is refused, as
before). Every bound read's feeds are all joined, so the joinedness check
below refuses none of them. No random read was lost.

### Deleted theorems, and why

* The writings glue (`Rule.mem_writingFeeds`, `Rule.mem_connectedWritings`,
  `Rule.isConnectable_iff`, `Rule.Connectable.readsAs`,
  `Specification.binds_readsAs`, `Rule.writingSource_readsOf`,
  `Rule.writingFeeds_erase`, `Proofs/Writings.lean`): about definitions
  production no longer has. `binds_local` no longer needs a writing that
  reads as the share; it follows the share through its feed form instead.
* The normal form's theorems on the rule side (`Rule.writingFeeds_normalize`,
  `Rule.established_normalize`, `Rule.shares_normalize`,
  `Rule.covers_normalize`, `Rule.assignments_normalize`,
  `Rule.names_normalize`, `Rule.Names_normalize`,
  `Specification.writings_normalize`) and what followed from them
  (`Rule.established_rewrites`, `Policy.shares_rewrite`,
  `Policy.distributes_rewrite`, `Policy.tupled_rewrite`,
  `Policy.relevant_rewrite`): the rule side no longer normalizes.
  `Rule.shares_read_reorders` restates only a part of them: a rule shares
  each joined feed of a read in another order. That a rule written in
  another order distributes, is relevant and tuples alike, and the renaming
  half, are not proved for the new side (below). The vectors' `rewritten`
  rules are checked by the generator (`contentRewriteHolds`).
* The collapse theorems on the rule side (`Rule.writingFeeds_collapse`,
  `Rule.established_collapse`, `Policy.shares_collapse`,
  `Policy.distributes_collapse`, `Proof.feeds_collapsed`): stated about the
  writings. The read's equality of feeds with its collapse's is not
  restated (below).
* `SameRead`, `ReadStep` and their lemmas, `Specification.readKeys_relabel`,
  `Policy.shares_sameRead`, `Policy.distributes_sameRead`,
  `undeletedTwice_sameRead`, `Policy.shares_undeletedTwice`,
  `Policy.distributes_undeletedTwice`: the class of a read under renaming
  and collapse, proved for the written cut. `Policy.shares_readKeys`,
  `Policy.distributes_readKeys` and `undeletedTwice_collapse` remain.
* The T13 candidates' theorems (`Rule.dependentShares_*`,
  `Rule.dependentEstablished_spec`, `Rule.dependentFeeds_erase`,
  `Specification.dependentCut_*`, `Policy.dependentShares_read`):
  restated for production as the theorems above.
* `withDistinctLabels_descendant`: replaced by `Tracks` and
  `withDistinctLabels_tracks`, which compose along the feed form's chain.
* `Policy.connectable_of_isValid`: replaced by `Policy.cuttable_of_isValid`.
* `Rule.userProof_bound`: replaced by `Rule.userProof_runnable`, since a
  user query is run, not cut, and need not be bound.

### Not proved

* **Renaming invariance of the cut.** That a legal renaming of a read or a
  rule keeps its feeds' keys was proved for the written cut through the
  normal form (`readKeys_relabel`); for the placed dependent cut it is
  checked on the established vectors (`renamed-read` and the others), not
  proved. `sibling-conditions-swapped-rule` is admitted through a renaming
  `Rule.shares_read_reorders` does not cover.
* **Placement keeps the hypotheses.** Proved by T15a
  (`wellFormed_placeGivens_descendants`, `rooted_placeGivens_descendants`),
  and since the merge no longer checked at run time (below, "After T15a").
* **The converse for rootedness.** `isBindable` now checks the written form
  rooted where it checked the placed form. That a placed form rooted at
  every depth has a written form rooted at every depth is not proved;
  checked on 2987 generated reads with one path condition dropped, and on
  hand cases with a match reached only through an existential condition,
  none differs. Placement keeps each match's path conditions
  (`paths_placeLevel`) and adds only gates, which have one.
* **A read's feeds equal its collapse's.** `Proof.feeds_collapsed` stated it
  for the written cut; no decision here needs it.
* **A rule written in another order decides alike.** The deleted
  `Policy.distributes_rewrite`, `Policy.relevant_rewrite` and
  `Policy.tupled_rewrite` said that a rule written another way distributes,
  is relevant and tuples alike. Nothing restates them: the established
  feeds of two writings of one rule can differ
  (`EstablishedCases.lean`, `sibling-conditions-swapped-rule`), and
  `Rule.shares_read_reorders` says only that each shares the read's joined
  feeds. The content vectors' `rewritten` rules are checked by the
  generator (`contentRewriteHolds`), not proved.

### The hypotheses and their checks

| Hypothesis | Theorem | Check | Port | Negative vector |
|---|---|---|---|---|
| `∀ d ∈ p.spec.descendants, WellFormed d` | `Rule.shares_read_reorders`, `Policy.shares_read`, `distributes_erase` (`hwf`), `reads_relevant` (each placed form by `wellFormed_placeGivens_descendants`) | `Proof.bound` (`isBindable`, `Proof.bound_iff`) | `bound`, `isBindable` | the well-formedness vectors, read through `bound` |
| `ConnectedEach p.spec.placeGivens` | part of `p.bound` (`Proof.Bound`), read by no theorem but RR-1 | `Proof.bound` (`isConnectedEach_iff`) | `bound`, `isBindable`, `isConnectedEach` | `disconnected-proof` |
| `∀ d ∈ p.spec.descendants, RootedMatches d.matchList` | `reads_relevant` (placed by `rooted_placeGivens_descendants`) | `Proof.bound` | `bound`, `isBindable` | `label-before-walk` |
| `R.isCuttable = true` / `R.Cuttable` | `Rule.shares_read*`, `binds_local`, `admits_local`, `read_local`, `Rule.established_erase`, `distributes_erase` (`hR`, every rule of the policy) (placed by `Rule.Cuttable.placed`) | `Rule.check` (`notWellFormed`, `notRooted`; `Rule.isCuttable_iff`, `Policy.cuttable_of_isValid`) | `isCuttable`, `checkRule` | `rule-declares-reserved-label`, `rule-match-without-a-path` |
| `(p.spec.given.map (·.name)).Nodup` | `Rule.shares_read_reorders`, `Policy.shares_read` (discharged from `p.bound` in `Policy.shares_bound`) | `Proof.bound` (`isBindable`, `givensNamedOnce`, `givensNamedOnce_iff`, `Proof.bound_iff`) | `bound`, `isBindable`, `givensNamedOnce` | `proof-names-a-given-twice` (content and fact read) |
| `p.bound = true` | `reads_relevant`, `Policy.shares_bound` | `Proof.bound` | `bound` | the RR-1 content and fact read vectors |
| `∀ f ∈ p.feeds, isJoined f.spec = true` | `Policy.shares_read` | `Proof.bound` (`Policy.shares_bound` discharges it) | `bound`, `isBindable` | `product-feed-proof`, `team-alerts-product` |

### The mutants

* Fact read (`factMutants`): cut a rule as it is written
  (`feeds-of-another-order`, `sprint-board-placed`); cut a rule without
  placing its givens (`sprint-board-placed`); one feed of each plain
  isomorphism class. "Keep a rule's product feeds" was caught by
  `team-alerts-product` until `Proof.bound` checked joinedness (below).
* Established feeds (`establishedMutants`): place neither side, the read
  only, the rule only (`placement-sprint-board`); the collapse mutants,
  re-anchored to the placed form. Two were dropped: comparing a writing with
  the share at every descendant (`readsAs` is gone), and collapsing the
  share as written (without placement and normal form it differs from
  production only in renaming before collapsing, which no vector tells
  apart; `collapsed_reads` needs the renaming).
* `check-feeds mutants`: the six rule-side mutants, anchored to `Rule.feeds`,
  and the placement family, each caught by a named vector; the established
  cases whose read is the rule's share (`dependent-product-only-when-cut-rule`,
  `placement-team-alerts`) catch the product mutants.

### `Proof.bound` checks that every feed is joined (decided)

Decided by the maintainer on review of jinaga-spec#181: the check stays.
`Specification.isBindable` also asks that every feed of the feed form be
joined (`s.feedForm.feeds.all isJoined`), and `Proof.Bound` gains the
conjunct. (`Rule.UserBound` gained it too until the review of 12b5046: a
user query is run, not cut, so it now asks `Specification.isRunnable`,
without it, and the content vector `user-query-with-a-product-feed` loads a
rule whose user query has a product feed.) No rule establishes a product
(`Rule.feeds`), so a read that would request one is not admitted
whichever rules a policy holds. With the check, it is refused with 400
before any rule is consulted, as a disconnected read is.

* Proved: `Policy.shares_bound` (`Proofs/DependentRule.lean`). A bound
  proof whose placed form, projections dropped and collapsed, reorders a
  cuttable rule's, is shared. `Policy.shares_read`'s hypotheses that every
  feed is joined and that the givens are named once are discharged by
  `Proof.bound` (below).
* Decisions: the fact read vector `team-alerts-product` goes from 403 to
  400, and the new content vector `product-feed-proof` (the shape of team
  alerts, over documents and authors) is 400. No established or stream
  decision changes. Probe C loses no read: every one of the 425 reads bound
  without the check has every feed joined.
* Mutants: the content mutant "RR-1: skip the check that every feed of the
  placed read is joined" is caught by `product-feed-proof`. The fact read
  mutant "keep a rule's product feeds" is dropped: with the check, no bound
  read requests a product feed, so keeping the rule's products changes no
  answer. The established mutants that keep products are still caught on
  the rule side (`check-feeds mutants`).

T14's account of example 2 above names the resolution's feed. The product
is the retraction's: the alert depends on the project through the
resolution, so the retraction's feed, cut at what it depends on, holds the
project and the alert without the assignment between them. The
resolution's own feed is joined.

### After T15a: the placed form is no longer checked

T15a (jinaga-spec#180) was merged into this branch. Its
`wellFormed_placeGivens_descendants` and `rooted_placeGivens_descendants`
discharge every hypothesis on the placed form that T15b had left to a run-time
check:

* **`Rule.isPlaceable` and the refusal `notPlaceable` are removed.**
  `Rule.check` already refuses a share not well formed or not rooted at
  every depth, and placed, such a share is both (`Rule.Cuttable.placed`), so
  `notPlaceable` could never fire after the first two checks. `Rule.cut`
  guards on the same two checks (`Rule.isCuttable`), so a rule the loader
  would refuse still has no feeds and `page_local` still asks nothing of
  the rules. `Rule.Placeable` and `Policy.placeable_of_isValid` become
  `Rule.Cuttable` and `Policy.cuttable_of_isValid`; `binds_local` takes
  `R.Cuttable` alone, its separate well-formedness hypothesis being part of
  it. The vectors lose the `placeable` field; the established vector
  `repeated-condition-reused-labels` gives `loads` (`Rule.check`) instead.
* **`isBindable` checks the written form once.** It checked the written form
  well formed and the placed form well formed, connected and rooted. Now:
  written `isWellFormedDeep` and `isRootedDeep`, placed `isConnectedEach`
  (after the review; `isConnectedDeep` at 12b5046), every feed joined, and
  (since the maintainer's decision, below) the givens named once. The placed well-formedness check was implied by
  the written one. The placed rootedness check is replaced by the written
  one, which implies it, and which is the check `Rule.check` and jinaga.js's
  parser make; the converse is checked, not proved (above). Connectedness
  stays on the placed form: placement makes `rand1.1` connected, so
  checking the written form instead would refuse a read the feeds serve.
  It is checked per descendant only (`isConnectedEach`): `isConnectedDeep`
  also asked that the placed form's feeds cut as written be joined, and
  refused 1', 3', the archived sprint board and `rand4.104` (above).
* **Hypotheses weakened to the written form**: `Specification.feedForm_tracks`,
  `Specification.placeGivens_erase`, `distributes_erase`,
  `Rule.shares_read_reorders` and `Policy.shares_read` take the written
  form's descendants well formed.
* **No vector decision changed** in that step. The regenerated vectors
  differed only in the removed `placeable` field and the descriptions that
  named it.

### `Proof.bound` refuses a read that names a given twice (decided)

Decided by the maintainer on review of jinaga-spec#181.
`Specification.isBindable` also asks `Specification.givensNamedOnce`
(`(s.given.map (·.name)).Nodup`, `givensNamedOnce_iff`), and `Proof.Bound`
gains the conjunct. Before, the rule side's theorems took it as a
hypothesis no handler checked, so a read naming a given twice was answered
outside them.

* Proved: `Policy.shares_bound` loses its hypothesis `hg`: `p.bound` gives
  it. `Rule.shares_read_reorders` and `Policy.shares_read` keep `hg`: they
  are stated of any read, without `p.bound`, and `Policy.shares_bound` is
  their caller that has it.
* Not added to `Rule.check` or to `Specification.isRunnable`. No theorem
  needs a rule's share or user query to name its givens once:
  `Rule.shares_read_reorders` derives the share's from the read's through
  `Reorders` (the two have one list of givens), `binds_local`,
  `admits_local` and `read_local` read only `Rule.Cuttable`, and a user
  query is run (`Proof.confirms`), which binds givens by position and asks
  nothing of their names. Refusing such rules would refuse more than any
  theorem needs.
* Decisions: no existing vector names a given twice in a read, a feed or a
  user query (the content and fact read vectors called `given-named-twice`
  and `givens-equated` name each given once: their subjects are a jinaga.js
  skeleton and two givens a match equates), so none changed. New negative
  vectors: the content vector `proof-names-a-given-twice` and the fact read
  vector `proof-names-a-given-twice`, both 400. Probe C is unchanged: 425
  bound, 424 admitted (its random reads name each given once).
* Mutants: the content mutant "RR-1: skip the check that the givens are
  named once" is caught by `proof-names-a-given-twice`. The other RR-1
  mutants keep the check, so each still skips one check only.

### Port

`ports/typescript/` follows line for line: `feedForm` and
`specificationFeeds` (`content-proof.ts`), `isBindable`, `isCuttable`, `cut`,
`ruleFeeds`, `established` and `checkRule` (`content-store.ts`). Every
runner passes every vector, and catches every mutant it runs. jinaga.js still
cuts as written; the feed vectors are unchanged, so `jinagaMisses` gains no
entry. No runner asks jinaga.js's distribution engine for the established
or fact read decisions, so the five decisions above are not compared with it.

## T16: the own-paths cut, a candidate for family 2

T15b loses team alerts (`placement-team-alerts`,
`dependent-product-only-when-cut-rule`; the fact read vector
`team-alerts-product` and the content vector `product-feed-proof` have the
same shape) because the dependent cut
puts into an excluding feed every match its host needs, including what the
host needs only through another of its conditions. The alert `m` needs the
project `p` through its resolution, so the retraction's excluding feed is
{p, t, m, c}, with nothing joining `p` to `t`: a product, refused. T16 asks
whether each excluding feed can be cut at what that condition's own paths
need instead, and proves what holds. Production is not switched.

### The candidate (`Feeds.lean`)

* `Cutting` replaces the `Bool` that `buildFeedsBy`, `levelFeeds`,
  `negFeeds` and `projectionFeeds` took: `.written`, `.dependent` and
  `.own`. `cutAt` gives the excluding feed: the feed so far, `Cut.feed`, or
  `Cut.ownFeed`. `writtenFeeds`, `buildFeeds` and `dependentFeeds` are
  unchanged (`buildFeedsBy .written`, `.dependent`).
* `Cut`'s field `base` becomes `host`, the unit, and `baseOf seed`: the
  context, the matches before the unit that `seed` needs, and the unit.
  `Cut.feedAt c seed` folds the states the feed holds (`Cut.held`) over
  `c.baseOf seed`. `Cut.feed c := c.feedAt c.host`, which is what it was.
* `Cut.seed m ns` is the unit `m` with only the path conditions of its
  level (`level [m]`: its matches, its positive conditions joined) and the
  negative conditions `ns`. `Cut.ownFeed c N := c.feedAt (Cut.seed c.host
  (N :: held))`: the context, the matches before the unit that the unit's
  paths, the condition `N` (at every depth) and the conditions whose states
  the feed holds need, and the unit.
* `ownFeeds := buildFeedsBy .own`. Not production: `Specification.feeds`
  still reads `dependentFeeds`.

Team alerts, own cut: [p, t, m, d], [t, m, c], [p, t, z, m]; the
retraction's feed drops `p` and is joined. The resolution's feed, which
holds `p`, is cut separately, so the resolution's filter on `m` still finds
the project: that is what cover (below) proves.

### Mutants, written before the statements (`check-feeds mutants`, `own paths`)

| Mutant | Caught by |
|---|---|
| The seed without the unit's paths | cover and the page, on several vectors |
| The seed without the conditions whose states the feed keeps | canonicity, `own-paths-kept-state` (new) |
| The seed holds the condition's level only, not the conditions inside it | canonicity, `own-paths-restored-condition` (new) |
| A restoration's inner levels cut from its level alone | cover, several vectors |

A fifth candidate, pruning the restored context to what each inner level
needs, is not a mutant: no statement but theorem 5 tells it apart, and the
random screen found no graph where it fails. It was dropped, not adopted.

### What is proved

* **Cover** (`ownFeeds_cover`, `Proofs/DependentCover.lean`): under
  `dependentFeeds_cover`'s hypotheses exactly (descendants well formed,
  distinct labels, rooted; fresh facts; settled; givens present; every fact
  delivered from outside the batch), a replica of the own feeds reads the
  same. No new hypothesis, so no new check. Both cuts are now corollaries
  of `cutFeeds_cover (hdep : dep ≠ .written)`, through `cutInv_cut`.
* The shared step is `LevelCtx.unitBy`, stated for an arbitrary seed `S`
  with the unit's name, declaring only what the unit declares, whose used
  in-scope labels scope the unit's level and, after it, the condition and
  the kept states. `LevelCtx.unit` discharges it for the dependent cut
  (seed `m`) and for the own cut (`Cut.seed`, `used_seed`,
  `declared_seed`). `unit_kept` states the held states once,
  `unit_feedAt` the feed at any seed, and `unit_feed` is it at the unit.
  `Cut.Shaped.feedAt` and `Cut.WalksIn.feedAt` likewise serve every cut.
* **No product in a tier** (`tierBy_own_linked`), **canonical**
  (`ownFeeds_canonical`, `s.Apart`), **labels once** (`ownFeeds_nodup`):
  corollaries of `tierBy_cut_linked`, `cutFeeds_canonical`,
  `cutFeeds_nodup`, generic over `dep ≠ .written` like cover, through
  `cut_partner` (each such feed keeps some of a feed cut as written).

### What fails: theorem 5

T12's theorem 5 (`dependentFeeds_written`: each feed is the written feed of
some writing that reorders the read) fails for the own cut, on
`documents-unless-linked` and `own-paths-team-alerts`. It fails by design:
a match the unit needs only through a sibling condition is written before
the unit in every writing, so the cut as written always puts it in the
condition's feed, and a feed without it is no writing's. Theorem 5 is what
tied the dependent cut to jinaga.js's written cut; for the own cut no such
tie exists, and jinaga.js would have to cut this way itself.

### Not attempted (screened)

T7 (`dependentFeeds_reorders`: related feeds and equal keys across
writings), T10 (deferral), T11 (the page) and the rule side
(`Rule.shares_read_reorders`, `Policy.shares_read`, `Policy.shares_bound`,
which rest on T7) were not re-proved for the own cut. `check-feeds` runs
the cover, page, defer, antitone, canonical, reorder and readKeys checks of
the own cut on every feed vector; all hold, and theorem 5 fails exactly on
the two vectors named. A random screen of 2 400 graphs over generated reads
found no failing graph. The proofs of T7, T10 and T11 read the dependent
cut's `Cut.feed` through `unit_feed`, which is `unit_feedAt` at the unit;
the own cut is `unit_feedAt` at another seed, so the work is to restate
their unit lemmas over a seed, as `LevelCtx.unitBy` does for cover.

### Admissions, and their cost

* Established vectors (`ownReadAdmitted`, a new field):
  `placement-team-alerts` and `dependent-product-only-when-cut-rule` go
  from refused to admitted; their joined rule feeds go from 2 to 3. No
  other vector changes.
* Feed vectors (`ownFeeds`, a new field): among the vectors before T16,
  the own feeds differ from the dependent feeds only on
  `documents-unless-linked`. New vectors: `own-paths-team-alerts`,
  `own-paths-kept-state`, `own-paths-restored-condition`.
* Probe C (every feed vector and 600 random reads, 472 kept): production
  binds 426 and admits 425, the own cut 427 and 426; the one gained is
  `own-paths-team-alerts`. None lost. Read feeds 1 239 both ways; joined
  rule feeds 1 155 against 1 156.
* Family probe (the family generator, 6 seeds of 60, 182 reads kept with
  at most 9 matches): production and the own cut both bind and admit 146;
  none gained, none lost. Read feeds 2 755 both ways; joined rule feeds
  2 624 against 2 625. Each read takes about 5 s to decide, so the
  2 400-read probe planned was cut to this.
* `team-alerts-product` and `product-feed-proof`: both specifications
  (`teamAlerts`, `commentsBesideCredits`) are bindable under the own cut
  and not under production; the own cut drops the product from each
  (`commentsBesideCredits`: the retractions' feed {d, a, c, y} becomes
  {a, c, y}). Their vectors are not regenerated with an own-cut field.
* Products can also appear. Over 1 173 generated reads of the family
  generator, renamed apart, no read has a product among its dependent
  feeds and none among its own; 5 have own feeds with a product where the
  dependent feeds are joined. Each has a condition that names a given and
  not its host: `u2` joined to the given `p2`, with a negative condition
  naming the given `p1`. The dependent cut keeps `u1`, which joins `p1` and
  `p2`; the own cut keeps only `u2` and the condition. Such a condition is
  outside the tiers (no tier accepts it, so `tierBy_own_linked` does not
  apply). The products are on the read renamed, unplaced; on the placed
  feed form, which production cuts, the own feeds of these 5 reads are
  joined wherever the dependent ones are. Bound under production and the
  own cut: 2 (seed 2 #77, seed 4 #224); bound under the own cut only: 1
  (seed 4 #326, a gain); bound under neither: 2 (seed 5 #14, seed 6 #171).
  No read is lost. This measures binding, not admission. Over the
  random feed-spec screen (6 seeds), reads with a product feed: 219
  dependent, 226 own.
* Cost: the number of feeds never changes (an excluding feed is cut
  elsewhere, not added or removed); `read-restorable-twelve` has 8 191
  both ways.

### Port

`ports/typescript/feed-builder.ts` follows: `cutSeed`, `cutOwnFeed`,
`Cutting`, `cutAt`, `ownFeedsOf`. `run-feed-vectors.ts` checks the own
feeds against each vector (59 of 59, covered, sending no more), and
`run-established-vectors.ts` checks `ownReadAdmitted` (47 of 47) and
catches its new mutant. jinaga.js cuts as written; its results are
unchanged.

### T18c: the check's witness contexts hold the grants

`rand5.17` (T18b, above) was bound and failed `withholdPChecks`. The check
was too narrow; P holds.

**Why the feed was not backed.** The restoring feed filters the
restoration's match by its own negative condition (`e92`). `backedBy`
backs a filter by a context `p` that the feed holds, with a witness context
of what the read permits that extends `p` by the filter's level. Here `p` is
the context that permits the restoration: the host, its grant `u1`, the
witness level and the restoration, guarded by `e92`. `p` must itself be
witness-closed: its guard `e92` needs a context with the same matches and no
guard. The check drew such contexts from the read's plain contexts
(`Specification.contexts`, T18), which bind a host with what it needs but not
its grants. Below a grant there was none, `closedPart` dropped `p`, and the
filter went unbacked. Without `u1` the read's own plain context serves, which
is why both cuts passed without it. Neither the positive condition nor `e89`'s
path matters: any negative condition on a restoring match below a host with a
grant failed the same way (probe: three variants without the positive
condition, all bound, all failing before).

**P holds there.** A witness that blocks a delivery of the restoring feed is
bound, with the grant, by the witness context of the restoration's negative
condition (prefix: the host and its grant; witness level: `e89`, `e90`, `e91`,
`e92`), so it is witnessed and kept, and every fact the feed delivers is
permitted by the context that permits the restoration. P held on all 728
graphs enumerated for the minimized read (every predecessor-closed subset of
a 14-fact graph with two documents, two freezes, exemptions and revocations of
both kinds), and on 1,000 random graphs of each of six variants, `rand5.17`
included.

**The change.** `grantContextsIn` takes a `plain` flag, as `contextsIn` does:
with it, each host's contexts include its plain ones, `contextsIn`'s plain
contexts with what the host permits added to the prefix
(`Specification.permittedContextsBy true`). `permittedContexts`, and so
`permitted`, `witnessed` and P, are the flag off, unchanged. The check's
candidate witness contexts (`permittedCtxs`) are now the plain contexts of
what the read permits, and nothing else: the read's own plain contexts and the
prefix-alone contexts are dropped. Neither is contained in the new candidates
(a prefix-alone context keeps the witness level's guards), but dropping them
changes no check result on any of the four corpora: measured, not structural.
`withholdsP_of_checks` is unchanged and needed no new hypothesis: its proof
generalizes `closedPart` away and uses only the check's own conjuncts on the
contexts it keeps (`contextOK`, `witnessClosed`, `backedBy`), so it holds
whatever candidates are offered. Ported in
`grant.ts`.

**Vector.** `grant-revoked-exemption`: a member's documents, unless the
project is frozen and the document's exemption is revoked; `rand5.17`
minimized, with domain names. Production passes the check, and sends
`[2, 3, 4, 5, 6, 7, 8]`, all of it permitted. The dependent cut still fails
the check there (it does not hold the grant). The port without the change
fails the vector (`cut G fails withholdPChecks`). No existing vector changed.

**Mutant** (`check-feeds mutants`). The over-broad extension that backs every
restoring feed without a context (a feed binding a match of a restoration
level needs only `feedOK`) passes the exemption's restoring feed filtered also by
a comment on the document, which the read does not read. `withholdsPOn` refuses that feed
on the vector's graph: the comment is neither permitted nor witnessed, and
purging it changes what the feed delivers.

**Measured** (`withholdPChecks` on the feeds of every bound read):

| Corpus | Reads | Bound | Bound reads failing the check |
|---|---|---|---|
| feed cases | 75 | 71 | 0 |
| established | 30 | 25 | 0 |
| probe C | 419 | 370 | 0 (was 1, `rand5.17`) |
| random grant reads | 664 | 383 | 0 |

The cost table is unchanged: no refusal reads the check. The only movement
is the new feed case, which is bound, so probe C's row reads 494 reads,
dependent admits 447, C admits 440; every refusal column and list is as at
T18b, and the family row is identical.

**Not attempted: the check proved of cut G.** That cut G passes
`withholdPChecks` on every bound read would make P a theorem of production,
not a screen. It would take: hygiene of every context and feed from
`WellFormed` and `DistinctLabels` of the renamed placed form; that
`closedPart` reaches its fixpoint within its round count and keeps every
plain context (each guard's witness context is its own plain context with
one guard fewer, so an induction on guards); and the main part, that each
feed of `buildFeedsBy (.grant k)` is backed: a correspondence between the
walk's feeds (each a host's states with its grants written before it, plus
a level, filtered or restored, in children and restorations) and
`grantContextsIn`'s contexts, using `isGrantsBefore` to equate the grants
the cut holds with those P permits, and `isGrantsOutside` for those inside
conditions. The last part is the size of the cover proof for cut G or larger,
not a short stage.

### What remains open

* T7, T10, T11 and the rule side for the own cut (above). T17 has since
  proved each: the page (T11), deferral in the forms that hold (T10), the
  order statement (T7) and the rule side. It also found what the own cut
  loses: it sends the facts of a match for an excluded match it needs only
  through a negative condition (`own-defer-hosted-deleted-folder`).
* Whether to switch: decided, no (T17, "Lost"). Withholding the details of
  an excluded entity is a requirement, which the own cut breaks. Before
  that decision the trade was team alerts against theorem 5, the bridge to
  jinaga.js's cut.
* Conditions that name a given and not their host (above) can make an own
  feed a product where the dependent one is joined, on the unplaced form.
  On the placed feed form none of the 5 found does; that placement always
  joins them is not proved.

## T17: the own-paths cut's guarantees

T16 proved cover for the own-paths cut and screened the rest. T17 proves
what production would need to switch to it, in the order the switch needs
them: the page, which `page_local` (`Proofs/Noninterference.lean`) reads
through `dependentFeeds_local`; deferral; the order statement; and the rule
side. Production is not switched: `Specification.feeds` and `Rule.cut` still
cut by `dependentFeeds`.

### The page (`Proofs/DependentPage.lean`)

* `cutFeeds_local (hdep : dep ≠ .written)`: under `dependentFeeds_local`'s
  hypotheses exactly (descendants `WellFormed` and `RootedMatches`, `Fresh g
  B`, `Settled B env`, every fact the feeds of the renamed read deliver on
  `g ++ B` outside `B`), each feed of `buildFeedsBy dep (withDistinctLabels
  s)` has on `g` the solutions it has on `g ++ B`.
  `cutFeeds_local_distinct` is the same for a read whose descendants each
  declare a label once. `dependentFeeds_local`,
  `dependentFeeds_local_distinct` and `ownFeeds_local` are one-line
  corollaries, so `page_local` is unchanged and needs nothing more to read
  the own cut. No new hypothesis, so no new check.
* The argument is T11's, over a seed. An excluding feed is its cut's feed at
  a seed (`cutAt_seedOf`, `Cutting.seedOf`): the unit for the dependent cut,
  `Cut.seed` for the own cut. The walk of a unit is backed after what a
  seed `S` keeps (`unit_backs`), provided `S` needs what the seed of each
  excluding feed it holds needs. For the blocks a level hands on, `S` is
  the unit, and a seed needs only what its unit needs, of the matches
  before it (`seedOf_needs`, through `used_level`: flattening uses no label
  the level did not). For an excluding feed, `S` is its own seed, and the
  seed of each state it holds has fewer conditions (`seedOf_needs_mono`):
  the states a held state holds are held too (closure (a),
  `trips_closed`). `needed_mono` and `keep_mono` carry "needs no more" to
  what each cut keeps.
* `LevelCtx.unit`, which T16 proved by cases on the cut, is now one proof
  through `cutAt_seedOf`, `used_seedOf` and `declared_seedOf`.

### Deferral (`Proofs/DependentDefer.lean`)

* **False: the dependency form.** `dependentFeeds_defer` says that a
  dependent feed binding a label of a top-level match `x` that needs `m`
  passes `m`'s negative conditions at each tuple. Of the own cut this fails,
  on `own-defer-through-a-sibling-condition` (new feed vector, five facts): a
  document `d` needs the folder `a` only through its link condition, and
  the folder's freeze names only the group, so the read is not hosted. The
  removal's excluding feed, cut at its own paths, is {d, x}: it binds `d`
  and no folder, and with the group frozen its tuple fails the freeze. The
  dependent cut's is {a !z, d, x}. The own feed sends the document and its
  removal while every folder is excluded; the dependent cut withholds them
  (below, "Lost"). The vector's check (`dependencyHolds`) asserts that the
  form holds of `dependentFeeds` and fails of `ownFeeds`, and that the form
  below holds.
* **Proved: deferral of what a feed binds.** `ownFeeds_defer`, under
  `dependentFeeds_defer`'s hypotheses (descendants well formed and declaring
  each label once): a feed that binds a label of `m` and of a later
  top-level match passes `m`'s negative conditions at each tuple. Both cuts
  read it from one theorem, `cutFeeds_keeps (dep ≠ .written)`, whose
  premise is "binds a label of `m`, or, for the dependent cut, `x` needs
  `m`". `dependentFeeds_keeps` and so `dependentFeeds_defer` are its
  corollaries. The proof is T10's, with an excluding feed's blocks those
  its seed needs (`excluding_prefix`, `cut_feedAt`). The dependent cut's
  extra premise is still discharged by `needs_closed`: the seed is the unit.
* **Proved: the positional form of a hosted read.** `cutFeeds_defer_hosted`
  (hosted descendants, the environment binding only the givens) needs only
  the generic premise, so it holds of both cuts. `dependentFeeds_defer_hosted`
  and `ownFeeds_defer_hosted` are corollaries, and `ownFeeds_defer_tier` and
  `ownFeeds_defer_hosted_renamed` follow as their dependent namesakes do,
  and `ownFeeds_defer_renamed` as `dependentFeeds_defer_renamed` does: the
  read the port cuts.
* **Lost: withholding a match that needs an excluded one only through a
  negative condition.** On `own-defer-hosted-deleted-folder` (new feed
  vector, from the review) the folder's condition is a deletion naming the
  folder, so the read is hosted (`isHostedDeep`). The only folder is
  deleted and the read has no result. The dependent cut delivers the
  folder and its deletion, [1, 2]; the own cut delivers [1, 2, 3, 4], the
  document of the deleted folder and its removal, through {d, x}. Every
  form of deferral proved, and even the dependency form, holds of the own
  feeds there, vacuously: no tuple of {d, x} binds `a`, so the deletion is
  never evaluated against it. So when `x` needs `m` only through a negative
  condition, the own cut sends the facts of `x` for an excluded `m`, on
  hosted and non-hosted reads alike, and the dependent cut withholds them.
  It is the same mechanism that joins team alerts: the own cut leaves out of
  a condition's excluding feed what the host needs only through another
  condition. `check-feeds mutants` asserts the vector's deliveries and the
  vacuous deferral.
* **Decided: withholding is a requirement** (the maintainer, on review of
  this tier). A feed must not deliver the facts a read reaches only through
  an entity it excludes, for three reasons:
  1. *It controls information distribution.* A negative condition is how a
     specification or a distribution rule revokes or narrows access. A feed
     must not deliver facts that the specification reaches only through an
     entity it excludes, and a rule's feeds must not either.
  2. *It makes purges invisible.* Under jinaga-spec#20's design a read
     complies when each purge-root label carries the purge condition as a
     negative condition: the guard excludes the root before anything below
     it is reached. A feed that drops the guard delivers the root's
     descendants, so what it delivers depends on whether the purge ran, and
     it can resend purged facts to a peer that already purged them.
  3. *It limits the load on clients and other replicas*, which forward what
     they hold.
  So the own-paths cut stays a candidate and is not fit to switch as it
  stands; team alerts need another way to be joined. Its generic proofs
  (`cutFeeds_local`, `cutFeeds_keeps`, `cutFeeds_defer_hosted`,
  `cutFeeds_reorders`, `Rule.sharesBy_read_reorders`) remain: the dependent
  cut's theorems are their corollaries. Every deferral statement proved
  holds of the own feeds on both vectors, so none of them states the
  requirement; T18 states it as a theorem.

### The order statement (`Proofs/DependentFeeds.lean`)

* `cutFeeds_reorders (hdep : dep ≠ .written)`: under
  `dependentFeeds_reorders`' hypotheses (`s.Apart`, `t.Apart`,
  `s.Reorders t`), each feed of `buildFeedsBy dep s` has a partner in
  `buildFeedsBy dep t` of the same givens, related by `LevelRel id`.
  `cutReadKeys_reorders` gives the same read keys, as sets.
  `dependentFeeds_reorders`, `dependentReadKeys_reorders`,
  `ownFeeds_reorders` and `ownReadKeys_reorders` are one-line corollaries.
  No new hypothesis, so no new check.
* The argument is T7's, with the unit replaced by its seed. T7 showed that
  a unit and its writing keep the blocks of the same units, because they
  need the same matches before them (`needed_corr_imp`). The own cut keeps
  the blocks its seed needs, and the seed is not in the level. So the seed
  stands in for its unit: replacing a unit by its seed keeps every match
  naming only matches before it (`noForward_seedOf`, since a seed needs only
  what its unit needs of matches it does not declare, `seedOf_needs`), and
  the seeds of a unit and of its writing, at conditions written again, are
  written again (`rm_seedOf`). `needed_seedOf_corr` follows from
  `needed_corr_imp` on the level with the seed in place of its unit, which
  now asks only that each match of one level have a partner in the other,
  not a correspondence of the two. `exclusions_corr`, `levelFeeds_corr` and
  `projectionFeeds_corr` take the cut as a parameter and moved to
  `Proofs/DependentFeeds.lean`, after the seeds.

### The rule side (`Proofs/DependentRule.lean`)

* `Rule.feedsBy dep R`: the joined feeds of the share's feed form cut by
  `dep`, none when the share cannot be cut. `Rule.feeds` is
  `Rule.feedsBy .dependent` by definition (`Rule.feedsBy_dependent`), and
  the established vectors' `ownReadAdmitted` now reads `Rule.feedsBy .own`
  (`ownEstablished`, `ContentMutants.lean`), so the vectors, the screen and
  the theorem name one rule.
* `Rule.sharesBy_read_reorders (hdep : dep ≠ .written)`: under
  `Rule.shares_read_reorders`' hypotheses exactly (a cuttable rule whose
  placed, erased, collapsed share reorders the read's so formed; the read's
  descendants well formed, its givens named once), every joined feed of
  the read cut by `dep` is shared by the rule's feeds so cut. Its steps are
  generic too: `Rule.sharesBy_read` (one form, no reordering),
  `Specification.feedsBy_reorders` (from `cutFeeds_reorders`) and
  `Specification.feedsBy_canonical`. `Rule.shares_read`,
  `Specification.feeds_reorders`, `Specification.feeds_canonical` and
  `Rule.shares_read_reorders` are now one-line corollaries, their statements
  unchanged; `Rule.ownShares_read` and `Rule.ownShares_read_reorders` are
  the own cut's. No new hypothesis, so no new check.
* Not proved for either cut: a rule whose share is the read with its
  unknowns renamed, and the policy statements (`Policy.shares_read`,
  `Policy.shares_bound`), which read the proof's feeds through
  `Specification.feeds`, the dependent cut's. `check-feeds mutants` now
  checks the own cut's rule side on the same rules as the dependent one's,
  renamed ones included (`ruleSideCatches` with the read cut by `ownFeeds`):
  it holds on every feed case.

### The screen

`check-feeds mutants` screened `ownFeeds` against every statement of
`depCaseFails` but theorem 5. It now screens only those not proved of it
(`ownUnproved`): cover, canonicity and antitone were already proved for
every cut but the written one (T16, and `buildFeedsBy_feedShape` with
`feed_antitone`), and the page, deferral and the read keys of an order
apart are now (a tuple that binds an excluded entity, as `violationsOn`
counts it, binds a label of it, so `ownFeeds_defer` covers the screen's
`defer`, which therefore does not see the loss above; `ownReadKeys_reorders` covers `readKeys`, whose check is the
theorem's hypotheses). The feed keys of the other order, each read renamed
(`reorder`), stay screened: renaming is not in the order statement, for
either cut (T7). So does theorem 5, which fails exactly on `ownUnwritten`. The mutant families still use every
statement, so each own-paths mutant is caught as before (4 of 4).
`check-feeds mutants` took 59.1 s, against 58.4 s before, on the same
machine: the page checks of `ownFeeds` were a small part of it.

### The hypotheses and their checks

No new hypothesis: `cutFeeds_local` and `ownFeeds_local` take
`dependentFeeds_local`'s (`isWellFormedDeep`, `isRootedDeep`), the order
statements T7's (`isApart`), the rule side T15's (`Rule.isCuttable`,
`isReorderOf`, `isWellFormedDeep`, distinct givens), and the deferral theorems take those of their
dependent namesakes (`isWellFormedDeep`, `isDistinctLabelsDeep`, and for
the positional form `isHostedDeep` or `isTierBy`), each with its check, port
and negative vector as for `feeds_local` and T10. `Fresh`, `Settled` and the
delivered-outside hypothesis describe the replica, not the input.


## T18: withholding the details of an excluded entity

The maintainer's decision on T17 made withholding a requirement: a feed must
not deliver the facts a read reaches only through an entity it excludes, and
neither must a rule's feeds. This tier states it as a property of a cut's
feeds and proves it from a check the feeds pass.

### The user's decision: convergence first

Production keeps its cut, the dependent cut of the placed form, with fix A.
The gaps are fixed in this order, a higher priority winning over a lower one
(`docs/status.md`):

1. **Convergence.** A client receives enough tuples to produce convergent
   results.
2. **Distribution.** Distribution rules are enforced, so a client never
   receives details of entities it is not permitted to receive.
3. **Purge.** Purged facts are not in feeds (T19, its own branch).
4. **Minimal sharing.** Share only what 1 to 3 need.

**Monotone cover** (`Proofs/Monotone.lean`) states convergence: a replica
that holds the givens, what a cut's feeds delivered on any graph `G0` (an earlier state, say),
and what they deliver on the replicator's graph now, reads what the
replicator reads (`MonotoneCover`). Production has it
(`Specification.feeds_monotone`), and so does every cut at what each
condition depends on or at what its own paths need (`cutFeeds_monotone`).
Each follows from cover for every replica that holds the delivered facts
(`MonotoneCover.of_cover`): the project's cover theorems were already stated
for any such replica (`feeds_cover`, `cutFeeds_cover`,
`Specification.feedForm_cover`), so a fact delivered earlier is one more
fact the replica holds. Conversely, for feeds that deliver nothing on the
empty graph, monotone cover with `G0 = []` is cover (`MonotoneCover.cover`):
the two are one requirement, and `MonotoneCover` is kept as its statement.
`reads_relevant` now reads production's cover from
`Specification.feedForm_cover`.

The requirement rules out a cut whose excluding feeds guard each other. Cut
B' (an excluding feed holds every partner with its states) and cut W (the
partners written before the unit, with their states) were screened as fixes
for the partner leaks below, and both fail it: on
`withhold-closed-group-item`, a replica that held the group and the item
before the closure and the removal is sent neither, because the closure's
feed is guarded by the item not being removed and the removal's by the group
not being closed, and it reads the item forever. B' fails on 11 vectors, W on
2 (`needed-sibling-in-a-unit`, `dependent-page-enclosing`: matches in one
positive condition guard each other). `check-feeds mutants` checked cover on
the replica of the delivered facts alone, and with every fact, so it passed
them; it now checks `monotoneHolds`, every down-closed earlier state, in
place of those two replicas (its empty state is the first; with every fact
the replica is the whole graph, which proves nothing). Cut B' is the
dependent mutant "keep every partner, with its states", and `check-feeds
mutants` asserts that `monotone` catches it on `withhold-closed-group-item`
while production passes.

### The statement (`JinagaSpec/Withhold.lean`)

* **Rows.** A level reaches a fact through a *row*: all of its matches, each
  with its positive conditions joined and its path conditions kept
  (`level`), guarded by every negative condition of the level
  (`levelContexts`). A match is so guarded by the conditions of the matches
  it forms a product with, not only of those it needs, as the read's own
  rows are, and as a child specification is guarded by its enclosing level.
* **Witness contexts.** A witness context binds a match `x` with the matches
  of its level before it that `x` needs (`needed`), then the level of one of
  `x`'s negative conditions (its witnesses), and below that, optionally, a
  row or a witness context of the level of one of that condition's own (its
  cancellers), and so on (`contextsIn`). Its guards are the negative
  conditions of the matches `x` needs, at each level it passes through, not
  `x`'s own: the excluded entity and its witness are reached.
* **Plain contexts.** A unit with the matches it needs, guarded by their
  conditions, reaches nothing (`Specification.reports` leaves it out). It is
  where a guard's witnesses are evaluated: the prefix of a witness context
  (`WitnessClosed`).
* **Excluded.** A binding is excluded where a guard does not `Passes`: the
  guard has witnesses, and none of them has a fact of one of the guard's own
  negative conditions. That is one level deep: a witness whose canceller is
  itself cancelled still counts as cancelled (`withhold-deleted-again`,
  below).
* **Reached.** `Specification.reached` is every given, every fact a row or a
  witness context binds where each guard passes, and the ancestors of each:
  what `/load` serves of them. The facts a read reaches only through an
  excluded entity, its *details*, are the rest. `Graph.ancestorsOf`
  removes repeats each round, so it is portable as it stands.
* **Withholding.** `Withholds s Fs` is `WithholdsOf s.withholdForm Fs`: for
  every graph, environment and part of the graph that keeps what the placed
  form of `s` reaches (`Specification.feedForm`, renamed apart: the form
  production cuts), each feed of `Fs` delivers from the part what it
  delivers from the graph. So no feed delivers a detail, nor a fact whose
  delivery depends on one. Stated on the placed form, it does not depend on
  the match a condition is written on. The statement fixes the reached set
  from the read, not from the cut, so it compares cuts.

It is not vacuous: the own cut fails it on `own-defer-hosted-deleted-folder`,
the written cut on `withhold-product-revoked-membership` and
`nested-level-reordered`, and every cut applied to the read as written on
`withhold-condition-on-the-later-match` and `dependent-positional-deferral`
(`check-feeds mutants`, and the vectors' `withholds`).

### Its edges

Each is settled by a vector or a `check-feeds mutants` assertion.

1. **A given excluded by its condition** (T3's gates). Through the gate
   (`ConditionedSpecification.gated`), every match that names the given names
   the gate, which carries the given's condition, so the condition guards
   every context below the given, and a closed group's items are not
   reached (`given-condition`). The reduction (`reduceGivenConditions`) and
   placement (`liftGivens`) name their gate in the later matches too, where
   they named the given (fix A, below), so the gate's condition guards every
   match that names the given, and every witness context of such a match.
   The dependent and written feeds of every gate case with a graph pass the
   check, through the gate. Before fix A the reduction's matches still
   joined the given: the gate's condition guarded the rows, but not an
   item's own condition's witness context, so the statement reached the
   item and production sent it (`withhold-closed-group-item`).
2. **A match beside an excluded one.** A row guards a match by the
   conditions of every match of its level: a project's document beside a
   revoked membership is reached through no row
   (`withhold-product-revoked-membership`: reached `[0, 1, 2, 3, 4]`, not
   the document 5). The dependent cut withholds it: the revocation's
   excluding feed holds the project and the membership, what the condition
   depends on. The written cut, whose excluding feed holds the matches
   before the membership, sends it, and so does jinaga.js's cut
   (`docs/findings.md`). A positive existential condition joins its level
   too: a project with no membership is excluded as surely
   (`withhold-project-without-membership`). This holds only while the
   partner has no negative condition of its own: a document with a deletion
   condition has a witness context, the project and the document, that no
   guard of the row covers, so the statement reaches the document and
   production sends it, revoked or absent membership alike
   (`withhold-product-deleted-document`, a known production leak, below).
3. **Child specifications.** A child's results are read per row of the
   enclosing specification, so a child's contexts carry the enclosing level
   whole, guarded by each of its negative conditions (`childContexts`). A
   child that names no parent match still reaches nothing through an
   excluded parent row (`withhold-child-names-no-parent-match`).
4. **The excluded root and its trigger are reached.** A match's own
   conditions are not among its own witness context's guards. For
   distribution, the read itself reads the root and looks for a witness,
   so an authorized reader may see both; for load, an excluding feed must
   carry the root and the witness to exclude anything. For purges, #20's
   purge removes the root's descendants but its triggers and their
   ancestors, and the statement does not follow it all the way: the
   witness of another condition of the root is reached through its own
   witness context, which the purge condition does not guard, so a purge
   can remove a fact the statement reaches (`withhold-purge-sibling-condition`,
   an open requirement gap, below). Both T17 vectors assert the rest:
   `[0, 1, 2]` reached, the details `[3, 4]` not, of the deleted folder.
5. **The writing.** A condition that names only an earlier match than the
   one it is written on excludes that match, wherever it is written: of the
   placed form, the folder's deletion is placed on the folder, so the read
   reaches the folder and its deletion and not the document, in both
   writings (`withhold-condition-on-the-later-match`, `moved`). Of the form
   as written, `Specification.reached` reaches the document through its own
   condition's witness context; so every cut applied to the read as written
   sends it, and none applied to the placed form does.

### Open requirement gaps (decided)

Production fails both. Neither changes the statement or the cuts at T18.

* **Deleted, restored, deleted again** (`withhold-deleted-again`): a known
  gap. The second deletion has no restore, so the read excludes the
  document, but `Passes` holds because the first deletion has a restore, so
  the read's contexts reach the comment and every cut sends it (written,
  dependent and own: `[1, 2, 3, 4, 5]`). Feed filters that nest a negative
  inside a negative will be a later stage of their own. Purges are
  unaffected, because #20 forbids existential conditions in purge
  conditions.
* **A purge condition beside another condition of the root**
  (`withhold-purge-sibling-condition`): an order cancelled and held. A purge
  on the cancellation removes the hold. The statement reaches the hold, so
  it allows the dependent cut to send it (`[1, 2, 3]`); the written cut,
  whose excluding feed holds the order filtered by its cancellation, does
  not (`[1, 2]`). The maintainer decided that a root's purge condition
  guards the root's other conditions: a hold is sent only for an order that
  is not cancelled, and the trigger itself is always sent. T19 brings #20's
  purge definitions in to state it.

### Known production leaks (the user approved three fixes)

Production (the dependent cut of the placed form) sent, on ordinary
reads, facts that a revoked or excluded row should withhold, and the
statement approved each: a witness context is guarded only by the
conditions of the matches its match needs, not by those of the matches it
forms a product with, nor by a condition inside a positive condition. So a
partner's or an item's own negative condition opens a path around the row's
guard. Each vector still open is marked (`withholdLeak`), and `check-feeds
mutants` asserts what production sends; none is read as passing. The user
approved three fixes: (A) placement names the gate in the later matches,
(B) a new production cut, (C) the statement guards a witness context by the
whole level.

**Fix A, done.** `liftGivens` and `reduceGivenConditions` name the gate in
the matches where they named its given (`gateLabel`, `substLabel`), as
`gateGivenConditions` already did. A match that names the given then joins
the gate, so the gate's conditions guard it and every witness context below
it. `placeGivens_reads`, `placeGivens_readsOf`, `liftGivens_tracks`, and the
preservation of well-formedness, rootedness, distinct labels (now under
`WellFormed`, which says no match declares a given's name), `Apart` and
`Hosted` are re-proved: after the gates, a gate is bound to its given's
fact (`gates_bound`, the argument of `gate_binds_given`), so renaming the
given to its gate changes no solution (`evalMatches_gates_relabel`, from
`evalMatches_subst`). Production now withholds on `withhold-frozen-group`
(sends `[0, 2]`) and `withhold-closed-group-item` (`[0, 1]`), which left the
leak list. The placed form reaches less where a condition on the given
excludes it: `reached` shrinks on those two and on
`own-defer-through-a-sibling-condition` (`[0, 2]`, was `[0, 1, 2, 3, 4]`),
whose cuts as written now each send the folder. The chain vector
`given-condition` loses its `joinsBefore` error on `a` (still refused, by
the condition naming `g`). Fix A changes production placement: eight
established vectors (`placement-catalog`, `placement-catalog-product-first`,
`placement-label-taken`, `placement-quarter-freeze`, `placement-sprint-board`,
`placement-sprint-board-archived`, `placement-sprint-board-plan-last`,
`dependent-unestablished-writing-rule`) change their placed form and feeds,
the later matches naming the gate (`l->customer = given`); four fact-read
vectors change a step's placed text (`ban-and-unban`, `sprint-board-placed`,
`sprint-board-archived-placed`, `sprint-board-plan-last-placed`); inverse and
distinct-labels vectors change only in the text of the placed or reduced
form. No admission or decision changes.

| Vector | Read | Excluded by | Production sends | Feed |
|---|---|---|---|---|
| `withhold-product-deleted-document` | edge 2 plus `!E Deleted(d)` on the document; `moved` writes the membership first | the revoked (or absent) membership | `[2, 3, 4, 5, 6]`: the project, document 5 and its deletion 6 among them | `{p, d, y}` sends `[2, 5, 6]` |
| `withhold-frozen-group` (fixed by A: `[0, 2]`) | `a [g, !E Frozen(g)]`, `d [g, !E Removed(d)]` | the freeze, lifted onto a gate | `[0, 2, 3, 4]` | `{d, x}` sent `[3, 4]` |
| `withhold-closed-group-item` (fixed by A: `[0, 1]`) | `given g [!E Closed(g)]`, `i [group = g, !E Removed(i)]`, reduced as before T18 | the closure on the gate | `[0, 1, 2, 3]` | `{i, x}` sent `[2, 3]` |
| `withhold-revoked-grant-on-the-match` | `d [p, E Access(d, u) [!E Revoked], !E Deleted(d)]` | the revoked grant | `[2, 3, 5]` | `{d, a, x}` |

Applied to the read as written, the written cut sends only `[2, 5, 6]`,
`[1, 2]`, `[0, 1]` and `[2, 3, 5]`; the dependent and own cuts send what
production does, and on `withhold-frozen-group` the folder too, which the
placed form does not reach. jinaga.js also sends the revocation on
`withhold-revoked-grant-on-the-match`, which is reached. Guarding witness
contexts by product partners, or by the conditions inside a positive
condition, would make the statement reject the dependent cut on these; the
user decides whether the requirement asks it, and nothing in the cut, the
placement or the statement's guards changes until then.

### The theorems (`Proofs/Withhold.lean`, `Proofs/WithholdContexts.lean`)

* `withholds_of_backed`: if each context of `t` is hygienic (`CtxOK`: path
  conditions only, scoped, each label once and no given, its guards scoped
  in it), each row and witness context is a context (`reports_sub`), each
  guard of a context has a witness (`WitnessClosed`: a smaller context, by
  fewer matches or as many and fewer guards, then the guard's level, a
  witness context), and each feed's labels are backed by rows or witness
  contexts, and its filters by contexts, whose guards the feed passes at
  every tuple (`Backed`), with the feed scoped, binding each label once and
  no given, in the feed shape, then `WithholdsOf t Fs`. The core is
  `feed_part`: a backed feed has the same tuples on the part as on the
  graph. One direction lifts each tuple to the part: every fact it binds is
  in a row or witness context whose guards pass, so it is reached, and
  every walk stays among the ancestors of reached facts (`eval_part`,
  `walk_filter_eq`). The other shows a filter unwitnessed on the part is
  unwitnessed on the graph: a witness on the graph lies in a witness
  context, whose guards pass on the graph by well-founded induction on the
  context's matches, then its guards (`guards_part`), so the part keeps it
  (`witness_part`).
* `withholds_of_checks`: `withholdChecks t Fs = true → WithholdsOf t Fs`.
  The check decides each hypothesis above, with `Guards` replaced by the
  syntactic `guardedBy` (`guards_of_guardedBy`, the shape of
  `passes_of_block`). It compares labels, so it decides `Withholds s` of
  feeds cut from `s.withholdForm`: `Specification.feeds_withholds` for a
  read's production feeds, `Rule.feedsBy_withholds` for a rule's, cut by
  any cut, which are some of its share's placed form's feeds
  (`WithholdsOf.sub`).
* `contexts_witnessClosed`: the contexts of a read with distinct labels at
  every depth are closed under witnesses, a row's guard witnessed by the
  plain context of the match it is written on, which has some of the row's
  matches and fewer guards (`unit_witness`).

So for any read, `withholdChecks` on its production feeds is a proof, for
every graph, that they withhold. What is not proved is that the dependent
cut's feeds always pass it; that induction was stopped when the review
showed the statement weaker than the requirement, and is not resumed.

### Measurements

* **Vectors.** Each feed vector gives `reached` (of the placed form),
  `withholds` and `withholdSends` for the three cuts applied to the read as
  written and for the dependent cut of the placed form (`feedFormFeeds`),
  and `withholdChecks` for the three cuts of the placed form, and whether the
case is a known production leak (`withholdLeak`). On all 75:
  the dependent cut of the placed form withholds and passes the check, the
  two known leaks still open included, which the statement approves. As
  written (after fix A), the dependent cut fails on
  `withhold-condition-on-the-later-match`, `dependent-positional-deferral`,
  `withhold-frozen-group`, `own-defer-through-a-sibling-condition` and
  `withhold-closed-group-item`; the written cut on the first four,
  `withhold-product-revoked-membership` and `nested-level-reordered`; the
  own cut on the dependent cut's five and `own-defer-hosted-deleted-folder`.
* **Random screen** (`check-feeds withhold S N`, not in `verify.sh`):
  30 seeds of 500 random reads, half with child specifications, each on
  four acyclic graphs (`genFeedGraph` and `genAcyclicGraph`, alternately;
  earlier counts used the cyclic `genGraph` for half of them), every other
  with a label besides the givens bound: 15,000 reads and 60,000 graphs
  (9 min 11 s). The dependent cut of the placed form passes the check on
  every read and withholds on every graph. Of the placed form, the written
  cut fails the check on 1,526 reads and sends a detail on 30 graphs (a
  match beside an excluded one), the own cut 234 and 40. Applied to the
  read as written, every cut sends a detail on about 3% of the graphs (own
  1,896, written 1,714, dependent 1,844): a
  random read writes conditions on later matches than they name, which
  production's placement moves.
* **The port on random and hand reads** (`deliver.mts`, `DELIVER=1 WITHHOLD=1`,
  each cut applied to the read as written, against the placed form's reached
  set): on 7,173 graphs (4,455 of 150 random reads, 1,926 of 150 random
  forks, 792 of the hand T5 and T6 reads), the dependent and own cuts
  withhold on every one. The written cut fails on one, the hand fork H1
  (a match beside a forked match whose deletion excludes the row; the
  product case of edge 2). The dependent cut sends more than the written
  on 164 graphs, none of them a detail by the current statement, which
  approves the leaks above.
* **Mutants.** 11 of 11 withholding mutants are caught by named vectors:
  the own cut and its four mutants, an excluding feed that goes on, no
  filters, a child that drops the parent's filters, an excluding feed that
  goes on to children, a needed match without its states, and #156's
  option 3.

### Screens the proof makes redundant

A cut of the placed form whose feeds pass `withholdChecks` withholds on
every graph, so neither `check-feeds mutants` nor the random screen
evaluates `Withholds` of it on a graph: they assert the check, and evaluate
a cut of the placed form on graphs only where it fails the check. A cut of
the read as written is not covered by the check, whose contexts are the
placed form's, so both evaluate it on graphs. `check-feeds mutants` takes
63.8 s (60.6 s before this change).

### Port

`ports/typescript/withhold.ts` ports `contextsBy`, `reached`,
`withholdForm`, `withholdsOn` and `withholdChecks` line for line;
`run-feed-vectors.ts` compares each with the vector, and what each cut
sends (`withholdSends`), with `PORT` only: it does not gate jinaga.js on
withholding. `ports/typescript/grant.ts` ports the grants, `permitted`,
`withholdsPOn` and cut G, and the runner compares what the
read permits, cut G's feeds and sends, and `withholdsP` of production and G.
All 75 pass.

### The hypotheses and their checks

`withholds_of_backed` takes `CtxOK`, `WitnessClosed` and `Backed`, with
the feed's hygiene and `reports ⊆ contexts`; each but the last, which is
proved of every read (`reports_sub`), is decided by part of
`withholdChecks` (`contextOK`, `witnessClosed`, `backedBy`, `feedOK`),
proved sound (`ctxOK_of_contextOK`, `witnessClosed_iff`,
`backed_of_backedBy`, `feedOK_sound`), and ported. Only `backedBy` has
negative vectors: `own-defer-hosted-deleted-folder`, whose own feeds fail
it, and `withhold-product-revoked-membership`, whose written feeds do.
`contextOK` and `witnessClosed` concern the read's contexts, not the
feeds: `witnessClosed` is proved of every read with distinct labels at
every depth (`contexts_witnessClosed`),
and no read fails `contextOK` on the vectors, so neither has one. The check
is sufficient, not necessary: a cut can withhold on every graph and fail it.

### Grants and cut G (design (d), adopted)

*Superseded in part.* T18b restated P (`GrantCtx.hostNeeds` in place of
`GrantCtx.closure`) and replaced this section's cut G (`grantUnit`,
`grantLevelFeeds`, `grantNegFeeds`) with `Cutting.grant`; those definitions
no longer exist. What follows records T18 as it stood.

The user adopted design (d) on 2026-12-12 (`docs/status.md`): *a grant
travels with what it grants*.

**Grants** (`JinagaSpec/Grant.lean`). A partner `p` of a match `m` in its
level is a grant of `m` when `p` joins a given that `m` and the matches it
needs do not reach, and `p` does not need `m` (`GrantCtx.joinsOther`). A
gate (a top-level match whose only path condition is a bare path to a
given) counts as its given (`Specification.grantCtx`, `GrantCtx.reach`).
When the relation holds both ways, a *pure product*, only the match written
first is the grant (`GrantCtx.grants`). For the developer: *when two matches
each join a given the other doesn't, the one written first is the grant*.
The grant closure (`GrantCtx.closure`) is the grants and the matches they
need, without `m` and the matches it needs.

**What a read permits** (statement P, `Specification.permitted`). The
repository's contexts (`contextsIn`), with each witness context's prefix
extended by the level of the host's grant closure and its guards by the
closure's negative conditions. Rows, child contexts and depth 2 and below
are unchanged: a context below a negative condition's own canceller keeps
the existing rule (the depth-2 limit). `WithholdsP t Fs` says each feed
delivers only permitted facts, and delivers the same facts from any part of
the graph that keeps what is permitted and what the witness levels bind
(`Specification.witnessed`, deleted in T19: what a purge must spare for a negative condition
to stay decided). `withholdsPOn` decides it at one graph.

**Cut G** (`JinagaSpec/GrantFeeds.lean`). The dependent cut, with each
unit's base extended by its grant closure, each match carrying its negative
conditions as filters (`grantUnit`, `Match.withFilters`). It is a separate
recursion, `grantLevelFeeds`/`grantNegFeeds`, not a `Cutting` variant: a
`Cut.unit` sees neither the matches after the unit nor the givens, and the
grants need both. `Specification.grantFeeds` cuts the placed form renamed
apart, as production does.

**What it changes.** G changes feeds only where grants exist: on the feed
vectors, `withhold-product-deleted-document`, the four `grant-*` cases and
`dependent-unestablished-writing`; every other vector's feeds are equal to
production's (`check-feeds mutants` asserts the list). On every feed case,
and on 62 random reads with acyclic graphs (`genGrantSpec`, `genAcyclic`),
G passes `withholdsPOn` keeping only what P requires and keeping the odd-numbered facts too, and
monotone cover. Production fails P on the leak and grant cases.

**This G does not converge in general, and is superseded.** On larger graphs, T18b found reads where it breaks monotone cover (4 of 3,000): it holds a grant with only its conditions' levels as filters, so when a membership is revoked and then reinstated the grant is filtered out, and a replica that holds the document never receives the document's deletion. The screens above passed because their graphs were small. T18b replaces this G with one whose grants travel in the walk's own states (vector `grant-reinstated-membership`; see "T18b: cut G in the walk's own states" below).

| Vector | Production sends | G sends |
|---|---|---|
| `withhold-product-deleted-document` | `[2, 3, 4, 5, 6]` | `[2, 3, 4]` |
| `grant-sprint-board` | `[1, 2, 3, 4]` | `[1, 4]` |
| `grant-catalog` | `[2, 3]` | `[]` |
| `grant-pure-product-membership-first` | `[3, 4]` | `[]` |
| `grant-pure-product-document-first` | `[3, 4]` | `[3, 4]` (permitted) |

**Costs.**
* *Grant products.* A rule's feed that G cuts can be a product of two
  givens only through a grant. T18b first admitted exactly those, then
  refused them (rule C, "No grant product is served" below). Measured
  here: 1 established feed; 5 rules (11 feeds)
  of probe C; 15 rules (37 feeds) of the rule family. No admission is lost:
  established 0 gained and 0 lost, probe C 438 = 438, family 144 = 144.
* *Theorem 5* (`dependentFeeds_written`): the screens show identical results
  for production and G, and equal feed counts. It is not proved for G.
* *Written order.* Grants read the written order only for pure products. On
  `grant-pure-product-document-first` the document is the membership's grant,
  so its deletion is permitted and sent with no membership. Writing the
  membership first withholds it.

**What P permits and what is sent (priority 4).** P is what a client may
receive, not what it must. On `grant-sprint-board` G still sends the sprint
and its freeze: the freeze is a condition on a given, the plan needs the
gate, so the plan is not the gate's grant, and P permits the freeze. Sending
less there is minimal sharing, measured and not refused.

**The given-host fix, not taken.** Keeping a condition on a given on a match
that joins the given cuts the copy-kept composite's failures of P from 15 to
6, but loses the admissions of `placement-sprint-board-plan-last` and
`placement-catalog-product-first` (the freeze or verification stays on a
match that does not join the given, so its feed is a product and is
refused). G alone gives 0 failures of P, so G subsumes it.

**Self-exclusion is not a hypothesis.** G passes P on every read screened,
self-excluding reads included, so the theorems do not take the check
(minimal hypotheses). The check that refuses a negative witness sharing a
type with a positive binder or a given would refuse the mutable-property
idiom `!E{next: T [next->prior = cur]}`. A refined check, refusing only when
no direct path condition with nonempty roles orders the two, refuses no
vector and no established case; it is in the screens, not the spec, because
nothing needs it.

**Known limit.** A grant written as a positive condition on its host
(`withhold-revoked-grant-on-the-match`: the access inside `E{}` on the
document) is part of the unit, not a partner. P permits the revocation's
neighbours and G sends `[2, 3, 5]`. Guarding by the unit's own positive
conditions makes G fail four vectors (`needed-sibling-in-a-unit`,
`withhold-revoked-grant-on-the-match`, `dependent-page-enclosing`,
`own-paths-kept-state`), so it was left. Since T18b the read is refused
(`Specification.isGrantsOutside`, below).

**Gaps decided.** The purge sibling condition (T19) and re-deletion
(`withhold-deleted-again`, known) are unchanged by G.

**Open.** See T18b below: the G described here broke convergence. It is
replaced by a cut that carries grants in the walk's own states.

### T18b: cut G in the walk's own states (`Cutting.grant`)

T18's screened G was false: it broke convergence. It held a grant beside
the unit with the grant's negative conditions as filters, `level ns` only.
A membership revoked and reinstated is then filtered out, and the
deletion's excluding feed never reaches a replica that holds the document
(`grant-reinstated-membership`: monotone cover fails for that G and holds
for production). T18's random screen used graphs too small to revoke and
reinstate; on 3,000 reads with larger graphs it failed 4 times.

**The definition.** Cut G is now a `Cutting` constructor, `.grant k`, of the
one `levelFeeds` recursion; T18's three hand-copied definitions are gone.
`Cut.unit` takes the match the cut is taken at (`host`) and the matches
before the unit as the cut reads them. Cut G takes it at the unit naming its
grants written before it (`Cutting.hostOf`, `Match.withGrants`: path
conditions only `needed` reads), so the dependent cut's own `needed` keeps
each grant and what it needs, each in the state the walk has it in:
filtered, or restored. The matches before the unit each name their own
grants too (`Cutting.hostsOf`): a cut that keeps a match keeps its grants.
Without that, the page fails (`grant-kept-match`: a comment's hiding feed
kept the document without the membership, so the document's filter was
backed by no feed a replica held; monotone cover and P still held). The
dependent, own and written cuts are unchanged (`hostOf_plain`,
`hostsOf_plain`). Only the reorder family still takes the hypothesis
`∀ k, dep ≠ .grant k`; every other cut theorem now holds of `.grant` too
(below).

**A grant written after its host is not held.** The walk has not reached
it, so it has no state. Reordering grants first, to reach them, was
screened and dropped. It makes grant cycles when pure products are decided
in the written order: in one random read, `u4` is a one-way grant of `u1`
and the pure products make `u1 → u4 → u3 → u2 → u1`. No theorem says a
reorder keeps the results either. `Specification.isGrantsBefore` decides
instead that every grant of a match with a negative condition is written
before it, at every level the walk cuts: the top level, each child
specification, and each restoration below them (`restorationLevels`; the
first version stopped at the child specifications, and the review of T18b
found a restoration with a grant written after its host, which only the
feed endpoint's check refused). For the
developer: *write a grant before what it grants*. Ported in `grant.ts`.
Every feed vector records it (`grantsBefore`), and
`withhold-product-deleted-document` is the negative vector, with
`grant-after-in-restoration-proof` and `rule-grant-after-in-restoration`
for a restoration's level. The check first
required this of every match. That refused `withhold-product-revoked-membership`,
which production already withholds and where the document has no condition,
so it now asks only of the hosts of excluding feeds.

**Screened.** On every feed case, monotone cover and the page hold, and G
withholds P on the case's own graph when the read passes `isGrantsBefore`. On random
acyclic reads (62 kept of 120), the same holds. G changes the feeds of 7
vectors: the four grant cases, the two new ones, and
`dependent-unestablished-writing`. `withhold-product-deleted-document` drops
out, since its membership is written after the document: G sends what
production sends, and P fails there (`permitted` `[0, 1, 2, 3, 4]`, sent
`[2, 5, 6]`): P reads no cut, so a grant written after its host still
restricts what the host's witness context binds.

**What a refusal on `isGrantsBefore` costs.** Measured with both sides cut
by G (a rule keeping every G feed of its share):

* established: production admits 24 of 30 reads, G admits 24, and none is
  lost. The refusal loses 2, `placement-sprint-board-plan-last` and
  `placement-catalog-product-first`: the plan or the membership, a grant of
  the task or the product, is written last.
* probe C: production admits 444 of 491, G admits 444, and none is lost. The
  refusal loses 3: `withhold-product-deleted-document`, `rand1.111` and
  `rand2.91`.
* The family probe (the full family, 6 seeds of 60, 182 reads kept, run
  interpreted in 20 minutes, since only the reads that fail the check are
  admitted): 14 fail `isGrantsBefore`, of which production admits 11
  (`fam1.4`, `fam1.27`, `fam2.8`, `fam2.50`, `fam3.4`, `fam3.34`, `fam3.42`,
  `fam4.32`, `fam4.44`, `fam4.51`, `fam6.34`).

A rule that keeps only its joined G feeds loses 3 established reads
(`placement-sprint-board-plan-last`, `placement-sprint-board-archived`,
`placement-catalog-product-first`) and 1 of probe C. Two of the three are
refused anyway by `isGrantsBefore`; what refusing grant products costs on its
own is measured under rule C below.

**`withhold-revoked-grant-on-the-match`: refused.**
Closing it in G guards the deletion's feed by the revocation. But the
revocation's feed is already guarded by the deletion: `d` encloses the
access. When both happen, neither feed is sent, and convergence (the first
priority) fails. Leaving the revocation unguarded instead sends the details
of a deleted document, which breaks deferral. The plan is to refuse a grant
written as a positive condition on its host.

That check, enforced since the user's decision (below):
`Specification.isGrantsOutside` (`GrantCheck.lean`, ported in `grant.ts`,
`grantsOutside` in each feed vector, negative vector
`withhold-revoked-grant-on-the-match`). It refuses a host of an excluding
feed that holds, inside a positive condition, a match with negative
conditions of its own that joins a given the host's paths and the matches
it needs do not reach, at the same levels as `isGrantsBefore`
(`Specification.grantLevels`, restorations included since the review).
With production's admission:

* established: 0 of 30 fail it.
* probe C: 3 of 491 fail it, of which production admits 1,
  `withhold-revoked-grant-on-the-match`.
* the family probe (the full family, interpreted, as above): 9 of 182 fail
  it, of which production admits 3 (`fam1.4`, `fam1.57`, `fam5.49`).

**Proved of cut G.** The cut theorems now take any cut but the written one.
`LevelCtx.unitByNd` cuts a unit at any set of the matches before it that is
closed under what they use. Cut at the hosts, `needed` declares what the
matches of the level whose labels it names declare (`hosts_keep`), and
that set is closed (`hosts_closed`, over `noForward_hostsOf`). So
`Proofs/Grant.lean` names, for `grantFeeds`: cover (`grantFeeds_cover`),
monotone cover (`grantFeeds_monotone`), the page (`grantFeeds_local`),
canonical feeds and each label bound once (`grantFeeds_canonical`,
`grantFeeds_nodup`), hosted deferral (`grantFeeds_defer_hosted`), a tier's
feeds linked (`tierBy_grant_linked`), and the rule that shares a read
establishing its feeds (`Rule.grantShares_read`). None needs
`isGrantsBefore`.

**Not of cut G.** *Order is false*: `grant-pure-product-membership-first` and
`grant-pure-product-document-first` are one read in two writings, and G
sends neither the document nor its deletion in one and both in the other,
because the written order decides a pure product's grant. So the reorder
family keeps `∀ k, dep ≠ .grant k`. *Theorem 5 does not reach G*: a feed of
G holds a host's grants, which no writing's feed holds
(`grant-kept-match`'s hiding feed holds the membership).

**P, restated: a grant travels with what it grants, down the chain.** As
T18 stated P it was false of cut G on `grant-kept-match`: on its graph
without the revocation and the deletion, the hiding's feed
`{p, m !x, d !y, k, h}` sends the live membership, a grant of the document
the comment needs, and the comment's witness context bound the document but
not its grants. The user decided (option (a)) to restate what a read
permits: a host may also see the grants of what it needs, transitively. A
host's witness context binds the matches it needs, its grants, and,
transitively, what each of those needs and its grants
(`GrantCtx.hostNeeds`, `Grant.lean`, ported in `grant.ts`). The grants are
read from the whole level (`GrantCtx.grants`), wherever they are written:
P reads neither the cut nor, beyond which of a pure product's two matches is
the grant, the written order. A first version took what the host needs
from cut G's own `hostOf`, which names only grants written before the host,
so P followed the cut: it permitted the leak on
`withhold-product-deleted-document` (`permitted` `[0, …, 6]`). The review
of T18b caught it, and P now reads the whole level.
`withholdsP_of_checks` (`Proofs/Grant.lean`) proves P of any feeds that pass
`withholdPChecks`, which takes as its witness contexts the part of the
candidates that is witness-closed among themselves (`closedPart`); the
generic section of `Proofs/Withhold.lean` takes each context's soundness
(`CtxOK`) in place of membership in one list.

What P says of the two refused leak vectors: on
`withhold-product-deleted-document` it fails, as at T18, and the read is
refused (`isGrantsBefore`). On `withhold-revoked-grant-on-the-match` it
holds, as at T18: the access is inside a positive condition on the
document, not a match of the level, so it is no grant there, and P permits
what is sent (`[2, 3, 5]`). That leak is closed by the refusal
(`isGrantsOutside`) alone.

Screened on the reads the final rule binds (`Specification.isBindable`;
scratch measurement): production (cut G) passes `withholdPChecks` on every
bound feed case (69 of 72), every bound established read (25 of 30), and
every bound random grant read (383 of 664 drawn with `genGrantSpec` and
`genFeedSpec`, seed 23; `check-feeds mutants` keeps the bound ones of its 120
as a standing check). **On probe C it fails the check on 1 bound read of 370,
`rand5.17`.** Its smallest form found:

```
(p1: R, p2: A) {
    u1: A [ u1->a: A = p2  u1->r: R = p1 ]
    u2: B [ u2->a: A = p2
        !E { e89: B [ e89->b: B = u2
            !E { e90: C [ e90->b: B = u2
                E { e91: A [ e91->b: B = u2 ] }
                !E { e92: B [ e92->b: B = u2 ] } ] } ] } ]
} => u2
```

`u1`, a grant of `u2`, is in the prefix of every context below `u2`'s
condition, and the restoring feed that filters `e91` by `e92` is not backed
(`backedBy`). The dependent cut fails the check there too, and without `u1`
both pass; `withholdsPOn` finds no failure on 3,000 random graphs of the read.
So the sufficient check did not cover this read. Closed at T18c (below):
the check was too narrow, and P holds.

Passing both grant refusals is not enough for the check: 31 of the random
reads pass both and fail it, each refused by the rest of the final rule.
In the one examined, what a host needs has a grant written after it (`u3`, a
grant of `u1`, which `u2`'s condition names), which P permits only together
and cut G does not carry; that read's first feed is a product. **P for G is
not proved outright**: that every cut-G feed of a bound read passes
`withholdPChecks` is checked, and was false of `rand5.17` until T18c.

**Review of #186: nested hosts and gates below the top level.** Two
findings, each confirmed by a probe before any change:

* *A host inside a positive condition.* The walk cuts a negative condition
  inside a positive condition as a condition of the enclosing unit, cut at
  the unit's grants, so a grant of the level is carried or refused for a
  nested host as for its unit (probe: a holder inside the document's
  positive condition, its deletion, and a membership before or after the
  document: carried before, refused by `isGrantsBefore` after). But
  `isGrantsOutside` asked only whether the unit's own match had a negative
  condition. With the deletion on a nested holder beside the access, the
  read escaped it and, written access first, was bound, and cut G sent the
  document, the access, its revocation, the holder and its deletion to a
  user whose grant is revoked, as on `withhold-revoked-grant-on-the-match`
  (P permits them there too). `isGrantsOutside` now refuses a unit that
  holds a grant inside a positive condition beside any negative condition
  outside that grant: on the unit's match or on a nested host. Negative
  vectors `withhold-revoked-grant-beside-a-nested-host` (feeds),
  `grant-beside-nested-host-proof` and `rule-grant-beside-nested-host`
  (content, caught by the "no grant inside a condition" mutant).
* *Gates in a child specification or a restoration.* `Specification.grantCtx`
  read gates from the top level only, so a match that joins a given through
  a gate declared below it reached no given there, and was no grant: a
  child specification binding the user through `x = u`, `y = x` and a
  membership naming `y`, with a note of the user's, was bound, and cut G
  sent the document and its deletion with no membership, `[1, 2, 3, 4, 6]`,
  where the same read naming `u` sends `[2]`. P agreed, since it reads the
  same grants. `grantCtx` now reads gates from every match at every depth
  (`deepMatches` over the matches and each child path; the forms it reads
  are renamed apart, so a gate's label names it alone). Negative vector
  `grant-through-a-child-gate`. A gate in a restoration is a grant of the
  restoration's hosts like a gate at the top, so a read whose restoration
  writes a gate its host does not need now has a product feed and is
  refused, as at the top level.

No existing vector changed. The cost table under rule C (below) was re-measured with both
fixes: the nested-host refusal takes 3 more family reads (`fam2.44`,
`fam5.42`, `fam6.13`, 119 to 116 admitted); the gates move no read.

**Mutants.** The two broken cuts are check-feeds mutants (`grantMutants`):
G with filters only, caught by monotone cover on `grant-reinstated-membership`,
and G without `hostsOf`, caught by the page on `grant-kept-match`.

**The two refusals (user's decision).** Both are in the read's check
(`Specification.isBindable`, so `Proof.bound`) and the loader's
(`Rule.check`: `grantAfter`, `grantInside`), evaluated on the feed form
renamed apart, at every level the walk cuts: the top level, each child
specification and each restoration below them (`GrantCheck.lean`,
`Specification.grantLevels`). Each decides a proposition (`isGrantsBefore_iff`,
`isGrantsOutside_iff`, `Proofs/GrantCheck.lean`), which `Proof.Bound` and
`Rule.Valid` carry; each is ported (`grant.ts`, `content-store.ts`
`isBindable` and `checkRule`) and has negative vectors on both sides
(content `grant-written-after-proof` and `grant-on-host-proof`, 400; rules
`rule-grant-written-after` and `rule-grant-on-host`, refused at load;
for a restoration, `grant-after-in-restoration-proof` and
`rule-grant-after-in-restoration`) and a
content mutant each ("RR-1: skip the check that a grant is written before
what it grants", "... no grant is written as a condition on its host").

* *Write a grant before what it grants* (`isGrantsBefore`). Accepted cost:
  2 established reads (`placement-sprint-board-plan-last`,
  `placement-catalog-product-first`), 3 probe C reads
  (`withhold-product-deleted-document`, `rand1.111`, `rand2.91`) and 11
  family reads (listed above).
* *Write a grant as a match of its own, not as a positive condition on its
  host* (`isGrantsOutside`). Accepted cost: 0 established reads, 1 probe C
  read (`withhold-revoked-grant-on-the-match`) and 3 family reads (`fam1.4`,
  `fam1.57`, `fam5.49`).

The two known leaks are exactly the reads the refusals take: cut G sends
what the dependent cut sent on both, and both are refused (`CheckFeeds`).

**Production is cut G.** `Specification.feeds` is cut G of the read renamed
apart; `Proof.feeds`, `Proof.walkFeeds`, `Rule.cut` and the fact read follow.
Re-established for the switched definitions:

* convergence and the page (`Specification.feeds_monotone`, over
  `cutFeeds_cover_renamed`; `Noninterference` over `cutFeeds_local`,
  `cutFeeds_descendants`), canonical feeds (`Specification.feeds_canonical`),
  the content and fact-read theorems over `Rule.mem_cut`,
  `Rule.established_erase`;
* `Rule.shares_read`: a rule whose share has the read's feed form shares
  every joined, canonical feed of the read; `Policy.shares_read` and
  `Policy.shares_bound` take that equality of feed forms.

**No grant product is served (rule C).** A *grant product* is a feed of cut
G that is a product only because it carries a grant: the dependent cut's
feed at its place is joined. The first version of T18b served them (a
rule kept each feed of cut G whose dependent partner was joined, and a read
asked that of every feed). The user did not recall deciding that a feed may
be a product because it carries a grant, and chose instead to establish the
stronger rule first: every feed of cut G must be joined (`isJoined`), as
before T18b, on both sides. The read's check asks every feed of its feed form
to be joined (`Specification.isBindable`, `Proof.Bound`), and a rule keeps the
joined feeds of its cut (`Rule.feeds := R.cut.filter isJoined`, per feed, as
the vector `dependent-unestablished-writing` has recorded since T15). The
pairing of the two cuts (`grantPairs`, `servedFeeds`) is gone, with its
lemmas and the port's walk of several cuts at once. The rule side is not
refused for a product: a rule that cuts a product loses that feed only, which
is the decision T15 made, and no grant product is served either way.

What `isJoined` already counts: a given two matches both name joins them.
So a grant that names its host's given is not a product; the grant products
that rule C refuses are those where the grant and its host share no given:
each side rooted at its own given. Placement onto the givens makes
these: a gate on one given with a condition is a grant of a gate on another
given with a condition, and nothing joins two gates. No placement of two
conditioned gates on different givens is joined
(`placement-sprint-board-archived`), since a condition naming both givens
goes onto the first (`givenHost`).

What rule C costs, with the two grant refusals and the feed endpoint's check
of each feed (below), against the dependent cut before T18b (both sides;
scratch measurement, `Meas3.lean`, re-run on the final rule):

| Corpus | Reads | Dependent admits | Rule C admits | Lost to `isGrantsBefore` | to `isGrantsOutside` | to a product feed | to a feed the endpoint refuses |
|---|---|---|---|---|---|---|---|
| established | 30 | 24 | 21 | 2 | 0 | 1 | 0 |
| probe C | 493 | 446 | 439 | 3 | 2 | 1 | 1 |
| family probe | 182 | 144 | 116 | 11 | 5 | 5 | 7 |

* established: lost to `isGrantsBefore`: `placement-sprint-board-plan-last`,
  `placement-catalog-product-first`; to a product feed:
  `placement-sprint-board-archived`.
* probe C (its feed cases now include the two from the review of #186): lost
  to `isGrantsBefore`: `withhold-product-deleted-document`,
  `rand1.111`, `rand2.91`; to `isGrantsOutside`:
  `withhold-revoked-grant-on-the-match`,
  `withhold-revoked-grant-beside-a-nested-host`; to a product feed: `rand4.104`; to a
  feed the endpoint refuses: `rand1.71`.
* the family probe: lost to `isGrantsBefore`: 11 (as listed above); to
  `isGrantsOutside`: `fam1.57`, `fam5.49`, and, since the nested-host fix,
  `fam2.44`, `fam5.42`, `fam6.13` (each a unit with a grant inside one
  positive condition beside a negative condition inside another: in
  `fam2.44`'s child, `e463` joins `p1` beside `e460`'s exclusion); to a product feed: `fam1.47`,
  `fam2.41`, `fam4.37`, `fam4.59`, `fam5.47`; to a feed the endpoint refuses:
  `fam1.21`, `fam1.37`, `fam3.55`, `fam5.13`, `fam5.14`, `fam6.43`, `fam6.57`.

Each read is counted under the first check that refuses it, in the order of
the columns. None is gained.

No read is lost on the rule side alone: every read rule C binds, the rule
written as the read shares. A loader refusal for a rule whose cut has a
product would refuse 5 of the 30 established rules
(`dependent-product-only-when-cut-rule`, `placement-sprint-board-plan-last`,
`placement-sprint-board-archived`, `placement-catalog-product-first`,
`placement-team-alerts`), 3 of them products only under cut G; it is not
taken, since the per-feed filter already serves no product.

So rule C refuses `sprint-board-archived-placed` at the read, 400, where the
first version served the read and then refused its freeze's feed at `/feeds`
(the vector records both answers).

**A gate bound to a gate is a gate.** The feed endpoint places each feed
again (`Replicator.feed` asks `Proof.feedBound` of the feed). Placing a feed whose
gate already carries a condition leaves a second gate bound to the first
(`given: Sprint [given = given2]`), which `Specification.grantCtx` read as no
gate, so the plan, which names it, joined no given, was not a grant of the
task, and the complete feed of `sprint-board-placed` was a product when
re-cut: the read was served and that feed refused. `grantCtx` now reads a
match bound by a bare path to an earlier gate as a gate of that gate's given
(ported in `feed-builder.ts`; the fact-read vector `sprint-board-placed` is
the negative vector, and the check-feeds mutant "grantCtx: a gate bound to a
gate is not a gate" is caught by six cases' feeds).

**The feed endpoint accepts every feed of a bound read** (decided by the
user, jinaga-spec#165 T18b). Under cut G a feed, placed and cut as a read of
its own, need not pass what the read passes: 1 of probe C's reads (`rand1.71`)
and 7 of the family probe's (`fam1.21`, `fam1.37`, `fam3.55`, `fam5.13`,
`fam5.14`, `fam6.43`, `fam6.57`) passed the read's check while a feed of each
did not, in 4 because a feed of the feed is a product, in the others because
placement moves a condition onto an earlier match, and the match that joins
a given it does not is then a grant written after it (`rand1.71`'s restored
feed `{u1, u2 [!E {e: A [e->b = u1]}]}`). The dependent cut had none. Each
was served, and that feed refused at `/feeds`.

The read's check now asks each feed what the feed endpoint asks of it:
`Specification.isFeedBindable` is the check `/feeds` makes
(`Proof.feedBound`, `Replicator.feed`, `Policy.wakesFeed`), and
`Specification.isBindable s := s.isFeedBindable && s.feedForm.feeds.all
(·.isFeedBindable)` is the read's (`Proof.bound`, decided by
`Proof.bound_iff`). What it buys is proved: `Proof.feedBound_of_bound`, each
feed of a bound read, run with the facts the read gives its givens, is
feed-bound, and `Replicator.feed_of_bound`, `/feeds` answers none of them
400. The cost is the 8 reads above, which are refused with 400. The rule
loader takes no new refusal. Ported in `content-store.ts` (`isFeedBindable`,
`isBindable`, `feedBound`; the feed endpoint and the stream ask
`feedBound`); negative vector `feed-not-bindable-proof` (the grant-after
kind, hand-sized; no vector of the product kind is added, since the family
reads that show it are large), caught mutant "RR-1: skip the check that every
feed passes the feed endpoint's check". The `closureGap` screen in
`CheckFeeds.lean` is gone (#106): the theorem covers it.

Measured, not proved: the read's own check that every feed is joined decides
none of the 703 reads above once each feed's check is asked (an unjoined
feed is in each case also refused by its own check), so the mutant that
skips it at the read alone is caught by no vector. The mutant that skips it
at the read and its feeds is caught (`joined-through-negation-proof`: a feed
joined only through a negative condition's filter, which is connected but
not joined). The check stays, as part of what `/feeds` asks.

What no longer holds, and what holds instead:

* **Order, even with every feed joined.** `Specification.feeds_reorders` and
  `Rule.shares_read_reorders` stay deleted: false of cut G under rule C too.
  The counterexample is the pair `grant-pure-product-membership-first` and
  `-document-first`: both bound, every feed joined (the membership and the
  document both name the organization), and neither's rule shares the other's
  read, while the dependent cut's rule does (`CheckFeeds`). The membership and
  the document each join a given the other does not (the user, the project),
  so the one written first is the grant: written membership first, the
  deletion's feed is `{m !x, d, y}`; written document first, it is
  `{d, y}` and the revocation's is `{d !y, m, x}`. Rule C cannot restore order:
  the feeds that differ are joined. What is proved: the reorder family of the
  dependent and own-paths cuts (`Specification.feedsBy_reorders`,
  `Rule.sharesBy_read_reorders`, `Rule.ownShares_read_reorders`), and
  production's rule side for the same feed form. Checked, not proved: on every
  other feed vector's reorderings production's rule shares the read.
  `rule-feed-not-joined`'s fact read stays out of its vector.
* **Theorem 5** (`dependentFeeds_written`) is proved of the dependent cut
  only. Of cut G it is checked: on every feed case, each feed production
  asks for is one some writing of its feed form cuts as written
  (`CheckFeeds`). Rule C changes no feed, so nothing changes here. The proof
  (`exclusions_written`, `neededFirst`) moves what a unit needs first; for
  cut G it would move what the unit's host naming its grants needs first,
  over the hosts (`Cutting.hostsOf`). Not attempted in this stage.

**Candidate B, a shared given as a join, is rule C.** Option B, as put to
the user, counted two matches that name the same given as joined, refusing
only products whose sides are each rooted at their own given. `isJoined` already does (`isConnected` counts the givens
a feed uses among its labels), so B admits exactly what C admits. A
candidate that would gain is to count a *gate* as its given, so that a
product of gates is a join on given ids: it would regain
`placement-sprint-board-archived`, where each extra factor is one fact. It
would also admit `rand4.104`, where one gate carries a positive condition, so
that factor is every match of the condition: a true cross product. jinaga.js's
parser refuses the freeze's feed as disconnected (`DisconnectedSpecificationError`,
two subgraphs, checked with `probe.mts`), so accepting it needs jinaga.js's
connectivity check and jinaga-server's `/feeds` changed; its SQL was not
checked, since the parser refuses it first.

### What remains open

* **Production leaks on ordinary reads** (above): closed by refusal at
  T18b. Production, now cut G, still sends the facts on the two vectors
  (`withhold-product-deleted-document`, `withhold-revoked-grant-on-the-match`),
  and each read is refused (`isGrantsBefore`, `isGrantsOutside`).
* P for cut G is checked (`withholdPChecks`), not proved outright. Since
  T18c production passes the check on every bound read of the four corpora
  screened (above).
* Order for cut G is false, under rule C too (T18b, above).
* The two requirement gaps above: T19 (purge conditions, below), and a later
  stage (nested filters).
* That `withholdChecks s.withholdForm s.feedForm.feeds` holds of every read,
  so that `Withholds` holds of `Specification.feeds` and `Rule.feeds`
  without the check: stopped, pending the statement.
* #20's guard: stated and proved under purge conditions in T19 (below).

## T19: purge conditions guard their root's other conditions

jinaga-spec#20 lets a model declare *purge conditions*: a specification with
one given, the *root*, and no existential condition. Once it has a result
for a root, the root's strict descendants may be purged, all but the facts
it binds, the *triggers*, and their ancestors. T18 left one gap open
(`withhold-purge-sibling-condition`): a read that keeps a root unless it is
cancelled and unless it is held permits the hold of a cancelled order, so
cut G sends it, and a peer that purged the order is sent a fact it removed.

### The decision, and why

A root's purge condition guards the root's other conditions, one way only,
and its trigger is always sent (`docs/status.md`). Guarding both ways was
rejected first: when an order is both cancelled and held, neither excluding
feed is sent, and a replica that holds the order reads it forever, which
breaks monotone cover (priority 1 over priority 3). Withholding the trigger
while the root is otherwise excluded is the same mutant seen from the
trigger's side.

### Definitions (`JinagaSpec/Purge.lean`, `Feeds.lean`, `Grant.lean`)

* `PurgeCondition`, `PurgeCondition.isInstance` (a negative condition on a
  match is the purge condition: the same matches position by position, the
  given named by the match) and `Condition.isPurgeOn`, the one predicate
  the purge tags and the reordering read.
* `Specification.purgeOrdered`: each match's purge conditions written
  first, at every depth, so the cut has their states to hold for the other
  conditions. It is `Specification.lastBy` (`Chain.lean`) with the other
  conditions selected: the same rewriting moves positive conditions last
  for T2 (`Specification.positivesLast`), and one set of lemmas
  (`Proofs/LastBy.lean`) serves both. `Specification.purgeForm` renames it
  apart.
* `GrantCtx.purges`, the labels of the purge conditions' first matches
  (`Specification.purgeTags`, `purgeCtx`). In `Cut.unit`, `guardTrips`
  makes each other condition on a purge condition's match hold the purge
  condition's state, and leaves the purge condition's own excluding feed
  unguarded. With `purges = []` it is the identity (`guardTrips_nil`).
* `Specification.feedsUnder pcs s`, cut G of the purge form under its
  purge tags. `feedsUnder_nil`: with no purge conditions it is
  `Specification.feeds`, so production is unchanged.
* `Graph.triggers`, `Graph.purgeKeeps`, `Graph.purge` (#20's purge of one
  root), and `purgeSpares`, the theorem's hypothesis.
* Statement P under purge conditions: `permitted`, `WithholdsP`,
  `withholdsPOn` and `withholdPChecks` take the purge tags `pg` (default
  `[]`). A context of a guarded condition is permitted only where the purge
  conditions on its host pass (`GrantCtx.purgeGuards`), as the cut guards
  it, and the check's plain contexts carry the same guards.
* `WithholdsP` no longer asks the part to keep what witness levels bind
  (`witnessed`, deleted). The proof never read that hypothesis, so the
  statement is stronger: a feed delivers the same from any part that keeps
  what is permitted.

### What is proved (`Proofs/DependentGuard.lean`, `Proofs/Purge.lean`)

* The cut theorems hold of every `Cut.unit` with the guard, for any purge
  tags: the page needs each condition's held labels closed under what they
  hold, which the guard keeps (`guard_closed`, `guarded_closed`, from the
  unit's labels being declared once: `trips_eq`, `trips_apart`). Every
  generic cut theorem, quantified over `dep : Cutting`, was re-proved for
  the new `Cut.unit`; no statement changed.
* Walking purge conditions first reads what the read reads and keeps the
  hypotheses on the read: `lastBy_reads`, `lastBy_wellFormed`,
  `lastBy_rooted` (`Proofs/LastBy.lean`), for any selection, so the same
  lemmas serve T2's `positivesLast`; `purgeOrdered_nil` with no purge
  conditions.
* Of `feedsUnder`, with every descendant `WellFormed` and `RootedMatches`:
  cover (`feedsUnder_cover`), monotone cover (`feedsUnder_monotone`), the
  page (`feedsUnder_local`), canonical feeds (`feedsUnder_canonical`, with
  the givens named once), labels bound once (`feedsUnder_nodup`).
* Statement P under purge conditions: `withholdsP_of_checks` holds for any
  `pg` (`mem_permitted_of_rep` generalized).
* **Purged facts are not in feeds** (`purge_withheld`): feeds that satisfy
  `WithholdsP t Fs pg` deliver nothing the purge of `r` removes, and each
  delivers the same from the purged graph as from the graph, wherever the
  purge spares what `t` permits (`purgeSpares`). `feedsUnder_purge` is the
  corollary for `feedsUnder`, from `withholdPChecks` under the purge tags.

### The hypotheses and their checks

| Hypothesis | Check | Proof it decides | Port | Negative vector |
|---|---|---|---|---|
| every descendant `WellFormed`, `RootedMatches` (cover, monotone, page, nodup) | `isWellFormedDeep`, `isRootedDeep` (existing) | existing | existing | existing |
| `WithholdsP` under `pg` | `withholdPChecks t Fs pg` (generalized) | `withholdsP_of_checks` | `grant.ts` | `withhold-*` (existing); the mutants below |
| the purge spares what the read permits | `purgeSpares t pg pcs g env r`, per graph and root | `purgeSpares_iff` | `purge.ts` | the seven `purge-*` negative vectors below (`check-feeds purge` and `npm run purge` assert the conclusion fails on each) |

`purgeSpares` is about one graph and one root, and no check on the read
enforces it. The next subsection shows that none can from the read's text
alone.

### The stronghold stops: no check on the read's text implies `purgeSpares`

The task was a Bool check on the read, `pcs s → Bool`, that refuses the
review's four reads, with a theorem that every read it admits satisfies the
purge statement on every graph and root. That theorem is false for every
read that delivers a fact, so the check was not built:

* The purge of a root removes every strict descendant, by any role
  (`Graph.purgeKeeps`, `ancestorsOf`), and a `Graph` constrains neither a
  role's type nor how many predecessors it names. A fact the read delivers
  can be given an extra predecessor, a cancelled order, by a role the read
  never walks; the read's results do not change, and the purge removes the
  fact. `purge-untyped-descendant` does this to `purge-sibling-guarded`'s
  own read, every match guarded: order 5 also points, by `split`, at the
  cancelled order 1, is sent, and is purged.
* A well-typed graph is not enough either when a role may name several
  predecessors. `purge-two-valued-role`: a hold's role `order` names a live
  order and a cancelled one; the guarded read sends it through the live
  one, and the purge of the cancelled one removes it.
* The review's line-by-product read is the same fact seen from the model:
  a line descends from an order through its `order` role, which the read,
  reaching lines through products, never names.

So a sound check needs input the read does not have, and the stage stopped
here, before choosing one. The four review shapes, and the two above, are
kept as negative vectors of `purgeSpares` (below). The options, each with
what it costs (measured on the three corpora, below):

1. **The policy carries the model's roles, and the theorem assumes the
   graph conforms.** The policy gains each fact type's predecessor roles
   with their types (jinaga.js's `ModelBuilder.factTypeByRole`), and either
   the model declares which roles name one predecessor or the theorem
   assumes every role a root's type is reached through names one. The
   graph hypothesis must be enforced where facts are admitted: a replicator
   that stores a fact whose role points at a fact of another type, or at
   two roots, voids it. Then a check can refuse a match whose type has a
   root's type as a strict ancestor in the model unless every model path
   from it to the root runs through a guarded label of the read. Cost: the
   model deployed with the rules (it is client-side today), a write-side
   type check, and the refusals below.
2. **The same model, the crude check:** refuse every match, at any depth,
   whose type has a root's type as a strict ancestor in the model, except
   the purge conditions' own matches; refuse a root's type as a given.
   Simpler to state and to prove, and it refuses every read of an order's
   holds or lines, the details the guard exists to serve (its cost is the
   "below a root" column).
3. **Keep the per-graph hypothesis.** `purgeSpares` stays a hypothesis
   checked per graph and root (`purge_withheld` as proved); nothing is
   refused, and the purge statement is guaranteed only where it is checked.
4. **Change what a purge removes** (jinaga-spec#20): for example, only the
   descendants reached through roles a purge condition names. This changes
   #20, not the feeds, and was not explored.

The text-decidable shapes (positive sibling, root as a given, purge
condition inside a negative) can be refused from the read alone, but
refusing them does not make the statement unconditional while the other
two remain, so they were not built either.

#### What each shape and option would refuse

Measured as T19's cost table (`MeasT19.lean`, extended in scratch): each bound read's path-only negative conditions taken as purge conditions on their match's type, among the reads with every match of those types guarded. "Below a root" infers the model from the read's own roles (each role's source and predecessor type), so it is a lower bound on what option 2 refuses under a real model; "not pinned" counts those whose match does not reach a guarded root by a path of its own, an estimate of option 1's refusals, not a sound check.

| Corpus | All guarded | Positive sibling | Root type as a given | Purge condition inside a negative, beside another | Text-decidable (any of the three) | Below a root (option 2) | Below a root, not pinned (option 1, estimate) | Any |
|---|---|---|---|---|---|---|---|---|
| established | 18 | 1 | 0 | 0 | 1 | 1 | 0 | 1 |
| probe C | 72 | 6 | 1 | 3 | 10 | 28 | 6 | 29 |
| family probe | 1 | 0 | 0 | 0 | 0 | 1 | 1 | 1 |

Named: established, `sibling-conditions-swapped-rule` (positive sibling; below a root). Probe C positive sibling: `dependent-page-enclosing`, `sibling-conditions-share-a-name`, `candidate-taken`, `candidate-taken-renamed`, `rand2.110`, `rand5.59`; root as a given: `rand1.39`; inside a negative: `not-exists-cancelled-by-second`, `not-exists-cancelled-by-first`, `rand1.25`; not pinned: `restoration-cut-from-its-condition`, `predecessor-only-restorable`, `successor-two-conditions-deep`, `rand1.25`, `rand1.53`, `rand2.68`; below a root (28) includes `hidden-comment-on-a-deleted-document`, `needed-sibling-in-a-unit`, `own-defer-hosted-deleted-folder`, `grant-kept-match` and every read of a detail under a guarded entity. Family: `fam3.30`.

### Mutants (`CheckPurge.lean`, `check-feeds purge`)

| Mutant | Caught by |
|---|---|
| no guard | P and the purge statement, on `purge-sibling-guarded`, `-hold-first`, `purge-with-grants`; P on `purge-positive-sibling` |
| purge conditions walked where written | P and the purge statement, on `purge-sibling-hold-first`, `purge-with-grants`; P on `purge-positive-sibling` |
| the guard in both directions: the trigger withheld while the root is otherwise excluded | P, monotone cover, the page and the purge statement, on `purge-sibling-guarded`, `-hold-first`, `purge-with-grants`; all but the purge statement on `purge-positive-sibling` |
| the guard reversed: the trigger withheld while the root is otherwise excluded, its siblings unguarded | P and the purge statement, on `purge-sibling-guarded`, `-hold-first`, `purge-with-grants`; P on `purge-positive-sibling` |
| P without the purge guard (`GrantCtx.purgeGuards` dropped; a statement mutant) | `purgeSpares` fails where the right P's holds: `purge-sibling-guarded`, `-hold-first`, `purge-with-grants` |

`check-feeds purge` also asserts that the guard in both directions fails
monotone cover on `purge-sibling-guarded`, the reason it was rejected. The
earlier mutant "the trigger withheld" filtered the purge condition's own
feed by itself, which empties the feed whatever the graph; it was replaced
by the two that withhold the trigger only while the root is otherwise
excluded. The P mutant permits the hold of a cancelled order, so the purge
theorem's hypothesis fails on reads the guard protects, and the theorem
says nothing about them.

### Vectors and port

`vectors/purge/` (11, from `JinagaSpec/PurgeCases.lean`; four positive,
seven negative vectors of `purgeSpares`: `purge-unguarded-root`, the
review's `purge-positive-sibling`, `purge-root-as-given`,
`purge-line-by-product` and `purge-in-negative`, and
`purge-untyped-descendant`, `purge-two-valued-role`): the read, its
purge conditions, a graph and a root; the purge form, tags, feeds, what
they deliver, what the form permits, the check, `WithholdsP` at the purge's
part, `purgeSpares`, the triggers, what the purge keeps and what the feeds
deliver from it. `ports/typescript/purge.ts` ports `Purge.lean` line for
line, `feed-builder.ts` the guard (`guardTrips`) and `grant.ts` the purge
guards; `run-purge-vectors.ts` (`npm run purge`) passes all 11, and asserts
on each negative vector that the feeds send a fact the purge removes. The
feed runner still passes all 80 with the port.

### jinaga.js

jinaga.js's `buildFeeds` reads no purge condition (they are in its
`RuleSet`, and `purgeCompliance.ts` only checks that a read carries them),
so it cuts as written. `probe.mts purge` (added to the
`jinaga-conformance` skill) reads its feeds on each vector's graph:

* `purge-sibling-hold-first`: it delivers the hold of the cancelled order
  (fact 3), which the purge removes and the purge form does not permit, and
  withholds the cancellation (fact 2), the trigger, while the order is held.
* `purge-with-grants`: it delivers the flag of the deleted document (fact
  5), and withholds the deletion (fact 4), the trigger, while the document
  is flagged.
* With the purge condition written first (`purge-sibling-guarded`,
  `purge-trigger-spared`) it delivers what the spec's feeds deliver.

So jinaga.js guards by the written order: the condition written first
guards the one written after it. With the purge condition first that is the
guard decided; with it last, the hold is sent and the trigger held back,
which is the mutant "the guard reversed".

jinaga.js also accepts reads that leak purged facts: its compliance check
(`testSpecificationForCompliance`) passes all six new negative vectors'
reads (it reads only a specification's top-level matches, so a child
specification or a condition is not checked), and its feeds deliver the
purged fact on each: the payment (`purge-positive-sibling`, with the hold
too, and there it withholds the trigger, cancellation 2), the hold (`purge-root-as-given`, `purge-in-negative`), the line, the
second order and the two-order hold. Recorded in `docs/findings.md`; not
filed.

### Cost

No read is refused for T19, and production's feeds do not change
(`feedsUnder_nil`): the replicator model (`Policy`, `Proof.feeds`,
`Rule.cut`) does not yet carry purge conditions. Measured (scratch,
`MeasT19.lean`): each bound read's negative conditions that are path-only
and name only their match taken as purge conditions on its type, and the
read kept where every match of those types is guarded:

| Corpus | Reads | Bound | Bound, failing P's check | With a purge condition | Every match of a purged type guarded | A purge condition beside another negative | Feeds changed | Under purges: failing the check | a feed not joined | a feed `/feeds` refuses |
|---|---|---|---|---|---|---|---|---|---|---|
| established | 30 | 21 | 0 | 19 | 18 | 0 | 0 | 0 | 0 | 0 |
| probe C | 494 | 440 | 0 | 144 | 72 | 15 | 8 | 0 | 0 | 0 |
| family probe | 182 | 116 | 0 | 46 | 1 | 1 | 1 | 0 | 0 | 0 |

The bound counts are T18c's (production's check is unchanged). Where a
guarded read's feeds change, every feed under the purge conditions passes
`withholdPChecks` under the purge tags, is joined, and passes the feed
endpoint's check, so P and `feedsUnder_purge` apply to it, and `/feeds`
would serve it. A condition taken from one match applies to every match of its
type, and the family generator reuses a few types across many matches, so
few of its reads have every such match guarded.

No screen became redundant: the new theorems are about `feedsUnder`, which
no random screen checked, and the hand vectors' assertions are what catch
the mutants.

### What remains open

* The replicator does not take purge conditions: `Specification.feeds` is
  `feedsUnder []`. Passing a policy's purge conditions to the read's and
  the rules' cuts is the next step; the rule side (`Rule.shares_read`) is
  not re-proved under purge conditions.
* Not proved of `feedsUnder`: hosted deferral and tier linkage (`Hosted`
  and `TierBy` are not shown to survive `purgeOrdered`), and theorem 5.
* The purge statement for every read a check admits: false without input
  the read does not carry (above). T19 lands with the policy carrying no
  purge conditions and production's feeds unchanged; purge records
  (T19b) take the guarantee into the store.
* P outright, as for production: `feedsUnder_purge` takes the check.

### Purge on save (explored 2026-12-15, stopped)

The user's next idea, before choosing among the options above: the
replicator purges when it saves a trigger, and drops an arriving fact that
a trigger it already holds would purge, with its successors. No store would
hold a purged fact, so no feed could send one, for every read, with no
refusal and no model of roles. The stage screened the idea before stating
anything, and stopped at its stop condition: convergence, restated for
purges, is false, and the hypothesis it needs is one no check on the read
and no invariant of the store enforces.

**What jinaga.js and jinaga-server do** (`probe.mts purge-save`,
`docs/findings.md`): they purge a root only when a saved fact is one of its
triggers (`PurgeManager.triggerPurge` after `FactManager.save`), and keep a
purged fact that arrives after the trigger. Both stores, jinaga.js's
`MemoryStore` and jinaga-server's `PostgresStore`, hold the purged fact on
10 of the 11 purge vectors when the facts arrive in the graph's order or
the triggers first, and match the purge when the triggers arrive last.

**The candidate** (`check-feeds purge`, `CheckPurge.lean`, test file only): `savePurged`
adds a batch's new facts, then applies the purge of every root a held
trigger purges (`Graph.purge`, each decided on the store as saved). The
mutants were written first:

| Mutant | Fails | On |
|---|---|---|
| no purge | the store invariant, purged facts sent | 31 histories, among them every negative vector |
| purge only the roots a saved fact triggers (jinaga.js) | the store invariant, purged facts sent | 21 histories: each vector with a purged fact, in order and triggers first, and the late successor |
| purge the trigger and its ancestors too | the trigger withheld, and purged facts sent (with the trigger gone, a fact arriving later is not purged) | 30 histories |
| drop a late fact, keep its successors | the store not closed | `purge-sibling-guarded (late successor)` |

On every history (each purge vector one fact per save in the graph's
order, with the triggers last and with the triggers first, and a hold with
a note arriving after the cancellation), `savePurged`'s store holds no fact
a held trigger purges and is closed, and neither cut G under the purge
conditions nor production's cut without the guard sends a fact the purge
removes, the seven negative vectors included. The trigger is withheld on
`purge-positive-sibling` in every order: the purge removes the payment the
cancellation's feed joins.

**False: convergence after the replica's own purge.** A replica holding,
with predecessors, what the feeds delivered before the trigger and what
they deliver from the purged store, purged by the triggers it holds, does
not read what the replicator reads (`convergenceCounterexamples`):

| History | The replicator reads | The purged replica reads | Why the trigger never reaches the replica |
|---|---|---|---|
| order 1 and its hold 3, then cancellation 2; read `(o: Order) { h: Hold [h->order: Order = o] } => h` | nothing | hold 3 | a given carries no condition (the smallest; refusable from the text) |
| `purge-line-by-product`'s read; line 3 of order 1, then cancellation 2 | nothing | line 3 | the read reaches the line by its product (refusable only with the model's roles) |
| `purge-sibling-guarded`'s read, every match guarded; order 5 of store 0 points by `split` at order 1 of store 9, then cancellation 2 | nothing | order 5 | the read never walks `split`; no check of the read's text rules it out |
| `purge-positive-sibling`'s read; order 1 paid, then cancellation 2 | nothing | order 1 | the cancellation's feed joins the payment, which the purge removes |

Monotone cover held because the replicator's store only grew; a purge
shrinks it, so a replica that held a fact must learn the trigger, and the
read's feeds carry it only for roots the read guards. The hypothesis
convergence needs, that the feeds deliver the triggers of every purged root
above a fact they delivered earlier, is a property of the graph, as
`purgeSpares` was: the same untyped descendant defeats both. Purge on save
moves the gap from requirement 3 to requirement 1 and does not close it.

**Not true either: arrival order independence of #20's purge**
(`orderDependence`). With two roots, an order cancelled by a fact that
also points at a batch and at line 3, and the batch closed: received at
once the store keeps `[1, 2, 3, 6]`; with line 4 received last, once the
closing has purged the cancellation, `[1, 2, 3, 4, 6]`. A purge that
spares the triggers of every held root, and their ancestors, gives the same
store both ways here (asserted with `global` in `arrivalOrders`), but outlives
#20's purge of the batch, and is still order-dependent when a purge
condition has two matches joined only through its given. A theorem would
need that protection and purge conditions whose every result lies below
one of its facts; neither was stated.

**The guard.** Under purge on save the guard earns nothing for
requirement 3: production's cut without it sends no purged fact from a
purged store, on every history above. It would still matter to a
replicator that does not purge on save, as jinaga.js and jinaga-server do
not. It is kept; T19b decides.

**The options considered, with their cost** (superseded by T19b). Purge on save refuses no read on any
corpus (30, 494 and 182 reads): it changes neither `Proof.bound` nor the
cut. What each option costs is what it adds to that:

1. **The policy carries the model's roles and their arity, and the
   replicator refuses facts that do not conform** (the fallback the user
   knows). A check on the read can then refuse a read that reaches a fact
   below a root's type other than through a label carrying the root's purge
   condition, or that joins a positive condition on a guarded root; the
   admitted reads carry every trigger above what they deliver, so
   convergence after the replica's purge, and requirement 3 with or without
   purge on save, can be stated without a per-graph hypothesis. Cost: the
   model deployed with the rules, a write-side type check, and refusals
   estimated at 1, 15 and 1 of the three corpora's reads (the shapes
   decidable from the text, 1, 10 and 0, and the reads not pinned to a
   guarded root in the roles they use, 0, 6 and 1; the model is inferred
   from the reads, so this is an estimate). Not proved.
2. **Purge on save, and accept that a replica may keep purged facts.**
   Requirement 3 holds of the replicator's feeds for every read, with no
   refusal. Convergence holds only where the read's feeds carry the
   triggers above what they delivered, a hypothesis per graph; elsewhere a
   replica keeps reading a purged fact, or a row it witnesses, indefinitely
   (the four histories above). Cost: requirement 1, the highest, given up
   for those reads.
3. **Purge notices.** The replicator keeps, for each fact it purges, its
   id and edges (not its fields), and a feed sends the trigger in place of
   a purged fact it would have delivered. A replica that held the fact
   purges it itself. Cost: the store keeps the structure of what it purged;
   the trigger may name a root the reader is not permitted to read
   (requirement 2, below requirement 1); a change to #20. Not explored.
4. **Change what a purge removes** (#20), as in option 4 above. Not
   explored.

Superseded: the user chose purge records (T19b, "Trigger fetching" below).

### Trigger fetching (explored 2026-12-15, stopped)

The user's next design, under a constraint the user stated: fact types,
roles and arity change with application versions, and the replicator has
only the authorization rules, the distribution rules and the purge
conditions. Every replica, the replicator included, purges on save. A
replica that holds a fact of a purge condition's root type reads that
root's purge condition, given the root, and purges when a trigger arrives.
A store is closed under predecessors, so a replica holding a purged fact
holds its root, and the purge conditions say which held facts are roots
without any model of roles.

Screened in `check-feeds purge` (`CheckPurge.lean`, test file only; `check-feeds trigger
seeds n` for the random screen), mutants first. A replica pages, to a
fixpoint, what each read's feeds deliver with predecessors and each held
root's trigger read, and saves with its own purge; a page asks for
everything the feeds deliver now (bookmarks left out, as in `Serve.lean`).
Convergence: after a history of saves at the replicator and fetches by the
replica, ending with a fetch, the replica reads what the replicator reads,
read by cut G under the purge conditions and by production's cut.

**Mutants** (of the one design that passes, below), each caught:

| Mutant | Fails |
|---|---|
| no trigger fetch | convergence: the four histories of "Purge on save", among them |
| fetch only for roots a read walked | convergence: `the order a given`, `purge-line-by-product (triggers last)` |
| fetch but no local purge | convergence |
| fetch with the trigger read refused by rules (served only where the reads already deliver a trigger) | convergence: `purge-unguarded-root (triggers last)` and more |
| a local purge that removes the trigger | convergence: `purge-sibling-guarded` in every order, and more |

**Three purges screened.** With trigger fetching, the four histories of
"Purge on save" now converge under each. Each of the first two fails a
named history:

| Purge on save | The trigger read delivers | Fails | Smallest history |
|---|---|---|---|
| #20's purge of each held root, on the store as saved (`savePurged`) | the triggers | convergence; arrival order | **a trigger purged by another root**: orders 1 and 7, order 7 cancelled (8), order 1 cancelled by a fact (2) that also points at order 7, line 3 of order 1; the replica reads line 3, then 7, 8 and 2 reach the replicator together. The purge of order 7 removes cancellation 2, so order 1's trigger read is empty and the replica keeps the line the replicator purged. The same facts in one batch keep `[1, 7, 8]`, with the line last `[1, 3, 7, 8]` |
| every trigger, and its ancestors, spared from every purge (changes #20) | the triggers | convergence | **an ancestor of another order's cancellation**, one purge condition: line 3 of order 1, order 1 cancelled (2), order 7 cancelled by a fact (8) that also points at line 3. The replicator keeps line 3 (an ancestor of a trigger); the replica, which holds no fact of order 7, purges it |
| #20's purge of each root, on every fact saved, with a **record** per purged root (`saveRecorded`) | the record: the root and the ids its purge spares | none screened | |

**Why a store of facts alone cannot do it.** Argued (not screened for
every store): no store of facts alone gives convergence, arrival-order
independence and #20's purge of every root whose trigger it saved. The two
concrete savers fail asserted histories (above). Take one purge condition
(an order is cancelled) and the second history's facts with line 9 of
order 7 arriving last. The replica reading order 1's lines holds order 1,
line 3 and cancellation 2, and nothing of order 7: the same whether
cancellation 8 exists or not. Without 8, #20 purges line 3; so the replica
purges it either way, and a replicator that keeps cancellation 8 keeps line
3 too (a store is closed) and is not converged on. A replicator that drops
cancellation 8 holds what it would hold had order 7 never been cancelled,
so it keeps line 9 if it arrives last and must purge it if it arrived
before (`[1, 2, 7]` against `[1, 2, 7, 9]`), or else not purge line 9
though it saved order 7's trigger. So with trigger fetching, a purge on
save whose store holds only facts gives up convergence, arrival-order
independence or #20's purge, for one purge condition, on six facts. A
replicator must keep something the facts no longer show: that order 7 was
purged, and what its purge spares.

**The design that passes: a purge record.** The replicator applies #20's
purge of each root decided on every fact it has saved, not on the store as
purged: it keeps, for each root it purges, the ids that root's purge spares
(its triggers and their ancestors), after another root's purge has removed
the facts. A replica holding a root reads its record, ids only, and purges
by it. Screened:

* convergence on every purge vector history (33, the replica fetching
  after each save, both cuts), on the seven named histories, and on 10,000
  random graphs of untyped roles with two random schedules each, four reads
  and both cuts (`check-feeds trigger 50 200`), where #20's purge of each
  root fails 16 and sparing every trigger fails 20;
* the store invariant (saving nothing more drops nothing), at both;
* requirement 3: neither cut sends, from the replicator's store, a fact the
  vector's purge removes, on every history;
* arrival-order independence: the store is the same for every schedule on
  every vector, on the three named pairs, and on the 10,000 random graphs
  (#20's purge of each root on the store: 29 differ), **for purge
  conditions whose every result lies below one of its facts**
  (`isTopped`: the given and every unknown are reached from the last
  unknown through path conditions that walk only to predecessors). Decided
  from the purge condition's text. A purge condition whose two matches join
  only through its given defeats the record (a customer's note and flag:
  `[1, 2, 5]` against `[1, 2, 4, 5]`): a result can be completed by a fact
  arriving after the other was purged. Every purge condition jinaga.js's
  and jinaga.net's tests admit is one match reached from its given by
  predecessors (an order cancelled, shipped, or its cancellation's reason; a
  post, photo or project deleted; a manager terminated), so `isTopped`
  refuses none of them.

What the record design assumes: batches closed under predecessors (a fact
is sent with its ancestors, as feeds and saves send them), and a fact the
replicator saves again after a purge (a later trigger spares it) is paged
again. Neither is proved; nothing about the record design is proved.

**Requirement 2: who may read a trigger read.** The trigger read as a feed
of facts sends triggers the read does not permit (statement P) on 3 of the
11 purge vectors (`purge-unguarded-root`, `purge-root-as-given`,
`purge-line-by-product`): an order's cancellation to a reader of its
lines, with the cancellation's own predecessors and fields. So the trigger
read is either a new permission (a root's triggers travel with it, as a
grant travels with what it grants) or it sends no fact: the record sends
ids. The check the task proposed, enforced when the policy loads ("a rule
that shares any fact below a root also shares its triggers"), cannot be
decided from rules and purge conditions: "below a root" is a statement
about roles. Stated per purge condition and decided per request, it can:

* **Holding the root's hash is not permission.** The spec already decided
  this for `/load` (`Replicator.load`): a reader loads a fact only if a page
  served to that reader named it or a successor, and the session drops a
  fact once no page tuples it for the reader (`Session.refresh`), so a
  revoked reader loses it. Content is served by its content key with a
  proof, never by the content hash (`Content.lean`). A fact's hash is
  computed from its type, fields and predecessors' hashes, so a root with
  few fields (an order: its store and a time) can be guessed by anyone who
  knows the store, and the replicator would answer as an oracle. A hash,
  once known, is known forever; a permission can be revoked.
* **Permitted to a reader the rules let see the root**, decided as `/load`
  decides it: the root is in `Replicator.load`'s reach for the reader (a
  page some rule admitted named the root or a descendant, still tupled).
  Decided from the rules, through the pages they admitted, and the store;
  no model of roles. A replica holding a fact below a root was served that
  fact by a page, so it can read the root's record. Not stated or proved.

**Requirement 4 and the guard.** Under purge on save with records,
production's cut without the guard converges and sends no purged fact on
every history screened, so requirement 4 favours dropping
`feedsUnder`'s guard once T19b lands the record design. It is kept: jinaga.js
and jinaga-server do not purge on save; T19b decides.

**Cost.** No read is refused (trigger fetching changes neither
`Proof.bound` nor the cut); no rule is refused (the permission is decided
per request). `isTopped` refuses no purge condition in the corpora. Extra
reads: one trigger read per root a replica holds and purge condition on its
type (at most 2 per replica, 36 over the 33 vector histories). A
specification feed takes one root as its given, so trigger reads do not
batch; a record request can name every held root at once. The record costs
the replicator one entry per purged root (its id and the ids its purge
spares, typically the triggers), kept after the facts.

**Stopped, at three stop conditions.** Convergence restated is false for
trigger fetching over a store of facts (above, six facts, one purge
condition); the permission check cannot be decided at policy load from
rules and purge conditions (only per request, from the pages served); and
#20 must change, or what a store holds must: either #20's purge spares
other roots' triggers (and convergence still fails) or a store keeps
purge records. The options considered, with their cost (option 1 chosen):

1. **Purge records** (the design that passes). The replicator, and every
   replica, keeps a record per purged root; the trigger read returns the
   record (ids), permitted per request by `/load`'s reach; purge conditions
   must be `isTopped` (checked when the policy loads). Cost: a record store
   at every replica; a new endpoint (a record request, not a specification
   feed); #20 read as each root's purge decided on every fact saved, which
   jinaga.js and jinaga-server do not do; the theorems (store invariant,
   requirement 3, convergence, arrival order) still to prove.
2. **Records with no ids beyond what the reader holds.** As 1, but the
   replicator answers which of the facts below the root that the reader
   holds (or was served) to drop. Reveals one bit per fact the reader
   already holds; the replica must report facts it wrote below a purged
   root. Not screened.
3. **The trigger read as a feed of facts, permitted as a grant is**
   ("a root's triggers travel with it"), with every trigger spared from
   every purge. Extends P; fails convergence on the six-fact history unless
   the replicator also tells the replica which facts below the root it keeps
   for other roots' triggers, which is a record (option 1) that reveals
   other roots' ancestry.
4. **Purge on save without trigger fetching**, accepting that a replica may
   keep purged facts (option 2 of "Purge on save").

**Decided (2026-12-15).** T19 lands as it stands, with no purge guarantee
in production. Option 1, purge records, is the next stage, T19b: each
root's purge decided on every save, a per-root record of the ids it spares,
a record read permitted by `/load`'s reach, `isTopped` checked on purge
conditions; it starts with a proposed change to jinaga-spec#20. (History:
purge records were dropped 2026-12-15 for scalability; see T19b, guarded
reads.)

## T19b: guarded reads and purge on save (2026-12-15)

T19b first tried purge records (below, "Purge records"). They stopped on who
may read a record, and the user dropped them: no per-purged-fact ids, no
per-reader state at the replicator, and holding a hash is never permission.
T19b keeps #20's purge on save, at every replica, the replicator included,
and asks the reads to be **guarded**. The replicator still knows only the
authorization rules, the distribution rules and the purge conditions: no
fact types, roles or arity, so every guarantee is over arbitrary graphs.
The requirements, highest first: (1) convergence, (2) distribution never
sends a detail the reader is not permitted (P, `WithholdsP`), (3) purged
facts are not in feeds apart from triggers, (4) share only what 1 to 3 need.

### The design (`JinagaSpec/Purge.lean`, "Purge on save, and guarded reads")

* **Purge on save** (`savePurged pcs g B`): the batch's new facts added,
  then #20's purge of every root on the store (`Graph.roots`, the facts with
  a trigger; `Graph.purgeRoots`, each root's purge decided on the same
  store). Every replica saves this way.
* **A guarded read** (`Specification.isGuardedRead`, decided by
  `isGuardedRead_iff`): (a) no given is of a root type (a purge condition's
  given type); and for each match `m` of every descendant, the read and its
  child specifications (`Match.isGuardedBy`):
  - (d) a match of a root type carries each purge condition on its type, as
    a negative condition on it (`Match.carriesPurge`);
  - (p) no condition on `m` but a purge condition holds a path condition
    that passes through a root type (`Condition.passesRoot`: a role of
    `PathCondition.innerRoles` whose predecessor type is a root type, at
    any depth). This is jinaga.js's `hasIntermediateType`;
  - (b) either no condition on `m` but a purge condition holds a match of a
    root type at any depth, or `m`'s conditions pass `unitConditionsOk`:
    each is a purge condition, a path condition, or a positive condition
    whose matches pass `unitMatchesOk`. `unitMatchesOk` asks a match of a
    root type to be `isGuardedFlat` (it carries its purge conditions, and
    nothing of a root type, by match or by path, is below it) and any other
    match to pass `unitConditionsOk` in turn. So a root inside a condition
    is admitted only where every condition leading to it, and every
    condition beside those, is positive or a purge condition.

  A *secondary read* is a read given a root (it breaks (a)); it is
  permitted by a distribution rule whose own read is guarded, so the rule
  permits no root with a trigger (the bounded oracle below), with no state
  per reader.
* **Purge conditions**, checked where the policy loads them:
  `PurgeCondition.isShaped` (#20's shape: one given with no conditions, and
  only path conditions; `isShaped_iff`), `PurgeCondition.isTopped` (every
  result lies below one of its facts; `isTopped_iff`) and `isUnchained`
  (no match of a purge condition is of a root type, so no trigger is a
  root; `isUnchained_iff`).
* **The graph hypothesis** `Graph.sparesTriggers`: a root's purge removes
  another root's trigger, or an ancestor of one, only if it removes that
  root too (`sparesTriggers_iff`).

**Why clause (b) is what it is.** A match of a root type written inside a
condition on `m` is reached through `m`'s level, so every excluding feed of
a negative condition in that level sends it, while the nested root's own
guard feed (the purge condition's excluding feed) is cut from `m`'s unit
(`Cut.unit`, `guardTrips`, `Feeds.lean`), where the unit's other negative
conditions hold it back. The screened failures: the clerk's suspension
beside the order's condition (`purge-guard-root-in-positive-condition`,
`purge-guard-root-in-negative-beside-another`), and a negative condition
on a guarded line beside it (`purge-guard-root-beside-root`, found by the
second review: the line condition's excluding feed sends the cancelled
order, and holds back the cancellation's feed).

Three forms were screened, on a nested screen whose generator puts sibling
conditions holding another root (an order, or a line reached by `z`)
beside the order:

| Clause (b) admits a root inside a condition beside | Nested screen | Outcome |
|---|---|---|
| purge, path and positive conditions, and negative conditions that hold a root (the form of 9e3bc06) | 17 failures of 72,297 admitted reads (2,000 seeds of 100) | Unsound (`purge-guard-root-beside-root`) |
| the same, but a negative condition that holds a root only if it is the only condition there that holds one | 0 of 52,963 at 2,000 seeds; 1 of 158,895 at 6,000 | Unsound: the order inside a negative condition under a suspension, beside a positive condition on a guarded line reached by `z`, with the line removed. The line's purge condition, a negative condition of the clerk's unit, holds back the cancellation's feed, while the order's own condition's excluding feed sends it. |
| purge, path and positive conditions only (adopted) | 0 of 97,618 at 6,000 seeds; 0 of 324,941 at 20,000 | Holds |

So `unitConditionsOk` admits no negative condition but a purge condition.
A positive condition on a guarded root beside the order is admitted: the
screen found no failure for it once the order is not inside a negative
condition. The adopted form is screened, not derived in a proof. The
earlier clause, which refused every root inside a condition, is kept as
the first disjunct.

### What holds

| Requirement | Statement | Hypotheses | State |
|---|---|---|---|
| The checks | `isGuardedRead_iff`, `Match.isGuardedBy_iff`, `Match.carriesPurge_iff`, `Match.isGuardedFlat_iff`, `unitMatchesOk_iff`, `unitConditionsOk_iff`, `isRootType_iff`, `PurgeCondition.isShaped_iff`, `namesUp_iff`, `toppedFrom_iff`, `PurgeCondition.isTopped_iff`, `isUnchained_iff`, `Graph.sparesTriggers_iff` | none | Proved (`Proofs/Purge.lean`); ported (`ports/typescript/purge.ts`), each with a negative vector. |
| Trigger delivery | The feeds of a guarded read deliver every trigger of each root they deliver (`deliversTriggers pcs (s.feedsUnder pcs) g env`), on every graph. | `isGuardedRead`; `isUnchained` | Screened, not proved: every purge vector, 40,000 random graphs (`check-feeds guarded 400 100`), and 6,514 more reads with a root inside a condition that (b) admits (`nestedScreen`, of 40,000 drawn), 0 failures. False without (b): 738 of the 33,486 random nested reads `isGuardedRead` refuses, if admitted, and the vectors `purge-guard-root-in-*` and `purge-guard-root-beside-root`. False without `isUnchained`: `purge-trigger-is-root` (a cancellation purged once disputed; the read sends the cancellation, and no feed sends the dispute, whose match is inside a purge condition no read guards). |
| Store | Purge on save gives the same store in every arrival order, and it is `purgeRoots` of every fact saved. | `isShaped` for every purge condition; `sparesTriggers` on the graph of every fact saved | Screened, not proved: 39,876 random runs, 480 of them on graphs where only the weak `sparesTriggers` holds, and every purge vector's three arrival orders, 0 failures. False without `sparesTriggers`: 36 of 124 random runs, `purge-triggers-not-spared` (order 7's purge removes order 1's cancellation and keeps order 1) and the four arrival-order histories of T19. False without `isShaped`, with `sparesTriggers` holding: `shapeHistory` (a cancellation revoked after the purge; store `[0, 1, 2, 4]`, `purgeRoots` `[0, 1, 2, 3, 4]`). Whether `isTopped` is needed is open: the only evidence for it (`purge-condition-not-topped`, T19's history) also breaks `sparesTriggers`, and the screen runs a purge condition that is not topped (an order cancelled and held) with no failure. The same holds of `isUnchained`: the random screens run only unchained purge conditions, and its only evidence (`purge-trigger-is-root`) also breaks `sparesTriggers`, so whether the store needs it is open. |
| Pair convergence | A replica holding what a guarded top-level read `T` delivers, and what a secondary read `S` delivers given each root `T` has returned there, with predecessors and purged on save, reads what the replicator reads: `T`, and `S` given each root `T`'s feeds still deliver. | `T` guarded; `isShaped`; `sparesTriggers`; `purgeSpares` for `T` at every root, and for `S` at every root other than its own given | Screened, not proved: 39,313 random runs (574 sending a fact the purge removes, 401 where only the weak `sparesTriggers` holds), every schedule pair, 0 failures. As for the store, whether `isUnchained` is needed is open: every run's purge conditions are unchained. The screen's replica (`pairFetch`) fetches `S` for every root `T` returns there, without modelling the guarded distribution rule that permits `S`; convergence is required for the roots `T`'s feeds still deliver. |
| Invisibility | Purged facts are not in a guarded read's feeds. | `withholdPChecks` under the purge tags, `purgeSpares` | Proved in T19 (`feedsUnder_purge`, `purge_withheld`); guardedness adds nothing to the statement. |
| Bounded oracle | A guarded read returns no root with a trigger, so a secondary read given a root it permits never shows a purge; and a root it would return but for its triggers has them delivered by its feeds, so a refusal shows nothing the feeds do not already send. | `T` guarded | Screened, not proved: 40,000 and 39,313 random runs, 0 failures. |

**The weak `sparesTriggers`.** The first form asked that no root's purge
remove another root's trigger at all. It excluded every graph where a
nested root and its parent root are both triggered: an order cancelled and
one of its lines removed, where the order's purge removes the line's
removal. The weak form asks it only of the roots the purge keeps. The
nested case is now inside the guarantee: the screen's nested history
(order, line, note, both purge conditions) gives store `[0, 1, 5]`, its
`purgeRoots`, in every arrival order. `check-feeds guarded` counts the
runs where only the weak form holds (480 store runs and 401 pair runs at
400 seeds, inside the totals above). `purge-triggers-not-spared` still
breaks it.

**Trigger delivery needs unchained purge conditions.** While trying to
prove it, a cancellation purged once disputed was found: the cancellation is
then a root, and its dispute a trigger. A guarded read sends the
cancellation (the order's guard feed) and never the dispute, since the
dispute's match is written only inside a purge condition and no read guards
a purge condition. So the statement takes `isUnchained`, checked where the
policy loads its purge conditions (`purge-trigger-is-root`, its negative
vector). There it is needed on its own. For the store and pair convergence
it is screened only, with its need open: the random screens run only
unchained purge conditions, and `purge-trigger-is-root` also breaks
`sparesTriggers`.

**Why trigger delivery is not proved.** The proof needs a guard-feed
lemma: for every feed `F` in `s.feedsUnder pcs` and every binding of `F`
on `g` that binds a match of a root type (at the unit's level, inside an
excluding feed's level, or in a restoration's level), there is the guard's
excluding feed `E = cutAt dep c Q ns ++ level ns` in `feedsUnder` whose
prefix (cut under `.grant purgeCtx`, which can carry grants `F` does not
bind) is satisfied by the binding's restriction and extends to bind the
purge condition's matches. Stating it needs the positions a root-type
match takes in each feed `buildFeeds` emits, a label-renaming lemma for
`purgeForm`'s copy of the purge condition, and that evaluation preserves
the type a match names; `Proofs/DependentWalk.lean`'s `mem_levelFeeds_dep`
and `mem_negFeeds_dep` give the feeds but not the bindings. It is left
open; the screen stays.

**Why invisibility is not checked from the text.** A purge removes every
strict descendant of its root by any role, and the replicator knows no
roles. A guarded read can still reach a purged fact around its root: by a
role it never walks (`purge-untyped-descendant`), by a role that names two
facts (`purge-two-valued-role`), or through another predecessor of the
fact (`purge-line-by-product`). Each is a guarded read whose `purgeSpares`
fails; T19 showed no check on the read's text implies it. So `purgeSpares`
stays a hypothesis on the graph, and pair convergence needs it for `S` at
every root other than its own given, since another root's purge can remove
what `S` reads.

**The secondary read needs the hypothesis at the other roots.** Lines are
roots too (a line is removed), and `S` reads the notes of an order's lines
without guarding the line. Order 4 with line 6 and its note 7, a fetch,
then line 6 removed (8): the replicator purges note 7, no feed of `S`
sends the removal, and the replica keeps the note (`otherRootHistory`,
asserted in `check-feeds purge`; 5 of 81 random runs with `purgeSpares`
for `T` but not for `S` at the other roots).

### Statement mutants refuted (`check-feeds guarded`, 400 seeds of 100)

| Mutant | Refuted on |
|---|---|
| `S` converges given every root `T` ever returned, not only those `T`'s feeds still deliver | 43 of 39,313 runs: the clerk is suspended, then the order cancelled. `T` no longer reaches the order, so no feed sends the cancellation, and the replica keeps the line the replicator purged. |
| The replica's store is the replicator's, cut to the ancestors of what was sent | 126 of 39,313: the same histories, and an order excluded upstream before its cancellation. Reads still agree. |
| The store is `purgeRoots` in every order without `sparesTriggers` | 36 of 124 |
| A root inside any condition is admitted (clause (b) dropped), on the nested reads `isGuardedRead` refuses | 738 of 33,486 |
| An unguarded read hides the purge (the oracle) | 426 of 40,000: the read returns a cancelled order, and the secondary read given it answers differently before and after the purge. |

### What is given up (vectors marked `givenUp`, outside the guarantee)

* **A secondary read given a purged root**, or given a root learned out of
  band (`purge-root-as-given`): its feeds deliver the hold before the purge
  and nothing after.
* **A descendant reached around its root**: the line through its product
  (`purge-line-by-product`), a role the read never walks
  (`purge-untyped-descendant`), a role naming two facts
  (`purge-two-valued-role`).
* **A positive sibling of the purge condition** (`purge-positive-sibling`):
  the purge removes the payment the cancellation's feed joins.
* **Reads that are not guarded**: an unguarded root
  (`purge-unguarded-root`), an order only in a child specification
  (`purge-unguarded-root-in-child`), an order inside a condition beside the
  clerk's suspension (the two `purge-guard-root-in-*`), beside a negative
  condition on a guarded line (`purge-guard-root-beside-root`), or inside a
  negative condition (`purge-in-negative`, whose `purgeSpares` also
  fails), and a path through the order's type (`purge-path-through-root`).
* **Purge conditions and graphs outside the checks**: not topped
  (`purge-condition-not-topped`), not of #20's shape
  (`purge-condition-with-existential`), chained (`purge-trigger-is-root`),
  and a graph that breaks `sparesTriggers` (`purge-triggers-not-spared`).

### Cost

Measured by `lake exe measure-purge` (`MeasurePurge.lean`, committed), as
T19's cost table: each bound read's path-only negative conditions taken as
purge conditions on their match's type. This over-approximates the root
types, so the refusals are an upper bound on what a real policy refuses.
"First-stated" is the check before this round's changes (no path clause,
clause (b) refusing every root inside a condition).

| Corpus | Bound | With purge conditions | Guarded | Guarded once the missing guards are added | Given of a root type (outside) | Refused | First-stated admits | Won back by the narrower (b) |
|---|---|---|---|---|---|---|---|---|
| Established reads | 21 | 19 | 17 | 0 | 0 | 2 | 17 | 0 |
| Probe C | 440 | 144 | 57 | 11 (feeds 36 to 56) | 8 | 68 | 56 | 1 |
| Family probe | 116 | 46 | 2 | 4 (feeds 20 to 26) | 3 | 37 | 2 | 0 |

The path clause newly refuses no read in any corpus. The narrower (b), in
its adopted form, wins back 1 Probe C read (refusals 71 to 68) and nothing
else. The form of 9e3bc06, which also admitted negative conditions that
hold a root, won back 1 established read and 22 Probe C reads (refusals
71 to 40), and was unsound; the established read and 21 of those Probe C
reads hold a root inside, or beside, a negative condition that holds a
root, which the adopted form refuses.
Adding a guard changes the feed keys of every read it is added to, and
adds the purge condition's excluding feed per guarded match.

### jinaga.js and jinaga-server

jinaga.js's `testSpecificationForCompliance` (`src/purge/purgeCompliance.ts`;
`FactManager` runs it before a read, and jinaga-server's router before
`/read` and `/feeds`) checks clause (d) on the top-level matches only, and
refuses a path through a root type, as (p) now does. It admits six purge
vectors that are not guarded reads (`probe.mts purge-guard`, jinaga.js
df939e5): a root as given, a root only in a child specification, and a
root inside a condition (four: the two beside the clerk's suspension,
`purge-guard-root-beside-root` and `purge-in-negative`). `PurgeManager.triggerPurge` purges only
the roots of a saved trigger (T19), not every root on every save. Neither
checks that purge conditions are unchained.

### Open

Proofs of trigger delivery (the guard-feed lemma above), the store, pair
convergence and the oracle; the replicator's policy carrying purge
conditions and the checks at load; whether `isTopped` is needed at all once
`sparesTriggers` holds.

### Purge records (stopped 2026-12-15, dropped)


T19b started from T19's decision: each root's purge decided on every fact
saved, a per-root record of the ids its purge spares, a record read
permitted when the root is within `/load`'s reach for the reader, and
`isTopped` checked on purge conditions. Before stating anything, the stage
screened that permission. It hit the first stop condition: **with the
record read permitted by `/load`'s reach, convergence is false even with
records.** Nothing in the spec changed. The screen (`check-feeds purge`,
asserted; `check-feeds reach seeds n`, random) and the proposed change to
jinaga-spec#20 (drafted for the user, not posted) are the stage's output.

**The smallest counterexample** (`reachSmallest`, three facts, one purge
condition). A reader reads `(o: Order) {l: Line [l->order: Order = o]} => l`
given order 1. The replicator saves order 1 and line 3, and the replica
pages: the page names line 3. The replicator saves cancellation 2, purges
line 3 and records `(1, [2, 1])`. The replica pages again. The page is
empty, so it asks for order 1's record. `Replicator.load`'s reach is
`store.ancestorsOf served` on the current store, and line 3 is gone from
it, so nothing served leads to order 1, and the read is refused. The
replica keeps line 3 and reads it; the replicator reads nothing. This holds
whether or not `Session.refresh` dropped line 3 from the served set: the
reach follows ancestry on the purged store, and the purge removed the only
path from the served fact to its root. T19's argument ("a replica holding a
fact below a root was served that fact by a page, so it can read the root's
record") missed this.

**Screened** (the record design, `saveRecorded` at both ends, each read cut
by production and by cut G under the purge conditions):

| Record read permitted | Served ids | Vector histories (33) and named (8) not converging | Random graphs (1,000) not converging |
|---|---|---|---|
| `/load`'s reach on the current store (T19's proposal) | kept | 9: `purge-root-as-given (triggers last)`, `purge-line-by-product (triggers last)`, `the order a given`, `line by product`, `untyped descendant, every match guarded`, `a trigger purged by another root`, `an ancestor of another root's trigger`, `one purge condition: an ancestor of another order's cancellation`, `reachSmallest` | 47 |
| the same | refreshed | 10: those, and `a positive sibling` | 47 |
| A: also each root whose record a save wrote while the reader's reach on that save's store, before its purge, held it | kept or refreshed | 0 | 0 |
| B: records also keep the ids their purge removed, and the reach goes from a removed id to its root | kept | 0 | 0 |
| B | refreshed | 10, as `/load`'s reach | 47 |
| every root the replica holds (holding the id is permission) | kept or refreshed | 0 | 0 |

"Kept" accumulates the ids every page named and never drops one, the most
permissive reading of `Replicator.load`; "refreshed" is `Session.refresh`,
the ids the pages name now. The random graphs and schedules are
`triggerScreen`'s (`check-feeds reach 20 50`).

**The options, none chosen** (the costs are argued, not measured; history:
purge records were dropped 2026-12-15 for scalability, see guarded reads
above):

1. **A: reach taken before the purge.** The replicator keeps, for each
   record it writes, the readers whose `/load` reach on the store before the
   purge held the root, and lets them read the record. A reader revoked
   before the purge has no reach then, so revocation still holds. Cost:
   per-root reader state, which must outlive a session for a replica that
   is offline when the purge lands; when it may be dropped is open.
2. **B: records keep the ids they removed**, and `Session.refresh` keeps a
   served id that a record removed. Cost: a record grows with every fact
   its purge removes (ids only), and the session's duty for `/load`
   changes.
3. **Holding the root's id is permission.** Converges everywhere screened.
   Cost: anyone who can guess a root's id learns whether it was purged and
   its triggers' ids; T19 rejected it for that reason.
4. **Keep `/load`'s reach**, and give up convergence (requirement 1) for
   reads whose feeds do not carry the trigger (the histories above).

**Never started** (history): the record model, its theorems and its
replicator model. Purge records were dropped 2026-12-15 for scalability;
see guarded reads above. The purge condition shape check, vectors, the port
and the measurements landed with guarded reads.

## The expression record

How many specifications each tier accepts, of those `buildFeeds` accepts
after `reduceGivenConditions`, measured by `scripts/measure-tiers/run.sh` on
2026-12-08 (jinaga.js `df939e5`, jinaga.net `7f2d1cd`). "Docs" is the
documentation of jinaga.js, jinaga.net (its `Documentation` and the skills
under `.claude`) and jinaga-server.

| Corpus | Distinct | `buildFeeds` accepts | T1 accepts | T1 written ≠ canonical | T1 products | Timeouts (all / T1) |
|---|---|---|---|---|---|---|
| jinaga.js test suite | 365 | 362 | 273 | 0 | 0 | 0 / 0 |
| jinaga.net tests | 81 | 75 | 57 | 0 | 0 | 0 / 0 |
| Docs | 29 | 29 | 22 | 0 | 0 | 0 / 0 |
| This repository's vectors, before `vectors/chain/` | 723 | 492 | 195 | 0 | 0 | 2 / 0 |
| This repository's vectors, with `vectors/chain/` | 741 | 510 | 201 | 0 | 0 | 2 / 0 |

**T2**, measured on 2026-12-08 with the final `isPolarChain`, after merging T1's
measurement fixes (jinaga.js
`df939e5`, jinaga.net `7f2d1cd`; the T1 counts are unchanged):

| Corpus | `buildFeeds` accepts | T1 accepts | T2 accepts | T2 adds | T2 written ≠ canonical | T2 products | Timeouts (all / T2) | Refused by clause 3 (T1 / T2) |
|---|---|---|---|---|---|---|---|---|
| jinaga.js test suite | 362 | 273 | 278 | 5 | 0 | 0 | 0 / 0 | 21 / 13 |
| jinaga.net tests | 75 | 57 | 57 | 0 | 0 | 0 | 0 / 0 | 2 / 2 |
| Docs | 29 | 22 | 22 | 0 | 0 | 0 | 0 / 0 | 1 / 0 |
| This repository's vectors, with `vectors/chain/` and `vectors/polar-chain/` | 522 | 201 | 215 | 14 | 0 | 0 | 2 / 0 | 78 / 63 |

What T2 adds in jinaga.js are five reads in `feedBuilderSpec.ts`: three
built with the model (J158, J159, J160: an `Account` whose `Mirror` has no
`Freeze`, beside a negative condition on the account; the cost above), and
two parsed: `item [E {tag}, !E {del}]` (J169) and `e [!E {d [E {y [!E {z}]},
!E {u}]}]` (J182, clause 3' inside a negative condition). In the vectors it
adds eight over T1 outside the T2 vectors (`feeds/candidate-taken-renamed`,
three; `feeds/sibling-conditions-share-a-name`, two;
`feeds/sibling-conditions`; `distinct-labels/nothing-repeated`; and
`chain/negative-and-positive`, T1's own negative vector for clause 3), and
six specifications from five of the twelve `polar-chain/` vectors (`polar-reused-label` counts twice: written, and renamed apart). jinaga.net's tests and the docs gain
nothing: their clause 3 refusals (two in jinaga.net's tests, one in the
docs) are two negative conditions on one match, or are also refused by
clause 1 or 2. On every specification T2 accepts, the feeds cut as written
are the canonical ones and none is a product.

**T4**, measured on 2026-12-08 at the same jinaga.js and jinaga.net commits,
on the specification renamed apart, with T4 containing T2 (clause 3') and
after merging T2's branch (whose vectors the last row now holds). "Sorted ≠
canonical" compares the feeds of `sortPaths` cut as written with
`canonFeeds`, whole; "keys differ" their `readKey`s. On every corpus, every
specification T2 accepts T4 accepts.

| Corpus | `buildFeeds` accepts | T1 accepts | T2 accepts | T4 accepts | Gain over T2 | T4 sorted ≠ canonical | T4 keys differ | T4 products |
|---|---|---|---|---|---|---|---|---|
| jinaga.js test suite | 362 | 273 | 278 | 307 | +29 | 0 | 0 | 0 |
| jinaga.net tests | 75 | 57 | 57 | 61 | +4 | 0 | 0 | 0 |
| Docs | 29 | 22 | 22 | 27 | +5 | 0 | 0 | 0 |
| Vectors, with `chain/`, `polar-chain/` and `context-chain/` | 536 | 201 | 215 | 268 | +53 | 0 | 0 | 0 |

Before T4 held T2's clause 3', it accepted 301, 61, 26 and 252 (of 522
vectors). Of the specifications T4 refuses, by clause (a specification may
break several): jinaga.js 46 clause 1, 2 clause 2, 13 clause 3'; jinaga.net
14, 2, 2; docs 2, 0, 0; vectors 226, 30, 63.

Examples of what T4 adds: jinaga.js `givenSpec.ts`, "should parse multiple
joins" (a match joining two givens); `feeds.md:348`, `:414` and `:702` in
jinaga.js's documentation; jinaga.net `FeedBuilderTest.cs:356` and `:434`,
`GraphSpecificationTest.cs:305`, `SplitSpecificationTest.cs:295`. Of the
specifications T4 refused before it held clause 3', by clause: jinaga.js 46
clause 1, 2 clause 2, 21 clause 3; jinaga.net 14, 2, 2; docs 2, 0, 1. The phase-0 classifier's
"extra joins" relaxation (variant V2, below) accepted 37 more in jinaga.js
and 7 in jinaga.net; V1 accepts 28 and 4 of them.

Rerun after the classifier's gate exemption was scoped to the top level and
its worker responses correlated by sequence number: the T4 counts are
unchanged (301, 61, 26, 252), and `established/read-restorable-twelve` is
recorded as a timeout, its products unknown, not with another
specification's result. With clause 3' folded in (the measurement above),
phase-0 "extra" refuses 6 of T4's 34 gains over T1 in jinaga.js, none of its
4 in jinaga.net's tests, 1 of its 5 in the docs and 17 of its 67 in the
vectors; all but one of them only by clause 3, because "extra" keeps T1's
one existential condition per match and T4 takes T2's one of each polarity.
The one other is a vector: `inverse/random-5.json` is a T4 gain that phase-0 "extra" refuses as a
second join within the level (`C1:second-join-in-level/key-gate(top)`). The
classifier mislabels it: its last match has two path conditions, both to the
match before it (`u3 = u2->y->x` and `u3 = u2`), and the classifier counts
any path condition after the first that does not reach the context as a
second join, even one to the same match. It has no existential condition, so
it is not a key-gate shape; `isContextChain` accepts it by clause 1, and T4's
theorems cover it (its feeds, sorted and cut as written, are the canonical
ones, and it has no product feed).

**T5**, measured on 2026-12-09 on the corpora T4 was measured on (the same
captures of jinaga.js `df939e5`, jinaga.net `7f2d1cd` and the docs) and on
this repository's vectors at T5's branch, which add ten `context-chain/`
vectors. Renamed apart, as the client checks it. "Keys ≠ canonical" counts
the specifications whose feeds cut as written ask for a different `readKey`
set than `canonFeeds`; "feed products" and "level products" count a written
feed or a level that is not joined. Every specification T4 accepts, T5
accepts.

| Corpus | `buildFeeds` accepts | T4 accepts | T5 accepts | Gain over T4 | T5 keys ≠ canonical | T5 feed products | T5 level products | Timeouts (T5) |
|---|---|---|---|---|---|---|---|---|
| jinaga.js test suite | 362 | 307 | 316 | +9 | 4 | 0 | 0 | 0 |
| jinaga.net tests | 75 | 61 | 61 | 0 | 0 | 0 | 0 | 0 |
| Docs | 29 | 27 | 27 | 0 | 0 | 0 | 0 | 0 |
| Vectors, with T5's `context-chain/` | 559 | 271 | 329 | +58 | 31 | 0 | 0 | 1 |

T5 refuses, by clause: jinaga.js 46 clause 1, 2 clause 2; jinaga.net 14, 2;
docs 2, 0; vectors 229, 30. The jinaga.js gains are J112 (`specificationValidationSpec.ts`, "lets
sibling existential conditions reuse a name"), six reads in
`feedBuilderSpec.ts` (J161, J162, J170, J178 to J180), J193 (`feedBuilderSpec.ts`,
"feed generator should produce re-parseable, invertible feeds when a match
mixes positive and negative existentials") and J290 (`purgeConditionSpec.ts`,
"should handle multiple purge conditions correctly"). Four of them, J112,
J162, J170 and J193, ask for other keys than the canonical feeds when cut as
written. The vectors' timeout is `established/read-restorable-twelve`, a T5 gain
whose feed facts ran out of the time budget: counted as accepted, its
products unknown. jinaga.net's tests and the docs gain nothing: their clause 3
refusals are also refused by clause 1 or 2.

**T6**'s record (accepted, gains, keys, products, excess and refusals by
place, on the same corpora) is in its section above.

The final `isChain` accepts exactly the specifications the phase-0
classifier's strict tier (variant A, at most one existential condition per
match) accepted on jinaga.js, jinaga.net's tests, the docs and the vectors
before `vectors/chain/`: adding the path-first and non-empty requirements
moved no number. On `vectors/chain/` the two differ only on
`path-not-first` and `empty-existential`, which the phase-0 classifier
accepts and `isChain` refuses.

Whether `buildFeeds` accepts a specification is decided outside the
per-specification time budget, so the accepted counts no longer depend on
the machine's speed: a specification whose feed facts (product-free,
bridged, written against canonical keys) run out of time still counts as
accepted, and is listed under timeouts, its agreement and products unknown.
The phase-0 run, and the first version of this record, dropped the timed-out
ones: hence 489 accepted vectors there against 492 here (the issue's 491 was
another run). The two timeouts are `established/read-restorable-twelve` and
`normal-form/cycle-family-4`; neither is a chain. The port's `buildFeeds`
renames apart before it builds, which is the client's path, so on
`reused-label` the measurement finds the feeds agree.

**Why T1 refuses**, by clause, over the specifications `buildFeeds` accepts
(a specification can break more than one):

| Corpus | Clause 1 (joins before) | Clause 2 (names only host) | Clause 3 (one existential) |
|---|---|---|---|
| jinaga.js | 75 | 31 | 21 |
| jinaga.net tests | 18 | 7 | 2 |
| Docs | 7 | 2 | 1 |
| Vectors (with `chain/`) | 265 | 62 | 66 |

**The phase-0 refusal reasons**, finer than the clauses (from the phase-0
classifier, the strict tier, variant A; counts are specifications):

| Reason | jinaga.js | jinaga.net tests | Docs |
|---|---|---|---|
| C2: a negative condition names a given or an enclosing unknown | 20 | 5 | 1 |
| C1: the first match also joins a given or the context | 19 | 1 | 4 |
| C1: an existential condition's first match joins a given | 17 | 1 | 1 |
| C1: an existential condition's first match also joins a given or the context | 12 | 4 | 2 |
| C3: several negative conditions | 11 | 2 | 0 |
| C2: a positive condition names a given or an enclosing unknown | 11 | 0 | 1 |
| C1: a later match also joins a given or the context | 10 | 4 | 0 |
| C3: a positive and a negative condition | 8 | 0 | 1 |
| C1: a child's first match joins a given | 6 | 1 | 1 |
| C1: a match joins an earlier match, not the one before it | 6 | 7 | 0 |
| C1: a top-level match joins a given, not the one before it | 5 | 2 | 0 |
| C1: a child's first match also joins a given or the context | 3 | 0 | 0 |
| C1: a child's later match also joins a given or the context | 2 | 0 | 0 |
| C2: a negative condition names an earlier match | 2 | 2 | 0 |
| C1: an existential condition's first match has a second path condition within its level | 2 | 2 | 0 |
| C3: several negative conditions and a positive one | 2 | 0 | 0 |
| C1: an existential condition's first match joins the context | 2 | 0 | 0 |
| C1: an existential condition's later match also joins a given or the context | 1 | 1 | 0 |

**Which later stage alone accepts what T1 refuses** (phase-0 relaxations;
"none" means no single relaxation does, "all" that only all of them
together do):

| Corpus | Extra joins (T4) | Several negatives (T5) | Forks (T6) | Gate (T3) | Positives (T2) or several negatives (T5) | All | None |
|---|---|---|---|---|---|---|---|
| jinaga.js | 37 | 9 | 6 | 0 | 5 | 2 | 30 |
| jinaga.net tests | 7 | 0 | 3 | 0 | 0 | 2 | 6 |
| Docs | 4 | 0 | 0 | 0 | 0 | 1 | 2 |

The gate relaxation exempts only the top-level match right after the gate,
as the issue's stage 3 defines it. An earlier version of the classifier
also exempted every nested level that sees the gate among its enclosing
unknowns, and so accepted 8 jinaga.js specifications whose child or
existential condition joins the given directly (all 8 of them products to
`isProductFree`); with the exemption scoped, the gate alone admits none of
the jinaga.js specifications T1 refuses: those 8, and 2 that only all the
relaxations together accepted, move to "none". Whether a nested level may join `g` when `g`
aliases the gate is stage 3's decision, not the classifier's.

### The third tier

Measured by `scripts/measure-tiers/run.sh` on 2026-12-08 (jinaga.js
`df939e5`, jinaga.net `7f2d1cd`), after the T1 branch's scoped gate
exemption; T3 is `gateChainErrors`, so it reads the specification through
the gate, not renamed, as T1's row reads the reduction. "With conditions"
counts the specifications with a condition on a given that `buildFeeds`
accepts after the reduction.

| Corpus | `buildFeeds` accepts | T1 accepts | T3 accepts | T3 written ≠ canonical | T3 products | With conditions | T3 accepts of them |
|---|---|---|---|---|---|---|---|
| jinaga.js test suite | 362 | 273 | 281 | 0 | 0 | 10 | 8 |
| jinaga.net tests | 75 | 57 | 57 | 0 | 0 | 0 | 0 |
| Docs | 29 | 22 | 22 | 0 | 0 | 0 | 0 |
| This repository's vectors, with `vectors/gate/` | 525 | 208 | 215 | 0 | 0 | 9 | 7 |

What T3 buys in jinaga.js's suite is +8, all one-match existence checks on
the given (`given [cond] {} => given`): no match, the given projected,
products and feed differences none. A chain after the gate appears only in
this repository's vectors. They are the gates of
`storageConformanceInterleavingSpec.ts` (an office not closed, or closed;
closed and not reopened, a condition nested inside the condition's one
match), `givenSpec.ts`, `givenConditionsSpec.ts` and `specificationSpec.ts`.
No application corpus here writes a
condition on a given (jinaga.net's tests and the docs have none), so T3 adds
nothing there. The phase-0 classifier's gate exemption, scoped to the match
after the gate, accepts none of the 8: their conditions' first matches join
the given directly, which only naming the gate turns into a join.

What T3 refuses among the specifications with conditions: two conditions on
one given (`storageConformanceInterleavingSpec.ts`, an office closed and
without a president: clause 3, for T5), a condition on one given that names
another (clause 2: an office of the company that is this office, for T4),
and the vectors' `given-condition-two`, `given-conditions-on-two-givens`.
A condition on one given and a match on another (`disconnectedSpec.ts`,
`inverse/given-condition-gained`) is not accepted by `buildFeeds` at all.

Cost: the gate adds a match with no fan-out (`gate_binds_given`); every
other cost is T1's. The client pays one label substitution per read.

The tooling is committed under `scripts/measure-tiers/`. It reads the
checkouts from `JINAGA_JS`, `JINAGA_NET` and `JINAGA_SERVER` (siblings of
this repository by default), runs jinaga.js's test suite once with a hook
that records every specification it builds, extracts the specifications
written in the other repositories' tests and documentation with jinaga.js's
parser, and measures each with the TypeScript port. It is not part of
`scripts/verify.sh`. `vectors/established/read-restorable-twelve.json`
exceeds the per-specification time budget for `readKey`, so its agreement
is not measured (one of the two timeouts on the vectors).
