# What the spike found

Each item says how it was established. Items marked *open* are questions the
spike raised and did not answer.

## The theorem needs its hypotheses

`split_correct` assumes `WellFormed`: labels are in scope, every declared label
is new and not reserved, and the projection names declared labels. Two
experiments show these are necessary, not just convenient.

- **Shadowing.** `lake exe check 1 duplicates` (a mode removed with the
  randomized checks, jinaga-spec#106) let the random generator reuse
  label names. The split then disagrees with the whole specification in about 630
  of 30,000 checks. With well-formed specifications it disagrees in none, across
  many seeds.
- **A pivot that joins itself.** `splitPaths_correct` was first stated without
  saying that a pivot's path condition never names the pivot's own unknown. An
  agent proving it found the statement false, with a one-fact counterexample
  that I reproduced (the original condition holds, the split's head has no
  solution). The original reads the pivot bound to a fact. The head runs before
  it is bound. The scope rule excludes this shape, and the proof takes the
  exclusion as a lemma (`pivot_paths_ne`). The parser agrees: it looks up a
  path's joined label among the labels already in scope, which do not include the
  match's own unknown.

The parser enforces scoping and no-shadowing, but **not** that the projection
names a defined label. A specification with an undefined projection label parses,
passes `validateSpecification`, and is split into a tail that projects that
label. The traced consequences are in `contracts.md`; the fix is to check at the
boundary, which `jinaga.js` now does.

Scope is lexical, so two sibling existential conditions may declare the same
name. The parser agrees: it discards a nested match's labels when the condition
ends.

## Reserving a namespace beats enumerating declarations

The split needs labels that nothing declares. The first design found them by
searching every place a label can be declared. That enumeration was already
wrong twice: `jinaga.js` missed a given's existential conditions until a review
caught it, and the .NET version searches only top-level names, so a label inside
an existential condition can collide.

The redesign removes the search. A label that begins with `__` is reserved: the
boundary rejects a specification that declares one, and the split names the fact
its head walks to for the `i`th path condition `__s<i>`. A collision is then
impossible however many declaration sites the language grows. The check gained
one conjunct, and the proof lost a pigeonhole argument and every
"declared anywhere" lemma.

## What the definitions no longer need

Working from the theorem, each piece of special-case code was asked whether the
theorem needs it. Four went.

| removed | why it was unnecessary |
|---|---|
| The search for a fresh label, and the four functions that enumerate declared labels. | Reserved labels. |
| `head: undefined` when the pivot is the first match and walks no predecessor. | A head with no matches is a head. The split is total, and the theorem has one case fewer. |
| The derivation of the head's givens. | The head is given every given. |
| "Labels used but not defined" as the tail's givens. | The tail is given the labels in scope at the pivot that it uses. With no label declared twice, nothing needs subtracting, and a nested specification's own labels are harmless in the used set. |

In `jinaga.js`, the split went from 226 lines to 91, and `src` shrank by 131
lines net (76 added, 207 removed). In the spec, `Split.lean` went from 179 lines
to 131, and the executable check from 74 lines to 50 (one traversal instead of
two).

The removal of `head: undefined` is a behavior change. A rule whose first match
seeks successors of the given used to throw `AuthorizationRuleError` on every
write. It now evaluates, and admits nobody on a live write for the same reason
the `Link` rule in `jinaga.js#297` does: the given is the fact under
authorization, which is not yet in the store. When the given is readable, as in
`getAuthorizedPopulation`, it names the owner. Whether such a rule should be
refused when it is written is a separate question from whether the split is
defined for it.

## Results are equal as sets

The split enumerates the head's split labels before the pivot, so it visits
solutions in a different order, and with multi-valued predecessor roles it can
find one solution by more than one route. The theorem says the same results, not
the same list. Authorization asks only whether the user is among them, so sets
suffice. Anything that counts or orders results would need a stronger statement.

## A vector should exercise one thing

The first version of one vector failed against the earlier layers of the three
stacked pull requests for a reason unrelated to the issue it was written for: its
pivot had two path conditions, which is a different issue's shape. It tangled two
mechanisms in one case, and is now two vectors.

## Smaller observations

- `describeSpecification` sorts a composite projection's components in place
  (`description.ts`, `projection.components.sort`). Describing a specification
  reorders it. Reproduced, and filed against `jinaga.js`.
- `specificationIsNotDeterministic` widened when it was derived from
  `matchIsDeterministic`, and nothing reads it now. Filed against `jinaga.js`.
- A vector-freshness check in `scripts/verify.sh` could not fail (`diff ... &&
  echo` does not trip `set -e`). It now does, and the check is shown to fail on a
  corrupted vector.

## The store is a graph with the given retyped, not a second semantics

`Split.evaluate` runs the head and the tail over the *same* graph, so it cannot
see either consequence of a rule running before its own fact is saved: that the
fact is absent from the store, and that it must still be reachable by walking
predecessors from it. Modelling this with a second, store-shaped semantics
would have meant re-proving locality and the pivot step against it. Instead
`Graph.authGraph store f := store ++ [{ f with type := batchType }]` reuses
`Split.evaluate` and `split_correct` unchanged: it is one call of `evaluate` on
one graph, just built to make the two consequences true by construction.

The reserved batch type is the whole trick. `Graph.step` looks a start fact up
by id, so a walk that starts at `f` (because some label is already bound to it)
still reaches its predecessors — the graph must hold `f` for that. But
`evalMatches` filters every candidate by type before it ever binds one, and no
ordinary type is the batch type, so `f` can never be *bound* to a fresh
unknown — the graph must hide `f` from that. Retyping the one fact gets both
for free: present to a walk that already knows where it starts, invisible to a
scan that does not.

`store_denies` and `store_correct` (`JinagaSpec/Proofs/Store.lean`) show
`tailReadsGiven` is exactly the boundary. The harder direction,
`store_correct`, needed one more fact that was not free: a walk of at least one
step, whether it starts at `f` or at a fact already in the store, never lands
outside a closed store. Without it, `f` could in principle be reached by a
walk two hops from the given, `authGraph`'s retyping would not stop that, and
a split label bound to `f` would leak into a tail given that the store cannot
resolve. The empirical check (`checkStoreSpec` in `Check.lean`) agreed on every
graph across three seeds before the proof was attempted, and the mutation
check (dropping the absent-given rule from `evaluateStore`) is caught on a
genuine but small minority of `tailReadsGiven` specifications — most such
walks fail on their own once the given is retyped, and the guard's real work is
catching the rule's given passed straight through to the tail's projection.

## Hoisting: polarity is not parity

Formulation D of #231 is fixed by hoisting a tail condition that walks
predecessors of the given, inside a *positive* existential, into the head
(`JinagaSpec/Hoist.lean`). The first version of the rule toggled polarity on
every existential, positive or negative, on the theory that two negative
existentials cancel: an existential over a union is the union of the
existentials (positive case), and negating that twice returns a union again.

`lake exe check` disproves this at one level of nesting deeper than the
single-negation counterexample already known. With a given `p1` whose role `x`
is multi-valued (`{20, 21}`), two candidates for an outer match `e1` (`e1A`,
`e1B`), and two candidates for a doubly-nested match `e2` (`e2A` witnessing
`e1A` only at the value `20`, `e2B` witnessing `e1B` only at `21`), the whole
specification's pivot `s1` has a solution: *for every* `e1` candidate, *some*
value of `x` rescues it (`∀e1 ∃x`). Naive-parity hoisting computes the
opposite quantifier order: it picks *one* value of `x` for the whole head and
unions the tail's evaluation over that one value afterward (`∃x ∀e1`), which
is strictly stronger and is empty here, because no single value rescues both
`e1A` and `e1B` at once. The bug needs two matches at the *same* nesting depth
each satisfiable only by a *different* value the hoisted condition could take,
which needs depth two to set up — one match to vary over, one to be hoisted
out of a second, nested negation — so it does not show up at the depth the
single-negation counterexample already exercises.

The fix makes polarity monotone instead of alternating: a negative
existential's matches are negative regardless of the polarity outside them,
and nothing nested inside a negative existential ever recovers positive
polarity, however many further existentials, positive or negative, it passes
through. `hoistConditionNaiveParity` (the disproved rule) is kept as a
permanent mutation check alongside `hoistConditionNoPolarity` (the original,
single-negation one): across ten random seeds, the naive-parity mutant
disagreed on 0–2 of 3,480 checks per seed (rarer than the single-negation
mutant's failures, because it needs the deeper shape above), and the fixed
`hoist` disagreed on none, over the same specifications and the two
handcrafted counterexamples. This is the same shape of finding as the
shadowing experiment above: a plausible-sounding rule, refuted by the
randomized check before it reached a proof.

## Hoisting: the general proof, and why it did not need `splitPaths`' numbering

`hoist_correct` is now proved for every well-formed specification, with no
hypothesis beyond `WellFormed s` — the same shape as `split_correct`. An
earlier pass at this proof (recorded in an earlier revision of this file)
tried to reduce `hoist_correct` to `split_correct` by showing the two
algorithms compute the same split, up to `splitPaths`' numbering. That attempt
stalled on a real obstacle: `hoist`'s split-label counter only advances when a
condition is actually hoisted, while `splitPaths`' advances once per top-level
path condition regardless, so the two numberings only coincide when every one
of the pivot's own top-level conditions is eligible — not the general case,
and not formulation D, where the eligible condition is *not* at the pivot's
own top level at all.

The proof that landed does not go through `splitPaths` or `splitBeforeFirstSuccessor`
at all. It generalizes the two lemmas underneath `split_correct` directly, to
the whole tree instead of the pivot's own flat condition list:

- `Locality.lean`'s environment-agreement argument (two environments agreeing
  on a scope give solutions agreeing on that scope, plus what the matches
  declare) generalizes to `hoistMatches`/`hoistConditions`/`hoistCondition`'s
  own recursion, carrying the same agreement through however many nested
  existentials.
- `SplitPaths.lean`'s swap (a hoisted path condition, and the head match that
  witnesses it, say the same thing) generalizes to a condition at any depth,
  using the *same* commutation argument at every level: a hoisted label is
  bound in the head, so it is existentially quantified outside every
  quantifier of the tail; existentials commute with existentials, so pulling
  the walk out through positive existentials preserves meaning, and a
  negative existential is a universal an existential cannot be pulled through
  — exactly the boundary `hoistCondition`'s monotone polarity already draws
  (`Hoisting: polarity is not parity`, above).

The two combine into one mutual induction
(`hoistMatches_correct`/`hoistConditions_correct`/`hoistCondition_correct`,
`Proofs/Hoist.lean`) mirroring `hoistMatches`/`hoistConditions`/`hoistCondition`'s
own recursive structure: at each step, hoisting a match list is a genuine
transformation (not just "a different but agreeing environment", the way
`evalMatches_agree` treats it), so the induction is stated as a full `↔` over
an explicit projection `(L, r)` — mirroring `pivot_step`'s own top-level
shape — rather than the one-directional "original implies hoisted" form a
first attempt reaches for; degenerating `L` to `[]` is what lets a nested
existential's own emptiness check reuse the very same theorem, rather than
needing a second, weaker lemma just for that case. `hoist_step` and
`hoist_correct` then assemble exactly as `pivot_step` and `split_correct` do,
using a generalized `tail_scoped` (`hoist_tail_scoped`) built on
`hoistMatches_scoped` in place of `splitPaths_names`.

The store boundary theorems carry over the same way: `store_denies_hoist` and
`store_correct_hoist` (`Proofs/Store.lean`) are `store_denies`/`store_correct`
with `hoist` in place of `splitBeforeFirstSuccessor`, reusing every
graph-agnostic lemma (`walk_authGraph_eq`, `ordinary_binds_store`,
`evalMatches_authGraph_agree`, `safeAt_before`) unchanged, and replacing only
the two facts that were `splitPaths`-shaped: `given_notin_headMatchList` (now
`given_notin_headMatchList_hoist`, using `hoistMatches_reserved` instead of
`splitPaths_names`) and `splitPaths_head_binds_store` (now
`hoistMatches_head_binds_store`, the same one-step-of-the-walk argument,
generalized to `hoistMatches`'s recursion the same way `hoist_step` generalizes
`pivot_step`). `OrdinaryTypes` survives hoisting outright
(`hoistMatches_ordinaryTypes`): hoisting only ever rewrites conditions, never
a match's own unknown or its type.

All sixteen named cases, and thousands of random specifications, pass the
randomized check, and now also the proof.

## Hoisting becomes the split

The spec once had two algorithms: `splitBeforeFirstSuccessor`, confined to the
pivot's own path conditions, and `hoist`, reaching any depth, kept and proved
separately (`hoist_correct`, `store_denies_hoist`, `store_correct_hoist`) once
the general proof above landed. `jinaga.js` ports `hoist` as its own
`splitBeforeFirstSuccessor` (jinaga/jinaga.js#325), so the spec had one
algorithm and two names for it. Adopting `hoist` as *the* split collapses that:
`hoist` is renamed `splitBeforeFirstSuccessor`, and `hoist_correct`,
`store_denies_hoist`, `store_correct_hoist` are renamed `split_correct`,
`store_denies`, `store_correct`. The narrower, pivot-only split
(`splitPaths`, `splitAt`, `tailMatchesAt`, `pivot_step`, `tail_scoped`, and the
theorems stated only for them) is deleted, along with `pathsOf`/`existentialsOf`
and everything that existed only to separate a match's path conditions from
its existential ones for that split's benefit; `hoistMatches`/`hoistConditions`/
`hoistCondition` keep their names, since they still do the same hoisting
regardless of what the outer driver is called.

This changes what the split does, not just what it is called: formulation D of
jinaga/jinaga.js#231 is admitted (`tailReadsGiven` is `false` for it), because
the walk to the parent's workspace now moves out of its enclosing positive
existential and into the head. And a split label's number no longer counts the
pivot's own top-level path conditions; it counts the walks actually hoisted, at
any depth, in the order `hoistMatches`/`hoistConditions`/`hoistCondition`
visits them — the same reason the general proof above did not need
`splitPaths`' numbering to begin with.

## Maintaining a result needs only covering candidates

`maintain_correct` (jinaga/jinaga-spec#6) takes no hypothesis about the
specification or the facts: a held set re-checked on candidates that cover each
step's change equals `evaluate` after every insertion. `lake exe check` ran it
over about 6,850 random batches of one to three facts per seed (seeds 1–3) with
no failure, until that randomized mode was removed (jinaga-spec#106), and a
mutant that drops one changed row from the candidates was caught on every
specification whose sample graphs had a change.

`evaluate_perm` does need one hypothesis: an id names at most one fact
(`Graph.IdsUnique`). Two facts with the same id and different content resolve
differently depending on which comes first. Content addressing gives this
of facts whose ids are their hashes, but nothing in the model did until
jinaga-spec#101: a save accepted a batch giving one id to two facts (see
"A policy is validated when it is loaded"). The
theorem is stated more generally as `evaluate_congr`, for graphs holding the
same facts with any repetition, because a replica that receives a fact twice
holds it twice, and #9's `converge` needs exactly that.

## Inversion, measured before anything is proved about it

`JinagaSpec/Inverse.lean` ports `invertSpecification` from jinaga.js at
`4ebbb27`, including its known defect at `inverse.ts:505`.
`ports/typescript/inverse-diff.ts` checks that the port's inverses equal
jinaga.js's, as text, on 400 random specifications per seed. They agree on
every one across five seeds, refusals included, about 1,000 inverses per seed.
`lake exe check-inverse` then measures them against law L4 (every result gained
is reported by an "add" inverse, every result lost by a "remove" inverse) on
random graphs and a fresh fact.

**jinaga.js's inverses miss changes, from one cause.** Per seed of about 1,500
specifications, a few lost results go unreported, and occasionally a gained
one. Every miss inspected has the same cause: an inverse evaluates, on the new
graph, a condition that held only on the old one. That happens at every level of
the chain from the result down to the fact whose solution was *lost*.

- `exists { notExists }` (jinaga/jinaga.js#338): retiring the only current
  mirror loses the account, but the inverse requires the mirror's `notExists`
  on the new graph, where it is false.
- Two sibling `notExists` conditions that one fact falsifies together. Each
  inverse removes its own condition and keeps the other, which the same fact
  has just falsified. This is new. It is reproduced in jinaga.js itself: `watch`
  reports the row added and never removed, while a query returns nothing.
- At depth 3 it shows as a missed *gain*: `notExists { notExists { exists } }`.
  The new fact makes the innermost `exists` true, which removes the middle
  solution, which adds the result. The inverse's operation is "add", but the
  middle level lost its solution, and its `notExists` is false on the new graph.

**#338's proposed fix is not enough.** It keeps the enclosing conditions as
written for "add" and negates them for "remove", decided by the inverse's final
operation. Built directly from the specification and measured the same way, it
still misses a few results per seed, and it misses the sibling case. Which
conditions an inverse may keep depends on the direction of each level, not on
the final operation.

**The coarse rule misses nothing.** At each level of the chain that *lost* its
solution, drop that level's existential conditions; at each level that gained,
keep them, except the condition the chain passes through. Path conditions are
kept everywhere: a lost solution never binds the new fact, and a walk from any
other fact is the same on the old graph and the new. It missed no change across
eight seeds, about 12,000 specifications. Its candidates are a superset, which a
re-checking stream (#6) does not mind. This is the rule `candidates_complete`
will be proved for.

**Soundness, for a stream that trusts its inverses.** jinaga.js's "remove"
inverses report about 16 results per seed that the graph still has (#338's
second symptom). No "add" reports a result the graph lacks. A re-checking
stream needs neither.

**`shakeTree` refuses well-formed specifications.** About 8% of random
well-formed specifications (126 of 1,516 on seed 1) pass the connectivity check
and are then refused by `shakeTree` as "not connected to the rest of the graph".
In each one a given is joined only from inside an existential condition. The
connectivity check counts that join and `shakeTree` does not. One of the named
cases is refused this way: `(p1: Post, p2: Jinaga.User)` with
`!E { u3: Ban [u3->user = p2] }`, so jinaga.js cannot subscribe to it.
jinaga/jinaga.js#141 is the open proposal to handle it. (The other refusals,
about 250 per seed, are disconnected specifications from the generator, which
jinaga.js is right to refuse.)

**The loop that once ran forever cannot.** `shakeTree_bound`
(`Proofs/Inverse.lean`): the loop that moves a match without a path condition to
the bottom (jinaga/jinaga.js#132) returns to its first match within the length
of the suffix it rotates, for every input, so it runs at most that many times.
What it does on return is refuse, which is the refusal above.
`relocateConditions` visits each match once and moves conditions only forward.

**Smaller observations.** `simplifyMatch` checks whether a simplified
existential condition still expects a successor of the given; none can, so the
branch is dead. The mutant that re-notifies a fact already in the store is
caught on only about 1% of specifications: it shows only when a skipped
successor condition matters on a small random graph.

## The proven inverse

`candidates_complete` (`Proofs/Candidates.lean`): for a well-formed
specification and a fresh fact, the results of `inverses s`, evaluated on the
new graph, include every result the fact adds or removes. `stream_correct`
composes it with `maintain_correct`: a stream that re-checks those candidates
after each insertion holds exactly the specification's results on the
replica's graph. Both depend only on the standard axioms. Both now hold for
a batch of facts, of which a single fact is the case `[f]` (next section).

What the proof needed, and did not:

- **Freshness is two facts, not three.** `f`'s id is new to the graph, and no
  fact of the graph points to it. Nothing about `f`'s own predecessors is used.
  This is the only place the graph matters (`Proofs/Fresh.lean`).
- **`WellFormed` is used once, for the reserved label.** Each inverse is given
  the subscription's givens and `f` under `__f`, and the proof needs no label of
  the specification to be `__f`. The scoping and naming rules that the split
  needed for its own reasons are otherwise unused.
- **No operation.** The inverses do not say "add" or "remove". They only have to
  be complete, because the stream re-checks every candidate (#6). This removes
  the polarity bookkeeping that #338's defect lived in.
- **Reordering is for speed, and it checks itself.** An inverse as built keeps
  the original specification's nesting and order. That is enough for
  correctness, but read from the givens a pin inside an existential condition
  is checked once per row of the collection. `reorderOrSelf` (`Reorder.lean`)
  flattens the existential conditions the path passes through and orders the
  matches from `__f`. It then checks its own result (`arranges`): the same
  unknowns, each bound once, the same conditions (each possibly reversed or
  moved), every label bound before use. If the check fails, it keeps the
  inverse as it was. `reorderOrSelf_correct` holds with no hypothesis, because
  the proof is about the check, not the search that produced the order: a list
  of matches is a conjunction, so any well-scoped arrangement of the same
  conditions has the same solutions. On random specifications every reordered
  inverse starts at the new fact and every match is reached by a path
  condition from something bound, and the results never change.
- **Known givens make jinaga/jinaga.js#141 go away.** The reordering binds the
  givens throughout, so a given joined only through an existential condition
  is never a problem. jinaga.js refuses those specifications only because its
  inverses must reach every given from the new fact alone.

## A label reused after an existential condition captures it

The parser scopes an existential condition's labels to the condition, so a
later match may declare the same name. jinaga.js's inverse concatenates the
outer and inner matches and looks labels up by name. The later match comes
first in that list, so it captures the lookup, and the inverse misses changes
(jinaga/jinaga.js#343, reproduced in jinaga.js itself). The capture is not the
whole cause: in jinaga.js 6.17.2, `invertSpecification` still misses
`reused-label`'s lost result after its labels are renamed apart
(`withDistinctLabels`, "Renaming reused labels", below). `check-inverse`
generates such names. With them, jinaga.js's inverses also report results that
are not there.

`candidates` is immune, because an inverse keeps its nesting. The reordering
is not: flattening would bind the two labels in one list. Rather than rename,
which would need its own proof, the self-check rejects the flattened list when
a name repeats, and the inverse is kept unordered: correct, and as slow as an
unordered inverse. With reused names in the generator, about 6% of inverses
fall back; without them, none do. After renaming on entry
(`withDistinctLabels`, "Renaming reused labels", below), the inverses declare
each label once in each descendant (`inverses_distinct`), so a lifted label
repeats no other; `check-inverse`, which does not rename, has not re-measured
the fallbacks.

`check-inverse` measures `candidates` itself, not a copy of the rule: it misses
no change.

## A batch is read on the graph that holds it all (#11)

A replica saves a batch, then notifies each saved fact against the graph that
holds the whole batch (`ObservableSource.notify` in jinaga.js). So a fact's
inverses are read on `g ++ B`, never on `g ++ pre ++ [f]`, and within the
batch a fact may already have successors. The question was whether reading
there still finds every change, and if not, what a stream may conclude.

**Every change is a candidate (question 1).** `lake exe check-inverse` draws,
for each of about 1,500 specifications per seed, 40 graphs and a batch of one
to four fresh facts, each pointing into the graph or at facts of the batch made
before it, listed in a random order. It compares the net change, from `g` to
`g ++ B`, with `candidates s env g B`, every fact's inverses read on `g ++ B`:

| seed | batches | with facts naming each other | results changed | missed by `candidates` | changed with no candidate | mutant "read each fact alone" misses |
|---|---|---|---|---|---|---|
| 1 | 60,640 | 21,212 | 3,063 | 0 | 0 | 140 |
| 2 | 60,640 | 20,812 | 3,044 | 0 | 0 | 167 |
| 3 | 60,640 | 20,881 | 3,454 | 0 | 0 | 162 |
| 4 | 60,640 | 21,074 | 2,501 | 0 | 0 | 136 |
| 5 | 60,640 | 20,993 | 2,561 | 0 | 0 | 114 |
| 6 | 60,640 | 21,064 | 3,200 | 0 | 0 | 158 |
| 7 | 60,640 | 21,205 | 3,216 | 0 | 0 | 152 |
| 8 | 60,640 | 20,896 | 3,478 | 0 | 0 | 208 |

So there is no counterexample to record. Question 2's weaker shapes are not
needed: triggering follows from coverage, and no change to the inverses is
needed. The mutant reads each fact's inverses on `g` and that fact alone. It
misses changes on every seed, so the check would see a read on the wrong
graph. `batch-exists-together` is the smallest such case: an account and its
mirror arrive together, and neither fact's inverses find the account on a
graph without the other.

**The proof is the single-fact proof, read for a batch.** The walk from a
changed result down to a new fact never needed `f` to be the last fact. It
stops at the *first* fact of `B` it meets. Above that point every bound fact is
old, so the walks the proof compares start outside `B`, and those are the same
on `g` and `g ++ B`. The proof also learns which fact to pin only when it
reaches it. So it reads each level with the pin unbound, and binds it on the
way back up, which is sound because the specification never mentions `__f`
(`AgreeOff`). That lemma group is the only new reasoning; the rest of
`Proofs/Candidates.lean` changed `[f]` to `B`.

**The hypothesis is weaker than the issue proposed.** `Fresh g B` asks only
that no fact of `g` has the id of a fact of `B`, or points to one. It says
nothing about order within the batch: no topological order is needed. That
matters because jinaga.js discards the batch's order (jinaga/jinaga.js#248).
The issue's hypothesis, fresh in some topological order, implies it.

**What a stream may conclude.** Three theorems, each depending only on the
standard axioms:

- `candidates_complete`: for a well-formed specification and a fresh batch,
  `candidates s env g B` includes every result the batch adds or removes. If a
  fact of the batch is one of the subscription's givens, that fact's candidates
  are every result old and new, as before. (Superseded: a stream now
  maintains what a replica reads, and that fact's candidates are every
  result read on the new graph. See the next section.)
- `notify_correct`: from a held set equal to the result on `g`, re-checking
  each fact's candidates in turn, each read on `g ++ B`, leaves exactly the
  result on `g ++ B`. This is the shape jinaga/jinaga.js#336 and #345 need.
  The re-checks commute (`recheck_each`): they all read one graph, so the
  notifications may run in any order.
- `stream_correct`: over a sequence of batches, each fresh when it arrives,
  the stream holds exactly the specification's results.

A row gained and lost within one batch (`batch-current-value`: two revisions
arrive together, and the one between is current only inside the batch) may be
a candidate, and the re-check drops it. Nothing proven covers a second batch
saved while the first one's notifications are still reading. Those reads see
more than `g ++ B`, which is a question about the store, not about inverses.

**Vectors.** `vectors/inverse/` gains two named batch vectors and six random
ones (`random-batch-<n>`, three facts each, at least one naming another). A
batch vector carries `batch` in place of `fact`, and the existing vectors are
unchanged (`vectors/README.md`). jinaga.js's `MemoryStore`, reading the proven
inverses given each fact of the batch on a store that holds it all, finds
exactly the vectors' candidates on all 30.

## A replica reads nothing until its givens arrive

`evaluate` binds a given to its id whether or not the graph holds that fact.
jinaga.js's `SpecificationRunner.read` returns nothing while any given is
missing. The two disagree before a given arrives, and only then: a
specification whose only conditions on a missing user are `notExists` has
results under `evaluate` and none for a replica (`given-arrives-under-not-exists`).

`Specification.read` is the replica's reading: `evaluate` when every given is a
fact of `g` of its declared type, and nothing otherwise. A stream maintains
`read`. `evaluate` stays the reference semantics underneath, so the split, the
store and the inverses are unchanged.

`Covers`, `recheck` and `maintainStep` now take the result as a function of the
graph, and `maintain_correct` holds for any such function: its proof never
looked inside `evaluate`. `candidates_complete`, `notify_correct` and
`stream_correct` are restated for `(s.read · env)`, under the same hypotheses.

When a given arrives in a fresh batch, `Fresh` says the graph did not hold it,
so the old read is empty, and every result read on the new graph is a
candidate. That is all `factCandidates` reads for it now, which is jinaga.js's
`givenCandidateInverse`, so jinaga.js's stream is the proven one in this case
too. When no given arrives, each given is stored after the batch exactly when
it was before (`has_append_outside`): either both reads are empty, or both are
`evaluate` and the inverses cover the change as before.

This is also the semantics a condition on a given needs. jinaga.js reduces such
a condition to a match bound to the given, which binds only a stored fact, so
the reduction agrees with `read`, not with `evaluate`.

## Conditions on a given reduce to a match

jinaga.js lets a given carry existential conditions; a replica reads nothing
while one fails. `ConditionedSpecification` (`GivenConditions.lean`) is that
shape, and its `read` is `Specification.read` behind the conditions.

`reduceGivenConditions x c` moves every condition onto one new first match,
`x: T [x = g, ...]`, bound to the first given with a condition. An existential
condition does not read the match it is written on, so one match serves every
given's conditions, where jinaga.js used one per given, each needing its own
label. The match has one solution when the conditions hold and none when they
do not, and only while the given is stored, which is why this follows the
previous section: against `evaluate`, the reduction would need a hypothesis
that the given is present; against `read`, it needs none.

`read_reduceGivenConditions` assumes only that the reduction is well-formed and
that `x` is not a label the specification names. Both are checkable: a port
runs `isWellFormed` on the reduction it builds, and the label rule (the first
of `given`, `given2`, ... not named anywhere) is checked by the vector
generator, not proved, since the theorem holds for any unused label. The proof
reuses `scopedMatches_shrink` to drop `x` from the scope of what never names
it, `allHold_agree` for the conditions, and `exists_projection_iff` for the
rows. `candidates_complete_given` and `stream_correct_given` follow by
rewriting with it.

jinaga.js labelled the match `__g<i>`, which `WellFormed` rejects, because the
proofs reserve `__` names. The label is now an ordinary one the specification
does not use, so jinaga.js's reduction must change to match: two vectors,
`given-condition-lost` and `given-condition-gained`, pin it.
`check-inverse` adds a random condition to a random given in a third of its
batches; `candidates` of the reduction misses nothing, and a mutant that
drops the condition is caught.

## Exact inverses

`candidates` is complete, and a stream decides each candidate by reading the
specification again (`recheck`). That second read is what a replicator pushing
changes to a client would rather not pay. `changes` (`Exact.lean`) makes the
inverses themselves exact, so each reports adds or removes from one read.

**The rule.** The inverses split by direction (`inversesFor`). An add inverse
(gained direction) is conjoined, match by match, with the original top-level
matches (`conj`): every original condition is re-attached to its match. A
remove inverse (lost direction) comes in one variant per top-level match `j`
and existential condition `d` on it: the inverse conjoined with the original
unknowns, no conditions, except `d` flipped on match `j` (`removeTests`). A
specification with no top-level existential condition has no remove inverses,
and needs none: a top-level row can be lost only when one of them flips, since
path conditions do not change on a fresh batch.

**Why one test at the top suffices.** The tests say nothing about the old
graph. An add need only be in the new result, and a remove only absent from
it: adding a row the set already holds, or removing one it lacks, changes
nothing. So "sound on the new graph" (`adds_sound`, `removes_sound`) plus
complete (`changes_complete`) is exact (`exact_correct`), and a row cannot be
both added and removed, so the order of the two does not matter. That is also
why the levels below the top may stay relaxed: whatever an inverse's nested
levels admit, the top-level test decides the row on the new graph. The
counterexamples in "Inversion, measured" are each caught by this rule:
`exists { notExists }` with a second current mirror (the remove test, no
current mirror, fails), sibling `notExists` (the remove test for either holds),
and Restore with a second freeze (the re-attached `notExists`, no unrestored
freeze, fails).

The proof turned on one lemma: two lists of matches over the same unknowns,
each bound once, read as one have exactly the solutions they share
(`mem_evalMatches_conj`). Both bind the same unknown to a fact of the same
type, and the finished solution says which, because nothing rebinds it. The
soundness theorems need no `Fresh`: they are statements about the new graph
alone. Completeness reuses the walk of `inverses_complete` (`gainedMatches`,
`lostMatches`), restated to keep the direction, and one new walk: a solution
the batch removes fails, on the new graph, an existential condition of one of
its top-level matches (`lost_test`).

**The limit: `ProjectsUnknowns`.** The remove test is per solution. When the
projection leaves out a top-level unknown, two solutions can project to one
row, and one of them failing does not remove the row.
`projection-drops-unknown` is the case: tasks with an open assignment,
projecting only the task. Of two open assignments, one is completed; the task
stays, but the remove inverse reports it. Exactness for rows there would need
the remove test to be `notExists` over a renamed copy of the whole original
match list, joined to the projected labels, which needs label renaming and a
lemma for it. Maintaining products, where the projection is every top-level
unknown, and deriving rows with counts, is the alternative. Neither is done.

**Measured** (`check-inverse`, seed 1). On 30,341 batches over the random
specifications and the named cases, each with the projection widened to every
top-level unknown where it was not already (25,723 of them): 3,640 rows gained
and 98 lost, 6,289 adds and 2,133 removes. No add is absent from the new
result, no remove is present in it, no change is missed, and applying the
changes to the old result gives the new one on every batch. Without the
widening, 470 removes report a row the new result still has, which is why the
hypothesis is needed. Both mutants are caught: add inverses without the
re-attached conditions report rows the new result lacks (Restore shapes,
including `not-exists-not-exists-second-freeze`), and remove inverses without
the flipped test report rows it still has. Random graphs rarely build the
second shape, which `exists-not-exists-second-mirror` supplies.

Re-attaching every original condition, path conditions included, duplicates
the inverse's own path conditions, which costs nothing in meaning and keeps
the proof to one lemma. It does not make reordering fall back more often:
217 of 5,068 add inverses keep their order, the same 217 as the plain
inverses, and 401 of 2,440 remove inverses (16%), against 228 of 1,349 plain
lost-direction inverses (17%). So the alternative, attaching only the
existential conditions, is not worth its extra lemma.

## Cascade: identity and placement

`@jinaga/cascade-core` maintains a tree of keyed arrays, and each pipeline step
turns input events into output events. jinaga/jinaga-cascade-core#29 found a
pipeline whose output depended on the order rows arrived. Generalizing it turned
up the same fault in several steps: a step that moved or admitted a row re-sent
it as new, carrying only the values it had when it first arrived, and left its
subtree behind. The fix in jinaga/jinaga-cascade-core#32 addresses a node by its
level and key, makes its parent a changeable value, and adds a `placed` event.
This model was written to prove that design.

`Tree.apply` states the protocol, and each refusal corresponds to a bug the
review of #32 found. Requiring a change's `old` value to be current forbids the
double count `filter` produced when it forwarded the change that admitted a row.
Requiring `old ≠ new` forbids no-op events. Refusing to remove a node with
children forced the `filter` and `flatten` fixes, and the input step's removal of
children before their parent.

Proving the steps turned up two things the TypeScript still does differently:

- **An aggregate after its last contributor leaves.** The denotation gives a
  parent with no contributing children no aggregate, however many it had before.
  The TypeScript leaves the last value it computed (`0` for `sum`), so a parent
  that lost its children and one that never had any differ. That depends on
  history, which `order_independent` forbids.
- **No-op events.** `sum` emits a change when a child contributes `0`, and
  `pickBy*` emits on every update to a picked row, even when nothing changed.
  `apply` refuses both.

Two steps are correct only under a contract on the caller's function:
`defineProperty` and `filter` re-evaluate only when a property the caller lists
changes, so the function must read no other property. In TypeScript that list is
`mutableProperties`.

The proofs split along the steps. `andThen_correct` needs nothing about the
steps beyond their own theorems, so `tiers_correct`, a five-step pipeline, has a
one-term proof. The hardest step was `filter`: when a row's visibility changes,
the step adds its subtree parents first or removes it children first, and the
proof rests on two generic lemmas about adding and removing a list of nodes in
depth order (`addAll`, `removeAll`) and one about what a change at one node
does (`Local`, `local_update`).

## Cascade: the input

A caller of `@jinaga/cascade-core` adds root rows, and the children of declared
source arrays, named by their ancestors' natural keys. Two questions about that
input were open after the first cascade step.

**Can a child arrive before its parent?** Not through Jinaga:
`jinaga.js`'s observer delivers a nested collection's rows only from inside their
parent's `onAdded`, and holds early children until then. So an orphan means the
input was wired out of order. The input refuses it with a diagnostic
(jinaga/jinaga-cascade-core#33) rather than holding it: a second buffer would
duplicate the observer's, and would hide the wiring mistake.

**Are composed keys unique?** Yes. `nodeKey_inj` shows a row's key determines
its natural keys, so a natural key need only be unique among its siblings.

With those, `input_correct` needs no hypothesis about order: the input's events
are always accepted. Its one contract is that a row is not added twice, which
Jinaga's observer also guarantees. The proof reuses `removeAll` and the subtree
lemmas from `filter`: removing a row is evicting its subtree.

## Cascade: the output session

The last step's events reach the output session, which turns them into the
nested keyed arrays a React component renders. An event names a node and its
parent; to reach the node in nested arrays, the session needs every ancestor's
key. So it keeps a placement index, the parent of each node it has queued, and
locates an event when it queues it. Two things must hold.

**The arrays follow the tree.** The model represents the arrays by their
located entries: a node, its level, and its ancestors' keys. That is a nested
keyed array up to the order of each array, and keeps what can go wrong: an
operation at a missing location fails, removing a node removes what is nested
in it, and moving a node moves its subtree, whose key paths change from under
the old parent to under the new one. The invariant is only that the arrays are
nested, each entry's parent entry present, and hold the tree's nodes. That each
entry sits where the index locates it is then a theorem (`located`), and
`session_apply` follows event by event, with each proof local to the entries an
operation touches.

**The index is current whenever a flush can run.** Queueing an operation can
flush, and `setState` can call back into the session before the queueing
returns: a subscriber reacts to a row by adding its child. The session's
invariant is that the arrays hold the flushed tree and the queue, each operation
located against the index as it was then, replays it to the index. Queueing and
flushing keep it (`inv_enqueue`, `inv_flush`), and under it no operation is ever
dropped at a flush. It holds at the callback only because the TypeScript records
the placement before it pushes the operation. `record_before_push` is the
counterexample to the other order: the callback's child finds no parent.

Not modelled: the recursive array code itself (`updateArrayAt`), the order of
items within an array, and the epoch and dispose checks.

## Cascade: what can change after add

A consumer of a step's events subscribes to what the step's descriptor declares:
the output session registers `onModified` only for each level's mutable
properties. A change the descriptor does not declare is never heard.
jinaga/jinaga-cascade-core#30 was such a case: `flatten` emitted changes to a
flattened row's inherited values after a move, but declared none of them, so
the output kept the old parent's values. Fixing it showed two more facts the
descriptor had to carry. Whether a level's nodes can move is a value of its own
(`mutablePlacement`), and each level's mutable properties belong to that level:
a list shared by every level let a `sum` miss `replaceToDelta`'s outputs, and
let a property at one level change what another of the same name declared.

The model's signature is that part of a descriptor: a mutable flag per level and
property, and a movable flag per level. Each step's `….sig` mirrors its
TypeScript descriptor transform, and `…_keeps` proves that for every event its
input declares, the step emits only events its output declares. The proofs are
per event and need no invariant: the step's own events show what it can emit.
`groupBy` is the one that turns a change into a move, which is why
`movable [C]` holds exactly when a grouping value is mutable. Declaring more
than a step emits is allowed.

`ops_heard` is the property the output relies on: for anything a caller does, a
subscriber to the pipeline's descriptor hears every event. The TypeScript
checks the moves half of this by test: every `onPlaced` a pipeline emits is at
a level its descriptor declares movable.
## Cascade: the steps' caches

A step in the model reads its whole input tree; a TypeScript step reads only the
cache it keeps. For `groupBy`, an aggregate and `defineProperty`, the cache is
modelled as the TypeScript keeps it, and the cached step implements the model's
step: when the cache describes the input tree and the tree accepts an event, the
cached step emits exactly the step's events, and its new cache describes the
new tree.

The descriptions say what each cache must hold. `groupBy`'s holds each root
row's grouping values and each group's number of root rows; deciding whether a
group is created or removed reads only the size. An aggregate's holds each
child's parent and values, and each parent's number of contributing children
and their total, so a parent with no contributors has no aggregate, as the model
requires. `defineProperty`'s is the interesting one: the TypeScript records a
node's values when it is added, and afterwards only changes to the properties
the caller lists. Its view of a node is out of date for every other property.
The description says how: the current values are the known ones with some
changes to unlisted properties. That is harmless under the contract the step's
correctness already needs, that its function reads only the listed properties,
and the proof uses exactly that.

The aggregate's cache is stale in the same way: the TypeScript refreshes a
child's snapshot only for the aggregated property, so its description, too,
allows changes to untracked properties, under the contract that what a child
contributes reads only the tracked one.

`filter` is not modelled: its TypeScript cache is the complete state of every
node at or below its scope, which is the tree.

Two differences between the model's steps and the TypeScript's are outside this
refinement. A TypeScript step's own listener runs before the step passes an
event on, so it emits a derived change before its cause; the two are at
different nodes or properties, so either order should reach the same tree, but
that is not proved here. And the
TypeScript aggregate passes through an upstream value of its own property, which
the model's step hides; that matters only when two steps define a property of
the same name.

## Cascade: `flatten`

`flatten` is the step where jinaga/jinaga-cascade-core#30 was found: a child
that moved to another parent kept its old parent's values, because the output
did not listen for them. Modelling it raised the question of what a flattened
row shows when its parent and child share a name. TypeScript answered it two
ways at once: the child's value won on add only if the child had one, while the
parent's later changes were ignored whenever the child declared the name. An
aggregate declares its property before it has a value, so the rows depended on
arrival order. jinaga/jinaga-cascade-core#38 makes a shared name an error, at the
type level and, for declared names, at run time.

The model takes the parent's names `I` as a parameter: a row shows the parent's
values for those and the child's for the rest. It ignores a child's value for a
name in `I`, so it needs no contract on its input. The TypeScript agrees with it
when two things hold of the payloads. `I` must list every property a parent's
payload carries: the TypeScript reads the inherited names from the parent's
descriptor, so an undeclared parent property is inherited on add but never
declared mutable, and is not updated after a move. And no child payload may
carry a name in `I`: #38 rejects names both descriptors declare, and the types
reject every shared name, but an undeclared child property in an untyped
pipeline shows the child's value. Both are the same gap: a descriptor that does
not declare every property its payloads carry. The proof reads the output through `get`: each output level comes
from one input level, and a row from a child and its parent. The frame lemmas
say an event changes the output only at its image; the work is in the events
that reach many rows, a parent's change or move, and a child's move, which
changes its row's parent and then each inherited value that differs.

`flatten_keeps` checks the descriptor rule #34 introduced, `mutablePlacement`
and inherited mutability, against the step.

## Cascade: steps over ordered siblings

`cumulativeSum` and `replaceToDelta` are the steps whose output depends on an
order. Both TypeScript steps keep each parent's items in a sorted list and
update the items after the one that changed. Both sort by their `orderBy`
values and break ties on the key. The model takes the comparison as a parameter
and assumes that it is a strict total order on nodes with distinct keys. The
TypeScript does not guarantee that: the key makes the comparison total, but both
comparators compare two numbers as numbers and anything else as strings, which
is not transitive (`2 < 10`, `10 < "11"`, `"11" < 2`). With mixed `orderBy`
types, the sorted list depends on the order items arrived in. The proofs apply
when the values make the comparison transitive, such as values of one type.

The two steps turned out to be one. Each overwrites some properties of one
level with values computed from the whole input tree: a running total over the
node and the siblings before it, or the difference between a node's value and
its predecessor's. A step that forwards each event, hides upstream changes to
those properties, and then emits a change for every node whose value differs is
correct whatever the values are (`overlay_correct`), so the order matters only
to the values. A running total ignores the order of the tree's list without any
assumption. A predecessor, the greatest of the siblings before a node, needs a
total order to be unique, and with one it ignores the list's order
(`latest_perm`). The bridge to the TypeScript is the sorted list: a running
total is the sum over the node's prefix of it (`cumulativeSum_val_sorted`), and
a predecessor is the node just before it (`predecessor_sorted`). These are
correspondences of values, not of events. The model emits one change for each
node whose value differs. When an `orderBy` change moves an item, the TypeScript
updates the items after its old place and then those after its new one, so an
item after both changes and changes back: moving `A` between `B` and `C`, with
values 1, 2 and 3, emits `C`: 6 → 5, then 5 → 6. The output ends with the
model's values, but a subscriber sees the transient one.

`pickByMin` and `pickByMax` raised the question of what a property holds when it
holds a node. Abstractly, the step adds one thing per parent, which child is
picked; the object the TypeScript writes is the picked child's props, which the
tree already holds. That suggested references between nodes. But a later step
can remove the node a reference points at: `flatten` removes the parents' level,
and a pick on a root row among its parents would then point at nothing, where
the TypeScript's copy survives. A step cannot reach inside an object, so
downstream the copy is the step's output, not a cache of it. A pick is a copy
of the picked child's props (`Props.toJson`). The reference is the TypeScript's cache, its heap and `lastEmitted`. The
pick is the same step as the running total, one level up: correct for any values
(`pickBy_correct`), independent of the list's order under a strict total order
(`pickBy_denotation`), and the top of the TypeScript's heap (`picked_sorted`).
The TypeScript updates the copy only on the picked child's declared mutable
properties, so the copy is current when the child's descriptor is complete; the
model, which hears every change, does not see that gap. And objects are equal in
the model when their props are, where the TypeScript groups by `JSON.stringify`,
which keeps an object's insertion order: grouping by a copy separates
`{a: 1, b: 2}` from `{b: 2, a: 1}`. The order is how the object was built, not a
value, so the model does not represent it.

What a value is took two attempts. Objects were first functions from names to
values, like props. `enrich` copies a secondary row with its nested arrays, and
a keyed array would be a function from keys; but a group's key holds its
grouping values, so a value would contain functions from keys that contain
values. That is Cantor's paradox: no model has it, and Lean rejects it. The
TypeScript never meets it, because everything in it is finite and its keys are
strings. So everything in the model is finite too. A value is `Json`: an
integer, a string, a list, or a map. A map is kept sorted by key with no key
repeated (`CMap`), so maps with the same entries are the same list, whatever
order they were built in. Props are such a map from names to values. A key is
a value, tagged by its form (a row, a child, a group), as the TypeScript's keys
are strings. Keys are ordered through an injective encoding into lists of
integers (`Json.enc_inj`). Equality is structural and decidable, so the model is
computable and its examples are checked by evaluation. `Json.map` holds a plain
list, so canonical form (`Json.Canonical`) is a condition rather than a type: the
model builds its maps through `CMap`, and a caller's values are assumed
canonical, as they are when the input reads them as JSON.

`cumulativeSum`'s descriptor transform is the identity: the TypeScript requires
each summed property to be mutable already, and under that requirement the
step emits only what its input declares (`cumulativeSum_keeps`).
`replaceToDelta` declares its outputs mutable at the events' level
(`replaceToDelta_keeps`).

## Cascade: `enrich`

`enrich` is the step that reads two pipelines. The model first considered a step
with two inputs, which would have needed its own composition theorems and its
own proof that the inputs' events can interleave in any order. Instead each
source has its own tree, and an event names its source (`Sources.lean`). The
existing trees, steps and proofs are untouched: a source's pipeline is an
ordinary step run on its own tree (`lift_correct`). `enrich` is a join, a step
that reads every source and emits one tree's events. Events from both sources
arrive in one stream, so the order theorem for joins covers interleaving as the
single-source one covers arrival order.

A primary row holds a copy of the secondary root row whose collection-key values
equal its key values. The copy carries the row's nested arrays, keyed by their
children's keys, which is what made the model's values finite: see the `pickBy*`
section. A primary event is handled by the overlay step with the secondary held
fixed, so its proof is `overlay_correct`. A secondary event changes no primary
row, only what some rows hold, and the step emits a change for each row whose
copy differs (`retarget_correct`). The denotation compares copies of equivalent
secondaries, which are equal because every map in a copy is built from keys
whose membership, not order, decides it (`copy_congr`).

Three differences from the TypeScript are recorded rather than modelled. It keeps
an empty array in a copy after the array's last child leaves, where the model's
copy has an array only while it has children; a secondary whose collection key
is not unique leaves the TypeScript with the last match it saw, where the model
gives `whenMissing`; and the TypeScript passes an upstream change to the enriched
property through, where the model hides it, as for the aggregates.

## Cascade: a step below the root

The model's steps were written for the root scope. Rather than give each of
`groupBy`, `filter` and `flatten` a scope and prove it again, a step below the
root is the root step run on each root row's subtree as a tree of its own
(`Within.lean`). One theorem, `within_correct`, carries any root step's proof
there, so the root proofs are untouched and the nested ones are one line each.

Three things make the lift faithful. A view's keys are the input's, but the
keys a step makes, such as group keys, could coincide across rows, so each key
of the output is tagged with its row's: the TypeScript composes a nested group's
key with its parent's for the same reason. A move between rows is not an event
of any one view: the step removes the node's subtree from the old row's view and
adds it to the new one's, the same lists `filter` already uses (`evict`,
`admit`). And the step's output array can differ from its input's, as
`groupBy(G, o)` replaces array `a` with `o`.

The output keeps an item's key tagged where the TypeScript keeps it plain. The
vectors never compare keys, so the difference is not observable in them. No
cascade-core runtime test scoped a `flatten` before these vectors; they pass.

## Feeds: what a replica needs to converge

A replica reads a specification's feeds page by page, loads what they name with
its predecessors, and runs the specification on what it holds. Eventual
consistency is the claim that once every feed's page comes back empty, it reads
what the replicator reads. It splits into two parts, and both are proved.

**Paging loses nothing** (`Cursor.lean`, `Proofs/Cursor.lean`). A tuple's
position is its fact ids, largest first, compared lexicographically, as
jinaga-server's `sort(array[...], 'desc')`. `Caught` (every tuple at or before
the bookmark has been delivered) holds from the start, after every page, and
after every batch the replicator saves, and an empty page then means every
tuple is delivered. Two tuples at one position hold the same facts, so a
`LIMIT` that cuts between them loses nothing. The growth step rests on two
things. `feed_antitone`: a feed has path conditions, and negative conditions
over path conditions only (`buildFeeds_feedShape`), so a tuple that appears
after a batch binds a fact of the batch. And
`IdsIncrease`: that fact's id is larger than every id the replica's bookmark
names. jinaga-server assigns `fact_id` from a sequence before commit, and its
saves take no lock, so two saves can commit out of id order and a bookmark can
pass a fact that commits later. That is jinaga/jinaga-server#203, reproduced
there against replicator 3.8.0, and #207.

**The feeds cover the specification** (`feeds_cover`, `Proofs/Cover.lean`). A
replica holding the givens, every fact the feeds deliver, their predecessors,
and any other facts of the graph reads what the replicator reads.
`feed_converges` puts the two together. This is #9's `relevance_complete`, in
the form the stream already uses: the replica is `g`, and the rest of the
replicator's graph is a fresh batch `B` to it, since a replica saves each fact
with its predecessors.

### The feeds, from the requirements

`buildFeeds` is chapter 12's ordinary, excluding and restoring feeds. It was
reached by stating what a feed must do and removing every rule the statement
does not force. There are three requirements, and each is a theorem:

1. **Consistency** (`feeds_cover`), above.
2. **Append-only** (`buildFeeds_feedShape`, `feed_antitone`). A bookmark can
   only move forward, so a tuple must never appear behind one. A feed has path
   conditions and negative conditions over path conditions only. A fact that
   arrives can then remove a feed's tuple, but never add one that binds only
   older facts.
3. **Deferral** (`feeds_defer`). A new client is not sent the details of an
   entity whose exclusion nothing has cancelled. In chapter 12's terms, the
   properties of a deleted entity are withheld until the delete is restored.
   Restorable deletes are the common case.

The walk follows a level's matches, each with its positive conditions joined
in. At each negative condition, every feed so far does three things:

- it **emits an excluding feed**: itself, then the condition's level, and stops;
- it **goes on filtered** by the condition's level; and
- it **goes on restored**: through the condition's level, then the level of one
  of that level's own negative conditions, walked the same way.

Each rule is forced, and the check has a mutant for each, caught on 43 to 127 of
613 specifications over seeds 1 and 2. Deferral forces the excluding feed to stop. Consistency then
forces both the filter and the restore. The filter is the negative condition's
level, path conditions only, so append-only holds. A restoring feed must drop
the restored fact's other negative conditions; it is restored when any one
fails. That rule is `jinaga.js`'s first bug below. Nothing forces a filter
inside an excluding feed: what it would filter out, a restoring feed delivers
anyway. So there is none.

`feeds_defer` states deferral exactly as the walk delivers it. Take any feed
that binds a label after a match `m`, and any tuple of it. Then every negative
condition of `m` is *passed* at a context the tuple extends: either the
condition has no witness, or some witness has a fact of one of its own negative
conditions. A stronger statement, that a feed is withheld while every witness
stands, is false four levels deep. A restore that is revoked twice, one
revocation undone, has a canceller whose own exclusion has been cancelled. The
vector `restore-revoked-and-unrevoked` shows it.

**No feeds can do better** (`exact_deferral_impossible`,
`Proofs/Contested.lean`). The theorem quantifies over any list of feeds, each
any specification, with any nesting of conditions. A feed delivers the facts
its matches bind, at the specification's givens (`Specification.tuples`); its
projection, and any child specification in it, deliver nothing. The theorem
holds two requirements fixed, each stated as the conclusion of the theorem
that proves it of `buildFeeds`:

- `Consistent s Fs` is `feeds_cover`'s conclusion, under its hypotheses on the
  graphs: a replica that holds the givens and what the feeds deliver reads what
  the replicator reads.
- `AppendOnly f` is `feed_antitone`'s conclusion, for a batch whose ids are
  larger than the graph's (`IdsIncrease`): a tuple found after it, none of
  whose facts is in it, was found before. That is exactly what paging by
  bookmark needs of a feed (`caught_grow`, `feed_grow`).

`FeedShape` is not assumed. It is how `buildFeeds` meets append-only, not the
requirement itself. So the class is every feed set a replicator could page.
`buildFeeds` is in it (`buildFeeds_consistent`, `buildFeeds_appendOnly`), on
the counterexample too (`contested_feasible`), so the hypotheses can be met.

The specification is `contested`: an event's names, unless its delete stands;
a delete stands unless restored, a restore unless revoked, a revoke unless
unrevoked. The graphs are `graph N U ++ [name]`: the event, its one delete, a
restore, `N` revokes of the restore, an unrevoke of each revoke in `U`, and
the event's name. The conclusion names one with a revoke not unrevoked, on
which the event reads no result, so its one delete stands, and the feeds
deliver the name. That refutes "withheld while every witness stands", and so
also "withheld while excluded". The proof is a count:

1. Take `N` revokes of the restore, more than all the feeds have matches. With
   every revoke unrevoked, the delete is cancelled and the name is a result.
   A replica holding everything but the name would read nothing, so
   consistency forces some feed's tuple to deliver it.
2. Take away the last unrevoke, which has the largest id. The delete stands
   and the event is excluded. The unrevoke is a batch with larger ids than the
   graph, so append-only says the tuple was there before it arrived, unless it
   binds that unrevoke. If no such tuple binds it, the name is delivered while
   the event is excluded.
3. A specification sees ids only for equality, so renaming them renames the
   tuples (`tuples_rename`, `Proofs/Rename.lean`). Swapping any revoke and its
   unrevoke with the last keeps the graph, so the tuple binds every one of the
   `N` unrevokes. A tuple binds one fact per match, and no feed has `N`
   matches.

So `feeds_defer`'s weaker form is the most a feed design can promise for a
contested exclusion, not a limitation of this walk. Exact deferral is possible
only by giving up append-only, so that a tuple could appear behind a bookmark
and be missed, or consistency. The vector
`restore-revoked-and-both-unrevoked` is the other side of the count: the name,
delivered through an unrevoke once every revocation is undone.

The same count works two levels deep, for chapter 12's restorable deletes: an
event deleted `N` times, each delete restored, then one restore taken away.
There the witnesses are the deletes, so it refutes only "withheld while
excluded", which at two levels `feeds_defer` does not claim: "withheld while
every witness stands" is what it says there. It takes four levels to refute
that. The two-level case is not separately proved.

`check-feeds` tries three feed sets on the theorem's graphs, `N` from 1 to 3:

| Feeds | consistent | append-only | exact |
| --- | --- | --- | --- |
| `buildFeeds` | yes | yes | no |
| `buildFeeds` without the restoring feed through an unrevoke, plus a feed of the unrevokes | no | yes | yes |
| the same, plus a feed of the name filtered by the restore's whole condition | yes | no | yes |

The second withholds the name once every revocation is undone. The third
defers exactly with a nested negative condition, and a tuple of it appears,
binding no new fact, when the last unrevoke arrives. The check fails if any
feed set is all three. The proof is about 400 lines, and renaming ids
(`Proofs/Rename.lean`, which holds for any specification) about 95 more. The
count is about 60 lines, and swapping two revokes about 70. The rest
evaluates `contested` on a graph with a variable number of revokes, one level
at a time (`zs_iff` to `ds_iff`).

The cost is measured on chapter 12's case: 50 events of 10 names each, 30
deleted, and 10 of those restored. A new client downloads 391 of the graph's
591 facts. Levels, which had no excluding or restoring feeds, would send all
591.

### How consistency is proved

The proof has three parts, and only the last mentions a feed.

- **Normal form** (`nf`). A level has a solution exactly when its path
  conditions, positive conditions joined in, have one at which each of its
  negative conditions has none. This reuses `flatten_correct`
  (`Proofs/Reorder.lean`) with every positive condition lifted.
- **Two semantic inductions.** (A) `semA`: a context valid on the replicator,
  held by the replica, all of whose valid cancellers are delivered (`PD`), is
  valid on the replica. (B) `semB`: a context invalid on the replicator, whose
  first failing condition's valid witnesses and their evidence are delivered
  (`EvD`), is invalid on the replica. Both induct on the specification's size.
- **The walk delivers both.** `pd_level` shows the restoring feeds deliver
  every valid canceller. A restoring feed through the witness reaches the
  canceller's level. From there, the rest of the walk lands in a feed, because
  every condition after it can be passed (`walk_level`, `walk_neg`).
  `evd_level` shows the excluding feed at the first failing condition delivers
  its witnesses. Every earlier condition holds, so the walk reaches that
  condition filtered. Landing is threaded through a continuation property,
  `KDone`, since a feed's tail is the rest of the specification. A label budget
  (`Within`, `Hygiene`) keeps every label bound once along the way.

A feed that `traversesSuccessors` drops walks only to predecessors of what it
starts from. Its tuples bind facts the replica already holds
(`feeds_settled`, using `levelFeeds_rooted` and `dropped_settled`). The theorem
needs `WellFormed`, `DistinctLabels` (joining a positive condition binds nothing
twice) and `RootedMatches` (every match has a path condition, which `jinaga.js`
requires). `buildFeeds_nodup` gives `feed_grow` its other hypothesis.

### What `jinaga.js` gets wrong

Checking consistency against a port of `jinaga.js`'s `buildFeeds` found two
defects:

- **A restoring feed asks too much of the fact it restores.** An excluded fact
  is cancelled when any one of its negative conditions fails. `jinaga.js`'s
  restoring branch for one of them keeps the other conditions its excluding feed
  attached. A delete that is both restored and undone is then restored by no
  feed, and the event's name reaches the replica through none
  (`not-exists-cancelled-twice`, `not-exists-cancelled-by-second`;
  jinaga/jinaga.js#427). jinaga/jinaga.js#368 fixed the conditions waiting at the even level, which a
  restoring branch does need; the same rule reached the odd level too.
- **A positive condition inside a negative one replaces it.**
  `buildExistentialCondition` builds the inner positive condition from its own
  matches, doubled, and assigns it over the outer one. The main feed of
  `!E { d: Delete [..., E { a: Approval [a->delete = d] }] }` becomes
  `E { a, a }`, which names `d` without binding it. jinaga.js's own
  `MemoryStore` throws reading it, and so does jinaga-server's `sqlFromFeed`
  (`exists-inside-not-exists`; jinaga/jinaga.js#425).

`ports/typescript/feed-builder.ts` corrects both and drops the filter inside
the excluding feed. It matches every vector and sends no fact the vector's
feeds withhold. Before the fixes below, `jinaga.js` missed a result on four of
the 20 vectors.

Both are fixed in `jinaga.js`: jinaga/jinaga.js#429 (from #425) joins a positive
condition into its negative condition's level, and #432 (from #427) restores an
excluded fact through each of its cancellers with none of the others attached.
Fixing the first exposed a third case of the same rule, a canceller reached
through a positive condition on the excluded fact
(`d [ E { y [ !E { z } ] } !E { u } ]`), which #432 covers too. `jinaga.js`'s
feeds now cover all 20 vectors.

### Levels, and why they were set aside

Before the requirements were written down, a simpler algorithm, *levels*, was
proved consistent. It had one feed per level, positive conditions joined, path
conditions only, and no filter at all. It was six lines against the machine's
22. It met consistency and append-only, but it sends every deleted entity's
details to every new client, so it fails deferral. Its flattening lemmas
survive in `Proofs/Flat.lean`. Its measurements on `check-feeds`' seed 1 are
kept for comparison, from before the check generated child specifications.
Levels made 1,641 feeds and delivered 8,934 facts. The corrected filtered
machine made 2,377 feeds and delivered 9,865. The present algorithm made 2,373
feeds and delivered 9,593.

A specification that reuses a name an existential condition declared, which
`WellFormed` allows, can give a level two matches with the same label. The
semantics shadows, but the SQL a feed becomes names its labels by name.
`DistinctLabels` excludes it, and `withDistinctLabels` renames it away first
("Renaming reused labels", below).

## Feeds: child specifications

Chapter 12 builds a projection's feeds recursively. First come the feeds of the
specification without its projection. Then each *positive* one, ordinary or
restoring, is extended with the feeds of each child specification, and those
with the feeds of their own children. `jinaga.js`'s `addProjections` does the
same at the terminal of every even-parity feed. Here it is one continuation,
`projectionFeeds`. `buildFeeds` hands each feed that completes the
specification, filtered or restored, to it. An excluding feed stops before, so
it carries no child's facts. On chapter 12's Entity List (`child-of-excluded`)
this makes the eleven feeds the book counts: three for servers, four for names
and four for rates.

### A child specification is a specification

The proofs did not need a second walk. A child specification's matches go on
from its parent's, so each one *is* a specification: the same givens, the
parent's matches followed by its own, at every depth
(`Specification.descendants`, built from `Projection.paths`). The feeds of a
specification are exactly the flat feeds of its descendants (`mem_buildFeeds`).
The proof is a lemma about continuations: a walk whose continuation hands a
partial to any of several continuations makes the feeds of any of those walks
(`levelFeeds_mem_iff`). Every requirement is then the PR #42 theorem applied to
each descendant (`Proofs/Children.lean`). The flat theorems are renamed
`flatFeeds_*` and keep their proofs:

| Requirement | Theorem | From |
|---|---|---|
| Consistency | `feeds_cover` | `flatFeeds_cover` of each descendant, and `reads_congr` |
| Append-only | `buildFeeds_feedShape`, `buildFeeds_nodup` | `flatFeeds_feedShape`, `flatFeeds_nodup` |
| Deferral | `feeds_defer` | `flatFeeds_defer`, and `levelFeeds_within` |
| Convergence | `feed_converges` | `feeds_cover` |

The hypotheses are the flat ones for each descendant: `WellFormed`,
`DistinctLabels` and `RootedMatches`. `DistinctLabels` of each descendant
forbids a label repeated along a path to a child specification. Sibling child
specifications may share one, since no feed binds both. Chapter 12's names and
rates both declare `next`, and the Entity List vector keeps that.

### What a replica reads, at every depth

A result now holds each child specification's results (`Result`). They are
compared as sets at every depth. `Projection.ReadsAt` says a result is read
from one solution σ when σ projects to its row and, for each child
specification, each listed result is read from some solution of the child's
matches from σ, and each such solution has some listed result read from it.
`Projection.Reads` reads a result from some solution of the matches.
`feeds_cover` concludes `∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r`.

A replica that holds the givens reads a result from every solution, at any
depth (`reads_of_solution`). The result is `Projection.resultsAt`: one result
per solution of each child, as `SpecificationRunner.read` builds it.
`Specification.readsOf` lists one per solution, and it is complete:
`s.Reads g env r ↔ ∃ r' ∈ s.readsOf g env, r.SetEq r'` (`reads_iff_readsOf`),
where `Result.SetEq` is equality as sets at every depth. That rests on
uniqueness: a result read from σ is `SetEq` to `resultsAt`'s
(`setEq_resultsAt`). `readsOf` is what `check-feeds`, `check-content` and the
feed vectors' `nestedResults` compute, so they test the definition, not a
stand-in. They compare lists with `sameResults`, through `Result.key`, which
is meant to identify results up to `SetEq`; that is not proved.

The first definition (jinaga/jinaga-spec#53) said each child's list holds,
as a set, exactly the child's results from the solution: `r ∈ cs ↔ Reads r`.
A list with duplicates has the same members, so a document with one comment
had infinitely many results (`[c]`, `[c, c]`, …), and no finite list held them
all. Two levels down, every solution was dropped and `Reads` was empty, so
`feeds_cover`'s iff held between two empty sets: it said nothing about the
child results it was meant to cover. The proofs went through all the same,
since their content is that the solutions agree along every path. The test
library's `readsOf` built one list per solution, as intended, and nothing
connected it to `Reads`, so no check noticed. `twoDeep_reads` is that
counterexample, now read as `.mk [] [[.mk [] [[.mk [some 3] []]]]]`.
A lemma that every solution has a result, now `reads_of_solution`, would have
caught it.

The flat proof had shown that the replica's and the replicator's solutions
agree on the unknowns. Two solutions from the same environment that agree on
the unknowns are the same environment (`evalMatches_frame`). So
`flatFeeds_cover` now says the replica finds *exactly* the replicator's
solutions, and it no longer needs the givens to be held. A child's results are
evaluated from its parent's solution. Equal solutions of every descendant's
matches therefore give equal results at every depth (`reads_congr`, with
`prefix_iff`). That step does not mention a feed.

### Deferral, restated

The first statement of `feeds_defer` for child specifications kept PR #42's
form: a feed that binds a label after a top-level match `m` passes `m`'s
negative conditions. It was proved, and then the check's new mutant broke it:
an excluding feed extended with the child specifications. That feed binds no
later top-level match, only the child's, so the statement said nothing about
it. Yet it sends a terminated server's names to a new client.

The theorem now says where each feed comes from. Every feed is a feed of one
of the specification's descendants and binds only that descendant's labels.
For each of the descendant's matches `m`, it carries `m`'s details, the later
matches and its child specifications', only where `m`'s negative conditions
pass. With sibling child specifications that share a label, naming the
descendant is what makes "the details" mean the right facts. `check-feeds`
checks it in that form.

### What the check and the vectors show

A third of `check-feeds`' specifications have child specifications, two deep at
most, with negative conditions of their own (`genChildSpec`). Four new mutants
are each caught:

- no child specification feeds;
- a restoring feed that does not go on to them;
- child feeds that drop the parent's filters; and
- an excluding feed that goes on to them.

They are caught on 6 to 66 of 613 specifications over seeds 1 and 2. The
restoring mutant needs a restore that delivers a child's result. That is rarer,
and it is caught on 6 and 9.

There are six new vectors: `child-of-excluded`, `grandchild`,
`child-uses-a-given` and three `random-children-*` (two since jinaga-spec#55,
which drops one). A vector with child
specifications carries `expected.nestedResults`. `feed-builder.ts` passes all
19. On every child vector, `jinaga.js`'s `buildFeeds` covers the results and
sends no fact the vector's feeds withhold. Its misses are still PR #42's four.

### Where `jinaga.js` and `jinaga-server` diverge

- **The book's own Entity List repeats a label, and jinaga-server cannot serve
  its feeds.** As printed in chapter 12, `listOfServers` names both the
  `ServerRehired` inside the server's negative condition and the `ServerRate`
  of the rates child `sr`. `jinaga.js` accepts it, and its restoring feed
  extended with rates declares `sr` twice. `MemoryStore` shadows the first and
  reads it. jinaga-server's `QueryDescriptionBuilder` takes the second `sr` for
  the first's fact. Building the SQL for both of those feeds throws
  `Type mismatch: Rate is compared to Rehired`: that was run through
  `sqlFromFeed` with jinaga 6.16.1, not against a database. So a replica
  subscribed through jinaga-server would get no rates for a rehired server.
  `feed-builder.ts` rejects the specification instead (`DistinctLabels`).
  The vector renames the rate `rt`.
  `jinaga.js` now renames instead (jinaga/jinaga.js#430, from #426): before
  building feeds, a declaration that repeats a name earlier in its descendant
  takes the first unused `name2`, `name3`, …, so its feeds meet
  `DistinctLabels`. The two differ on this input, and that renaming preserves
  results is not proved here.
- **A child feed that joins the givens through separate chains has no SQL.**
  In `random-children-1` as it was (it is no longer generated, since
  `isConnectedDeep` refuses it: jinaga-spec#55), the parent reaches the given `p2`. The child reaches
  only `p1`, and a grandchild's positive condition connects the two.
  `detectDisconnectedSpecification` accepts the specification. But the child's
  first feeds are a product of two chains, and jinaga-server's `generateJoins`
  throws `Neither predecessor nor successor fact has been written` for them.
  It does so for jinaga.js's feeds and for the vector's alike. The cause is
  wider than child feeds: a top-level specification whose two givens each have
  their own chain fails the same way (jinaga/jinaga-server#233).
- **`assertWellFormed` does not look inside a child specification.**
  `wellFormedErrors` checks scope only for the top-level matches, and
  `projectedLabels` skips specification components. A child specification
  that joins an undefined label, redeclares its parent's label, or projects a
  label it does not declare passes, and only the text parser catches it. The
  theorems need each descendant `WellFormed`, which `isWellFormedDeep` decides
  (`isWellFormedDeep_iff`). The vectors `child-redeclares-a-given` and
  `child-joins-an-undefined-label` show it. jinaga/jinaga.js#431 (from #428)
  fixed it, and `run-vectors.ts` now requires jinaga.js to agree on them.
- **jinaga.js's parser refuses an existential condition that does not join its
  own unknown.** `WellFormed` puts a condition's matches in scope of the givens,
  the earlier matches and the enclosing unknown, and does not require them to
  join the unknown. `random-2`, as it was before it was dropped for an unused
  given (jinaga-spec#45), had such a condition, `!E { e1717 }` on
  `e1716`, which joins only the given `p1`. `wellFormedErrors` accepts it, and
  jinaga.js's feeds and `MemoryStore` handle it, but `SpecificationParser`
  throws `The existential condition must be based on the unknown`, so
  `describeSpecification`'s text for it cannot be read back
  (jinaga/jinaga.js#434).
- **jinaga.js orders composite components by locale, not by code point.**
  `describeSpecification` sorts them with `localeCompare`
  (`src/specification/description.ts:69`). `Describe.lean` sorts by
  `String ≤`, and jinaga.net by `StringComparer.Ordinal`. The components
  `username`, `userName`, `Zone` and `alpha` print as
  `alpha username userName Zone` in jinaga.js and as
  `Zone alpha userName username` here. So the same specification gets
  different text, and a different hash, depending on which replica describes
  it (jinaga/jinaga.js#438).

Review found two places that read a projection's labels and missed a child's.
`Projection.labels` names only the facts a projection projects. The split's
`tailGivenAt` used it, so a given only a child specification joins was not
given to the tail. jinaga.js's `labelsInProjection` includes it (vector
`given-only-a-child-uses`). `ConditionedSpecification.labels` used it too, so
the label for conditions on a given could be one a child declares: `given`
where jinaga.js picks `given2`. Both now use one helper, `Projection.allLabels`,
which names every label a child specification declares or joins, at any depth.
The TypeScript reference's `reduceGivenConditions` had the same gap and now
mirrors it.

No issue was found for any of the three.

## Feeds: no feed is a product (jinaga-spec#55)

`buildFeeds` keeps each descendant's matches in written order, and emits a
feed wherever a negative condition or a child specification cuts them. A cut
can fall between two chains that only a later match joins, and the feed is
then a product of the two, which jinaga-server cannot answer
(jinaga/jinaga-server#233). Such a specification is refused, and
`buildFeeds` is unchanged.

### Why not reorder

jinaga-spec#55 first asked for `buildFeeds` to order each descendant's matches
so that every feed is connected, keeping the feeds that cover and defer, with
no feed delivering a fact today's feeds do not. Those requirements contradict
each other:

- **N**, `(p1: R, p2: A) { u: A [u->a = p2, !E { e: E [e->r = p1] }] } => u`.
  The excluding feed is `{ u: A [u->a = p2]  e: E [e->r = p1] }`. It has one
  match for each given and nothing joins them, and no order of its single
  top-level match connects it. `isConnected` accepts N, since it joins the
  labels a condition names to the match it is written on.
- **J!**, `(p1: R, p2: A) { u: A [u->a = p2]  c: A [c->r = p1, !E { e: E [e->c = c] }]  x: B [x->c = c, x->u = u] } => x`.
  No set of feeds is connected, covers, defers and widens nothing. The feed
  that delivers `e` binds `c`. If it binds `x` too, it sends `x`, a detail of
  `c`, while `c` is excluded, which deferral forbids. If it binds `u`
  without `x`, it is a product. If it binds neither, it is `{c, e}`, which
  delivers on graphs where today's feeds deliver nothing. Ordering `u, x, c`
  delivers `x` while `c` is deleted, and ordering from `p1` widens.

So option (A) was chosen: refuse. The requirement to reorder is moot. Nothing
is ordered, so no theorem says that ordering never fails, and `feeds_cover`
and `feeds_defer` hold as they are, with no new hypothesis.

### The check

`ConnectedDescendants s` (`Connected.lean`), decided by `isConnectedDeep`
(`isConnectedDeep_iff`), holds when:

1. each descendant, as a feed (its matches, with the givens they use), passes
   `isConnected`; and
2. every feed `buildFeeds` emits is joined (`isJoined`): its path conditions
   alone, its negative conditions' filters dropped (`Match.paths`), join its
   matches and the givens they use, and it passes `isConnected`.

(As #55 first landed, a clause between these asked that every given be used
by some descendant, jinaga-spec#45's rule. jinaga-spec#60 dropped it; see
below.)

Clause 2 is what says no feed is a product. It is stated over the emitted
feeds, not over the prefixes where `buildFeeds` cuts, because those prefixes
are the feeds. An excluding feed is the written prefix followed by the
condition's matches, which hold only path conditions, so they are joined to
the rest by their own path conditions. A filtered feed keeps the condition as
a filter on its last match (`addLast`), and `isConnected` counts every label a
filter names as joined to that match. So `isConnected` alone accepts B,
`(p1: R, p2: A) { u: U [u->r = p1]  x: X [x->a = p2, !E { e: E [e->u = u, e->x = x] }] } => x`,
whose filtered feed `{ u, x [!E { e }] }` joins `u` and `x` only through the
filter. `isJoined` checks the feed with its filters dropped, which refuses B.

Two choices in `isJoined` are forced by vectors:

- **A given that only a filter names need not be joined by path conditions.**
  The feed with its filters dropped takes only the givens its path conditions
  use (`asFeed`). `two-givens`, the unread messages of a user in a channel,
  has the filtered feed `(p1: User, p2: Channel) { m [m->channel = p2, !E { rd [rd->message = m, rd->user = p1] }] }`.
  `p1` is a parameter of the filter, not a factor of a product. Keeping the
  feed's own givens refuses it, and it is a named feed vector.
- **The feed must pass `isConnected` too.** With its filters dropped, nothing
  checks that a filter's matches are joined to the feed.
  `negative-condition-joined-only-inside-its-own` has the filter `!E { e }`,
  whose `e` only its own negative condition `!F { f [f->e = e, f->u = u] }`
  joins to `u`. The filter keeps `e` without that condition, so the filter is
  joined to nothing. Its excluding feed walks no successor and is dropped, and
  its descendant passes `isConnected`, so only this conjunct refuses it.

| theorem | statement | hypotheses | reads |
|---|---|---|---|
| `isConnectedDeep_iff` | the check decides `ConnectedDescendants` | none | both clauses |
| `isConnected_asFeed` | `isConnected (asFeed s.given s.matchList) = isConnected s` | none | nothing beyond the definitions |

So clause 1, at the specification itself, is exactly `isConnected`, and
`ConnectedDescendants s → isConnected s` holds. Nothing else is proved about
the check, and the rest is refusal policy:

- **Clause 2 is a definition.** `isJoined` is what "not a product" means here,
  and no theorem derives it from anything else. An earlier
  `buildFeeds_connected` concluded, from all of `ConnectedDescendants`, that
  every feed passes `isConnected`, with the feed's givens
  `usedGivens s.given f.matchList`. It read only this clause, which stated it,
  and the second conjunct held by `rfl` for every specification, so it was
  dropped. "Every feed passes `isConnected`" is now half of clause 2.
- **Clause 1 at a child specification** has no theorem behind it. It refuses P
  (`child-joins-two-chains-only-in-a-grandchild`) through clause 2 too, and
  `two-chains-of-predecessors`, which has no feeds, only through clause 1 at
  the top level.

The earlier `isConnected_of_connectedDescendants` assumed all of
`ConnectedDescendants` and read only clause 1 at the specification itself; it
is now `isConnected_asFeed`.

The check is strictly stricter than `isConnected`: `isConnected` accepts N, J!
and B, and the check refuses them. `child-uses-a-given` (chapter 12, Unused
Givens), whose user only the comment feed uses, passes both. (Superseded:
before jinaga-spec#60, `isConnected` counted every given and refused
`child-uses-a-given`, so the two were incomparable, and `isConnected_asFeed`
needed the hypothesis that the top-level matches use every given.)

### Mutants

Each mutant of the check (`connectedMutants`, `CheckGen.lean`) is caught by a
well-formedness vector, and on the random and named specifications of
`check-feeds`, where `connectedBreaks` counts what each gets wrong:

| mutant | gets wrong | caught on (seeds 1, 2) |
|---|---|---|
| `isConnected` alone, as the inverse checks it | accepts a product feed (N, J!, B) | 66, 79 |
| descendants only, no feed checked (#55's first statement) | accepts a product feed (N, J!, B) | 62, 78 |
| feeds by `isConnected`, which a filter joins | accepts a product feed (B) | 9, 12 |
| feeds by their path conditions only | accepts a feed `isConnected` refuses (`negative-condition-joined-only-inside-its-own`) | 1, 1 (the named vector only) |
| feeds only, no descendant checked | accepts a specification `isConnected` refuses (`two-chains-of-predecessors`, which has no feeds) | 2, 1 |
| every given used, the rule of jinaga/jinaga-spec#45 | refuses an unused given (`unused-given`, jinaga-spec#60) | 55, 53 |

The real check refuses 73 and 86 of 600 random specifications on the two
seeds. It breaks none of the four statements on any of them, but two are its
own clauses, the third is `isConnected_asFeed`, and the fourth says it has no
clause about unused givens, so that zero only checks that `connectedWith {}`
and `connectedBreaks` agree with `isConnectedDeep`. What the table shows is
that each mutant is caught.

The negative vectors are `child-joins-two-chains-only-in-a-grandchild` (P),
`negative-condition-before-the-join` (J!),
`negative-condition-joins-another-given` (N),
`negative-condition-joins-two-chains` (B),
`negative-condition-joined-only-inside-its-own` and
`two-chains-of-predecessors`. Every named feed vector passes the check and
keeps its feeds, byte for byte, with `isJoined` in place of `isConnected`.
`existential-joins-a-sibling-conditions-match`, which is not well formed,
states `connected: false`: its second filter names `e1`, which is out of scope
there, and with the filters dropped nothing joins it. Of the random feed
vectors, `random-children-1` (P's shape) fails the check and is no longer
generated; the later ones move up a number, with the same contents.
`random-2` (an unused given) was dropped too, and is generated again since
jinaga-spec#60. One split vector, `given-only-an-existential-uses`, is N's
shape. `isConnected` accepts it, and the check refuses it. It stays, since the
split does not assume the check.

### jinaga.js

From jinaga-spec#55: jinaga.js's `buildFeeds` on `3e18b4b` emits P's middle
feed, `{ u: A [u->a = p2]  c: A [c->r = p1] }`, and its own
`detectDisconnectedSpecification` refuses that feed. `isConnected` alone, the
rule jinaga/jinaga.js#436 puts in the parser, accepts N and J!. This session
had no jinaga.js or jinaga-server checkout, so neither was confirmed with the
`jinaga-conformance` runners, and no issue is drafted.

#### jinaga.js refuses by its own feeds (jinaga-spec#95, 2026-12-04)

`inverse-diff.ts` compares `invertSpecification` here and in jinaga.js on 400
random specifications. Against jinaga.js 6.18.0 (`0346f5b`) 68 disagreed;
against `c741147` none did. Run again, the 68 are three things, and only the
last is a divergence that was not already understood:

- **50: an unused given.** The port inverts a specification with a given no
  match uses (jinaga-spec#60). jinaga.js now accepts one where it is parsed
  (jinaga/jinaga.js#442), but `invertSpecification` still turns every given
  into a match, and `shakeTree` throws `The labels with types [...] are not
  connected to the rest of the graph`: jinaga/jinaga.js#450, open. (The
  harness used to excuse these by the older `Disconnected specification`
  message, which is why the step passed at `c741147`.)
- **17: refused before inversion.** jinaga.js's `invertSpecification` calls
  `detectDisconnectedSpecification` first, its port of `isConnectedDeep`.
  `Inverse.lean` checks only `isConnected`, because every endpoint refuses a
  disconnected specification before inverting it (jinaga-spec#74). On a
  specification `isConnectedDeep` refuses, the port's inversion goes on to
  invert it (3) or to refuse it in `shakeTree` with another message (14).
  Neither is a difference in the inverse: the harness now asks only that
  jinaga.js refuse such a specification as disconnected, and compares
  inverses where `isConnectedDeep` holds.
- **1, and 1 that passed unnoticed: the two connectivity checks disagree.**
  `detectDisconnectedSpecification` reads jinaga.js's own feeds (`feedsOf`),
  which walk a match's conditions in the order written. `buildFeeds` joins a
  match's positive conditions before it walks its negative ones (`flatten`).
  So the feeds differ whenever a negative condition is written before a
  positive one on the same match, and with them which specifications have a
  feed that is a product. Two parser-valid specifications show both
  directions (jinaga.js 6.18.0, `isConnectedDeep` from `well-formed.ts`):

  ```
  (c: Company, g: Group) {
      d: Document [
          d->company: Company = c
          !E { b: Ban [ b->document: Document = d ]  a: Admin [ a->group: Group = g ] }
          E { s: Share [ s->document: Document = d  s->group: Group = g ] }
      ]
  } => d
  ```

  jinaga.js refuses it where it is parsed: its excluding feed is `d, b, a`,
  a product of the chains of `c` and `g`. `isConnectedDeep` accepts it: the
  excluding feed is `d, s, b, a`, which `s` joins. With the two conditions
  swapped both accept it.

  ```
  (c: Company, g: Group) {
      d: Document [
          d->company: Company = c
          E { s: Share [ s->document: Document = d  !E { r: Revoke [ r->share: Share = s ] } ] }
          E { t: Tag [ t->document: Document = d ]  a: Admin [ a->group: Group = g ] }
      ]
      x: Thing [ x->group: Group = g  x->document: Document = d ]
  } => d
  ```

  jinaga.js accepts it and builds two feeds: its excluding feed is `d, s, r`.
  `isConnectedDeep` refuses it: the excluding feed is `d, s, t, a, r`, and
  nothing in it joins `a` to the rest until `x`.

  This is jinaga/jinaga.js#463, open: replace `feedsOf` with a port of
  `buildFeeds`, which `detectDisconnectedSpecification` calls directly. No
  new issue is filed; the refusal is a consequence #463's text does not
  state. Until it closes the harness counts a specification the two checks
  disagree on and does not compare its inverses.

jinaga/jinaga.js#141, which `docs/status.md` named for the 50, is closed: it
was the given joined only inside an existential condition.

## Unused givens are allowed (jinaga-spec#60)

Decided 2026-11-23: a given no match uses must not cause refusal anywhere.
This replaces jinaga-spec#45's rule, the former clause 2 of `ConnectedDescendants` above,
which no theorem needed, and the part of `isConnected` that seeded every given
into its reachability set. The shapes it admits are `(p1: R) { } => p1`,
`(p1: R, p2: A) { } => p2` and `unused-given`,
`(p1: R, p2: A) { u: A [u->r = p1] } => u`. None is a product: a feed takes
only the givens its matches use (`asFeed`).

- **`ConnectedDescendants`** has two clauses: each descendant, as a feed, passes
  `isConnected`, and each feed is joined. `isConnectedDeep_iff` is restated for
  them, with the same one-line proof.
- **`isConnected`** (`Inverse.lean`) counts only the givens the matches use
  (`usedGivens`, moved to `Syntax.lean` so that `Inverse.lean` can read it).
  `isConnected_asFeed` loses its hypothesis that the top-level matches use
  every given: `isConnected (asFeed s.given s.matchList) = isConnected s` for
  every specification, since `usedGivens` is idempotent. So clause 1, at the
  specification itself, is exactly `isConnected`, and `ConnectedDescendants s
  → isConnected s` now holds; `child-uses-a-given` is no longer a
  counterexample, because `isConnected` no longer counts the user.
- **`invertSpecification`** gives an unused given no inverse. That inverse would
  bind the given to the new fact `f` and keep only the solutions that agree
  with the subscription's givens, so it reports a result only when `f` is that
  given. No match reads the given, so no other fact can change a result
  through it, and the given's own arrival changes what `read` returns
  whatever the matches say: the self-inverse and `factCandidates`' full
  re-read handle that. Nor could `shakeTree` build it: nothing joins the
  given to the matches, so it throws `notConnected`. The self-inverse still
  counts every given. This is a documented fact, not a theorem: nothing about
  `invertSpecification` is proved (it is the port measured by `check-inverse`),
  and the proved inverses (`inverses`, `candidates`) never consulted
  `isConnected`, so no theorem changed. `Inverse.fire` now starts an unused
  given, and only an unused one, from the subscription's binding, so a
  projection that names it reads it. A used given still starts unbound, so an
  inverse that fails to bind one still finds nothing and is still measured.

What the checks show (seed 1 of `check-inverse`): 1341 specifications
inverted and 176 refused, against 1144 and 373 before. The 197 newly accepted
all have an unused given, since on a specification whose matches use every
given both `isConnected` and `invertSpecification` are unchanged. Before
`Inverse.fire` read the unused givens' bindings, 278 gained results were
missed; the first projected the unused given `p2`, which no inverse binds.
After, one is (the tallies are the same whether `fire` pre-binds every given
or only the unused ones), and it is not about unused givens: the same
specification with the unused given removed misses it too. It reuses the label
`e2605` inside an existential condition and at the top level, the
`findMatch` capture of jinaga/jinaga.js#343. The random inverse vectors are
still filtered to specifications whose matches use every given, because
jinaga.js's `invertSpecification` counts every given and refuses the rest; the
named vectors `unused-given`, `no-matches` and `no-matches-two-givens` show
the new shapes, and their candidates are what a store reads (the given's
arrival is a full re-read).

In `CheckGen.lean`, the mutant "no given coverage" becomes "every given used,
the rule of jinaga/jinaga-spec#45", which refuses an unused given; the fourth
of `connectedBreaks` counts a check refusing an otherwise connected
specification with an unused given (caught on 55 and 53 of the random and
named specifications on seeds 1 and 2). The real check refuses 73 and 86 of
600 random specifications, against 125 and 136 before.

Vectors: `well-formed/unused-given` now states `connected: true`, and
`no-matches` and `no-matches-two-givens` are new, both connected.
`path-joins-an-undefined-label` (not well formed) now states `connected: true`
too: its only connectivity fault was its unused given `p1`. Every other
well-formedness vector keeps its verdict. Of the feed vectors, the random
seed now admits `(p1: R, p2: A) { u1: B [...] } => u1` with `p2` unused as
`random-2` (it was `random-2` at `77aa47d`), and the former `random-2` moves
to `random-3`.

jinaga.js's `detectDisconnectedSpecification` (`UnionFind.ts`) and
`invertSpecification` still seed every given, so they refuse these shapes.
`run-vectors.ts` holds jinaga.js to `connected` on every well-formed vector
and reports `unused-given` and `no-matches-two-givens`, named in
`jinagaRefusesUnusedGiven`, as known rather than failing on them;
`run-feed-vectors.ts` names the feed vector `random-2` in `jinagaMisses` and
counts a `buildFeeds` that throws as covering nothing, since jinaga.js's may
refuse it. Each is pending jinaga.js following (jinaga/jinaga.js#436, #437). `inverse-diff.ts`, which
compares the port of `invertSpecification` with jinaga.js's line for line,
counts a specification jinaga.js refuses as disconnected for an unused given
instead of failing on it, since that difference is chosen. Not confirmed with the
`jinaga-conformance` runners (no jinaga.js checkout in this session), and no
issue is drafted.

## Renaming reused labels (jinaga-spec#71)

`WellFormed` and `DistinctLabels` disagree on purpose. `WellFormed` is the
language: a name may be declared again where no other declaration of it is in
scope (sibling existential conditions; a condition and a later match; a
condition and a child specification). `DistinctLabels` is what the feed
theorems need, because `buildFeeds` joins a descendant's positive conditions
into one level. jinaga.js closed the gap by renaming (`withDistinctLabels`,
jinaga/jinaga.js#430), with nothing to say the renaming keeps results.
`DistinctLabels.lean` now defines that renaming, and
`Proofs/DistinctLabels.lean` proves it:

- **It establishes the hypotheses.** `withDistinctLabels_wellFormed` and
  `withDistinctLabels_descendants_wellFormed` keep `WellFormed`;
  `withDistinctLabels_distinct` gives `DistinctLabels` of every descendant,
  of every specification, with no hypothesis at all; `withDistinctLabels_rooted`
  keeps `RootedMatches`.
- **It keeps meaning.** `withDistinctLabels_evaluate` (under `WellFormed s`),
  and `withDistinctLabels_readsOf` and `withDistinctLabels_reads` (under
  `WellFormed` of every descendant, since `WellFormed s` says nothing of a
  child's matches): equality, not equality up to renaming, since rows are
  positional and component names do not change.
- **It changes nothing already distinct**, counting the givens' names: that is
  one more hypothesis than jinaga-spec#71 states, that no descendant declares a given's name
  (`withDistinctLabels_eq_self`). The renaming counts the givens as declared,
  as jinaga.js's does, so `(p: P) { p: P [...] }`, which `DistinctLabels`
  allows, has its match renamed. `WellFormed` of every descendant rules that
  out (`withDistinctLabels_eq_self_of_wellFormed`).
- **The feeds accept every well-formed specification.** `feeds_cover_renamed`,
  `feed_converges_renamed`, `feeds_defer_renamed`, `buildFeeds_consistent_renamed`,
  `buildFeeds_appendOnly_renamed` and `buildFeeds_nodup_renamed` (which
  `feed_antitone` takes, with `buildFeeds_feedShape`) hold for
  `buildFeeds (withDistinctLabels s)` under the old hypotheses less
  `DistinctLabels`, and `feeds_cover_renamed` and `feed_converges_renamed`
  speak of what a replica reads of `s` itself.

The proof is one invariant. A scope maps each label, as written, to its new
name (`ρ`); a solution of the original corresponds to one of the renamed
matches when each label in scope is bound to what its new name is bound to
(`Corresponds`). Binding a new declaration keeps the correspondence exactly
when the new name is not the new name of anything else in scope, and that
holds because every new name of something in scope is declared
(`Hygienic`), and a new name is never one already declared
(`RenameState.declare_fresh`, from `freshName_fresh`: of the first
`taken.length + 1` candidates, which are distinct, one is free). The same
invariant gives scoping, well-naming and the solutions (`renameMatches_eval`),
and each child specification is the same argument from its parent's scope
(`renameProjection_resultsAt`).

The definition differs from jinaga.js's in form only: state is threaded, the
search for a free name is bounded, a name declared as itself is added to
`taken` (where jinaga.js's already holds it), and no `renamed` flag returns
the input, which renaming nothing equals. jinaga.js 6.17.2's
`withDistinctLabels` makes every `vectors/distinct-labels/` text the Lean
definition makes, the reserved and colliding names included.

### What renaming does not keep: connectivity

jinaga-spec#71 expected the renaming to keep `ConnectedDescendants`, which
depends on structure. It does not, because `isConnected` reads labels by name:
`two-chains-share-a-name` has two chains, from `p` and from `q`, each with a
condition that declares `y`. `isConnectedDeep` counts the two `y`s as one
label and accepts it; its one feed is the product of the two chains, and
binds `y` twice. Renamed, the `y`s are `y` and `y2`, and `isConnectedDeep`
refuses it, as it should. So a port checks connectivity after renaming
(`feed-builder.ts`), and, since the review of jinaga-spec#156 option B
(`noted-comments-share-a-name`, connected by name and not renamed),
`isConnectedDeep` itself reads the specification renamed apart; the
renaming now keeps it trivially. jinaga.js refuses the vector: the clause of its
`detectDisconnectedSpecification` that reads each feed reads the feeds
`feedsOf` builds, which `feedsOf` renames first. Its clause over descendants
runs before renaming, as `isConnectedDeep`'s does here.

### Transformations after the renaming

Renaming once, on entry, suffices for a later stage that keeps
`DistinctLabels` of every descendant:

- **The inverses** (`Candidates.lean`) do, with no other hypothesis
  (`inverses_distinct`): an inverse declares a sublist of what the
  specification declares.
- **The split** does, for a well-formed specification (`split_distinct`): the
  tail declares what the matches from the pivot on declare
  (`hoistMatches_declared`), and the head adds split labels, distinct by their
  index (`hoistMatches_head`) and reserved, where a well-formed specification
  declares none.
- **Reducing conditions on a given** keeps it only counting the conditions
  (`reduceGivenConditions_distinct`, with
  `ConditionedSpecification.DistinctLabels`). A condition on a given and a
  match may share a name, which is no reuse in scope; the reduction moves the
  condition onto a first match, so the descendant declares the name twice
  (`given-condition-shares-a-name`). So a specification with conditions on its
  givens is reduced, then renamed. jinaga.js's `withDistinctLabels` keeps a
  given's conditions as they are: it takes their names out of the candidates
  for a new name, but does not count them as declared, so a match that shares
  a name with one keeps it. Whether a jinaga.js path reduces given conditions
  into a feed was not checked.

Whether each keeps `WellFormed`, which is the maintainer's observation that
re-rooting turns a valid reuse into an invalid one:

- **The inverses** keep the specification's nesting, so each declaration stays
  in the scope it had. `WellFormed` of an inverse fails only by design: it has
  the reserved given `__f`. `lake exe vectors` checks that no inverse of any
  inverse vector declares a name already in scope.
- **The split** keeps the nesting too. Its head declares split labels, and its
  tail is given them, all reserved by design.
- **Reducing conditions on a given** puts every condition under one new match,
  whose label no descendant declares, so a reuse stays out of scope.
- **jinaga.js's `invertSpecification`** (`Inverse.lean`) re-roots, and does
  turn a valid reuse into an invalid one: on
  `inverse/condition-and-later-match-share-a-name`, its inverse for the match
  `n` binds `n` first and then declares `n` again inside the event's condition,
  and another declares `n` twice in one list. So the observation holds of
  jinaga.js's inverse, not of `inverses`. On the renamed specification its
  inverses are well formed. The vector has the shape of `reused-label`
  (jinaga/jinaga.js#343); what it adds is the generator's check that renaming
  first removes the redeclaration.

  Renaming does not make jinaga.js's inverse correct. It misses the change the
  vector makes, a lost result, and in jinaga.js 6.17.2 it misses the same
  result on the renamed specification, and on `reused-label` renamed. So the
  miss does not come from the reused name, and renaming before
  `invertSpecification` would remove a redeclaration but no miss. jinaga.js's
  observer no longer calls `invertSpecification` (it reads the ported
  candidates, jinaga/jinaga.js#349); its remaining callers, the authorization
  websocket handler and `PurgeManager`, are what moving to the proven inverses
  would fix (jinaga/jinaga.js#471).

`check-feeds 1 reuse` (removed in jinaga-spec#106) renamed each random specification that repeats a
label and checks it reads the same and that its feeds meet every requirement,
with none of the exemptions that run used to need. On seed 1 it renames 39 of
600 specifications, and finds no feed wrong for shape, antitone, cover or
deferral.

## Content storage: SEC-1 to SEC-5

The content store of "Distribution-Based Content Storage: Functional
Requirements" (Nov 20, 2026) is modelled in `Content.lean`. A replicator holds
the fact store and objects by content key; `write` stores an upload, `read`
serves one, and a history is a list of saves (each a batch) and uploads
(`Replicator.run`).
A `Policy` supplies what a fact's fields hold, the hash, the declared
constraints, the authorization rules and the distribution rules, and every
theorem holds for every policy.

| | theorem | statement |
|---|---|---|
| SEC-1, T4 | `read_returned`, `admits_returned`, `admits_iff` | a read returns an object only to a reader (a user or anonymous) to whom the rules return the key on the store at the time of the read (`Policy.Returned`: some descendant of some rule's share specification has a solution, every condition applied, binding one of its unknowns to the key, from givens under which the rule names the user), and only the object stored under that key (jinaga-spec#88); `admits_iff` says exactly which of those keys it returns, and `admits_returned` is the half T4 needs (jinaga-spec#94) |
| T5 | `admits_erase`, `admits_rules_erase`, `reactive_erase`, `read_erase` | no content decision reads a fact, field or hash projection, of the proof or of a rule |
| T6 | `read_objects_returned`, `cached_read_events`, `admits_local`, `read_local` | the content read reads the objects only at a key the rules return to the reader, and through the cache depends on no earlier read; two stores that share the facts tupled for the reader and the givens, with their ancestors, and on which the rules name the reader alike, decide alike, when every rule is connectable, as a policy the loader accepts has (`Policy.connectable_of_isValid`, jinaga-spec#92, #101) |
| T7 | `content_own`, `content_equivalent` | a rule's own specification, or any of the same canonical form, reads the content of every fact a solution from givens that name the reader binds to an unknown |
| SEC-2 | `read_integrity` | after any history, a read returns only bytes whose hash is the content fact's content hash |
| SEC-3 | `stored_authorized` | every stored object was uploaded, those bytes, for that key, by a user the authorization rules let create the fact at the moment the upload was accepted |
| SEC-4 | `read_isolated` | a read keyed by `F` depends on the object under `F` alone |
| | `yields_iff_reads` | a proof yields a fact exactly when some result a replica reads (`Specification.Reads`) names it, at some depth of child specifications |
| SEC-5 | `read_noninterference`, `write_noninterference` | to a reader the rules do not admit, or a writer they refuse, the answer does not depend on which objects are stored |
| | `read_admitted`, `write_accepted` | an admitted reader with a bound proof gets the object, or 404 `not_uploaded`; an authorized upload of matching bytes within the constraints is stored, or answered 200 if the key already holds one |
| RR-4 | `confirms_eq_yields`, `keyProof_iff` (`keyProof_sound`, `keyProof_complete`) | the check `read` runs, `Proof.confirms` (bind the fact as a result and look for a solution), is `Proof.yields` on every proof whose descendants are well formed; on a canonical rule descendant's key proof, bound, it holds exactly when the descendant binds the key (`Specification.Binds`): a solution from the assignment binds an unknown to the key, the store holds the givens the descendant uses, and it passes `Specification.isKeyRunnable`, its key specification well formed (until 2026-12-04, also connected) |
| RR-1 | `read_badRequest`, `Proof.bound_iff` | a read, by a user or anonymous, is 400 exactly when the proof is not `Proof.Bound`: a fact for every given, every descendant well formed, the specification connected, and every match at any depth with a path condition (jinaga-spec#101), which `Proof.bound` decides |
| RW-6 | `write_tooLarge` | an authorized upload to a content-bearing fact that breaks the constraints is 413, and stores nothing, whether or not its bytes match the content hash |
| | `Replicator.run_save`, `Replicator.save_fresh`, `Replicator.run_closed` | a save stores the facts of the batch the store does not hold, each once, exactly when the batch is closed and collision-free, or nothing, and what it adds is fresh; after any history the store holds every predecessor of each fact it holds (since T15a; before, a save stored the whole batch, only if fresh) |

SEC-1 to SEC-5 only say when the replicator may serve or store. A handler that
never serves, or answers 403 where RR-7 wants 404, meets all five. The last
row pins down the success path. The vectors pin down every response.

Decisions the statements forced:

- **`read` does not hash again.** SEC-2 holds of every reachable state because
  `write` verified the bytes and the fact store only grows, so a key's fact
  never changes (`stored_authorized`, `store_grows`). Purging (ST-4) is not
  modelled. With purging, SEC-2 holds only if a purge removes the key's
  mapping along with its fact.
- **SEC-3 names the bytes.** "Some upload for `F` by an authorized user" is
  met by the shortcut "I already have this hash" (ST-3): the writer is
  authorized to create the fact they minted. The statement must say the stored
  object is the one that upload carried.
- **SEC-4 is what rules out the spoof.** Looking an object up by content hash
  breaks neither SEC-1 (the reader is admitted for `F`) nor SEC-2 (the hash
  matches). Only key isolation catches it.
- **SEC-5 covers uploads too.** Answering a repeat upload (RW-8) before
  checking the writer tells a refused writer which keys hold an object, and no
  theorem about `read` notices. So `write` checks the writer as soon as the
  fact is found, before the content-bearing check (RW-3) and before any
  object is consulted. Only a missing fact (RW-2) is answered first, because
  there is no fact to authorize; that answer reveals only the fact store,
  which the writer named.
- **The constraints are checked before the hash.** RW-6 requires the
  replicator to abort an oversized stream with 413 before all of it has
  arrived, so before its hash is known. A handler that hashes first cannot do
  that, so `write` checks `fits` (413) before comparing the hash (422), after
  the writer (403) and the content-bearing check (422, RW-3), which need only
  the fact. Bytes that are both too large and mismatched get 413
  (`write_tooLarge`; vector `too-large-and-mismatched`, which the old order
  answered 422). No security theorem tells the two orders apart: either way
  nothing is stored. The mutant that hashes first is caught only by
  `write_tooLarge` (jinaga/jinaga-spec#63).
- **"Yields" is any projected fact, at any depth** (for the content key,
  superseded by jinaga-spec#82, below: the key must be at a projected label
  that is not an input; this is still what a user query must yield of the
  reader). A proof yields `F` when
  some result names it, at any position: a reader the rules admit may see
  everything the specification returns. A child specification counts: its
  results under a solution of its parent are the results of the descendant
  whose matches go on from the parent's (`Specification.descendants`, as for
  feeds), so `Proof.yields` asks whether any descendant's rows name `F`, and
  `Proof.bound` checks `isWellFormedDeep`. A first draft read the top level
  only. That is safe, since it only refuses more, but it refused the recorded
  proof (CR-1) of a document a client reached through a nested query
  (Copilot's review of jinaga/jinaga-spec#51). No security theorem notices
  that mutant; `read_admitted` does. `yields_iff_reads` proves that `Proof.yields`
  means the nested reading: some result a replica reads
  (`Specification.Reads`) names the fact at some depth (`Result.Names`). On
  the way, `yields_iff` says the givens are held and a solution of the
  matches, then of a child specification's matches from it and so on down,
  projects the fact (`Projection.Names`), and `Projection.names_iff_reads`
  that this is the same as some result read naming it. `check-content` also
  compares it with `Specification.readsOf` on every read.
- **A given absent from the store is 403, not 400.** RR-1's 400 is for a proof
  with the wrong number of givens or an ill-formed specification. A missing
  given makes `read` empty (`Specification.read`), so the proof yields nothing.
- **A save checks closure and collisions, and nothing else.** As amended by
  T15a: `save` takes the facts of the batch the store does not hold, each
  once (`Graph.newIn`), and stores them only if they are closed
  (`isClosed`: every predecessor they name is in the store or among them) and
  collide with no fact (`isIdsUnique`). Closure makes the store closed under
  predecessors after any history (`Replicator.run_closed`), and on a closed
  store what a save adds is fresh (`fresh_of_accepts`,
  `Replicator.save_fresh`), so the cache theorems below need no hypothesis on
  the history. Without the closure check the store need not be closed: a
  membership saved before its group would name a fact the store does not
  hold. Otherwise any batch is stored, so SEC-1 to SEC-5 hold against every
  store. The fact store's own authorization, and RW-2's combined
  fact-and-object request, are not modelled. The vector `batch-not-closed`
  is a membership saved before its group, not stored; `batch-repeats-stored`
  a batch that repeats stored facts, stored without them. (Until T15a a save
  also checked freshness, and refused a batch that repeated a stored fact.)

**Confirming yields by binding the result (RR-4).** RR-4 asks the replicator
to confirm that the proof yields the content fact, preferably by binding the
fact as the result and checking that a match exists, rather than running the
whole query. Its open question was whether that is cheap enough with the
current inverse algorithm or needs an algorithm of its own. It needs none: the
check is the inverse machinery with the pin at the content fact.
`Proof.confirms` (`Content.lean`) takes each descendant of the specification
(each child specification, with its parent's matches before its own), with
every given held, and each label it projects:

- a label that is a given is bound already, so the given must be the content
  fact, and the matches must have a solution;
- a label that is an unknown is pinned: its match gains `l = __f`, keeping its
  own conditions, existential ones included (`pinUnknown`, the first clause of
  `touchMatches true`), with `__f` bound to the content fact. The pinned
  specification (`Specification.pinResult`) is reordered by `reorderOrSelf`,
  so the read starts at the content fact and walks to the givens, and the
  check asks only whether it has a solution.

`confirms_eq_yields` proves this is `Proof.yields` for every proof whose
descendants are well formed. The proof reads three consequences of
`WellFormed`: a descendant's top-level unknowns are distinct
(`WellNamedMatches.nodup`), none is `__f` (`WellFormed.not_pin`), and no
condition names `__f` (`WellFormed.pin_unused`), so pinning changes nothing
but the one label. `evalMatches_pinUnknown` is the core: pinning `l`'s match
keeps exactly the solutions that bind `l` to the fact. Reordering is
`reorderOrSelf_correct`, already proved for the inverses, and needs no
hypothesis. The projection clause of `WellFormed` is not read: a projected
label that is neither a given nor an unknown is unbound, and names nothing.

When `reorderChecked` refuses, `reorderOrSelf` keeps the pinned specification
in written order. That is still correct, but no cheaper than a full read for
that label: it starts at the givens. It refuses when some match is reached by
no path condition from the pin or the givens, as in a product
(`(g: Group) { d: Document [d->group: Group = g], e: Other } => d`, pinning
`d`). On the random well-formed specifications of `check-content` it never
refuses: 0 of 4289 pinned specifications on seed 1, and 0 of 4316 on seed 2.

`read` runs `Proof.confirms`, not `Proof.yields`, and SEC-1 and
`read_admitted` are still stated against `Proof.yields` (through
`Policy.admits`), so they now say the check is right, not only that the
handler calls it. `Replicator.read_bound` is the step: with a bound proof,
`read` asks what `Policy.admits` asks.

**Every hypothesis on the proof is checked at RR-1.** The proof is
attacker-supplied, so whatever a theorem assumes of it must be refused when
false. The only hypothesis on the proof any content theorem assumes is
`confirms_eq_yields`'s, every descendant well formed. `Proof.bound` checks it
(`isWellFormedDeep`), RR-1's given count, and connectivity (`isConnectedDeep`),
and `Proof.bound_iff` proves it decides `Proof.Bound`, their conjunction;
`read_badRequest` proves `read` answers 400 exactly when the proof is not bound.

**A disconnected proof is refused at RR-1** (jinaga/jinaga-spec#74, decided
2026-11-30). No content theorem uses connectivity (`ConnectedDescendants`):
`confirms` reads a disconnected proof in written order (above), and is still
`Proof.yields`. But every endpoint that takes a specification refuses a
disconnected one (jinaga/jinaga.js#436, jinaga/jinaga-server#250), and a
replicator's query builders rely on never receiving one, so jinaga-server
refuses it at RR-1 (jinaga/jinaga-server#261). Without this conjunct the
spec admitted proofs the implementations answer 400, a departure no vector
exercised. `bound` only refuses more, so SEC-1 to SEC-6 are unchanged and
only `read_badRequest` is restated. The vector `disconnected-proof`
(`(g: Group) { d: Document [d->group: Group = g] x: Group } => d`, which
yields the plan; since jinaga-spec#101, which refuses `x`'s match for
having no path condition, `x: Group [x = h]` with a second given `h`)
expects 400 and catches the mutant that skips the check.
On random histories `check-content` catches that mutant on 216 and 237 of
2000 (seeds 1 and 2). About one random specification in nine is disconnected
and now ends at 400, so the other mutants' counts fall by about a tenth; each
is still caught by the statement its label names. `isConnectedDeep` builds the
specification's feeds, so `check-content` evaluates `Proof.bound` once per
read and gives that memo to every mutant that does not replace `bound`;
the cache and hold handlers still call it directly, and a seed takes several
times as long as before.

**Conditions on a given are refused at RR-1.** Lean's `Specification` has no
conditions on its givens, so no content theorem covers a proof that has them.
jinaga.js's specification type has them, and evaluates them. The TypeScript
store first accepted them and ignored them, so it served
`(d: Document [!E { a: Archived [a->doc: Document = d] }]) { } => d` for an
archived `d`, and a rule proof's (now a user query's) given conditions were
ignored the same way.
Its `bound` now refuses a specification with conditions on any given
(`hasGivenConditions`; a child specification shares its parent's givens),
which answers a reader's proof 400 and makes a user query with them
authorize nothing, as an unbound user query already does. The Lean generator cannot
express such a proof, so `run-content-vectors.ts` checks both on two
port-only cases. A later extension could accept them by reducing them to a
match first (`reduceGivenConditions`, proved to keep what a replica reads by
`read_reduceGivenConditions`). The TypeScript store
calls the deep `isWellFormed` of `ports/typescript/well-formed.ts` instead of
taking a well-formedness check from its harness. The vectors
`ill-formed-child-specification` (a child declares its parent's unknown again,
so the descendant's unknowns are not distinct), `reserved-label` (the
specification declares `__f`) and `unbound-given` (too few givens, and too
many) expect 400.

**Distribution rules are specifications (RR-3).** A rule
`share(share).with(user)` is a share specification and an optional user
query (`Rule`; since jinaga-spec#82's restatement, data rather than a
function the policy supplies). Which rule feed matches which feed is a
skeleton comparison, which reads no store (`Rule.shares`); whether the rule
names `u` is its user query, run with the facts the match assigns and
checked with `Proof.confirms` on `g` (on a bound proof that is
`Proof.yields`, `confirms_eq_yields`, which `admits_stable` reads); a user
query that is not bound counts for nothing, so the policy needs no
well-formedness hypothesis. The engine is the same as the
reader's proof's (RR-3), and so are its inverses, which is what lets a save
invalidate a cached decision (below). The named cases use membership:
`(g: Group) { m: Member [ m->group: Group = g, !E { r: Removal [ r->member:
Member = m, !E { s: Restore [ s->removal: Removal = r ] } ] } ] u: Jinaga.User
[ u = m->user: Jinaga.User ] } => u` (`ContentCases.membersOf`), and
`check-content` the same rule over its random graphs.

**The obligation on distribution rules** (superseded by jinaga-spec#82,
below: a specification with no feeds is now refused, and a given is an
input, so the case below is 403). SEC-1 says the replicator asks the
distribution engine and checks yields, and nothing more. A proof that names
the content fact as its own given, `(d: Document) { } => d` with `d := F`, is
well formed and yields `F` on every store that holds `F` (the vector
`content-fact-as-given`). For that proof, yields is vacuous and SEC-1 is only
as strong as the engine's verdict. With no clauses, `Policy.distributes` is
`true`, the empty conjunction: that is precisely the obligation. The engine
must not authorize a specification merely because it has no feeds to check;
`distribution` must give every specification at least one clause, as the
feeds endpoint gives every specification at least one feed. `check-content`
uses the empty conjunction on purpose, to test the handler's yields check
with rules that admit everyone.

`check-content` runs each statement as written on 1000 random histories per
seed (2000 before jinaga-spec#75; the counts recorded in this file are from
runs of 2000 unless they say otherwise), with a policy in which a content hash is one of three values. Besides
SEC-1 to SEC-5 and `read_admitted`, it checks RR-1 (`read_badRequest`) and
`confirmsIncludes_eq_includes`, which it tests on the handler: for a bound
proof, the handler's check of the key must be `Proof.includes` (before
jinaga-spec#82, `confirms_eq_yields`, with rules that admit everyone). It
also checks `Proof.confirms` against `Proof.yields` and
`Proof.confirmsIncludes` against `Proof.includes` on every bound read, and that a save stores only a fresh batch
(`Replicator.save_fresh`) and keeps the store closed
(`Replicator.run_closed`). The real handlers break none (they are proved). The
counts are in the handlers' table below, from the same run as the cache's.

The seeds are fixed, so every run evaluates the same histories: what the
number of histories buys is margin against a change to the generator, which
replaces them. A mutant caught on n of N histories would be missed by another
N from the same generator with chance about e^-n. At 1000 per seed the rarest
mutant ("look up the object when the hold starts") is caught on 10 and 13
histories (the 2026-12-03 run), so a change to the generator alone turns the
check red with chance well under 0.1%. (Before jinaga-spec#82's fixture, the
rarest was "skip the check that the givens are held", on 4 of each seed.) The last line of `check-content`'s
report names the rarest mutant and that chance. Halving to 500 would raise it
to about 14%. The three mutants that were rarer still, caught on 1 to 3 of
1000, are now reached by cases built for them (below), drawn from a generator
of their own so that the random histories are unchanged.

What each new statement rules out: `confirmsIncludes_eq_includes` every
mutant of the check (one that ignores child specifications refuses an
admitted reader, which `read_admitted` also sees; one that drops the pinned
match's conditions, admits a given, or tests inputs by label serves a reader
whose proof includes nothing, which SEC-1 also sees; one that skips the
givens being held is caught by SEC-1 and SEC-5 as well since
jinaga-spec#82, whose `Policy.ReadAuthorized` asks that the givens be held,
on histories where the rules admit the reader without reading that given);
`read_badRequest` a 400 check that misses an ill-formed child specification,
which `confirmsIncludes_eq_includes` does not cover;
`Replicator.save_fresh` a save that stores a batch that is not fresh, and
`Replicator.run_closed` one that stores a batch naming a predecessor it does
not hold. On the random histories each of the last two is caught by its own
statement alone: the answers they change break none of the others.

One history in three has child specifications (`genChildSpec`). One proof in
eight binds a given to the key read, whatever its type, so that a given the
store does not hold as one is tried, and each history reads one proof whose
child specification declares its parent's unknowns again. Random
specifications rarely yield a document, so only 48 of 82000 random reads are
served on seed 1 (61 on seed 2) before jinaga-spec#82, and the success path is
thin there; with the fixture, 1999 of 49415 reads are served on seed 1 (1906
of 48990 on seed 2). The vectors
cover it: `vectors/content/` holds 46 named histories (as of jinaga-spec#82)
on one documents-in-groups model, among them the documents read as a child
specification, a proof projecting both a given and an unknown, a pinned match
with an existential condition, a given the store does not hold, and (for the
cache, below) a revocation, a restore, a given arriving, a batch whose facts
change a result only together, a batch that is not fresh, and one that is
not closed. Each is checked to catch the mutants it names, and together they
catch every mutant of the handlers', the cache's and the hold's.
`ports/typescript/content-store.ts` is a reference port that passes them,
computing inclusion with the port of `Proof.confirmsIncludes`
(`ports/typescript/content-proof.ts`), which the harness also checks against
each vector's `includes`.

### The content hash (jinaga-spec#64)

`Policy.hash` stays abstract, and no theorem changes. But a client hashes a
blob when it stages it (CW-1), a replicator while it streams the upload
(RW-5), and a client again on arrival (CR-7), so the libraries must agree
byte for byte. The content hash is defined (`vectors/README.md`) as the fact
hash's digest and encoding applied to the object's raw bytes, with no
serialization: standard, padded base64 of SHA-512.

The fact hash is read from jinaga.js 6.17.0 as published on npm (`npm pack
jinaga`): `computeObjectHash` (`src/fact/hash.ts`, lines 53 to 59) hashes the
canonical string with `computeStringHash` (`src/util/encoding.ts`, lines 5 to
10), which takes the string's UTF-8 (`@stablelib/utf8`), its SHA-512
(`@stablelib/sha512` 1.0.1) and `encode` of `@stablelib/base64` 1.0.1, the
standard alphabet with `=` padding. `npm run content-hash` checks the vectors
against those primitives when `JINAGA_JS` names a checkout; it passed against
that package with its dependencies installed. jinaga.net's fact hash is
unverified: no checkout was available.

The content hash has no prefix or other domain separation from fact hashes,
and needs none. Nothing is looked up by content hash: an object is stored and
read under its content key, a `FactId` (ST-1). A read depends on the fact
store and, among objects, only on the one under that key (`read_isolated`,
SEC-4: two replicators with the same store and the same object under the key
answer alike). A content hash can equal a fact's hash without any collision:
upload a fact's canonical string and the two are equal by construction. The
argument therefore rests on SEC-4 and ST-1, not on collision resistance:
since no read path takes a hash as a key, equal strings cannot be confused.
A prefix added for safety would only break agreement with the libraries that
hash the bytes as they are.

`computeStringHash` itself is not the content hash: it takes a string, and
bytes that are not valid UTF-8 do not survive decoding. The runner checks
that `computeStringHash` of `not-utf8`'s lossily decoded text differs from its
content hash.

### Content is read through rules that cover every feed (jinaga-spec#82)

Superseded by jinaga-spec#88 (next section), on 2026-12-04: content is no
longer decided by feeds, and skeletons are replaced by canonical forms. This
section records the rule as it stood.

Production admitted, for an authenticated stranger, `(d: Document) { x:
Document [x = d] } => x` with `d` bound to a document, and two more proofs
like it (jinaga/jinaga-server#280). The spec allowed it too: with no clauses
`Policy.distributes` was the empty conjunction, and `Proof.confirms` accepted
the key at any projected label, so a given or an alias (`x = d`) could hold
the key without the rules ever being asked about a feed that reaches it.

**The rule** (restated by the maintainer on 2026-12-03; `docs/status.md`). A
content read by an authenticated user with a bound proof is admitted iff:

1. **Consistency.** The proof's specification has at least one feed
   (`Specification.feeds`: `buildFeeds (withDistinctLabels s)`), and every
   feed `f` has a rule `R` and a feed `f'` of `R`'s share specification with
   `skeletonsEqual (skeletonOf f') (skeletonOf f)`, under whose assignment
   `assignmentOf` (each given of `f'` takes the fact of `f`'s given at the
   same skeleton fact) `R` has no user query or its user query yields the
   reader (`Rule.covers`). Different feeds may be covered by
   different rules; no feeds is refused (`read_feedless`).
2. **Inclusion.** Some descendant's result binds the key to a projected
   label whose skeleton fact is not an input: not a given, and not an alias
   of a given (`Proof.includes`, `Specification.isInput`).

`read_authorized` states both, written out as `Policy.ReadAuthorized`: an
authenticated `u`; at least one feed; every feed with a rule feed of an equal
skeleton under whose assignment (`assignmentOf`) the rule shares with
everyone or its user query yields `u`; and a descendant's solution binding a non-input
projected label to the key. `cached_read_authorized` restates it for the
cached replicator; `held_authorized` concludes `Policy.admits`, from which it
follows.

**The model.** `Policy.distribution` (a function from a feed to rule proofs)
is gone: a policy holds concrete rules (`Rule`: a share specification and an
optional user query), and the replicator computes the match itself.
`Skeleton.lean` is a line-for-line model of jinaga.js's
`skeletonOfSpecification`, `skeletonsEqual` and `compareSets`
(src/specification/skeleton.ts, src/distribution/distribution-engine.ts,
6.18.0), but for the two bugs below, and `ports/typescript/skeleton.ts`
ports it. The conformance probe's new
`skeleton` check compares the port with jinaga.js on every feed of every
content vector's specification and rules' share specifications: all 480
agree, nested not-exists included, but for the five that differ only by
identity edges (#478, below). Deliberate differences, documented in
`Skeleton.lean`: a path condition whose right-hand label has no fact names
fact 0 rather than throwing, and the two sides' types are not checked (a
bound proof can reach either, vectors `label-before-walk` and
`type-mismatch`, and is refused with 403 where jinaga.js throws; since
jinaga-spec#101 `label-before-walk` is not bound, 400); outputs are not recorded, since equality does
not read them; and the user query is run with the facts the assignment gives
the share specification's givens, matched to the rule feed's givens by
name (`Rule.userProof`), not by position (below).

`Proof.yieldsWhere` and `Proof.confirmsWhere` take the label selector as a
parameter, so `yields`/`includes` and `confirms`/`confirmsIncludes` are one
definition each and one proof (`confirmsWhere_eq_yieldsWhere`,
`Proof.yieldsWhere_iff`, `yieldsWhere_stable`), with the four named facts as
one-line corollaries.

**The leaf rule, rejected.** The first version of #82 (2026-12-02, commit
64a922b) admitted the key only as a feed's leaf, the unknown its last match
introduces. It was proved, and rejected: it refuses `{doc=d comment=c}` with
the key at `d`, an earlier unknown of a feed that the reader may see, and it
made a predecessor walk or an alias the leaf of a feed whose last match it
was. The inclusion test above replaces it, and `Specification.leaf`,
`Proof.delivers`, `Proof.confirmsLeaf`, their lemmas and the leaf hypothesis
of `Proof.bound` are deleted. `key-at-an-earlier-unknown` is now admitted.

**Hypotheses, and their checks.** No new theorem adds a hypothesis on its
input. `read_authorized` and `Rule.covers_sound` have none;
`confirmsIncludes_eq_includes` needs every descendant well formed, as
`confirms_eq_yields` did, which `Proof.bound` checks (`Proof.bound_iff`), the
port checks (`bound`), and the vectors' 400 cases refuse; `Proof.bound` lost
its leaf conjunct, so it is exactly the given count, `isWellFormedDeep` and
`isConnectedDeep`. A user query is checked with the same `Proof.bound` before
`Proof.confirms` reads it (`Rule.covers`). `distributes_stable` and
`admits_stable` take `Proof.mayChange` of each user query that may cover a
feed (`Policy.userProofs`), which is what `Policy.invalidates` computes.

**Reactive (RR-6).** `Policy.reactive` is `!distributes`, at least one feed,
and every feed with the skeleton of some rule's feed (`Rule.shares`, which
reads no graph). `Rule.covers_shares` gives `denied_final`.

**Mutants** (`ContentMutants.lean`, written before the statements; counts in
the handlers' table below). Each is caught by the statement its label names,
on the random histories and on a named vector:

- skeletonContains in place of equality (`sub-feed-not-covered`);
- decide whether a label is an input by its name, so an alias of a given
  passes (`alias-of-a-given`);
- ask one rule to cover every feed: refuses more, so `read_admitted`
  catches it (`feeds-covered-by-different-rules`);
- distribute a proof with no feeds (`predecessor-without-feeds`; on
  `alias-without-feeds` the key is an input, so inclusion refuses it too);
- include the key at any projected label, a given included
  (`content-fact-as-given`, `given-and-unknown-projected`);
- skip the user query (`reader-not-distributed`);
- ignore not-exists conditions in the skeleton comparison
  (`filter-differs-from-rule`). Comparing nested not-exists conditions
  too is not observable: a feed's filters are levels with path conditions
  only (`buildFeeds_feedShape`), so there is no such mutant;
- ask the rules about the first feed only (`rules-asked-of-every-feed`);
- no inclusion check, no distribution check, the top-level specification
  only, drop the pinned match's conditions, skip the givens being held.

The #311 mutant (synthesize a feed for each projected given) is dropped: a
synthesized feed with no matches has an empty skeleton, which no rule feed
has, so it changes no decision.

**Why check-content needed a memo.** The rule recomputes each rule's feeds
and every skeleton on every decision, and `check-content` asks for one on
every read of every mutant: 1000 histories ran past ten minutes.
`ContentMutants.Prepared` computes the rules' feeds and skeletons, the
proofs' feeds and the user queries' `Proof.bound` once per history, and the
mutant families read through it; `check-content` throws unless
`Distribution.distributes {}` is `Policy.distributes` and `Prepared.reactive`
is `Policy.reactive` on every read, and the cache and hold families agree with
`Cached.step` and `Holding.step` on every request. The spec is unchanged.
The fixture gained four reads: user 101's after the revocation (a rule feed
of the same skeleton whose user query does not name him), a filter that
differs from every rule's in a role, and a document with no object whose
content hash matches one stored, for the user-query, not-exists and SEC-4
mutants.

**jinaga.js: two bugs, fixed in the spec** (2026-12-03, pending
jinaga/jinaga.js#477 and #478). Both let a reader through whose proof's feed
does not equal a rule's feed under the maintainer's requirement (every feed
equal to a rule's feed, and that rule's user query yields the reader). The
first version of #82 copied both, to match jinaga.js's decisions; SEC-1 was
proved against the model as it was, so it admitted these readers too. Both
are confirmed end to end on 6.18.0 with the conformance probe's `read` check
(`DistributionEngine.canDistributeToAll` over a `MemoryStore`) on the fact
read vectors `swapped-givens` and `dropped-identity`, which jinaga.js answers
200 where the spec answers 403; `archived-documents`, the positive control,
agrees.

- *Every type-matching assignment is tried* (jinaga/jinaga.js#477).
  `canDistributeToAll` runs the user query under every assignment
  `permutationsOf` gives, which matches inputs by type only. Equal
  skeletons already fix the correspondence: the rule input at fact index
  `k` stands for the target input at fact index `k`. With the rule
  `(a: Group, b: Group) { d: Document [d->primary: Group = a,
  d->secondary: Group = b] } => d` shared with `a`'s owner, Alice owning
  group 4 and Mallory group 5, and one document primary in 4 and secondary
  in 5, jinaga.js admits Mallory through the swapped assignment. The spec
  now tries the single assignment `assignmentOf` (`Skeleton.lean`): each
  rule input, as its given position, with the fact bound to the target's
  input at the same fact index, and none, so the rule does not cover the
  feed, if the target has no input there, or if one rule given would take
  two facts. That happens when a given is named twice: the walk forgets a
  given first met inside a not-exists condition, so meeting it again adds a
  second input of the same given position, and a target with two different
  givens at those two fact indices has an equal skeleton. Taking the first
  fact admits the owner of a group the rule does not name for the comment;
  jinaga.js admits that reader too (vector `given-named-twice`, with the
  positive control `comments-in-the-shared-group`; mutant "let a rule given
  named twice take two facts"). `Rule.userProof` still matches
  the rule feed's givens to the share specification's by name. Vectors
  `swapped-givens` (content and fact read): Alice admitted, Mallory refused.
  A second effect in jinaga.js: givens reordered by `buildFeeds`
  (`(a: Group, b: Folder) { d [d->folder = b, d->group = a] }` has the feed
  `(b, a)`) misalign the first user-query read, which then finds no one; the
  read is still admitted through a later assignment, so it shows no wrong
  answer on its own.
  `permutationsOf` moved to `ContentMutants.lean` as the mutant "try every
  type-matching assignment of the givens".
- *A zero-role path condition on a known unknown is dropped*
  (jinaga/jinaga.js#478). In `addPathCondition`, a condition with no roles
  on either side whose unknown is already known adds no edge, so `e = d`
  vanishes: `(g: Group) { d: Document [d->group: Group = g] e: Document
  [e->archive: Archive->group: Group = g, e = d] } => e` and the same
  without `e = d` have equal skeletons, and a rule sharing the first with
  the group's owner covers the second, which returns documents of other
  groups sitting in the group's archive. The spec's walk now adds an
  identity edge, an edge with no role (`SkeletonEdge.role : Option Name`,
  `none`), from `d`'s fact to `e`'s, so the two skeletons differ. An
  `Option` role, not a reserved role name, so no path condition's own role
  can forge one. `skeletonsEqual` compares it as any other edge, and so do
  its consumers, `Rule.shares`, `Policy.reactive` and `denied_final`,
  unchanged. It adds no fact, so `Specification.isInput` is unchanged: `e`
  keeps its own fact, and is not an input, as the maintainer decided
  (vector `alias-after-a-path`, whose rule has the same skeleton as its
  proof, still admits). Vectors `dropped-identity` (Alice refused the other
  group's document, and her own) and `archived-documents` (the rule's own
  specification: Alice admitted, Mallory refused). The mutant "drop a
  zero-role path condition on a known unknown" compares jinaga.js's
  skeletons, `Skeleton.withoutIdentities` (`ContentMutants.lean`): no
  identity edges, every edge renumbered as if they had never been added.
  The converse changes too: a read whose feed adds an `e = d` the rule
  lacks, a strictly narrower feed, is now refused where jinaga.js admits
  it, as skeleton equality requires.
  The probe's `skeleton` check reports a feed whose skeletons differ only
  so as this divergence, not a problem; on the content vectors it does so
  for `alias-after-a-path`, `archived-documents` and `dropped-identity`'s
  rule.

The theorems kept their shape: `Rule.covers_sound`, `Policy.Consistent`
(and so `read_authorized`, `readFacts_authorized`, `cached_read_authorized`)
state `∃ a, assignmentOf … = some a ∧ (…)` in place of `∃ a ∈
permutationsOf …, …`. Neither change adds a hypothesis: a missing input is a
refusal, not an assumption. Both mutants are caught by SEC-1 (and SEC-5) on
`check-content`'s fixture, which gained the two repros (groups 840 and 841
owned by users 100 and 101, document 842, archive 843 with documents 844 and
845), and by `readFacts_authorized` on its fact reads; counts in the tables
below. The TypeScript fact read runner catches both too, from
`ports/typescript/jinaga-skeleton.ts`, which ports the two jinaga.js
behaviours for it and for the probe.

**jinaga.js: suspected bugs, recorded and not copied.**

- *An unknown right-hand label throws.* jinaga.js throws "Label ... not
  found"; the model names fact 0. A bound proof can reach it (vector
  `label-before-walk`; jinaga.js's parser rejects the text, but not the
  JSON); it is refused with 403, since no rule feed has fact 0. Since
  jinaga-spec#101 RR-1 refuses that vector's proof (400), as jinaga.js's
  parser refuses its text: `x` has no path condition. A
  not-exists condition whose sides differ in type throws too, and is
  refused the same way (vector `type-mismatch`). Not filed: jinaga.js
  refuses both specifications with an error (the second already at parse
  time), so it differs from the spec only in the error, not in what it
  returns.

**Vectors** (`vectors/content/`). New: `feeds-covered-by-different-rules`,
`sub-feed-not-covered`, `filter-differs-from-rule`, `shared-with-everyone`,
and `ban-and-unban` (admitted, refused under a `Ban`, admitted after its
`Unban`, refused under a second `Ban`; Eve refused).
Renamed: `alias-not-a-leaf` to `alias-without-feeds`,
`predecessor-not-a-leaf` to `predecessor-without-feeds`,
`alias-beside-a-feed` to `alias-of-a-given`, `leaf-of-a-feed` to
`documents-of-a-group`, and `earlier-unknown-of-a-feed` to
`key-at-an-earlier-unknown`, now admitted. Each read carries `includes` in
place of `delivers`, and each rule is `{share, user}`.

### Content is decided by the rules' own specifications (jinaga-spec#88)

**Why the feed rule fell.** A feed flattens conditions into matches, so a
proof can be covered by a rule's feeds without being the rule's
specification. Under a rule sharing a group's documents with no Ban, the
proof `(g) { d [d->group = g] b: Ban [b->doc = d] } => d` read the banned
document; under a rule sharing documents that have a comment, the proof of
their comments read the comments (`ban-as-a-match`, `comment-as-a-match`).
Both broke T4 on 0d0d923, and the randomized check's mutant "decide by feeds"
is the rule as it stood.

**The rule.** `Policy.admits` (`Content.lean`): some rule `R`, some
descendant `d` of the proof's specification and `d'` of `R.share` with
`d.correspondences d'` nonempty (`Canonical.lean`), such that under the
assignment `a` a correspondence fixes, `R.names g u a`, and `d'.keyProof a`
is bound and `Proof.confirms` the key. `keySpec` runs `d'`'s matches with the
givens they use, projecting every unknown, so the decision reads neither the
proof's projection nor the rule's (T5).

**Canonical forms** (`Canonical.lean`, `Proofs/Canonical.lean`) replace
skeletons for feeds and content alike:

1. Merge the facts a level's equalities join, as union-find, unless the class
   holds two outer labels or two types. Inside a negative condition, an
   equality between two outer facts is kept as an edge: merging there would
   erase the condition.
2. Record the level's facts, the outer facts an unknown was merged into (the
   tuple's givens), its edges, and its conditions' forms.
3. Compare forms up to a bijection of labels, so match order, condition order
   and an alias merged by hand do not matter.

`correspondences_sound` proves equivalent forms have the same solutions under
the correspondence; `correspondences_refl` that a canonical specification
corresponds to itself.

**What is proved.** T1 `feed_relevant`, T2 `load_served` and `serve_served`,
T3 `reads_relevant`, T4 `read_returned` (with `cached_read_returned` through
the cache), T5 `admits_erase`, `admits_rules_erase`, `reactive_erase`,
`distributes_erase`, `feed_erase` and `read_erase`, T6
(`read_objects_returned`, `cached_read_events`, with `held_noninterference`,
`denied_final` and `readFacts_final`; on the fact store see "T6 on the fact
store" below), and T7 `feed_own`, `content_own` and
`content_equivalent`.

**What is not.** Intersected feeds are not modelled; T1 is false of them
("Intersected feeds are not sound", below). T6 on the fact store is
proved for stores written with the shared part first, and
`Proofs/StoreOrder.lean` extends it to any order of the same facts; its
content read assumes a policy the loader accepts (jinaga-spec#101, "A
policy is validated when it is loaded", below).

**T6 on the fact store (jinaga-spec#92, 2026-12-04).** The statement is
about two stores, `H ++ B` and `H ++ B'`. A first version was one-sided
("the answer on `H ++ B` is the answer on `H`") and asked that each rule
name `u` on `H` as on the whole store. That is false of the `H` it was
meant for: on `[groupA, plan]`, which holds every fact tupled for Alice and
the givens of her read, no rule names her, because her membership is in no
tuple. A user query reads facts that need not be relevant, so "which rules
name `u`" is an input beside `H`, not a property of it.

`Policy.Hidden P u H B` says `B` is the part of the store `H ++ B` that `u`
is not shown: it is fresh to `H` (a store holds each fact with its
predecessors), and holds no fact tupled for `u` on the store. With `H` the
facts tupled for `u` and a request's givens, each with its ancestors, `B`
is the rest. The two-store theorems take `Hidden` of `B` and of `B'`, givens
that neither holds, and that the rules name `u` alike on the two stores
under the assignments the request's correspondences fix; they conclude the
same answer, a refusal included.

| answer | theorem | hypotheses |
|---|---|---|
| feed decision | `covers_congr` | the rule names `u` alike under `Rule.assignments` of the feed (no `H`) |
| fact read decision | `distributes_congr` | the same, of each feed of the proof (no `H`) |
| whether a content read is held | `reactive_congr` | the rules name `u` alike under each assignment `Rule.Assigns` fixes for the proof (no `H`) |
| content decision, content read | `admits_local`, `read_local` | two stores; the naming alike under `Rule.Assigns`; every rule connectable (a loaded policy's are, `Policy.connectable_of_isValid`) |
| fact read | `readFacts_local` | two stores; the naming alike of each feed; the results are compared up to the order of rows |
| fact read results | `reads_local` | one store: `Hidden`, givens outside `B`, the read is bound and admitted (T3) |
| feed endpoint | `feed_local` | two stores; the naming alike under `Rule.assignments`; pages are compared as sets of tuples |
| page of a covered feed | `page_local` | one store: `Hidden`, givens outside `B`, the rule covers the feed on `H ++ B` |
| `/load` | `load_local`, `load_local_of_tupled` | one store: `B` fresh, and the pages recorded as served to `u` name no fact of `B`; or `Hidden` and every fact recorded as served to `u` tupled for `u` on the store (the session's duty) |

Since jinaga-spec#101 a bound proof has every match rooted (`Proof.bound`),
so the fact read's rows need nothing of the proof beyond what RR-1 checks;
since jinaga-spec#104 a rule's feeds come from writings that are well formed
and rooted, so the feed endpoint needs nothing of the rules; and the content
read needs `Rule.Connectable` of each rule, which the loader checks.

`admits_local` goes through `admits_iff` (jinaga-spec#94), a new
`withDistinctLabels_descendant` (each descendant of a specification has a
descendant of the renamed one whose solutions bind the same facts, so the
rules need not declare each label once) and `flatFeeds_cover`: a solution of
a rule's descendant on the whole store binds facts of that rule's feeds,
which are tupled.

`page_local` holds of every feed a rule covers, through any correspondence.
A first version covered only a rule's own feed run with givens under which
the rule names `u`, and `Rule.covers` serves more: `documentsInBoth(a, b)`
shared with the members of `a`, requested as the rule's own feed with the
givens the other way round, is covered through the correspondence that
swaps them. `correspondences_sound` now also says that the solution of the
requested feed is one on every graph on which its corresponding solution of
the rule's feed is one. So whatever keeps the rule's feeds' solutions from
`H` to `H ++ B` (`feeds_local`, `Proofs/Page.lean`: a filter that failed
only on the whole store would have a witness that, with the feed so far, is
a tuple of the excluding feed the walk emitted there) keeps the requested
feed's. The step that was missing is that an environment satisfying a
level's form binds each node as the solution read from it does, which
follows from the two directions of `level_ok`.

`load_local` needed `/load`'s ancestor walk to be complete
(`ancestorsOf_complete`), where T2 used only that it is sound.

Not proved: anything of two stores on which the rules name `u`
differently. What this section first left open, that a policy meets the
hypotheses on its rules, that a store's order does not matter, and that the
facts recorded as served are still tupled, jinaga-spec#101 closes (below).

`check-content` checks `admits_local` as stated: for each reader, `H` is the
facts tupled for the reader (under assignments that give each given a fact
of its type) and the givens of the reader's reads, with their ancestors;
`B` is the rest of the store; and `B'` is the least of three candidates
(nothing; the facts of the user queries' types that have the reader as an
ancestor; all facts of those types) for which `B'` is hidden from the reader
and the rules name the reader alike under the proof's assignments
(`localStores`). Every history's policy loads (jinaga-spec#101), so it
asserts on every history. Two
mutants are caught by it: one refuses the content of a fact a `Tombstone`
names, a type no rule reads (vector `tombstone-outside-the-rules`), and one
refuses every reader while another user's membership is removed, a
`Removal` being a type the user queries read (vector
`removal-of-another-member`). The check takes Tupled over assignments by
type, where `Policy.Tupled` quantifies over every assignment, and compares
decisions on stores it lists `H` first. `check-feeds` checks `feeds_local`
(`page`) on the replicas it builds for `cover`, on the named feed cases too,
and scores the mutants of `buildFeeds` against it. `check-content` also
checks `readFacts_local`, `feed_local` (`page_local` for every feed of a
fact read, a rule's own or not) and `load_local` on the same pairs of
stores (jinaga-spec#101).

**Which assignments the check tries (jinaga-spec#94, 2026-12-04).** T4
quantifies over every assignment of a rule's givens, so by itself it does not
say which ones the check tries: a mutant that tries every assignment of the
same types (jinaga/jinaga.js#477), or compares forms more loosely, admits
only keys in Returned and passes T4. `admits_iff` (`Proofs/Content.lean`)
closes that: `Policy.admits` holds exactly when, for some rule and some
descendant `d'` of its share specification, some assignment a correspondence
of a descendant of the proof to `d'` fixes (`Rule.Assigns`) names the reader
(`Rule.names_iff`: no user query, or a bound one that yields them) and binds
the key (`Specification.Binds`: `d'` passes `Specification.isKeyRunnable`,
its key specification well formed (well formed and connected until
2026-12-04, below), the givens `d'` uses held by the store, and a solution of `d'`'s matches binding
an unknown to the key). It is `Policy.Returned` with the assignment held to
those the proof's shape fixes, and with three conditions Returned leaves
out: a user query that is bound (`Rule.Names` asks only that it yield the
reader), held givens, and a key specification the engine can run. Both
directions were already there as `keyProof_sound`, `keyProof_complete` and
`content_equivalent`; the theorem only states them as one equivalence
(`keyProof_iff` for the key), and `read_returned` and `content_equivalent`
are now its corollaries.

*The three conditions are each reachable with a bound proof.* A review
asked whether the key specification's check could fail at all once a bound
proof corresponds to the rule's descendant. It can, both halves, because a
canonical form records neither what a label is called nor the order the
matches are written in:

- a rule that names an unknown `__f`, the reserved label, has the canonical
  form of the proof that names it `d`, and its key specification is not
  well formed (`rule-declares-reserved-label`);
- `isConnectedDeep` asks that every feed be joined, and a feed that stops
  at a negative condition holds the matches written before it. A rule
  `(g, u) { d: Document [d->group = g] a: Author [a->user = u, !E { Ban }]
  c: Comment [c->doc = d, c->author = a] }` has a feed `d, a, Ban` with
  nothing joining `d` to `a`; the proof with `a` written first has the feeds
  `a, Ban` and `a, d, c`, is bound, and has the same canonical form
  (`rule-feed-not-joined`). The rule returns nothing through it; written
  author first, it returns the comment.

So admission was not invariant under reordering a rule's matches, though the
canonical form is. This commit recorded it as #55 applied to a rule, not
decided; it was decided the same day as a defect, and the connectivity
check on a rule's descendant is gone (below, "A rule is read as its
canonical form"). A rule whose user query is not bound names no one
(`user-query-not-bound`). Each of the conditions has a mutant that skips the
check and a vector that catches it.

`check-content` tests the only-if half of `admits_iff` on every bound read
by an authenticated user: it reports `admits_iff` when a mutant admits a
read and the right side fails. The right side is the decision with nothing
changed, written as the theorem's right side is (the assignments of
`Rule.Assigns`, `Rule.names`, and `Specification.Binds` clause by clause;
`Admission.admits`), which the check also confirms is `Policy.admits` on
every read. The other half, a mutant that refuses where the right side
holds, is `read_admitted`'s: the reader the rules admit is not served. The
mutants that only the vectors caught are now caught by `admits_iff`:
matching a rule specification that contains the proof's, ignoring not-exists
conditions, nested conditions or the facts merged into givens, trying every
assignment by type, dropping a zero-role path condition, and skipping the
check that the rule's givens are held. Taking only the first correspondence
refuses a reader the rules admit, so `read_admitted` catches it.

Most of those are caught through the fixture, which is one fixed scenario
appended to half the histories, not through the random histories. The
change added five reads and three rules to it, and each is needed, measured
by dropping each in turn on seed 1's first 150 histories (82 of which end
with the fixture):

| fixture entry dropped | mutant | caught on, with and without |
|---|---|---|
| read of 870, `documentsInBoth`, through the second correspondence (or its rule) | take only the first correspondence | 82, 0 |
| read of 872, `primaryAndSecondary`, groups the other way round | try every type-matching assignment | 83, 1 |
| read of 844, `archivedDocuments` less `e = d` | drop a zero-role path condition | 82 by `admits_iff`, 82 by `read_admitted` only |
| read of 802, the group in the tuple | ignore the facts merged into givens | 82, 0 |
| read of 824, a condition that differs only inside it (or its rule) | take the conditions' keys without the conditions inside them | 82, 0 |
| rule sharing `documentsBesideGroup` with everyone | skip the check that the givens are held | 82, 0 |

So on that run the random histories reached one of these six mutants, once.
An earlier version of this section said four reads and listed four shapes;
it left out the read of 844 and the rule. The three mutants added in review
(a user query, or a key specification, run without the check that it is
bound, well formed, or connected) are caught the same way, on the 82
histories that end with the fixture, by three more reads and rules, and on
no other history of that run. On 1000 histories each is caught on 488
(seed 1) and 489 (seed 2), by `admits_iff`, and the real handlers break no
statement. (The third, the connectivity check, is now the real decision's
absence; its mutant is the old decision, below.)

**Rejected along the way.**

- *Admitting the key at a non-input label of the proof* (#82's inclusion
  test): it admits a given the rule never matches, and refuses
  `alias-after-a-path` in one order of its conditions. The test is whether
  the rule's solution binds the key to an unknown.
- *Taking only the first correspondence*: a symmetric rule then admits only
  one of the assignments its symmetry relates (`symmetric-givens`).
- *Checking the key against the proof's projection*: breaks T5; caught by
  `admits_erase` on every history (`deleted-behind-the-projection`).

**The randomized check.** `check-content` checks T4 against an oracle that
enumerates every assignment of a rule's givens to the proof's given facts
(`returned`), T5 on every read, and states every statement against the rules'
own decision. Before this change it compared each mutant with the mutant's own
correspondences, so a mutant that changed them could never break SEC-1,
`read_admitted` or the fact read's statements (fixed in part 1 of the stack).
Its generator now bounds a feed to six facts: same-type bijections cost `n!`,
and an eight-fact feed took minutes and gigabytes. A thousand histories take
about eight minutes per seed, as before.

**Divergences.** Confirmed with the conformance probe (`canonical`, `read`
and `sql` checks) on the vectors named, at jinaga.js 6.18.0 (`0346f5b`):

| | vector | jinaga.js and jinaga-server | the spec |
|---|---|---|---|
| jinaga/jinaga.js#362 | `reordered-matches` | the two orders' feeds have different skeletons; the `read` check still admits Alice, so the numbering does not show on this read | equivalent, admitted |
| jinaga/jinaga.js#477 | `swapped-givens` | admits Mallory through the swapped assignment | refused |
| jinaga/jinaga.js#478 | `merged-under-the-alias-rule`, `alias-under-the-merged-rule` | skeletons differ: `/read` answers 403 to Alice | equivalent, 200 |
| tuple ignored | `alias-beside-members` | skeletons equal: `/read` answers 200, with the document in the tuple beside the member | the tuples differ, 403 |
| intersected feeds | `comments-beside-a-shared-feed`, `removals-beside-a-shared-feed` | jinaga-server's router serves an intersected feed to its owner without a check (traced from its source, not run); the `intersect` check runs jinaga.js's intersection on a `MemoryStore` and finds in its feeds facts no rule shares with the reader (jinaga-spec#93, below) | the read refused, and each feed no rule covers |
| jinaga-server SQL | `alias-beside-members` | `sqlFromFeed` on jinaga.js's feed selects `f1.hash`, the document, beside the member (`hash1`, `hash3`), so the feed hands the reader the document's hash; built only, no database | refused |
| jinaga/jinaga-server#280, #311 | the content cases | state the content rule for production against feeds and `isInput` | to restate against Returned |

None of these is filed; drafts wait for the maintainer.

**The port.** `ports/typescript/canonical.ts` ports `Canonical.lean` line for
line and replaces `skeleton.ts` and `jinaga-skeleton.ts`, which are removed;
the sections above that name them describe the port as it stood. The content
store decides by `contentMatches` and `returns`, the fact read by
`assignments` and `covers`, and the fact read runner's two jinaga.js mutants
(every assignment by type, an alias dropped) are now transforms of the
canonical comparison. The port passes all 71 content vectors and 25 fact read
vectors, each read's `feeds` included, and catches all nine fact read mutants
(the ninth, "admit when some feed is covered", from jinaga-spec#93).

### Intersected feeds are not sound (jinaga-spec#93, 2026-12-04)

When `canDistributeToAll` refuses a subscription, jinaga-server tries
jinaga.js's `intersectForSubscribe` (`verifyDistributionOrIntersect`,
`src/authorization/authorization-keystore.ts`). For each rule with a user
query, one of whose feeds has the skeleton of *some* feed of the
specification, and whose user query's givens match the specification's in
number and type by position, it builds a branch
(`intersectSpecificationWithDistributionRule`): the specification with a
given `distributionUser: Jinaga.User` added, and the user query's matches,
unknowns renamed `dist_*`, placed before its own, the projected user pinned
to `distributionUser`. The router remembers who owns each feed of each branch
and serves it to that user through `feedPreVerified`, which runs no
distribution check (`src/http/router.ts`, `queryFeed`). The stated reason is
that the lifted user query makes the specification filter itself.

**Evidence.** The router's path was traced from jinaga-server's source
(`5d76ad7`), not run: no jinaga-server, and none of its SQL, was executed.
What was run is jinaga.js 6.18.0's `intersectForSubscribe` and `buildFeeds`,
each feed read from a jinaga.js `MemoryStore` (the probe's `intersect` check,
below). The claims about what a reader receives rest on the two together.

The specification does not filter itself, for two reasons, each with a
vector. The spec refuses the reads, and the vectors' `feeds` record what its
feed endpoint (`Replicator.feed`) answers the reader for each feed of the
read, by the same `Rule.covers`: no feed that is not some rule's feed is
served.

1. **One feed selects the rule, every feed is served.**
   `comments-beside-a-shared-feed`: the only rule shares a group's documents
   with its members. Alice, a member, asks for the documents with their
   comments in a child specification. The documents' feed is the rule's, so
   the rule is taken and the whole specification is intersected. Its feeds
   are gated by Alice's membership, which she has, and one of them holds the
   comments: jinaga.js's intersected feeds hold `Comment 21`, beside
   `Document 10` and her own `Member 40`. The spec's feed endpoint serves
   her the documents' feed, `[[10]]`, and refuses the comments' feed.
2. **The user query's own feeds are served.**
   `removals-beside-a-shared-feed`: the same rule, whose user query excludes
   a membership with an unrestored `Removal`. Mallory, a member of another
   group, asks for group A's documents, the rule's own specification. The
   intersected specification has a feed for the lifted negative condition,
   `(g: Group) { dist_m: Member [dist_m->group: Group = g] dist_r: Removal
   [dist_r->member: Member = dist_m, !E { dist_s: Restore [...] }] }`. It
   does not use `distributionUser`, so nothing in it depends on who asks.
   Read with group A, it holds `Member 45` and `Removal 46`: Eve's membership
   of group A and its removal. Eve herself, asking the same, gets the same
   two facts, her own, and no document: the feeds that lead to the documents
   use `distributionUser`, and the negative condition empties them for her.
   The spec refuses both readers the read and its one feed.

None of these facts is in Relevant(u, G) (`Policy.Relevant`,
`Proofs/Serve.lean`): no rule's share specification has an unknown of type
`Comment`, `Member` or `Removal`, and none of them is a predecessor of a
document. That last step is an argument, not a Lean theorem: what Lean
decides is that the fact read refuses the reads (the vectors' `expected`)
and what the feed endpoint answers for each of their feeds (the vectors'
`feeds`).

**What the vectors pin.** `expected` is the `/read` answer, which jinaga.js's
`canDistributeToAll` already gives on both vectors, so it alone does not
tell a replicator with the bypass from one without. `feeds` does for the
first reason: a replicator that serves every feed of a subscription once one
feed selects a rule answers 200 where `comments-beside-a-shared-feed` (and
`given-named-twice`) says 403. The fact read mutant "admit when some feed is
covered" (`any` for `all` over the feeds, in the read and at the feed
endpoint) is that replicator, and `comments-beside-a-shared-feed` declares
it. The second reason is not pinned by a vector: the leaking feed of
`removals-beside-a-shared-feed` is not a feed of the read's specification
but of the intersected one, which the spec has no model of. The vector says
only that the read and its one feed are refused, for Mallory and for Eve;
the probe is what shows the leak.

So T1 does not extend to the intersected feeds jinaga.js builds, and the
question of jinaga-spec#93 is settled against serving them unchecked.
Reproduce with

```bash
cd ports/typescript
npx tsx ../../.claude/skills/jinaga-conformance/scripts/probe.mts intersect ../../vectors/fact-read
```

which replays each vector's saves into a jinaga.js `MemoryStore`, runs
`intersectForSubscribe` for each read the vector refuses, and reads every
feed of every branch with the givens it uses, as `feedPreVerified` passes
them. It reports the facts those feeds hold other than the givens, the
reader, and the tuples the vector's `feeds` serve the reader. On jinaga.js
6.18.0 it reports three reads, of exactly those two vectors:

```
comments-beside-a-shared-feed.json: step 3: the spec refuses the read, and jinaga.js's intersected feeds hold Comment 21, Member 40, which the spec's feeds do not serve the reader
removals-beside-a-shared-feed.json: step 4: the spec refuses the read, and jinaga.js's intersected feeds hold Member 45, Removal 46, which the spec's feeds do not serve the reader
removals-beside-a-shared-feed.json: step 5: the spec refuses the read, and jinaga.js's intersected feeds hold Member 45, Removal 46, which the spec's feeds do not serve the reader
```

**What the spec has in its place, and what it lacks.** Intersection exists so
that a subscription refused now fills in when the authorizing fact arrives.
`Replicator.feed` decides each page on the store at the time of the page: a
feed some rule covers for the reader is refused until the rule names the
reader, and a page asked for after that is served. T7 (`feed_own`) proves
the served half for a rule's own feed, requested bound (since 2026-12-05,
when the feed endpoint began to answer 400 to a feed that is not), when the
feed is canonical and either the rule has no user query or the feed uses
every given of the share specification; for other feeds it is `Rule.covers` read off the definition,
not a theorem. That
is a decision per page, not a replacement for intersection. The spec does
not model what asks for the page again. jinaga-server's stream, as read from
its source, wakes on the inverses of the feed's specification
(`feed-stream-session.ts`, `registerInverseListeners`) and on its givens
arriving; a rule's own,
unintersected feed has no inverse that fires when the `Member` fact arrives,
and the lifted user query is what supplied that wake-up. So removing the
bypass needs another source of it. jinaga-spec#102 states and proves one:
"What wakes a feed's stream", below. A sound intersection would serve only the feeds
that are some rule's feed, each gated by that rule's user query under the
assignment the correspondence fixes, which is `Rule.covers` again; so the
decision needs no intersection, and Lean models none.

### What wakes a feed's stream (jinaga-spec#102, decided 2026-12-04)

**The requirement.** Intersected feeds go (above), and with them the lifted
user query that woke a refused subscription when the reader's membership
arrived. What replaces it must be *live*: a batch that would change a page
of a subscribed feed wakes the stream, a batch that changes only which rules
name the reader included; and *safe*: a woken stream serves only what
`Replicator.feed` serves, so waking is never a way around the check.

**The rule (`Wake.lean`).** A page reads the store in two places: the feed's
tuples, and, for each rule whose feeds correspond to the feed, the rule's
user query under the assignment that correspondence fixes (`Rule.covers`).
Which correspondences there are reads no store: they compare canonical forms
of the feed and of the rule's feeds, and the policy does not change with a
save. So a batch the store accepts wakes a stream (`Policy.wakesFeed`) when

* it may change the tuples (`Proof.tuplesMayChange`): a given of the feed
  arrives in it, or an inverse of the feed projecting every unknown
  (`Specification.tupleSpec`, whose rows are a page's tuples) has a
  candidate (`candidates`); or
* it may change whether a rule names the reader: some user query the feed
  endpoint runs for the feed (`Policy.feedUserProofs`, each rule's user query
  under each of `Rule.assignments`) has a candidate row naming the reader
  (`Proof.mayChange`, the content cache's own test).

A rule's feeds are those of every writing of it that connects them, one of
each normal form (`Rule.feeds`, jinaga-spec#104), not only the order it is
written in. `Policy.feedUserProofs` is defined on `Rule.assignments`, the list
`Rule.covers` iterates, in Lean and in the port (`assignments`,
`content-store.ts`), so the user queries a stream wakes on are the ones the
feed endpoint runs, whichever writing's feed the subscription corresponds
to; `covers_stable` reads that from the definitions and needed no change
when #104 landed. The vector `membership-arrives-other-writing` subscribes to
a feed only another writing of the rule has (`commentsAndTags`, the rule
written tags first, the subscription to the comments-first feed that stops
at the hidden comments): a stream that wakes on the user queries of the
rule's feeds in the order it is written misses the reader's membership.
`commentsByAuthor` cannot show it: the only feed its two orders do not share
is the ban's, whose givens leave the group unassigned, so no rule with a
membership query is bound under it.

A woken stream answers `Replicator.feed` on the store with the batch. A
subscription is answered at once and stays open whatever the answer, as
jinaga-server's stream does on `denied`. `Streams.step` models it, with pages
whole as in `Replicator.feed` (no bookmarks).

| theorem | file | says |
|---|---|---|
| `candidates_evaluate` | `Proofs/Stream.lean` | with no given of the subscription arriving, the candidates cover every row `evaluate` gains or loses, whether or not the givens are stored; `candidates_complete` now follows from it |
| `isWellFormed_tupleSpec` | `Proofs/Wake.lean` | a bound feed's `tupleSpec` is well formed: the feed's givens and matches, which its first descendant checks, projecting only its unknowns |
| `tuples_stable` | `Proofs/Wake.lean` | a fresh batch `tuplesMayChange` does not flag leaves a bound feed's tuples, as a set |
| `covers_stable` | `Proofs/Wake.lean` | a fresh batch that flags no user query of `feedUserProofs` for `u` leaves `Rule.covers` for `u` (through `Rule.names_stable`) |
| `feed_wakes` | `Proofs/Wake.lean` | **liveness**: a fresh batch after which a page of the feed to `u` differs from the page before (not `FeedResponse.Same`) wakes `u`'s stream |
| `stream_served` | `Proofs/Wake.lean` | **safety**: every answer a request sends to a stream is `Replicator.feed`'s, on the store after the request |
| `stream_relevant` | `Proofs/Wake.lean` | T1 for streams: every fact a stream's page names is tupled for its reader then |
| `stream_sends` | `Proofs/Wake.lean` | **liveness, as sent**: a fresh batch after which a page of `x`'s feed differs from the page before sends `x` the new page |
| `stream_current` | `Proofs/Wake.lean` | after any history, every open stream's last answer is `Same` as the page the feed endpoint gives now |

No theorem has a hypothesis on its input beyond `Fresh`, which the store
checks before it saves (`isFresh_iff`), so `stream_current` has none, except
`candidates_evaluate`, which also needs no given of the feed to arrive in the
batch (the anchor clause of `tuplesMayChange` checks that) and the
specification well formed. The rule asks the latter of the feed itself:
only a bound feed wakes (`Proof.bound`, decided by `Proof.bound_iff`; `bound`
in `ports/typescript/content-store.ts`, called by `wakesFeed` in
`feed-stream.ts`), and a bound feed's `tupleSpec` is well formed
(`isWellFormed_tupleSpec`). `feed_wakes` gets it from the case split: a
feed that is not bound is answered 400 before and after any batch, which is
`Same`, so the hypothesis of the liveness statement fails; a bound one has
it. The negative vectors are `feed-not-well-formed` and `feed-wrong-givens`:
400 at once, and no wake.

**Removal is covered, not weakened away.** The statement compares the page
before and after, a refusal included, so a batch that revokes the reader
must wake the stream. It does: a `Removal` of the reader's membership is a
candidate of the user query's inverse for lost results, which goes through
its negative existential condition, and a `Restore` of it one of the
inverse for gained results nested in it (`membership-removed`). A deletion in
Jinaga is a fact and a negative condition, the same case. So liveness holds
in the strongest form the issue asks, on every fresh batch.

What the theorems do not say: that a stream is woken *only* when a page
changes. The candidates over-approximate (a woken stream may send the page
it sent before), and nothing bounds them. That the rule wakes on what it
should and no more is pinned by vectors (`unrelated-save`,
`another-member-joins`), not by a theorem.

**Decisions** (jinaga-spec#102, 2026-12-04; to confirm):

1. *A given arriving wakes the stream*, as jinaga-server's anchor listeners
   do (jinaga/jinaga.js#129). The proof needs it: `inverses_complete` covers
   only batches in which no given of the subscription arrives, and when one
   does, `candidates` gives `read`'s rows, which are none while another given
   is not stored, though a page (which reads `evaluate`, not `read`) may
   change. No vector or random history tells a stream without it apart, so
   it has no mutant.
2. *The feed endpoint answers 400 to a feed that is not bound* (well formed,
   connected, the right number of givens: `Proof.bound`, checked before the
   rules, as `/read` checks a proof, RR-1); such a stream never wakes
   (`Policy.wakesFeed` asks `f.bound` first). This replaces the decision of
   2026-12-04 that such a feed woke on every batch, which the user rejected
   on PR #108 (2026-12-05): a stream wakes only when its page may change,
   and a 400 is the same on every store. jinaga-server validates a feed
   before it builds it: `POST /feeds` parses the specification, refuses a
   start whose number or types do not match the givens with `Invalid` (400),
   checks purge compliance, and only then calls `buildFeeds`; `GET
   /feeds/:hash` serves only feeds the server built (`http/router.ts`, as
   read from its source). So the 400 does not change what jinaga-server
   serves. What it costs the spec: `feed_own` (T7) now assumes the requested
   feed bound, which #101's policy check gives for a rule's own feeds, and
   `feed_erase` (T5) that the feed and its erasure are both bound or
   neither is, as `read_erase` assumes of proofs.
3. *A woken stream always answers*, with `Replicator.feed`'s page, even when
   it is the page it sent before; a server that sends only new tuples is the
   same up to `FeedResponse.Same`.
4. *A user query wakes a stream only through a row naming its reader*
   (`Proof.mayChange` of the reader), so another member joining wakes only
   that member's streams (`another-member-joins`).
5. *A policy change is not a save.* The rules are fixed in the model; a
   replicator whose rules change re-checks every open stream.

**Mutants** (`streamMutants`, `ContentMutants.lean`, written before the
statements). `check-content` runs each history a third time with its reads
dropped and, before one event in eight, a user subscribing to a feed of one
of the history's proofs, and checks `stream_served`, `stream_current` and
`feed_wakes` on every request, under the history's policy and under the
same policy with every rule written again in another order (jinaga-spec#104);
the mutants run under the second. Counts are from the run of 2026-12-05,
after #104 merged and the 400 for a feed that is not bound, 1000 histories
each.

| stream mutant | caught on (seed 1, seed 2) | by | named vector |
|---|---|---|---|
| wake only on the feed's own inverses (jinaga-server's unintersected stream) | 126, 123 | `feed_wakes`, `stream_current` | `membership-arrives` |
| wake on a user query's gained results only | 63, 62 | `feed_wakes`, `stream_current` | `membership-removed` |
| serve a woken page without the distribution check (the bypass) | 427, 415 | `stream_served`, `stream_current` | `membership-removed`, `document-while-refused` |
| wake on every batch | (sound and live) | none | `unrelated-save` |
| wake on a user query's candidates for any reader | (sound and live) | none | `another-member-joins` |
| answer a feed that is not bound as one that is (RR-1) | (no bound feed differs) | none | `feed-wrong-givens` |
| wake a stream of a feed that is not bound | (sound and live) | none | `feed-not-well-formed`, `feed-wrong-givens` |
| wake on the user queries of a rule's feeds in the order it is written | 2, 1 | `feed_wakes`, `stream_current` | `membership-arrives-other-writing` |

The four marked "none" break no statement: three wake too often, and the
fourth answers a feed that is not bound, which `Replicator.feed` refuses
by definition (RR-1) and random histories, subscribing only to the feeds of
bound proofs, never ask. Only the vectors catch them. The
last row breaks `stream_current` but is rare at random: a rule's feed of
every unknown has one normal form in every order, so only a subscription to
a feed cut at a negative existential condition, refused until a membership
arrives, tells it apart. The vector `membership-arrives-other-writing` is
what pins it; `check-content` still requires it to be caught (decided
2026-12-05), and on seed 2 another 1000 histories would miss it with chance
about 37%, so a change to the generator may turn that check red before the
vector does. The port (`ports/typescript/feed-stream.ts`) passes every vector,
and its runner holds the same eight mutants, one parameterized family, to
them.

**What jinaga-server must change** (for jinaga/jinaga-server#323, item 4; a
draft, not filed): with `feedPreVerified` and `intersectedFeedOwners` gone,
every page goes through `feedWithDistribution`, and a `FeedStreamSession`
registers, beside the feed's inverses and its anchors, a listener on each
inverse (for gained and for lost results) of the user query of every
distribution rule one of whose feeds corresponds to the session's feed, run
with the givens that correspondence assigns; a result whose projected user
is the session's user wakes the cycle, without adding references to the
waitlist, as an anchor listener does. The listeners are per session, since
the feed hash is shared across users and the user query's candidates are
read for one reader.

### A rule is read as its canonical form (jinaga-spec#94, decided 2026-12-04)

**The defect.** `rule-feed-not-joined`, as first recorded above: the rule
`(g, u) { d: Document [d->group = g] a: Author [a->user = u, !E { Ban }]
c: Comment [c->doc = d, c->author = a] }` admitted nothing, because
`isConnectedDeep`'s clause 2 asks that every feed `buildFeeds` emits be
joined, and in written order the feed that stops at the ban is `d, a, Ban`,
with nothing joining `d` to `a`. The same matches with `a` first admitted
the comment. The canonical form, and so the correspondence, is the same for
both.

**The decision, and its reason.** A specification's meaning, the solutions
of `evalMatches`, is invariant under permuting matches consistently with
scope (conjunction is commutative and associative), permuting the
conditions of a match, and renaming labels within legal names. The
canonical form quotients by exactly these, and jinaga-spec#88 decides
distribution by canonical form, so admission must not see them either.
jinaga-spec#55's "refuse, not reorder" is about the feeds a client
subscribes to, which are the wire protocol: the written order of a proof is
part of the request, and RR-1 keeps refusing a proof that is not connected
as written. #55's own examples N and J! have no connected order at all, so
refusing them is order-invariant anyway. The content read never builds or
serves a rule's feeds; it evaluates the rule's descendant, so the
order-dependent clause guarded nothing it uses. The reserved label `__f` is
a different case and stays refused: `__` names are illegal in every
specification, so that refusal is syntactic, not a failure of
alpha-renaming.

**The check.** `Specification.isKeyRunnable` (`Content.lean`): the rule
descendant's key specification is well formed (`isWellFormedDeep`), which
`confirms_eq_yields` needs. Well-formedness reads scope and names, and a
permutation the scope allows and a renaming within legal names keep it.
Connectivity (`isConnectedDeep`) is no longer asked of it, either clause:
clause 2 is order-dependent, and clause 1 (each descendant `isConnected`
as a label graph) would need its own invariance proof, through canonical
forms, for a check no theorem uses. A bound proof whose descendant
corresponds to the rule's is itself connected, so dropping clause 1 admits
no product the read did not already evaluate through the proof. Policy
validation (jinaga-spec#101) asks more of a rule, every descendant of its
share specification well formed (`Rule.check`); the read still applies
`isKeyRunnable`, since it runs on any policy.

**The theorem.** `returns_indistinguishable` (`Proofs/Content.lean`):

```lean
def Specification.Indistinguishable (d d' : Specification) : Prop :=
  ∀ e : Specification, e.correspondences d = e.correspondences d'

theorem returns_indistinguishable {R R' : Rule} (hu : R.user = R'.user) (hg : R.share.given = R'.share.given)
    (h : ∀ d ∈ R.share.descendants, d.isKeyRunnable = true →
      ∃ d' ∈ R'.share.descendants, d'.isKeyRunnable = true ∧ d.Indistinguishable d')
    (hr : R.returns g u key p = true) : R'.returns g u key p = true
```

Applied both ways, two writings of a rule return the same keys. The
hypothesis is that the decision's own comparison cannot tell the two
apart, rather than "a correspondence of one to the other that is the
identity on givens": the latter needs correspondences to compose. They do
since jinaga-spec#130 (`Specification.equivUnder_trans`,
`Proofs/FormRewrites.lean`: equivalence under the pairing of `o` with `o'`,
and of `o'` with `o''`, gives it under the pairing of `o` with `o''`), but the
theorem keeps the weaker hypothesis, which is all its proof reads.
The step is `Specification.Binds.of_indistinguishable`: `d` corresponds to
itself under the identity (`correspondences_refl`), so to `d'`, and
`correspondences_sound` carries each solution of `d`'s binding the key to
one of `d'`'s; a lemma `mem_bijections_typed` shows `d'` uses only givens
`d` uses. That a scope-respecting reordering is indistinguishable is not
proved; `check-content` tests it (below). Renaming a rule's givens is
outside the theorem (`hg`): it changes the assignment's names.

**Mutant and vector.** The mutant "refuse a rule's key specification whose
feeds, in the order written, are not joined" is the decision before this
change. `rule-feed-not-joined` now expects 200 with the reply's bytes, and
catches it; the TypeScript port passes it with `isKeyRunnable`
(`content-store.ts`). The fixture holds `commentsByAuthor` in both orders
(`fixturePairs`); with both in the policy, the mutant still admits the read
through the author-first rule, so `read_admitted` no longer catches it, and
only `returns_indistinguishable` does. `check-content` checks the theorem on
every bound read by an authenticated user, for the fixture's pair and for
the last random rule written again in another order the scope allows, with
each match's conditions reversed half the time, at every level
(`reorderMatches`, from a generator of its own, so the random histories are
unchanged). It counts the reordered rules the decision's own
correspondences tell apart from the original (`pairHolds`, at the rule's
descendants) and the bound reads whose correspondences tell a pair apart
(`indistinguishableAt`). On seed 1's first 150 histories, 109 rules were
written again in another order; the decision's correspondences told none of
them apart from the original, and no bound read's correspondences told a
pair apart; the real handlers break no statement, and the mutant is caught
on 82 histories, the 82 that end with the fixture, by
`returns_indistinguishable` alone. No random reordering caught it: a random
specification is rarely connected in one order of its matches and not in
another.

**Not invariant, and not changed here.** (`Policy.Tupled`, and so
Relevant(u, G), and `Policy.distributes` were on this list, built from a
rule's feeds in written order; they no longer depend on the order a rule is
written in, below, jinaga-spec#104.)

- *RR-1 on the proof* (`Proof.bound`) refuses the document-first proof and
  admits the author-first one. That is order-dependent and kept: the proof
  is what the client sends, every endpoint that takes a specification
  refuses a disconnected one (jinaga-spec#74, jinaga-server's
  `proof-bound.ts`), and jinaga.js's refusal tells the developer to move the
  match. The content read does not serve the proof as feeds, so the
  connectivity of the proof guards nothing the read uses either; it is
  consistency with the other endpoints, not safety.

**jinaga.js.** At 6.18.0 (`0346f5b`), `DistributionRules.combine` builds a
rule's feeds (`buildFeedsOfRule`, `buildFeeds`), which runs
`detectDisconnectedSpecification`, so the rule written document first is
refused at registration: "Disconnected specification detected. The
specification contains 2 disconnected subgraphs: Subgraph 1: ['d:Document',
'g:Group']; Subgraph 2: ['a:Author', 'u:Jinaga.User', 'x:Ban']. One feed of
this specification joins them only through the filter of a negative
condition, …". Written author first, it registers. Confirmed with the
conformance probe's new `rule` check on `rule-feed-not-joined` (rule 0
refused) and on the vector with the author-first rule added (registered);
the parser refuses the document-first text too (`disconnected` check). A
replicator that loads its rules from a description fails to load every rule
when one is written in such an order. jinaga-server's content read decides
by feeds (`distributes`, before jinaga-spec#88) and so never reaches the
rule's specification; the rule is refused before any read. Filed as
jinaga/jinaga.js#480 (2026-12-04); what a rule's feeds should be is
jinaga-spec#104, next.

### A rule's feeds are those of every writing of it (jinaga-spec#104, decided 2026-12-04)

*Superseded by jinaga-spec#165 T15b: a rule's feeds are the joined feeds of its feed form, cut at what each condition depends on (`Rule.feeds`); no writing is enumerated. Kept as the record of the decision.*

*Since #134 phase 2, `Rule.feeds`, the writing bound and its limit are
deleted; a rule is read through its established feeds ("Established feeds",
below). This section is the record of the #104 decision.*

**The defect.** A rule's feeds were `R.share.feeds`, built in the order the
rule is written. `Policy.Tupled` (and so Relevant(u, G), T1's bound and
T6's hypothesis), `Rule.assignments`, `Rule.covers`, `Policy.distributes`,
`Rule.shares` and `Policy.shares` all read them. Two writings of
`commentsByAuthor` have one canonical form, but written document first the
rule's feed that stops at the ban is the product `d, a, Ban`, and the
author-first proof's feed `a, Ban` has no counterpart: the fact read refused
it, and on a store with a document, an author and its ban the rule tupled
the document too.

**The decision.** A rule's feeds (`Rule.feeds`, `Content.lean`) are the
feeds of the *writings* of its share specification that connect them, one of
each normal form:

* `Specification.writings` (`Writings.lean`) lists the specification with
  the matches of every level (its own, each existential condition's at any
  depth, each child specification's) in orders that put a match after every
  match of its level whose unknown it names (`Match.needs`), and each match's
  path conditions followed by its existential conditions; fact, field and
  hash projections dropped (`Specification.erase`, a feed has no
  projection); each well formed.
* **Sets, not orders.** A feed is cut at a negative condition and holds the
  matches written before it: which matches come before each cut matters,
  not their order. So a level's orders are, for each set `S` of its matches
  and each match `c` outside it with a negative condition at any depth of
  positive condition (`Match.cuts`), `S` in its first order the scope allows,
  then `c`, then the rest in theirs, and the whole level in its first order
  (`cutOrders`, `firstOrder`, `splits`): at most `1 + c · 2ⁿ⁻¹` orders of a
  level of `n` matches, `c` of them cuts, where every order was `n!`. A
  match's existential conditions likewise, all of them cuts, except a
  positive one with no negative condition at any depth
  (`Condition.isPlain`), which is written in one place: its matches join
  the level, and where it is written changes no feed.
* The writings are enumerated from the specification's normal form
  (`Specification.normalize`, `NormalForm.lean`), which names the unknowns
  canonically and sorts the matches of every level and the conditions of
  every match by a key (`matchKey`, `conditionKey`): the item written out as
  numbers, each list as `1` before each item and `0` after the last, a name
  as its characters' code points. Two specifications with the same normal
  form have the same writings, so the same rule feeds, by construction
  (`Specification.writings_normalize`, `Rule.feeds_normalize`).
* `Rule.connectedWritings` keeps the writings whose descendants give every
  match a path condition (`isRootedMatches`, which jinaga.js asks before it
  builds feeds) and whose feeds are all joined (`isJoined`):
  `Specification.isFeedable`.
* `Rule.writingFeeds` is every feed of every connected writing;
  `Rule.feeds` keeps the first of each normal form (`firstOfNormalForms`).
  The others differ from a kept one only in the order of their matches and
  conditions. `Policy.Tupled` reads `Rule.writingFeeds`, every one: that
  the dropped feeds' tuples hold the facts the kept ones' do is not proved,
  and T6's `binds_local` reads the feeds of one writing.

A rule with no connected writing has no feeds and distributes nothing. **A
rule some of whose matches have no path condition has none**: `(g: G) { x: X
[ E { y: Y [y->x = x, y->g = g] } ] }` was distributed on `main` through its
one feed, and now has no rule feed. That matches jinaga.js, which asks every
match to begin with a path condition before it builds feeds;
jinaga-spec#101's policy validation will refuse such a rule. A rule that is
not well formed as written may still have feeds, from a writing in another
order, and fails `Rule.isConnectable`.

**The normal form is canonical under reordering, proved.** The keys are
prefix free (`matchKey_prefixFree`, `conditionKey_prefixFree`, through
`listKey_prefixFree` and `nameKey_prefixFree`): two items share a key only
if equal. Sorting a permutation by such a key gives one list
(`mergeSort_key_perm`, from core's `List.Perm.eq_of_pairwise`). So
`Specification.normalize_reorders`: two specifications related by
`Specification.Reorders` (the matches of every level, child specifications'
included, and the conditions of every match, in any order, at every depth)
have the same normal form. A writing in another order the scope allows is
one such reordering, so every decision below is the same for it. The first
version sorted by `describeMatch` text, which is not injective:
`path [role "a" "T", role "b" "U"] "g"` and `path [role "a: T->b" "U"] "g"`
both print `->a: T->b: U = g`, and `(g: U) { x: X [c1, c2] }` and `[c2, c1]`,
both well formed, had different normal forms; now they have one.

**The normal form is canonical under legal renaming, proved.** (The search
described here, its symmetry pruning and its fuel are superseded by
canonical labelling, jinaga-spec#114: see "Canonical labelling" below. The
theorems `normalize_relabel`, `normalize_reorders` and `normalize_rewrites`
are restated for it.) Sorting
reads the unknowns' names, so the normal form names them first
(`Specification.leastNamed`): `u0`, `u1`, ... in the order they are numbered
(`canonicalName`; `u` gains `_` until no given's name begins with it, and the
givens keep their names, their identity being their position), choosing the
numbering whose sorted specification has the least key (`specKey`, prefix
free, `specKey_inj`). The numberings are found one unknown at a time, as in
individualization and refinement for canonical graph labelling: with the
unknowns not yet numbered all named `u` alike, the next unknown is each one
whose number gives the least key (`orderings`); where several tie, each is
followed, but those a symmetry of the specification takes one already
followed to (below), and the least result taken (`minByKey`). The construction is
simpler than the suggested colour refinement and has the theorem asked of
it: a choice reads only the givens' names, the types, roles and structure,
and the numbers given so far, never an unknown's own name.

* `Chosen` relates the orderings with no pruning (each step a least-scored
  candidate); `orderings_chosen` says the search finds only such orderings,
  and `orderings_complete`, for any pruning by a relation `same` whose
  every pair is related by a renaming that keeps the numbered unknowns,
  undoes itself on the rest and under which the score and a function `F` are
  equivariant, that every chosen ordering has one found with the same `F`.
  With `F` the named specification, `Specification.mem_named_namings`: the
  pruned namings name the specification exactly as the chosen ones do, so
  `leastNamed` is unchanged. `Chosen.map` and `Chosen.unmap` carry `Chosen`
  across a map injective on the unknowns under which the score is
  equivariant, and `leastNamed_eq_of` concludes that two specifications whose
  namings correspond have one least named form (`minByKey_congr`, the keys
  injective).
* `Specification.leastNamed_reorders`: the identity map, since a reordering
  sorts alike (`Specification.sorted_reorders`).
* `Specification.leastNamed_relabel`, `Specification.normalize_relabel`: the
  renaming itself, for a *legal renaming* (`Specification.LegalRenaming`): a
  function of names that fixes the givens' names and is one to one on the
  labels the specification declares, at every depth, and its givens' names.
* `Specification.normalize_rewrites`: two writings related by
  `Specification.Rewrites` (a legal renaming, then a reordering) have the
  same normal form, with no other hypothesis, not even `WellFormed`. So
  `Rule.feeds_rewrites`, and every `_normalize` and `_rewrite` theorem below
  applies to rules rewritten so.
* `Specification.rewrites_normalize`: the normal form is the
  specification, its projections dropped, renamed legally and reordered
  (`s.erase.Rewrites s.normalize`). Not a writing: `Reorders` allows orders
  the scope does not, so `(g: G) { x: A [x->g = g] y: B [y->p: A = x] }`
  normalizes to a form that is not well formed; proving it a writing would
  need a sort that respects the scope, which nothing here needs. The
  numbering is a legal renaming
  (`Specification.canonicalName_legal`; the numbers are no given's name,
  `unknownPrefix_not_prefix`, and are distinct, `Nat.repr_injective`), and
  sorting a reordering.

*Givens are not renamed.* A given's identity is its position: a read names
the given facts in order, and `LegalRenaming` fixes the givens' names. Two
rules that differ only in their givens' names have different normal forms
and are different rules.

*Pruning by symmetry* (`Specification.symmetric`). Among the unknowns tied
for the next number, the search skips `u` when a kept `v` is taken to it by
a renaming `σ` that fixes the givens and the numbered unknowns, maps the
unknowns into the unknowns and undoes itself on them, and under which the
sorted specification has the same key (`Specification.isSymmetry`, a check
of the renaming, not a comparison of partial keys). The renamings tried are
cheap candidates: `v` and `u` exchanged; the matches of `v` and `u`, or
those that enclose them one level out at a time, exchanged with everything
declared under them, the chains down to `v` and `u` paired first
(`alignedLabels`); and, in the specification's own level, the matches below
`v` and `u` through path conditions, or below those they name one step up
at a time (`pathChain`), exchanged with what is declared under them
(`pathLabels`), which finds the symmetries of trees joined by path
conditions, as the feeds flatten positive existential conditions into. Only the check matters to the result: a candidate that is
no symmetry is refused, and a symmetry no candidate finds costs a branch of
the search, never another normal form (`orderings_complete`,
`Specification.symmetric_sound`). Pruning by partial keys that are merely
equal is unsound: `tiedUnknowns` (below) has leaves that tie and are not
alike.
*The renaming is a function of names.* Two sibling existential conditions,
or two child specifications, may each declare a label of one name
(`isWellFormed` allows it), and a renaming that gives the two different names
is not a function of names, so not covered: the normal form keeps them sharing
a name, and the rule with them apart may have another normal form. Its
feeds are still the same up to those names: `content/rule-reuses-a-label`
has a group's documents neither deleted nor hidden, the two negative
conditions declaring `x` both, written again with the second `y`; the
normal forms differ, and the fact read and Relevant(u, G) are the same under
both. Covering it would rename per occurrence (per scope), as
`withDistinctLabels` does.

*Ties.* `tiedUnknowns` (`NormalFormCases.lean`) is a tree, `a, b` under the given,
`c, d` under `a` and `e` under `b`: the leaves `c`, `d`, `e` tie for the
first number, but `e` is not like the other two, so a numbering that follows
only the first tied unknown has two normal forms for the tree written `a`
first and `b` first. Random specifications never tie so (below). A tie
with no symmetry the candidates find multiplies the work by the number of
tied unknowns; a policy's rules, and every writing feed of each (those that
sort as one before them dropped first, `firstOfSorted`), are normalized
once, when the policy is loaded, within a bound on the steps
(`Rule.normalizesWithin`, below).

**Invariance, proved.** `Proofs/Writings.lean`, for rules whose share
specifications have the same normal form (and the same user query where it
is read); with `normalize_rewrites` (`Proofs/NormalForm.lean`), for every
legal renaming and reordering:

| theorem | statement |
|---|---|
| `Specification.normalize_reorders` | a reordering has the same normal form |
| `Specification.normalize_relabel`, `Specification.normalize_rewrites` | so does a legal renaming, and a legal renaming then a reordering |
| `Rule.feeds_rewrites` | a rule written again so has the same rule feeds |
| `Rule.writingFeeds_normalize`, `Rule.feeds_normalize` | the same feeds of the writings, and the same rule feeds |
| `Rule.assignments_normalize`, `Rule.covers_normalize` | the same assignments for a feed, so the same covers |
| `Rule.shares_normalize` | the same shape test |
| `Policy.tupled_rewrite`, `Policy.relevant_rewrite` | a policy whose rules are rewritten so: the same Tupled and Relevant(u, G) |
| `Policy.distributes_rewrite`, `Policy.shares_rewrite` | the same fact read and feed decisions |
| `Rule.feeds_erase` | a rule's projections play no part (T5's `distributes_erase` is unchanged) |

No hypothesis beyond the same normal form: well-formedness and rootedness of
the feeds come from the writings filter, not from the rule. (Since
jinaga-spec#143 the writings are those of the normal form renamed apart and
collapsed, and the
same normal form is still the only hypothesis: `Rule.established_rewrites`.)

**T6 reworked.** `binds_local` read the rule's own feeds in written order,
which no longer are the rule's feeds. It now goes through a connected
writing `W` of the rule that reads as the rule does (`Specification.readsAs`:
descendants paired in order, `isKeyRunnable` alike, each corresponding to
the other as to itself, at each canonical descendant of the rule), so a
canonical descendant of the rule binds what its pair binds (`Specification.binds_readsAs`, from the new
`Specification.Binds.of_refl`, of which `Binds.of_indistinguishable` is now
a corollary). `admits_local` and `read_local` assume `R.Connectable` of every
rule (`Proofs/Writings.lean`) in place of "every descendant well formed and
rooted"; `page_local` and `feed_local` assume nothing of the rules.
`Rule.Connectable` is decided by `Rule.isConnectable` (`Content.lean`,
`Rule.isConnectable_iff`), ported, with a negative vector (below);
jinaga-spec#101's policy validation will refuse a rule that fails it. That a
writing in another order reads as the rule does is checked, not proved,
in the style of `reorderOrSelf`. Its core is proved since jinaga-spec#130: a
writing of a canonical specification has a form equivalent to its own under
the identity on the givens (`Specification.form_rewrites`), so if it is
canonical too, each corresponds to the other as to itself. A writing of a
canonical specification need not be canonical: `isScopedMatches` reads the
order of a level's matches, so swapping `d [d->group = g]` and
`c [c->document = d]` names `d` before it is declared (vector
`feed-identity/swapped-out-of-scope`). Not proved: that the descendants of
the two rules pair in order with `isKeyRunnable` alike.

**Rejected alternatives.**

* *Indistinguishability as the relation* (`returns_indistinguishable`'s):
  not enough for feeds. `(g, u) { d: Document [d->group = g] a: Author
  [a->user = u, a->doc = d, !E { Ban }] }` and the same with
  `a [a->user = u, !E { Ban }]` first and `d [d->group = g, d = a->doc]`
  after are indistinguishable (a path condition written on either end has one
  canonical form), but their connected orders differ: the first's feeds
  include `d, a, Ban`, the second's `a, Ban`. Indistinguishability quotients
  by the direction of a path condition, and writings do not, so the normal
  form is the relation the theorems use.
* *One canonical connected order.* The first connected writing of the
  normal form is one, the same for every writing of a rule, but any one order
  loses the feeds of the others, so a rule written in another connected order
  would lose its own feeds.
  `check-feeds` counts the specifications on which the first connected
  writing of the normal form loses one of the rule's own feeds. The union is
  the least set that keeps every connected writing's own feeds and is the
  same for every writing.
* *Keep written order and refuse a rule that is not connected as written*
  (jinaga.js's behaviour, jinaga/jinaga.js#480): order-dependent, the defect
  itself.
* *Every order the scope allows* (this change's first version): `n!`
  writings of a level of `n` matches. Eight independent sibling matches gave
  362,880 rule feeds and 13.7 s per rule in the port; with the cut orders
  and deduplication, one writing, one feed, about 10 ms.
* *Sorting by `describeMatch` text*: not injective (above).

**The cost, and a limit for jinaga-spec#101.** Tupled is a union, so it is
wider than any one order's for a rule with several connected writings whose
feeds differ: T1's bound is looser, and T6's hypothesis `P.Hidden` asks
more of the facts outside `H`. The writings are still exponential: the cut
orders of each level multiply with each match's condition orders and each
nested level's. Each writing feed is normalized too (`Rule.feeds`, those
that sort as one before them dropped first), and each normalization is a
search whose ties branch. Rule feeds are a constant of the policy: an
implementation computes them once, when it loads the policy, not on each
request (the Lean checks memoize them in `Prepared`, the port per rule
object).

In the port, on one machine, each rule fresh: the cost check
(`fuelLeft`), then the rule's feeds (`ruleFeeds`, which reuses the writing
feeds the check enumerated). Under the given `g`: `siblings k` is `k`
matches of one type each joined to `g`; `negatives e` one match with `e`
negative conditions of one type; `n×e` `n` matches each with `e` negative
conditions, of one type or each of its own; `lopsided m` `m` children of
`g`, the `i`th with `i` children, all of one type, whose leaves tie with no
symmetry across parents; `path tree k×j` `k` matches joined to `g`, each
with `j` joined to it by a path condition; `nest k×j` the same with the `j`
in a positive existential condition of their parent, which the feeds
flatten into a path tree. Steps are those of `Rule.fuelLeft`. Before: the
commit that introduced canonical naming, which branched on every tie, and
enumerated every split of a level's matches even when none cuts; the
figures before canonical naming were about 60 ms (6×1, each of its own
type) and 0.7 s (3×3).

| rule | rule feeds | steps | before | now (check, then feeds) |
|---|---|---|---|---|
| siblings k=8 | 1 | 16 | 12 s | 10 ms |
| siblings k=10 | 1 | 20 | over 2 min (k=9: 143 s) | 16 ms |
| siblings k=20 | 1 | 40 | | 46 ms |
| siblings k=40 | 1 | 80 | | 0.28 s |
| negatives e=6 | 7 | 878 | 68 s | 0.16 s |
| negatives e=7 | 8 | 2256 | over 12 min | 0.40 s |
| negatives e=8 | 9 | 5650 | | 0.97 s |
| 6×1, one type | 7 | 1368 | 351 s | 0.29 s |
| 3×3, one type | 10 | 1032 | | 0.86 s |
| 6×1, each its own type | 193 | 1368 | | 0.24 s |
| 3×3, each its own type | 145 | 1032 | | 0.83 s |
| lopsided m=3 | 1 | 618 | | 77 ms |
| path tree 3×3 | 1 | 2874 | | 0.31 s |
| path tree 4×2 | 1 | 1256 | | 0.14 s |
| nest 3×3 | 1 | 1449 | | 0.23 s |
| lopsided m=4 | | refused | 8.8 s to refuse | refused in 0.95 s |
| lopsided m=5 | | refused | over 300 s | refused in 1.4 s |
| path tree 4×3 | | refused | | refused in 0.73 s |
| nest 4×3 | | refused | | refused in 0.84 s |

**The cost check** (`Rule.normalizesWithin fuel R`, `Content.lean`; the
port's `normalizesWithin`): the searches for the normal forms of the share
specification and of each writing feed, those that sort as one before them
dropped, take at most `fuel` steps in all, a step for each partial
numbering the search extends. The fuel is `normalizeFuel`, **10,000**,
about a second in the port: the worst rule above it accepts takes 0.97 s
in all (negatives e=8: 770 writings, 5650 steps), and it refuses the
lopsided trees from m=4 and the path trees from 4×3 in about a second
(a step costs more in a larger specification: lopsided m=5 takes 1.4 s to
refuse). It accepts every rule above that the limit below accepts.

*Nothing is searched without fuel.* `Rule.fuelLeft` searches for the share
specification's normal form first, with the fuel
(`Specification.normalizeWithin`, which finds what `normalize` finds,
`Specification.normalizeWithin_normalize`), enumerates the writings from
that normal form (`writingsOf`), and then searches for each writing feed's,
stopping when the fuel runs out. A loader runs it before anything that
enumerates the writings without fuel (`Rule.isConnectable`,
`Rule.writingFeeds`, `Rule.feeds`, whose searches then take no more steps
than it counted). `Rule.check` does so, after the writing bound and before
`Rule.isConnectable` (refusal `normalizationTooCostly`, jinaga-spec#101;
vector `content/rule-normalization-too-costly`, `lopsided 4`, whose bound
is 1, so the refusal is this check's alone): a rule with one writing can
still be too costly to normalize. The writings' enumeration itself is not
counted: it is proportional to the bound below, which `Rule.check` asks
first, so that the bound keeps the cost check within reach, as
`cutOrders` enumerates no split of a level none of whose matches cuts
(twenty sibling matches took 9 to 12 s before, forty ran out of memory).

Every rule of every content and fact read vector carries `fuelLeft`, what
`Rule.fuelLeft normalizeFuel` leaves, which the port must equal; the normal
form vectors (`vectors/normal-form/`) carry it for rules whose unknowns tie:
`alike-negatives` and `path-tree`, which a search that prunes no tie
fails; `path-tree` and `lopsided-tree` (`fuelLeft` null), which a search
that prunes every tie but the first fails; and `tiedUnknowns` both ways,
with its normal form. Symmetric unknowns cost one step each. What remains
exponential is ties that are no symmetry: unknowns that the names `u` of
those not yet numbered do not tell apart, as in `tiedUnknowns`, the
lopsided trees and the path trees (a leaf under the numbered one's parent
and a leaf under another, which only refining the unnumbered unknowns by
their neighbours, as colour refinement does, would tell apart), and the
number of writings itself. **Proposed limit**,
for #101 to enforce at policy load, as a requirement on every port: the
bound `B` on a rule's writings, computed from its share specification
without enumerating them, at most **1000** (`Specification.writingBound`
and `writingLimit`, `Writings.lean`; enforced by `Rule.check` as
`tooManyWritings` since jinaga-spec#101), where

* `B(level of n matches, c of them cuts) = (1 + c · 2ⁿ⁻¹) · ∏ B(match)`,
* `B(match with e existential conditions that are not plain) = min(e!, 1 + e · 2ᵉ⁻¹) · ∏ B(level of each existential condition)`,
* `B(specification) = B(its matches as a level) · ∏ B(level of each child specification)`.

**Not proved.**

* *That the normal form is a writing*: it need not be well formed (above).
* *That the fuel accepts every rule the writings' limit accepts*: measured
  on the families above, not proved; the two are separate checks.
* *A renaming that is not a function of names*: one that gives two sibling
  scopes' labels of one name different names (above).
* *That the cut orders lose no feed.* Not attempted in the renaming round: it
  needs feeds of two writings in different orders related through the cuts,
  a proof about `buildFeeds` this change does not otherwise need. `check-feeds` compares, for every
  specification with at most five matches, every feed of every connected
  writing in every order (`everyWriting`) with the rule feeds, and finds each
  equivalent to one; in the port, the deduplicated counts of the benchmark
  rules are the same as every order's.
* *That deduplication loses nothing for `covers` and `shares`*: a dropped
  feed has the normal form of a kept one, but that one normal form gives one
  form key (`Form.canon`, and so `Form.EquivUnder` by `canonKey_iff`) is not
  proved (jinaga-spec#130's third item, left; see "A writing keeps the form"
  below). Checked by
  `check-feeds` with the cut orders (above).
* *T7 for rule feeds*: a rule rooted and joined as written
  (`Specification.isFeedable`) keeps a feed equivalent to each of its own.
  `check-feeds` checks it; `feed_own` is stated for the rule feeds
  themselves. An unrooted rule loses its feeds (above).

**Canonical labeling and `Form.equiv`.** The same canonical naming now
replaces trying bijections (jinaga-spec#114): `Specification.correspondences`
compares the forms' canonical keys (`Form.canon`), and `Form.equiv`, which
still tries bijections, is only what equivalence means, in the proofs
(below, "What the canonical key decides").

**Mutants.** Three fact read mutants (`ContentMutants.lean`, and the same in
`run-fact-read-vectors.ts`), each caught by `readFacts_bound` on the new
fact read vector `feeds-of-another-order` (a rule written tags first,
`commentsAndTags`, whose two connected orders have different feeds; Alice
reads it comments first): "build a rule's feeds in the order it is written" (the
definition before this change), "in the order it is written if that connects
them, else in the first connected order" (a connected order chosen
non-canonically), and "in one connected order, the first of its normal
form". The `check-content` fixture holds the same rule and read; on seed 1
each is caught on 488, 488 and 491 of 1000 histories, about the half that end with the fixture. The vectors also carry
the negative case for the check: every rule of every content and fact read
vector has `connectable`, false for `content/rule-without-connected-order`
(a group's documents beside a user's authors, joined in no order) and for
`rule-declares-reserved-label` (no writing is well formed).

**Vectors.** `content/rule-feed-not-joined` gains `factReads` (Alice's fact
read of the author-first proof under the document-first rule: 200), the rule
written author first (`rewritten`), and Relevant(u, G) for her (`relevant`),
which the generator checks is the same under both writings and the port
checks under both. `fact-read/feeds-of-another-order` and
`content/rule-without-connected-order` are new. Every other content and fact
read vector changes only by the rules' new `connectable` field, and each
rule's `normalForm` (the normal form of its share specification, which the
port's `normalize` must equal). The cut orders and the deduplication changed
no vector. Pruning by symmetry changed no normal form; every rule gains
`fuelLeft`, and `content/rule-reuses-a-label` is new (above). Canonical naming changed which connected order of
`commentsAndTags` is the first of the normal form (now tags first), so
`fact-read/feeds-of-another-order` is written the other way: the rule tags
first, Alice reading comments first.

**Normal form mutants.** `check-feeds` writes each rule again, renamed and
reordered, and asks of three normal-form mutants that some rule tell them
from the normal form: "sort, keeping the names" (the normal form before
canonical naming), "number the unknowns in the sorted order" (a numbering
that depends on the names), and "take the first unknown whose number gives
the least key, not each" (no branching on ties, the unsound pruning: it
treats unknowns whose partial keys are equal as alike). Seed 1: caught on
288, 88 and 1 of 289 rules, the last only by `tiedUnknowns`.

**Randomized checks.** `check-content` writes every rule of each history's
policy again, its unknowns renamed one to one and then in another order at
every level, child specifications included (`rewriteSpecification`), checks that the normal form is unchanged, and
that every fact read is distributed and shared alike, and Relevant(u, G) is
the same, under both policies; `admits_local` is checked on the policy's
connectable rules (`Rule.isConnectable`). Seed 1, 1000 histories: 29,110 rules written again, renamed and reordered, 29,080 of them with other feeds in the order written, and 80,752 fact reads compared, with no difference. `check-feeds` writes each specification with at most five
matches as a rule again in another order, and checks that its rule feeds are
unchanged, joined and of the feeds' shape, that page holds on a replica of
what they deliver on three graphs, that every feed of every connected
writing in every order is equivalent to a rule feed, and that a rule rooted
and joined as written keeps a feed equivalent to each of its own; and that
the first connected writing of `commentsAndTags` written tags first loses one
of its own feeds, the rejected single order. Seed 1: 288 specifications as rules, 19 with no connected writing, 305 connected writings where every order has 461, 436 rule feeds, nothing wrong; the first connected order of the normal form loses a rule's own feed on 12.

**jinaga.js.** jinaga.js builds a rule's feeds in written order and refuses
the rule if they are not joined (jinaga/jinaga.js#480), so the
document-first rule is not loaded at all. A connected rule distributes, in
jinaga.js, only the proofs whose feeds match its written order's; the spec
distributes those of every connected order. No new divergence is filed: #480
covers the refusal, and the narrower distribution follows from it.

### Canonical labelling (jinaga-spec#114, S2, 2026-12-05)

The normal form, `Form.canon` and the correspondences of givens are one
procedure, `JinagaSpec/Label.lean`: individualization and refinement with
nauty's trace-first leaf order, invariant pruning and automorphism pruning,
its three choices fixed so that every implementation computes the same
canonical form byte for byte:

1. **Refinement**: colour refinement (1-WL, `CGraph.colours`). A name's next
   colour is its rank among the signatures: its colour, then each edge from
   it once, its label followed by the colour at its other end, sorted;
   refined until the number of colours stops growing, at most once per node.
   No fuel: the bound is the node count.
2. **Target cell** (`targetCell`): the first smallest cell of two or more, in
   colour order; when every cell is one name, the one of least colour. Chosen
   because a small cell branches least, and the least colour among cells of
   that size is a choice every implementation computes alike from the
   ranks; the first largest cell, nauty's other common rule, gives another
   canonical form on the path-joined trees (`path-tree`, `nest-4x3`,
   `lopsided-tree`, `renamed`, `reordered`), so the rule must be fixed.
3. **Leaf order** (`fullKey`, changed in review, 2026-12-05): the leaf of
   least key, a leaf's key being its **trace** first and then the
   specification under its numbering, sorted (`specKey`):
   `fullKey inv key o = tracePre inv o ++ 0 :: key o`, where
   `tracePre inv o` is, for each prefix `q` of `o` from `[]` to `o`, `1`
   followed by `inv q`, and `inv q` is the invariant of the node `q`
   (`CGraph.invariant`): `listKey (listKey fun n => [n])` of the sorted
   signatures of the refined graph's names, which hold the cells' sizes in
   colour order and the quotient. Each invariant ends itself
   (`CGraph.inv_delim`), so two equal full keys have equal `specKey`s
   (`fullKey_key`).

   **The search** (`search`, `searchStep`) keeps the best leaf so far and,
   below each node, tries the target cell's names in the order of the
   invariant of the node each individualizes (`byInvariant`, a stable sort).
   *Invariant pruning*: a name is skipped when the best key so far is less
   than the trace of the node below it, since every leaf below has a key
   that starts with that trace (`tracePre_prune`). *Automorphism pruning*: a
   name is skipped when the first leaf below it (`firstLeaf`, which follows
   the same invariant order) has the `specKey` of the first leaf below a
   name already searched at that node: two leaves with one key give an
   automorphism (`Specification.symmetry_of_named`) that fixes the node and
   maps the skipped branch onto a searched one (`AutPrunes`,
   `Specification.autPrunes`). `search_spec` and `canonicalLeaf_least`: the
   leaf found is reached, and its key is at most that of every leaf of the
   unpruned tree, so neither pruning changes the result (checked as well by
   the TypeScript mutant "search without pruning", which must and does agree
   on every vector it runs on).

   *Rejected: the least `specKey` alone.* The first version of S2 took the
   leaf of least `specKey`, with no trace, and could prune only by
   automorphism. On the cycle family (`cycleFamily m`: `m` cycles of three
   and `m` of four that colour refinement does not split) its search grew
   exponentially: 0.07 s, 0.56 s, 5.0 s and 41 s for `m` = 1 to 4 in the
   TypeScript port (the reviewer's measurement). A key that starts with the
   trace lets a node be judged before its leaves; nauty orders leaves the
   same way. Two further steps were needed before the family was
   polynomial, each found by timing: trying the cell's names in invariant
   order (without it both the worse-trace and the better-trace children were
   searched in full at each level), and making `firstLeaf` follow that order
   rather than the cell's own (otherwise the first leaves below two names an
   automorphism swaps visit the remaining cycles in name order, get
   different keys, and automorphism pruning never fires).

The specification's graph (`Specification.graph`): its givens and labels; a
self-edge per declaration, labelled with the type and the scopes
(existential flags, child names) it sits in; a path condition as an edge each
way labelled with both role lists; an existential condition as an edge from
its match's unknown to each unknown it declares, and back. Names are only
compared for equality, so a legal renaming renames the graph
(`Specification.graph_renamed`, `CGraph.Renamed.colours`, `targetCell_map`)
and a reordering keeps its edges (`Specification.edges_reorders`).

*The graph is built once per labelling* (2026-12-06). `Specification.graph`
and `formGraph` took the individualized prefix, so the names and edges were
rebuilt at every node of the search, for every name `byInvariant` and
`firstLeaf` tried. They no longer do: `leastNamed` and `Form.canon` build the
graph once, and each node only recolours it (`CGraph.individualize`, the
`i`th individualized name `[0, i]`, every other its colour in the graph)
before refining (`CGraph.cell`, `CGraph.inv`). The colour keys are the ones
used before, so every vector is unchanged. A renaming carries through
individualization (`CGraph.Renamed.individualize`). The gain is about a
tenth, not more, because building the graph was not the cost: sampled
stacks of the CI audit pass through `Specification.graph` because the
search calls it, but on the normal forms of `check-feeds membership-timing`
about 7% of samples were in building it and the rest in refinement itself
(`rankBy`, quadratic in the names, half of the samples; `CGraph.signature`,
which filters every edge for each name in each round, most of the rest).
Measured on the parent commit and on this change (compiled Lean, 4 cores,
one job at a time):

| measure | before | after | factor |
|---|---|---|---|
| `check-content 1 5` (five histories, identical output) | 70.3 s | 63.0 s | 1.12 |
| `normalize` of 10 random specifications (seed 1) | 0.34 s | 0.29–0.33 s | ≈ 1.1 |
| `Rule.feeds` of those 10 as share specifications | 3.5 s | 3.1–3.5 s | ≈ 1.1 |
| `correspondences` on 330 pairs of their feeds | 17.7–18.1 s | 16.0–16.6 s | 1.10 |
| normal form, bipartite 6 / 8 / 10 / 12 (`membership-timing`) | 0.48 / 3.0 / 13.4 / 48.5 s | 0.43 / 2.7 / 12.0 / 44.2 s | 1.10–1.12 |
| port: `npm run content` (±15% from run to run) | 10.2 s | 7.5 s | ≈ 1.2–1.4 |
| port: `npm run normal-form` (it already built the edges once) | 21.2 s | 20.2 s | within noise |

What remains is refinement: the same node's refinement is computed again by
`CGraph.cell`, by `CGraph.inv`, by `byInvariant` for each name of the cell
and by `firstLeaf` on the way down, and `rankBy` and the edge filter of
`CGraph.signature` are quadratic. The audit's three hours come from
recomputing `Rule.feeds` on every read, which jinaga-spec#134 (membership
against feeds established at load) removes.

*Theorems.* `search_spec`, `tracePre_prune`, `fullKey_key`,
`canonicalLeaf_least`, `firstLeaf_chosen`, `CGraph.Renamed.invariant`
(`Proofs/Label.lean`); `Specification.cell_corr`, `named_corr`,
`fullKey_corr` (corresponding leaves have one trace), `autPrunes`,
`leafOrder_spec` (formerly `leastNamed_spec`), `leastNamed_corr`, then
`normalize_relabel`, `normalize_reorders`, `normalize_rewrites` as before
(`Proofs/NormalForm.lean`). Same canonical form iff one writing:
`Specification.normalize_eq_iff`, two specifications have one normal form
exactly when, their projections dropped, both are writings of one
specification (from `normalize_rewrites` and `rewrites_normalize`). Every downstream theorem (`Rule.feeds_rewrites`, the `_normalize`
and `_rewrite` families, `Policy.distributes_rewrite`) holds unchanged. The
single hypothesis of the relabelling theorems is `LegalRenaming ρ` with
`(s.relabel ρ).sorted = t.sorted`. `LegalRenaming` quantifies over the
finitely many labels of `s` and its givens, so it is decided by
`Specification.isLegalRenaming` (`isLegalRenaming_iff`; the port's
`isLegalRenaming`), with the vectors `renaming-exchanges` (legal),
`renaming-merges` and `renaming-names-a-given` (not legal, and the normal
forms differ).

*Correspondences.* `Specification.correspondences` keeps each bijection of
the givens under which the two forms have one canonical key (`Form.canon`:
the same procedure on the form's graph, each condition keyed by its own
canonical key), each taken inside its givens in the bijection's order. That
is exactly the bijections under which some bijection of the nodes makes the
forms equivalent (`Form.equiv`), in the same order
(**proved**, `mem_correspondences`, `correspondences_eq_search`, below;
`check-feeds claims` compared the two until then, 1113 pairs on seed 1, all
agreeing, and no longer does), so sound (`correspondences_sound`) and
reflexive (`correspondences_refl`). For S4's proofs, which read a
correspondence as a bijection of the nodes, `mem_correspondences_search`
states membership in exactly those terms. Trying every bijection enumerated
14! of them for the lopsided tree once it was no longer refused, and ran out
of memory (13.7 GB); nothing tries them now: `Form.equiv` is only the
meaning of equivalence, in the proofs.

*What the canonical key decides* (`CanonKey.lean`, `Proofs/CanonKey.lean`).
S3 (jinaga-spec#115) states the two halves as `CanonKeySound` and
`CanonKeyComplete`, for two canonical specifications and orders of their used
givens of the same types place by place.

- **One key, one form: proved** (`canonKey_sound : CanonKeySound`). Two forms
  with one key are equivalent (`Form.EquivUnder`, by `Form.equiv`) under the
  pairing of each node with the node at its place in the other canonical
  order, which is a bijection of the nodes and new to the givens. The
  general form is `canon_sound`: for forms well formed inside labels `O` and
  `O'` of one length (`Form.Wf`), equal keys make the canonical orders, zipped,
  with `O.zip O'`, a correspondence `Form.equiv` accepts. The induction goes
  through the key's parse (`canonKey_split`: a key ends itself, so the
  conditions' keys inside a level's key are read back as a set,
  `levelKey_split`) and, for each condition, through the pairing by canonical
  place (`aligned_mem_bijections`, `aligned_of_equiv`), which is the bijection
  `Form.equiv` asks for. It reads only that the canonical order
  is some leaf of the labelling search (`canonicalLeaf_found`, from `search_found`), so
  it holds for whichever leaf is returned, with no hypothesis on pruning.
- **One form, one key: proved** (`canonKey_complete : CanonKeyComplete`,
  `Proofs/CanonComplete.lean`). The general form is `canon_complete`: a
  correspondence taken as a renaming `ρ` (`Form.Corr`: injective on the
  labels, the forms equivalent under `ρ`'s pairs) keeps the key. `formGraph`
  renamed is the other form's graph (`Form.Corr.graph`; its edges agree as a
  set, both ways and from either end), so the search's leaves of one are the
  other's renamed (`Chosen.map`, `Chosen.unmap`) with the same leaf keys
  (`Form.Corr.leafKey`), given that the conditions keep their keys
  (`Form.KeyInv`). Automorphism pruning is sound for a form
  (`Form.autPrunes`: two first leaves of one key differ by `alignWith`, a
  correspondence of the form with itself), so the canonical order is the leaf
  of least key (`Form.canon_least`). Both needs on the conditions come from
  one induction, on the larger of the two forms: the review's point that a
  form's `AutPrunes` needs completeness for its own conditions is why
  `Form.autPrunes` takes `Form.KeyInv` for every pair of them.
- **Coloured nodes** (jinaga-spec#129). `Form.canon` takes a colouring of the
  top level's nodes, `col` (default `noColour`): the search colours, and a
  level's key writes, each node by its type and its colour (`nodeKey`).
  These take any colourings `col`, `col'` of the two forms: `canon_sound`,
  `leaf_sound`, `leaf_types`, `canon_types` and `canon_nodeKeys` (one key
  gives one order of types and colours) need nothing of them;
  `canon_complete`, `Form.Corr.graph`, `Form.Corr.leafKey` and
  `Form.key_complete` need the bijection to keep colours (`hcol`);
  `Form.autPrunes` derives that an automorphism the search prunes by keeps
  them, so `Form.canon_least` holds for any colouring. `canonKey_sound`, `canonKey_complete`,
  `Form.key_sound`, `Form.key_iff`, `canonKey_iff` and `mem_correspondences`
  are stated for `noColour` only, which is all `correspondences` uses. The
  feed key colours givens by start fact (S3, below); every other caller uses
  `noColour` on both sides, where `hcol` is `rfl`.
- **The iff** (`canonKey_iff`, `Proofs/Correspond.lean`): for two canonical
  specifications and orders `o`, `o'` of their used givens of the same types,
  equal keys exactly when the forms are equivalent under `o.zip o'`
  (`Form.EquivUnder`). For forms: `Form.key_iff` (equal keys inside `O`, `O'`
  exactly when some bijection of the nodes, new to `O.zip O'`, relates them).
  How it relates to `Specification.normalize_eq_iff`: the normal form is a
  canonical form of the whole specification, givens included, and keeps the
  givens *by position* (`normalize_given`), so `s.normalize = t.normalize`
  exactly when the two are rewritings of one specification with the givens in
  the same places. `canonKey_iff` instead takes the orders of the givens as
  arguments, so it relates forms under *any* pairing of the givens:
  a rule and a reader whose givens of one type are written in the other order
  (`swapped-givens`) have different normal forms, but equal keys under the
  pairing that swaps them, and so a correspondence. The two are not
  comparable in general: the normal form also reads the projection, which a
  form does not, and fixes the givens' places, which `canonKey_iff` takes as
  arguments; no theorem relates them directly.
- **The correspondences are exactly the equivalences** (`mem_correspondences`):
  `γ ∈ s.correspondences t` exactly when both are canonical, `γ` is a
  bijection of their used givens that keeps types, and `Form.EquivUnder γ`.
  So comparing keys finds every correspondence that trying every bijection of
  the nodes does, in the same order (`correspondences_eq_search`, against
  `Specification.correspondencesSearch`; `mem_correspondences_search` states
  membership with the bijection of the nodes explicit), and a symmetric form relates each
  assignment its automorphisms allow and no other. `correspondencesAgree` is
  gone from `check-feeds claims`.
- **Correspondences compare keys; `Form.equiv` is only the meaning**
  (jinaga-spec#114 gap 1). `Specification.correspondences` compares the two forms' canonical
  keys under each bijection of the givens and tries no bijection of the
  nodes, at any depth. An earlier draft kept a `Form.equiv` that paired the
  nodes by canonical place and compared the conditions' keys, proved equal
  to trying bijections for well-formed forms; review rejected it, because it
  made `CanonKeySound` quantify over a relation defined by keys, so "one key,
  one form" said less than it read. `Form.equiv` is again the relation that
  tries a bijection of each condition's nodes (`CanonKey.lean`), now only a
  definition; `Form.EquivUnder`, `CanonKeySound` and `CanonKeyComplete` are
  stated with it. The key-based relation, its port, the proofs that it was
  the other, and the measurement script are deleted. Every vector
  is unchanged. The TypeScript content runner takes 20.1, 19.9 and 19.6 s
  (21.0, 20.8 and 20.9 s with the key-based `equiv`), the normal-form runner
  81, 78 and 87 s (84, 95 and 87 s): no cost to decide.
- **Mutants of the key comparison** (`ContentMutants.lean`, `Compare`, which
  is `Specification.correspondences` with no field changed). Each is caught
  by `lake exe vectors` on the named vector:

  | mutant | changes | vector |
  |---|---|---|
  | admits_iff: match a rule specification that contains the proof's | compare with the key of the rule's form restricted to some of its nodes (`within`) | `sub-feed-not-covered` |
  | admits_iff: ignore not-exists conditions | drop the conditions before taking the key (`conds`) | `filter-differs-from-rule` |
  | admits_iff: take the conditions' keys without the conditions inside them | drop the conditions inside conditions (`nested`) | `nested-condition-differs` |
  | admits_iff: ignore the facts of the tuple merged into givens | drop the typed facts (`typed`) | `group-in-the-tuple` |
  | read_admitted: compare the conditions' keys as a list, in the order written | append the conditions' keys in the order written (`ordered`) | `conditions-in-either-order` |
  | read_admitted: take only the first correspondence | keep only the first bijection | `symmetric-givens` |

*Fuel.* The search needs no fuel, so jinaga-spec#104's cost check is gone:
`Specification.normalizeWithin`, `Rule.fuelLeft`, `Rule.normalizesWithin`,
`normalizeFuel`, the refusal `normalizationTooCostly` and the vectors'
`fuelLeft`. The lopsided tree that the cost check refused, once
`content/rule-normalization-too-costly`, is now `content/rule-lopsided-tree`,
and loads.

*Cost* (milliseconds in the TypeScript port: the trace-first search, the
first S2 search by `specKey` alone, and the fuelled one, refused at 10,000
steps):

| case | trace first | `specKey` alone | fuelled search |
|---|---|---|---|
| alike negatives e=8 | 130 | 35 | 16 |
| path tree 4x3 | 100 | 37 | 987 (refused) |
| nest 4x3 | 145 | 39 | 11 |
| lopsided m=4 | 80 | 18 | 1296 (refused) |
| lopsided m=5 | 327 | 92 | 1801 (refused) |
| path tree 3x2 | 11 | 2.4 | 3.9 |
| cycle family m=1 | 64 | 74 | |
| cycle family m=2 | 696 | 560 | |
| cycle family m=3 | 3,200 | 5,000 | |
| cycle family m=4 | 11,494 | 41,000 | |

The trace costs a refinement per child tried, so the small cases are about
three times slower; the cycle family grows polynomially (the search visits
one node per unknown, plus the root; on `m` = 1, 2, 3 it evaluates 209,
1109 and 3366 invariants), where it grew exponentially. In compiled Lean the
cycle family takes 0.09 s, 1.4 s, 8.4 s and 34 s for `m` = 1 to 4, and every
other case at most 0.7 s (`lopsided-tree-5`). `CGraph.invariant` binds the
refined colours once (`let c := G.colours`); written inside the `map`, Lean
recomputed the refinement for each name, and the family took 18 s at `m` = 2.

*Vectors and mutants* (`vectors/normal-form/`, `run-normal-form-vectors.ts`,
`check-feeds mutants`). The TypeScript mutants run on the vectors of at most
20 unknowns (a mutant search has no invariant pruning to keep it polynomial,
and takes minutes on `cycle-family-2` and up). Refinement that ignores roles
is caught by `roles-decide-the-order`, `roles-chain` and `cycle-family-1`;
the first largest cell as target, by the path-joined trees; numbering in
written order, by `tied-unknowns-b-first` and most others; the least
`specKey` alone, with no trace (the first S2 leaf order), by
`cycle-family-1`, so the trace is part of the canonical key and not only a
speed-up; search without pruning (every leaf, the least `fullKey`; run only
on vectors of at most 1000 leaves) gives the same normal form on every
vector it runs on, as it must; taking the first leaf in each target cell's
own order, not the least (`check-feeds mutants`), by
`cycles-of-three-and-four` (two cycles, of three and of four, that colour
refinement alone does not split). The first leaf in the invariant order
(`firstLeaf`, which the search follows) is the canonical leaf on every named
vector, the cycle families included: it differs only where refinement after
individualization ties two names that no automorphism maps, as in two
strongly regular graphs with one parameter set (the Shrikhande graph and the
4x4 rook's graph), about 128 unknowns written as a specification, too large
for a vector. It is still not canonical, and is not a mutant the vectors can
catch. `children-named-apart` pairs two
child specifications alike but for their names, their unknowns' names
exchanged: one normal form.

### Feed identity (jinaga-spec#115, S3, 2026-12-05)

A feed's identity is what a client sends back to `GET /feeds/{hash}`, and what
jinaga-server keys and coalesces reads by; more than one party computes it, so
it is defined byte for byte (`JinagaSpec/FeedIdentity.lean`, the reference
SHA-512 `JinagaSpec/Sha512.lean`, the port `ports/typescript/feed-identity.ts`).

*Form, not normal form.* The identity is taken of the feed's canonical form
(`Specification.form`, `Form.canon`), not of its normal form
(`Specification.normalize`). Distribution treats two feeds as one when their
forms are equivalent under a correspondence of givens (`Policy.distributes`,
`Specification.correspondences`), and the wire identity must relate exactly
those. The two differ: the form merges an alias written by hand (`x = d`), takes
only the givens the matches use, and lets givens correspond, where the normal
form keeps every given in its place. A first version over the normal form
(proved, `Feed.key_eq_iff` with no hypotheses, commit c242c02) was replaced for
that reason: under it `unused-given`, one feed to distribution, would be two
identities.

*The key* (`Feed.key`, jinaga-spec#129): the canonical key of the feed's form
with its used givens as nodes too (`Feed.form`, `Form.withNodes`), inside no
outer labels, each given coloured by its start fact (`Feed.colour`). The search
colours every node by its type and that colour (`nodeKey`, `Canonical.lean`;
`Form.canon` takes the colouring as an argument, by default none, `noColour`),
so refinement tells givens apart by type and start fact as it tells any nodes
apart, and one canonical labelling orders the givens with the form's own
nodes. The key is the canonical key, never the order, which depends on how the
search explores. Symmetric givens of one type and start fact are one orbit to
the search, so they get one identity under every assignment the automorphisms
allow; givens of one type and start fact that no symmetry exchanges are told
apart by the form, as any other nodes are.

*The design it replaced* (S3 as first merged): for each ordering of the used
givens sorted by type and start fact (`sortedOrderings`, `Feed.candidates`),
the givens' types and starts followed by the canonical key of the form inside
the givens in that order (`Feed.keyIn`); the least such key. Its cost was the
product of the factorials of the sizes of the groups of givens with one type
and one start fact, a brute force outside the canonical labelling. It is kept
in `Vectors.lean` (`keyIn`, `orderings`) as a cross-check: on every pair of
vectors it decides one feed or two as the new key does (the mutant table
below), though its keys differ.

*Cost.* Lean (`lake env lean --run`, interpreted), the key of a document with a
path to each of `k` givens of one type, all from one fact, by `k` roles (no
symmetry: the form alone tells them apart) or by one role (every exchange a
symmetry), in milliseconds:

| `k` | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| before, `k` roles | 4 | 26 | 125 | 786 | 7008 | 66817 |
| after, `k` roles | 5 | 7 | 12 | 21 | 32 | 50 |
| before, one role | 5 | 18 | 118 | 877 | 7973 | not run |
| after, one role | 11 | 28 | 70 | 110 | 217 | 423 |

and 12 givens by one role take 3.9 s after. The port (`npx tsx`, the same
feeds; before measured on main at f2db1f9):

| `k` | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| before, `k` roles | 7 | 14 | 58 | 258 | 1294 | 12237 |
| after, `k` roles | 8 | 8 | 6 | 7 | 17 | 10 |
| before, one role | 12 | 29 | 128 | 302 | 1080 | not run |
| after, one role | 7 | 11 | 19 | 19 | 36 | 51 |

`run-feed-identity-vectors.ts` (`TIMING=1`) times 3 to 8 givens of distinct
types and of one type and start fact: a few milliseconds each. Small feeds
cost slightly more than before (the givens are nodes of the search now); no
feed costs a factorial in its givens outside the labelling. The key is longer:
every node's entry writes its colour, empty or not (7 givens by `k` roles:
1742 numbers before, 6509 after), so **every feed identity changed**, not only
those of tied givens; the vectors were regenerated by `lake exe vectors`.

*`Specification.correspondences` is unchanged.* It must list every bijection
of the givens under which the forms are one, not one of them: a rule's given
takes the fact of each reader's given it corresponds to, and a symmetric form
relates every assignment its symmetries allow (`mem_correspondences`). The
coloured search yields one correspondence (`Feed.canonGivens_correspond`,
below); every correspondence is that one composed with an automorphism of the
form that keeps types, which the search does not enumerate. Listing them from
one search would need the automorphism group as output, a larger change than
#129 and not needed by the identity. So `correspondences` keeps testing each
type-keeping bijection by the key of the forms inside the givens in its order,
with no colouring (`noColour`), and `canonKey_iff` and `mem_correspondences`
hold as before; their proofs take the colouring as a parameter that is
`noColour` on both sides (`Form.key_complete`'s `hcol` holds by `rfl`).

*Recovering the correspondence* (jinaga-spec#134). The canonical order numbers
the givens (`Feed.canonGivens`, the canonical order's givens with their start
facts). `Feed.canonGivens_correspond` proves that, for two canonical feeds of
one key, pairing their givens place by place in that numbering is a
correspondence: the numberings are orders of the used givens with the same
types and start facts place by place, under whose pairing the forms are one.
So a party holding two feeds of one identity recovers **one** γ by zipping
their canonical numberings, with no search. The numbering is pinned by the
vectors (`canonGivens`, the given names in canonical order, written by `lake
exe vectors`): the port's runner checks each feed's list, and that zipping
the two lists of a pair that is one feed is a correspondence
(`chain-reversed` pairs `a` with `c` and `b` with `b`); a mutant that keys
correctly but numbers the givens wrongly is caught by a named vector. What
#134 still needs:

- **Every γ, not one.** #134 needs every correspondence up to the
  automorphisms of the form that fix the givens. Every other γ is this one
  composed with an automorphism of the coloured form (one that keeps types
  and start facts), which the search prunes by and does not enumerate. That
  every correspondence arises so is **not proved**, and listing them would
  need the search to return the automorphisms it prunes by, or a search per
  γ as `correspondences` does.
- **The numbering on the wire.** The wire identity is a hash of the key
  alone; a party that has only an identity and its own feed recomputes its
  own numbering (it is deterministic) and must receive or recompute the
  other's.

*The identity*: the key as a JSON array of decimal numbers with no spaces
(the serialization, `Feed.text`, `keyText`), its UTF-8 bytes hashed with
SHA-512, in URL-safe base64 with no padding. In jinaga.js's primitives that is
`urlSafe(computeStringHash(serialization))` (`src/util/encoding.ts`); the
port's runner checks every identity against it when given a jinaga.js
checkout. It is **not** `computeObjectHash(key)`: jinaga.js's `canonicalize`
writes a top-level array as an object, `{"0":...,"1":...}`, with its keys
sorted as strings, and that differs from the spec on every identity. A feed
with a given that has no start fact, or that cannot be put in canonical form
(`Specification.canonical`), has no identity (`Feed.of`). `lake exe vectors`
checks the reference SHA-512 against every content-hash vector.

*Theorems* (`Proofs/FeedIdentity.lean`). `Feed.key_eq_iff`: two canonical
feeds have one key exactly when they are one form with the same start facts
under a correspondence of their used givens (`Feed.Corresponds`), and
`Feed.text_eq_iff` the same of the bytes hashed (from `keyText_inj`). Neither
takes a hypothesis beyond the feeds' Bool checks (`Specification.canonical`).
Both rest on what the canonical key decides of a form whose nodes are coloured
(`Proofs/CanonKey.lean`, `CanonComplete.lean`, `Correspond.lean`, each now
taking the colouring `col` as a parameter): one key gives one order of node
types and colours place by place (`canon_nodeKeys`, from `nodeKey_split`) and
relates the forms under the pairing of the canonical orders (`canon_sound`);
and forms related by a bijection that keeps colours have one key
(`canon_complete`, `Form.key_complete`, each with the hypothesis `hcol` that
the bijection keeps colours; an automorphism the search prunes by keeps them,
`Form.autPrunes`). "One key, one correspondence" is
`Feed.canonGivens_correspond`: a given is at each place of one canonical order
exactly where a given of the other is, of its type and start fact
(`Feed.start_rel`), so the givens in canonical order correspond, and the other
pairs are a bijection of the forms' own nodes (`Pointwise.mem_zip_filter`,
`Form.equiv_withNodes`). "One correspondence, one key" is
`Feed.key_of_corresponds`: the correspondence's bijection of the nodes with
its pairing of the givens relates the forms with their givens as nodes
(`Form.withNodes_equiv`) and keeps colours, since paired givens have one start
fact. The invariance under a renaming or a legal reordering is
`Feed.key_rewrites` (jinaga-spec#130, below); the vectors `renamed`,
`swapped-sibling-matches`, `swapped-conditions` and `alias-in-either-order`
check it on the port. Deleted with the old design: `orderings`,
`sortedBy`, `sortedOrderings`, `Feed.candidates`, `Feed.keyIn`, `leastKey`,
`entryKey`, `minByKey_mem`, `length_rest_lt`, and their lemmas
(`mem_orderings`, `exists_perm_map`, `sortedBy_map`, `sortedBy_iff_pairwise`,
`eq_filter_append`, `mem_sortedOrderings`, `Feed.mem_candidates`,
`Feed.candidates_ne_nil`, `leastKey_mem`, `leastKey_congr`,
`entryKey_prefixFree`, `Form.equivUnder_congr`, `Feed.keyIn_transport`,
`types_of_typeAndStart`, `zip_pairNames`, `typeAndStart_halves`). The hash is
taken to be collision resistant; that is not stated. The one hypothesis on the input, `canonical`, is a Bool already,
ported (`canonical.ts`), enforced by `Feed.of`, with the negative vector
`not-canonical`.

*Vectors and mutants* (`vectors/feed-identity/`, `lake exe vectors`,
`run-feed-identity-vectors.ts`):

| mutant | caught by |
|---|---|
| the skeleton in written order (`computeFeedHash`) | `swapped-sibling-matches`, `swapped-conditions`, `givens-in-another-order`, `symmetric-givens`, `symmetric-three-givens`, `chain-reversed`, `givens-of-two-types`, `alias-in-either-order`, `tied-givens`, `three-tied-givens` |
| start facts in written given order | `givens-in-another-order`, `symmetric-givens`, `symmetric-three-givens`, `chain-reversed`, `givens-of-two-types`, `unused-given`, `three-tied-givens` |
| ignoring the start facts | `different-start-facts`, `chain-other-middle`, `swapped-givens` |
| givens coloured by type only, start facts listed in the order the labelling numbers them | `symmetric-givens`, `symmetric-three-givens`, `chain-reversed` |
| ignoring the tuple (`x [x = g]` merged into `g`) | `group-in-the-tuple` |
| (old design) an indexing that depends on the assignment picked | `symmetric-givens`, `symmetric-three-givens`, `chain-reversed` |
| (old design) the first sorted ordering, not the least | `tied-givens`, `three-tied-givens` |
| the givens written in the reverse order | none, as it must: it gives every vector's key |
| (old design) the least over every ordering of the givens | none, as it must: it decides every pair as the key does, with keys of its own |

The numbering of the givens (`canonGivens`, in every vector) has its own
mutants in the port's runner, which key correctly but number the givens
wrongly; each is caught where zipping a same pair's numberings is not a
correspondence: the givens in written order (`chain-reversed`,
`givens-in-another-order`, `givens-of-two-types`, `symmetric-givens`,
`symmetric-three-givens`, `three-tied-givens`, `tied-givens`), and the givens
numbered by the labelling with no colours (`chain-reversed`,
`symmetric-givens`, `symmetric-three-givens`).

*jinaga.js* (`probe.mts feedhash`, jinaga.js `computeFeedHash`): gives two
identities where the spec gives one on `swapped-sibling-matches`,
`swapped-conditions`, `givens-in-another-order`, `givens-of-two-types`,
`symmetric-givens`, `symmetric-three-givens`, `chain-reversed`,
`alias-in-either-order`, `tied-givens` and `three-tied-givens` (10 of the 13
pairs that are one feed), exactly the vectors that catch the written-order
mutant. It agrees on `renamed`, `unused-given`, `different-forms`,
`different-start-facts`, `chain-other-middle`, `swapped-givens`,
`group-in-the-tuple` and `swapped-out-of-scope` (it throws "Label d not
found" on the swapped feed, which has no identity). It returns
a hash for `missing-start` (the start reference is undefined) and for
`not-canonical`, where the spec has none. jinaga-server keys feeds by the same
function, so it diverges alike. The order dependence is jinaga/jinaga.js#362
(open); a comment adding these vectors and the standard is drafted, not filed.

### Established feeds: membership by isomorphism (jinaga-spec#134, phase 1, 2026-12-06)

A rule's feeds are the feeds of every connected writing of its share
specification (`Rule.writingFeeds`, #104). The replicator now enumerates them
once, when it loads the policy, and keeps one of each class: the rule's
**established feeds** (`Rule.established`, `establish`,
`JinagaSpec/Established.lean`). A request tests the requested feed against
them, with no normal form: a **counts check** first
(`Specification.countsAgree`), then every correspondence to each established
feed the check leaves (`Rule.candidates`, `Rule.assignments`). `Rule.covers`,
`Rule.shares` and `Policy.distributes` read the established feeds, and so do
the port's handlers (`ports/typescript/content-store.ts`, `established.ts`).
`Rule.feeds` (#104's one feed per normal form) is kept, unread by them, until
phase 2.

*The class.* Two writing feeds are one class when both are canonical, they use
the same givens (`usedGiven`, by name and type, in order), and their forms are
equivalent with **each given paired with itself** (`Specification.SameFeed`:
`Form.EquivUnder (O.zip O)`). One canonical key per feed decides it: the used
givens and the key of `Form.canon` with the givens as its fixed prefix
(`Specification.feedKey`, `Specification.feedKey_eq_iff`). `establish` keeps
the first feed of each key (`firstOfKeys`).

*Givens are coloured by identity at load.* A rule's given is its own colour,
as a requested feed's given is coloured by its start fact (#129). The rule's
user query reads its givens by name, so two writing feeds that are equivalent
only by swapping two of the rule's givens admit different requests, and they
are two established feeds. Plain isomorphism (any type-keeping pairing of the
givens) would merge them. Measured (`vectors/established/`): the
`load-swapped-givens` rule has 6 writing feeds and 5 established feeds, where
plain isomorphism keeps 3. `swapped-rule-givens` (`vectors/fact-read/`) is a
read that plain isomorphism refuses to a reader the rule admits.

**Finding: "at most one established feed matches; stop at the first" is
false.** #134 proposed that a requested feed matches at most one established
feed. Under identity colouring, a requested feed whose givens are tied (one
type, start facts of one type) can correspond to two established feeds that
differ only in which rule given is which. The reader may be admitted by the
second and not the first. So the request tries every candidate the counts
check leaves, and every correspondence to each. The mutant "stop at the first
established feed that corresponds" is killed by `swapped-rule-givens`, and
"keep only the first correspondence" by `tied-givens-second-correspondence`.

*The counts check* compares the requested feed with an established feed:

- used-given types as a multiset;
- node types as a multiset (`isPerm`);
- path conditions' roles as a set, as written or from the other end
  (`rolesRelated`);
- conditions as a set, recursively (`Form.countsAgree`).

Conditions and roles are compared as sets, not multisets, because the
canonical key collapses duplicate equivalent conditions (`setKey`): two
equivalent forms can have different numbers of each. Counting conditions is a
mutant killed by `counts-condition-twice`; counting only facts is one killed
by `counts-other-roles`. `countsAgree_of_correspondence` proves the check
never refuses a feed that some correspondence relates. `Rule.candidates_larger`
proves a feed with more facts than every established feed has no candidate.

*The mapping step* is `Specification.correspondences`: for each type-keeping
bijection of the used givens, it compares canonical keys. It is not a
VF2-style vertex-by-vertex mapping; each correspondence costs one canonical
labelling. No stored key is looked up, so recovering γ from a key (#129's
`Feed.canonGivens_correspond`) is not needed, and the "every γ" gap noted
under "Feed identity" does not arise here.

*Proved* (`JinagaSpec/Proofs/Established.lean`; all in `scripts/verify.sh`'s
axioms list):

- `Rule.established_spec`: every established feed is a canonical writing
  feed, every canonical writing feed is `SameFeed` as some established feed,
  and no two established feeds are `SameFeed`.
- `Specification.SameFeed.correspondences`: two feeds of one class have the
  same correspondences from every feed, so it does not matter which
  representative is kept.
- `Rule.mem_assignments`, `Rule.covers_iff`, `Rule.covers_iff_equiv`,
  `Rule.shares_iff` and `Policy.distributes_iff`: admission through the
  established feeds equals admission over every writing feed, under **every**
  correspondence γ.
- `countsAgree_of_correspondence` and `Rule.candidates_larger`: the counts
  check.
- `Rule.established_normalize`, invariance under the normal form, and
  `Rule.established_erase`, invariance under erasing projections.
- `firstOfKeys_congr`: keying through an injective function keeps the same
  feeds. The vector generator hashes each key before comparing it;
  `establishHashed_eq` (`ContentMutants.lean`, a test file, so not in the
  axioms list) derives from `firstOfKeys_congr` that this keeps the same
  feeds as `establish`.

T7 (`feed_own`, `Proofs/Serve.lean`), `Rule.covers_sound` and
`covers_shares` are re-proved through `Rule.covers_iff` over
`Rule.writingFeeds`. The normal-form results (`Rule.assignments_normalize`,
`Rule.shares_normalize`, `Proofs/Writings.lean`) are re-proved through
`Rule.established_normalize`, and the projection result `distributes_erase`
(`Proofs/Projections.lean`) through `Rule.established_erase`.

*Cost: what is bounded and what is not.* A request labels the **requested
feed itself**: `Specification.correspondences` runs the canonical labelling
on the requested feed's form under each bijection of its givens. The counts
check pins only the multiset of node types, the multiset of given types, the
set of role shapes and the set of condition shapes. So, against a loaded
policy:

- **Bounded by the policy:** the number of candidates (at most the
  established feeds), the bijections tried per candidate (those of the
  candidate's used givens, by type), and the number of facts `k` of a feed
  that passes the counts check (the candidate's). The cost of each test is
  bounded by the worst canonical labelling of **any** form with those counts,
  not by the established feed's own labelling.
- **(a) Symmetry is the requester's choice.** Of two forms with the same
  counts, the requester picks the one to label. A star (every fact pointing to
  the first) against a chain rule feed (each fact pointing to the previous)
  of one type and role passes the counts check at every `k` measured, 4 to
  15, and has no correspondence. Labelling the star costs more than the
  chain's own labelling, and the gap grows with `k` (reviewer's measurement,
  Lean, 2026-12-06: chain to chain 22, 82, 238, 564 ms and star to chain 59,
  476, 2314, 8220 ms at `k` = 6, 9, 12, 15). It stays bounded by `k`, which
  the policy bounds.
- **(b) Duplicate conditions are not bounded.** Conditions are compared as a
  set, because the canonical key collapses equivalent duplicates (`setKey`).
  So `undeletedDocuments`' feed with its negative condition written `n` times
  passes the counts check, corresponds, and is admitted, and labelling it
  grows faster than linearly in `n` (33, 69, 164, 627 ms at `n` = 50, 100, 200,
  400). `Rule.candidates_larger` does not stop it: it counts facts, and the
  duplicates are in conditions it compares as a set. Nothing in phase 1
  bounds `n`.

Options for phase 2, for the maintainer to decide:

- a stronger pre-check that never refuses an equivalence, such as comparing
  the histograms of stable colour-refinement colours of the two forms;
- a mapping guided by the established feed's colours, so the requester's
  form is never labelled on its own;
- for duplicates, either collapsing duplicate conditions in the request
  before mapping, or refusing a request that has them.

*Load cost.* The eight-negatives rule (`load-eight-negatives`) has 6930 writing
feeds and 1025 established feeds. In Lean, `establish` took 88 s comparing
the keys directly, since they share long prefixes; it is fast with the keys
hashed. The port loads the rule in about 12 s. `tooManyWritings` still
refuses that rule at load, and removing it is phase 2. The `symmetric-marks`
rule (five negative conditions of one type, told apart by role) has 300
writing feeds and 81 established feeds, and the counts check leaves one
candidate for its feed, a pruning that type checks alone can't make.

*Mutants* (`ContentMutants.lean`, `establishedMutants`; the port's fact-read
runner has the two that change admission):

| Mutant | Killed by |
|---|---|
| dedup by plain isomorphism, ignoring which given is which | `load-swapped-givens`, `swapped-rule-givens` |
| dedup by written form (`describeSpecification`) | `load-three-tags` |
| keep only the first correspondence | `tied-givens-second-correspondence` |
| stop at the first established feed that corresponds | `swapped-rule-givens` |
| no counts check (a correspondence to every established feed) | `counts-larger-than-every-feed` |
| count the facts only | `counts-other-roles` |
| count conditions as a multiset | `counts-condition-twice` |
| counts ignore the used givens' types | `counts-fewer-givens` |
| every bijection once the feeds are equivalent, ignoring start facts | `swapped-rule-givens` |
| givens paired in written order | `tied-givens-second-correspondence` |

`counts-fewer-givens` checks that the counts check compares the used givens'
types: a pair of one group has the facts and roles of a pair of two, but one
used given. Two more request mutants are killed: every bijection of the
givens once the feeds are equivalent, ignoring start facts
(`swapped-rule-givens`), and the givens paired in written order
(`tied-givens-second-correspondence`).

*Phase 2* removes `tooManyWritings` and `writingLimit`, `Rule.feeds` (with
`firstOfNormalForms`, `firstOfSorted`, `Rule.writingFeeds_of_feeds` and the
port's `ruleFeeds`), and S4's `flatSearch` and `Membership.lean`, and states
the cost theorem: done, next section.

### Established feeds: the request, collapsed and bounded (jinaga-spec#134, phase 2, 2026-12-06)

Phase 1 left the cost of a request in the requester's hands (above,
*Cost*): a feed that repeats a condition `n` times passed the counts check
and was labelled at a cost growing with `n`, and the requester chose which of
the forms with the policy's counts was labelled. The maintainer decided
(#134): collapse duplicates in the request before mapping, add a
colour-refinement histogram pre-check, state the cost bound as a theorem,
and delete the writing limit and the phase-1 leftovers.

**The request** (`Specification.request`, `Established.lean`) is the
requested feed's form collapsed inside its used givens (`Form.collapse`): at
each level, innermost first, its typed facts each once, its path conditions
the first of each edge key (`formEdgeKey`, which reads an edge from either
end; the level's nodes numbered in their written order), and its conditions,
each collapsed itself, the first of each canonical key inside the level's
nodes and the labels around it. `Rule.candidates` is now three pre-checks in
turn: the counts check; then a **size check**, the request's `Form.size` no
more than the established feed's form's; then a **histogram check**
(`Specification.histogramsAgree`): under some bijection `γ` of the used
givens, the invariant of the request's `formGraph` inside `γ`'s first names
is the feed's inside its second (stable colour refinement, no
individualization). A candidate is then labelled through the request
(`Specification.requestCorrespondences`), not the form as written.

*Proved* (`JinagaSpec/Proofs/Collapse.lean`, `Proofs/Established.lean`; all
in `scripts/verify.sh`'s axioms list):

- **Every writing of the requested feed means the same** (T7, #104).
  `Form.collapse_equiv`: the collapsed form is `Form.equiv` to the form,
  every label and node paired with itself. `Form.collapse_sat` and
  `Specification.request_sat`: it has the same solutions on every graph.
  `Form.collapse_key`: it has the same canonical key inside any order of the
  labels around it. This covers one requested feed and its collapse, not a
  rule: a rule that repeats a condition admitted different reads than the
  same rule written once until jinaga-spec#143 (below, "A repeated
  condition is one condition").
- **The collapsed form is what is labelled and mapped, and finds the same
  correspondences**: `requestCorrespondences_eq`
  (`f.requestCorrespondences e = f.correspondences e`). `Rule.mem_assignments`,
  `Rule.covers_iff`, `Rule.shares_iff` and `Policy.distributes_iff` hold as
  before, now through the request.
- **No pre-check refuses a correspondence.** `size_of_correspondence`: the
  request is no larger than any feed it corresponds to, from
  `Form.collapse_size` (no two of a collapsed form's typed facts, path
  conditions or conditions have one key, and each has one of the other
  form's: `sum_le_of_keys`). `histogramsAgree_of_correspondence`, from
  `Form.histogram_of_key`: the bijection of the nodes the key gives renames
  one form's graph onto the other's (`Form.corr_of_equiv`,
  `Form.Corr.graph`), and the invariant reads no name
  (`CGraph.Renamed.invariant`). With `countsAgree_of_correspondence`, they
  give `Rule.mem_candidates`.
- **The cost theorem**, `Rule.request_cost`, on what is labelled:

  ```lean
  theorem Rule.request_cost (R : Rule) (f : Specification) :
      (R.candidates f).Sublist R.established ∧
      ∀ e ∈ R.candidates f, e ∈ R.established ∧ f.countsAgree e = true ∧ f.request.size ≤ e.form.size ∧
      f.request.nodes.length = e.form.nodes.length ∧ f.usedGiven.length = e.usedGiven.length ∧
      (bijections f.usedGiven e.usedGiven).length ≤ e.usedGiven.length ^ e.usedGiven.length
  ```

  The feeds a request is labelled against are some of the rule's
  established feeds. Each the counts check leaves pins the request's facts
  and used givens to the feed's. The histogram and the labelling run only on
  a request no larger than the feed, since the size check comes first. At
  most `k^k` bijections are tried against a feed of `k` used givens
  (`bijections_length`). So the labelling's work, a function of the form it
  labels, is bounded by the established feeds' sizes, counts and
  bijections: by the policy. No hypothesis on the requester's symmetry is
  needed, since the form labelled is no larger than the feed.

*Residual cost, chosen by the requester* (an argument, not a theorem: the
spec has no cost model). Before the size check can refuse a request, two
passes read it as written. Building its form (merging, closure,
`eraseDups`) and the counts check run on every request, and are polynomial
in its length. The collapse runs only once some established feed passes the
counts check (`Rule.candidates` reads `f.request` after `countsAgree`; the
port builds it then, `lazyRequest`). It is not polynomial in general: it
labels each condition (`Form.canon` inside its level), and canonical
labelling is exponential in the worst case in a level's nodes. But after the
counts check every condition that reaches the collapse is one level deep,
since an established feed's filter holds no condition of its own, and has
as many facts as some established feed's condition. So each labelling the
collapse runs is of a level whose nodes are bounded by the policy, with path
conditions polynomial in the request's length, and the collapse compares
the keys of at most as many conditions as the request has. Its cost is
polynomial in the request's length times a function of the policy. No limit
on the request's length is part of the spec: a constant times the largest
established feed would be an arbitrary limit (decided 2026-12-06).

A read, not a single request, has another cost the requester chooses: the
number of feeds it requests (`buildFeeds`) is exponential in its restorable
conditions (jinaga-spec#144, open). Each feed is a request bounded as above.

*Measured* (`vectors/established/`; the generator checks every case catches
its mutants):

- `counts-condition-twice`: the request's repeat collapses, to size 6, the
  feed's. Labelled as written it would be 9 and refused.
- `collapse-conditions-that-differ` (`flaggedPair`, `flaggedPairBoth`): two
  conditions whose counts agree but which flag different documents are not
  one. The request keeps both (size 11 against 8), and the size check
  refuses it after the counts check left the feed.
- `histogram-star-against-chain` (`nodeChain`, `nodeStar`): phase 1's star
  against a chain passes the counts and size checks, and the histogram check
  refuses it before it is labelled.
- `collapse-nested-repeat`: the request collapses innermost first, to size
  9; collapsed at the top level only, 12. **Finding: a feed's filter holds
  no condition of its own.** `restorableDocuments`' filtered feed is
  `!E { x: Deleted [ … ] }`, the restoration dropped. So the counts check
  refuses any request with a condition inside a condition, and a top-level
  collapse refuses this request as the innermost-first one does. The vector
  pins the request's size. That does not make the two collapses alike by
  admission: inside a condition one level deep, which the counts check lets
  through, a path condition written from both ends is one edge
  (`collapse-edge-both-ends`, next).
- `collapse-edge-both-ends` (`deletedWithReason`,
  `deletedWithReasonBothEnds`, the reviewer's counterexample on #142): the
  filter's condition repeats the reason's path condition from the
  deletion's end. Collapsed innermost first the request is the rule's
  filtered feed, size 8, and corresponds; collapsed at the top level only it
  keeps both, size 9, and the size check refuses a feed the rule has. So
  does deduplicating path conditions as written (`eraseDups`, not
  `firstOfKeys` by `formEdgeKey`). `collapse-edge-both-ends-top`
  (`reasonOfDeletion`) is the same at the top level, size 7 against 8.
  Established feeds keep no nested condition (buildFeeds' contract, decided
  2026-12-06), so these two vectors pin the deduplication of edges.

*Mutants* (`ContentMutants.lean`, `establishedMutants`). The port's
established runner mirrors them, with the phase-1 request mutants, and
requires each to fail some vector:

| Mutant | Killed by |
|---|---|
| skip the collapse (size, histogram and labelling of the form as written) | `counts-condition-twice` |
| collapse the top level only | `collapse-edge-both-ends`, and `collapse-nested-repeat` by the request's size |
| deduplicate path conditions as written | `collapse-edge-both-ends`, `collapse-edge-both-ends-top` |
| collapse conditions whose counts agree (siblings that differ) | `collapse-conditions-that-differ` |
| no size check | `collapse-conditions-that-differ` |
| no histogram check | `histogram-star-against-chain` |
| histogram with the givens in written order (refuses a true correspondence) | `swapped-rule-givens` |

The vectors now carry the request's size and the places each pre-check
leaves (`requestSize`, `counted`, `sized`, `candidates`). A mutant of one
check shows there even when a later check hides it in the admission.

*Hypotheses.* The theorems on a form take `Form.Wf` (nodes named once, none
an outer label, closed) and the outer labels named once. At the
specification level both follow from `Specification.canonical`
(`Specification.form_setup`), which `Specification.correspondences` and
`requestCorrespondences` already check, returning none otherwise; its check,
port and negative vectors are #114's. `Rule.request_cost` takes no
hypothesis. No new hypothesis on the input.

*Deleted in phase 2* (decision 4; closes #113):

- `RuleRefusal.tooManyWritings`, `writingLimit`, `Specification.writingBound`
  and the bound's helpers (`Writings.lean`). The loader refuses no rule for
  its size: `rule-with-too-many-writings` is now `rule-with-eight-marks`,
  accepted, and `load-eight-negatives` loads it (6930 writing feeds, 1025
  established feeds). The policy's own complexity bounds a request
  (`Rule.request_cost`).
- `Rule.feeds`, `firstOfNormalForms`, `firstOfSorted`,
  `Specification.normalize_sorted`, `Rule.writingFeeds_of_feeds`,
  `Rule.feeds_normalize`, and the port's `ruleFeeds`. `Rule.feeds_rewrites`
  is replaced by `Rule.established_rewrites`: two rewritings of a rule have
  the same established feeds.
- S4's `flatSearch` and `Membership.lean`, with `MembershipCases.lean`,
  `Proofs/Membership.lean`, `Proofs/Search*.lean`, `vectors/membership/`,
  `ports/typescript/membership.ts` and its runner; `scripts/verify.sh`'s
  `check-feeds claims` and `membership-coverage` steps; and
  `CheckFeeds.lean`'s membership mutants, coverage, timing and Hamiltonian
  check. The established feeds decide membership. The sections below on
  S4, the writing bound and `Rule.feeds` are kept as the record of what was
  decided then.

### Open claims

Claims about the established feeds that are not proved. The first two were
checked by randomized checks deleted in #134 phase 2; the third, by the
dependent cut's screen, removed in #165 T12. None is checked at random now:
the repository is moving to proof only. The first is still exercised on
every feed vector, in part: `lake exe vectors` and `check-feeds mutants`
require each dependent feed to have the key of a feed of an enumerated
writing. All three are completeness questions (does a writing feed miss a
feed the rule has), not soundness; the first two are jinaga-spec#145.

- **Cut orders lose no feed, up to equivalence.** Of a level's orders the
  writings take only those that differ in which matches come before each cut
  (`cutOrders`, `Writings.lean`). The feeds of the orders not taken differ
  from one taken only in the order of their matches and in which match a
  filter is written on. That each is equivalent to some feed of a taken order
  was checked by `check-feeds claims`; it is not proved.
- **T7 for a rule rooted and joined as written**: each of the rule's own
  feeds is equivalent to some writing feed. Checked by the same step; not
  proved.
- **Theorem 5 on the rule side** (#165 T12): the rule that shares a read
  whose dependent feeds are all joined has a writing feed of each one's
  key. Theorem 5 (`dependentFeeds_written`) gives a writing in `Reorders`;
  three steps remain. (a) The first claim above, up to read key. (b)
  `isFeedable` keeps a writing with the feed: false without the
  joinedness hypothesis (vector `dependent-unestablished-writing`). (c)
  Normalize and collapse: plausibly `Rule.writingFeeds_normalize`,
  `Rule.writingFeeds_collapse` and `LegalRenaming.readKey`, for a read
  collapsed first as `Proof.feeds` does. A probe found no miss on 3,216
  random reads with joined dependent feeds or in a tier, nor on any feed
  case. One option, not a decision: build the rule side from each rule's
  `dependentFeeds`, so that `dependentReadKeys_reorders` matches
  reorderings without enumerating them. T12 left it open; T13 has since
  taken that option as a candidate (`Rule.dependentFeeds`) and proved the
  claim for it, per joined feed, for a read the rule's share reorders
  (`Rule.dependentShares_read_reorders`). For today's
  rule side the claim stays open as stated.
- **The candidate rule side under renaming** (#165 T13): the rule's
  dependent feeds have the same keys whatever its share's unknowns are
  named, and so whichever copy of a repeated condition collapse keeps
  (needs the dependent relabel lemmas). Reordering
  was part of this claim; T13 later proved it for reorderings of the
  collapsed forms (`Rule.dependentShares_read_reorders`, with
  `isJoined_levelRel`). Reorderings of the forms as written that the
  collapsed forms do not share (`sibling-conditions-swapped-rule`, sibling
  conditions declaring one label) still wait on the renaming. Probe A
  (`docs/tiers.md`, T13) found no key that differed among its 389 renamed
  feeds, and probe B none on its 298 reads renamed, and renamed and
  reordered; `check-feeds mutants` checks it on every feed case.

### A repeated condition is one condition (jinaga-spec#143, 2026-12-06)

`undeletedTwice`, `undeletedDocuments` with its negative condition written
twice (`!E { x1: Deleted … }`, `!E { x2: Deleted … }`), had 3 established
feeds where `undeletedDocuments` has 2. The third,
`d [!E {x1}], x2 [x2->document = d]`, crosses the two copies: `buildFeeds`
splits the specification at each negative condition, and with two copies
one feed reads the deletion under one label while the other label's
condition filters it. So the same rule, written two ways, shared different
reads (`Policy.shares`), and a read written with the repeat requested a feed
for which the rule written once has no established feed.

Each decision below follows from a requirement the maintainer stated for
#143.

- **Every writing of a rule means the same, and repeating a condition is a
  writing (R1).** So the collapse is of the specification, before any feed
  is built, on both sides: a rule's writings are those of its share
  specification's normal form renamed apart and collapsed
  (`Rule.connectedWritings`), and a read's feeds those of its specification renamed apart and collapsed
  (`Specification.collapsed`, `Proof.feeds`). Collapsing only one side
  leaves the other's extra feed. Collapsing each feed after it is built is
  too late, since the crossing feed is already one of them.
- **One feed has one identity.** Two conditions are one when they have one
  `repeatKey`: a path condition as written, an existential condition by its
  flag and the canonical key of its level (`levelForm`, `Form.canon`) inside
  the labels in scope. It is the key `Form.collapse` (#142) and `establish`
  already use. So two conditions written in different orientations or
  orders are one (checked: two rules with Form-equal conditions written in
  opposite orientations, in different orders, have established feeds of
  equal `feedKey`s), and two conditions whose counts agree but which read
  different facts are not (`repeated-conditions-that-differ`).
- **No arbitrary limits.** The collapse runs at every depth, innermost
  first, in child specifications too (`collapseMatches`,
  `collapseProjection`), not at the top level only.
- **The policy bounds the cost of a request.** A rule's writings are taken
  from the collapsed share specification, so it has no more established
  feeds than the rule written once. A read collapsed before its feeds are
  built requests no feed more than it would written once. Collapsed at the
  top level only, a requester could make one read request one more feed per
  repeat (`repeated-condition-nested-read`).
- **The rule side collapses the normal form, not the share as written.** One
  rule written in two orders must have the same established feeds
  (`Rule.established_rewrites`, #104, #134). Collapsing the share as written
  keeps whichever copy of a repeated condition is written first, so two
  orders of a rule that writes one condition from either end keep different
  copies and have different established feeds (the reviewer's counterexample
  on #147, `repeated-condition-reordered`). The normal form orders the
  conditions first, so every order keeps the same copy.
- **Both sides rename apart before collapsing.** The collapse must keep
  what it reads, and the proof of that (`collapseMatches_eval`) needs each
  label declared once: under shadowing, two conditions of one key can name
  different facts. Renaming (`withDistinctLabels`) first establishes it for
  every well-formed specification. The read side collapses
  `withDistinctLabels s` (`Specification.collapsed`); the rule side takes
  its writings from `withDistinctLabels R.share.normalize` collapsed
  (`Rule.connectedWritings`), so what they are taken from reads what the
  normal form reads (`Rule.writingSource_readsOf`, from
  `collapsed_readsOf`, every descendant of the normal form well formed). A
  rule that reuses a label stays connectable (`rule-reuses-a-label`,
  `repeated-condition-reused-labels`): its writings are compared with the
  share only at the share's canonical descendants (`Specification.readsAs`,
  below). That the normal form reads what the share reads, and that the
  writings read what they are taken from, are still unproved; `readsAs`
  checks the second at the canonical descendants.
  The mutant that collapses the normal form without renaming it apart is
  not in the table: no vector catches it, and on a well-formed share none
  can. Well-formedness forbids declaring a label already in scope, so a
  share reuses a label only across sibling existential conditions, and at
  every condition the labels in scope are distinct. Renaming apart is then
  a bijection on them, under which `repeatKey` (a path condition as
  written, an existential condition's Form key, both read through the
  labels in scope) keeps the same conditions equal. The two collapses drop
  the same conditions, and their writing feeds were equal on every
  established case, `repeated-condition-reused-labels` included.

*Proved* (`JinagaSpec/Proofs/Repeated.lean`, and the policy theorems at the
end of `Proofs/Writings.lean`; all in `scripts/verify.sh`'s axioms list):

- **(a) The collapse keeps the meaning.** `Specification.collapsed_reads`
  and `collapsed_readsOf`: for every specification whose descendants are
  well formed, its collapsed form reads what it reads, on every graph and
  every givens. The step is `Specification.collapse_readsOf` (well formed,
  each label declared once), from `collapseMatches_eval`. A dropped
  condition has the key of one kept before it, and two conditions of one key
  hold together (`repeatKey_sound`, from `Form.key_sound` and
  `Form.equiv_sat` through `repeatKey_existential`). The collapsed form is
  well formed and rooted (`collapsed_wellFormed`, `collapsed_rooted`), so
  every feed theorem applies to it: `reads_relevant` and the rest of
  `Proofs/Serve.lean` now read the collapsed form's feeds.
- **(b) The decision does not see a repeat, where proved.**
  - *The read side.* `Specification.collapse_collapse` (collapsing twice is
    collapsing once, with no hypothesis) and
    `Specification.collapsed_collapsed` (well formed): what a read's feeds
    are built from does not change when it is collapsed again. Hence
    `Proof.feeds_collapsed`, `Policy.shares_collapse` and
    `Policy.distributes_collapse`: the shape test and the fact read's
    decision are the same for a read and its collapsed form (well formed).
    For a read that declares each label once, `Specification.collapsed_eq`
    makes the collapsed form its collapse, `Specification.collapse_collapsed`
    says a specification and its collapse are built from one specification,
    and `Specification.collapsed_congr` says the same of two whose collapses
    are equal. These are idempotence facts: two reads that differ by the
    labels of a repeat (`undeletedTwice` and `undeletedDocuments`, `x1` and
    `x`) have different collapses. They are covered since jinaga-spec#149
    (below, "One read, written several ways"): `undeletedTwice_sameRead`
    makes them one read, and `Policy.shares_undeletedTwice` and
    `Policy.distributes_undeletedTwice` decide them alike under every
    policy; the vectors check the pair too (`repeated-condition-read`).
  - *The rule side.* `Rule.writingFeeds_collapse` and
    `Rule.established_collapse` (no hypothesis): two rules whose normal
    forms collapse to one normal form have the same writing feeds and
    established feeds, so every decision built on them is the same. That
    covers a rule and the rule with a condition written again under other
    labels (`undeletedTwice` and `undeletedDocuments`), and every reordering
    of a rule that repeats a condition (`repeated-condition-reordered`). It
    does not cover a rule and the same rule with the condition written again
    differently, so that the normal form sorts the new copy first: the rule
    with `linkedFromA` once and the rule with `linkedFromB` then
    `linkedFromA` (`repeated-condition-written-differently`). Their
    established feeds differ as written but have the same feed keys, and the
    read is admitted under both. That such rules always have established
    feeds of the same feed keys, and so the same decisions (`Rule.shares_iff`
    and `Rule.covers_iff` read the writing feeds only through
    correspondences, which one feed key fixes, `SameFeed.correspondences`),
    is not proved (jinaga-spec#148).

*Hypotheses and their checks.* `∀ d ∈ s.descendants, WellFormed d` is
`isWellFormedDeep` (`isWellFormedDeep_iff`), which `Proof.bound` and the
loader already run. `∀ d ∈ s.descendants, DistinctLabels d` is taken by
`collapse_readsOf`, `collapsed_eq`, `collapse_collapsed` and
`collapsed_congr`. Its check is new: `isDistinctLabelsDeep`
(`JinagaSpec/Feeds.lean`, `isDistinctLabelsDeep_iff`), ported in
`distinct-labels.ts` and recorded on each `vectors/distinct-labels/` vector
(`distinctLabels`; nine of the eleven break it). `withDistinctLabels`
establishes it for every specification (`withDistinctLabels_distinct`). No
algorithm needs it of its input: both sides rename apart before
collapsing, so the theorems about what the server decides (`collapsed_*`,
`Proof.feeds_collapsed`, the policy theorems) take only `WellFormed`.

*Open.* The unproved claim of (b): a rule's established feed keys when a
repeat is written differently (jinaga-spec#148). A read's decisions under a
legal renaming of its labels (jinaga-spec#149) are proved for reads apart
(below).

*A rule that reuses a label stays connectable.* Requirement: a legal rule
that loaded before #143 must still load. A share that reuses labels and
repeats a condition (`linkedFromA` and the same condition written from `B`
under the same labels `a` and `b`, `repeated-condition-reused-labels`) is
not canonical (it binds a label twice, or repeats a used given's name): it corresponds to nothing, and the
content read never reads it. Its collapsed writings bind each label once and
are canonical. `Specification.readsAs` compared the share and a writing at
every pair of descendants, and so found their correspondences different and
refused the rule as not connectable, where before #143 its writings bound
the labels twice too and it loaded. `readsAs` now compares only the pairs
whose descendant of the share is canonical. That is all
`Specification.binds_readsAs`, and through it T6 (`binds_local`), reads: it
is stated for canonical descendants only. The mutant that compares every
pair refuses the rule.

*Mutants* (`ContentMutants.lean`, `establishedMutants`, each with a field for
the rule's writing feeds and the read's feeds). The port's established
runner mirrors them, and reloads the rule for those that change its writing
feeds:

| Mutant | Killed by |
|---|---|
| no collapse | `repeated-condition-rule` (3 established feeds, not 2), `repeated-condition-read` (3 feeds, one not shared) |
| collapse the read only | `repeated-condition-rule` |
| compare a writing with the share at every descendant, canonical or not | `repeated-condition-reused-labels` (refused as not connectable) |
| collapse the share as written, not its normal form | `repeated-condition-reordered` (the reordered rule's established feeds differ) |
| collapse the rule only | `repeated-condition-read` |
| collapse the top level only | `repeated-condition-nested-rule` (4 writing feeds, not 3), `repeated-condition-nested-read` (4 feeds, not 3) |
| collapse conditions written alike (the two declare `x1` and `x2`) | `repeated-condition-rule`, `repeated-condition-read` |
| collapse conditions whose counts agree | `repeated-conditions-that-differ` (admitted, not refused) |
| collapse after building the feeds | `repeated-condition-rule`, `repeated-condition-read` |

*Vectors* (`vectors/established/`). A vector may now carry a read, with its
feeds, which of them are shared, and whether it is admitted:

- `repeated-condition-rule` (`undeletedTwice`): 2 writing feeds, 2
  established.
- `repeated-condition-read` (`undeletedDocuments` and the read
  `undeletedTwice`): 2 feeds, both shared, admitted.
- `repeated-condition-nested-rule` (`restorableTwice`): 3 writing feeds, 3
  established.
- `repeated-condition-nested-read` (`restorableDocuments` and the read
  `restorableTwice`): 3 feeds, all shared, admitted.
- `repeated-conditions-that-differ` (`flaggedPair` and the read
  `flaggedPairBoth`): 3 feeds, the first shared, refused.
- `repeated-condition-reordered` (`linkedFromA` then `linkedFromB`, and the
  other order as `rewritten`): the same established feeds in both orders,
  the read with `linkedFromA` once admitted under both.
- `repeated-condition-written-differently` (`linkedFromA` once, and
  `linkedFromB` then `linkedFromA` as `rewritten`): established feeds that
  differ as written, of the same feed keys, the read admitted under both.

- `repeated-condition-reused-labels` (`linkedFromA` and `linkedFromBReused`,
  the labels `a` and `b` reused): connectable, the read with `linkedFromA`
  once admitted.

A vector with `connectable` gives whether the loader finds the rule
connectable (`Rule.isConnectable`). A vector with `rewritten` gives that rule's established feeds, whether they
are the rule's (`rewrittenSameFeeds`), whether their feed keys are
(`rewrittenSameKeys`), and whether the read is admitted under it
(`rewrittenReadAdmitted`).

No existing vector changed.

*jinaga.js diverges* (the `jinaga-conformance` probe, `feeds`, on the two
rules' share specifications; filed as jinaga/jinaga.js#484). jinaga.js's `buildFeeds` does not
collapse a repeated condition. It builds 3 feeds for `undeletedTwice`, one
of them the crossing feed above, and 4 for `restorableTwice`, where the spec
builds 2 and 3. It behaves as the "no collapse" mutant does. jinaga.js
decides a read by `buildFeeds` on the read and on each rule
(`DistributionEngine`), so it inherits #143: a rule and the rule with a
condition repeated can share different reads.

### One read, written several ways (jinaga-spec#149, 2026-12-07)

A read's feed operations are to be functions of its class: two writings of
one read are decided alike. This is the first slice: the equivalence, with
two generators, and the two decisions.

*Proved* (`JinagaSpec/Proofs/ReadClass.lean`, `JinagaSpec/Proofs/Relabel.lean`;
all in `scripts/verify.sh`'s axioms list):

- **The decisions read only the keys of a read's feeds.**
  `Policy.shares_readKeys` and `Policy.distributes_readKeys`: two reads
  whose feeds have the same keys, as a set, have the same answer from the
  shape test, and, their givens bound to the same facts, from the fact
  read's decision. A feed's key is `Specification.readKey` (`Content.lean`):
  nothing of a feed that is not canonical, else its givens and its feed key
  (`Rule.shares_readKey`, `Rule.covers_readKey`, through
  `Specification.correspondences_readKey`). It is proved once and reused by
  every generator.
- **The class.** `SameRead` is the equivalence `ReadStep` generates, one
  constructor per generator. `SameRead.lift` carries any equivalence each
  step keeps to the whole class, so `SameRead.readKeys` and `SameRead.given`
  are one line each, and `Policy.shares_sameRead` and
  `Policy.distributes_sameRead` hold for every writing of a read. A later
  generator is a new constructor of `ReadStep` with two proofs: that it
  keeps the keys of the read's feeds (`ReadStep.readKeys`), and that it
  keeps the givens, as a list, literally (`ReadStep.given`), since the
  decisions bind the read's facts to its givens by position. Both present
  generators keep the givens as written, so the second is `rfl`; a
  generator that reorders or drops givens is not just a constructor, and
  needs the decisions restated for facts bound by name. No statement names
  renaming.
- **Generator: collapsing a repeat** (`ReadStep.collapse`, every descendant
  well formed): a read and its collapsed form have the same feeds
  (`Specification.collapsed_collapsed`, #143).
- **Generator: a legal renaming of a read apart** (`ReadStep.rename`, the
  renamed read well formed): `Specification.readKeys_relabel`, the feeds of
  the renamed read are the read's feeds renamed, the same list of keys. The
  renamed read is then apart too (`Specification.Apart.relabel`). Its steps:
  `Specification.collapse_relabel` (collapsing commutes with a legal
  renaming: two conditions have one `repeatKey` after it exactly when they
  had one before, `repeatKey_relabel`, from `levelForm_rewrites` and
  `Form.key_complete`), `buildFeeds_legal` (building feeds commutes with
  it), and `Specification.LegalRenaming.readKey` (each feed, renamed
  legally, keeps its key, from `canon_rewrites`).
- **The motivating pair.** `undeletedTwice_collapse`: `undeletedTwice`
  collapses to `undeletedDocuments` with `x` named `x1`, the key of its
  second negative condition being the first's by `repeatKey_relabel`. So
  `undeletedTwice_sameRead`, and `Policy.shares_undeletedTwice` and
  `Policy.distributes_undeletedTwice`.
- **A read and the read renamed apart are one read.**
  `SameRead.withDistinctLabels`: for a read whose descendants are well
  formed, `s` and `withDistinctLabels s` collapse to the same read, so two
  collapse steps relate them.

*Decisions*, each from the requirements stated for the work:

- **A feed's identity in the class is `readKey`, compared as a set (R2).**
  The decisions read a feed only through its correspondences, and those
  read only whether it is canonical, its givens and its feed key
  (`Specification.correspondences_eq_feedKey`). `readKey` reads the givens
  by name and holds no facts; `Feed.key` pairs the givens by start fact. On
  their own the two are incomparable; with the same facts bound to the
  givens, equal `readKey`s should give equal `Feed.key`s (argued, not
  proved). Every present generator keeps the givens' names, so `readKey`
  is the identity to prove equal: equal `readKey`s give equal decisions
  with no graph facts in the statement. A set, not a multiset: `Policy.shares` and `Policy.distributes`
  read the feeds through `List.all` and `isEmpty`, which see only
  membership, and the walk can yield one identity many times
  (jinaga-spec#151), so a multiset would tell apart writings the decisions
  do not.
- **A renaming is a step only from a read apart to a well-formed read
  (R1).** `Specification.Apart`: every descendant well formed and
  declaring each label once, the givens named once. On such reads renaming
  apart (`withDistinctLabels`) changes nothing, so the collapse is the
  collapsed form on both sides, and `levelForm_rewrites` needs the labels
  in scope named once. The renamed read must be well formed, which a legal
  renaming does not ensure: it may give an unknown a reserved name
  (`renaming-to-a-reserved-name`). The rest of its being apart follows
  (`Specification.Apart.relabel`), so the step asks only that.
  The checks are `Specification.isApart` (`Specification.isApart_iff`),
  ported as `isApart` (`ports/typescript/established.ts`), with the
  negative vector `renaming-a-read-not-apart` (`readApart` false); and
  `isWellFormedDeep` (`isWellFormedDeep_iff`), ported as `isWellFormed`,
  with the negative vector `renaming-to-a-reserved-name`
  (`renamedWellFormed` false).
  A read that is not apart is related to the read renamed apart, by
  collapsing (`SameRead.withDistinctLabels`). What is missing to rename it
  is one lemma: that a legal renaming commutes with `collapsed` up to a
  legal renaming between reads apart, that is, for `s` and `s.relabel f`
  well formed and `f` legal for `s`, `(s.relabel f).collapsed` is
  `s.collapsed.relabel g` for some `g` legal for `s.collapsed`. With it,
  `ReadStep.rename` would need only well-formedness on both sides. It is
  not short: `withDistinctLabels` picks fresh names from the names already
  taken, so it does not commute with a renaming on the nose. The vector
  `renaming-a-read-not-apart` is one such pair, in one class by collapse,
  rename, collapse: evaluated, its renamed read collapses to its collapsed
  read renamed, the collapsed read is apart and the renaming legal for it.
  Proving that for the concrete pair needs a hand proof like
  `undeletedTwice_collapse` (kernel evaluation does not reduce `collapsed`),
  and is not done.
- **Collapsing is a generator now, not later (R1, R4).** It is one line
  (`collapsed_collapsed`), and without it the motivating pair, whose two
  writings differ by a repeat and by a label, is in no class.
- **`SameReadFeed` stays in `Policy.shared_count` and `checked_count`.**
  It counts distinct feeds of one read, bound to the read's facts;
  `readKey` holds no facts, so two feeds of one `readKey` bound to
  different facts are two feeds the bound must count, and `readKey` cannot
  replace it. Replacing it with `Feed.key` needs the feeds' start facts as
  `FactRef`s, where the model has `FactId`s, and the implication
  `SameReadFeed → Feed.key` equal, which is argued in its docstring, not
  proved. Neither is cheap.

*Mutants* (`establishedMutants`, `ContentMutants.lean`, and the port's
runner), each pinned by a named vector (`vectors/established/`), and which
part of the statement it breaks:

| Mutant | Vector | Breaks |
|---|---|---|
| key a read's feeds by their text | `renamed-read` | `ReadStep.readKeys`: the renamed read's feeds have other texts, so `renamedSameKeys` is false |
| relabel skips child specifications | `renamed-read-child` | `Specification.relabel` at every depth: the child names `d`, no longer in scope, and the renamed read is not well formed |
| legality ignores the givens' names | `renaming-onto-a-given` | `LegalRenaming`'s injectivity on the givens: `d` named as the unused given `h` |
| legality without injectivity | `renaming-merges-labels` | `LegalRenaming`'s injectivity: `x` named `d` |
| legality lets a given be renamed | `renaming-moves-a-given` | `LegalRenaming`'s fixed givens: `g` named `h` in the matches only |

Two more vectors break one hypothesis each on well-formed reads:
`renaming-moves-onto-another-given` (`documentsOfFirstGroup` with `g` named
`h`: both reads apart, the renaming not legal, and the keys of their feeds
differ, `renamedSameKeys` false), so legality is needed and not only
well-formedness; and `renaming-to-a-reserved-name` (above).

A vector with `renaming` (`EstablishedCase.relabelBy`) gives the read
renamed (`renamed`), whether the renaming is legal (`renamingLegal`),
whether the read is apart (`readApart`), whether the renamed read is well
formed (`renamedWellFormed`), and, when both are well formed, whether their
feeds have the same keys (`renamedSameKeys`) and whether the renamed read is
admitted (`renamedReadAdmitted`). Only when both are well formed, since the
port builds no feeds of a read that is not. No existing vector changed.

*Not proved.* Other generators: reordering matches and conditions, and
replacing a condition by a Form-equivalent one (jinaga-spec#148). Renaming
a read that is not apart, which waits on the lemma above: a legal renaming
commutes with `collapsed` up to a legal renaming between reads apart. Not checked against jinaga.js: the
`jinaga-conformance` runners were not run on the renamed reads.

### A read's feeds, checked lazily (jinaga-spec#144, 2026-12-07)

A read's feeds are chosen by its requester. `n` restorable conditions of
different types give `2^(n+1) − 1` feeds (`buildFeeds`), and nothing in the
policy bounds `n`. Before this change a read was admitted by building every
feed of it, then asking of each whether some rule shares or covers it. So a
read the policy refuses at its second feed still made `2^(n+1) − 1`
requests. A read whose matches reach only predecessors cost as much,
because `buildFeeds` builds every partial feed before it drops those that
walk no successor edge.

**Requirements.** R1: every writing of a rule means the same. R2: one feed
has one identity. R3: no arbitrary limits. R4: the policy's complexity
bounds the cost of a permitted request, and a refused request costs no
more than that bound plus a polynomial in the request's length.

What is proved, and what is not (R4):

- The decisions are unchanged: lazy admission decides what `Policy.shares`
  and `Policy.distributes` decide (`Policy.shares_lazily`,
  `Policy.distributes_lazily`).
- A refused read stops at the first feed no rule shares or covers
  (`checkedUntil`); every feed checked before it is shared
  (`checked_shared`).
- The shared feeds of one read, no two of them `SameReadFeed`, number at
  most `Σ (k(m + 1))^k` over the policy's established feeds
  (`Policy.shared_count`, `Policy.checked_count`): polynomial in the read's
  givens `m`, of a degree `k` the policy bounds.
- R4 is not met for permitted reads with shared restorations. The walk can
  yield one feed identity superpolynomially many times: 121 feeds against
  75 distinct at n = 4, K = 1 (measured with the port under the cut as
  written), and 40 against 21 at n = 3, K = 1 (`read-shared-restorations`;
  31 under the cut as written, before T15b). A permitted read checks every
  one. This is open as jinaga-spec#151.

**Measured** (the TypeScript port before and after, on one machine):

| Family | Feeds | Before | After |
|---|---|---|---|
| `restorableBy [1..n]`, refused by the rule `restorableBy [1]`, n = 12 | 8191 | 99 ms | 9 ms |
| the same, n = 16 | 131071 | 1405 ms | 10 ms |
| `predecessorOnlyRestorable n`, admitted, n = 12 | 1 | 86 ms | 7 ms |
| the same, n = 16 | 1 | 1360 ms | 7 ms |

**What #147's collapse already removes.** The issue's example repeats one
condition `n` times. Collapsed, it has 3 feeds, not 8191, so #147 alone
fixes it. Conditions of different types are not collapsed, and still have
`2^(n+1) − 1` feeds: 8191 at n = 12, built in 82 ms. Computing each read
feed's key, as a deduplication would, took 412 s at n = 12. The key labels
the requester's form, and the policy does not bound that form.

**Decisions.**

- **D1. The bound on distinct feeds is a theorem, not a check** (R3). The
  idea to settle was a check: refuse a read with more distinct feeds than
  the policy has established feeds. It assumes read feeds map one to one
  onto established feeds, and they do not. The rule
  `(g: Group, q: Project) { d: Document [d->group = g] } => { tags = { x: Tag
  [x->document = d, x->project = q] } }` has 2 established feeds. The read
  with givens `p1 … pn`, and one such child for each, has `n + 1` distinct
  feeds. Each is shared, and the read is admitted (`read-many-children`,
  n = 4): each tag feed corresponds to the one established tag feed, under
  different start facts. A limit at the number of established feeds would
  refuse this read, which the policy permits. The true bound is
  `Policy.shared_count`: `Σ (k(m + 1))^k` over the policy's established
  feeds, where `k` is an established feed's used givens and `m` the read's
  givens. It is polynomial in the read's givens, of a degree the policy
  bounds, and does not depend on how many conditions the read has. It
  counts distinct feeds (no two `SameReadFeed`), not the feeds the walk
  yields (see D6).
- **D2. No count check** (R3, R4). Refusing at the first feed that is not
  shared already implies the bound on distinct feeds. Every feed checked
  before it is shared (`checked_shared`), so its distinct feeds are within
  `Policy.shared_count` (`Policy.checked_count`). A count check on distinct
  feeds as well would refuse nothing more. A count check on the feeds the
  walk yields, repeats included, would refuse permitted reads (R3), so it is
  no answer to D6 either.
- **D3. No deduplication by identity before the check** (R4, measured).
  Computing a read feed's key labels the requester's form. The checks that
  `Rule.request_cost` bounds (counts, then size, then histogram) run before
  any labelling, and refuse a feed no established feed could match. A
  deduplication run first would bring back the unbounded labelling: 412 s
  at n = 12, against 9 ms. Deduplicating by text would give one feed two
  identities (R2), and is not part of the design.
- **D4. The walk is lazy, in `buildFeeds`' order, and enters only a branch
  that yields a feed** (R4). `walkFeeds` (`Walk.lean`) follows
  `levelFeeds`, `negFeeds` and `projectionFeeds` step for step. It enters a
  branch only when the partial feed it starts from walks a successor edge,
  or when something the branch can add does (`deepWalks`,
  `projectionGrows`, read from the specification alone).
  - `walkFeeds_eq`: the walk makes `buildFeeds`' feeds, in the same order.
  - `levelWalk_ne_nil`, `negWalk_ne_nil`: the walk enters no branch that
    yields nothing (proved). It still builds a partial feed it may not keep
    at each node it visits: the excluding feed, to test it, and the filtered
    one when it goes on filtered. So the work between two feeds it yields is
    polynomial in the specification: an argument, not a theorem. The feed
    vectors pin how many partial feeds it builds (`built`), and the port's
    walk must build as many (`npm run feeds`, with `PORT`).
  - The port yields the feeds from a generator (`walkFeeds`,
    `ports/typescript/feed-builder.ts`). Admission stops at the first
    refused feed (`everyFeed`, `content-store.ts`).
- **D5. The same answers** (R1). Lazy admission decides what
  `Policy.shares` and `Policy.distributes` decide (`Policy.shares_lazily`,
  `Policy.distributes_lazily`, through `walkFeeds_eq`). No rule or read
  changes meaning, and every existing vector passes unchanged.
- **D6. R4 for permitted reads with shared restorations is left open, as
  jinaga-spec#151** (R4, decided 2026-12-07). The walk yields one identity
  along several paths, superpolynomially many in the reviewer's family
  below, and a permitted read checks every one. Two options were taken:
  (a) record R4 as not met there, in this change; and (b) enumerate each
  identity once, as its own issue (#151). That needs a canonical multiset
  enumeration of the restorations of interchangeable conditions, each
  going on into its own walk, and a proof that two canonical choices never
  give one identity. Not taken: (c) pruning, after a level is filtered,
  every later condition of the same level (by `repeatKey`, no labelling).
  It removes the repeats of a filter taken twice, but leaves the `K^n`
  orders in which conditions take shared restorations, so it does not meet
  R4. It changes `buildFeeds`, and so every proof about feeds, for a
  partial gain.

**Theorems** (`Proofs/Walk.lean`, `Proofs/Admit.lean`):

- `walkFeeds_eq (s) : walkFeeds s = buildFeeds s`. No hypotheses.
- `levelWalk_eq`, `negWalk_eq`, `projectionWalk_eq`: the walk is the
  filter of `buildFeeds`' partial feeds. Some feed of a branch walks a
  successor edge exactly when the walk's test holds. The only hypotheses
  are on the continuation: it yields the filter of its `buildFeeds`
  counterpart, and `kg` says whether that counterpart adds a feed that walks
  a successor edge.
- `levelWalk_ne_nil`, `negWalk_ne_nil`: the walk yields a feed exactly when
  its test holds. The hypotheses are the same.
- `Policy.shares_lazily`, `Policy.distributes_lazily`, `all_take_checked`,
  `checked_shared`: no hypotheses.
- `Policy.shared_count (P p) {fs}` has two hypotheses: some rule of `P`
  shares each of `fs`, and no two of `fs` are one feed (`SameReadFeed`,
  under the read's binding of its givens). Both say what is counted. They
  are not conditions on the input, so neither needs a check.
- `Policy.checked_count`: the same count, for the feeds lazy admission
  checks before the last one it checks.

**Mutants.** Each was written before its theorem, and each is caught by a
named vector.

| Mutant | Caught by |
|---|---|
| walk: build every partial feed, and drop afterwards (eager) | `predecessor-only-restorable`, `predecessors-only` and 4 more (`lake exe check-feeds mutants`) |
| walk: enter a branch only when its partial feed already walks a successor edge | `predecessor-then-successor`, `predecessor-then-deleted`, `successor-two-conditions-deep`, `predecessor-parent-successor-child` |
| walk: a level adds only what its own matches walk, not its negative conditions | `successor-two-conditions-deep` |
| walk: a branch adds nothing of the conditions after it | `predecessor-then-deleted` |
| walk: a branch adds nothing of what follows the level | `predecessor-then-successor`, `predecessor-parent-successor-child` |
| read: check every feed before deciding (eager) | `read-restorable-twelve` (`readChecked` 8191, not 2), `repeated-conditions-that-differ` |
| read: admit at the first shared feed | `repeated-conditions-that-differ` |
| read: refuse a read with more feeds than the rule has established feeds (the count bound per rule) | `read-many-children` |

The port is held to the same laziness. The established runner decides each
read with the production `everyFeed` (`content-store.ts`) and a check that
counts, so an admission that checks every feed fails `readChecked`. The
feed runner counts the partial feeds the port's walk builds against
`built`, so a walk that builds every partial feed and then filters fails.

The other mutants first proposed are not mutants of this design:

- "No dedup" is the design (D3).
- "Dedup by text, not key" changes a step the design does not have.
- "Count bound per policy" is D1's rejected check. `read-many-children`
  refuses it per policy as well as per rule, because its one rule is the
  whole policy.

**Vectors.**

- `vectors/feeds/`: `predecessor-only-restorable`, `predecessor-then-successor`,
  `predecessor-then-deleted`, `successor-two-conditions-deep` and
  `predecessor-parent-successor-child`. In `predecessor-only-restorable`,
  n = 4: 1 feed out of 63 partial feeds. jinaga.js's `buildFeeds` makes the
  vector's feeds on each of the five, structurally (`npm run feeds`).
- `vectors/established/`:
  - `read-restorable-twelve`: 8191 feeds, 2 checked, refused.
  - `read-many-children`: 5 feeds against 2 established, all shared,
    admitted.

  - `read-shared-restorations`: the reviewer's family below at n = 3,
    K = 1: 40 feeds, 21 distinct (`readDistinct`; 31 before T15b), all 40 checked,
    admitted.

  A read vector now gives `readFeedCount` and `readChecked`. It lists the
  feeds (`readFeeds`, `readFeedsText`, `readShared`) only when there are 16
  or fewer.

**Open: repeats (jinaga-spec#151; R4 not met for permitted reads).**
`Policy.shared_count` counts distinct feeds. Lazy admission checks feeds as
the walk yields them, repeats included, and the walk can yield exponentially
more feeds than are distinct.

- Take conditions `c_1 … c_n` that share restoration options `r_1 … r_K`,
  each with a distinct `s_i` of its own. The walk yields about `(K + 2)^n`
  feeds, against about `2^n · C(n + K, K)` distinct ones.
- The repeats arise because the conditions' levels are one: a filter taken
  twice is the filter taken once, and two conditions restored through the
  same restoration in either order give one feed
  (`read-shared-restorations`). A different given bound to the same start
  fact is another source.
- Measured with the port (the reviewer's scripts): 121 feeds against 75
  distinct at n = 4, K = 1. With K near n, a permitted read's cost, its
  feeds times the policy's established feeds, grows faster than any
  polynomial in the policy.
- That a walk can yield each distinct feed once is not proved, and is
  jinaga-spec#151 (D6). Deduplicating by key is ruled out by D3.
- A refused read costs, by D4, the feeds up to and including the first one
  refused. By D2 and `Policy.checked_count` the distinct feeds among them
  are bounded; how many they are with repeats is not.

*jinaga.js.* jinaga.js decides a read with `buildFeeds` on the read
(`DistributionEngine`), which builds every partial feed. The new feed
vectors pass against jinaga.js (`npm run feeds`: 30 of 30 covered, and the
five new ones structurally equal). How long jinaga.js takes to admit
`read-restorable-twelve` was not measured with a conformance runner.
Nothing is recorded as a divergence and nothing is filed.

### A writing keeps the form (jinaga-spec#130, 2026-12-06)

`Proofs/FormRewrites.lean`. S2 and S3 left three facts unproved. Two are now
theorems; the third is left.

**Equivalence is transitive.** `Specification.equivUnder_trans`: take
canonical `s`, `t` and `u`, and orders `o`, `o'` and `o''` of their used
givens with the same types place by place. If `s` and `t` are equivalent
under the pairing of `o` with `o'` (`Form.EquivUnder`, the names zipped), and
`t` and `u` under the pairing of `o'` with `o''`, then `s` and `u` are
equivalent under the pairing of `o` with `o''`. Pairing by place composes the
bijections of the givens. Any two bijections can be written with the second's
first labels in the first's second order, so this is composition in general.
The proof is two lines: key equality is transitive, and `canonKey_iff` turns
each equivalence into one.

**A writing keeps the form.** `Specification.form_rewrites`: if `s` is
canonical and `s.Rewrites t` (unknowns renamed legally, matches and
conditions reordered at every depth), then `t.usedGiven = s.usedGiven`. Their
forms are also equivalent (`Form.EquivUnder`) under the pairing of each used
given with itself. `t` need not be canonical: the proof asks of it only that
it declare each label once and none of the used givens, which a writing keeps
(`Specification.distinct_rewrites`, from `declaredInMatches_reorders`, a
permutation of the declared labels). Corollaries:

- `Specification.canon_rewrites`: if `t` is canonical too, the canonical keys
  under the used givens are equal.
- `Feed.key_rewrites`: if `s.Rewrites t`, `Feed.of s start = some f` and
  `Feed.of t start = some g`, then `f.key = g.key`. So a specification's feed
  identity (`Feed.text`) is that of every writing of it that has a feed, from
  the same start. It needs no canonicity hypothesis, since `Feed.of` returns
  only canonical feeds.

A writing of a canonical specification need not be canonical, so it need not
have a feed. `isScopedMatches` reads the order of a level's matches: given
`g: Group`, the matches `d: Document [d->group = g]` then
`c: Comment [c->document = d]` are canonical, and the same two swapped are a
writing (`ρ` the identity) that names `d` before declaring it, so they are
not canonical and have no identity. The vector
`feed-identity/swapped-out-of-scope` pins this: the pair has one form but
only the first has an identity.

How the proof goes. A writing changes a level's form only in the names of its
nodes. `mergeTarget` merges each class of labels joined by equalities into
its outer label, or else into its first unknown, and which unknown comes
first depends on the order. So `levelForm_rewrites` pairs each node with the
node its unknown's renaming stands for. It recurses into the conditions and
passes the outer levels' pairing down. It rests on three facts:

- `closure_joined`: the bounded closure (`closure`, `eqs.length + 1` steps)
  is the whole class, whatever the order. Each step that adds a label joins
  one more equality with both ends inside, so the closure stops growing in
  time.
- `LevelCorr.target`: merging reads labels only by class, type and whether
  they are outer, so it commutes with a renaming that tells the level's
  labels apart.
- `freeIn_rel`: a writing names the same free labels, renamed, so the used
  givens agree.

The proof reads the reorderings as sets of related items (`Both`, `MatchRel`,
`CondRel`). That is all the form needs, since it compares its nodes, edges
and conditions as sets.

**Left: one normal form, one form key** (the third item). For canonical
`s` and `t` with `s.normalize = t.normalize`, `normalize_eq_iff` gives some
`n` with `s.erase.Rewrites n` and `t.erase.Rewrites n`, and `form_rewrites`
makes the forms of `s` and `t` each equivalent to `n`'s under the identity on
the givens. `n` need not be canonical (the example above), so
`canonKey_iff` and `equivUnder_trans`, which ask every form to be a canonical
specification's, do not join the two. Closing the item needs one of:
equivalence symmetric and transitive at the level of forms
(`Form.equiv` composed through the bijections of the nodes, with no
canonicity), or `Specification.Rewrites` symmetric and transitive, so that
`s.erase.Rewrites t.erase` and `canon_rewrites` applies. Neither is proved.
jinaga-spec#134 would make the item obsolete, so it was not done here.

### A rule's feeds have no polynomial characterization (jinaga-spec#116, measured 2026-12-05)

*`Rule.feeds`, the measurement's other inputs and the measurement script are
deleted in #134 phase 2; the script is at `c4cca54:scripts/s4-measure/Measure.lean`. The
Hamiltonian reduction is moot: it was about deleted code.*

S4 asked for `Rule.feeds` defined without enumerating writings and
polynomial apart from canonical labelling. Measured with today's
enumeration, one feed of each normal form
(`c4cca54:scripts/s4-measure/Measure.lean`, `lake env lean --run`), it cannot be:

| family (given `g`) | size | rule feeds up to normal form |
|---|---|---|
| one match, `e` negative conditions of distinct types | e = 1..8 | 2, 5, 13, 33, 81, 193, 449, 1025 = `1 + e·2^(e−1)` (writings 1, 2, 6, 18, 50, 130, 322, 770) |
| the same, of one type | e = 1..6 | `e + 1` |
| `n` sibling matches of distinct types, one negative condition each | n = 1..6 | `1 + n·2^(n−1)` |
| the same, of one type | n = 1..5 | `n + 1` |
| `n` siblings with a restorable delete `!E{r [!E{s}]}`, distinct types | n = 1..4 | 3, 10, 35, 124 |
| the same, of one type | n = 1..4 | 3, 6, 10, 15 |

The rule with eight negative conditions (`rule-with-too-many-writings`) has
770 writings, 6930 writing feeds and 1025 rule feeds. Enumerating them
takes 11.6 s in Lean (interpreted) and 0.90 s in the port.

Three lower bounds. They are measured and argued; none is proved in Lean:

1. **The union over writings is exponential.** In the first family, the
   writing that places a set `S` of negative conditions before condition
   `c` gives `c`'s excluding feed with `S` as filters. The pair `(c, S)` is
   invariant under renaming and reordering, so these feeds have pairwise
   distinct normal forms: `1 + e·2^(e−1)` feeds from a rule of size `O(e)`.
   One writing has `e + 1`.
2. **One writing is already exponential.** The choice between filtering
   and restoring gives `∏(1 + rᵢ)` complete feeds, where `rᵢ` is the number
   of negative conditions of the i-th delete, plus the excluding feeds:
   `2^(n+1) − 1` feeds of one writing as written (`Specification.feeds`)
   for `n` restorable deletes of distinct types, all of distinct normal
   forms. "T7 for rule feeds" (the #104 requirement that a rule connected
   as written keeps a feed equivalent to each of its own) is checked by
   `check-feeds`, not proved. It makes any `Rule.feeds` keep them, and a proof's own `p.feeds`, which
   `Policy.distributes` builds on every request, has as many. The best
   achievable cost is therefore proportional to the number of feeds, not
   polynomial in the rule.
3. **Membership is NP-hard** under the #104 definition, however it is
   represented. The reduction is from directed subgraph isomorphism:
   - The rule encodes a graph `G`: vertices are matches of type `V` joined
     to `g`, and edges are matches of type `E` with roles `a` and `b` to two
     vertices. It also has one cut match `c` with `!E{x}`.
   - The feed is `H`'s encoding, then `c`, then `x`.
   - The matches a writing can place before the cut are exactly the sets
     closed under `Match.needs`, so `Rule.shares R f` holds iff `H` is a
     subgraph of `G`.
   - This was checked on six instances: path in path, triangle in path,
     path in triangle, two disjoint edges in a triangle, an edge and an
     isolated vertex in a triangle, and an out-star in a path.

   A proof whose specification is that feed with `x` positive has exactly
   one feed, so `Policy.distributes` decides the same question. So
   `Rule.shares`, `Rule.covers`, `Policy.distributes`, the fact read and the
   feed endpoint are not polynomial in the rule and the feed together, even
   with polynomial canonical labelling, unless P = NP. No representation
   computed in polynomial time from the rule decides membership in
   polynomial time. A table built at load (exponential) and then looked up
   per request is not ruled out. That is R2 below. A brute-force comparison
   on 736 small graphs found no disagreement with the reduction.

   **One negative condition and a path pattern suffice** (the maintainer's
   sharpening, 2026-12-05). The construction is the same, with `x` of a
   fresh type attached to `c`, and the requested feed is the encoding of a
   directed path on `|V(G)|` vertices, then `c`, then `x`.
   - Every set of vertex and edge matches closed under endpoint
     dependencies can precede `c`: the selected vertices, then their edges,
     then `c`, then the rest. All of these prefixes are connected through
     `g`.
   - An equivalent feed must come from that cut, because only it
     introduces `x` as a positive match.
   - The correspondence is injective and preserves roles, so a matching
     prefix exists exactly when `G` has a directed Hamiltonian path.

   So a fixed root, one cut and a path-shaped pattern do not make
   membership tractable. Checked on random graphs and named vectors, not
   formalized in Lean (next section, "The Hamiltonian reduction, checked").

**Decision (the maintainer, 2026-12-05).** #104's union stays the
specification of which feeds exist, and the course is R2's semantics.
Eager enumeration is replaced by an exact membership test computed on
demand, driven by the requested feed. The test:
- compiles the rule into typed matches, role constraints, scope
  dependencies, and cut and restore choices;
- pins the givens by position;
- filters candidates by type and role chain;
- propagates dependencies and enforces injectivity;
- searches what stays ambiguous.

A successful witness (a connected writing or cut witness, the choices that
produce the feed, and the correspondence) is checked against the existing
semantics. Precedents for the matching step are Solnon's LAD and the
Glasgow Subgraph Solver. S4's acceptance becomes: do not materialize the
union, and report the worst-case cost of deciding membership separately.
A caller that needs every feed still pays the output cost: `Tupled` and
`Relevant`, and the stream's wake-ups (#102). #55's refusal of a proof not
connected as written stays. If predictable polynomial request time is ever
required, the reduction points to a change in the accepted rule fragment or
in distribution semantics, not to an algorithm. The courses weighed:

* **R1.** A rule's feeds are those of one canonical connected writing, and
  a proof's feeds are built from its own canonical writing, not its written
  order.
  - Cost: one writing's feeds, which bound 2 shows can still be
    exponential. There is no union and no subgraph-isomorphism test, and
    T7 for rule feeds holds by construction.
  - Not yet argued: that a canonical connected writing can be found
    without enumerating writings. `Rule.connectedWritings` filters the
    enumeration today.
  - It replaces #104's union. #104 rejected one canonical order only
    because proofs kept written order.
  - It needs a ruling against #55 ("refuse, not reorder"): it reorders,
    but only among connected writings.
* **R2.** Keep the union, computing each distinct feed once.
  - Rule load grows as `e·2^(e−1)` (about 10⁷ feeds at `e = 20`), and
    bound 3 leaves no shortcut.
  - Without `writingBound`, load time is unbounded.
* **R3.** Admit a proof feed that narrows a rule feed (extra filters or
  matches).
  - This widens `Policy.distributes`.
  - It is query containment, which is NP-hard again.

### Membership decided on demand (jinaga-spec#116, 2026-12-05)

*Deleted in #134 phase 2, with its checks: the established feeds decide
membership. Its unproved claims are listed under "Open claims".*

The decision above, implemented. `Rule.correspondencesOf` (`Membership.lean`)
finds the correspondences of a requested feed's givens to the givens of the
rule's normal form `n` under which some feed of a connected writing of `n`
corresponds to it. `ports/typescript/membership.ts` is its line-for-line
port.

**The fragment** (`Specification.isSearchFragment`; its meaning is
`isSearchFragment_iff`). A normal form is in it when:
- every condition of every match `m` is flat for `m`
  (`Condition.isFlat m.unknown.name`): a path condition with roles, or a
  negative existential condition on one match whose conditions are all path
  conditions with roles that end at `m`;
- its projection has no child specification;
- the labels it declares at any depth (`declaredMatches`) are distinct, and
  none is a given's.

`unmarkedDocuments` (the eight-negative rule), every `hamRule G` and
`commentsAndTags` are in it. A rule with an equality, a positive existential
condition (`membership-positive-siblings`), a negative condition of more than
one match or with conditions of its own, a child specification, or a reused
label (`membership-reused-label`) is not. For such a rule the definition
decides, over every writing (`writingFeedsOf`).

**The search** (`flatSearch`), for each one-to-one map `γ` of the feed's
givens to the normal form's that keeps types:
1. embed the nodes of the feed's form one to one into the rule's matches at
   any depth (`flatSites`) of the same types, each next to one already placed
   (`nodeOrder`). Every edge of the form must be a path condition of the rule
   between the images, roles included and from either end (`embedNodes`,
   `fits`);
2. find where the feed stops (`flatCut`). If the embedding touches no match
   of a negative condition, the feed walks every match. If it touches one,
   the match `x` of a negative condition of `o`, the feed stops there. If it
   touches more, no feed corresponds: a feed passes through at most one
   negative condition;
3. plan a writing (`flatPlan`). With no stop, the first order. With a stop,
   cut the level at `o` with the touched matches before it, and cut `o`'s
   conditions at `x` with before it the other negative conditions of `o` that
   a condition of the feed's form accounts for (`flatKeep`);
4. write the plan (`writeSpec`) and check it (`flatCheck`). If the writing is
   well formed, connects every feed and its feeds have canonical forms, the
   verdict is `found` when one corresponds to `f` under `γ` and the embedding
   (`correspondsUnder`), and none otherwise. Any other writing is not one the
   check covers, and the verdict is `unknown`.

`Specification.flatCorresponds` answers `found` with yes, none with no, and
`unknown` by the definition. `Rule.correspondencesOf` runs it for a normal
form in the fragment, and the definition for any other.

**Proved** (`Proofs/Membership.lean` and the `Proofs/Search*.lean` files it
lists, standard axioms only):
- `flatSearch_found`: what the search finds is a correspondence of a feed of
  a connected writing;
- `flatSearch_complete` (the feed that stops at a negative condition in
  `flatSearch_stop`): in the fragment, when a feed of a connected writing
  corresponds under `γ`, the search does not say none. The proof has four
  steps:
  - the bijection of the correspondence is one the embedding reaches
    (`embedNodes_complete`);
  - the feed walks every match or stops at one negative condition
    (`mem_feeds_of_writing`, `mem_levelFeeds`);
  - the planned writing cuts where the feed stops (`writeLevel_cut`,
    `writeConditions_cut`), and has a feed whose matches cover the requested
    feed's, up to filters its form accounts for;
  - that feed corresponds under the same bijection
    (`correspondsUnder_of_covers`);
- `flatCorresponds_iff`, `Rule.correspondencesOf_eq` and
  `Rule.mem_correspondencesOf`: the dispatch equals the definition over every
  writing feed (`Rule.writingCorrespondences`, over `Rule.writingFeeds`);
- `Rule.searchCovers_iff` and `Rule.searchShares_iff`: the search covers
  and shares exactly what the definition does over every writing feed;
  `searchCovers_tupled`: T1 for the search, through `tupled_of_corresponds`,
  which `covers_tupled` shares;
- `Rule.correspondencesOf_normalize`, `Rule.searchCovers_normalize` and
  `Policy.searchDistributes_rewrite`: the search reads only the normal form.

The completeness proof reads the canonical form's definition (`Form.equiv`,
`bijections`, `levelForm`) in these places: `correspondences_of_correspondsUnder`,
`isBijection_iff`, `levelTarget_eq_id`, `levelRep_eq`, `levelRep_id`,
`levelForm_noEq`, `levelForm_outer`, `levelForm_flat_outer`, `equiv_parts`,
`Form.equiv_of_parts`, `sameUnder_congr_right`, `bijections_perm`,
`equiv_of_cover`, `correspondsUnder_of_covers` and `FlatCovers`, and the search's own
definitions `Specification.correspondsUnder` and `flatKeep`. S2
(jinaga-spec#114), which decides correspondences by canonical keys, keeps
`Form.equiv` as the definition of one form, and the proof reaches
`Specification.correspondences` through `mem_correspondences_search` alone.

**Not proved.**
- How often the search needs the definition. Within the fragment it falls
  back wherever the writing it plans is not one its check covers.
  `membership-suffix-connects` is one such rule. No theorem bounds how
  often. `check-feeds membership-coverage SEED` measures it on 300 random
  rules (`genMembershipRule`), a third of them with kinds outside the
  fragment:
  - seed 1: 206 of 300 rules in the fragment, 2574 correspondences tried
    there: 806 found, 1747 refused, 21 (0.8%) decided by the definition;
  - seed 2: 208 of 300 in the fragment, 2483 tried: 736 found, 1727
    refused, 20 (0.8%) decided by the definition.
  (Before S2's canonical forms, jinaga-spec#114: 2568 tried, 792 found, 29
  by the definition; and 2463, 737, 19.)
  The run counts the search's verdicts only: that the dispatch agrees with
  the definition is proved (`Rule.correspondencesOf_eq`), so it does not
  enumerate the definition again. An earlier version did, and found no
  disagreement in 35 minutes a seed. Each seed now takes about 4 seconds,
  and `scripts/verify.sh` runs both.
- That the definition gives the same correspondences over every writing feed
  as over `Rule.feeds`, one feed of each normal form. `Rule.covers` reads
  `Rule.feeds`, and the search is proved equal to the definition over every
  writing feed only.
- The Hamiltonian reduction (below).

`Rule.covers`, `Rule.shares`, `Rule.assignments` and so `Policy.distributes`
keep `Rule.feeds`, in Lean and in the port (`content-store.ts`). T7,
`Policy.distributes` and #55 are unchanged. The search's versions are
separate (`Rule.searchCovers`, `Rule.searchShares`,
`Policy.searchDistributes`). For the maintainer to decide: whether
`Rule.covers` should read every writing feed (`Rule.writingFeeds`), as
`Policy.Tupled` already does, so that the search can serve it.

**Rejected: a search over every rule.** The first version searched every rule
without an equality or a reused label:
- it compiled the rule into a layout, assigned the feed's filters to
  negative conditions, and tried several cuts per embedding;
- it was proved sound, but its completeness needed a characterization of
  `buildFeeds` over every writing that was not found.

The review found two rules it got wrong, now vectors:
- `membership-positive-siblings`: a positive condition whose two matches
  hold negative conditions. It is now outside the fragment;
- `membership-suffix-connects`: the writing the search planned did not
  connect. The search now says `unknown` there, and the definition decides.
  (Until the re-review of S4 its types let the normal form put `r1` first,
  and the search found the feed: no vector reached the fallback. Its types
  now put `r2` first, and the mutant "fallback dropped", which trusts only
  `found`, is caught by it.)

Restricting the search to the fragment, with the definition everywhere else,
made completeness provable.

**Mutants** (`check-feeds mutants`, written before the vectors). Each changes
the definition the search is checked against, and each is caught by a named
vector:

| mutant | caught by |
|---|---|
| the correspondence need not be one to one | `hamiltonian-two-cycle` |
| roles are ignored | `hamiltonian-converging` |
| only the writing the rule is written in | `hamiltonian-path-extra-edge`, `membership-arrives-other-writing` |
| feeds built with no restore branches | `restore-feed` |

**The Hamiltonian reduction, checked.** `MembershipCases.lean` builds the
rule `hamRule G` and the feed `pathFeed n`:
- the rule has one `V` match per vertex joined to the given `g`, and one `E`
  match per edge with roles `from` and `to`. Its cut `c` is joined to `g` and
  has `!E { x }`;
- the feed is a directed path on `n` vertices, then `c`, then `x`.

`Rule.shares (hamRule G) (pathFeed n) ↔ G has a Hamiltonian path` is not
formalized in Lean. `hamRule G` is in the fragment, so `flatCorresponds_iff`
settles the search's side. The graph side would still need the feeds of
`hamRule G`'s writings, through `buildFeeds`, `withDistinctLabels` and
`Form.equiv`. It is checked instead:
- `check-feeds claims` draws 60 random graphs per seed (18 of seed 1's with
  a Hamiltonian path). On three vertices it compares the definition
  (`writingFeedsOf`) with `Digraph.hasHamPath` (Held–Karp). On four to seven
  it compares the search with `hasHamPath`. No disagreement;
- the vectors `hamiltonian-path-extra-edge`, `hamiltonian-two-cycle`,
  `hamiltonian-converging`, `hamiltonian-six-planted` and
  `hamiltonian-six-none` are checked against the definition or
  `hasHamPath`.

Those checks run the search on the share specification as written, to skip
its normal form. `flatCorresponds_iff` holds for any specification in the
fragment, normal or not, so run that way the search decides membership in
the feeds of the share specification's own writings. That these are the
normal form's, up to renaming, is not proved. The search does need the
normal form for a rule's union: it is what `Rule.writingFeeds` is defined by.

**Timings** (`check-feeds membership-timing`, compiled Lean; the port with
`npx tsx run-membership-vectors.ts DIR` on the same instances, from
`membership-timing dump DIR`; measured after the merge of S2,
jinaga-spec#114, on a 4-core machine with other jobs running). The rule's
normal form, which a loader computes once, by S2's canonical labelling with
no fuel, is timed apart from the search a request runs on it. "planted" is
a random graph with a planted Hamiltonian path, "none" a random graph with
none, and "bipartite" edges both ways between `n/2 + 1` vertices and the
`n/2 − 1` others, which has none but many paths through all but two
vertices. The port's 12-vertex bipartite search was not re-run (1037 s
before S2, on the share specification).

| instance | matches | Lean: normal form | Lean: search | port: normal form | port: search |
|---|---|---|---|---|---|
| eight negatives, 4 feeds | 1 | 17–25 ms | 0–1 ms | 38–74 ms | 4–7 ms |
| 6 planted | 16 | 132 ms | 1 ms | 84 ms | 2 ms |
| 6 none | 15 | 89 ms | 0 ms | 53 ms | 1 ms |
| 6 bipartite | 23 | 479 ms | 2 ms | 322 ms | 9 ms |
| 8 planted | 21 | 221 ms | 2 ms | 141 ms | 9 ms |
| 8 none | 19 | 196 ms | 1 ms | 117 ms | 2 ms |
| 8 bipartite | 39 | 3.4 s | 75 ms | 1.7 s | 336 ms |
| 10 planted | 28 | 567 ms | 3 ms | 316 ms | 14 ms |
| 10 none | 29 | 641 ms | 6 ms | 386 ms | 35 ms |
| 10 bipartite | 59 | 13.7 s | 4.1 s | 7.1 s | 17.9 s |
| 12 planted | 33 | 1.0 s | 16 ms | 637 ms | 62 ms |
| 12 none | 34 | 1.1 s | 4 ms | 561 ms | 42 ms |
| 12 bipartite | 83 | 49.2 s | 264 s | not re-run | not re-run |

Before S2 (the same instances, 2026-12-05), the normal form was searched
within jinaga-spec#104's fuel (`normalizeFuel`), and "refused" is what that
fuel refused, after the time shown; the search then ran on the share
specification as written:

| instance | Lean: normal form | Lean: search | port: normal form | port: search |
|---|---|---|---|---|
| 6 planted | refused by #104's fuel, 13.3 s | 1 ms | refused by #104's fuel, 1.8 s | 2 ms |
| 6 none | 1.6 s | 0 ms | 0.21 s | 1 ms |
| 6 bipartite | refused by #104's fuel, 22.5 s | 2 ms | refused by #104's fuel, 2.4 s | 13 ms |
| 8 planted | refused by #104's fuel, 20.2 s | 3 ms | refused by #104's fuel, 2.1 s | 5 ms |
| 8 none | 8.3 s | 1 ms | 0.83 s | 2 ms |
| 8 bipartite | refused by #104's fuel, 50.0 s | 93 ms | refused by #104's fuel, 4.2 s | 318 ms |
| 10 planted | refused by #104's fuel, 34.5 s | 6 ms | refused by #104's fuel, 3.0 s | 24 ms |
| 10 none | refused by #104's fuel, 34.4 s | 7 ms | refused by #104's fuel, 3.1 s | 31 ms |
| 10 bipartite | refused by #104's fuel, 123 s | 4.4 s | refused by #104's fuel, 8.0 s | 15.7 s |
| 12 planted | refused by #104's fuel, 41.8 s | 13 ms | refused by #104's fuel, 4.2 s | 47 ms |
| 12 none | refused by #104's fuel, 44.3 s | 5 ms | refused by #104's fuel, 4.1 s | 26 ms |
| 12 bipartite | refused by #104's fuel, 374 s | 289 s | refused by #104's fuel, 16.6 s | 1037 s |

- On random graphs the search is fast, with or without a path: the
  embedding fails or succeeds early.
- The bipartite family is the worst case the reduction predicts. It grows by
  a factor of about 40 to 65 for every two vertices: 2 ms, 75 ms, 4.1 s and
  264 s in Lean. The fragment search is no faster here than the general
  search it replaced (3 ms, 78 ms, 4.3 s, 273 s): the embedding dominates.
- With S2 every instance has a normal form, and it costs less than the
  search on the largest bipartite instance, more on the others; it is
  computed once per rule, at load, not per request.

**Who still pays for every feed** (acceptance (c)):
- `Policy.Tupled` and `Policy.Relevant` read every writing feed
  (`Rule.writingFeeds`). In Lean they are `Prop`s, used in theorems (T1 to
  T7). The port computes them in `ContentStore.tupled` and `relevant`, which
  only the content vector runner calls, as an oracle; no request handler
  does. jinaga-server's `/load` does not compute them. Their cost is the
  union: each connected writing's feeds, exponential in the negative
  conditions.
- The request handlers: `Rule.covers`, `Rule.shares`, the fact read and the
  stream's wake-ups (`Policy.feedUserProofs`, #102), through
  `Rule.assignments`. In Lean and in the port they read `Rule.feeds`, which
  T7 needs. The port computes `Rule.feeds` once per rule, from every
  writing feed (cached for `writingFeeds` and `ruleFeeds`), so the union is
  materialized there, once per policy, not per request. What a request needs is every correspondence of the requested
  feed, not every feed of the rule: `Rule.correspondencesOf`, one search per
  map of the feed's givens, at most `k!` for `k` givens of a type. Serving
  the handlers from it waits on the maintainer's decision above.
- The loader's check (`Rule.check`) still enumerates. `Rule.isConnectable`
  lists the connected writings, once per policy, behind `tooManyWritings`
  (`writingBound`), which stays. (Until jinaga-spec#114 the cost check,
  `Rule.fuelLeft`, also normalized every writing feed.)

### A policy is validated when it is loaded (jinaga-spec#101, decided 2026-12-04)

*Since jinaga-spec#165 T15b there is no fourth check: `Rule.isConnectable` was replaced by `notPlaceable`, which T15a's proofs made redundant (`Rule.Cuttable.placed`). `admits_local` and `read_local` now assume every rule cuttable (`Policy.cuttable_of_isValid`), and the content read runs a user query when it is runnable (`Proof.runnable`), not bound.*

jinaga-spec#92 proved T6 on the fact store under hypotheses that nothing
checked: of the rules (for `admits_local` and `read_local`, since
jinaga-spec#104 `Rule.Connectable`), of the proof (`RootedMatches` of its
descendants, for T3 `reads_relevant`, `reads_local` and
`readFacts_local`), of the store's order (stores written `H ++ B`), and of
the session (`load_local`: the pages recorded as served to `u` name no
fact of `B`). Each now has a check or a theorem. A review of the first
version found that the new rootedness in `Proof.bound` made a user query with
no path condition load and silently name nobody (`userNotBound` below), and
that nothing kept a store's ids unique (the store's order, below).

**The rules: checked at load.** `Rule.check` (`Content.lean`) is the
loader's check of a rule; it returns the first refusal, or none:

| refusal | check | decides | negative vector |
|---|---|---|---|
| `notWellFormed` | `isWellFormedDeep` of the share specification | each descendant `WellFormed` (`isWellFormedDeep_iff`) | `content/rule-declares-reserved-label` |
| `notRooted` | `isRootedDeep` | each descendant `RootedMatches` (`isRootedDeep_iff`) | `content/rule-match-without-a-path` (new) |
| `userNotBound` | `Rule.userBound`: the user query takes the share specification's givens and is runnable (`Specification.isRunnable`: well formed, connected and rooted at every depth; since jinaga-spec#165 T15b without asking for joined feeds, since a user query is run, not cut) | `Rule.UserBound` (`Rule.userBound_iff`); every user proof is then runnable (`Rule.userProof_runnable`, until T15b `Rule.userProof_bound`) | `content/rule-user-query-without-a-path` (new), `content/user-query-not-bound` |
| `tooManyWritings` (removed by jinaga-spec#134 phase 2: no rule is refused for its size) | `writingBound > writingLimit` (jinaga-spec#104's limit, 1000) | the bound itself (a `Nat` comparison) | `content/rule-with-too-many-writings` (now `content/rule-with-eight-marks`, which loads) |
| `normalizationTooCostly` (removed by jinaga-spec#114: canonical labelling needs no fuel) | `Rule.normalizesWithin normalizeFuel` (jinaga-spec#104's cost check, 10,000 steps) | the test itself (a `Bool`) | `content/rule-normalization-too-costly` (`lopsided 4`, bound 1; now `content/rule-lopsided-tree`, which loads) |
| `notConnectable` | `Rule.isConnectable` (jinaga-spec#104) | `Rule.Connectable` (`Rule.isConnectable_iff`) | `content/rule-without-connected-order` |

`Rule.check_eq_none` proves it accepts exactly `Rule.Valid`, the
conjunction; `Policy.check` names the first rule refused, by index, and why
(`Policy.check_some`), and accepts exactly a policy whose rules are all
valid (`Policy.check_eq_none`, `Policy.isValid_iff`). The checks run cheapest
first, so the writings, which grow factorially, are enumerated only for a
rule that passes the others, and only under jinaga-spec#104's bound on them
(`tooManyWritings`, until jinaga-spec#134 phase 2 deleted it). That the bound bounded the writings was not proved:
`check-feeds` checks it on every specification it writes as a rule, before
the writings are filtered for well-formedness (the bound counts `cutOrders`'
`1 + c · 2ⁿ⁻¹` and, for conditions, `min(e!, 1 + e · 2ᵉ⁻¹)`, since
`cutOrders` erases duplicates among orders of `e` items). The vector's rule,
one match with eight negative conditions, has bound 2050. Every rule of every content and fact read
vector carries `refusal`, which the port's `checkRule` must give, and the
port's `checkPolicy` must name the first rule refused.

*Where it applies.* At policy load, as the issue proposed: a replicator
loads its policy once and refuses one with a rule `Rule.check` refuses,
naming the rule, so its author sees it (the port's `loadPolicy`). The
alternative, refusing per read, is silent to the rule's author, and the
refusal would have to be repeated on every endpoint. jinaga.js already
refuses a distribution rule with an unrooted match when it loads one
(`validateSpecificationOrThrow` in `distribution-rules.ts`), and one not
connected in written order (jinaga/jinaga.js#480, which #104 replaces with
`Rule.isConnectable`). The handlers are unchanged: they run on any policy, so
the content read still checks each rule descendant's key specification
(`isKeyRunnable`) and each user query (`Proof.bound`) as it runs them, and
every theorem but `admits_local` and `read_local` holds for every policy.
Those two still assume only that every rule is connectable, the hypothesis
their proof reads; a policy the loader accepts gives it
(`Policy.connectable_of_isValid`).

*What is checked that no theorem reads.* Only `Rule.Connectable` is read by a
proof of T6. A user query that is not bound counts for nothing in
`Rule.names`, so a rule with one names nobody: it fails closed, but
silently, and `Rule.userProof_runnable` (until jinaga-spec#165 T15b
`Rule.userProof_bound`) says a loaded rule's never is.
Rootedness is a language rule: jinaga.js's parser refuses a match with no
path condition (`matchStructureError`), and its loader refuses a
distribution rule whose share specification or user query has one
(`validateSpecificationOrThrow`, `distribution-rules.ts`, which checks
rootedness only; jinaga.js asks `assertWellFormed` of authorization rules,
not of distribution rules). jinaga.js is stricter than `isRootedDeep`: a
match's first condition must be a path condition. So the spec loads every
rule jinaga.js loads, as far as rootedness goes, and not the converse: a
rule whose match puts an existential condition first loads here and is
refused there. Well-formedness is the spec's own rule: a rule that breaks it
could not have been written by a client's parser, and since #104 the feeds come from
writings that are well formed and rooted whatever the rule. A rule that is
not well formed may still be connectable: the writings are enumerated from
its normal form, so a rule written with a label before its declaration has
well-formed writings; it is refused all the same, since a client could not
have written it.

*Not validated.* That a user query projects a single fact, which jinaga.js
refuses otherwise at load: `Rule.names` reads only whether it yields `u`.

**The proof: refused at RR-1.** `Proof.bound` now also asks `isRootedDeep`:
every match of every descendant has a path condition. So `reads_relevant`,
`reads_local` and `readFacts_local` drop the hypothesis, reading it from
`Proof.Bound`. Dropping it from the theorems instead was not attempted: the
proof of `flatFeeds_cover` uses it where a feed walks only to predecessors
(`feeds_settled`), and jinaga.js's parser refuses a match with no path
condition (`matchStructureError`), so no client sends such a proof and the
spec agrees with production by refusing it. The content read refuses it too,
since `Replicator.read` and `Replicator.readFacts` share `Proof.bound`.
Vectors: `content/label-before-walk` (well formed and connected, `x`
reached only through an existential condition) is now 400, not 403, and
catches the new mutant "RR-1: skip the check that every match has a path
condition"; `fact-read/match-without-a-path` is new. `content/disconnected-proof`
is rewritten with two givens, `x: Group [x = h]`, so that it is rooted and
still disconnected, and still catches "RR-1: skip the connectedness check".
The port's `bound` asks `isRootedDeep`.

**The store's order: proved.** `Proofs/StoreOrder.lean`: on two stores that
are permutations of each other, an id naming at most one fact
(`Graph.IdsUnique`), `Replicator.read_perm`
(the same answer), `Replicator.readFacts_perm` (up to the order of rows),
`Replicator.feed_perm` (pages as sets of tuples) and `Replicator.load_perm`
(the same facts, permuted). The hypothesis is discharged for every store a
history builds (`Replicator.run_idsUnique`): a save now refuses a batch that
gives one id to two different facts (`isIdsUnique` in `Graph.accepts`,
decided by `isIdsUnique_iff`; the port's `accepts`; vector
`content/batch-ids-not-unique`). Before, `isFresh` checked the batch
against the store but not against itself, so `[⟨1, A⟩, ⟨1, B⟩, ⟨2, C,
p = 1⟩]` was stored, and the same batch with its first two facts swapped
gave other tuples for `(q: C) { x: A [x = q->p: A] } => x` (found in
review). Content addressing gives unique ids only of ids that are hashes;
the model's ids are not. Every endpoint reads the store only through
which facts it holds and the fact an id names (`Graph.Same`), as
`evaluate_perm` already showed for `Specification.evaluate`; the content
read goes through `Proof.confirms` (`Graph.Same.confirms`), the fact read
through `Specification.Reads`, and `/load` through `Graph.ancestorsOf`,
which reads the store's length and `Graph.preds`. So T6's answers on
`H ++ B` are its answers on a store in arrival order.

**The session's duty for `/load`: stated and kept.** `load_local_of_tupled`
derives `load_local` (whose hypothesis is still "the pages recorded as served
to `u` name no fact of `B`") from the duty: every fact recorded as served to
`u` is tupled for `u` on the store now, from which `Hidden` gives the
former. A session keeps it:

* serving a page keeps it on the same store (`serve_tupled`, from T1
  `serve_served`);
* a save can break it: a ban, a removal or a deleted document removes a
  tuple, and the record still names the fact;
* `Session.refresh` (`Serve.lean`) gives it after any change: it keeps a
  recorded fact only while some page the session served the same user,
  asked for again on the current store, names it. `refresh_tupled` proves
  the result holds, with no hypothesis on the record or on which pages it
  asks for again.

Both are safety facts about one step. `refresh_tupled` holds as well of a
refresh that empties the record, which keeps the duty and serves nothing;
nothing proves a refresh keeps every fact still tupled. No theorem is about
a session history that interleaves saves, serves and refreshes: that every
reachable session keeps the duty, if it refreshes after each save, is not
proved. `load_local` itself asks only that the pages recorded as served to
`u` name no fact of `B` (its hypothesis before the duty);
`load_local_of_tupled` derives it from the duty.

This is a conformance requirement on implementations (port README): a
replicator that answers `/load` from a record of what it served must drop a
fact from the record once it is no longer tupled for the user, or must not
answer `/load` for it. jinaga-server's `/load` answers from a record of what
it distributed (`distributedFacts.includesAll`, `authorization-keystore.ts`),
but that record does not keep the duty (read from its source, not run): it
drops a batch by age, five minutes after it was recorded
(`DistributedFactCache.removeOldBatches`, `distributed-fact-cache.ts`), not
when its facts stop being tupled. So for up to five minutes after a ban or a
removal, `/load` still returns facts no longer tupled for the user, and after
five minutes it refuses facts that still are; its answer depends on the time
since each page, not on what `u` may see now, and T6's `load_local` does not
describe it. A fact kept in the record was shown to the user once, so the
first leaks nothing new; it is a divergence from T6, not a disclosure.
Recorded in `docs/status.md`'s open work, with an issue drafted, not filed.

**Randomized checks.** `check-content`'s policies all load: the generator
keeps only rules `Rule.check` accepts, and the fixture drops the rule that
named its note `__f` (`documentNotes pinLabel`), so `connectablePart` is
gone and `admits_local` is asserted on every history. The mutant "admits_iff:
run a rule's key specification without checking it is well formed" differs
from the handler only on a policy the loader refuses
(`refusedPolicyMutants`), so `check-content` does not try it; the vector
`rule-declares-reserved-label` catches it, and `check-content` asserts that
every descendant of every rule of a loaded policy passes `isKeyRunnable`.
The mutant "RR-1: skip the check that every match has a path condition" is
caught by the fixture's read of `labelBeforeWalk` (488 of 1000 histories,
seed 1). On one history in four, `factLocalViolations` checks
`readFacts_local`, `feed_local` for each of the proof's feeds (covered or
not, so `page_local` for feeds that are not a rule's own) and `load_local`
with the record of the pages served on the first store, on the pairs of
stores `secondStores` builds: 21093 fact reads checked, none broken (seed
1). The run takes about 12 minutes, up from about 11.5.

### Revocation and the proof cache: SEC-7 and NF-2

NF-2 lets the replicator cache proof results per user, specification and
givens, and asks that any saved fact that could change a result invalidate the
entry. SEC-7 asks that once a proof stops yielding the fact, or the user loses
distribution rights, no later read with that proof returns the object.

**SEC-7 as written is false of Jinaga.** A revocation is a negative
existential condition (a `Removal` of a membership), and a later fact can undo
it (a `Restore` of the removal), so a user can lose rights and then regain
them, and a proof can stop yielding a fact and then yield it again. The vector
`membership-restored` is that history: SEC-7 as written forbids its last
answer, which SEC-1 requires. What must hold is SEC-1 at the moment of every
read, including one answered from the cache.

`ContentCache.lean` models the cache: a list of entries `(user, proof, key,
admitted)`. A read with no token, or with a proof that is not bound, is
answered as `Replicator.read` answers it; otherwise the decision comes from
the cache, or is computed as `read` computes it (`Proof.confirms`) and cached.
Saving a fresh batch `B` onto `g` drops an entry when `B` may change the
reader's proof's inclusion of the key, or the yields of the user by some
user query that may cover one of its feeds (`Policy.invalidates`,
`Policy.userProofs`). "May change `q.yields · k`" is `Proof.mayChange`: some
descendant `d` of `q.spec` has a row of `candidates d (d.bindGivens q.givens) g
B` (`Reorder.lean`) containing `k`. Reads change the state, so a history
(`Request`) holds reads as well as events.

| theorem | statement |
|---|---|
| `isFresh_iff` | `isFresh` decides `Fresh`, the hypothesis of `candidates_complete` |
| `Replicator.save_fresh` | a save stores nothing, or the facts of the batch the store does not hold, which are fresh on a closed store (as amended by T15a) |
| `yieldsWhere_stable` | for a bound proof and a fresh batch that `mayChange` does not flag, `yieldsWhere` is unchanged, whichever labels it selects |
| `admits_stable` | for an entry with a bound proof that the save does not invalidate, `Policy.admits` is unchanged |
| `cache_valid` | after any history, every cache entry's proof is bound and its decision is `Policy.admits` on the current store |
| `cached_read` | after any history, the cached replicator answers every read exactly as `Replicator.read` does on the state the same saves and uploads produce |
| `cached_read_authorized` | SEC-7, pointwise: a read answered with an object, from the cache or not, is authorized on the store at that moment as `read_authorized` says (`Policy.ReadAuthorized`) |

`yieldsWhere_stable` is `candidates_complete` read for one fact: whether a proof
yields `k` depends only on which rows naming `k` it reads, and every row a
fresh batch adds or removes is a candidate, so if no candidate names `k`,
neither does any change. No theorem has a hypothesis on the history: `save`
checks freshness. `candidates` is used rather than the exact `changes`
(`Exact.lean`), which would invalidate less but needs `ProjectsUnknowns`.

`check-content` runs `cached_read` as written on its random histories:
memberships of random users in the facts of the first given's type (or of a
predecessor of it, so that a given can arrive after the rule's group), half of
them removed and half the removals restored, saved with the graph in batches
of one to four, one batch in ten repeating a stored fact and one in ten
preceded by a later fact saved alone before a predecessor it names, with a few
proofs read again and again through the history. Each cache mutant
invalidates too little, in one way, and must be caught by `cached_read` and
by a named vector. Every count in this section is from one run of
`check-content` on 2026-12-03 (jinaga-spec#82's restated rule), of 1000
histories, on seeds 1 and 2 (`verify.sh` runs both). The fixture ends half
the histories and catches every cache mutant, so most of each count is the
fixture's:

| cache mutant | caught on (seed 1, seed 2) | named vector | what `cached_read` rules out |
|---|---|---|---|
| invalidate only on a fact of the content fact's type | 499, 474 | `membership-revoked` | a cache keyed to the content's own facts misses a `Removal`, which the rule reads |
| ignore a given arriving in the batch | 495, 471 (see below) | `given-arrives` | a given was not stored, so nothing was read; when it arrives every result is new, and no inverse need find it |
| read each fact of a batch alone | 495, 470 (see below) | `batch-arrives-together` | facts that change a result only together (a group, its document and a membership): each fact's inverses must read the whole batch (jinaga/jinaga-spec#11) |
| never invalidate on a revocation (gained-direction inverses only) | 497, 473 | `membership-revoked` | the SEC-7 scenario: a removal under a negative existential condition is a loss, which only the other direction's inverses find |
| keep the entries the rules refused | 508, 489 | `membership-restored` | a restore turns a refusal into an admission, so refusals must be dropped too |
| invalidate on the reader's proof only, never the rules | 499, 474 | `membership-revoked` | a reader who loses distribution rights, with the proof still yielding the fact |

The arrival and batch mutants were rare on random histories (1 or 2 of 2000
on each seed): a given usually arrives before anything that could admit a
reader, and a result that needs two facts of one batch needs a reader already
admitted. Since jinaga-spec#75, half the histories end with a case for both.
Since jinaga-spec#82, an unused given is not part of any feed and no longer
delays a read, so the case is a proof from the history whose first given is a
copy of the original (a new fact of its type, with its predecessors), read
by a reader who is a member of the copy's group only once it arrives: refused
and cached; then the copy and the membership saved in one batch, and the
read again. Since jinaga-spec#82, half the histories also end with the
fixture (`CheckContent.lean`),
which revokes a membership between two reads and has a given arrive alone,
in a batch that adds no result and no membership, so that only the arrival
rule finds it. The counts in the table are from the 2026-12-03 run, of
1000 histories; the named vectors catch each one directly.

An earlier draft listed a seventh cache mutant, "store a batch without
checking it is fresh", as a test of `candidates_complete`'s hypothesis. It
was not one: it was caught because the stored facts diverged from the
uncached replicator's, and an uncached replicator that skips `isFresh`
diverges on the same vector. It is now a handler mutant, caught by the
statement it breaks, `Replicator.save_fresh`.

The handlers' mutants, from the same run:

| mutant | caught on (seed 1, seed 2) | by |
|---|---|---|
| no inclusion check | 945, 946 | SEC-1, SEC-5, `confirmsIncludes_eq_includes` |
| ask the rules about the first feed only | 497, 471 | SEC-1, SEC-5 |
| distribute a proof with no feeds | 496, 472 | SEC-1, SEC-5 |
| skip the user query | 502, 481 | SEC-1, SEC-5 |
| cover a feed by a rule feed that contains it (`skeletonContains`) | 495, 470 | SEC-1, SEC-5 |
| ignore not-exists conditions in the skeleton comparison | 495, 470 | SEC-1, SEC-5 |
| ask one rule to cover every feed | 501, 474 | `read_admitted` |
| the check reads the top-level specification only | 499, 474 | `confirmsIncludes_eq_includes`, `read_admitted` |
| include the key at any projected label, a given included | 530, 502 | SEC-1, SEC-5, `confirmsIncludes_eq_includes` |
| decide whether a label is an input by its name | 499, 475 | SEC-1, SEC-5, `confirmsIncludes_eq_includes` |
| the check drops the pinned match's own conditions | 260, 277 | SEC-1, SEC-5, `confirmsIncludes_eq_includes` |
| the check skips the givens being held | 496, 472 | SEC-1, SEC-5, `confirmsIncludes_eq_includes` |
| RR-1 checks only the top-level specification | 899, 910 | RR-1 |
| RR-1 skips the connectedness check | 97, 97 | RR-1 |
| no distribution check | 506, 485 | SEC-1, SEC-5 |
| store bytes without hashing them | 339, 318 | SEC-2, SEC-3 |
| authorize the fact's presence, not the writer (RW-4) | 677, 655 | SEC-3, SEC-5 |
| map a key to stored bytes of the same hash (ST-3) | 20, 16 | SEC-3 |
| look an object up by its content hash (ST-1) | 496, 472 | SEC-4, `read_admitted` |
| answer 404 before checking the proof (RR-5) | 756, 751 | SEC-5 |
| answer a repeat upload before checking the writer (RW-8) | 532, 523 | SEC-5, `write_tooLarge` |
| check the hash before the constraints | 76, 83 | `write_tooLarge` |
| store a batch without checking it is fresh | 305, 282 | `Replicator.save_fresh` |
| store a batch that names a predecessor not stored | 428, 402 | `Replicator.run_closed` |
| try every type-matching assignment of the givens (jinaga/jinaga.js#477) | 493, 480 | SEC-1, SEC-5 |
| drop a zero-role path condition on a known unknown (jinaga/jinaga.js#478) | 493, 480 | SEC-1, SEC-5 |
| let a rule given named twice take two facts (jinaga/jinaga.js#477) | 493, 480 | SEC-1, SEC-5 |

The last two rows are from the run of 2026-12-03 that added them, with the
fixture's two repros; the fixture's new reads move the other rows by a few
histories (e.g. skip the user query: 492 on seed 2).

Seed 1 saves 328 batches that are not fresh and 705 that are not closed
(seed 2: 311 and 676): a batch the replicator refuses drops its new facts,
so later batches that name them are not closed either.

The TypeScript port `ports/typescript/content-cache.ts` caches and
invalidates in the same way, with `candidateInverses` from
`inverse-candidates.ts`, and passes every content vector, as does the
uncached `content-store.ts`.

### The reactive hold: RR-6 and SEC-6 (jinaga-spec#65)

RR-6 asks that a read whose result is Reactive, because the facts that would
grant access may still be arriving, be held for up to a timeout and
re-evaluated as facts are saved, then answered with the object, 403, or 409
Retry-After if still undecided, and never 403 while Reactive. SEC-6 asks that
if the granting facts are saved within the timeout, a read that began while
Reactive returns the object.

**Reactive is derived** from the distribution rules, as jinaga-server derives
it, not taken as a parameter. `Policy.reactive u p g` is `!distributes`, the
proof has a feed, and every feed has the skeleton of some rule's feed: not
admitted on the current store, read through the user queries'
`Proof.confirms`, and every feed matched by some rule's skeleton, which reads
no graph (`Rule.shares`, jinaga-spec#82; before it, the rules were asked of the whole proof, and
a proof with no feeds could be Reactive). The three points this
leaves open are decided in `docs/status.md`: every clause rather than any
(`denied_final`), only the `distributes` half holds a read, and composition is
not modelled.

`ContentHold.lean` models the endpoint. A `hold` request is a read that asks to
wait up to `ticks` ticks; a `tick` request is time passing. A hold that is not
Reactive, or has no token or an unbound proof, is answered at once as `read`
answers it. A Reactive one is held. An accepted save wakes the held reads
whose entry `Policy.invalidates` names (`Policy.wakes`), and answers each that
is no longer Reactive (`Policy.holds`) as `read` answers it on the new store,
the object looked up then. A hold for `n` ticks still Reactive at its `n`-th
tick is answered 409 (`undecided`) then; one for 0 ticks is answered 409 at
once. Each answer names the request it answers, so the sequence of
answers, and the request at which each is given, is the endpoint's output
(`Holding.answersFrom`).

| theorem | statement |
|---|---|
| `denied_final` | a read no rule names the reader for and that is not Reactive is admitted to that reader on no store, so its refusal is final; to a user, it is admitted to no reader (`denied_final_user`) |
| `held_authorized` | SEC-1 at the moment of the answer: an answer with an object, held or at once, is to a user the rules admit on the store then, and the object is the one stored then |
| `held_not_forbidden` | no answer is 403 while the read is Reactive on the store then |
| `held_live` | SEC-6: after any history, a held read that an accepted save admits is answered in that step with the object stored then, or 404 `not_uploaded`, and is held no longer, so never 403 or 409 |
| `held_expires` | the tick a held read's deadline names answers it 409 and drops it, and a hold for 0 ticks is never held |
| `held_noninterference` | SEC-5: from any state, which reads are answered, at which request, and every answer but the object (or its absence) that only an admitted reader gets, do not depend on which objects are stored |
| `wake_on_invalidates` | after any history, waking only the held reads `Policy.invalidates` names is waking every held read on every save |
| `Holding.run_valid` | after any history, every held read is Reactive on the current store |

`held_live` and `wake_on_invalidates` rest on `Holding.run_valid`: a held read
is Reactive, so not admitted, and a save that `invalidates` does not name
changes neither whether the rules admit it (`admits_stable`) nor whether it is
Reactive (`holds_stable`, from `distributes_stable`, which `admits_stable` now
uses too). So a save that admits a held read must wake it, and a save that
does not wake a held read leaves it held. This is what lets a replicator reuse
the cache's inverse index for the hold. `held_noninterference` holds because
`Policy.holds` reads only the fact store and `invalidates` only the store and
the batch, so two states that differ only in their objects hold, wake and
time out the same reads; the answers differ only where `read` itself does, for
an admitted reader (`read_outcome`). For a reader the rules never admit, every
answer, and the moment of each, is the same whatever is stored.

The mutants each break one rule of the hold (`holdMutants`,
`ContentMutants.lean`). `check-content` runs each history a second time with
half its reads made holds of zero to five ticks and a tick after one request
in four, from its own generator, so the counts above are unchanged. Seed 1
makes 11378 holds, of which 2303 are held (seed 2: 11044, 2194); the counts
are from the run of 2026-12-03 (jinaga-spec#82's restated rule), of 1000
histories.

| hold mutant | caught on (seed 1, seed 2) | by | named vector |
|---|---|---|---|
| answer 403 while Reactive | 735, 700 | `held_not_forbidden` | `hold-membership-arrives`, `hold-revoked` |
| decide the hold by reading objects (hold only if an object is stored) | 735, 700 | `held_noninterference`, `held_not_forbidden` | `hold-object-uploaded` |
| wake only on saves of the content fact's type | 294, 286 | `held_live`, `wake_on_invalidates` | `hold-membership-arrives` |
| look up the object when the hold starts | 10, 13 (see below) | `held_live` | `hold-object-uploaded` |
| never time out | 571, 550 | `held_expires` | `hold-times-out` |

The mutant that looks the object up at the start was rare on random histories
(2 or 3 of 2000): it needs a reader held before an upload and admitted after
it. Since jinaga-spec#75, half the histories end with that case: a read held
by a reader who is not yet a member, of a key the proof yields, an upload of
the key while it is held, and the membership that admits the reader. Under
the restated #82 rule fewer of those cases admit the reader (a feed's rule is
drawn for three feeds in four), so the count fell from 40 to 10 and 13 of
1000, still a chance of about e^-10 that another 1000 miss it; the named
vector catches it directly. No security theorem catches it: it answers 404
where an object is stored, which serves nothing it should not, and only
`held_live` asks for the object stored when the read is answered.

The TypeScript port `ports/typescript/content-cache.ts` holds in the same
way, with `reactive` beside `distributes` in `content-store.ts`, and passes
every content vector, including the five `hold-*` ones; the uncached
`content-store.ts` does not hold, and skips them.

Not covered: purging (ST-4), chunked uploads, notifications and the batch
status endpoint (RR-10, RR-11), and the client (SEC-8). A cache with a bound on
its size, or entries that expire, only drops more, so `cached_read` covers it.
Whether 10 seconds suits mobile clients is out of scope: the deadline is a
parameter of each hold.

### A fact read returns only outputs and their ancestors (jinaga-spec#83)

`POST /read` returns every result of a posted specification, not one content
fact. jinaga-server#321 describes how production answers it: it runs
`canDistributeToAll` on the specification's feeds and, on success, every
projected result. That has the two holes #82 closed for content. A
specification with no feeds is vacuously admitted, and a projected given or
alias of a given (`x = d`) is returned to anyone the rules admit for the
other feeds.

**The rule** (restated by the maintainer on 2026-12-03; `docs/status.md`).
`Replicator.readFacts` (`FactRead.lean`) admits a bound proof for an
reader (a user or anonymous) iff `Policy.distributes` (consistency, exactly as for
content) and `Specification.projectsOutputs`: every label the projection
names at every depth, as a fact, a field or a hash, has a skeleton fact that
is not an input, or a projected non-input `m` of the same descendant reaches
it by its own path condition `m->roles = l`. Theorems
(`Proofs/FactRead.lean`):

- `readFacts_authorized`: results go only to a reader (a user or anonymous) with a
  `Policy.Consistent` proof, and every fact any result names, at any depth,
  is `Proof.Includes`d or a `Graph.Ancestor` of an included fact
  (`Policy.FactReadAuthorized`). `Policy.Consistent` is now the shared first
  half of `Policy.ReadAuthorized`, the content read's SEC-1, and
  `Proof.Includes` its second.
- `readFacts_feedless`: no feeds, no read.
- `readFacts_final`: a proof with no feeds, a feed no rule shares
  (`Policy.shares`, now also the static half of `Policy.reactive`), or a
  projection `projectsOutputs` refuses, is refused on every store.
- `readFacts_bound`: otherwise the answer is `distributes` and
  `projectsOutputs`, then the results. So a refusal depends on the store only
  through the user queries; nothing more is claimed.

The step from the specification to the store is `projectsOutputs_sound`. On
a well-formed descendant every path condition holds at a solution
(`evalMatches_path`, from scoping, well-naming and `evalMatches_frame`), and a
walk reaches only its start or its ancestors (`Graph.walk_ancestor`).

**Rejected: a dynamic check.** Returning only the rows whose input-labelled
facts are ancestors of an output on the store, or refusing when one is not,
admits more (transitive ancestors, ancestors reached through an unprojected
label, from another descendant). But it reads the store: a refusal, or a
dropped row, would then reveal whether a result exists. The structural check
refuses those specifications on every store. It is sufficient, not
necessary, and the docs say so.

**Fields and hashes.** The requirement covers them, so `Component` gained
`field` and `hash` (`Syntax.lean`). A result row holds, for each, the fact it
is read from (`Component.labels`), as jinaga.js's inverses and intersection
treat them. The `syntax-change-audit` skill was run over every consumer:
`Projection.labels` (and through it the inverse, exact and store
algorithms; feeds read only `Projection.children`), `Projection.children`,
`Component.allLabels` (the split's tail givens), `isWellFormed`'s projected
test, `renameComponent`, `Json`, `Describe`, and
`Component.beq`/`eq_of_beq`. Each treats a field or a hash as a fact at its
label, as jinaga.js's inverse candidates, intersection and label renaming
do; three new vectors pin it
(`split/projected-hash-reaches-the-tail`,
`well-formed/field-and-hash-name-an-undefined-label`,
`distinct-labels/field-and-hash-renamed`), and jinaga.js agrees on all three.
`time` and the singular field/hash projections are still not modelled.

*Rows are fact identities.* A model row holds, for a field, the fact it is
read from; jinaga.js's `specification-runner.ts` returns the field's value.
Two facts with the same title give two model rows and one jinaga.js row. So
"a row determines its solution" (`projectsUnknowns`, `Exact.lean`) and
"results compared as sets" (`Semantics.lean`) are statements about rows of
identities: `exact_correct` holds of them as proved, but a remove inverse
that counts a field as projecting its unknown can report a value removed
that another fact still yields, e.g. `(g: Group) { d: Document
[d->group = g, !E { x: Del [x->doc = d] }] } => { t = d.title }` with two
documents titled the same and one deleted. No inverse or exact vector
projects a field, and `CheckGen` generates only facts. A port that keys rows
by value must count only fact and hash components (a hash is injective)
toward `projectsUnknowns`.

**Mutants** (`ContentMutants.lean`, `factMutants`), each caught by a named
vector and by `check-content`'s fact reads (histories of 1000 caught on, seeds 1 and 2):

| mutant | statement | vector | caught |
|---|---|---|---|
| admit a proof with no feeds | `readFacts_feedless`, `readFacts_final` | `predecessor-without-feeds` | 498, 476 |
| admit a projected input when any projected label is not one | `readFacts_authorized` | `alias-of-a-given` | 520, 489 |
| decide whether a label is an input by its name | `readFacts_authorized` | `alias-of-a-given` | 509, 479 |
| cover a feed by a rule feed that contains it (`skeletonContains`) | `readFacts_authorized`, `readFacts_final` | `sub-feed-not-covered` | 495, 470 |
| return every projected fact | `readFacts_authorized` | `alias-of-a-given` | 597, 556 |
| ask one rule to cover every feed | `readFacts_bound` | `feeds-covered-by-different-rules` | 518, 502 |
| skip the user query | `readFacts_authorized` | `documents-of-a-group` | 663, 651 |
| admit when some feed is covered (jinaga-spec#93; counted 2026-12-04) | `readFacts_authorized`, `readFacts_bound`, `readFacts_final` | `comments-beside-a-shared-feed` | 514, 516 |
| ignore fields and hashes | `readFacts_authorized` | `alias-as-a-field-and-a-hash` | 511, 485 |
| check the top-level specification only | `readFacts_authorized` | `alias-in-a-child` | 495, 470 |
| try every type-matching assignment of the givens (jinaga/jinaga.js#477) | `readFacts_authorized`, `readFacts_bound` | `swapped-givens` | 521, 515 |
| drop a zero-role path condition on a known unknown (jinaga/jinaga.js#478) | `readFacts_authorized`, `readFacts_bound`, `readFacts_final` | `dropped-identity` | 493, 480 |
| let a rule given named twice take two facts (jinaga/jinaga.js#477) | `readFacts_authorized`, `readFacts_bound` | `given-named-twice` | 493, 480 |

The port (`ports/typescript/fact-read.ts`) passes all 16 vectors, and its
runner catches eight of the mutants (the last two added 2026-12-03, from
`jinaga-skeleton.ts`).

**Where jinaga.js and jinaga-server diverge.** Confirmed with the
conformance probe's `read` check, which runs jinaga.js 6.18.0's
`DistributionEngine.canDistributeToAll` on `buildFeeds` over a `MemoryStore`
and then reads every result, as jinaga-server#321 describes its handler.
jinaga-server's code was not reachable from this session, so the probe
models it from that description. Ten reads differ:

- *Vacuous success.* `the-document`, `alias-without-feeds` and
  `predecessor-without-feeds` have no feeds; jinaga.js admits them, for Alice
  and for Eve, and returns the document or its group. The spec refuses them
  (`readFacts_feedless`).
- *A projected input that no output reaches.* `alias-of-a-given`,
  `alias-as-a-field-and-a-hash` (the alias projected only as `x.title` and
  `#x`) and `alias-in-a-child` return the aliased document to Alice once the
  member feed is admitted. The spec refuses them (`readFacts_authorized`).
- *Sub-feed admission.* `sub-feed-not-covered` is admitted through
  `skeletonContains`; out of scope, as for content (#82).

None is filed; the `file-divergence` skill drafts them on request.

### Anonymous readers (jinaga-spec#118, decided 2026-12-05)

Production serves public data to a caller with no token, under rules with no
user query, and the spec answered every read with no user 401. Every read
endpoint now takes an optional reader (`Option User`): `Replicator.read`,
`Replicator.readFacts`, `Replicator.feed`, `Replicator.load`, `Cached.read`,
`Holding`'s held reads and the streams' subscriptions. A rule names an
anonymous reader only if it has no user query (`Rule.names`, and
`Rule.names_none : R.names g none a = R.user.isNone`). Writes still need a
user.

**The refusal codes.** A read the rules refuse is answered 403 to a named user
and **401 with `WWW-Authenticate: Bearer`** to an anonymous one
(`Response.refused`, `ReadResponse.refused`, `FeedResponse.refused`), on the
content read, `/read` and the feed endpoint, unless the refusal reads no store
and no reader. Those refusals are of the request's shape, and a token would
not lift them, so they are **403 to every reader, with no challenge**: on the
content read, a proof no rule's share specification matches (`Policy.matches`);
on `/read`, a proof with no feeds or with a feed no rule has
(`Policy.shares`), or a projection `projectsOutputs` refuses; on the feed
endpoint, a feed no rule has (`Rule.shares`). Each handler asks, in order:
bound (400), the shape (403), the rules for the reader (401 or 403). A first
draft of #118 answered the `projectsOutputs` refusal 401 to an anonymous
reader; the maintainer's review rejected it, since no token makes a
projection pass (`fact-read/anonymous-projects-a-given`). This is GraphQL over HTTP's
practice: a request with no credentials that is refused is refused for want
of a token, though the same endpoint serves anonymous requests that a public
rule admits. A first version answered 403 to both, on the reasoning that the
endpoint is open to anonymous callers; the maintainer revised it the same day
in favour of the 401, so that a client knows a token may help. Each endpoint
has two theorems that say exactly when each code is sent, with no hypothesis:
`read_unauthenticated` / `read_forbidden`, `readFacts_unauthenticated` /
`readFacts_forbidden`, `feed_unauthenticated` / `feed_forbidden` (for
example, `r.read P u key p = .unauthenticated ↔ u = none ∧ p.bound = true ∧
P.matches p = true ∧ P.matchesNamed p = true ∧ P.admits r.store u key p =
false`, and `r.readFacts P u p = .forbidden ↔ p.bound = true ∧ ((P.shares p
&& p.spec.projectsOutputs) = false ∨ u.isSome = true ∧ P.distributes u p
r.store = false)`). `readFacts_final` and `readFacts_feedless` now conclude
403 for every reader. A 400 for a proof that is not bound comes first for
every reader (`read_badRequest`, unchanged at an optional reader), and the
vectors pin it (`content/anonymous-unbound-proof`,
`fact-read/anonymous-unbound-proof`).

**An anonymous content read is 401 only when a token could help**
(maintainer decision, second review of #118). A first draft answered 401 to
every anonymous content read some rule matches but none admits, and this
document claimed that telling apart the reads a token could lift would make
the code read the store. It does not: whether a token could help is a
question of the proof's shape. `Policy.matchesNamed P p` asks whether some
rule *with a user query* matches the proof, and `admits_token_useless`
proves that when none does, `P.admits g (some u) key p = P.admits g none key
p` for every store, user and key: the rules a token would bring in are
exactly the ones that match nothing. So the content read now goes bound
(400), `Policy.matches` (403), then, if the rules do not admit the reader,
401 to an anonymous reader when `Policy.matchesNamed` holds and 403
otherwise (`Response.refused`, the same in `ContentCache`'s cached read and
the port). The test reads no store; refining it further, to ask whether a
rule with a user query could ever return *this* key, would. `read_erase`
still holds, by `matchesNamed_erase`. The vector
`content/anonymous-public-rule-not-returned` (only a `user := null` rule
matches and the key is not in the group: 403 to the anonymous reader) and
the mutant "refuse every anonymous read the rules do not admit 401" pin it.
On `/read` and the feed endpoint no such test is needed: a request reaches
the rules only past the shape check (`Policy.shares`, `Rule.shares`), so
every feed has a rule, and a rule with no user query names an anonymous
reader whenever it names anyone (`Rule.names_none`); an anonymous 401 there
already implies a rule with a user query has the feed.
The challenge is a fixed property of 401: the `Response` enum has no headers,
so the vectors write `"wwwAuthenticate": "Bearer"` on every 401 (writes
included) and the port returns it; there is no general header model.

**`/load` refuses nothing**, so it has no 401: it returns the facts a page
served to the same reader named, or their ancestors. Its record is keyed by
the optional reader (`Served := List (Option User × FactId)`), so a page
served anonymously is never loadable by a user, and a user's never by an
anonymous reader (`load-anonymous-record`, `load-named-record`). Since a rule
that names an anonymous reader names every user, every fact tupled for an
anonymous reader is tupled for every user, so sharing anonymous records with
users, as jinaga-server's `DistributedFactCache` does
(`distributed-fact-cache.ts:27`), leaks nothing T1 forbids; the spec keeps the
records apart anyway, as the maintainer asked, and the vectors pin it.

**The hold.** An anonymous reader is never Reactive (`Policy.reactive` asks
`u.isSome`): whether a rule names it reads no store (`Rule.names_none`), so no
save changes which rules name it, and a hold would wait for nothing a save can
give it. A read the rules do not admit it to now is answered at once (401, or
403 if no rule matches the proof), never held or 409; a later save may still
admit it, when a rule with no user query comes to return the key.
`denied_final` is stated for the same reader: a read no rule names `u` for and
that is not Reactive is admitted to `u` on no store. For a user it holds of
every reader (`denied_final_user`): such a read matches no rule. An earlier
draft quantified over every reader for an anonymous one too, which is false:
a rule with a user query may match the proof and admit it to a user.

**T1–T7 at an optional reader.** Every theorem was generalized rather than
copied: the statements quantify over `u : Option User`. T1 for an anonymous
reader is `feed_relevant` at `none`, with `Policy.tupled_none` saying what it
means: tupled by a rule with no user query. T6 (`admits_local`,
`readFacts_local`, `feed_local`, `load_local`) needs no new hypothesis: its
naming hypothesis is discharged at `none` by `Rule.names_none`, which reads
no store. The store-order theorems (`read_perm`, `readFacts_perm`,
`feed_perm`, `load_perm`), `feed_erase`/`read_erase`, the wake theorems and
`cached_read` hold at an optional reader, their proofs shortened (the `none`
cases they split off are gone).

**Mutants**, each caught by a named vector (`lake exe vectors`):

| mutant | vector |
|---|---|
| content: a rule with a user query names an anonymous reader | `content/anonymous-not-shared` |
| content: read an anonymous reader as Alice | `content/anonymous-not-shared` |
| content: refuse every anonymous read 401 (before #118) | `content/shared-with-everyone` |
| content: refuse an anonymous read 403 | `content/anonymous-not-shared` |
| content: refuse a user 401 | `content/anonymous-not-shared` |
| content: refuse an anonymous read no rule matches 401 | `content/anonymous-no-rule-matches` |
| content: refuse an anonymous read the rules do not admit 401 before checking the proof | `content/anonymous-unbound-proof` |
| content: refuse every anonymous read the rules do not admit 401 | `content/anonymous-public-rule-not-returned` |
| hold: hold an anonymous read only a rule with a user query matches | `content/anonymous-not-shared` |
| fact read: a rule with a user query names an anonymous reader | `fact-read/anonymous-not-shared` |
| fact read: read an anonymous reader as Alice | `fact-read/anonymous-not-shared` |
| fact read: refuse every anonymous read 401 | `fact-read/anonymous-reads-public` |
| fact read and feeds: refuse an anonymous reader 403 | `fact-read/anonymous-not-shared` |
| fact read and feeds: refuse a user 401 | `fact-read/anonymous-not-shared` |
| fact read: refuse an anonymous reader 401 a proof `projectsOutputs` or `Policy.shares` refuses | `fact-read/anonymous-projects-a-given` |
| fact read: refuse an anonymous reader 401 a proof `Policy.shares` refuses | `fact-read/comments-beside-a-shared-feed` |
| fact read: refuse an anonymous reader the rules do not let read 401 before checking the proof | `fact-read/anonymous-unbound-proof` |
| `/load`: every user loads a page served anonymously | `fact-read/load-anonymous-record` |
| `/load`: an anonymous reader loads every page | `fact-read/load-named-record` |
| streams: a rule with a user query names an anonymous reader | `feed-stream/anonymous-subscriber` |
| streams: refuse an anonymous subscriber 403 | `feed-stream/anonymous-subscriber` |
| streams: refuse a user 401 | `feed-stream/membership-arrives` |
| streams: refuse an anonymous subscriber 401 a feed no rule has | `feed-stream/anonymous-feed-no-rule-has` |

The port's fact-read and stream runners carry the same mutants. In
`check-content`'s randomized histories (seed 1, 120 histories), every one of
them is caught by the statement its label names: the refusal-code mutants
by `read_unauthenticated`, `read_forbidden`, `readFacts_unauthenticated`,
`readFacts_forbidden`, `readFacts_final` and `RR-1` (on 9 to 102
histories; the content mutant that answers 401 to every anonymous read the
rules refuse on 9, the fact-read mutant that skips `Policy.shares` on 17);
the `/load` mutants by `load_served`, which `check-content` now checks
against the record of the pages each reader of a history is served, through
the closure of the reader's served facts (on 1 and 68); the hold mutant by
`Holding.run_valid`, every held read Reactive (on 7); and the stream mutant
by `stream_served`, now that every eighth random subscription is anonymous
(on 35), chosen by count so that it draws nothing from the generator. Before this, those labels named statements `check-content` did not
check, and its named-mutant test failed. The run takes 250 s, against 199 s
before #118; a first version, which subscribed every stream for an anonymous
reader too and checked `load_served` fact by fact, took 1012 s and caught
the older stream mutants less often (wake only on the feed's own inverses
on 7, on a user query's gained results on 3, serve a woken page without the
distribution check on 45; on 18, 10 and 50 before #118 and now).

**Where jinaga-server diverges** (read from source at `5d76ad7`; the `/read`
row confirmed with the conformance probe's `read` check, which runs jinaga.js's
`canDistributeToAll` with `userReference = null`, not the router):

- `/read`, `POST /feeds` and `/load` throw `Forbidden` whatever the user, so an
  anonymous request no rule admits is 403 (`anonymous-not-shared`:
  "jinaga-server answers 403, the spec 401"); a denied feed poll is an empty
  200 for both kinds of reader (D7). An anonymous request a public rule admits
  is served by both (`anonymous-reads-public` agrees). A projection
  `projectsOutputs` refuses is served 200 to both kinds of reader
  (`anonymous-projects-a-given`, the probe's `read`), the known divergence of
  D4 (jinaga/jinaga-server#321), where the spec answers 403 to both. On
  `anonymous-unbound-proof` the probe, which runs the distribution check and
  not the router's parsing of the givens, gives 403 to the anonymous reader
  and 200 to Alice where the spec answers 400 to both; whether the router
  refuses two givens for one first is not confirmed.
- The content read (`ContentService.read`) answers 401 to every reader with no
  user, before RR-1, as the spec did before #118.
- No 401 carries `WWW-Authenticate`.
- `DistributedFactCache` lets any user load a batch recorded for no user
  (above: not a leak, but not the spec's record).

An issue draft for the first three is held for the maintainer; not filed.

**Not modelled.** A token presented but invalid or expired: that is the
authentication layer's, before any endpoint here reads the reader.

### The randomized checks of proved statements removed (jinaga-spec#106, 2026-12-06)

A random sample of the same Lean definitions adds no evidence to a statement
once its proof compiles, and the audit that ran those samples had grown to
74–191 minutes in CI (jinaga-spec#106). Each statement every randomized check
evaluated was classified: (a) a statement a theorem proves, (b) a claim no
theorem proves, or (c) a mutant search, whose mutants must each be caught by a
named vector that `scripts/verify.sh` runs. Every driver whose statements were
all (a) and whose mutants all had a vector is deleted: `check-content`
(`CheckContent.lean`, its fixtures included), the random modes of `check` and
`check-inverse`, and the parts of `check-feeds` that were (a). So is
`scripts/audit.sh`; its workflow, `.github/workflows/audit.yml`, goes with
it (a workflow change the maintainer pushes).

*The two (b) gates among them are now theorems.* The random check of
inversion failed when an inverse `reorderChecked` returns did not lead each
match with a path condition from a label already bound (`navigable`), and no
theorem said so. `orderFromPin_navigable` (`Proofs/Reorder.lean`) does: each
match `grow` places leads with the edge that reached it (`step_lead`), and the
givens' pass starts where the new fact's ended (`grow_spec`);
`reorder_navigable` states it for every inverse `reorder` returns, and
`reorderChecked_navigable` follows in one line. The random check of the
content store failed when a loaded rule's share descendant did not pass
`Specification.isKeyRunnable`; `Rule.check_keyRunnable`
(`Proofs/PolicyCheck.lean`) proves every one does, since the key
specification of a well-formed descendant is well formed
(`Specification.keySpec_wellFormed`, from `scopedMatches_restrict` and
`wellNamedMatches_antitone` in `Proofs/Derivation.lean`).

The checks also ran `candidates_complete_given` with the label
`givenConditionsLabel` picks, which the theorem asks be unused (`hx`) and
nothing proved. `givenConditionsLabel_fresh` and `givenConditionsLabel_unused`
(`Proofs/GivenConditions.lean`) prove it, and `candidates_complete_reduced`
states the theorem with that label and no `hx`.

The inventory's (a) column also counts `distributes_rewrite`,
`shares_rewrite` and `relevant_rewrite`, which the removed content check
exercised on random rewritings of rules.

*What was measured and not gated goes with the drivers.* No statement
depended on these, but the numbers they printed are no longer produced:
jinaga.js's `invertSpecification` (this repository's port) against law L4 on
random specifications, which this file records above ("jinaga.js's inverses
miss changes, from one cause"); the removes outside `ProjectsUnknowns`; how
often `reorderChecked` refuses (the exact and pinned fallbacks); the facts a
new client downloads with levels and with feeds (`measureDownload`); how
often one connected order loses a rule's own feed; and, in `check-content`,
the pairs of a rule and its reordering that `readsAs` tells apart, which
`Specification.readsAs`'s docstring says no theorem rules out.

*What stays randomized* is only what no theorem proves, all of it about
`Rule.feeds`, writings and the flat search, which jinaga-spec#134's second
phase deletes: `check-feeds claims` (the cut orders and the deduplication lose
no feed, T7 for rule feeds, each rule feed joined, of the feeds' shape and
paging alike, `writingBound`, the Hamiltonian reduction, and the
`commentsAndTags` case for every connected writing) and `check-feeds
membership-coverage`, a measurement. Both were deleted with what they
checked in #134 phase 2; the claims that still apply are open ("Open
claims", jinaga-spec#145). With `JINAGA_JS` set, `check-inverse
dump` and `dump-candidates` still draw random specifications for the
TypeScript ports to compare with jinaga.js and with the Lean definition.

*Cost, before the removal* (CPU seconds, user and system, one process each,
compiled Lean, under contention from other builds): `check-content` on 40
histories 338 s, so about 8,400 s per seed of 1000; `check-inverse 1` 186 s;
`check-feeds` 102–122 s per seed; `check` 4.5–5.9 s per seed. Of
`check-content`, canonical labelling was about 75% of the samples, and
`Rule.feeds` recomputed on each read most of the rest; of `check-feeds`,
`caughtOn` (the mutant scores) about 80%, and the writing bound and the flat
search almost none.

### Excluding feeds cut at what each condition depends on (jinaga-spec#156, option 2, 2026-12-07)

**The problem.** Cut as written, an excluding feed holds everything written
before its negative condition. So a read's feeds depend on the order of its
matches and conditions beyond feed identity, and for matches its admission
does too (#156, counterexamples 1 and 2). That breaks R1 for reads, and
blocks a reordering generator of `SameRead` (#155).

**The cut** (`Cut`, `Cut.unit`, `Cut.feed`, `Cut.next`, `Feeds.lean`;
`levelFeeds dep`/`negFeeds dep` with `dep = true`; the maintainer approved
option 2, STRICT variant). Filtered, restored and complete feeds are
unchanged. The excluding feed of negative condition `c` on flattened match
`x` of unit `m` is the cut's base, then the state of each condition walked so
far on a match `x` depends on within the unit (`priorMatches`, below), then
`level c`. The base is:

* the level's context `X`: `[]` at the top; inside a child specification, the
  whole parent feed (pinned); in a restoration, the excluding feed it
  restores;
* the matches before `m` that `m` needs, directly or through others of them
  (`needed`, by `Match.needs` over every condition, negative ones included),
  each with the states of its conditions: filters, and a restoration's
  chain, since a needed match's labels declared at any depth are kept
  (`declaredMatches`);
* `level [m]`, all of the unit's matches, without states.

`m`'s own other negative conditions are dropped. A condition on a match `x`
nested in a positive existential condition of `m` keeps the states of the
conditions on the matches whose conditions every writing walks before `x`'s
(`holdersOf`, `priorMatches`): those that enclose `x` and, at each enclosing
level, the earlier matches of that level the path to `x` needs (`needed`),
with everything they declare, the rule the cut already applies between
units.

**Corrected 2026-12-07: a needed sibling inside a unit keeps its states.**
The first version kept only the states of the matches enclosing `x`. That is
false of statement 5 on a well-formed read (vector
`needed-sibling-in-a-unit`):

```
(g: Group) {
  a: Folder [ a->group = g,
    E { c: Section [ c->folder = a, !E { z: Archived [ z->section = c ] } ]
        b: Document [ b->section = c, !E { y: Hidden [ y->document = b ] } ] } ]
} => a
```

The hiding's excluding feed was `{a, c, b, y}`, `c` unfiltered. `b` names
`c`, so every writing puts `c` first and walks `z` before `y`: every
writing's feed there is `{a, c !z, b, y}`. A rule sharing the read would not
establish the dependent feed, so the read would be refused where cut as
written it is admitted: the change would not be monotone. Decided from R1
(only feeds some writing has may be admitted): keep the needed siblings'
states (`priorMatches`), not restate the theorem. Cover, page, antitone and
deferral held of the first version on that vector; only statement 5 failed.
The correction changes no other vector's feeds, the five fixed-seed random
ones included. The first version is the mutant "within a unit, keep only the
enclosing matches' states", caught by `needed-sibling-in-a-unit` alone.

**Where it lives.** `buildFeedsBy dep` is generic. `writtenFeeds` (rules:
`Rule.writingFeeds`, `isFeedable`) and `buildFeeds` (reads, for now) are
`buildFeedsBy false`; `dependentFeeds` is `buildFeedsBy true`. The walk is
generic too (`walkFeedsBy dep`). The rule side is unchanged by design: its
writings already cover every order. `buildFeeds` is **not yet** switched to
`dependentFeeds`; the switch waits on the statements listed open below.

**Proved, for both cuts.** `walkFeeds_eq`, `levelWalk_ne_nil` and
`negWalk_ne_nil` (the walk makes the same feeds and enters no barren
branch); `levelFeeds_shape`, `negFeeds_shape`, `projectionFeeds_shape` and
`buildFeedsBy_feedShape` (append-only shape, which `feed_antitone` takes).
For `dep = false` every other feed theorem keeps its statement;
`levelFeeds_written` and `negFeeds_written` show that the new arguments are
not read.

**Open: checked on every feed vector (37, the random ones included), not
proved for `dependentFeeds`.**

1. `feeds_cover`, same statement. Proved in #165 T8 (`dependentFeeds_cover`;
   renamed form T9, `dependentFeeds_cover_renamed`). It needed a restriction lemma: every
   solution of the feed so far restricts to a solution of `Cut.feed`, and the
   condition's level is scoped in the givens and the cut's labels. It also
   needs a chain-based `mem_buildFeeds`: with the parent pinned, a child's
   feeds are not the flat feeds of a descendant (`Projection.paths`
   concatenates).
2. `feeds_defer`. The positional statement is false of the dependent cut
   for some reads (#165 T10, vector `dependent-positional-deferral`): an
   excluding feed at a later unit that does not need `m` drops `m` and
   sends what `m` excludes, with `env` binding only the givens. That read
   is not hosted: the archive `z` joins the folder, not the document it is
   written on (so it is in no tier either: `tierErrorsBy true true` reports
   `joinsBefore` on `z`). For a hosted read, each condition's first match
   joining the match it is written on, with only the givens bound, it holds
   (`dependentFeeds_defer_hosted`, #165 T10); every tier's read is hosted
   (`tierBy_hosted`). With `env` binding `m` too it does not, even forked
   (`dependent-positional-deferral-bound`).
   The design study expected a failure; until T10 no vector showed one.
   The dependency statement `violationsOn` checks is proved for every read
   (`dependentFeeds_defer`, renamed form `dependentFeeds_defer_renamed`,
   #165 T10): a feed that binds a label of a match needing `m`, directly or
   through others, passes `m`'s negative conditions.
3. `feeds_local`, `buildFeeds_nodup`, `buildFeeds_relabel` and
   `buildFeeds_legal`, and so the `_renamed` corollaries. The renaming ones
   need `needed` and `holdersOf` to commute with renaming. Since #165 T9,
   nodup is proved (`dependentFeeds_nodup`), with the renamed forms of nodup,
   cover and canonicity, which need no commuting: they rename first and
   apply the theorem to the renamed read. `feeds_local` is proved in #165
   T11 (`dependentFeeds_local`, `Proofs/DependentPage.lean`), with
   `feeds_local`'s hypotheses and no other. Relabel and legal are still
   open.
4. `buildFeeds_reorders`, with `ReadStep.reorder` (#155): the two orders of a
   legal reordering have dependent feeds of the same keys. Proved for reads
   apart (`dependentReadKeys_reorders`, #165 T7, its canonicity hypothesis
   dropped in T9); the generator is not added (#165 T9). It needed three
   things:
   * a reordering relation;
   * that the dependent feeds of the two orders are equal up to the order of
     their matches;
   * that the key is invariant under that (`canonKey_complete` gives this
     last step).
5. Every dependent feed has the key of a feed of some writing of the read, so
   a rule that shares the read already establishes it. Checked by
   `lake exe vectors` on every feed vector, and by `check-feeds`. Its last
   step is proved: `Specification.sameFeed_of_levelRel` (a form reads a
   level's existential conditions as one set, `LevelRel`, so a filter
   written on another match, or matches in another order, change no key).
   The rest was a simulation, planned below. It was still open after #165
   T11, and screened by `check-feeds dependent`. #165 T12 has since proved
   it (`dependentFeeds_written`), without the simulation, and removed the
   screen.
6. (Optional) each dependent excluding feed restricts today's.

**Theorem 5: the plan of its proof** (2026-12-07; not started beyond its
last step). The statement: for `s` with every descendant well formed and
declaring each label once, every `f ∈ dependentFeeds s` has a writing `w`
(`s.Reorders w`, every descendant of `w` well formed) and an
`f' ∈ writtenFeeds w` with `f.feedKey = f'.feedKey`. Over `s.Reorders`, not
`Specification.writings`: that `cutOrders` loses no feed up to equivalence
is the open claim of jinaga-spec#104, so the link to the enumerated writings
rests on it, and on the vectors' check. The writing depends on the feed: at
the condition's level, the unit's needed matches first, then the unit, the
rest after; inside the unit, the path to the condition's match first at each
level, after the siblings it needs; on the match, the condition first among
its own negative ones; and likewise at each enclosing restoration's level.
Each choice keeps scope, since a match moves only after what it needs. The
pieces:

* **Completions** (`levelDone`, `negDone`): the feeds a walk hands its
  continuation, which depend on neither the cut, `X` nor `before`, and on
  the prefix only as a prefix (`levelDone P ms = (levelDone [] ms).map (P ++ ·)`,
  since `addLast` on a nonempty suffix stays in it). Every completion reaches
  the continuation, for either cut.
* **The cut as a restriction**: in `negFeeds dep k c Q`, `Q` is
  `c.states.foldl Cut.state (P ++ level [m])` and `c.base` is
  `X ++ P|needed ++ level [m]`; `P` is the level's start followed by one
  completion segment per unit before, and `P|needed` keeps exactly the needed
  units' segments (labels declared once).
* **The order inside a unit**: for the tree order above, `negativesOf [m']`
  is the conditions written on `priorMatches` (in their order), then the
  condition, then the rest; so walking `m'` written reaches the condition
  with the prior states only.
* **A simulation** by induction on the walk, with an oracle per level: for
  every legal order of the level, some writing whose written walk reaches it
  from a start of the same form (`LevelRel id`) as the dependent `X`. Top
  level: the writing is `s` with that order. A restoration's level: derived
  from its unit's oracle, walking the prior conditions with the dependent
  walk's choices (completions transfer by the prefix lemma). A child's level:
  the parent's completion, unchanged.
* **The last step**: `foldl Cut.state` and `level` commute with `LevelRel id`
  up to the order of matches and the match a filter is on;
  `sameFeed_of_levelRel` and `feedKey_eq_iff` give the key.

Status: only the last step is proved. The rest is estimated as large as
`Proofs/Cover.lean` or larger; the same restriction lemma and completions are
what `feeds_cover`, `feeds_defer` and `buildFeeds_nodup` need for the
dependent cut. (Superseded: T12 proved theorem 5 with the writing above,
but not by the simulation. It reuses T7's `LevelRel` walk and shows that, in
the writing, the cut as written puts before the condition only what it
depends on; see "Theorem 5 for the dependent cut" below.)

**Mutants** (`DepMutant`, `CheckFeeds.lean`), each caught by a named vector:

| Mutant | Vector | Statement it breaks |
|---|---|---|
| cut at the whole feed so far, as written | `tagged-documents`, `tagged-documents-tag-first`, `deleted-or-archived`, `archived-or-deleted` | the two orders' keys (4) |
| only the matches the unit names | `hidden-comment-in-a-folder` | writing keys (5) |
| a needed match without its conditions' states | `hidden-comment-on-a-deleted-document` | deferral (2), writing keys (5) |
| only the condition's match of its unit (not STRICT) | `sibling-conditions`, `sibling-conditions-share-a-name`, `candidate-taken`, `needed-sibling-in-a-unit` | writing keys (5) |
| a child's cut without the whole parent feed | `child-of-excluded`, `repeated-label-with-next` | writing keys (5) |
| within a unit, only the enclosing matches' states | `needed-sibling-in-a-unit` | writing keys (5) |

Four of the six are caught only by statement 5: cover, page and antitone
hold of them. So statement 5 is what pins the cut down, and the one to prove
first.

**Vectors.** The feed vectors gain `dependentFeeds`. The four counterexample
vectors also gain `reordered`, `reorderedSameKeys` (true) and
`reorderedSameKeysAsWritten` (false). Two established vectors decide
counterexample 1 under its rule (`documentsWithTags`). With the tag written
first, the read is refused as written (`readAdmitted: false`) and admitted cut
at dependencies (`dependentReadAdmitted: true`). The existing `feeds` and
`built` are unchanged, since `buildFeeds` is not switched. After the switch,
`predecessor-then-deleted`'s excluding feed shrinks from 3 matches to 2.

**Measured** before the proofs, on 67 specifications (the vectors and the
counterexamples) with 20 random legal reorderings each:

* Cut as written, feed keys varied with the order on 9 specifications. Cut at
  dependencies, they varied on none.
* Every dependent feed was shared by its own rule.
* 56 of 67 specifications had identical feeds either way.
* There were 233 feeds either way. As written they had 223 distinct keys and
  a total size of 856; at dependencies, 208 and 766.

**jinaga.js** (recorded, not filed). jinaga.js 6.18.0 cuts as written:

* `addExclusion` (`src/specification/feeds.ts:235-257`) builds the excluding
  feed from the whole specification so far;
* `addConditions` (`:158-215`) adds each earlier condition as a filter.

`run-feed-vectors.ts`, run against jinaga.js, names the four counterexample
vectors in `jinagaCutsAsWritten`. On them, jinaga.js's two orders give feeds
of different keys: they agree with `reorderedSameKeysAsWritten`, not with
`reorderedSameKeys`. Its feeds still cover all 37 vectors. Once reads move to
the dependent cut, a jinaga.js client and its replicator need the same cut.
Otherwise a read written in one order asks for feeds the other side does not
know.

**Wire consequence.** Feed hashes change once, for reads whose excluding
feeds shrink. jinaga-server builds no feeds of its own: it runs jinaga.js's
`buildFeeds` and returns their hashes. So it needs only a dependency bump and
a re-sync of stored bookmarks.

**Decisions**, made from the requirements:

* R1 (every writing of a read means the same): the cut is at dependencies,
  not at position, so a legal reordering cannot change which facts a
  condition's feed carries. This is statement 4: checked, and measured on 0
  of 67.
* R2 (one feed, one identity): option 2 rather than option 3 (hoisting on the
  rule side), which fixes the decision but not the feed identity.
* R3 (no arbitrary limits): no bound on depth or on the number of conditions;
  the closure is computed, not truncated.
* R4 (the policy bounds cost; label only after a size check): option 2 rather
  than option 1 (feeds from the normal form), which labels the whole read
  before any size check. The dependent feeds are computed in the written
  order, with no labelling.
* The states of a needed match are kept whole, filters and restoration
  chains. Dropping them is the mutant `hidden-comment-on-a-deleted-document`
  catches, a deferral bug.
* A child specification keeps the whole parent feed. Cutting it to what the
  child's unit needs gives feeds that no writing of the rule has.
* `buildFeeds` is not switched until statements 1 to 5 are proved. A switch
  changes feed hashes on the wire, so it should happen once, with the proofs.

### Option B: refuse products, place, then cut at dependencies (jinaga-spec#156, 2026-12-08)

**The problem left by option 2.** Cut at what each condition depends on, an
excluding feed still depends on which match its condition is written on: the
cut keeps what the host's unit needs. `hidden-comment-on-a-deleted-document`
written with the deletion on the comment (`moved`) has the hiding's feed
{d, c !x, h}, written on the document {d !x, c, h}
(`movedSameKeysUnplaced: false`). And a read whose level is a product has
feeds no writing of a rule joins.

**Option B.** Two checks, then a placement, then the cut.

* Both checks read the specification renamed apart (`withDistinctLabels`):
  sibling conditions may reuse a label, and `level` would join their units by
  it (`sibling-notes-share-a-name`, `noted-comments-share-a-name`, from the
  review).
* `isProductFree` (`ProductFree.lean`): at every level (the specification's
  matches, a child's in the context of its parent's units, a negative
  condition's in the context of the units around it), the units are joined
  by path conditions among them, a given joining nothing. Refuses
  `tagged-documents-product`, `child-joined-only-through-a-given` and
  `documents-unless-the-group-is-closed` (`d: Doc [ d->group = g,
  !E { x: Closed [ x->group = g ] } ]`): join the closure through a match, or
  read it separately.
* `isBridged`: each negative condition, the units it names, and the units
  that do not reach one of those by path conditions, are joined. As first
  written it refused `rule-feed-not-joined` written author first, which is
  connected as written, and `keyless-hiding`. It was said, by inspection,
  that neither check reads the order or the host; that was wrong of
  `isBridged`, which then read the canonical order (below, "`Bridged` reads
  the canonical order"), and since fix F reads the feeds in canonical order
  themselves (below, "Fix F").
* `Specification.place` (`Place.lean`): each existential condition, negative
  or positive, at every level, moves to the last match of its level that it
  names, in the order written, or the first if it names none. On a scoped
  specification the last named match is the deepest one named, when there is
  one, since a match is written after every match it names. Placements are
  alike up to the order of the conditions on a match: `rehost` keeps the
  order written, so their feed keys are equal as sets, on the vectors (not
  proved).
* `placedFeeds = dependentFeeds ∘ place`.

**Proved.** `isLinked_iff`, `isProductFree_iff`, `isBridged_iff`; and
`place_correct` (`Proofs/Place.lean`): when the specification and each child
specification are well formed, the placed specification reads what the
specification reads. A level is a conjunction (`evalMatches_iff`), an
existential condition's truth does not read its host (`holds_host`), and a
moved condition stays in scope, since every label it names is bound at its new
host (`hostOf_ge`, `scopedMatches_restrict`); it moves only earlier, never past
the match it was written on (`named_le`, `hostOf_le`), so it stays well named
(`rehost_scoped`). So `rehost` keeps a level's solutions (`rehost_mem`), and
`placeLevel` every level's (`placeLevel_mem`).

**Checked.**
`placedFeeds` passes every statement `check-feeds` checks of a dependent cut
(cover, page, deferral, antitone, reordered and moved keys, writing keys) on
every product-free, bridged feed vector, and no feed of `placedFeeds` there is
a product (`isLinked`), which is what the checks are for; that is not proved.
In [the #156 experiment](https://github.com/jinaga/jinaga-spec/issues/156#issuecomment-7499518783), not reproducible from this repository, a corpus of 290
specifications, 211 product-free and bridged, 206 small enough to enumerate,
gave one class of feed keys under `placedFeeds` over every placement and
order of each; 25 had more than one under `dependentFeeds` unplaced.

**Rejected, each a mutant caught by a named vector.**

* No placement (option 2 as is): `hidden-comment-on-a-deleted-document`,
  `candidate-taken` (`moved` keys differ).
* Only negative conditions move: `candidate-taken`, whose mirror condition is
  positive. A positive condition left on its host joins the level there.
* The host counts as a named match: `hidden-comment-on-a-deleted-document`.
  Then a condition written on a later match stays there, and its placement
  depends on how it was written.
* Option 3, the excluding feed at the context and the whole level,
  unfiltered: `hidden-comment-on-a-deleted-document` and 11 more (deferral:
  a new client gets the hidings of a deleted document's comments).
* Option 5, every condition walked before in the unit kept as a filter:
  `deleted-or-archived`, `archived-or-deleted` (the two orders' keys differ).
* A given joining the level (`productFree` mutant): `tagged-documents-product`,
  `child-joined-only-through-a-given`, `sibling-notes-share-a-name`,
  `documents-unless-the-group-is-closed`. Since fix F each product mutant is
  held to the check it mutates (below, "Fix F").
* No `isBridged`, or bridging to the whole level: caught by
  `deletion-joined-through-a-label` until fix F, which accepts it; "no
  bridged check" is now caught by `bridged-product-through-a-positive-condition`
  and five more, and bridging to the whole level is no longer a mutant: it is
  the check fix F replaced.
* Option 4 (the path closure of what a condition names, without states) is
  the existing mutant "a needed match without the states of its conditions",
  caught by `hidden-comment-on-a-deleted-document`.

**Not proved.** The statements the switch needs were never
proved for `dependentFeeds` (option 2's open items), so none transfers to
`placedFeeds` yet: cover, deferral, locality, nodup, renaming, and that the
feed keys of a read are invariant under each `ReadStep` and under placement.

**jinaga.js.** jinaga.js makes neither check: `run-vectors.ts` requires it to
build and register the feeds of every well-formed, connected vector, and it
does for `tagged-documents-product` and `child-joined-only-through-a-given`.
Its distribution rules intersect a product's feeds
with the rule's (`intersectSpecificationWithDistributionRule`,
`src/specification/specification-intersection.ts`), which option B would
refuse instead. Recorded only; not filed.

### Canonical order + written cut (jinaga-spec#156, 2026-12-08)

**The decision.** Of the cuts weighed in #156, the maintainer chose the
canonical order with the written cut: every level is put in one order that
reads only the level's structure (`Specification.canonOrder`,
`JinagaSpec/CanonOrder.lean`), and the feeds are then cut as written. The
specification is renamed apart, ordered, collapsed, and ordered again
(`canonFeeds s = writtenFeeds s.inCanonOrder`, `Specification.inCanonOrder s
= (withDistinctLabels s).canonOrder.collapse.canonOrder`): without the
collapse, a condition written twice is a sibling the written cut keeps, so
`(g: Group) { d: Document [ d->group: Group = g  !E { x: Deleted [ x->document: Document = d ] }  !E { y: Deleted [ y->document: Document = d ] } ] } => d`
(well formed, distinct labels, product-free and bridged) had an excluding
feed {d !x, y} that the read written once does not have (found in review;
`repeated-negative-condition`).

**Where the collapse goes (2026-12-08, from the attempt to prove
invariance).** The collapse (`Specification.collapse`) is per match: it keeps
the first of each key among one match's conditions. As first committed,
`canonFeeds` collapsed before the order, and the order then moves each
existential condition to its host. So a condition written twice on two
matches survived the collapse and landed twice on one match:
`(g: Group) { d: Document [ d->group: Group = g  !E { x: Deleted [ x->document: Document = d ] } ]  e: Extra [ e->document: Document = d  !E { y: Deleted [ y->document: Document = d ] } ] }`
had the excluding feed {d !x, y}, and the same read with both conditions
written on `d` did not (`repeated-condition-on-two-matches`; well formed,
apart, product-free and bridged). Collapsing again after the order fixes that
pair but not the order itself: the order counts the conditions naming a
match (criterion b), and a condition kept twice by the first collapse counts
twice, so `repeated-condition-counted-twice` (two documents, the deleted one
with its deletion written on it and on its note, the other archived or
hidden) put a different document first in each writing. Decided from R1
(every writing of a read means the same): the order is computed, the
specification collapsed, and the order computed again, from the
specification with each condition once. The first order only brings each
condition's copies to one match; no collapse before it is needed, and one
would count copies differently in different writings. It replaces
option B's dependency cut. Option B stays, unmerged, as the fallback on
branch `claude/busy-knuth-o90u1a-whole-level-2` (its first branch,
`claude/busy-knuth-o90u1a-whole-level`, is the base of this one).

**The order.** Greedy, at each level (the specification's matches, a child
specification's in the context of its parent's, an existential condition's
in the context of the labels around it). Of the matches not placed, the
candidates are those joined by a path condition to a placed match of the
level; else those joined to a placed match or to the context; else all.
The candidate of least key goes next. The key: the cheapest join from the
context (fan-out steps, then the roles walked); more negative, then more
positive, conditions naming the match; its structure (type and path
condition keys, no names); and, for ties only, its place in the canonical
labelling of the specification with every condition spread over the matches
it names (`spreadSpec`). Path conditions go on their later end; existential
conditions on the last match of their level they name (`arrange`).

**Changes from canonW2, the order measured in the #156 comment.** canonW2
ordered each level by fan-out steps from the givens, path length and a
structural key, greedily, preferring after the first match a match joined
by a path to a placed one. The committed order differs:

* Criterion (b), the counts of negative and then positive conditions naming
  a match, comes before its structure. Pinned by `tagged-documents-typed`
  (the mutant "structure before the conditions naming a match").
* The candidates have a middle tier of their own: when no match is joined to
  a placed match, those joined to a placed match or to the context.
* A third tier, "a match joined to itself", was tried and removed: it never
  fires on a well-formed level whose matches each have a path condition,
  since the first match not placed, as written, is joined to the context or
  to a match before it.
* Ties were decided by type name in canonW2. Here they are decided by the
  canonical labelling, which reads neither names nor the order written:
  `deleted-and-archived-documents` pins it (the mutant "ties decided by the
  labels' names" gives its two writings feeds of different keys).
* The specification is ordered, collapsed, and ordered again (above).

**canonW2's numbers (from the
[#156 comment](https://github.com/jinaga/jinaga-spec/issues/156#issuecomment-7505454296),
scratch, not reproducible from this repository, and not rerun on the
committed order).** On the product-free, bridged specifications (207 of
ours, 336 of jinaga.js's), canonW2 gave one set of feeds over every writing,
no product excluding feed, no cover or deferral violation on random graphs,
K2/T6 refused, and loaded every rule option B loads, plus jump,
keyless-hiding and restored-album. One regression: `swapped-rule-givens`'
feed is no longer shared. 29 of 32 request mutants caught (option B: 32).
Its excluding feeds are a superset of option B's, equal on 179 of 207 and
324 of 336. Without the joined-to-placed preference (canonW) the order
builds product excluding feeds.

**Proved** (`JinagaSpec/Proofs/CanonOrder.lean`).

* `canonOrder_reads`: when every descendant is well formed and declares each
  label once, the canonical order reads what the specification reads. Only
  two facts of the order are used: it is a permutation (`levelOrder_perm`),
  and conditions placed by `arrange` stay in scope (`arrange_scoped`,
  `arrange_mem`).
* `canonLevel_rooted`: a level in canonical order is walkable when the level
  as written is (`greedy_joined`, `levelStep_rooted`).
* `canonOrder_descendants`: every descendant of the canonical order is well
  formed, declares each label once, and is walkable when the descendant it
  comes from is (`Chain`, `paths_canon`, `chain_fit`).
* The collapse keeps every descendant well formed, distinct and walkable
  (`Specification.collapse_wellFormed`, `Specification.collapse_distinct`,
  `Specification.collapse_rooted`) and reads what the specification reads
  (`Specification.collapse_readsOf`); so the specification in canonical
  order, ordered, collapsed and ordered again, does too
  (`inCanonOrder_descendants`, `inCanonOrder_rooted`, `inCanonOrder_reads`).
* So the theorems of the written cut, which hold for any order, hold of
  `canonFeeds`. `canonFeeds_nodup` and `canonFeeds_defer` (deferral in
  canonical order) ask only that every descendant be well formed.
  `canonFeeds_cover` and `canonFeed_converges` ask also that every
  descendant be walkable (`RootedMatches`), that the facts `B` the replica
  lacks be fresh (`Fresh g B`) and settled (`Settled B env`), and that the
  givens be on the replica; cover asks that every fact `canonFeeds` delivers
  be outside `B`, convergence that the replica be caught up on every feed.
* `readsAt_map` (`Proofs/Children.lean`): a projection rewritten level by
  level, each level keeping its solutions, reads what it reads. Shared by
  `place_correct` and `canonOrder_reads`.
* **The writings** (`Specification.WritingOf`): renamed apart
  (`withDistinctLabels`) and spread (`spreadSpec`), `s` with its labels
  renamed legally sorts as `t`. Renamed apart first, so that a label declared
  in two scopes and renamed in one is a writing (`candidate-taken-renamed`,
  the Mirror condition's `y` named `w`). `Specification.isWritingOf` decides
  it (`Specification.isWritingOf_iff`: the two renamed apart and spread have
  one normal form); the port has it (`isWritingOf`, `canon-order.ts`), and
  each feed vector with another writing says whether it is one
  (`reorderedIsWriting`, `movedIsWriting`, `rewrittenIsWriting`). A condition
  written twice is spread twice, so the collapse is not a writing:
  `repeated-negative-condition` and the `rewritten` of
  `repeated-condition-counted-twice` are not, the negative vectors. Four
  mutants of the check (not spread; spread but not renamed; every pair a
  writing; not renamed apart, caught by `candidate-taken-renamed`) are
  caught by named vectors.
* **A level's order reads what every writing shares**
  (`Proofs/CanonInvariance.lean`): a level's order reads its path conditions
  only from each unit's side, as a multiset (`pathsAt`), and its existential
  conditions only by how often they name each unit (`orderedNames_congr`,
  from `dists_congr` for the cheapest joins and `greedy_congr` for the
  greedy order, given a labelling that tells the level's units apart).
  `arrange` places the conditions alike on two levels of the same matches in
  one order, alike in their path conditions from each side and in their
  existential conditions (`arrange_congr`), when no path condition joins a
  match to itself, every end is in the context, and the conditions' sort key
  tells them apart. A level in canonical order at every depth is the same for
  two levels of one view (`levelView`: spread at every depth and sorted), in
  one context, when each is in scope of the context, declares each label once
  and none of the context, and the labelling tells its labels apart
  (`canonLevel_congr`, by induction through the existential conditions'
  levels; `condSortKey_inj`: the first match of each existential condition in
  canonical order is a label only it declares).
* **Every writing of a read has feeds of the same keys**
  (`canonFeeds_writing`, `Proofs/CanonWriting.lean`, 2026-12-08): for `s`
  and `t` whose every descendant is well formed (`isWellFormedDeep`) and
  whose givens are each named once (`Specification.givensNamedOnce`,
  `givensNamedOnce_iff`), with `s.WritingOf t`,
  `(canonFeeds s).map readKey = (canonFeeds t).map readKey`. Stated on
  `readKey` (whether the feed is canonical, its givens and its feed key),
  not `feedKey` alone, because a feed's key names its labels and only a
  legal renaming of a canonical feed keeps it. The givens named once: the
  collapse commutes with a renaming only then (`collapse_relabel`), and
  `WellFormed` accepts two givens of one name
  (`given-named-twice`, a well-formedness vector that violates
  `givensNamedOnce`; the port checks it, `givensNamedOnce` in
  `well-formed.ts`). Refusing it in `WellFormed` itself would add a field
  that every proof building a `WellFormed` value must now prove, so the
  hypothesis stays, with its check. The proof: both renamed apart are apart
  (`Specification.Apart`); a legal renaming under which the spread
  specifications sort alike can be chosen to fit the labelling
  (`Specification.ranked_writing`); the canonical order, the spread and the
  collapse commute with it (`canonBy_relabel`, `spreadSpec_relabel`,
  `Specification.collapse_relabel`); two specifications of one view have one
  canonical order, child specifications included (`canonBy_congr`,
  `canonProjection_congr`); so each of the two orders in `inCanonOrder` gives
  the other writing's renamed legally (`Specification.canonOrder_writing`,
  `Specification.Apart.collapse_writing`), and a legal renaming keeps every
  feed's key (`buildFeeds_readKeys_legal`). Its mutants (`check-feeds
  mutants`, "canonical order, by canonFeeds_writing"): seven of the eleven
  mutants of the order break it on a named vector that is a writing (no
  canonical order; conditions where written; ties by names; collapse only
  before; collapse before and after, ordered once; a structure that reads
  only written paths, `documents-of-one-author`; a key that counts written
  conditions, `documents-unless-linked`). The other four keep every
  writing's keys (`keepsWritings`). Two are proved to, on reads apart: no
  collapse (`canonOrder_feeds_writing`) and collapse not followed by the
  order again (`canonOrder_collapse_feeds_writing`); they show only between
  a read and the read with a condition repeated, which is not a writing of
  it. Two are only checked: they change which feeds a read has, not whether
  two writings share them (no preference for the matches joined to what is
  placed, a product, `load-swapped-givens`; structure before the conditions
  naming a match, `tagged-documents-typed`). Each is caught by the
  requirement it breaks; `check-feeds` fails if one starts breaking
  `canonFeeds_writing`.

**Not proved.**

* Invariance with each `ReadStep` as well: that two reads related by
  writings together with collapse and legal renaming (`Proofs/ReadClass.lean`)
  have feeds of the same keys. A collapse is not a writing. Checked only on
  the vectors that carry another writing: the feed vectors with a
  `reordered`, `moved` or `rewritten` writing and the two established rules
  with a `rewritten` writing (`repeated-condition-reordered`,
  `repeated-condition-written-differently`).
* Option B's `placedFeeds` is not invariant under writing a path condition
  on its other end: `documents-of-one-author` is product free and bridged,
  its `moved` writing is a writing (`movedIsWriting`), and the two get
  `canonFeeds` of the same keys but `placedFeeds` (and `dependentFeeds`) of
  different ones: written on the deleted document, the join to the other
  document is a match the deletion depends on. `check-feeds` lists it in
  `placedMisses`, and fails if `placedFeeds` starts agreeing.
* `excluding_joined`: that no feed of a product-free, bridged specification is
  a product. False of the check on each condition's level
  (`bridged-product-through-a-positive-condition`); since fix F, proved as
  `canonFeeds_joined` (below, "Fix F").
* That positional deferral in canonical order implies need-based deferral
  (the comment's argument: the units that need a match come after it). On a
  chain, argued and checked on every chain vector and 2,000 random chains,
  not proved ("The first tier: chains", below).
* T6 monotonicity with K2 refused, and `Rule.LosesNoFeed`.

**Not switched.** Reads (`Specification.feeds`) and rules
(`Rule.writingFeeds`) still cut as written, and do not yet refuse what fails
`isProductFree` or `isBridged`; #159's established cases are not yet brought
over. The feed vectors carry `canonFeeds`, and the port computes it
(`ports/typescript/canon-order.ts`).

**Mutants, each caught by a named vector** (`lake exe check-feeds mutants`).

* No canonical order, cut as written: `hidden-comment-on-a-deleted-document`,
  `tagged-documents`, `tagged-documents-tag-first` and 6 more.
* Matches in canonical order, conditions where written:
  `hidden-comment-on-a-deleted-document`, `deleted-or-archived`,
  `archived-or-deleted` and 2 more.
* No preference for the matches joined to what is placed:
  `load-swapped-givens`, `swapped-rule-givens` (a product feed), and
  `bridged-product-through-a-positive-condition`.
* Structure before the conditions naming a match: `tagged-documents-typed`.
* Ties decided by the labels' names: `deleted-and-archived-documents`.
* No collapse, a condition written twice kept twice:
  `repeated-negative-condition`, `repeated-condition-on-two-matches`,
  `repeated-condition-counted-twice`.
* Collapse only before the order (as first committed):
  `repeated-condition-on-two-matches`, `repeated-condition-counted-twice`.
* Collapse before and after the order, ordered once:
  `repeated-condition-counted-twice`.
* Collapse after the order, not ordered again:
  `repeated-condition-counted-twice` (its `rewritten` writing).
* A match's structure reads only the path conditions written on it:
  `documents-of-one-author` (ruled out by `canonLevel_congr`).
* The key counts the existential conditions written on a match, not those
  naming it: `documents-unless-linked` (ruled out by `canonLevel_congr`).

**`Bridged` reads the canonical order (2026-12-08; superseded the same day by fix F, below).** A unit depends on
what a negative condition names when a path condition written on it reaches
one of those (`dependents`). Read as written, that turns on which end a path
condition is written on: `bridged-reads-the-canonical-order`,
`(g: Group) { x: X [ x->group: Group = g  !E { n: N [ n->x: X = x ] } ]  w: W [ w->group: Group = g ]  y: Y [ y->x: X = x  y->w: W = w ] }`,
was not bridged (`w` writes no condition, so does not depend on `x`, and is
joined to the condition only through `y`, which does), and the same read
with `y` before `w` and `w = y->w` written on `w` was. Both are well formed
and product-free. Decided from R1: `isBridged` reads the specification in
canonical order (`Specification.inCanonOrder`), where each path condition is
on its later end, so a unit depends on what a condition names when it is
placed after and reaches it: what the developer's rule ("each negative
condition is joined to the matches it does not depend on") says of the
excluding feed the canonical cut holds. Read undirected, every unit of a
product-free level would depend on what any condition names, and the check
would say nothing. `ProductFree` reads path conditions as undirected edges
and the whole level, so it needs no change. Three vectors change verdict,
now bridged: `rule-feed-not-joined` and `keyless-hiding` (the author, with
its ban, comes first in canonical order, and what is found from it depends
on it) and `noted-comments-share-a-name`; each excluding feed the canonical
cut makes of them holds what the condition is joined through. The two not
connected still fail `isConnectedDeep`, which reads the cut as written.
`negative-condition-before-the-join` is bridged too, and still not
connected. The mutant "dependents read as written, not in canonical order"
is caught by `rule-feed-not-joined` and `bridged-reads-the-canonical-order`;
`deletion-joined-through-a-label` (a document unless deleted and a tag
joined to it only through a positive condition's label) keeps "no bridged
check" caught. This changes option B's check too; option B is the unmerged
fallback, and `placedFeeds` still makes no product on a product-free,
bridged feed vector.

**Fix F: `Bridged` reads the feeds (jinaga-spec#156, decided 2026-12-08).**
The check above is false of what it is for. `bridged-product-through-a-positive-condition`
(a feed vector and a well-formedness vector),
`(g: Group) { a: Author [ a->group: Group = g  E { p: Profile [ p->author: Author = a ] } ]  b: Board [ b->group: Group = g ]  m: Message [ m->board: Board = b  !E { d: Deleted [ d->message: Message = m ] } ]  h: Hub [ h->group: Group = g  E { y: Link [ y->author: Author = a  y->board: Board = b  y->hub: Hub = h ] } ] } => m`,
is well formed, connected, product-free (the link joins the author to the
board) and was bridged (the deletion names `m`; nothing depends on `m`, so
the bridge is every unit and the deletion, joined through the link). Its
canonical order is `a, b, m, h`: `a` first, named by two positive conditions
(criterion b); no match is joined to `a` by a path condition, so the board
and the hub are candidates through the given, and the board goes first; then
the message, joined to the board; then the hub. The link names `a`, `b` and
`h`, so it is placed on `h`, after the message. The deletion's excluding
feed is `{a, p, b, m, d}`: the group's authors times its boards' messages'
deletions, joined only through the given. Two parts of the design meet there
and neither sees what the other does: the connectivity preference reads only
the path conditions between a level's matches, not a join through a positive
condition's matches; and the check read the whole level, so a unit placed
after the condition's host (the link) counted as joining what the excluding
feed holds. Found while trying to prove `excluding_joined` (branch
`claude/busy-knuth-o90u1a-excluding-joined`).

The maintainer chose fix F of the candidates below: `Bridged s` is
`∀ f ∈ canonFeeds s, Linked (level f.matchList)`, decided by
`(canonFeeds s).all (isLinked ∘ level ∘ matchList)` (`isBridged_iff`, by
`isLinked_iff` over the feeds). It reads the product the read would deliver,
not a proxy for it, so it refuses exactly the reads with a product feed, and
it changes no feed: `canonFeeds` and so `canonFeeds_writing` are untouched.
`ProductFree` is unchanged. The developer's rule: every unknown is joined to
the others, not only through a given; and no excluding feed in canonical
order is a product. `bridge`, `dependents` and the `Bridged` read on
`Specification.levels` in canonical order are deleted.

The candidates, from the experiment's report (scratch, not reproducible from
this repository; the prototype is gone). "Products" counts the specifications
a candidate accepts with a product feed, on the named vectors and then on
20,000 random seeds. "Refused / accepted" is the change against today's check
among the random product-free specifications. "Cost" is the change in the
matches the feeds hold. "Invariance" is the number of writings (of 9,500)
whose `readKey` differs from the read's.

| fix | what changes | products, vectors | products, random | refused / accepted | cost | invariance |
|---|---|---|---|---|---|---|
| today | the check on each condition's level, in canonical order | 1 | 6 | | | 0 |
| A | `Bridged` on the prefix up to each negative condition's host | 0 | 0 | 6 / 597 | +0 | |
| B1 | a positive condition is a hyperedge of the order; a unit counts as joined once the condition names a placed unit | 0 | 3 | 45 / 10 | | |
| B2 | the same hyperedge; a unit counts as joined only once every other unit it names is placed | 0 | 0 (refuted by a hand-built read whose hub is reached through a region) | 40 / 8 | | |
| C | a unit that would complete a negative condition is left out of the candidates while the prefix with it would be a product, unless every remaining unit is | 0 | 1 (seed 16487) | 0 / 15 | | 0 |
| D | an excluding feed also takes later matches, with what they need, while each lowers its number of parts | 0 | 0 | 0 / 0 | breaks `feeds_defer` on the vector itself | 0 |
| E | prefer the units whose placement leaves the prefix joined | 0 | 0 (no guarantee) | 2 / 13 | | 0 |
| **F** | **`Bridged`: every feed of `canonFeeds` is joined** | **0** | **0** | **6 / 1,171** | **+0** | |
| C+F | C's order, F's check | 0 | 0 | 1 / 1,624 | 78,114 → 80,168 matches (+2.6%, 512 specifications larger) | 0 |

F refuses only the six specifications with a real product feed, accepts
1,171 that the old check refused although none of their feeds is a product,
makes no product by construction, and changes no feed, so it costs nothing
and leaves `canonFeeds_writing` as it is. A also costs nothing and makes no
product, but refuses reads whose feeds are all joined (it accepts 574
fewer). B1 still makes products, and B2 is refuted by a hand-built read. C
and E change the order, so they reopen R1 (`canonFeeds_writing`), though no
writing differed in the measurement; C still makes a product, and E's zero
is not a guarantee. D breaks deferral on the vector itself. C+F, C's order
with F's check, newly accepts 453 more than F, at 2.6% more matches, and is an
optional follow-up: it changes the order and so the feeds, and would need
`canonFeeds_writing` proved again.

Vectors. `deletion-joined-through-a-label` is now bridged: its deletion's
excluding feed is `{d, x}`, and the tag comes after it, joined through the
label. `bridged-product-through-a-positive-condition` and
`product-through-a-positive-condition-hub-first` (the same read with the hub
before the message, whose feeds cut as written are joined) are refused.
`sibling-notes-share-a-name` and `child-joined-only-through-a-given` are now
refused by both checks (their product is a feed). `bridged` changed on seven
well-formedness vectors in all: to true on `deletion-joined-through-a-label`
and `negative-condition-joined-only-inside-its-own` (not connected); to false
on `sibling-notes-share-a-name`, `child-joined-only-through-a-given`,
`negative-condition-joins-two-chains`, `child-joins-two-chains-only-in-a-grandchild`
and `child-joins-an-undefined-label` (the last three not connected or not
well formed). On every connected vector `isBridged` refuses everything
`isProductFree` refuses (not proved), so each product mutant is held to the
check it mutates, not their conjunction:

* `productFree`, a given joins the matches it is joined to:
  `sibling-notes-share-a-name`, `documents-unless-the-group-is-closed`,
  `tagged-documents-product`, `child-joined-only-through-a-given`.
* `productFree`, read by name, not renamed apart: `sibling-notes-share-a-name`.
* No bridged check, and `bridged`, a given joins the matches it is joined
  to: those four and `bridged-product-through-a-positive-condition`,
  `product-through-a-positive-condition-hub-first`.
* `bridged` read on the feeds cut as written, not in canonical order:
  `product-through-a-positive-condition-hub-first`.

**Proved:** `canonFeeds_joined` (`Proofs/ProductFree.lean`): `Bridged s →
∀ f ∈ canonFeeds s, Linked (level f.matchList)`, every feed (complete,
restoring and excluding) of a bridged specification in canonical order is
joined. It is `Bridged` itself, by design: F was chosen so that the check is
the property. The task asked for `ProductFree` as a hypothesis too, for the
complete feeds; with `Bridged` covering every feed it is not needed, and
the alternative (`Bridged` on excluding feeds only, `ProductFree` for the
rest) would need `Linked` to survive the order, the rehosting, the collapse
and the renaming, for a check no cheaper (both enumerate `canonFeeds`).
Before proving it, the statement was checked against the mutants of
`isBridged`: with each in `isBridged`'s place it fails on a named vector
(`lake exe vectors`): "no bridged check" and "a given joins the matches it
is joined to" on `bridged-product-through-a-positive-condition`,
`product-through-a-positive-condition-hub-first`, the four product
vectors and others; "read on the feeds cut as written" on
`product-through-a-positive-condition-hub-first`. The check on each
condition's level, which F replaced, fails it on
`bridged-product-through-a-positive-condition`.

**Proved: every writing of a read is bridged alike** (`bridged_writing`,
`isBridged_writing`, `Proofs/BridgedWriting.lean`). Under
`canonFeeds_writing`'s hypotheses (every descendant of both reads well
formed, the givens of each named once, one a writing of the other,
`Specification.WritingOf`), `Bridged s ↔ Bridged t`, and so `isBridged s =
isBridged t`. The proof restates `canonFeeds_writing`'s argument as
`canonFeeds_writing_relabel`: one renaming, legal on every feed, takes the
feeds of `s` in canonical order to those of `t`, feed for feed;
`canonFeeds_writing` is now its corollary, unchanged. Then `linked_relabel`:
matches renamed by a renaming that tells their labels apart are joined
exactly when they are, since `Linked` reads only their unknowns and the path
conditions among them; and `labelsOf_level`: a level names no label its
matches do not, so a feed's legal renaming tells the labels of its level
apart. Before the proof, the statement was checked against the mutants of
`isBridged` (`lake exe vectors`): "read on the feeds cut as written" breaks
it on `bridged-product-through-a-positive-condition` and
`product-through-a-positive-condition-hub-first`, two writings of one read;
"no bridged check" and "a given joins" read no order, so they keep it.

**`ProductFree` beside `Bridged`.** On every connected well-formed vector
`isBridged` refuses everything `isProductFree` refuses (the vectors where
`ProductFree` fails and `Bridged` holds, `negative-condition-joined-only-inside-its-own`
and `two-chains-of-predecessors`, are not connected). Not proved: it would
need, for each level `ProductFree` reads (the level renamed apart, each
child's in its parent's context, each negative condition's in the context of
its whole level), a feed in canonical order whose level holds a joined
superset, through the order's permutation, the rehosting, the collapse, and
the filter `traversesSuccessors` that drops some feeds; no such lemma exists
yet, so it is not short. Whether `ProductFree` can be dropped as a separate
check is left to the maintainer, a protocol decision; it is kept.

Dropped: "a negative condition need only be joined to the whole level" and
"dependents read as written, not in canonical order", mutants of the check F
replaced; and "a feed's matches read without their positive conditions",
which is not a mutant (a feed's positive conditions are already flattened
into its matches, so `level` changes nothing there).

**Where option B and the canonical order differ.** On the product-free,
bridged feed vectors, `placedFeeds` and `canonFeeds` give different keys on
`deleted-or-archived`, `archived-or-deleted`,
`sibling-conditions-share-a-name`, `condition-and-later-match-share-a-name`,
`repeated-label-with-next`, `repeated-label-without-next` and
`candidate-taken`: the written cut keeps the siblings placed before a
condition, the dependency cut does not. These are differences of cost, not
failures: both pass every check on them.

**jinaga.js.** jinaga.js cuts as written, so the two writings of
`deleted-or-archived`, `tagged-documents`, `deleted-and-archived-documents`
and `tagged-documents-typed` (and their mirrors) give it feeds of different
keys (`run-feed-vectors.ts`, `jinagaCutsAsWritten`). Recorded only; not
filed.

### The first tier: chains (jinaga-spec#165, T1, 2026-12-08)

**What it is.** A chain (`Specification.Chain`, `isChain`,
`JinagaSpec/Chain.lean`) is a specification each of whose levels, after
`reduceGivenConditions`, is a chain of matches: each match's first condition
is its only path condition, joining the match before it (the first: a given,
an unknown of any enclosing level, or the match an existential condition is
written on); an existential condition has a match and names, from outside
itself, only the match it is written on; and a match has at most one
existential condition. `chainErrors` locates each refusal at a match, with its
clause; `chainErrors_nil_iff` proves it decides the predicate. The stage plan,
the decisions and the expression record are in `docs/tiers.md`.

**Proved** (`Proofs/Chain.lean`, `Proofs/ChainFeeds.lean`), of every chain
apart (`Specification.Apart`):

* `chain_canonFeeds`: `canonFeeds s = buildFeeds s`. A chain is in
  canonical order whatever the labelling (`canonBy_chain`): its levels'
  orders are forced (through `greedy_chain`: only the first unit joins the
  context, and each later unit joins an earlier one exactly when it is the
  next), `arrange` puts each condition where it is written, and nothing
  collapses. So `Specification.inCanonOrder_chain` (since T2, through
  `inCanonOrder_chainBy`): renamed apart, ordered, collapsed and ordered
  again, a chain is as written. The issue asked for the feeds' keys equal up
  to permutation; the lists are equal, with no normalization.
* `chain_hookedFeeds`: every match of a feed but the first has a path
  condition joining a match before it (`Hooked`), by an invariant of the walk:
  an excluding feed adds a negative condition's level, a chain from an
  unknown of the feed so far; a restoring feed adds a level whose negative
  conditions are chains from its own unknowns; a child's level hangs from an
  enclosing unknown. So `chain_bridged`: no feed is a product
  (`Hooked.linked`).
* Since T4 these are corollaries of T4's theorems, not proved apart: a chain
  is a context chain (`Specification.ChainBy.contextChain`) whose
  `sortPaths` is itself with its positive conditions last
  (`Specification.ChainBy.sortPaths`), so `canonBy_contextChain`,
  `contextChain_canonFeeds` and `contextChain_hookedFeeds` give them. The
  argument above is T4's (`levelOrder_ctx`, `arrange_ctx`, `ctx_hostOf`,
  `Specification.collapse_sortPaths`, and the walk over `Hangs`).
* `withDistinctLabels_apart`, `chain_tier_renamed`: the tier is `isApart ∧
  isChain` after reducing and renaming apart. Renaming apart makes a read
  apart when its descendants are well formed and its givens named once, so
  a client renames (as jinaga.js does) and checks `isChain`. `isChain` alone
  is not enough (found in review): `g ← a [!E {d ← a}] ← b [!E {d ← b}]` is a
  chain and not apart, and its feeds cut as written have other keys than the
  canonical ones (`reused-label`).
* `chain_tier`: from `isApart s` and `isChain s`, `Bridged s` and the feeds'
  keys equal.
* `chain_freeLabels`: clause 2 follows from clauses 1 and 3 at every depth,
  but for the requirement that the condition have a match. The check keeps it
  so that a refusal is located at the condition.

**Argued, not proved.**

* *The cost of a feed.* Each match of a feed but the first is joined, by a
  path condition, to a match before it (`chain_hookedFeeds`). Pick one such
  condition per match: those joins are a tree over the feed's matches, rooted
  at the first, which joins a given. A tuple of the feed is a solution of the
  feed, so it binds the root to a fact the givens' path reaches, and each
  other match to a fact its tree condition reaches from the fact bound to
  its parent; the other conditions only filter. So a feed's tuples on a graph
  number at most the product, over its matches, of the most facts one fact
  reaches along that match's tree condition: for a predecessor walk, one;
  for a successor walk, the fan-out of that role. No product of two
  independent fan-outs from the givens multiplies in. Not proved: the
  semantic bound needs a counting lemma over `evalMatches` that the project
  does not have, and the issue asked for it only if it is straightforward.
* *Need-based deferral is positional deferral on a chain* (the #156 claim,
  "positional deferral in canonical order implies need-based deferral"). On a
  chain, the matches of a level that a unit needs (`needed`) are exactly the
  matches before it, since each joins the one before it, and the units that
  need a match are exactly the ones after it; an existential condition names
  only its host, so what it depends on is its host and what the host needs.
  So the cut at what a condition depends on (`Cut`) holds the same matches
  as the feed so far, and `dependentFeeds` cuts every excluding feed where
  `buildFeeds` does. Checked, not proved: `dependentFeeds s = buildFeeds s`
  on every chain vector (`checkChainCases`, `Vectors.lean`), and on 2,000
  random chains apart (13,908 feeds) through the port, with
  `canonFeedsOf` equal to `writtenFeedsOf` and every one bridged:
  `cd ports/typescript && npx tsx ../../scripts/measure-tiers/random-chains.mts 2000 7`. A proof
  needs `Cut.feed` on a chain to be the feed so far, through the states of
  earlier conditions of one unit (`priorMatches`, `holdersOf`); that is over
  the 150 lines budgeted.

**Additions to the clauses as the issue states them.** The path condition
comes first: needed by the proof that a chain is in canonical order
(`inCanonOrder_chain`); no input is known on which feeds differ without it
(the first draft claimed otherwise; review found the feeds agree on
`path-not-first` and on a path-last variant with positives, negatives and a
child). It is kept as a proof-only clause, free in jinaga.js, whose parser
requires it, for a later stage to try to remove. And an existential condition
has a match: an empty one on a match after the first is hosted, in canonical
order, at the first, and the feeds differ (`empty-existential`). Each is
caught by a named vector.

**Not every feed is a chain.** An excluding feed forks at its condition's
host, and a child's level at the unknown it joins (`child-joins-earlier`:
`g ← a ← b [!d]` with a child `c → a` has the feed `{a, b, c}`).

**A condition on a given is never in T1.** The check reads the specification
after `reduceGivenConditions`: the moved conditions still name the given, not
the gate they are written on, and the first match still joins the given.
Stage T3 must deal with that; T1 refuses it (`given-condition`,
`given-condition-alone`).

**Mutants, each caught by a named vector** (`chainMutants`, `Vectors.lean`,
and again in `run-chain-vectors.ts`): a child's first match may join a given
(`child-joins-given`); a match may join any earlier match of its level
(`names-earlier`); the path condition may come after an existential condition
(`path-not-first`); no limit on existential conditions (`two-negatives`,
`negative-and-positive`); clause 3 counts only negative conditions, as the
issue's text says (`negative-and-positive`); an existential condition may be
empty (`empty-existential`); a child joins the last match of the level
enclosing it, variant B (`child-joins-earlier`); checked before the givens'
conditions are reduced (`given-condition`, `given-condition-alone`).

**Measured** (`scripts/measure-tiers/run.sh`, `docs/tiers.md`): T1 accepts
273 of the 362 specifications jinaga.js's test suite builds that `buildFeeds`
accepts, 57 of 75 in jinaga.net's tests, 22 of 29 in the docs, and 195 of
492 in this repository's vectors before `vectors/chain/`; on none of them do
the feeds cut as written differ from the canonical ones, and none has a
product feed.

### The second tier: polar chains (jinaga-spec#165, T2, 2026-12-08)

**What it is.** A polar chain (`Specification.PolarChain`, `isPolarChain`)
is a chain whose matches may each carry one positive and one negative
existential condition, in either order (clause 3'). The check is T1's with
clause 3 a parameter (`chainErrorsBy`), so T1 and T2 share one definition
and one proof of `_iff`. Stage plan, decisions and numbers: `docs/tiers.md`.

**Proved.** `polarChain_tier`, `polarChain_tier_renamed`: an apart polar
chain has joined feeds and, cut as written, the replicator's feeds, key for
key; in fact `canonFeeds s = buildFeeds s`, with no normalization. Two facts
carry it. `Specification.inCanonOrder_chainBy`: in canonical order a polar
chain is as written with each match's positive condition moved after its
negative one (`arrange` sorts negative first; `repeatKey_flag`: a positive
and a negative condition never collapse into one). And
`buildFeeds_positivesLast`, for every specification: the written cut lifts
each positive condition into its host's level wherever it is written, so
moving positive conditions last, at every depth, keeps every feed. T1 is
inside T2 (`Specification.Chain.polar`, `isChain_polar`); `chain_tier` is
now a corollary.

**Rejected: any number of positive conditions** (the issue's T2 row). With
two positive conditions on a match the written cut follows their written
order and canonical order sorts them by their structure under the
canonical labelling; when either holds a negative condition the feeds
differ (`two-positives-sorted`: inner negatives `Untag` and `Del`, written
`Untag` first), and a repeated one collapses in canonical order only
(`two-positives-repeated`, `two-positives-repeated-inner`). An earlier draft
offered a repeat as the tie-break evidence; review found it was a collapse,
and supplied the distinct-type case. Making that client-computable needs T5's
ordering. No corpus writes two positive conditions on one match: all that
T2 adds (five reads in jinaga.js, none in jinaga.net or the docs) have one
positive beside one negative.

**Argued, not proved: the cost of a positive condition.** It is a filter
(`∃`) that a feed carries as joins: its level is lifted into every feed that
holds its host, hung from the host, so a feed's tuples multiply by the
witnesses one host fact has, and the feed forks at the host. It adds no feed
of its own; each negative condition inside it adds two. Measured with the
port: jinaga.js's Account/Mirror/Freeze read goes from 2 feeds of 3 matches
to 4 feeds of 12 with its positive condition.

**Mutants, each caught by a named vector** (`polarMutants`, `Vectors.lean`,
and in `run-chain-vectors.ts`): T1's clause 3; no limit on existential
conditions; any number of positive conditions; any number of negative
conditions; the negative condition must come first; the positive must come
first; counting the negative conditions a positive one lifts into the level.

**Measured**: T2 accepts 278 of 362 in jinaga.js (T1 273), 57 of 75 in
jinaga.net's tests and 22 of 29 in the docs (both as T1), 215 of 522 in the
vectors; no feed differs and none is a product.

### The third tier: a condition on a given, through a gate (jinaga-spec#165, T3, 2026-12-08)

**What it is.** `gateGivenConditions` (`JinagaSpec/Gate.lean`) reduces the
conditions on the givens onto the gate `x: T [x = g, …]`
(`reduceGivenConditions`) and names the gate wherever the specification
named the given `g` it is bound to: in the moved conditions, the matches and
the projection, child specifications included. The third tier is the chain
rule through the gate (`ConditionedSpecification.GateChain`,
`gateChainErrors`, `isGateChain_iff`). The stage, the decision and the
expression record are in `docs/tiers.md`.

**Found: the reduction's two names for one fact make a product that is not
there.** After `reduceGivenConditions`, `x` and `g` name one fact, but `g`
is a given, and a given joins nothing (`edgesAmong`). So the gate and the
first match, each joined only to `g`, are not `Linked`: `isBridged` of the
reduction is false on every vector with a condition on a given and on 8 of
the 10 such jinaga.js specifications that `buildFeeds` accepts, while the
feeds' keys, on forms that merge the alias, are those of the gated
specification, which is `Bridged`. A checker of the reduction refuses what
the gate accepts, for a redundancy and not a product.

**Proved** (`Proofs/Gate.lean`): `read_gateGivenConditions` (the gate reads
the rows the conditioned specification reads, `Specification.read`, with the
hypotheses of `read_reduceGivenConditions` and no other; through
`read_gate_eq_reduce` and `evalMatches_subst`), `gate_tier` (T1's
`chain_tier_renamed` on the gated specification, from one Bool check a
client runs, `inGateTier`: every descendant well formed, givens named once,
renamed apart a chain), `gateChain_of_chain` (`Chain ⊆ T3`),
`gate_binds_given` (the gate has no fan-out: each solution binds it to the
given's fact).

**Checked, not proved**: child specifications' results through the gate are
the reduction's (`readsOf`, at every prefix of each case's graph); the gate
keeps the reduction's feed keys (every gate vector, `keysAsReduced`, and all
17 specifications with a condition on a given that `buildFeeds` accepts in
jinaga.js's suite and the vectors).

**Rejected**: teaching `isLinked`/`Bridged` that `x = g` is a join (the
statement is false with today's `Bridged` on the simplest case, and holds
only after redefining `Linked`, a core definition); the issue's exemption of
the gate from clause 1 for the match after it (taken literally it admits
nothing, since clause 2 still sees the moved conditions name the given;
with the moved conditions substituted, its feeds are a product to today's
`Linked`, which cannot see the alias); and, for now, folding the
substitution into `reduceGivenConditions` (it would change the inverse
vectors jinaga.js and Jinaga.NET pin, for no change in any read or feed key).
Each rejected design is a mutant caught by a named vector (`gateMutants`).

**jinaga.js.** Its `buildFeeds` drops a given's conditions, so no feed
carries the facts they read (jinaga/jinaga.js#449, open). The gate closes
that only when the matches hang from the conditioned given: on the gated
`given-condition` the same `buildFeeds` gives a second feed that carries the
`Close` facts (checked with the conformance probe's `feeds`). On #449's own
example and `inverse/given-condition-gained`, the condition is on a given no
match uses; through the gate the specification is disconnected, jinaga.js's
`buildFeeds` throws, and `gateChainErrors` refuses it (`joinsBefore`),
consistent with refusing a disconnected feed (jinaga-spec#55). Recorded
only; not filed, since #449 exists. jinaga/jinaga.js#478 (a
zero-role path condition dropped from a skeleton) may bear on the gate's
`x = g` once jinaga.js builds feeds through it; not checked.

**Measured** (`docs/tiers.md`): T3 accepts 281 of the 362 jinaga.js
specifications `buildFeeds` accepts (T1: 273): +8, all one-match existence
checks on the given (`given [cond] {} => given`), of the 10 with a condition
on a given; a chain after the gate appears only in this repository's vectors; nothing more in jinaga.net's tests or the docs, which have no
condition on a given; no feed difference, no product.

### The fourth tier: context chains (jinaga-spec#165, T4, 2026-12-08)

**What it is.** A context chain (`Specification.ContextChain`,
`isContextChain`, `JinagaSpec/ContextChain.lean`) is a chain whose first
match of each level may also join the level's context: the givens, for a
child the enclosing unknowns, for an existential condition its host and the
context of the host's level. Its path conditions may be written in any order,
none twice. `contextChainErrors` locates each refusal, with the clauses of
`ChainClause`; `contextChainErrors_nil_iff` proves it decides the predicate.
A match may carry one existential condition of each polarity, T2's clause 3'
(T4 contains T2). The normalization is `Specification.sortPaths`: each
match's path conditions written first, sorted by `pathSortKey` (the other
end's place in the context, then the roles), then its negative existential
condition, then its positive one. The decisions and the expression record are
in `docs/tiers.md`.

**Proved** (`Proofs/ContextChain.lean`, `Proofs/ContextChainFeeds.lean`), of
every context chain apart:

* `canonBy_contextChain`: in canonical order, whatever the labelling, it is
  its path conditions sorted. Each level's order is as written
  (`levelOrder_ctx`, through T1's `greedy_chain`: only the first match is
  joined to the context), no path condition reaches a later match, so each is
  homed where it is written (`homed_backward`), `arrange` sorts it there
  (`arrange_ctx`), and each existential condition is hosted where it is
  written (`ctx_hostOf`), the negative one first.
* `contextChain_canonFeeds`: `canonFeeds s = buildFeeds s.sortPaths`, through
  `Specification.inCanonOrder_contextChain`; the sort is idempotent and
  leaves nothing to collapse (a positive and a negative condition never
  share a repeat key, `repeatKey_flag`).
* `contextChain_bridged`: no feed is a product. The walk is proved once for
  `Hangs`, a level each of whose matches has a path condition joining the
  match before it, each of its existential conditions with a level that hangs
  from it, which every context chain is (`LevelBy.hangs`). Since T5,
  `contextChain_bridged` is `contextChainBy_linked` of `s.sortPaths`, and
  `contextChain_hookedFeeds` is `contextChainBy_hooked` of it.
* `contextChain_tier`, `contextChain_tier_renamed`: both, from the Bool checks.
* `Specification.ChainBy.contextChain`, `Specification.ChainBy.sortPaths`: a
  chain or polar chain is a context chain, and sorted it is as written with
  its positive conditions last. The first and second tiers' theorems
  (`Proofs/ChainFeeds.lean`) are corollaries of these: one canonical-order
  argument and one walk serve all three tiers.

**Argued, not proved.** An extra join adds no fan-out: every match is hung
from an earlier one, and a join to the context is a further conjunct between
labels already bound, so it only filters (`docs/tiers.md`).

**Rejected: any match may join the context (V2).** It accepts 9 more
specifications in jinaga.js's tests and 3 in jinaga.net's, and the feeds of
the sorted specification are not the canonical ones on jinaga.js
`connectedDescendantsSpec.ts`, "J! ordered to reach c through x" (the same
specification as jinaga.net `FeedBuilderTest.cs:336`) and on the vector
`documents-of-one-author`: a later match joined to the context is a second
way into the level, and the canonical order may start from it.

**Kept out of scope: the key gate.** An existential condition whose match
joins another match of its host's level. On `key-gate` the sorted feeds are
the canonical ones all the same, so the exclusion is a choice of scope.

**Found: the keys do not read the order of path conditions.** Cut as written
without the sort, the feeds of `two-givens`, `unread` and
`child-joins-context` differ from the canonical ones in their text, and on no
measured specification in their keys. The theorem states the stronger
equality, which needs the sort.

**Mutants**, each caught by a vector (`contextChainMutants`, `Vectors.lean`,
and `run-context-chain-vectors.ts`): a later match may join the context
(`later-match-joins-the-context`, `documents-of-one-author`); the key gate
(`key-gate`); a path condition written twice (`repeated-path`); T1's path
first (`path-after-existential`), one path condition (`two-givens` and
three more), and existential conditions joined to their host only (`unread`,
`path-after-existential`); a child joins only its targets
(`child-joins-context`); no limit on existential conditions
(`two-negatives`); T1's clause 3, at most one existential condition
(`unread-and-reacted`, `polar-reused-label`). `polar-reused-label`, a context
chain not apart, is the negative vector for `Specification.Apart`: its feeds
are not the canonical ones until renamed apart.

**Found: phase-0's classifier mislabels `inverse/random-5.json`.** Its last
match `u3` has two path conditions, both to the match before it `u2`
(`u3 = u2->y->x` and `u3 = u2`). Phase-0 "extra" flags every path condition
after a match's first that does not reach the context as a "second join
within the level / key gate", including one to the same match. Clause 1 of
`isContextChain` allows it: the second path condition joins only the match
before, so the level is still a chain, and the extra join only filters. It is
not a key-gate shape (it has no existential condition), and the theorems
cover it: sorted and cut as written, its feeds are the canonical ones, with no
product feed.

**Measured** (`scripts/measure-tiers/run.sh`, jinaga.js `df939e5`, jinaga.net
`7f2d1cd`), T4 containing T2: T4 accepts 307 of the 362 specifications
jinaga.js's test suite builds that `buildFeeds` accepts (T2: 278, T1: 273),
61 of 75 in jinaga.net's tests (57), 27 of 29 in the docs (22), and 268 of
536 in this repository's vectors (T2: 215). Every specification T2 accepts,
T4 accepts. On every one, the sorted specification's feeds cut as written are
the canonical ones, and none has a product feed.

### The fifth tier: several conditions on a match (jinaga-spec#165, T5, 2026-12-09)

**What it is.** T4 without clause 3 (`Specification.ContextChainBy true`,
`isContextChainBy true`): any number of existential conditions on a match,
either polarity, in any order. Feeds are cut as written, with no sort.
Decisions, measurements and the hypothesis table are in `docs/tiers.md`.

**Proved** (`Proofs/ContextChain.lean`, `Proofs/ContextChainFeeds.lean`,
`Proofs/SeveralConditions.lean`): the check decides the predicate
(`contextChainErrorsBy_nil_iff`, for either tier; T4's is its `false` case,
since `Specification.ContextChain` is now defined as `ContextChainBy false`);
T4 is inside T5
(`Specification.ContextChain.several`); no feed cut as written is a product,
in any writing (`contextChainBy_linked`); no level is a product
(`contextChainBy_productFree`); every match at every depth is rooted
(`contextChainBy_rooted`), so the feeds cover the read
(`contextChainBy_cover`, from `feeds_cover`), and they defer by `feeds_defer`,
which needs no tier hypothesis; `contextChains_tier` and `contextChains_tier_renamed` collect
them from the checks.

**Rejected: a client-computable sort of the conditions, proved to give the
canonical feeds.** The user's first decision for T5 was to change
`condSortKey` to compare a recursive structural key before the rank, and
prove that the written cut of the sorted specification is canonical. Measured
with the port before proving (the sort as `sortPaths` would apply it, against
canonical feeds computed with the same changed key): on alias-free random T5
specifications (373) and on every corpus specification (T4 662, T5 79), the
readKey sets agreed; with a roleless join inside a condition (850 random
specifications) they differed on 217 (242 as lists). Rerun with the port's own
`sortPaths` and `canonFeedsOf`, both with the changed key (4 seeds of 300):
no difference alias-free (274), 140 of 533 with a roleless join in a
condition, and none on the corpora. The smallest:
`(g: G) { a: A [ a->g: G = g, !E { x: X [ x->a: A = a ] }, !E { x2: X [ x2->a: A = a ]  y: X [ y = x2 ] } ] } => a`
has 2 feeds cut as written in sorted order against 3 canonical: the canonical
order merges the alias `y` into `x2` (`repeatKey`, `mergeTarget`) and then
sees two conditions of one shape, while the client's sort sees two of
different shapes. The user then widened the scope: T5 accepts that the order
of conditions changes the feeds, and proves what holds for every order.
`condSortKey` was not changed, so the probe that changed it is not
committed: its counts come from a scratch patch of the port's key and from
the random generator before `scripts/measure-tiers/random.mts` (whose
seeds converged), and are an indication, not a reproducible figure. What
stands on its own is the counterexample, kept as the vector
`alias-in-condition`.

**Found: the written cut makes the feeds depend on the order of a match's
negative conditions.** Each excluding feed is cut at the feed so far, which
carries the negative conditions written before it as filters: `two-negatives`
(`a [!E {Close}, !E {Lock}]`) has `{a, Close}` and `{a [!Close], Lock}`
written one way, `{a, Lock}` and `{a [!Lock], Close}` the other. Of jinaga.js's
test suite, 5 of the 9 specifications T5 adds have readKey sets that change
with the order (at most 2 sets); 30 of 57 in the vectors (at most 120); 109
of 263 random alias-free ones and 236 of 500 with roleless joins (at most 18
and 24; `scripts/measure-tiers/order.mts`, seeds 31 to 34). No T4
specification's set changes. jinaga.js's `buildFeeds` does the same:
the jinaga-conformance probe (`probe.mts feeds`, jinaga.js `df939e5`) on
`two-negatives` written both ways gives `{a, Close}`, `{a [!Close], Lock}`
and the read itself, against `{a, Lock}`, `{a [!Lock], Close}` and the read.
Cutting each excluding feed at what its
condition depends on (`dependentFeeds`) gave one set for every writing of
every specification measured. Some writing asks for more distinct keys than
the canonical feeds on 1 jinaga.js specification, 14 vectors and 173 random
ones, and some for fewer on 2 vectors, 5 hand-built and 106 random ones: the
canonical order is not the cheapest.

**Found: distribution can decide two writings of one read differently.**
`Policy.shares` and `Policy.distributes` read a request only through its
readKeys (`Policy.shares_readKeys`), which are those of its feeds cut as
written, so two writings with different readKey sets can be decided
differently; reordering conditions is not a generator of `SameRead`, and
cannot be under the written cut. Against a rule's established feeds (every
writing of its share specification, `Rule.established`) no writing was
refused but those of the two ill-typed joins below, measured (192 random
specifications with varying readKeys checked, 153 with more than 6
existential conditions not). Against a rule's feeds as it is written, as
jinaga.js's DistributionEngine builds them, every T5 specification whose
readKeys vary has a writing that is refused (345 random, 5 jinaga.js, 30
vectors, 29 hand-built). JinagaSpec has no model
of DistributionEngine's skeleton matching; this is measured with the port's
readKeys, not with jinaga.js. That jinaga.js's feeds differ between the
writings is confirmed (above); that its `DistributionEngine` refuses one of
them is not, since its skeleton comparison may match the feeds of another
writing.

**Found, not pursued: an ill-typed roleless join.** Two specifications,
found at random and kept in `scripts/measure-tiers/t5-hand.jsonl`, whose plain positive conditions hold
a roleless join between matches of different types (`x3: A` joined to
`t0: T`) have a writing that `Rule.established` does not cover: `Rule.writings` writes plain conditions in
one place, and collapsing such a read depends on their order. Retyped (the
last two lines of that file), every writing asks for the same keys, and is
covered. Such a join matches no fact.

**Mutants** (`severalMutants`, `Vectors.lean`, and
`run-context-chain-vectors.ts`), each caught by a vector, the three that
widen the tier where what they accept is a product: T4's clause 3 kept
(`two-negatives` and seven more); a condition's first match may join the
context instead of its host (`condition-joins-context`); a later match may
join the context instead of the match before it
(`later-match-joins-only-the-context`, `condition-level-product`); a
condition's level is not checked (`condition-joins-context`,
`condition-level-product`).

### The sixth tier: forks (jinaga-spec#165, T6, 2026-12-09)

**What it is.** T5 with clause 1 widened (`Specification.Forked`,
`isForked`): every later match of a level joins some match in scope that is
not a given (an earlier match of its level or, in an existential condition
or a child, a match of its context: the host, the host level's earlier
matches, the enclosing unknowns), any further path condition joins anything in scope, an existential
condition's first match joins its host and the condition may also name the
earlier matches of its host's level. Feeds are cut as written. Decisions,
measurements and the hypothesis table are in `docs/tiers.md`.

**Proved** (`Proofs/ContextChain.lean`, `Proofs/ContextChainFeeds.lean`,
`Proofs/Forks.lean`): the check decides the predicate for every `several`
and `forks` (`tierErrorsBy_nil_iff`, `isTierBy_iff`; `forkErrors_nil_iff`,
`isForked_iff`); a context chain is forked
(`Specification.ContextChainBy.forks`); no feed cut as written is a product
(`tierBy_linked`), no level is (`tierBy_productFree`), every match is rooted
(`tierBy_rooted`), so the feeds cover the read (`tierBy_cover`, from
`feeds_cover`); `forked_tier`, `forked_tier_renamed` collect them. T5's
theorems are one-line corollaries, their statements unchanged. The general
statement held: no case of R needed narrowing. A review then asked whether R
itself could be relaxed in conditions and children, where an earlier draft
asked every later match to join an earlier match of its own level; it could,
with no new hypothesis on any final theorem (decision 5 in `docs/tiers.md`).

**Found: the written cut can cost more than the dependent cut, and T6 does
not refuse it.** An excluding feed cut as written holds every match written
before its condition's host; on a fork, that includes branches the
condition does not name. `fork-excess-written-before` (the T6 probe's H1)
asks for an excluding feed of 4 matches where the cut at what the condition
depends on asks for 3, K one higher; written with the condition's branch
first (`fork-excess-written-after`, H2), the two agree. The user decided
against a cost gate: the excess is measured and documented as a cost worth
a warning. Measured (`docs/tiers.md`, T6): a written feed
costlier than its dependent cut in 3 of jinaga.js's 333 T6 specifications,
1 of jinaga.net's 71, none of the docs' and 13 of the vectors' 422; over
writings, in some writing of 234 of 826 random forked specifications (at
most 5 unknowns), in every writing of 61 of them (35 whose writings were all
enumerated, 26 sampled, the sample reordering matches too). The excess is not only a
fork's: in T5, a condition written after a negative condition that has a
nested negative is cut after the restoring feed, which carries the first
condition's match (`negative-beside-nested-negative`, feed sizes 4 against
2; `t5-hand.jsonl`'s `two-neg-inner-neg`; jinaga.js J161 and J162). Two
negative conditions with no nested negative have none (`two-negatives`). On every T4 specification measured there is
none.

**Decided: a later match in a condition or a child may join its context.**
A later match that joins only a match of its context, the host, the host
level's earlier matches or an enclosing unknown, and no match of its level,
is forked (`condition-later-joins-host`, `condition-later-joins-earlier`,
`child-later-joins-enclosing`): those matches are bound in the feed's
prefix, so neither the feed nor the level is a product. A later match that
joins only a given is refused at every depth: that is a product
(`fork-joins-given`, H3; `later-match-joins-only-the-context`,
`condition-level-product`). In fork mode a level's context is the givens and
its scope every match bound so far, so a later match's targets are every
match in scope and no given; `Hangs` lets a condition's level hang from
everything accumulated. The changed hypotheses are on internal lemmas only
(`ctxMatchesErrors_nil_iff`, `ctxConditionsErrors_nil_iff`,
`ctx_freeLabels`, each that the context lies in the scope).

**Beyond T6, by where the refusal is** (`forkKinds`,
`scripts/measure-tiers/measure.mts`; a specification can be refused in more
than one place): an existential condition's first match that does not join
its host (jinaga.js 18, jinaga.net's tests 1, docs 1, vectors 44); a
child's first match that joins none of its targets (6, 1, 1, 5); a
top-level later match that joins no match in scope, only givens (5, 2, 0,
110: H3's shape); and, in the vectors only, a top-level first match that
joins no given (12), a match with no path condition (4), a condition's
later match that joins no match in scope (2), and one each of a join and a
name out of scope.

**Found: not every refusal is a product.** Measured (`t6RefusedJoined` in
`measure.mts`, printed by `summarize.py`): of the specifications T6
refuses, 4 of jinaga.js's 29 (J92, J93, J98, J361), 1 of jinaga.net's 4
(`FeedBuilderTest.cs:389`), none of the docs' 2 and 28 of the vectors' 151
have every feed cut as written joined and no level a product. By place, in
the vectors: a condition's first match 12, a top-level later match 7 of
110 (V275 `feeds/documents-unless-linked`, a diamond closed by a later
match in a condition; V421, V428, V448, V451, and V349 and V354), a
top-level first match 5, a match with no path condition 4, a name out of
scope 1. These need more than `Hooked`, which asks each match to join a
label bound before it.

**Mutants** (`forkMutants`, `Vectors.lean` and
`run-context-chain-vectors.ts`), eight, each caught by a named vector. Four
widen the tier, three of them caught by a product: a later match may join a
given (`fork-joins-given`, `later-match-joins-only-the-context`,
`condition-level-product`); a condition's first match may join anything in
scope (`condition-joins-context`); a condition's level unchecked
(`condition-joins-context`, `condition-level-product`). The fourth, a path
condition written twice, is caught by `repeated-path`, which is not a
product: the canonical order collapses the repeat, so the feeds cut as
written would differ from it. The four that narrow it: T5's rule
(`fork-tree` and thirteen more); a later match joins its own level only, not
its context (`child-later-joins-enclosing`, `condition-later-joins-host`,
`condition-later-joins-earlier`); a condition names only its host and the
context (`fork-condition-names-earlier`, `key-gate`,
`condition-later-joins-earlier`); a later match makes no join beyond its
targets (`fork-later-joins-context`, `later-match-joins-the-context`,
`documents-of-one-author`).

### The dependent cut does not depend on the writing (jinaga-spec#156, T7, 2026-12-09)

**Proved.** For a read apart and any writing of it apart that reorders the
matches of every level and the conditions of every match, at every depth
(`Specification.Reorders`), each feed of `dependentFeeds` has a partner in
the other writing's: same givens, matches with the same unknowns and path
conditions, and the same existential conditions, each written again
(`dependentFeeds_reorders`). When every dependent feed of both is canonical,
the two reads' dependent feeds have the same keys, as a set
(`dependentReadKeys_reorders`). The relation is decided
(`Specification.isReorderOf_iff`), symmetric and transitive.

**What the statement does not say.** The feed lists are not equal, and not
claimed equal up to order or renaming: a writing walks its units in its own
order. Cover and linkage of the dependent cut are not proved: `Cover.lean`
and `tierBy_linked` are stated for `dep = false`. Cover is checked on every
feed vector. That the dependent cut's K is at most the written cut's, feed
by feed, is measured on every corpus, not proved. Neither cover, canonicity of every
dependent feed, nor joins of the dependent feeds of a forked read was proved
at T7; `check-feeds dependent` screened all three on 34,329 random writings apart
with no counterexample, and `docs/tiers.md` (T7, decisions) names the two
invariants of the walk a proof of cover needs. T8 has since proved cover,
T9 canonicity, and T12 theorem 5, which removed the screen. Neither cut delivers a
superset of the other's facts (`scripts/measure-tiers/deliver.mts`;
`docs/tiers.md`, "What each cut costs and delivers"): the written cut
carries an earlier condition into a later feed and so sends fewer facts
more often, but its feed for a condition after a restoration carries the
restored matches along and can send a fact the dependent cut withholds
(`a:Item[g=g][!E{y:A[item=a][!E{z:A[a=y]}]}][!E{x:A[item=a]}]`, where
written's `a y z x` sends a `z` that the dependent `a y z[!E x]` holds
back). A snapshot overstates the written cut's saving. That every dependent feed of a read apart is
canonical held on every apart writing in the vectors (55 of 55), and was a
hypothesis of the key statement, decided by `dependentCanonical`, until T9
proved it (`dependentFeeds_canonical`).

**The narrowest true statement, and why `place` is not needed.** The
statement allows reorderings only. Moving a condition to another match of
its level changes the dependent keys: `!E{x [x->h1, x->h2]}` written on `h1`
or on `h2`, where both join `a`, is cut at `h1`'s closure in one writing and
`h2`'s in the other (the feed vectors' `moved` writings,
`movedSameKeysUnplaced: false`). Under `Reorders` a condition keeps its
match, so the cut reads the same host in every writing and needs no
placement. Dropping apartness also breaks it: of 91 other orders the
vectors list, the 36 that put a match before one it names have other
dependent keys (`documents-of-one-author`, `documents-unless-linked`,
`hidden-comment-in-a-folder` and others). The 55 apart ones all keep them,
while 23 of those change keys cut as written; they include reorders of a
restoration's level and of a child specification's level.

**How it was proved.** No transitivity of `LevelRel` was needed. Each
writing's walk is written out: a level's feeds come from one unit after the
completions of the units before it (`mem_levelFeeds_dep`), and a unit's
excluding feed is its cut's base and the states of the conditions it
depends on (`mem_negFeeds_dep`, `unit_feed`). A writing again is
`Corr RM`: elements related one to one, then permuted. `Corr.transport`
moves a choice of states across, and `trips_prec` shows every condition a
condition depends on is walked before it. The base keeps exactly the blocks
of the units the unit needs (`keep_eq`), and those are the same in
every writing (`needed_corr_imp`). `DependentRel` reuses `PositivesLast`'s
`flattenConditions_eq` instead of restating it. 2,125 lines over six files.


### The dependent cut covers the read (jinaga-spec#165, T8, 2026-12-09)

**Proved.** A replica that holds what `dependentFeeds` delivers reads what
the replicator reads, child specifications included, under exactly
`feeds_cover`'s hypotheses (`dependentFeeds_cover`). Every dependent feed of
a tier apart is joined (`tierBy_dependent_linked`).

**How.** The cover proof was made one proof over the cut. It reads an
excluding feed in one place only: where the first condition that fails is
checked, and there it needs the feed to cover the condition (`CutCovers`).
`CutInv` asks that of a cut. The written cut has it trivially
(`cutInv_false`), so `feeds_cover` kept its statement. The dependent cut
has it because each cut keeps some of the feed so far (`Sub`), is scoped
from the givens, and has its condition scoped after it (`CutOK`). Scoping
is the substance: a kept unit uses no label of a dropped one, because a
label a match uses and does not declare is one it names freely, and
`needed` is closed under naming. Joins follow from the written cut's: a
scoped feed that keeps some of a hooked feed's matches is hooked.

**What it does not say.** That every dependent feed of a read apart is
canonical, which `dependentReadKeys_reorders` assumed. It was then screened
(`check-feeds dependent`, that alone), and T9 proved it. Nor cover of a read with an
unrooted match, which the written cut's theorem does not claim either; the
screen's generator never produced one, so the cover screen had nothing left
to check and was removed.

**Rejected.** Deriving the dependent cut's cover from the written cut's.
Neither cut delivers a superset of the other's facts: on seed 1's 150
specifications the dependent feeds deliver a fact the written ones do not on
44 of 1,041 graphs, and the reverse on 6, as `deliver.mts` found in T7. An
excluding feed that drops a match its condition does not need no longer
delivers that match's facts.

**Not fit to switch yet.** Cover and joins are what a replica needs to
read; the replicator also needs theorem 5 (each dependent feed has the key
of a feed a rule's writing writes), canonicity, and deferral, page, nodup
and renaming for the dependent cut. T8 proved none of them. T9 to T12 have
since proved all but relabel and legal, and T12's theorem 5 gives a
writing apart that reorders the read, not one a rule's feeds are cut from
(T12 below). Switching `buildFeeds`
would change `Specification.feeds`, `Proof.feeds`, `readKeys` and so
`Policy.shares`/`distributes`, not the rule side (`writtenFeeds` is its own
definition). The full list is in `docs/tiers.md`, T8.

**Mutants.** None of the eleven dependent mutants breaks cover on any feed
vector or on the random screen; they are caught by the key, reordering and
written-keys statements, as in T7. No mutant tests the cover theorem.

### The dependent cut is canonical, and binds each label once (jinaga-spec#165, T9, 2026-12-10)

**Proved.** Every dependent feed of a read apart is canonical
(`dependentFeeds_canonical`), so `dependentReadKeys_reorders` holds of every
two reads apart that reorder one another, with no canonicity hypothesis.
Every dependent feed binds each of its labels once (`dependentFeeds_nodup`,
under `buildFeeds_nodup`'s hypotheses). Renamed first, as a port builds its
feeds: `dependentFeeds_nodup_renamed`, `dependentFeeds_cover_renamed` and
`dependentFeeds_canonical_renamed`.

**How.** A canonical feed declares each label once at any depth, none a
given, and is scoped. T8's partner gives scope. The rest is a walk
invariant, `Deep`: `Hygiene` read over every label the feed so far declares
(`declaredMatches`), not only its own matches' labels. The within lemmas of
T7's walk were generalized from `names` to `declaredMatches`, and `Deep`
is carried through `excluding_partner` and `walk_partner`, beside the
partner. A dependent feed declares no more than its written partner, since
`Sub` now keeps existential conditions in order (`Sub.declared`).

**Found.** T8's cut invariant carried `RootedMatches` of each segment and
its scoping lemmas assumed it, but no step read it. It was removed from
`LevelCtx`, `CutInv.next`, `walk_cover`, `feedsBy_cover` and
`cut_partner`. Canonicity therefore needs no rootedness; cover still
assumes it, as `feeds_cover` does.

**Not proved at T9, and screened.** Theorem 5, deferral (in the dependency
form `violationsOn true` checks) and the page. `check-feeds dependent` then
screened those three on random specifications renamed apart and random
graphs: seeds 1 to 4 of 60 specifications, 4,896 dependent feeds, theorem 5
on 60 specifications without children, no failure, and no flag from the
positional deferral check. The screen alone catches three of the eleven
dependent mutants on seed 1 (`check-feeds dependent-mutants 1 60`). Deferral's proof needs the converse of
`CutCovers` (a tuple of the cut passes the conditions of each needed match
whose states it keeps); the page needs the matches a cut keeps closed under
the cuts of their own conditions. See `docs/tiers.md`, T9. T10 has since
proved deferral, T11 the page and T12 theorem 5, and each came off
`check-feeds dependent`, which T12 removed.

**The reordering generator (#155).** T9 proves the key statement for every
read apart, which is what `ReadStep.reorder` would need of the dependent
cut. It is still not added: `SameRead.readKeys` reads `Specification.readKeys`,
the written cut, whose keys a reordering changes on 23 of the vectors' 55
apart reorderings. It matters only after a switch, and would then also need
reorders to commute with `collapse` and `withDistinctLabels`.

### The dependent cut defers what depends on an excluded entity (jinaga-spec#165, T10, 2026-12-10)

**Proved.** Deferral in its dependency form (`dependentFeeds_defer`, under
`feeds_defer`'s hypotheses, any graph and environment): a dependent feed
that binds a label of a top-level match `x` needing `m`, directly or
through others, sends only tuples that pass each of `m`'s negative
conditions. Renamed first: `dependentFeeds_defer_renamed`. And
`feeds_defer`'s positional statement for a hosted read
(`dependentFeeds_defer_hosted`: every descendant `Hosted`, decided by
`isHostedDeep`, each existential condition's first match joining the match
it is written on) when the environment binds no label but the givens,
which the givens' binding does (`bindGivens_none`); renamed first,
`dependentFeeds_defer_hosted_renamed`. A tier's read is hosted
(`tierBy_hosted`), so `dependentFeeds_defer_tier` is a one-line corollary.

**How.** T9 expected to need the converse of `CutCovers`. It did not: a
unit's block (`unitComp`, what the walk hands on for the unit) holds each
condition's state, a filter or the condition's level with one of its own
negative conditions' levels, so a tuple at which the block holds passes the
condition (`passes_of_block`). What is left is syntactic: every dependent
feed keeps, as a `Sub`, the block of every match that a match whose labels
it binds needs, or whose own labels it binds (`walk_closed`). An excluding
feed is its context, then the blocks of the units its unit needs, then
what the unit declares (`excluding_prefix`), and `needed` is closed under
needing within the matches before the unit (`needs_closed`). T9's
`cut_partner` gives the scope and nodup that turn a tuple of the feed
into `Sat` of each block. For the positional form: a feed that binds a
label of `m`'s level keeps `m`'s block (`dependentFeeds_keeps`); one that
binds none leaves them all unbound, the environment binding only givens,
and in a hosted read each condition's first match joins one of them, so
the condition has no witness. This is the reviewer's argument, first
stated for the tiers; the second review saw that the proof reads only
hosting, and the hypothesis was narrowed to it.

**Found: positional deferral is false of the dependent cut for a read that
is not hosted.** Vector `dependent-positional-deferral`: given a group, a
folder `a` of it, a document `d` of the folder excluded by an archive of
the folder, and a tag `t` of the folder excluded by its own removal. The
dependent excluding feed at the removal is `{a, t, x}`: the tag does not
need the document, so the cut drops it, and on a graph with the folder
archived the feed sends the tag. `feeds_defer`'s statement fails with
`env` binding the givens only. `buildFeeds`'s feed `{a, d, t, x}` holds the
document's filter and passes. The read is not hosted: the archive's first
match `z` joins the folder, not its host `d`; it is in no tier either. A
read can be hosted and in no tier: `dependent-positional-deferral-hosted`,
a group's folders unless archived and the group's tags unless removed, the
tag joining only the given, meets the statement.

**Found: hosted, only with the givens bound.** Vector
`dependent-positional-deferral-bound`: the same read with the archive
written on the document (`z->document = d`), which is hosted and forked.
With `env` binding `d` to the archived document too, the feed `{a, t, x}`
reads `d` from the environment and fails the archive. A replicator binds
only a read's givens, so the hypothesis is the ordinary case. `check-feeds
mutants` asserts the three vectors (`positionalMisses`, each with the labels
its environment binds besides the givens).

**The tiers.** T4 and T5: an unproved argument claims the positional
statement for any environment. A later match of a level joins only the one
before it, so each match after `m` in its level needs `m`, and a child
specification's feeds keep the parent's feed, `m` included, as their
context. The reviewer checked a T4 read whose child `t` joins `a`, with `d`
bound: the child's feed is `[a, d, t]`, and the statement holds. With only
the givens bound, `dependentFeeds_defer_tier` covers these tiers. T6, givens
bound: proved; before the proof the reviewer's targeted generator found no
failure in 7,912 graphs over 1,978 forked reads with the risky pair, and
with joins that leave the tiers found 846 in 22,240 graphs (both reproduced
on the branch). T6 with `m` bound, and reads that are not hosted: false, as
above. `canonFeeds_defer` and `feeds_defer_renamed`, the theorems that use
`feeds_defer`, are stated for any environment; for a hosted read bound by
its givens their dependent restatement is `dependentFeeds_defer_hosted`,
and nothing is lost there. Outside that case a switch keeps only the
dependency form.

**Renaming.** The renamed forms take hosting (or the tier) of the renamed
read. That `withDistinctLabels` preserves it is not proved; `isHostedDeep`
agrees before and after renaming on every feed case (`check-feeds
mutants`), and the TypeScript T6 runner checks `isForked` before renaming.
This is a gap once reads switch to the dependent cut.

**A weaker check gated the feed mutants.** `caughtOn` and
`canonCaseCatches` caught `buildFeeds`' mutants with `violationsOn false`,
which asks a tuple to bind `m`'s prefix, a weaker statement than
`feeds_defer`. They now use `positionalHolds`, the theorem's conclusion,
and every mutant is still caught.

**Not proved at T10.** Theorem 5: no shorter route was found than the simulation
planned above; T7's `LevelRel` relates a read's dependent feeds across
writings, not a dependent feed to a written one, and T9's
`cut_partner` gives a written feed the dependent one keeps part of,
not one of the same key. The page: the filter step transfers through T8's
`restrict`, but an excluding feed's own filters need their cuts inside its
cut. Of the two closures that needs, `needed` closed under needing is
`needs_closed`; that a cut keeps the matches each condition it keeps
depends on (`priorMatches` closed under its entries) was not proved, nor the
walk invariant assembling them (see `docs/tiers.md`, T10). Relabel and
legal were not attempted. Theorem 5 and the page stayed on `check-feeds
dependent`; deferral came off it. T11 has since proved the page and taken
it off the screen; T12 has since proved theorem 5, through `LevelRel`, and
removed the screen.

**Closure (a) is needed.** A cut that keeps, for a condition, only the
state of the match it is written in, not of every match enclosing it
(dependent mutant `keepsEnclosing := false`), fails the page on a T4
context chain (vector `dependent-page-enclosing`): with the X and without
the Y, the X's excluding feed no longer filters on the A's zap. It fails
only on a replica between the feeds' facts and the whole graph, and the
screen checked only those two, so it had a blind spot. It now also checks
each drop-one replica, the whole graph without a fact the feeds do not
deliver and its successors (`pageExtras`), in the screen and on every
vector. The vector's page assertion is in `check-feeds mutants` only: the
TypeScript port checks cover, not the page.

**Theorem 5 with children.** The screen now checks theorem 5 on reads with
child specifications, through the writings of each chain of child
specifications alone (`chainWrittenKeys`). Its equality with `writtenKeys`
is checked (every feed vector; 94 reads with children of `dependent 8
60`), not proved.

**A targeted search, a screen and not a proof.** A search outside the
repository (its scripts are not in it; the drop-one replicas, the mutant
and `chainWrittenKeys` moved into `CheckFeeds.lean`), about 150,000 reads,
measured: the page held over 39,854 graphs in T5, 190,894 in T6 and 34,052
outside the tiers; theorem 5 held over 2,035 risky reads in T5, 11,415 in
T6 and 9,569 outside the tiers (`chainWrittenKeys` matched `writtenKeys` on
382 reads); in T4 the dependent cut never differed from the cut as written
(15,335 reads). Its generators detect failures: the closure mutant failed 8
times, the theorem-5 mutants 26, 144, 88, 163 and 2 times. Blind spots: the
"top-only" mutant was not caught, and reads were capped at about 10 to 14
declared matches.

### The dependent cut's page (jinaga-spec#165, T11, 2026-12-10)

**Proved.** `dependentFeeds_local` (`Proofs/DependentPage.lean`): a replica
holding what the dependent feeds of the renamed read deliver finds, for
each dependent feed, the solutions the replicator finds, under
`feeds_local`'s hypotheses and no other; `dependentFeeds_local_distinct`
for a read whose descendants declare each label once, not renamed.

**The route.** `Backs Out A F` says each filter of `F`, after `A`, has an
excluding feed `C ++ N` among `Out` whose cut `C` keeps only what comes
before the filter (`Sub`). `eval_backs` turns that into the page: a
witness on the replicator extends the tuple's restriction to `C`
(`restrict`) to a tuple of `C ++ N`, which binds only facts the replica
holds. That each dependent feed's filters are backed (`excluding_backs`,
`walk_backs`, through the mutual `unit_backs` and `blocks_backs`) takes
the two closures T10 named: a condition a cut keeps depends on no match
the cut drops (`around_closed`, `trips_closed`), and what a needed unit
needs is needed (`needed_trans`).

**The screen lost nothing.** The page came off `check-feeds dependent`,
which then screened theorem 5 only, until T12 removed it. On `dependent-mutants 1 60` the mutant
counts were the same with and without the page. The vector
`dependent-page-enclosing` and its mutant stay in `check-feeds mutants`.

### Theorem 5 for the dependent cut (jinaga-spec#165, T12, 2026-12-10)

**Proved.** `dependentFeeds_written` (`Proofs/DependentWritten.lean`): for a
read apart, every dependent feed has the read key of a feed cut as written
(`Specification.writtenFeeds`) of some writing `w` of the read
(`s.Reorders w`), itself apart. The writing is the proof's choice; a
rule's feeds come only from the writings `writings` enumerates and
`isFeedable` keeps. `dependentFeeds_written_renamed` is the same for the
read renamed first. No hypothesis beyond `dependentFeeds_canonical`'s.

**The route.** Not the simulation planned above. The writing puts before
the condition only what it depends on (`focusL`, `focusU`,
`Proofs/DependentFocus.lean`): at the condition's level and at each
enclosing restoration's, the unit's needed matches first, then the unit,
then the rest (`neededFirst`); inside the unit, at each depth, the holding
condition first, and the condition first among its match's negative
conditions. There the excluding feed is the same whichever cut makes it
(`exclusions_written`). Elsewhere, T7's `LevelRel` walk relates the read's
dependent feeds to the writing's (`level_written`, `projection_written`),
and `readKey_levelRel`, with both feeds canonical, gives the key.

**The screen is removed** (jinaga-spec#106), with `chainWrittenKeys`. It
checked theorem 5 only. Its last run, seeds 1 to 4: 4,896 dependent feeds,
theorem 5 on 113 reads, no failure. It caught five of the twelve dependent
mutants; the vectors catch all twelve and stay in `check-feeds mutants`.
The theorem quantifies over every writing (`Reorders`), and the screen
checked the enumerated writings (`writtenKeys`): that the enumeration
loses no feed up to key is jinaga-spec#145's open claim, no longer checked
at random, still exercised on every feed vector.

**Rejected: "a rule that shares the read establishes each dependent
feed".** It does not follow from theorem 5, and it is false for some reads
apart. Vector `dependent-unestablished-writing` (`check-feeds mutants`
asserts it): the dependent feed {t, d} is joined, and theorem 5's writing
puts the task first; but every writing that puts the task first has the
product feed {t, f}, so `isFeedable` drops it, and the rule's writing feeds
have no feed of that key. They have every feed `buildFeeds` cuts. Found by
an independent review on genFeedSpec seed 9, then reduced. See "Open
claims".

**Still open.** That the rule sharing a read whose dependent feeds are all
joined establishes each of them ("Open claims"). T12 left it open for
today's rule side; T13 has since proved it for a candidate rule side cut
from the rule's own dependent cut (below). Relabel and legal
(`buildFeeds_relabel`/`_legal` for the dependent cut): theorem 5 relates
feeds of two writings by key, not the feeds of a renamed read to the
renamed feeds, so it does not give them. That `withDistinctLabels`
preserves `Hosted`. jinaga-spec#155.

### The rule side, cut from the rule's own dependent cut (jinaga-spec#165, T13, 2026-12-10)

**Proved.** `Rule.dependentShares_read` (`Proofs/DependentRule.lean`): for
a rule whose share collapses to the read's, every joined, canonical feed of
the read's dependent cut is shared by the rule's dependent established
feeds (`Rule.dependentEstablished`, the rule's collapsed share cut with
`dependentFeeds`, each feed kept when `isJoined`).
`Rule.dependentShares_read_reorders` extends it to a rule whose share, fact,
field and hash projections dropped and collapsed, is the read's so dropped
and collapsed in another order, both well formed and the read's givens
named once, so the rule matches such a read with no writing enumerated. It
is stated of the collapsed forms: two forms as written can reorder each
other while their collapsed forms do not (`sibling-conditions-swapped-rule`); `Policy.dependentShares_read` lifts that to a policy; `Rule.dependentEstablished_spec` says nothing established is a
product; `Specification.dependentCut_reorders` gives each joined dependent feed of
a read a joined partner of the same key in a reordering's cut, so nothing is
enumerated. That needed joinedness to be the same for two feeds related as
a form reads them: `isJoined_levelRel` (`Proofs/Joined.lean`), from
`isConnected_iff`, which proves `isConnected`'s bounded search is graph
connectivity. `Specification.dependentCut_erase` proves the dependent cut
ignores fact, field and hash projections, the rule's and the read's. Nothing
switched: the pair (`Proof.dependentFeeds`, `Rule.dependentFeeds`) is a
candidate, and `Policy.shares` keeps today's meaning.

**`dependent-unestablished-writing` is established** under the candidate:
`check-feeds mutants` asserts that `R.dependentShares` holds of each joined
dependent feed, {t, d} among them, where today's established feeds miss
it. The read is refused under the candidate pair, for its product feed
{t, f}, though today's pair admits it (vector
`dependent-unestablished-writing-rule`).

**The candidate pair refuses reads today's pair admits** (found in review).
A read whose feeds cut as written are all joined can have a product
dependent feed: in `dependent-product-only-when-cut-rule`, `z` joins `a` to
`y` in every written feed, and the comment's excluding feed cut at what it
depends on, {a, y, m, c}, does not need `z`. Today's pair admits the read;
the candidate refuses it. Probe C (`docs/tiers.md`, T13: 469 reads, 422
proofs bound) found one such read, the feed case
`dependent-unestablished-writing`, and no random one. Under a switch,
`Proof.bound`'s `isConnectedDeep` reads `buildFeeds`: switched too, such
reads get 400 from `Replicator.read`; not switched, `hj` of
`Policy.dependentShares_read` is not enforced at bind time. The choice is
the user's.

**Decided on evidence** (probe A, 249 reads, each shared by the rule as
written and reordered, counting joined dependent feeds left unshared, not
reads refused): joinedness per feed (per rule missed 17 reads);
`isJoined`, not `Linked` (`Linked` ignores givens and would refuse
`tagged-documents`; in probe L, 106 feeds of 48 of 113 reads differ); collapse first (without
it, a repeated positive condition is missed: vector
`dependent-rule-repeated-positive-condition`); no normalize (cutting the
normal form missed 35 reads, because the normal form is not a writing); no
rooted filter (`Rule.check` refuses unrooted rules at load). The chosen side
left no joined dependent feed unshared.

**Rejected rule sides**, each a mutant in `check-feeds mutants` with its
vector (`docs/tiers.md`, T13): joinedness per rule; no collapse; cut the
collapsed normal form; cut as written per feed; no joinedness filter
(establishes a product); today's `Rule.writingFeeds`.

**A switch would** refuse the reads above, keep
`content_own`/`content_equivalent` (they read descendants, not feeds) for
the proofs `Proof.bound` lets through, restate `feed_own`, `Rule.covers_iff`,
`mem_assignments`, `Policy.distributes_iff`, `request_cost` and
`candidates_larger` through the now generic `establish_spec`,
`correspondences_candidatesIn` and `sharesIn_establish_iff`, and lose R1
(`Rule.established_normalize`, `_rewrites`, `covers_normalize`,
`shares_normalize`, `Policy.*_rewrite`) by construction. What normalize
gives today's rule side: reordering, collapse, dropped fact, field and hash
projections, and legal renaming. The candidate has reordering of the
collapsed forms and dropped projections proved
(`Rule.dependentShares_read_reorders`, `Specification.dependentCut_erase`),
collapses on both sides, and has renaming checked, not proved; a reordering
only the forms as written share waits on the renaming. Probe B (298 reads)
found the candidate losing no relation today's keeps: reordered,
renamed, projections erased, and renamed and reordered, none missed and no
key changed, on either side. A condition moved to another match, and a
condition counted twice, change both sides alike; neither is a relation
normalize erases. T6's `binds_local` and `page_local` would be re-proved
with `dependentFeeds_local`. Feed identities would change.

**Still open.** Renaming of the candidate ("Open claims"). jinaga-spec#145
for today's rule side.

### Placement onto the givens (jinaga-spec#165, T14, 2026-12-10)

**Proved.** `placeGivens_read` and `placeGivens_readsOf`
(`Proofs/PlaceGivens.lean`): a well-formed specification placed onto its
givens (`Specification.placeGivens`) reads the same rows and results, in the
same order and as often, child specifications included, on a graph that
holds each fact once. `placeGivens_mem_read` and `placeGivens_reads`: the
same as sets, on any graph. `Replicator.placeGivens_read` and
`Replicator.placeGivens_readsOf`: the lists on every store a history
builds, which holds each fact once (`Replicator.run_nodup`). Between the two, `liftGivens_read` and
`liftGivens_readsOf`: the gates repeat the whole list `n` times, `n` the
copies of the givens' facts. `place_read`
and `place_readsOf` prove the same for `Specification.place`, with no graph
hypothesis. `placeGivens` places each level, then moves each top-level
condition that names no match onto a gate bound to a given that the
level's path conditions join and the condition names.

**Measured, not proved.** Placement removes the products of conditions
that name only givens, or that are written later than their earliest binder
(examples 1, 1', 3 and 3'; vectors `placement-*`). On probe C (470 reads),
the read that only today's pair admitted, `dependent-unestablished-writing`,
is admitted by both once placed, and no read is lost.

**False: "placed, the candidate pair admits every read today's pair
admits".** `placement-team-alerts` (family 2) and T13's
`productOnlyWhenCut` are admitted today and refused by the candidate pair,
written or placed. In each, the product comes from a condition that names
an unknown and is already on its earliest binder.

**Rejected designs.** Each is a mutant caught by a named vector:

* the latest binder, as `relocateConditions` places a condition;
* one gate for every given (`reduceGivenConditions`), and a gate on a given
  the level does not join, the first draft. `Rule.check` refused one random
  rule of probe C for that draft;
* moving a condition out of its existential condition
  (`nested-condition-on-an-outer-match`).

**`relocateConditions` is not placement.** On 3,340 shaken lists it agreed
with `place` on 2,189. Where they differ at the top level (634), `place`
puts a condition on its binder or on the first match, earlier than
`relocateConditions`, which never moves one before where it is written. On
the inverse vectors they differ on one list, `given-condition-lost`. The
inverses are left as they are.

**Found in review, and fixed: the store model could hold a fact twice.**
`Graph.accepts` checked a batch for freshness against the store only, and
`isIdsUnique` let a batch list one fact twice, so `Replicator.step` stored
both copies; `Replicator.run_idsUnique` gave `Graph.IdsUnique`, which allows
the copy. On such a store the written form reads a row twice only when a
match ranges over the doubled fact, but a gate ranges over the given's
copies, so placement doubled every row: `(g: T) { u: U [u->g = g, !E { e: E
[e->g = g] }] } => u` on the graph `[fg, fg, fu]` reads `[[some 2]]` as
written and `[[some 2], [some 2]]` placed onto the givens. jinaga.js keys
facts by hash, and its `MemoryStore.save` skips a fact it already holds,
including one earlier in the same batch (`memory-store.ts`, lines 74 to 85).

The maintainer decided that the model refuse such a batch, as no theorem
relied on accepting it. Like freshness, the refusal is of the whole batch:
the model saves a batch after the replicator has dropped what it would not
store again, where `MemoryStore.save` drops the repeat and stores the rest
(review of #179 pointed out the difference): `isIdsUnique` now requires the batch's ids to be
distinct, and the port's `isIdsUnique` with it. With the stronger check, no
theorem's statement changed, and no vector changed. Every store a history builds now
holds each fact once (`Replicator.run_nodup`), `Replicator.run_idsUnique`
follows from it, and the list forms hold on every store
(`Replicator.placeGivens_read`, `Replicator.placeGivens_readsOf`).
`check-feeds mutants` keeps the graph as a check that the list forms need
the hypothesis on an arbitrary graph, and that the save `[fg, fg]` stores
nothing (`doubledGiven`).

**Open, since closed by T15a.** That `placeGivens` keeps every descendant
well formed, and apartness: `check-feeds mutants` checked it on every feed
case, and no read of probe C lost it. T15a proves both.

### What placement keeps, and a save that drops what it holds (jinaga-spec#165, T15a, 2026-12-11)

**Proved: placement keeps the dependent cut's hypotheses.**
`Specification.placeGivens` keeps every descendant well formed
(`wellFormed_placeGivens_descendants`), rooted
(`rooted_placeGivens_descendants`) and hosted
(`hosted_placeGivens_descendants`), keeps every descendant's labels distinct
when the givens are named once (`distinct_placeGivens_descendants`), and so
keeps `Specification.Apart` (`Specification.Apart.placeGivens`). It does
not keep distinct labels when a given is named twice:
`(g: T, g: T) { u: U [u->g = g, !E { e: E [e->g = g] }] } => u` placed
declares `e` twice (`givenNamedTwice` in `check-feeds mutants`). That costs
nothing: `Apart` and `Rule.dependentShares_read_reorders` already require
the givens named once, and the dependent cut renames apart before cutting
(`withDistinctLabels_distinct`), so T11's `dependentFeeds_local_distinct`
applies to a placed form too. A finding on the way: a
hosted, well-formed top level has nothing to lift (`liftGivens_hosted`), so
on the reads the deferral theorem covers, placement onto the givens is
`place` alone. `check-feeds mutants` dropped its well-formedness screen of
`placeGivens` (jinaga-spec#106).

**Decided: a save drops the facts the store holds and the repeats, and
stores the rest** (maintainer, jinaga-spec#165 decision 4, widened during
T15a to stored facts). Before, a batch that re-sent a stored fact was
refused whole as not fresh, and one that listed a fact twice was refused
whole by `isIdsUnique`; the model assumed a replicator first dropped what it
would not store again (`Closed.fresh_new`), and left that step outside it.
jinaga.js's `MemoryStore.save` does that step: it skips a fact it holds or
has seen earlier in the batch. Now the model does too (`Graph.newIn`), and
refuses a batch only on a collision (one id, two different facts, against
the store or within the batch) or a missing predecessor.

*Evidence.* `Graph.accepts_newIn` and `Replicator.run_save`: after any
history, a save stores its new facts exactly when the batch as sent is
closed and collision-free. `run_closed`, `run_nodup`, `run_idsUnique`,
`Replicator.placeGivens_read` and `_readsOf` still hold with no hypothesis.
The freshness check is removed rather than kept: on a closed store, which
every history builds, what a save adds is fresh (`fresh_of_accepts`), so it
could never refuse. `Closed.fresh_new` is deleted: it filtered by id, which
is the swallowing mutant below, and `fresh_of_accepts` replaces it. The
cache, hold and stream theorems take freshness from the step; `stream_sends`
gains the hypothesis `Closed s.replicator.store`, which `Streams.run_closed`
meets after any history.

*Rejected: dropping by id.* Filtering the batch by the ids the store and
the batch already hold (`Closed.fresh_new`'s filter) needs no equality on
facts, but swallows a collision: `[plan, planInB]` would store the plan. It
is a mutant caught by `batch-ids-not-unique`.

*Rejected: keeping the old refusal.* Proved correct (`run_nodup` holds
either way) and rejected by decision 4: a replicator that refuses a batch
for repeating a fact refuses what jinaga.js accepts.

*jinaga.js.* `MemoryStore.save` matches by reference (`factReferenceEquals`:
type and hash). On one type and hash for two different facts it keeps the
first, where the model refuses the batch; on one hash for two types it
stores both, where the model, whose id is the hash, refuses. Either needs a
forged or colliding hash. Not confirmed with the conformance runners, and
not filed.

*Vectors.* Every content vector's save steps record `new` in place of
`fresh`. `batch-not-fresh` is replaced by `batch-repeats-stored`;
`batch-repeats-a-fact` is new; `batch-ids-not-unique` adds a collision with
a stored fact. No other save outcome changed.

### The switch: reads and rules cut alike, placed (jinaga-spec#165, T15b, 2026-12-11)

Reads and rules are cut from the same form, `Specification.feedForm`
(placed onto the givens, renamed apart, collapsed), at what each condition
depends on. A rule keeps the joined feeds of its cut (`Rule.feeds`);
Tupled reads all of it. `Proof.bound` checks the placed form connected, per
descendant (`isConnectedEach`), and the written form well formed and
rooted. The written
cut, the writings enumeration and the T13 candidates are gone from
production; `docs/tiers.md`, T15b, lists what was deleted and why.

* **Proved for production**: T6 (`binds_local` through
  `Specification.feedForm_tracks`; `page_local`), T3 (`reads_relevant`), T5
  (`distributes_erase`, `Rule.established_erase`, via
  `Specification.placeGivens_erase`), and the rule side
  (`Rule.shares_read_reorders`, `Policy.shares_read`). `binds_local` no
  longer asks the share to be canonical: it follows each descendant of the
  share through placement, lifting, renaming and collapse (`Tracks`).
* **Decisions that changed** (established vectors, against the written
  pair): gained `tagged-documents-tag-first-read`,
  `placement-sprint-board-plan-last`, `placement-catalog-product-first`;
  lost `dependent-product-only-when-cut-rule` and `placement-team-alerts`,
  each for a product feed of a condition that names an unknown. The content
  vector `rule-without-connected-order` now loads. On T14's probe C every
  rule loads (425 before), 425 reads are bound (423 before: `rand1.1` and
  `rand4.104` are newly bound), 424 admitted (422 before), and no random
  read is lost.
* **Implementation bug in a draft, fixed: connectedness of the placed form
  checked as `isConnectedDeep`.** Its second conjunct asks that the feeds
  cut as written be joined. The placed form is not cut as written, and for
  1', 3' and the archived sprint board those feeds are not joined, so the
  draft (12b5046) refused all three with 400 at every endpoint while their
  established vectors were admitted; the archived sprint board was a loss
  no table recorded. `Proof.bound` now asks `isConnectedEach`, each
  descendant connected over the givens it uses. The fact read vectors
  `sprint-board-plan-last-placed` and `sprint-board-archived-placed` hold
  1' and the archived sprint board at 200.
* **A user query is run, not cut.** `Rule.userBound` asked `isBindable`,
  which at the joinedness commit also asked every feed of the query's feed
  form to be joined, and refused a rule whose user query has a product
  feed. It now asks `Specification.isRunnable` (well formed, connected per
  descendant, rooted); `Rule.userProof_runnable` replaces
  `Rule.userProof_bound`. Vector: `user-query-with-a-product-feed` loads.
* **`Proof.bound` checks joinedness** (decided by the maintainer on review
  of jinaga-spec#181): a proof any of whose feeds is a product is refused 400, since no
  rule establishes a product. `Policy.shares_bound` then needs no
  joinedness hypothesis.
* **`Proof.bound` refuses a read that names a given twice** (decided by the
  maintainer on review of jinaga-spec#181). Until then the rule side's
  theorems assumed the givens named once and no handler checked it, so
  such a read was answered outside them. `isBindable` now asks
  `givensNamedOnce`, and `Policy.shares_bound` takes it from `p.bound`.
  `Rule.check` and `Specification.isRunnable` do not ask it: no theorem
  needs a rule's share or user query to name its givens once (the share's
  follows from the read's through `Reorders`; a user query binds givens by
  position). No existing vector changed; `proof-names-a-given-twice`
  (content, fact read) is 400. `team-alerts-product` goes from 403 to 400, the
  new content vector `product-feed-proof` is 400, and probe C loses no
  read.
* **Team alerts, corrected**: the product is the retraction's feed
  {p, t, m, c}, not the resolution's (T14 named that one). The alert
  depends on the project through the resolution, so the cut puts the
  project in the retraction's feed without the assignment that joins it.
* **Cut each condition's feed at what its own paths need (T16,
  `docs/tiers.md`): cover proved, theorem 5 fails, not switched.** Team
  alerts (`placement-team-alerts`, example 2) is lost only because the cut
  puts, into the retraction's excluding feed, every label its host match
  depends on: the alert depends on the project through its other
  condition, the resolution, so the feed is {p, t, m, c}, with nothing
  joining `p` to `t`. The candidate `ownFeeds` (`Cut.ownFeed`) cuts each
  excluding feed at what the unit's paths, the condition and the
  conditions whose states the feed keeps need; the retraction's feed is
  {t, m, c}, joined. The resolution's filter on `m` still reads `p`
  through the resolution's own feed: `ownFeeds_cover` proves the own feeds
  cover the read under `dependentFeeds_cover`'s hypotheses, with none
  added. Canonicity, labels once and no product in a tier are proved too.
  Theorem 5 fails for it by design (`documents-unless-linked`,
  `own-paths-team-alerts`): a match needed only through a sibling
  condition is written before the unit in every writing, so no writing's
  cut as written drops it. T7, T10, T11 and the rule side were screened,
  not proved. The own cut admits `placement-team-alerts` and
  `dependent-product-only-when-cut-rule` (vector field `ownReadAdmitted`)
  and loses no vector. Production still cuts by `dependentFeeds`.
* **The own-paths cut's page (T17, `docs/tiers.md`): proved.**
  `ownFeeds_local`: a replica holding what the own feeds of the renamed
  read deliver finds, for each own feed, the solutions the replicator
  finds, under `dependentFeeds_local`'s hypotheses and no other. Both are
  corollaries of one theorem, `cutFeeds_local (dep ≠ .written)`: T11's
  argument, with each excluding feed read as its cut's feed at a seed
  (`cutAt_seedOf`), and the one new fact that a seed needs only what its
  unit needs, of the matches before it (`seedOf_needs`). So `page_local`
  would survive a switch to the own cut unchanged. `check-feeds mutants`
  no longer screens `ownFeeds` for the page, cover, canonicity or antitone,
  all proved.
* **The own-paths cut's deferral (T17): the dependency form is false; what
  a feed binds is deferred.** On `own-defer-through-a-sibling-condition`
  (a document that needs a folder only through its link condition, the
  folder's freeze naming only the group), the own excluding feed at the
  removal is {d, x}: it binds the document, which needs the folder, at a
  frozen group, and binds no folder, so it fails `dependentFeeds_defer`'s
  statement. What holds is weaker: `ownFeeds_defer` proves that a feed
  binding a label of `m` and of a later match passes `m`'s conditions, and
  for a hosted read with only the givens bound the positional form holds
  of both cuts (`cutFeeds_defer_hosted`). Both cuts read one theorem,
  `cutFeeds_keeps`.
* **The own-paths cut sends what the dependent cut withholds (T17, from
  the review): decided, a loss that rules it out.** On `own-defer-hosted-deleted-folder`, a hosted read
  (the folder's deletion names the folder) whose only folder is deleted,
  the dependent cut delivers [1, 2] and the own cut [1, 2, 3, 4]: the
  document of the deleted folder and its removal, through the excluding
  feed {d, x}. Every deferral statement proved holds there only vacuously,
  since no tuple of {d, x} binds the folder. When `x` needs `m` only
  through a negative condition, the own cut sends the facts of `x` for an
  excluded `m`, hosted or not; the dependent cut withholds them. This is
  the mechanism that joins team alerts. **The maintainer decided that
  withholding the details of an excluded entity is a requirement**: a
  negative condition is how a specification or a distribution rule revokes
  or narrows access, so neither a read's feeds nor a rule's may deliver
  what is reached only through an excluded entity; under jinaga-spec#20's
  guard a purge is invisible only if the feeds withhold the purged root's
  descendants, or they resend purged facts to a peer that already purged
  them; and replicas forward what they hold, so what is sent is load. The
  own cut therefore stays a candidate and is not fit to switch; its
  generic proofs remain, and the dependent cut's theorems are their
  corollaries.
* **Withholding, stated on the placed form and proved from a check (T18).**
  `Withholds s Fs` fixes what a read reaches from the read alone, so it
  compares cuts. A level reaches a fact through a *row*: all of its matches,
  guarded by every negative condition of the level, so a match is guarded by
  the conditions of the matches it forms a product with, as the read's own
  rows and its child specifications are. Witness contexts (a match with what
  it needs, then a negative condition's level and its cancellers' levels,
  guarded by the conditions of what it needs) reach the excluded entity and
  its witness. The statement is taken of the placed form
  (`Specification.withholdForm`: `feedForm`, renamed apart), so it does not
  depend on the match a condition is written on
  (`withhold-condition-on-the-later-match`: as written, a condition naming
  only the folder but written on the document reaches the document through
  its own witness context, and every cut of the read as written sends it;
  no cut of the placed form does). `withholds_of_checks` proves it, for
  every graph, of feeds cut from the placed form that pass `withholdChecks`
  (`Specification.feeds_withholds`, `Rule.feedsBy_withholds`). The dependent
  cut of the placed form passes it on every vector and every random read
  screened; the own cut fails it where it sends a detail. Not proved: that
  the dependent cut always passes it. Edges decided by the read itself: a
  positive condition's witness is required
  (`withhold-project-without-membership`); a child reaches nothing through
  an excluded parent row (`withhold-child-names-no-parent-match`); a
  given's condition guards through T3's gate, and the reduced form's gate
  row guards too (`given-condition`), but the reduced form's guarantee, like
  the row's of edge 2, holds only while the item has no negative condition
  of its own (the leaks below).
* **The written cut, and jinaga.js, send a match beside an excluded one
  (T18).** With rows guarded by every condition of their level, a project's
  document beside a revoked membership is a detail
  (`withhold-product-revoked-membership`), so long as the document has no
  negative condition of its own (the leaks below). The dependent cut withholds it:
  the revocation's excluding feed holds what the condition depends on. The
  written cut's excluding feed binds the matches before the membership, the
  document among them, and sends it; so does a fork whose deleted branch
  excludes its sibling (the hand read H1, on one graph of `deliver.mts`).
  **jinaga.js diverges in the same way**: its excluding feed for the
  revocation is {p, d, m, x}, which binds the document, and it delivers
  Document 5 while the membership is revoked (confirmed with the
  `jinaga-conformance` skill's `probe.mts feeds` on the vector). Not filed;
  `run-feed-vectors` does not gate jinaga.js on withholding.
* **Two requirement gaps, decided (T18).** Formal `¬Passes` is "the guard
  has witnesses and none has a canceller", one level deep. (1) Deleted,
  restored, deleted again (`withhold-deleted-again`): the read excludes the
  document, but the first deletion's restore makes `Passes` hold, so every
  cut sends the comment (`[1, 2, 3, 4, 5]`). **Decided: a known gap.** Feed
  filters that nest a negative inside a negative will be a later stage of
  their own; purges are unaffected, because #20 forbids existential
  conditions in purge conditions. (2) A purge condition beside another
  condition of the root (`withhold-purge-sibling-condition`): the statement
  reaches the hold of a cancelled order, so the dependent cut sends it
  (`[1, 2, 3]`) while the written does not (`[1, 2]`). **Decided: a root's
  purge condition guards the root's other conditions**; a hold is sent only
  for an order that is not cancelled, and the trigger itself is always
  sent. T19 brings #20's purge definitions in to state it. Neither changes
  the statement or the cuts at T18.
* **Production leaks on ordinary reads, which the statement approves
  (T18, from the re-review).** A witness context is guarded only by the
  conditions of the matches its match needs: not by those of the matches it
  forms a product with, nor by a condition inside a positive condition. So
  a partner's or an item's own negative condition opens a path around an
  excluded row's guard, and production (the dependent cut of the placed
  form) sent its facts on four vectors. Two remain open until G is
  production (T18b); fix A, below, closed the other two:
  - `withhold-product-deleted-document` (open): edge 2 with a deletion on
    the document; the feed {p, d, y} sends the project, the document and its
    deletion, `[2, 5, 6]`, whether the membership is revoked or absent, in
    either writing;
  - `withhold-frozen-group` (closed by fix A, now `[0, 2]`): the freeze is
    lifted onto a gate; {d, x} sent the document and its removal, `[3, 4]`;
  - `withhold-closed-group-item` (closed by fix A, now `[0, 1]`): a given
    condition, reduced; {i, x} sent the item and its removal, `[2, 3]`;
  - `withhold-revoked-grant-on-the-match` (open): a document's grant revoked
    inside a positive condition; {d, a, x} sends `[2, 3, 5]` (jinaga.js
    also sends the revocation).
  Each vector is marked `withholdLeak`, and `check-feeds mutants` asserts
  what production sends. The guarantees of edges 1 and 2 hold only while
  the partner or item has no negative condition of its own. Taken to the
  user, who approved three fixes. Fix A (placement and the reduction name
  the gate in the later matches) closes `withhold-frozen-group` and
  `withhold-closed-group-item`: production now sends only the group and its
  freeze or closure. The reduction's change also moves
  `reduceGivenConditions` away from jinaga.js's port of it
  (`src/specification/inverse-candidates.ts`), which still lets the matches
  name the given; the rows are the same (`read_reduceGivenConditions`), only
  the inverse text differs (`given-condition-lost`). The `deliver.mts` count of "none of them a
  detail" holds only against the current statement.
* **A grant travels with what it grants (T18, design (d), adopted).** The
  leaks above come from a partner that grants access to the host: the
  membership beside the document, the verification beside the product.
  Cut G holds the host's grants, with their states, in each of the host's
  excluding feeds, and statement P permits a witness only with them
  (`Grant.lean`, `GrantFeeds.lean`). On the named reads G fails P nowhere
  and production fails it on every grant case; on the vectors G changes the
  feeds of six, total feeds 197 for both, and monotone cover holds for both.
  Admissions are unchanged (established 0 gained and 0 lost, probe C 438,
  family 144); the cost is grant products, rule feeds that join two givens
  only through a grant (1 established feed, 11 feeds of probe C, 37 of the
  family), which the user admitted as the one exception to #55.
  - *G is not a specification transform.* An existential copy of the grants
    carries them only by existence: `level` strips negative conditions, so
    the grants' states are lost.
  - *P does not need the self-exclusion check.* G passes P on every read
    screened, self-excluding reads included. A check refusing a negative
    witness that shares a type with a positive binder or a given would
    refuse the mutable-property idiom `!E{next: T [next->prior = cur]}`; the
    refined form (no direct path with nonempty roles ordering the two)
    refuses nothing established, but nothing needs it either.
  - *Grants read the written order for pure products.* Written document
    first, the document is the membership's grant, so its deletion is
    permitted with no membership (`grant-pure-product-document-first`).
  - *A grant in a positive condition on the host is not a partner*
    (`withhold-revoked-grant-on-the-match`); guarding by the unit's own
    positive conditions breaks four vectors, so it stays a known limit.
  - *The given-host placement fix is not taken*: it loses the admissions of
    `placement-sprint-board-plan-last` and `placement-catalog-product-first`,
    and G alone already passes P where it would help.
  - *Screens on `genGraph` were contaminated by cycles*: it does not order a
    fact after its predecessors. Counts quoted earlier for the rewrite
    screens included cyclic graphs; `genAcyclic` replaces it for these
    screens (sprint board 90, plan rewrite 70, freeze through the plan 15).
* **Production is cut G; two writings of a grant are refused (jinaga-spec#165
  T18b, `docs/tiers.md`).** The user restated P (option (a)): a host's
  witness context binds what its cut-G host needs, its grants, the grants of
  the matches it needs, and what those need: *a grant travels with what it
  grants*, applied down the chain. `withholdsP_of_checks` is re-proved for
  it, and production passes `withholdPChecks` on every feed case that passes
  `isGrantsBefore` and on 304 of 304 random reads that pass both refusals.
  That every cut-G feed passes is checked, not proved. The user refused a
  grant written after what it grants (`isGrantsBefore`, `grantAfter`;
  2 established, 3 probe C and 11 family reads lost) and a grant written as a
  positive condition on its host (`isGrantsOutside`, `grantInside`; 0, 1 and
  3 lost), in `Proof.bound` and `Rule.check`. `Specification.feeds`,
  `Rule.cut` and `Rule.feeds` are now cut G, a rule keeping its joined
  feeds. Every production theorem is re-established except two, deleted
  and recorded: order (`feeds_reorders`, `shares_read_reorders`;
  `Policy.shares_read` now takes equal feed forms) and theorem 5 (checked
  on the feed vectors).
  - *Grant products: served, then refused (rule C).* The first version
    served a feed of cut G that is a product only because it carries a
    grant. On `sprint-board-archived-placed` that served the read and then
    refused its freeze's feed at `/feeds`, which asks the feed to be bound.
    Rule C refuses every product feed, on both sides, so that read is
    refused at the read, 400. Beyond the two grant refusals it costs 1
    established read (`placement-sprint-board-archived`) and 1 probe C read
    (`rand4.104`). `isJoined` already counts a given both name as a join, so
    the candidate that does (option B) is rule C.
  - *Order is false of cut G even with every feed joined.*
    `grant-pure-product-membership-first` and `-document-first` are both
    bound under rule C, joined through the organization both name, and
    neither's rule shares the other's read.
  - *A gate bound to a gate was not a gate.* The feed endpoint places each
    feed again, which can bind a gate to a gate; `grantCtx` did not count
    it, so `sprint-board-placed`'s complete feed was a product when re-cut
    and refused at `/feeds`. `grantCtx` now reads such a match as a gate of
    the first gate's given.
  - *A bound read with a feed the endpoint refuses* (decided). 1 of 439
    bound probe C reads and 7 of 126 bound family reads had a feed that,
    placed and cut as a read of its own, has a product feed or a grant
    written after its host; the dependent cut had none. The user chose to
    refuse such reads: `Specification.isBindable` asks each feed's
    `isFeedBindable`, the check `/feeds` makes, and
    `Replicator.feed_of_bound` proves `/feeds` refuses no feed of a bound
    read. Cost: those 8 reads (`docs/tiers.md`, T18b). Negative vector
    `feed-not-bindable-proof`.
  - *P followed the cut* (found in review, fixed). The first restatement
    of P took what a host needs from cut G's `hostOf`, which names only
    grants written before the host, so P permitted the leak on
    `withhold-product-deleted-document` (`permitted` `[0, …, 6]`) and
    `withholdPChecks` held on every vector. `GrantCtx.hostNeeds` now reads
    the host's grants from the whole level, and what they need and grant,
    transitively; it reads no cut. P fails there again, as at T18, and the
    read is refused (`isGrantsBefore`). On
    `withhold-revoked-grant-on-the-match` P holds, as at T18: the access is
    inside a condition, not a grant of the level; the refusal
    (`isGrantsOutside`) closes it.
  - *The check for P failed on one bound read* (closed at T18c). On probe
    C, `withholdPChecks` failed on `rand5.17`, a bound read: a grant of the
    host sits in the prefix of a restoration, and the restoring feed's
    filter was not backed. The check was too narrow, not P: see the T18c
    entry below.
  - *`isGrantsBefore` stopped at the child specifications* (found in review,
    fixed). The walk cuts restorations at every depth with `hostOf` too; a
    restore with its own negative condition beside a membership written
    after it was refused only by the feed endpoint's check. Both refusals
    now read every level the walk cuts (`restorationLevels`); negative
    vectors `grant-after-in-restoration-proof`,
    `rule-grant-after-in-restoration`. No measured read changes column.
  - *Nested hosts and gates below the top level* (found in the review of
    #186, fixed). `isGrantsOutside` asked only of the unit's own match, so
    a grant inside a positive condition beside a nested host's negative
    condition escaped it, and a bound read sent a revoked user the
    document's details (`withhold-revoked-grant-beside-a-nested-host`). And
    `grantCtx` read gates from the top level only, so a grant reached
    through a gate in a child specification was missed by the cut, P and
    the refusals alike (`grant-through-a-child-gate`). Both fixed in Lean
    and the port; the nested-host refusal costs 3 more family reads
    (`fam2.44`, `fam5.42`, `fam6.13`); `docs/tiers.md`, T18b.
  - *The content generator's rewrite check never ran.* `contentVector`
    guarded `contentRewriteHolds` with `panic!` in pure code, which the
    compiled generator did not report; it now throws. It found one case,
    `rule-feed-not-joined`, whose fact read differs by the rule's order
    under cut G (a pure product); the vector no longer carries that read.
  - *jinaga.js divergences* (`jinaga-conformance` probe). jinaga.js accepts
    both refused writings: `validateSpecification` and `wellFormedErrors`
    accept `grant-written-after-proof` and `grant-on-host-proof`, and nothing
    in its rule loading refuses them. On `withhold-product-deleted-document`
    its `buildFeeds` cuts as written and its first feed,
    `(c: Company) { p, d, y: Deleted }`, sends the project, the document and
    its deletion to any reader, [2, 5, 6], as the written cut does. Not filed.
* **The check for P took its witness contexts from the read as written
  (jinaga-spec#165 T18c, `docs/tiers.md`).** `withholdPChecks` evaluates a
  guard's witness in a context with fewer guards. For a restoration's own
  negative condition that is the context of the host, what it permits, the
  witness level and the restoration with no guard. The check drew it from
  the read's plain contexts (`Specification.contexts`), which hold no
  grant, so below a grant it found none and the restoring feed's filter was
  not backed: `rand5.17` of probe C, minimized to `grant-revoked-exemption`
  (a member's documents, unless the project is frozen and the document's
  exemption is revoked). It needs no positive condition: any negative
  condition on a restoring match below a host with a grant fails the same
  way. P held: the witness that blocks the restoring feed is bound,
  with the grant, by the witness context of the restoration, and P
  held on all 728 graphs enumerated for the vector's read and on 1,000
  random graphs of each of six variants. The check now
  draws its candidates from the plain contexts of what the read permits
  (`Specification.permittedContextsBy true`, `grantContextsIn`'s plain
  mode, as `contextsIn` has one); the read's own plain contexts are no
  longer needed. `withholdsP_of_checks` needed no change: its proof holds
  for any candidate list. Every bound read of the four corpora passes;
  no refusal changed. Mutant: backing every restoring feed without a
  context passes that read's restoring feed filtered by a comment the read
  does not read, which `withholdsPOn` refuses on the vector's graph.
* **T18's screened cut G did not converge; T18b carries grants in the walk's
  states (jinaga-spec#165 T18b, `docs/tiers.md`).** T18's G filtered a
  grant by its negative conditions' levels. A membership revoked and
  reinstated was then filtered out, and the document's deletion never
  reached a replica holding the document (`grant-reinstated-membership`).
  The T18 random screen missed it because its graphs were too small; with
  larger graphs, 4 of 3,000 reads failed. T18b's G (`Cutting.grant`) takes
  each cut at the unit naming its grants written before it, so `needed`
  keeps them in the walk's own states. The matches before the unit name
  theirs too. Without that, the page fails (`grant-kept-match`). A grant
  written after its host is not held. `isGrantsBefore` decides the
  developer's rule, *write a grant before what it grants*. A refusal on it
  would lose 2 established reads, 3 of probe C's 444, and 11 of the family
  probe's 182 reads. Proved of G: cover, monotone cover, the page, hosted
  deferral, canonical feeds and nodup, a tier's feeds linked, and
  `Rule.grantShares_read` (`Proofs/Grant.lean`). Order is false of G (the
  pure-product pair). Production since the next entry.
  - *P is false of G as T18 states it (`grant-kept-match`).* With no
    revocation and no deletion, the hiding's feed sends the live membership,
    a grant of the document the comment needs, which no context of what the
    read permits binds. The random screen missed it. `withholdsP_of_checks`
    proves P of feeds that pass `withholdPChecks`; G passes it on every other
    feed case and every established read under `isGrantsBefore`. Letting a
    witness context bind its host's cut-G closure (the grants of the matches
    it needs too) makes the check pass everywhere; it changes the statement,
    so it waits for a decision.
  - *A refusal of a grant written as a positive condition on its host*
    (`isGrantsOutside`, measured, not enforced) loses no established read, 1
    of probe C (`withhold-revoked-grant-on-the-match`) and 3 of the family.
  - *Rejected: reordering grants first.* In the written order, pure products
    can make a cycle of grants, and no theorem says a reorder keeps a read's
    results.
  - *`withhold-revoked-grant-on-the-match` cannot be closed in G.* Guarding
    the deletion by the revocation, while the revocation's feed is guarded
    by the deletion, sends neither when both happen, so convergence fails.
    Unguarding the revocation breaks deferral. The plan is to refuse that
    writing.
* **A cut whose excluding feeds guard each other does not converge (T18,
  rejected designs).** Fix B, a new production cut, was screened in two
  forms: B', an excluding feed holds every partner with its states, and W,
  the partners written before the unit with their states. Each closes leaks
  and keeps cover on every vector and 1,200 random graphs, and each fails
  convergence: on `withhold-closed-group-item` the closure's feed is guarded
  by the item not being removed and the removal's by the group not being
  closed, so a replica that held the group and the item earlier is sent
  neither and reads the item forever (B' on 11 vectors, B'' on the same 11,
  W on 2). The cover screen had checked only the replica of the delivered
  facts and the whole graph; the cover theorems were stated for every
  replica that holds the delivered facts, which is what B' and W break.
  The user decided that convergence comes first (`docs/status.md`):
  monotone cover is now a theorem of production
  (`Specification.feeds_monotone`), and `check-feeds mutants` checks it on
  every down-closed earlier state, catching B' on
  `withhold-closed-group-item`. A cut E that guards by the partners'
  existence only, never their negatives, converges once siblings in one
  positive condition stop guarding each other (E2), but sends the partner
  itself on 9 vectors, document 5 beside the revoked membership among them,
  loses the two `tagged-documents` admissions, and makes feeds of no written
  key on 32 vectors (theorem 5); carrying the partner in a positive condition
  instead breaks the page. Rejected for production.
* `Graph.ancestorsOf` now removes repeats each round, so `reached` is
  portable as it stands; the vectors and `check-feeds` use it directly
  instead of `CheckGen`'s `closure`.
* **The own-paths cut does not depend on the writing (T17): proved.**
  `cutFeeds_reorders` and `cutReadKeys_reorders` hold of every cut but the
  written one, under T7's hypotheses, so `ownFeeds_reorders` and
  `ownReadKeys_reorders` need nothing new. The step T7 lacked: the own cut
  keeps the blocks its seed needs, and the seed is not in the level; with
  the seed in its unit's place the level still names only matches before
  each (`noForward_seedOf`), so `needed_corr_imp` carries over
  (`needed_seedOf_corr`). The feed keys of the other order with each read
  renamed are still screened, for both cuts: renaming is not in the
  statement.
* **The own-paths cut's rule side (T17): proved.** A rule cut by the own
  cut (`Rule.feedsBy .own`) whose placed, erased, collapsed share reorders
  the read's establishes each joined own feed of the read
  (`Rule.ownShares_read_reorders`), under exactly the hypotheses of
  `Rule.shares_read_reorders`; both are corollaries of
  `Rule.sharesBy_read_reorders`. A renamed share is checked, not proved,
  for both cuts. The policy statements still read the dependent cut.
* **Rejected**: placing one side only (gates on one side match nothing on
  the other); dropping a whole rule for one product (as `isFeedable` dropped
  a writing): it costs every feed of the rule for one product, and
  `check-feeds mutants` catches it with a named vector.
* **Not proved**: renaming invariance of the new cut (checked on the
  renaming vectors); that a rule written in another order distributes, is
  relevant and tuples alike (the deleted `Policy.distributes_rewrite` and
  `Policy.relevant_rewrite`; the generator's `contentRewriteHolds` checks
  it on the content vectors); that a placed form rooted at every depth has a written
  form rooted at every depth (checked), now that `isBindable` checks the
  written form. That placement keeps the placed form well formed and
  rooted was checked at run time until T15a proved it; the checks are gone
  (`isBindable` reads the written form for these two, `notPlaceable` is
  removed).
* **jinaga.js**: it still cuts as written. The feed vectors did not change,
  so no `jinagaMisses` entry was added. The five changed decisions are not
  confirmed against jinaga.js's `DistributionEngine`: no runner exercises it
  on the established vectors, so they are recorded as the spec's decisions,
  not as divergences.

### Purge conditions guard their root's other conditions (jinaga-spec#165, T19, 2026-12-15)

* **Decided and proved: a root's purge condition guards the root's other
  conditions, one way, and its trigger is always sent.** The cut takes
  the purge conditions by their labels (`GrantCtx.purges`) and walks each
  match's purge conditions first (`Specification.purgeOrdered`); each other
  excluding feed on the match holds the purge condition's state
  (`guardTrips`). `Specification.feedsUnder` has cover, monotone cover, the
  page, canonical feeds and labels once (`feedsUnder_cover`, `_monotone`,
  `_local`, `_canonical`, `_nodup`), and with no purge conditions it is
  production's cut (`feedsUnder_nil`). Purged facts are not in feeds:
  `purge_withheld` from `WithholdsP` under the purge tags and the hypothesis
  `purgeSpares` (decided by `purgeSpares_iff`, negative vector
  `purge-unguarded-root`), and `feedsUnder_purge` from the check.
* **Rejected: the guard in both directions**, which withholds the trigger
  while the root is otherwise excluded. On `purge-sibling-guarded`, an
  order cancelled and held is sent neither feed, so a replica that held
  the order reads it forever: monotone cover, the page, P and the purge
  statement fail (`check-feeds` mutant). **Rejected: the guard reversed**
  (the trigger withheld while the root is otherwise excluded, the other
  conditions unguarded): P and the purge statement fail; it is what
  jinaga.js does when the purge condition is written last. **Rejected:
  guarding as written** (no reorder): the hold-first writing sends the hold
  of a cancelled order (`purge-sibling-hold-first`, `purge-with-grants`).
  **Rejected for P: dropping the purge guard** (`GrantCtx.purgeGuards`):
  P then permits the hold of a cancelled order, `purgeSpares` fails on
  `purge-sibling-guarded`, `-hold-first` and `purge-with-grants`, and the
  purge theorem says nothing about the reads the guard protects. (The
  earlier mutant "the trigger withheld" filtered the purge condition's feed
  by itself, which empties it on every graph; it was replaced.)
* **False: a check on the read's text makes the purge statement hold on
  every graph** (review of T19, 2026-12-15). Each of the review's four
  reads passes `isWellFormedDeep`, `isRootedDeep`, carries the purge
  condition on every match of the root's type, passes `withholdPChecks`
  under the purge tags and jinaga.js's `testSpecificationForCompliance`,
  and `feedsUnder` still sends a fact the purge of order 1 removes:
  `purge-positive-sibling` (the payment, joined into the order's level, is
  sent with the trigger by the purge condition's own feed),
  `purge-root-as-given` (a given carries no condition), `purge-line-by-product`
  (the line is reached through its product, never its order), and
  `purge-in-negative` (the hold is a witness of a depth-2 restoration,
  which the guard does not reach). Two more show that no check on the
  read's text can close the gap: `purge-untyped-descendant` (the guarded
  read of `purge-sibling-guarded`, on a graph where a live order also
  points at the cancelled one by a role the read never walks) and
  `purge-two-valued-role` (a hold whose role `order` names a live order and
  a cancelled one, sent through the live one). The purge removes every
  strict descendant by any role, and a `Graph` constrains no role's type or
  arity, so on some graph any fact a read delivers is purged. All seven are
  negative vectors of `purgeSpares`. A sound check needs the model's roles
  (and their arity) as input, with a hypothesis that the graph conforms;
  the options and their cost are in `docs/tiers.md`, T19. Measured among
  the guarded reads (18 established, 72 probe C, 1 family): the shapes
  decidable from the text refuse 1, 10 and 0; refusing every match below a
  root's type in the read's own roles refuses 1, 28 and 1. Stopped before
  building one: the choice is the user's.
* **`WithholdsP` is stronger.** T18 asked the part to keep what witness
  levels bind (`witnessed`) as well as what is permitted; the proof never
  read that, so the hypothesis and the definition are gone.
* **jinaga.js guards by the written order** (confirmed with
  `probe.mts purge`, added to the `jinaga-conformance` skill, at jinaga.js
  df939e5). Its `buildFeeds` reads no purge condition; the condition
  written first guards the one written after. On
  `purge-sibling-hold-first` its feeds, read on the vector's graph by the
  port's semantics, deliver `[1, 3]` where the spec's deliver `[1, 2]`: the
  hold of the cancelled order (3), which the purge removes and the purge
  form does not permit, and not the cancellation (2), the trigger, while the
  order is held. On `purge-with-grants` they deliver `[2, 3, 5, 6, 7]`
  against `[2, 3, 4, 6, 7]`: the flag of the deleted document, and not the
  deletion. A replica that purged the order is resent its hold, and one that
  has not purged never learns of the cancellation while the hold stands.
  Theorems: `feedsUnder_purge` (the hold is withheld), `feedsUnder_monotone`
  (the trigger must be sent). Not filed.
* **jinaga.js accepts reads that leak purged facts** (`probe.mts purge` and
  `testSpecificationForCompliance`, jinaga.js df939e5). Its compliance check
  reads only a specification's top-level matches, rejecting a match of a
  purged type without the purge condition, or a path through the purged
  type; it compares roles by name and type and conditions position by
  position. It passes every read of the six new negative vectors, and its
  feeds deliver, on each vector's graph, the fact the purge removes: the
  payment and the hold (`purge-positive-sibling`), the hold
  (`purge-root-as-given`, `purge-in-negative`), the line
  (`purge-line-by-product`), the second order (`purge-untyped-descendant`)
  and the two-order hold (`purge-two-valued-role`). A peer that purged the
  order is resent what it removed. Not filed.
* **Not proved**: hosted deferral and tier linkage of `feedsUnder`; the
  purge statement for every read a check admits, which is false without
  the model's roles (above); the replicator's policy does not yet carry
  purge conditions, so production's feeds are unchanged.

### Purge on save (jinaga-spec#165, T19, explored 2026-12-15)

The user's next idea: the replicator purges when it saves, and drops an
arriving fact that a trigger it already holds would purge, so no store
holds a purged fact and requirement 3 becomes a property of the store.
Screened in `check-feeds purge` (`savePurged`, a candidate in the test
file, not the spec) before stating anything; stopped at the stop condition,
because convergence after the replica's own purge is false.

* **jinaga.js and jinaga-server purge only when a trigger is saved, and
  keep a purged fact that arrives later** (confirmed with
  `probe.mts purge-save`, added to the `jinaga-conformance` skill: jinaga.js
  df939e5 with its `MemoryStore`, and jinaga-server 43f2ceb with its
  `PostgresStore` against Postgres 16 and the `PurgeManager` of its jinaga
  6.18.0). `FactManager.save` runs `PurgeManager.triggerPurge` on the facts
  it added: it runs each purge condition's inverse from each added fact,
  and purges a root only when an added fact is one of its triggers
  (`purgeDescendants`, sparing every trigger of the root's purge
  conditions and their ancestors). A fact that is not a trigger is never
  checked against the triggers the store holds. Replaying each purge
  vector's graph one fact per save, the store matches the purge when the
  triggers arrive last, and holds the purged fact when they arrive first or
  in the graph's order, on 10 of the 11 vectors (the eleventh purges
  nothing): the hold, the payment, the line, the second order, the
  two-order hold, the flag. So both stores depend on arrival order, and a
  replica sent a purged fact after the trigger keeps it. jinaga.js's
  `IndexedDBStore.purgeDescendants` is not implemented (returns 0). The
  spec's candidate drops each such fact (`saveMutants`, "purge only the
  roots a saved fact triggers", caught by 21 histories). Not filed.
* **Screened true, not proved: purge on save keeps the store free
  of purged facts, closed, and its feeds free of purged facts, for every
  read.** On each purge vector's graph replayed in three orders (in order,
  triggers last, triggers first) and on a late hold with a note, the store
  holds no fact a held trigger purges, holds every predecessor, and neither
  cut G under the purge conditions nor production's cut (`s.feeds`, with
  no guard) sends a fact the vector's purge removes, the seven negative
  vectors included. Mutants caught: no purge, jinaga.js's (above), a purge
  that removes the trigger and its ancestors, and one that drops a late
  fact but keeps its successor (`purge-sibling-guarded (late successor)`,
  where the store is then not closed).
* **False: convergence after the replica's own purge.** Statement tried: a
  replica holding, with their predecessors, what the feeds delivered before
  the trigger and what they deliver from the purged store, purged by the
  triggers it holds, reads what the replicator reads. Counterexamples
  (`convergenceCounterexamples`, asserted in `check-feeds purge`), each a
  store, a read, then the trigger saved:
  - smallest: `(o: Order) { h: Hold [h->order: Order = o] } => h` given
    order 1, facts order 1 and hold 3, then cancellation 2. The replicator
    purges the hold and reads nothing; the read's feeds never carry the
    cancellation, so the replica keeps the hold and reads it;
  - the line by its product (`purge-line-by-product`'s read): the line is
    purged, the replica keeps it;
  - `purge-untyped-descendant`'s read, every match guarded, with the
    cancelled order 1 in another store and order 5 pointing at it by
    `split`: the replicator purges order 5, the replica, which never sees
    order 1's cancellation, keeps reading it. No check on the read's text
    rules this out, for the reason the purge statement needed
    `purgeSpares` (above);
  - a paid order (`purge-positive-sibling`'s read): the purge removes the
    payment, the cancellation's feed joins the payment, so the trigger is
    withheld from then on and the replica keeps reading the order. The
    screen's "trigger withheld" fails on that vector in every order.
  The hypothesis convergence needs is that the read's feeds deliver the
  triggers of every purged root above a fact they delivered before. It is
  a property of the graph; no check on the read's text decides it, and no
  invariant of the replicator's store implies it, since the fact is stale
  on the replica. Purge on save moves the gap from requirement 3 to
  requirement 1; it does not close it. The options, with their cost, are in
  `docs/tiers.md`, T19, "Purge on save". Superseded by T19b (purge records).
* **False: the purge of each root, as jinaga-spec#20 defines it, does not
  depend on arrival order** (`orderDependence`, asserted). Two roots, an
  order with a cancellation as trigger and a batch with a closing; the
  cancellation also points at the batch and at line 3 of the order, and
  line 4 is the order's other line. Received in one batch the store keeps
  `[1, 2, 3, 6]`; with line 4 received last, after the closing purged the
  cancellation, it keeps `[1, 2, 3, 4, 6]`: the order holds no trigger any
  more, so nothing purges line 4. A purge that spares every held root's
  triggers and their ancestors (global protection, `global` in `arrivalOrders`, asserted)
  gives `[1, 2, 3, 5, 6]` both ways, but changes #20 (the cancellation
  outlives its batch's purge), and is still order-dependent for a purge
  condition whose two matches join only through the given (a customer's
  note and flag: `[1, 2, 4, 5]` against `[1, 2, 3, 4, 5]`). Order
  independence would need global protection and purge conditions whose
  every result lies below one of its facts; neither was stated or proved.
* **The guard earns nothing for requirement 3 under purge on save**
  (screened): production's cut without the guard sends no purged fact from
  a purged store, on every history above. It still matters to a replicator
  that does not purge on save, which is jinaga.js and jinaga-server today.
  Not removed: the choice among the options comes first.

### Trigger fetching (jinaga-spec#165, T19, explored 2026-12-15)

The user's design: every replica purges on save, and a replica that holds
a fact of a purge condition's root type reads that root's purge condition,
given the root, so it learns the trigger of every root above a fact it
holds, with no model of roles. Screened in `check-feeds purge` and
`check-feeds trigger` (test file only), mutants first; stopped at the stop
conditions. Details and options: `docs/tiers.md`, T19, "Trigger fetching".

* **With trigger fetching, the four convergence counterexamples of purge on
  save converge**, under every purge screened.
* **Argued (not screened for every store): no store of facts alone gives
  convergence, arrival-order independence and #20's purge of every root
  whose trigger it saved, for one purge condition.** The two concrete
  savers fail asserted histories. Line 3 of order 1, order 1 cancelled (2), order 7 cancelled
  by a fact (8) that also points at line 3, line 9 of order 7 last. A
  replica reading order 1's lines holds the same facts whether 8 exists or
  not, so it purges line 3. A replicator that keeps 8 keeps line 3
  (closure) and diverges from it (`lineBelowAnotherTrigger`, asserted
  under "every trigger spared"); one that drops 8 holds what it would had
  order 7 never been cancelled, so it keeps line 9 only when it arrives
  last (`[1, 2, 7]` against `[1, 2, 7, 9]`, asserted under #20's purge of
  each root on the store), or else does not purge line 9 though it saved
  order 7's trigger. The second branch has its own convergence
  counterexample: a trigger purged by another root (orders 1 and 7, order
  1's cancellation also pointing at order 7): the purge of order 7 removes
  it, order 1's trigger read is then empty, and the replica keeps the line
  the replicator purged (`triggerPurgedByAnother`).
* **False: #20's purge of each root, decided on the store as purged, is
  independent of arrival order, for any nonempty set of purge conditions**:
  the history above has one, and `[1, 7, 8]` against `[1, 3, 7, 8]` on five
  facts. A condition on the purge conditions cannot exclude it: it needs a
  cancellation of one order that points at another order, or at a fact
  below it, by a role no purge condition names.
* **Screened true, not proved: a purge record.** Each root's purge decided
  on every fact saved, the store keeping per purged root the ids its purge
  spares, and the trigger read returning that record: convergence,
  the store invariant and requirement 3 on every vector history and named
  history, and convergence and arrival-order independence on 10,000 random
  graphs of untyped roles (#20's purge of each root on the store fails
  convergence on 16 and depends on the schedule on 29; sparing every
  trigger fails convergence on 20). Order independence needs purge
  conditions whose every result lies below one of its facts (`isTopped`,
  decided from the text); a customer's note and flag joined only through
  the customer defeat it. Every purge condition jinaga.js's and
  jinaga.net's tests admit passes `isTopped`.
* **Holding a root's hash is not permission to read its triggers.** The
  spec's `/load` (`Replicator.load`, `Session.refresh`) already loads a fact
  only for a reader a page named it or a successor to, and drops it on
  revocation; a hash is computed from content, so a root with few fields
  can be guessed. As a feed of facts, the trigger read sends triggers the
  read does not permit on 3 of 11 purge vectors. The check the design
  asked for at policy load ("a rule that shares a fact below a root shares
  its triggers") needs roles; per request, `/load`'s reach decides it from
  the pages the rules admitted.
* **jinaga.js and jinaga-server** purge a root only when one of its
  triggers is saved, decided on the store, and keep no record
  (`probe.mts purge-save`, above), so they show both failures. Not filed.
  The purge records proposed then were dropped 2026-12-15 for scalability;
  see guarded reads (below): what they need now is the purge of every root
  on every save, and guarded reads.

### Who may read a purge record (jinaga-spec#165, T19b, 2026-12-15, stopped, dropped)

* **False: the record design converges with the record read permitted by
  `/load`'s reach.** `Replicator.load`'s reach is the served ids and their
  ancestors on the current store, and the purge removes the served fact
  that led to the root. Smallest: the lines of order 1; order 1 and line 3,
  a page, then cancellation 2. The replica's record read for order 1 is
  refused, and it keeps line 3 (`reachSmallest`, asserted in
  `check-feeds purge`). It fails whether or not `Session.refresh` drops the
  served line, on 9 or 10 of the screened histories and 47 of 1,000 random
  graphs. T19 had argued the opposite and not screened it.
* **Screened true, not proved:** the record read converges on every history
  and random graph screened when it is also permitted for each root whose
  record a save wrote while the reader's reach on that save's store, before
  its purge, held it (option A), or when records keep the ids they removed
  and the served set keeps them (option B), or for every root the replica
  holds. Options and costs: `docs/tiers.md`, T19b, "Purge records". None
  was chosen: purge records were dropped 2026-12-15 for scalability; see
  guarded reads (below).

### Guarded reads and purge on save (jinaga-spec#165, T19b, 2026-12-15)

The user dropped purge records (no per-purged-fact ids, no per-reader
state). T19b keeps #20's purge on save at every replica and asks reads to
be guarded (`Specification.isGuardedRead`). Write-up: `docs/tiers.md`, T19b.

* **Proved:** each check decides its hypothesis: `isGuardedRead_iff`,
  `Match.isGuardedBy_iff`, `Match.carriesPurge_iff`,
  `isRootType_iff`, `PurgeCondition.isShaped_iff`,
  `namesUp_iff`, `toppedFrom_iff`, `PurgeCondition.isTopped_iff`,
  `isUnchained_iff`, `Graph.sparesTriggers_iff`. Ported, with negative
  vectors.
* **Screened true, not proved** (`check-feeds guarded 400 100`, 0
  failures each): the feeds of a guarded read deliver the triggers of every
  root they deliver, when the purge conditions are unchained (40,000
  graphs, and 6,567 more nested reads it admits); purge on
  save gives `purgeRoots` of the facts saved in every arrival order when
  the graph keeps `sparesTriggers` and every purge condition is of #20's
  shape (`isShaped`; 39,876 runs, 480 where only the weak
  `sparesTriggers` holds); a guarded top-level read and a
  secondary read given each root it returns converge under `isShaped`,
  `sparesTriggers`, and `purgeSpares` for `T` at every root and for `S` at
  every root other than its given (39,313 runs, 574 sending a purged
  fact, 401 where only the weak `sparesTriggers` holds). Whether the store
  and pair convergence need `isUnchained` or `isTopped` is open: the
  random screens run only unchained purge conditions, and the only
  evidence for either also breaks `sparesTriggers`. The screen's replica fetches `S` for every root `T` returns
  there, without modelling the guarded distribution rule that permits
  `S`, and convergence is required for the roots `T`'s feeds still
  deliver. A guarded read returns no root with a trigger (40,000).
* **A path through a root type is refused** (clause (p),
  `Condition.passesRoot`, as jinaga.js's `hasIntermediateType`):
  `(s: Store) {l: Line [l->order: Order->store: Store = s]} => l` binds no
  match of the order's type, but no feed sends the cancellation and the
  purge removes the line. `purge-path-through-root` is now a negative
  vector of `isGuardedRead`. The clause refuses no read of the three
  corpora (`measure-purge`).
* **False: trigger delivery when a root type is written inside a
  condition beside a negative condition**, even with every match of a
  root type carrying its purge condition, and even when that negative
  condition holds a root of its own. `purge-guard-root-in-positive-condition`
  and `purge-guard-root-in-negative-beside-another` (the clerk's
  suspension) and `purge-guard-root-beside-root` (a negative condition on
  a guarded line, found by the second review of 9e3bc06) deliver order 2
  and never its cancellation. The first clause (b) refused every root type
  inside a condition. The form of 9e3bc06 also admitted negative
  conditions that hold a root, and was unsound (17 failures in 72,297
  nested reads once the generator put sibling roots beside the order).
  Admitting such a negative condition only when it is the only condition
  holding a root failed as well (1 of 158,895: an order inside a negative
  condition, beside a positive condition on a guarded line whose purge
  condition holds back the cancellation's feed). Admitting a nested root
  beside positive and purge conditions only (1dea095) passed 324,941
  nested reads and was still unsound: `purge-guard-root-in-root`, a
  guarded line in a positive condition on a guarded order, whose own purge
  condition holds back the line's guard feed (a targeted review; the
  generator never made the enclosing match a root), and
  `purge-guard-root-in-root-kept`, where the order's purge keeps the line.
  Each narrowing was refuted by a case the generator could not produce, so
  clause (b) is back to the conservative clause: no condition but a purge
  condition holds a match of a root type. Narrowing it needs the proof of
  trigger delivery. The nested screen now draws all these shapes; at 400
  seeds it admits 6,567 nested reads, none with a root inside a condition,
  with 0 failures, and 588 of the 33,433 it refuses fail delivery. The
  cost is the first-stated check's (Probe C refuses 71).
* **False: trigger delivery when a trigger is a root**
  (`purge-trigger-is-root`): a cancellation purged once disputed. The read
  sends the cancellation and never the dispute, whose match lies only in
  a purge condition, which no read guards. Found while trying to prove
  trigger delivery; the statement now takes `isUnchained`, checked where
  the policy loads the purge conditions.
* **Trigger delivery is not proved.** It needs a guard-feed lemma: every
  binding of a feed in `feedsUnder` that binds a match of a root type
  extends to a binding of the guard's excluding feed, whose prefix is cut
  under `.grant purgeCtx`, through to the purge condition's matches
  (`docs/tiers.md`, T19b).
* **`sparesTriggers` weakened** to the roots a purge keeps: a purge may
  remove another root's trigger only if it removes that root too. The
  nested case (an order cancelled and one of its lines removed) is now
  inside the guarantee and converges (store `[0, 1, 5]` in every order);
  of the screen's runs, 480 store runs and 401 pair runs are on graphs
  where only the weak form holds, with 0 failures (`check-feeds guarded`
  prints these counts). `purge-triggers-not-spared` (order 7's purge removes order 1's
  cancellation and keeps order 1) still breaks it.
* **False: the store without `isShaped`**, with `sparesTriggers` holding:
  an order cancelled, held, then the cancellation revoked under
  `revocablePurge`; purge on save keeps `[0, 1, 2, 4]`, `purgeRoots` keeps
  `[0, 1, 2, 3, 4]` (`shapeHistory`, asserted in `check-feeds purge`).
* **False: the store is independent of arrival order without
  `sparesTriggers`** (`purge-triggers-not-spared`; 36 of 124 random runs).
* **False: a secondary read converges given every root the top-level read
  ever returned** (43 of 39,313 runs): the clerk is suspended, then the
  order cancelled, and no feed sends the cancellation. The statement keeps
  only the roots the top-level read's feeds still deliver.
* **False: pair convergence without `purgeSpares` for the secondary read
  at the other roots** (`otherRootHistory`, asserted): a removed line's note
  is purged at the replicator and kept at the replica.
* **Not checked from the text:** invisibility (`feedsUnder_purge`, T19)
  still needs `purgeSpares`; `purge-untyped-descendant`,
  `purge-two-valued-role` and `purge-line-by-product` are guarded reads
  that break it.
* **jinaga.js admits unguarded reads.** `testSpecificationForCompliance`
  (`src/purge/purgeCompliance.ts`, jinaga.js df939e5; jinaga-server's
  router runs it for `/read` and `/feeds`) checks that each top-level
  match of a root type carries the purge condition and that no path passes
  through a root type. It never reads the givens, the child specifications
  or the matches inside a condition, so it admits eight purge vectors
  that are not guarded reads (`probe.mts purge-guard`):
  `purge-root-as-given`, `purge-unguarded-root-in-child`,
  `purge-in-negative` and the five `purge-guard-root-*`. It does not check that
  purge conditions are unchained. Not filed.

## Feed log: the append in one transaction (jinaga-spec#158)

jinaga-server's feed log (branch `claude/lucid-euler-834q9k` at `8fec256`,
`src/postgres/feed-log.ts`, `src/feeds/feed-log/reservations.ts`) appends to
a logged feed instance in #158's three transactions: reserve positions under
the instance row's lock, insert the tuples without it, then resolve the
reservation and move `W`. Its load test (`integration-test/load/RESULTS.md`,
"fix 3") finds those three transactions, about 16 statements, the main write
cost left, and proposes one transaction. `FeedLog.lean` states that protocol
and `Proofs/FeedLog.lean` proves it safe. Established by proof, the vectors
of `vectors/feed-log/` and `vectors/feed-log-upgrade/`, and the mutants of
`FeedLogMutants.lean`.

**jinaga-server now: the merged writer alone (`535681a`, 2026-12-22).**
The feed log never reached jinaga-server's main, and the server now assumes
one process per database, so it has no #158 writer to upgrade from. It
dropped the upgrade path: the `feed_log_reservation` table and the
`next_position` column, the per-append guard (`next_position ≠ W + 1`
evicts instead of appending), the eviction's delete of reservations and the
`(instance_id, hashes)`-ordered tuple lock it took before its `DELETE`. Its
append is the merged writer with no guard, which is the merged model itself:
`State.step`'s `begin`, `commit` and `abort` read no `N` and check nothing.
So what the server does now is covered from the empty log by `reach_inv`,
`reach_dense`, `no_late_publication`, `committed_visible`, `caught`,
`got_sorted`, `tup_nodup`, `delivered`, `remove_stable` and
`abort_restores` (a log is always created empty, at a new generation, by
`initialize`). Seen from #158's model, a run of `State158` from `{}` with
only `.append`, `.remove`, `.snap` and `.read` never reserves, so
`pending = []` throughout, and `Inv158.idle` (one direction of `idle_iff`)
gives `N = W + 1` before every append: the guard is vacuous there. That is
read off the invariant, not stated as a theorem of its own; `merged_refines`
states the related direction (every merged run is a #158 run with nothing
pending and `N = W + 1`). `merged_switch`, `inv158_reach` over interleavings
with reservations, the vectors of `vectors/feed-log-upgrade/` and the
`unguarded` mutant now describe a path the server lacks; they are kept as
the model's history, and the proofs are unchanged.

The lock order holds without the tuple lock. The server's removal now takes
its instance rows with `SELECT … ORDER BY instance_id FOR UPDATE` before it
writes tombstones, the alternative *Lock order* below names, so every
transaction that writes a tuple row (append, removal, eviction) holds that
instance's row first. An eviction's `DELETE` takes tuple rows in scan order,
but no other transaction can hold a tuple row of an instance whose row the
eviction holds, so the only locks anyone waits for are instance rows, taken
in `instance_id` order: `ordered_no_cycle`'s hypothesis holds with tuple
rows left out. The server's deadlock test ("evicts and removes overlapping
tuples concurrently without a deadlock") now fails if the removal's instance
lock is dropped.

**jinaga-server now: each write one call (`8192b40`, 2026-12-23).** The
append, the removal and the eviction were each a transaction of several
statements sent one at a time (`BEGIN`, the instance lock, the insert or the
update and delete, `COMMIT`), so the backend held the instance row locks idle
for every round trip to its Node client. Each is now one call of a plpgsql
function (`jinaga_feed_log_append`, `_remove`, `_evict` in `setup.sql`), sent
outside a transaction block, so the call is its own transaction and commits
as it completes. Inside it, one query takes the instance rows
(`SELECT … ORDER BY instance_id FOR UPDATE`) and a second writes, touching
only the instances the first locked. The function is `VOLATILE`, so under
read committed the second query takes its snapshot after the locks are
granted and reads `W` and the tuple rows as the previous holder committed
them, which is what `State.step`'s `commit` computes from. The function
returns nothing between the two queries, and its writes are invisible to
other transactions until the call commits, so no state between the lock and
the commit is observable: the call is the model's `begin` followed by
`commit` (or `abort`, when the inserted-count check raises and the call rolls
back), exactly as the multi-statement transaction was. The lock order and the
argument under *Lock order* are unchanged. Two server tests show why the
write cannot be folded into the locking statement: a statement that waited
for the lock would read the tuples and `W` in a snapshot from before the
wait, and its append raises (or, for an eviction, leaves the previous
holder's rows behind).

**The protocol.** One transaction per append, at read committed:

```
append(batches):                          -- one transaction
  lock each instance row the batches name, in instance_id order,
    SELECT … FOR UPDATE                   -- held until COMMIT or ROLLBACK
  for each locked instance i:
    fresh := its tuples with no positioned row in i's log, each once
    insert fresh[k] at position W_i + 1 + k
      ON CONFLICT (instance_id, hashes)   -- a tombstone: take the position,
      DO UPDATE SET position = EXCLUDED.position WHERE position IS NULL
    W_i := W_i + |fresh|
  COMMIT                                  -- on any error: ROLLBACK
```

Readers do not change: one statement returns the rows with
`bookmark < position ≤ W` not removed, and the next bookmark. Removal does not
change: its own transaction, a tombstone when the row is not there yet. Every
positioned insert holds the instance's lock, so `fresh` is exact; only a
tombstone can meet the insert on the unique key, and it then takes the
position and stays removed (`Db.push` with `removed`). With the server's
`DO NOTHING` instead the position stays empty, which is safe but leaves a gap.

**The counter is one, not two.** Every writer on this path keeps the
positions `1 … W` with no gap, so `N = W + 1`, and nothing is ever pending to
observers: a transaction's insert and its `W` commit together, and nothing
another transaction sees is reserved. `FeedLog.lean` keeps only `W`
(`Db.mark`). The pending reservations, their statuses, the fence and the
`next_position` column are not needed once every writer takes this path.

**What is proved.** Over every interleaving of writers (`begin`, `commit`,
`abort`), removals and readers (`snap` then `read`), from any state
satisfying `Inv`: no two rows share a position or a tuple, every row is at or
below `W`, and every reader is caught up (below). The states the merged
protocol reaches from the empty log satisfy it (`reach_inv`), and so does a
state of the rolling upgrade once `N = W + 1` (`merged_switch`).

| requirement (#158 comment) | theorem | hypotheses |
|---|---|---|
| Unique, monotonic allocation; no hole from a rollback | `reach_dense`: positions are `1 … W` in commit order | reached from the empty log |
| Watermark monotonicity | `run_mark_mono` | none |
| No late publication | `no_late_publication`: a row of any later state at or below `W` is a row now | none |
| Watermark safety and maximality | `committed_visible`: every committed row is at or below `W`, and `reach_dense`: `W` is the last position | `Inv` |
| Read completeness | `caught`: every row at or below a reader's bookmark was served to it, unless removed | `Inv` |
| No row twice; a tuple once | `got_sorted`, `tup_nodup` | `Inv` |
| Deletion stability | `remove_stable`, `page_not_removed` | none |
| Rollback | `abort_restores` | none |
| The fundamental theorem | `delivered`: a reader that reads `x.pos` times with a positive limit receives committed row `x`, unless removed | `Inv`; `x` committed; the reader's open snapshot, if any, holds `x` at or below its `W` |
| Refinement of #158 (one way) | `merged_refines` | none |
| The rolling upgrade is safe | `inv158_reach`, `step158_grows` | none |
| The switch | `idle_iff`: `N = W + 1` exactly when nothing is reserved; `merged_switch`: from such a state, every row above holds | #158's invariant (`inv158_reach`); `N = W + 1` |
| Deadlock freedom | `ordered_no_cycle` | every transaction locks in one order |

A page is in position order (the statement's `ORDER BY position`), not commit
order: under #158 the two differ, and a log switched to the merged protocol
keeps #158's rows.

`delivered`'s bound is crude, one read per position, because the proof uses
only that every read of at least one row moves the bookmark: a full page to its
last position, a short one to `W`. Eventual publication needs no hypothesis
on other writers: a row is at or below `W` from the commit that inserts it,
so a writer that never finishes holds back no one's publication, only other
appends to the same instance, which wait for its lock. Writer independence
(#158's "a writer can complete without waiting for earlier writers") is given
up on purpose: appends to one instance are serialized.

**Refinement, one way.** `merged_refines`: every interleaving of the merged
protocol leaves the readers, their bookmarks and every page they were served,
as some interleaving of #158's three transactions (`State158.step`) does,
with nothing pending and `N = W + 1`. Each tuple the merged transaction
inserts is #158's `reserve 1`, `insert`, `complete` run back to back
(`push_refines`); the merged commit hides the states between them, which
only removes observations. The converse does not hold: #158 has interleavings
(a reservation pending while a later one commits) the merged protocol does
not. So what holds of every #158 reader holds of every merged reader. Of
#158, what is proved is `inv158_reach`: positions and tuples unique, no row
published below `W` late (`step158_grows`), and every reader served every row
at or below its bookmark, in position order, unless removed. Liveness of
#158 is not proved, and does not hold: a stranded reservation holds `W` back
until it is drained or the instance evicted.

**The switch, and a rolling upgrade.** The first statement of this section
said that after an upgrade "`W := W + |fresh|` is the same rule". It is only
when `N = W + 1` and nothing is reserved. jinaga-server at `8fec256` can
leave rows above `W` (the unique key on `feed_log_tuple` is on
`(instance_id, hashes)` only, not on the position): a reservation whose insert
committed and whose resolve never ran. Counterexample (`stranded-reservation`
in `vectors/feed-log-upgrade/`): `W = 4`, `N = 7`, stranded committed rows
`t5 @ 5`, `t6 @ 6`. A merged append of `t9` at `W + 1` inserts `t9 @ 5` and
sets `W = 5`; a reader at `4` reading one row gets `[t5]` and bookmark `5`,
and never receives `t9`. The mutant `unguarded` is that writer, and the
vector catches it.

The procedure proved safe (`State158.step`, `.append`):

```
merged append, during or after a rolling upgrade:  -- one transaction
  lock the instance rows, in instance_id order, FOR UPDATE
  for each locked instance i:
    if N_i ≠ W_i + 1: refuse (evict i)            -- something is reserved
    else: insert fresh at W_i + 1, …; W_i := W_i + |fresh|; N_i := W_i + 1
  COMMIT
draining a reservation left by a #158 writer:     -- #158's own resolve
  complete it if its insert committed, abort it if not
```

The check is made under the lock on every append, not once: while a #158
writer can still run it can reserve after any merged append, and the merged
append must keep `N = W + 1` so that the reservation starts above its rows.
`idle_iff` shows that `N = W + 1` holds exactly when no reservation is
pending, so reading the instance row is the whole check; a check of the
reservation table as well is redundant but harmless. Once every reservation is
drained, `N = W + 1` (the resolve that empties the pending list sets
`W = N - 1`), and `merged_switch` shows the state then satisfies `Inv`, so
every merged theorem above holds from it, gaps that #158 left included.
`inv158_reach` covers the whole upgrade: any interleaving of #158's four
steps, merged appends, removals and readers keeps #158's invariant. Instead
of refusing, a merged writer that finds a reservation may also append as
#158 does (insert at `N`, `W` by #158's resolve): that is #158's reserve,
insert and complete in one transaction, which `inv158_reach` covers too.

**Mutants** (`FeedLogMutants.lean`; each is caught by the named vector, and
`lake exe vectors` refuses a set that leaves one uncaught):

| mutant | breaks | caught by |
|---|---|---|
| `unlockBeforeCommit`: the lock released once `W` is read (an advisory lock released early); the next writer reads the committed `W` | `reach_dense` (two rows at one position), `delivered` | `unlock-before-commit` |
| `publishAtBegin`: `W` committed when positions are allocated | `no_late_publication`, `delivered` | `publish-at-begin` |
| `sequence`: positions from a sequence, outside the lock, not rolled back; `W` moved to the committer's last position (jinaga-server#203's hole) | `no_late_publication`, `reach_dense` | `commit-order`, `abort-leaves-no-gap` |
| `twoStatements`: a reader reads rows, then `W` in a later statement | `caught` | `snapshot` |
| `noDedup`: no unique key | `tup_nodup` | `appended-twice` |
| `noTombstone`: a removal marks only an inserted row | `remove_stable` | `remove-before-insert` |
| `unguarded`: the merged writer appends at `W + 1` and sets `N = W + 1` whatever is reserved | `inv158_reach` (two rows at one position) | `stranded-reservation` |

The lock must be held to commit: `unlockBeforeCommit` and `sequence` are the
two ways of letting a later allocation commit first, and both fail.

**Initialization.** The backfill (`initialize`, step 3) appends through the
same `append`, so through the same lock. A tuple both the backfill and a
writer append is appended once (`appended-twice`), and with the merged
protocol, with no gap. The argument that one of the two appends it (step 1
commits the instance row and its shape's count before the backfill snapshot;
a save committing after the snapshot finds the shape) reads only the order of
commits and statements, and does not change.

**Several instances.** A save that appends to several instances locks their
rows in `instance_id` order and holds them to commit. Readers read one
instance per statement, so the per-instance argument applies to each
instance unchanged (#158's comment, "feed non-atomicity"); the save's
transaction makes its instances' appends commit together, which no reader can
observe and no theorem needs.

*Lock order.* `ordered_no_cycle` gives deadlock freedom when every
transaction waits for a lock only while holding locks before it in one order.
The order must cover every row two transactions can both lock: instance rows
by `instance_id`, then tuple rows by `(instance_id, hashes)`. The theorem
takes locks as numbers, the ranks of that order; it does not model which
statement takes which lock, so each transaction's conformance is argued from
its SQL:

| transaction | instance rows | tuple rows | ordered |
|---|---|---|---|
| merged append | `SELECT … ORDER BY instance_id FOR UPDATE` | insert `ORDER BY instance_id, hashes` | yes |
| removal (`remove`) | none (reads them unlocked) | insert `ORDER BY instance_id, hashes` | yes |
| eviction (`evictWhere`) | one `UPDATE`, scan order | one `DELETE … WHERE instance_id = ANY(…)`, scan order | no (divergences 5 and 6) |

Locking instance rows in order is not enough: a removal holds tuple rows and
no instance row, so an eviction deleting tuples in scan order can wait for a
removal that waits for it. The eviction must lock its tuple rows with
`SELECT 1 FROM feed_log_tuple WHERE instance_id = ANY(…) ORDER BY
instance_id, hashes FOR UPDATE` before its `DELETE` (or the removal take the
instance rows in order first, `FOR SHARE`, which serializes it with
appends). #158's own writers lock reservation rows too, which the merged
protocol has none of; their order is not argued here.

**Divergences in jinaga-server at `8fec256`** (confirmed by reading the
code, and the sixth against Postgres in review; nothing is filed):

1. *The load test's reason for fix 3.* `RESULTS.md` says the reservation
   transaction can go "since saves are already serialized by the save lock".
   `afterSave` runs after the save commits (`postgres-store.ts`, the
   `committed` callback), when the save's advisory lock is released, so log
   appends are not serialized by it. The merged protocol is safe because of
   the instance row's lock, held to commit, and it serializes appends to one
   instance; its cost is contention on a hot instance, which the matrix's
   `W = 16` cells should show.
2. *Gaps.* The insert reserves `tuples.length` positions and inserts with
   `ON CONFLICT (instance_id, hashes) DO NOTHING`, so a tuple already logged
   (the backfill race) or already tombstoned leaves its position empty. Safe:
   a resolved gap. `reach_dense` does not hold of the server; with the
   protocol above it does.
3. *Stranded reservations.* A crash between reserve and resolve leaves a
   pending reservation that holds `W` until the instance is evicted (the
   module's own "Limits"). With one transaction, a crash rolls back and
   nothing is stranded; the reservation table, its fence and the abort path
   go once no #158 writer can run. Until then a stranded reservation makes
   `N ≠ W + 1`, and the merged writer must refuse (*The switch*).
4. *"Positions are never reused within a generation."* True of the three
   transactions. With one, a rolled-back append's positions are taken by the
   next, by design: they were above `W`, so no bookmark ever named them. The
   invariant to document becomes "never reused once published".
5. *Eviction's lock order.* `evictWhere` marks instances evicted with one
   `UPDATE … WHERE instance_id = ANY(…)` (or `fact_types && …`), which locks
   the rows in scan order, not `instance_id` order, while reserve and resolve
   lock with `ORDER BY instance_id FOR UPDATE`. So `ordered_no_cycle`'s
   hypothesis fails for an eviction of several instances against an append to
   two of them, and Postgres can abort one of them as a deadlock. Not a safety
   problem (a failed append evicts; a failed eviction is retried), but the
   merged protocol holds the locks across the insert, so the window grows. A
   `SELECT … ORDER BY instance_id FOR UPDATE` before the `UPDATE` closes it.
6. *Eviction's tuple delete.* The same `evictWhere` then runs `DELETE FROM
   feed_log_tuple WHERE instance_id = ANY(…)`, which locks tuple rows in scan
   order, while `remove()` takes tuple rows in `(instance_id, hashes)` order
   and no instance row. An eviction and a removal on the same instance can
   each hold a tuple row the other waits for; a review reproduced the
   deadlock against Postgres. The fix is above (*Lock order*). The previous
   version of this section, and the docstring of `FeedLog.lean`, said that
   locking instance rows in order sufficed; it does not.

Not divergent: `resolve` computes `max(W, min(P) - 1 or N - 1)` from the
reservations of the instance's generation under the lock, as
`Db158.resolve`; reads take `W` and the rows in one statement, or in one
`REPEATABLE READ` transaction when mapping a fact-id bookmark; removal is its
own transaction with a tombstone, as `remove` is.

**Not modelled.** Eviction and generations (so a refused merged append
leaves the log as it was, where jinaga-server evicts; a log rebuilt is a new log, and a
bookmark of an old generation restarts at 0); the fact-id bookmark crossing to
a log (`resumePosition`); crash recovery beyond rollback; the save and
`afterSave`'s inverses (which tuples an append carries). The last two, and
generations, are in "Feed log: crash recovery", below.

## Feed log: the watermark cache

jinaga-server (branch `claude/lucid-euler-834q9k` at `1124cbc`,
`src/feeds/feed-log/watermark-cache.ts`, `src/postgres/feed-log.ts`) answers
a caught-up read of a log from a per-process cache of the log's watermark,
without a database connection. `FeedLogCache.lean` states the protocol over
one instance, with generations and several processes, and
`Proofs/FeedLogCache.lean` proves it. Established by proof, the vectors of
`vectors/feed-log-cache/`, and the mutants of `FeedLogMutants.lean`.

**The protocol.**

```
read(process P, bookmark (g, p)):
  if P listens and its entry is (g, w) with p >= w:
    return no tuples, bookmark (g, p)          -- no database access
  t := P.seq                                   -- the token, before the statement
  page, (g', W) := one statement               -- from 0 if the log is not of generation g
  offer(P, t, (g', W)) when it returns:
    refused unless P listens and P.seq = t
    an entry of generation g' with a higher watermark is kept
invalidate(P): P.seq += 1; drop P's entry
  after each commit of P's own append or eviction, before its save returns
  on each notification delivered to P's listener (sent by every commit that
    moves a watermark or a generation, in its transaction; delivered in
    commit order, after any delay)
  when P's listener comes up, and when it drops (no entry is kept while it
    is down; the notifications sent meanwhile are lost)
```

**Safety needs none of the invalidation protocol.** `stutters`: after any
interleaving, the log and every reader are exactly as after the same events
without the cache, the reads the cache answered left out (`Skips`). A read
the cache answers changes nothing (`cached_read`), so it cannot skip or
repeat a tuple, whatever the entry holds; every theorem of the log without
the cache holds with it. An entry above the true watermark would answer no
reader at all (no bookmark passes the watermark); an entry below it delays
readers. So `watermark-cache.ts`'s "Safety" paragraph argues a property
that holds for a simpler reason, and the tokens, the invalidations and the
listener's flush are all for liveness. Requirement 1 ("the cached path never
advances a bookmark past an unreceived tuple") is `stutters`.

**Liveness is bounded by the save's return or the notification's
delivery, nothing stronger.**

| requirement | theorem | hypotheses |
|---|---|---|
| No skip: the tuples a reader receives are those it receives without the cache, up to delay | `stutters`, `cached_read` | none |
| A refill never lowers a cached `W` within a generation | `refill_mono` | none |
| A stale refill after an invalidation is impossible (token rule) | `offer_refused`; with `done_fresh`, `deliver_fresh` | none; reached |
| Own commit: once the save returns, the cache answers no bookmark below the mark it left | `done_fresh` | reached from the empty log |
| Other process: once its notification is delivered, the same | `deliver_fresh` | reached |
| The cache is stale only while a notification of the current mark is on its way | `stale_in_flight` | reached |
| An entry of generation `g` answers only a bookmark of generation `g` | `answers_le` | none |

`done_fresh` and `deliver_fresh` hold whatever happens after the save's
return or the delivery (`∀ es`), so the next read of a reader that has not
passed every position that commit published goes to the database, which reads
a state that includes the commit; a reader that has passed them has been
served every row of the commit, unless removed. That last step is `caught`
of `FeedLog.lean`'s log, which `Base` is within a generation; it is argued
here, not proved of `Base`, whose generations `FeedLog.lean` does not have. `stale_in_flight`
is the statement the listener's flush is for: with a notification lost and the
entry kept, the cache is stale with none on its way, for good.

The proofs carry two ghosts, a process's floor (the committed mark at its
latest invalidation) and each notification's mark (jinaga-server's payload
names the instance). The invariant `CInv`: the floor and every queued mark
are committed; an entry is live, at or past the floor, and the current mark
unless the current mark is queued last; and a read whose token is still the
process's count read at or past the floor, the current mark unless queued.
The floor never falls (`floor_mono`), and `done` and `deliver` move it to the
committed mark.

**Mutants** (`cacheMutants`; each caught by the named vector, which answers
differently in a page, not only in whether the cache answered):

| mutant | breaks | caught by |
|---|---|---|
| `noToken`: an offer is taken whatever invalidated since its token | `deliver_fresh`, `done_fresh` | `refill-after-notification` |
| `invalidateBeforeCommit`: a process invalidates when its append takes the lock | `done_fresh` | `invalidate-after-commit` |
| `keepWhileDeaf`: the entry is kept while the listener is down and when it returns | `stale_in_flight` | `listener-down` |
| `answerAcrossGeneration`: an entry answers a bookmark of any generation | `answers_le` | `generation` |
| `advanceBookmark`: an entry answers a bookmark of its generation below it, with its watermark | `stutters` | `cache-below-bookmark` |
| `lowerOnRefill`: an offer replaces the entry with a lower watermark of its generation | `refill_mono` | `refill-keeps-higher` |

`lowerOnRefill` breaks no liveness theorem: a lower watermark from a fresh
read is as fresh by `CInv`, and only answers more reads from the cache that
the database would have served. It is a requirement because those readers
would wait for a notification for no reason.

**Divergences in jinaga-server at `1124cbc`.** The cache follows the
protocol: the token is taken before the statement (`readLog`), every offer
checks it and the epoch, every own commit invalidates after its transaction
in a `finally` (`append`) or after it (`evictWhere`, `initialize`), every
transaction that moves a watermark or evicts notifies inside it, the listener
flushes on `listening()` and `deaf()`, and `answersEmpty` checks the
generation and returns the bookmark unchanged. Not divergent: the transition
to `ready` and the re-initialization of an evicted row do not notify, since
an entry comes only from a ready page and every re-initialization follows an
eviction that notified; `prune` refuses only more offers; a process that has
never initialized a log never listens, and so never caches.

1. *The notification can make the transaction that sends it fail.* Postgres
   refuses a `NOTIFY` payload of 8000 bytes or more ("payload string too
   long", confirmed against Postgres 16). `append` notifies
   `string_agg(instance_id::text, ',')` over every instance whose watermark
   it moves, and `evictLocked` the ids of every instance it evicts. A save
   that appends to roughly a thousand instances or more (seven-digit ids,
   about 8 bytes each) fails its append; `keepLogs` then evicts the same
   instances, whose notification is as long, so the eviction fails, and so
   does its retry on a pooled connection. The logs stay ready without the
   save's tuples, which no reader then receives: a violation of the log's
   own `delivered`, caused by the cache's notification. `evictAll` fails the
   same way past about a thousand live instances. The model assumes a commit
   can always notify. Fix: notify in chunks under the limit (several
   `pg_notify` calls in the same transaction are delivered together, in
   order), or notify a fixed token such as the empty payload or the shape
   and let a listener drop every entry. Found by reading the code; the limit
   was confirmed against Postgres, the server's path was not run.

**One process per database (jinaga-server `3fc146d`).** jinaga-server now
assumes one process per database, as the replicator's image (which wraps
the Postgres image) deploys it, and the cross-process code is removed: no
commit notifies, no process listens, and the cache is invalidated only by
the process's own appends, evictions and ready marks, after their commits
(the token rule stays, since reads and commits run concurrently on pooled
connections). Divergence 1 above no longer applies: the code that sent the
payload is gone. The deployed configuration is the one-process case of the
model: one process, listening from the start (`listen` once, never `deaf`:
the server caches without a listener), every commit its own and followed by
`done`. In the model a commit also queues a notification to its own
process; the server never delivers one, which is an interleaving in which
`deliver` does not occur. The theorems quantify over every interleaving, so
they cover these: `stutters`, `refill_mono`, `offer_refused` and
`answers_le` hold unchanged, and `done_fresh` is the liveness bound (a
save's own return), as it was for a process's own writes. `deliver_fresh`
and the listener's flush (`keepWhileDeaf`) have no counterpart in one
process, and `stale_in_flight` says nothing there, since the ghost queue
keeps the undelivered marks. The proofs are unchanged.

**Not modelled.** Several instances (jinaga-server keeps one entry and an
invalidation sequence per instance; with one instance they are one count);
`prune` and `setEnabled`; the evicted and initializing states, in which reads go to the fallback; the fact-id bookmark
crossing to a log (its read offers like any other database read).

## Feed log: crash recovery

jinaga-server (branch `claude/lucid-euler-834q9k` at `c75ee2b`) appends to its
feed logs after the save commits, on the save's connection: `afterSave` runs
the inverses, then one call of `jinaga_feed_log_remove` and one of
`jinaga_feed_log_append`, each its own transaction. Nothing reruns that work
if the process dies between the save's commit and the calls' commits
(`feed-log.ts`, "Limits", citing #210's outbox), and nothing reconciles at
startup, so the log stays `ready` without the save's tuples, or serving a
tuple a lost removal should have marked. A swallowed failure of the eviction
that recovers a failed append (`keepLogs`' `catch`) leaves the same gap in a
running process, and so does a save whose insert commits and whose reply is
lost (divergence 4). `FeedLogRecovery.lean` states the fix, a durable
high-water mark with a lookup of failed saves and an epoch fence;
`Proofs/FeedLogRecovery.lean` proves it. Established by proof, the
vectors of `vectors/feed-log-recovery/`, and the mutants of
`FeedLogMutants.lean` (`recoveryMutants`).

**The merged model covers no crash.** `FeedLog.lean`'s steps are a writer's
`begin` and `commit` (the call), `abort` (a rollback or a lost connection),
a removal, and a reader's `snap` and `read`. An append is a list of tuples
handed to `begin`; which tuples, and whether a save's tuples are ever
appended, is outside the model ("Not modelled": crash recovery beyond
rollback, the save and `afterSave`'s inverses). `abort_restores` is the only
crash the model has: an uncommitted call rolled back. Its theorems hold of
whatever appends occur, so they say nothing of an append that never runs.

**The model.** One instance, over a feed given as a list of possible tuples,
each the facts it holds and the witnesses that would exclude it (one
unnested negative level, the shapes jinaga-server logs, so a removal is
permanent). A save commits a fact with an id above every committed id (the
save lock), if the epoch its insert carries is the durable one; its result
comes back later (`ret`), in any order with other saves', or its failure
does (`lost`), whether or not it committed, and the process looks its facts
up. A fact's log work is four steps: `generation` (the instance's generation
noted), `query` (the inverses, at the committed graph, a prefix of the ids
since ids commit in order, so a *horizon*, perhaps of a later generation),
`remove` and `append` (the two calls, each writing only if the generation
noted still holds). `fail` rolls a call back and starts the fact's work
over. `crash` drops the process's memory and every uncommitted step, but
not its inserts in flight, which may still commit (the ghost `flight`, each
with its epoch). `fence` bumps the epoch while the process is down;
`recover`, only after it, makes every committed fact above `m` pending.
`deploy` is a re-initialization followed by `m :=` the largest committed id.
`reinit` evicts the instance and initializes it again over the committed
facts, in a new generation, with its readers starting over (atomic: the
order of `initialize`'s own steps is argued in `feed-log.ts`, not here).

**The protocol jinaga-server must implement.**

```
durable: m, one row (feed_log_mark.high bigint), in the store's schema;
         epoch, one row, bumped only at startup
memory (lost in a crash): known; the epoch this process holds;
                          outstanding saves, each with a floor;
                          pending facts, each with its work's phase

issue a save:      record it outstanding with floor := known; its insert
                   carries this process's epoch, and
                   jinaga_insert_under_save_lock refuses it, once it holds
                   the save lock, unless that epoch is the durable one
save returns ids:  its facts become pending; known := max(known, its ids);
                   then drop it from outstanding
a save fails:      keep it outstanding; look its facts up by hash; each
                   found with an id above its floor becomes pending (known
                   := max(known, its id)); only then drop it from
                   outstanding. If the lookup fails, keep the floor and
                   retry, or treat the failure as a crash. The failed save
                   must no longer be able to commit (assumption 9)
a fact's work:     note the generation of every instance the fact's
                   shapes log; then query its inverses (after its commit);
                   call remove, then call append, each writing an instance
                   only if its generation is the one noted;
                   then the fact is no longer pending
a call fails:      roll back; the fact stays pending and its work reruns
                   from the queries (no eviction is needed)
advance m:         m := GREATEST(m, bound), where
                   bound = min(known, every outstanding floor,
                               every pending fact id - 1)
                   at any time: in its own transaction, or inside an append
                   call (computed before it is sent, with that call's facts
                   counted done)
startup:           under the save lock, epoch := epoch + 1, and hold it;
                   only then known := max(fact_id); every committed fact
                   with fact_id > m is pending; then serve. The pending work
                   runs through the same calls, in any order, concurrently
                   with new saves; m advances as it clears, and reaches
                   max(fact_id) once nothing is pending (quiet_advance).
deployment:        no m row yet: evict every log and initialize it again,
                   then m := max(fact_id); then startup as above
```

Why each part is there:

- *The floor.* Saves run on different connections, so save B's result can
  come back before save A's although A committed first with the smaller id.
  A rule that reads only the facts it knows of (`min(pending) - 1`, or the
  largest known when none is pending) moves `m` past A's fact before the
  process knows it exists; a crash then loses it (`out-of-order-return`,
  mutant `noFloor`). An outstanding save's ids are above the floor, because
  every id known when it was issued committed before it began.
- *Done means committed.* A fact counts against `bound` until its append
  call has committed. Counted done once queried, `m` passes a fact whose
  calls die in the crash (`mark-before-commit`, mutant `earlyMark`). Writing
  `m` inside the append call, or after it, are both safe; writing it before
  is not. A lower `m` is always safe, so concurrent writes need only
  `GREATEST`.
- *Not the largest completed id.* Work completes out of fact-id order
  (`out-of-order-completion`, mutant `maxCompleted`).
- *Recovery reruns removals too.* A lost removal is never made otherwise
  (`replay-removal`, mutant `noRemoveReplay`).
- *Idempotence.* A rerun meets tuples its earlier run positioned; the unique
  key, `DISTINCT ON`, the positioned `NOT EXISTS` and the tombstone rule
  absorb them (`replay-dedupe`, mutant `noDedup`, which breaks `reach_log`).
- *The generation.* See divergence 2 below (`stale-generation`, mutant
  `noGeneration`). Noted before the queries, it may be older than the graph
  they read: a re-initialization in between leaves the fact's calls of an
  older generation, so they write nothing, whatever horizon was read, and
  the backfill covers the fact (`generation-noted-before-reinit`; the
  model's `generation` and `query` are separate steps, so this is a case of
  every theorem, not an argument beside them).
- *The lookup of a failed save.* An insert can commit and its reply be lost.
  Dropped with its floor, the save's facts are unknown to the process: `m`
  passes them once a later save returns, and nothing works them, with no
  crash (`lost-reply`, mutant `dropLost`, jinaga-server at `c75ee2b`). The facts
  found are above the floor (every id at or below it committed before the
  save began), so they are this save's; a fact the lookup finds at or below
  the floor existed already and is another save's work.
- *The epoch fence.* A dead process's insert can still be waiting for the
  save lock when the new process starts, and commit after recovery has read
  `max(fact_id)`: no live process knows of it, and `m` passes it
  (`late-commit-fenced`, mutant `noFence`). Bumped after `known` is read,
  the epoch leaves the same window between the read and the bump
  (`late-commit-before-fence`, mutant `fenceAfterRead`). The refusal must
  come after the insert takes the save lock: checked before, an insert
  waiting on the lock passes the check and commits after the bump.
  `admitted_awaited` states what the fence buys: while the process is live,
  every insert that can still commit is one it issued and awaits.
- *Advance computed early.* `bound` never falls but in a crash or a
  recovery (`bound_mono`), so a value computed earlier (inside an append
  call, before it is sent, with that call's facts counted done) is at or
  below `bound` when it commits, and raising `m` to anything at or below
  `bound` keeps the invariant (`inv_raise`); `early_advance` states the
  two together. A crash between the computation and the commit loses the
  uncommitted write.
- *Deployment.* With every log re-initialized, every committed fact is done
  in the new generation, so `m := max(fact_id)` keeps the invariant whatever
  `m` was (`inv_deploy`; `deploy`, mutant `deployNoEvict`, which sets `m`
  without the eviction).

**Theorems** (`Proofs/FeedLogRecovery.lean`; every interleaving of saves,
results in any order, work completing in any order, failed calls, crashes at
any point, saves of a dead process committing after it until the fence,
saves whose reply is lost, recoveries, re-initializations and deployment;
none takes a hypothesis on the feed):

| requirement | theorem |
|---|---|
| (a) Once the live process has nothing outstanding or pending, a reader may be served exactly the feed's results over the committed facts, what a fresh backfill holds | `quiet_exact` |
| `m`'s meaning: every committed fact at or below `m` has had its work committed | `high_safe` |
| The live process knows of every committed fact whose work is not committed | `pending_cover` |
| Once quiet, the next advance sets `m` to the largest committed id | `quiet_advance` |
| (b) Every reachable log and its readers is a state the merged append reaches from the empty log, so `reach_inv` (positions and tuples unique, every row at or below `W`, readers caught up) and `reach_dense` hold through crashes, recoveries and re-initializations | `reach_log`, `recovery_inv`, `recovery_dense` |
| A replayed tuple lands above `W`, out of fact-id order, behind no bookmark | `replay_above` |
| (c) No gap for any reader: after a crash and recovery, once quiet, every result tuple holds a row, and a reader that keeps reading from any bookmark is served it unless it is removed meanwhile | `recovered_delivered` |
| (d) Removals and appends of the same tuples, replayed in any order, serve the same tuples | `content_perm` |
| The fence: while the process is live, every insert that can still commit is one it issued and awaits | `admitted_awaited` |
| `bound` never falls but in a crash or a recovery; `m` may be raised to a bound computed before any run without one | `bound_mono`, `inv_raise`, `early_advance` |
| Deployment: after a re-initialization, `m :=` the largest committed id keeps the invariant | `inv_deploy` |

`reach_log` is a simulation: each step but a re-initialization is a run of
the merged model's events on the log (`step_log`), and a re-initialization is
the merged model's backfill from the empty log. So "evict every log at
startup" needs nothing new: it is a re-initialization, and every theorem
above covers it (`evict-at-startup`); readers of an old generation start at
0, which `delivered` covers from the empty log.

The proof's invariant (`RInv`) carries two ghosts: the facts whose work
committed in the current generation, each with the horizon its removal read
(the backfill's horizon for the facts it covers), and the saves committed
whose result has not come back. A positioned tuple was in the results at a
horizon of this generation (`pos`); a removed tuple is excluded (`rem`); a
tuple whose last fact's work is done holds a position or is excluded
(`cover`); a done fact's removal is in the log unless the backfill covers it
(`done`). Exactness at a quiet state is then a comparison of horizons: a
positioned tuple excluded by a witness whose last fact `g` is done was added
at a horizon `a`; if `g`'s removal read a horizon `r ≤ a` the witness was
visible to the add, else `r > a` and the removal saw the tuple. Since every
committed graph is a prefix of one commit order, any two horizons compare,
which is all that a replay at a later graph, out of order, needs.

**Mutants** (`recoveryMutants`; each changes the final committed facts,
rows, removed tuples, `m` or a reader's rows of the named vector):

| mutant | breaks | caught by |
|---|---|---|
| `maxCompleted`: `m` := largest fact id whose work completed | `high_safe`, so `quiet_exact` | `out-of-order-completion`, `out-of-order-return` |
| `noFloor`: `bound` ignores outstanding saves | `high_safe` | `out-of-order-return` |
| `earlyMark`: a fact counts done once queried (`m` written before its calls commit) | `high_safe` | `mark-before-commit` |
| `noRemoveReplay`: recovery reruns only appends | `quiet_exact` | `replay-removal` |
| `noDedup`: an append inserts a tuple already positioned | `reach_log` (unique tuples) | `replay-dedupe` |
| `noRecovery`: nothing reruns at startup (jinaga-server at `c75ee2b`) | `pending_cover`, so `quiet_exact` | `crash-before-work`, `mark-before-commit`, `reader-across-crash` |
| `noGeneration`: a call writes whatever generation the instance is in (jinaga-server at `c75ee2b`) | `quiet_exact` | `stale-generation` |
| `dropLost`: a failed save is dropped, floor and all, without the lookup (jinaga-server at `c75ee2b`) | `pending_cover`, so `quiet_exact` | `lost-reply` |
| `noFence`: an insert is admitted whatever its epoch | `admitted_awaited`, `pending_cover` | `late-commit-fenced` |
| `fenceAfterRead`: recovery reads `known` before the epoch is bumped | `admitted_awaited`, `pending_cover` | `late-commit-before-fence` |
| `failDone`: a failed call drops the fact from the pending work | `pending_cover`, so `high_safe` | `failed-call-retried` |
| `deployNoEvict`: deployment sets `m` without evicting the logs | `high_safe` | `deploy` |

The generator also checks `quiet_exact` on every vector: each ends quiet,
serving exactly the feed's results.

**Assumptions the server must enforce** (each is a guard or a step of the
model):

1. One process per database: no save, call or advance from another live
   process (`issue` requires the process up; `recover` runs only when it is
   down). A dead process's inserts in flight may still commit until the
   fence, and the fence refuses them after (`save` requires the durable
   epoch); its calls and advances are each one transaction, so one in
   flight commits before the fence or not at all, and either is a step the
   model already allows a live process. Recovery must bump the epoch, then
   set `known` and the pending facts, before the first save is issued; its
   reruns may then interleave with new saves.
2. Fact ids commit in id order, above every committed id (`save` requires
   `i > top`): the advisory save lock, with ids taken inside it. Ids are
   positive and never reused.
3. `known`, the floors and the pending set live in the process's memory and
   change only as above: `known` rises only from a save's returned ids or
   from recovery's `max(fact_id)`, never from a read of the fact table
   while saves are outstanding.
4. A fact's inverses run after its save commits, and each reads committed
   state (read committed, one statement a snapshot). The model gives a
   fact's queries one horizon; the proof reasons tuple by tuple, each
   tuple's membership decided by one statement from one fact, so a
   statement per inverse, each at its own snapshot, is covered by the
   argument, not by the theorem's text.
5. The removal call commits before the append call, and the fact is not done
   until every call it needs has committed (none, if its inverses return
   nothing or no logged shape pins its type). Every save is tracked
   outstanding, whether or not a logged shape pins its types: its ids still
   count against the floor.
6. Both calls write an instance only in the generation it had before the
   fact's inverse queries began.
7. A failed call leaves the fact pending. Evicting instead is also safe if
   the fact stays pending; marking it done is not.
8. The logged feeds have at most one, unnested, negative level, so a removal
   is permanent (already a shape restriction of `analyzeShape`).
9. A save the live process has learned failed can no longer commit (`lost`
   removes it from `flight`) before its lookup runs. The fence does not
   cover this: the save carries the live epoch. A failed reply whose
   backend may still be waiting for the save lock, or still running the
   insert, must be settled first: for instance, by terminating that backend
   (`pg_terminate_backend`) and waiting for it to exit before the lookup, or
   by treating the failure as a crash (a restart bumps the epoch). Without
   it, the lookup finds nothing, the floor is dropped, the insert commits
   after, and `m` passes its facts: the gap `dropLost` shows, reached
   through a late commit instead of a lost reply.
10. The epoch check is inside `jinaga_insert_under_save_lock`, after it
    acquires the lock, and the startup bump takes the same lock, so every
    insert serializes with the bump: it commits before the bump, and
    recovery's `max(fact_id)` reads it, or it is refused.

**Divergences in jinaga-server at `c75ee2b`** (found by reading the code,
divergence 4 reproduced on the model; each confirmed by a test of
`integration-test/jinaga-test/feed-log-recovery.test.js` that fails at
`c75ee2b`, and all four fixed at `4753cd0` on the same branch, where those
tests and the 17 vectors of `vectors/feed-log-recovery/` at `0bb970b` pass
against the server). Both commits are jinaga-server branch work on the feed
log, not on its `main`: the divergences were found in code that had not
merged, and fixed in the same work before it did, so no issue is filed.

1. *The crash gap.* As described above: no durable record of which facts'
   log work committed, and no reconciliation at startup (`noRecovery`).
   Also, after a failed append, `keepLogs` evicts; if that eviction fails on
   the save's connection, the retry on a pooled connection is swallowed
   (`.catch(e => Trace.error(e))`), and the log stays ready without the
   save's tuples for the life of the process and beyond. Fixed at
   `4753cd0`: `feed_log_mark`, startup recovery, and a failed call that
   leaves its facts pending and reruns them.
2. *A call can write into a newer generation.* `keepLogs` runs the inverses
   first, then looks up the instances by key, then calls. An instance
   evicted and initialized again in between keeps its `instance_id`
   (`initialize`'s `ON CONFLICT (instance_key) DO UPDATE … generation + 1`),
   and `jinaga_feed_log_append` locks every instance not `evicted`,
   initializing included, and writes the instance row's current generation.
   So an add queried before a witness committed lands in the new
   generation, after the witness's removal went to the old one (or found no
   live instance) and the backfill left the tuple out: the tuple is served
   though the witness excludes it, until the next eviction
   (`stale-generation`). The window is the time from a save's inverse
   queries to its calls, across an eviction and a re-initialization, so it
   is rare, and it needs no crash. Fix: assumption 6, e.g. read the live
   instances' generations of the shapes concerned before the inverses (or
   keep them in memory, which one process per database makes exact) and
   lock `WHERE instance_id = ANY($2) AND generation = <noted>`. Fixed at
   `4753cd0`, with the generations kept in memory.
3. *An initialization interrupted by a crash is never finished.* Step 1
   commits the instance `initializing`; a crash before step 4 leaves it so.
   On the next run `initialize`'s insert updates only an `evicted` row, so
   it returns `isReady` (false) and the instance is never logged again until
   something evicts it. Not a safety problem (an initializing log serves no
   reader). Recovery should evict every instance left `initializing`.
   Fixed at `4753cd0`: startup evicts them.
4. *A save whose reply is lost is never logged, with no crash.*
   `PostgresStore.save` runs `afterSave` in `withThen`'s second callback,
   which runs only once the first has resolved and committed. If
   `jinaga_insert_under_save_lock` commits and its reply is lost (a dropped
   connection, a timeout that fires after the commit), `save` rejects and
   `afterSave` never runs. The client's retry finds the facts already
   stored (`findExistingFacts`), so it has no new facts and runs no
   `afterSave` either. The log stays ready without the save's tuples, or
   serving a tuple its removal should have marked, for the life of the
   process and beyond (`lost-reply`, mutant `dropLost`). On the model,
   `[⟨[1],[]⟩, ⟨[2],[]⟩]` with save 1 lost and save 2 returned and worked
   ends quiet at `m = 2`, facts `[1, 2]`, serving only tuple 1: `high_safe`
   and `quiet_exact` both fail. Fix: the lookup step of the protocol, and
   assumption 9. Fixed at `4753cd0`: each save carries a token, and
   `jinaga_revoke_save` revokes it and looks the save's facts up in one call
   under the save lock, so the insert committed before and is found, or is
   refused after (no `pg_terminate_backend`, no polling).

How `4753cd0` meets the model where it is not literal: startup is `fence`
and `recover` at once (one transaction under the save lock), and deployment
(no `high`) evicts every log and leaves it to be initialized again on
demand, served by the fallback meanwhile. Recovery and a failed call rerun
pending facts in batches of up to 200, so one call carries several facts and
several instances, the case "Not modelled" names. A call that fails three
times in a row evicts the logs of its facts' types, which stay pending
(assumption 7 allows it). More than 100,000 facts above `m` at startup are
treated as deployment. A store meeting JF001 from another store of the same
process on its schema (tests open several) recovers again and retries the
save: assumption 1 is still the server's, not enforced across processes.
jinaga-server `b2b8798` measures it (`integration-test/load/RESULTS.md`,
"Crash recovery"): no measurable save-path cost, `m` 5–42 facts behind
`max(fact_id)` at 90–530 writes/s, and reruns at about 0.2 ms per fact.

**Not modelled.** Several instances (a call writes all of a save's
instances in one transaction, so done-ness per fact is the same event for
each); several facts per save (one floor and one result for all of them);
`initialize`'s own steps; an instance evicted and not yet initialized again
(its reads go to the fallback); the fact-id bookmark crossing to a log.

## Where the proof effort went

| file | what it proves |
|---|---|
| `Locality.lean` | Evaluating matches depends only on the labels they use. |
| `SplitPaths.lean` | A step, and a walk of at least one step, land on a fact of a known type. |
| `Derivation.lean` | The tail's givens, derived as used labels in scope, are closed; every label a well-formed, scoped list of matches uses is ordinary. |
| `Main.lean` | Two environments agreeing on a scope give the same projected results. |
| `WellFormedCheck.lean` | The executable check decides `WellFormed`. |
| `Basic.lean`, `Scoped.lean` | Helper facts, and the definitions of well-formedness. |
| `Proofs/Store.lean` | `authGraph`'s retyping keeps the given out of every candidate list and every walk of at least one step; `store_denies`/`store_correct`. |
| `Proofs/Hoist.lean` | The split agrees with the reference semantics, for every well-formed specification, at any nesting depth. |
| `Proofs/Maintain.lean` | A held set re-checked on covering candidates equals the result; re-checking in turn on one graph is re-checking at once; graphs holding the same facts give the same results. |
| `Proofs/Inverse.lean` | `shakeTree`'s rotation loop always stops within the length of the suffix it rotates. |
| `Proofs/Fresh.lean` | A fresh batch changes no walk that starts outside it. |
| `Proofs/Candidates.lean` | Every result a fresh batch changes is a result of one of the inverses, given one of the batch's facts. |
| `Proofs/Reorder.lean` | Matches are a conjunction, so a checked arrangement has the same solutions; flattening an `exists` keeps them; the arrangement `orderFromPin` makes is navigable from the new fact and the givens. |
| `Proofs/Exact.lean` | Two match lists over the same unknowns read as one are a conjunction; the exact inverses are sound on the new graph and complete, so a stream that applies their changes is exact. |
| `Proofs/CanonOrder.lean` | The canonical order reads what the specification reads, keeps every descendant well formed, distinct and walkable, so cover, convergence, deferral and distinct labels hold of `canonFeeds`. |
| `Proofs/CanonWriting.lean` | Every writing of a well-formed read, its givens named once, has feeds in canonical order of the same keys (`canonFeeds_writing`): the canonical order, the spread and the collapse commute with a legal renaming that fits the labelling, and two specifications of one view have one canonical order. |
| `Proofs/DistinctLabels.lean` | Renaming reused labels keeps well-formedness, rootedness and results, at every depth, establishes `DistinctLabels`, and changes a specification that repeats nothing, its givens' names included, not at all; the inverses, the split and reducing conditions on a given keep `DistinctLabels`. |
| `Proofs/Stream.lean` | The candidates cover every change a replica reads, a replica that notifies each fact of a batch is exact, and a re-checking stream is exact. |
| `Proofs/GivenConditions.lean` | Reducing conditions on a given to a match keeps what a replica reads, so the stream of a conditioned specification is exact. |
| `Cascade/CMap.lean`, `Json.lean` | Sorted maps with the same lookups are equal; the encoding of JSON values is injective, so it orders and compares them. |
| `Proofs/Cascade/Tree.lean`, `Step.lean` | `apply` keeps a tree well formed and takes equivalent trees to equivalent trees; correct steps compose, and a pipeline's output depends only on its input. |
| `Proofs/Cascade/MapProps.lean` | `dropProperty` and `defineProperty`, which change the props of one level. |
| `Proofs/Cascade/Aggregate.lean` | The aggregates (`sum`, `count`, `min`, `max`, `average`): forwarding each event and changing the aggregate of each affected parent. Correctness holds for any function of the contributing children's values; the denotation needs it to ignore their order. |
| `Proofs/Cascade/GroupBy.lean` | `groupBy` at the root, including the move that #29 broke. |
| `Proofs/Cascade/Filter.lean` | `filter` at the root: visibility is local to a subtree, and admitting or evicting it is exact. |
| `Proofs/Cascade/Input.lean` | Composed keys are unique; the input's events are always accepted and take it to what it received; pipelines are correct and order independent over what a caller does. |
| `Proofs/Cascade/Session.lean` | Nested arrays that hold a tree hold each node where the placement index locates it; located events keep them holding the tree; queueing and flushing keep the session's invariant, and recording a placement after the push would drop a child. |
| `Proofs/Cascade/Sig.lean` | Each step emits only what its descriptor declares can change or move; keeping a signature composes, so a subscriber to a pipeline's descriptor hears every event. |
| `Proofs/Cascade/Cache.lean` | The TypeScript caches of `groupBy`, the aggregates and `defineProperty` emit exactly the model's events, so the steps as written are correct. |
| `Proofs/Cascade/Flatten.lean` | `flatten` at the root is correct: parents' changes and moves reach their rows, and a moved child takes on its new parent's values; it emits only what its descriptor declares. |
| `Proofs/Cascade/Ordered.lean` | A step that overwrites properties with values computed from the input is correct for any values; `cumulativeSum`, `replaceToDelta` and `pickBy*` are instances, their values ignore list order under a strict total order, and they match the TypeScript's sorted list or heap. |
| `Proofs/Cascade/Sources.lean` | Each source's correct pipeline, run on its own tree, is correct for the sources; a correct join composes with what comes before and after it, and its output does not depend on how the sources' events interleave. |
| `Proofs/Cascade/Enrich.lean` | `enrich` is correct for any event in either source, and its copies depend only on what the secondary holds. |
| `Proofs/Cascade/Pipeline.lean` | A five-step pipeline is correct and independent of arrival order, from the steps' theorems alone. |
| `Proofs/Feeds.lean` | A feed has only path conditions, so a tuple new to a feed binds a new fact. |
| `Proofs/Cursor.lean` | Paging by bookmark keeps a replica caught up from the first page to an empty one while the graph grows. |
| `Proofs/FeedLog.lean` | The feed log appended in one transaction: positions `1 … W` with no gap, no late publication, every row at or below a bookmark served, a reader that keeps reading receives every committed row, refinement of #158's three transactions, and no lock cycle under one lock order. |
| `Proofs/Cover.lean` | A flat level, then any level, agrees on a replica holding what its feeds deliver; every flat feed is scoped and binds each label once; a replica holding what the flat feeds deliver finds the replicator's solutions. |
| `Proofs/Content.lean` | The content store's read and write meet SEC-1 to SEC-5 for every policy, after any history of saves and uploads; an admitted reader is served and an authorized upload stored. |
| `Proofs/ContentCache.lean` | A cache of read decisions that drops an entry on every fresh batch whose inverse candidates name its key or user never changes an answer, so SEC-1 holds at every read (SEC-7, pointwise). |
| `Proofs/ContentHold.lean` | A read held while Reactive and woken on invalidation is answered with the object only when admitted, never 403 while Reactive, with the object as soon as a save admits it, and the same way whatever objects are stored; waking on invalidation is waking on every save. |
| `Proofs/Children.lean` | The feeds of a specification are the flat feeds of its descendants; so each requirement holds with child specifications, the replica reads their results at every depth, and a replica that has paged every feed converges. |

The redesign changed the proofs less than it changed the definitions. The
derivation of the tail's givens fell from 386 lines to 344, and no longer needs
the tail's own labels to be disjoint from its givens. `SplitPaths.lean` grew from
264 lines to 285, because the labels are now numbered by position and the
induction carries the index. The proofs lost the fresh-name search and its
pigeonhole argument, and every lemma about labels "declared anywhere". The
definitions, which a port must read, are where the reduction shows: 417 lines
became 350, with the check included.

## Not covered

`time` projections, and a projection that is a single field or hash, are not modelled; `field` and `hash` components are, read as the fact they name (jinaga-spec#83). Child specifications in a
projection are read, with their results, only by feeds (`Specification.Reads`).
`evaluate`, which the split, the store and the inverses are proved against,
reads a projection's rows; a child specification adds none. What those
algorithms do take from a child specification is its labels. The split's tail
is given the labels a child joins (`tailGivenAt`), and the label for conditions
on a given avoids every label a child names (`givenConditionsLabel`), both
through `Projection.allLabels`. Their theorems do not mention a child's
results: the inverses of a child specification (`invertProjection`) are not
ported. In the cascade model: `groupBy`,
`filter` and `flatten` below the root; and the caches of the steps other than
`groupBy`, the aggregates and `defineProperty`. Conditions on givens are modelled for the inverse algorithm and
the stream, not for the split. Feed identity is defined and proved
(jinaga-spec#115, #129, `Feed.key_eq_iff`, from `canon_sound` and `Form.key_complete`); distribution
soundness is not started. What wakes a feed's stream is modelled
for whole pages (`Wake.lean`, jinaga-spec#102); bookmarks, paging and the
stream session's waitlist are not.
