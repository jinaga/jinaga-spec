# Status and standing decisions

What a new session (local or cloud) needs to know that the code and
`docs/findings.md` don't say. Facts about open work carry the date they were
last checked; check the issue before acting on one.

## Standing decisions

- **Feeds: convergence, then distribution, then purge, then minimal sharing**
  (decided by the user 2026-12-12, jinaga-spec#165 T18). Production cuts the
  placed form with cut G since T18b, and the gaps that can be fixed are fixed
  in this order; a higher priority wins over a lower one:
  1. *Convergence.* A client receives enough tuples to produce convergent
     results: monotone cover (`MonotoneCover`, `Specification.feeds_monotone`).
     An exclusion's witness is delivered whenever an earlier, down-closed
     state could have shown a row through it, even when another exclusion
     also applies, so a cut whose excluding feeds guard each other (cut B',
     cut W) is ruled out.
  2. *Distribution.* Distribution rules are enforced, so a client never
     receives details of entities it is not permitted to receive. Enforced
     through cut G and the two grant refusals (T18b); that cut G passes the
     check P follows from is checked, not proved.
  3. *Purge.* Purged facts are not in feeds (T19): proved of cut G under
     purge conditions (`feedsUnder_purge`, from `withholdPChecks` under the
     purge tags and `purgeSpares`); the replicator's policy does not carry
     purge conditions yet, so production's feeds are unchanged.
     `purgeSpares` is a hypothesis per graph and root that no check on the
     read's text implies (`purge-untyped-descendant`,
     `purge-two-valued-role`): a sound check needs the model's roles and a
     hypothesis that the graph conforms. Purge on save (explored
     2026-12-15) makes requirement 3 a property of the store, but
     convergence after the replica's own purge is then false
     (`check-feeds purge`, four histories): the gap moves to requirement 1.
     Trigger fetching (explored next, 2026-12-15) closes those four, but no
     store of facts alone both converges and ignores arrival order, even
     for one purge condition; a purge record per root passes every screen.
     Decided (2026-12-15): T19 lands as it stands, with no purge guarantee
     in production; purge records are the next stage, T19b
     (`docs/tiers.md`, T19, "Trigger fetching").
  4. *Minimal sharing.* Share only what 1 to 3 need. A read-side send beyond
     what a withholding rule permits is a load matter, measured and
     documented, not refused.
- **T19 lands as it stands; T19b is guarded reads and purge on save**
  (decided by the user 2026-12-15, jinaga-spec#165). T19 gives no purge
  guarantee in production: the replicator's policy carries no purge
  conditions, and `feedsUnder_purge` holds under `withholdPChecks` and
  `purgeSpares`. History: T19b first specified purge records (a per-root
  record of the ids each purge spares, read by a replica holding the
  root). It stopped on who may read a record: permitted by `/load`'s reach
  the design does not converge (`reachSmallest`, three facts, `check-feeds
  purge`), and every permission that converged needed per-reader state or
  treated holding an id as permission. Purge records were dropped
  2026-12-15 for scalability; see guarded reads, below, and
  `docs/tiers.md`, T19b, "Purge records".
  **Guarded reads** (decided by the user 2026-12-15): no per-purged-fact ids, no per-reader replicator state,
  holding a hash is never permission, and the replicator never uses fact
  types, roles or arity. Every replica purges each root on save
  (`savePurged`); reads are guarded (`Specification.isGuardedRead`: no
  given of a root type, each match of a root type in the read and its child
  specifications carries its purge conditions, no other condition holds a
  path through a root type, and no other condition holds a match of a
  root type: the conservative clause, kept 2026-12-16 after three
  narrower forms were each refuted by review; narrowing it needs the proof
  of trigger delivery); purge conditions are of #20's shape (`isShaped`, a hypothesis of the store and of convergence), topped
  (`isTopped`, whose need is open) and unchained (`isUnchained`, no trigger
  is a root: needed by trigger delivery, its need for the store and
  convergence open); the graph keeps
  `sparesTriggers`, weakened 2026-12-16 to the roots a purge keeps. The
  checks are proved to decide their hypotheses and ported; trigger
  delivery, the store, pair convergence (a guarded top-level read with a
  secondary read given each root it returns) and the bounded oracle are
  screened, not proved (`check-feeds guarded`; `docs/tiers.md`, T19b).
  Trigger delivery's proof is open, blocked on a guard-feed lemma
  (`docs/tiers.md`, T19b). jinaga.js's compliance check admits eight
  unguarded purge vectors (not filed).
  **Purge is on hold** (decided by the user 2026-12-16). The proposed
  change to jinaga-spec#20 is posted there. The next purge work, to be
  taken up in a later session, is the proof of trigger delivery (the
  guard-feed lemma), then narrowing clause (b) on that proof, the
  remaining screened statements, and filing the purge divergences in
  jinaga.js and jinaga-server. Work turns to the library fixes for the
  stages already landed.
- **A grant travels with what it grants** (design (d), decided by the user
  2026-12-12, jinaga-spec#165 T18). A match's *grants* are the other
  matches of its level that join a given it and the matches it needs do not
  reach (a gate, a match bound to a given by a bare path, counts as that
  given), and that do not need it (`GrantCtx.grants`, `Grant.lean`). A read
  permits a witness of a match's negative condition only together with the
  match's grants and what they need, each with its own negative conditions
  (`Specification.permitted`); cut G sends an excluding feed with the same
  grants beside its unit (`grantFeeds`, `GrantFeeds.lean`). For the app
  developer: *a grant travels with what it grants*, applied down the chain:
  a host's witness context binds its grants, the grants of the matches it
  needs, and what those need (`GrantCtx.hostNeeds`, option (a), decided by
  the user 2026-12-12). G is production since T18b: a document's deletion
  is sent only to a reader whose membership lets them see the document.
  - *Pure products.* When two matches each join a given the other does not,
    the one written first is the grant. For the developer: *write the match
    that grants access first.* Written the other way round, the document
    becomes the membership's grant and its deletion is permitted with no
    membership (`grant-pure-product-document-first`).
  - *No grant product is served (rule C, 2026-12-13).* Every feed of cut G
    must be joined, on both sides, as before T18b: a read with a product
    feed is refused (`Proof.bound`), and a rule keeps its joined feeds
    (`Rule.feeds`). The user did not recall deciding the earlier exception
    (a feed may be a product because it carries a grant) and asked to
    establish this rule first, then measure the cost and benefit of a
    weaker one. A given both name already joins two matches (`isJoined`),
    so only grants that share no given with their host are refused: two
    conditioned gates on different givens (`placement-sprint-board-archived`).
    Cost beyond the two grant refusals: 1 established read, 1 probe C read
    (`docs/tiers.md`, T18b).
  - *Not taken:* the given-host placement fix (a condition on a given stays
    on a match that joins the given). It loses two admissions and G
    subsumes what it fixes.
  - *Refused (decided by the user 2026-12-12):* a grant written after what
    it grants, on a match with negative conditions (`isGrantsBefore`; *write
    a grant before what it grants*; costs 2 established, 3 probe C and 11
    family reads), and a grant written as a positive condition on its host
    (`isGrantsOutside`; costs 0 established, 1 probe C and 3 family reads).
    Both in `Proof.bound` and `Rule.check` (`grantAfter`, `grantInside`).
    Negatives below depth 2 keep the existing rule.
  - *T18b (2026-12-12).* Cut G is production (`Specification.feeds`,
    `Rule.cut`, `Rule.feeds` its joined feeds). Proved: cover, monotone
    cover, page, deferral, canonical feeds, the rule side for the same feed
    form, and P from `withholdPChecks`. Not of G: order, false even with
    every feed joined (the pure-product pair, joined through the
    organization both name; the reorder theorems hold of the dependent cut
    only), theorem 5 (checked on the feed vectors), and P outright
    (checked: production passes the check on every bound read screened in
    four corpora since T18c, whose check evaluates a guard's witness in
    the plain contexts of what the read permits, so a grant in a context's
    prefix is in its witness's too). P reads no cut: a host's grants come
    from its whole level, with what they need and grant, transitively
    (`GrantCtx.hostNeeds`). Both grant refusals read every level the walk
    cuts, restorations included. Decided: a read is bound only when each of its feeds passes
    the check `/feeds` makes (`Specification.isFeedBindable`), proved to
    make `/feeds` accept every feed of a bound read
    (`Replicator.feed_of_bound`); it refuses 8 measured reads (1 probe C, 7
    family; `docs/tiers.md`, T18b).
- **Some previously allowed specifications may be rejected** (decided by
  the user 2026-12-12, jinaga-spec#165 T18): "We must also accept that we
  might need to reject some specifications that were previously allowed."
  It applies to T18b, which makes cut G production and implements the rule
  side for grants.
- **Isomorphism is canonical labelling, with no arbitrary limits** (decided
  by the maintainer 2026-12-05). Implementations use a nauty-class algorithm
  (colour refinement, individualization and refinement, invariant and
  automorphism pruning). The spec defines the canonical form as that procedure, with its
  refinement, target-cell selector and leaf order fixed, because a feed's
  identity on the wire is a hash of a canonical structure that more than one
  party computes. It drops `writingBound` and `normalizeFuel` and their
  refusals (the fuel went with S2; the bound went with jinaga-spec#134 phase 2). This supersedes the limits in the #101 and #104 decisions below.
  The spec work (S1–S5) is in `docs/compliance.md`, "The isomorphism
  standard"; S4, a rule's feeds without enumerating its writings, is open
  design. Filed as jinaga-spec#113 (S1) to #117 (S5).
- **A feed's identity hashes its canonical form's key** (S3, jinaga-spec#115,
  2026-12-05, for the maintainer's review on the S3 pull request; the key
  revised by jinaga-spec#129, below). The key is the canonical key of
  `Form.canon` on the form with its used givens as nodes, each given coloured
  by its start fact; SHA-512 of it as a JSON number array, URL-safe base64, no
  padding. Over the
  form, not the normal form, because distribution relates feeds by form
  equivalence (aliases merged, unused givens dropped, givens corresponding);
  over the key, never `Form.canon`'s order, which depends on the search.
  `Feed.key_eq_iff` takes no hypothesis beyond the feeds' Bool checks; it
  rests on what the canonical key decides of coloured forms (`canon_sound`,
  `Form.key_complete`, S2). A feed written again (`Specification.Rewrites`)
  keeps its identity, if it has one: `Feed.key_rewrites` (jinaga-spec#130). In jinaga.js's primitives the
  identity is `urlSafe(computeStringHash(serialization))`, not
  `computeObjectHash(key)`.
- **Tied givens are coloured inside the labelling, not searched outside it**
  (jinaga-spec#129, decided 2026-12-06; implementation for review). The feed key
  no longer takes the least over the orderings of givens of one type and
  start fact (`sortedOrderings`, `k!` for `k` such givens: 7 givens took 7 s
  in Lean and 1.3 s in the port). Each given is a node of the form, coloured
  by its start fact (`Feed.colour`), and one canonical labelling orders them
  (`Form.canon`'s colouring `col`, `nodeKey`): no brute force outside the
  labelling, no fuel, no cap. Every feed identity changed, since a key now
  writes each node's colour. `Specification.correspondences` is unchanged:
  it must list every correspondence, not one, which one coloured search does
  not give; it uses `noColour`. The canonical numbering of the givens
  (`Feed.canonGivens`) recovers one γ, a correspondence of two feeds of one
  key (`Feed.canonGivens_correspond`). jinaga-spec#134 needs every γ up to
  the automorphisms that fix the givens; that the others are this one
  composed with a colour-keeping automorphism is not proved.
- **A rule's feeds are its established feeds** (jinaga-spec#134 phase 1,
  2026-12-06, merged in #140; phase 2 merged in #142). At load, every writing feed is enumerated and one
  of each class is kept (`Rule.established`). A class is the same used
  givens, equivalent with each given paired with itself, so a rule's givens
  are coloured by identity. A request runs the counts check, then every
  correspondence to every candidate, not the first: two established feeds can
  both correspond to one feed with tied givens. Admission equals `Rule.covers`
  over every writing feed and every γ (`Rule.covers_iff`) (`docs/findings.md`,
  "Established feeds").
  **Phase 2 bounds the cost by the policy** (`docs/findings.md`, "Established
  feeds: the request, collapsed and bounded"). The request is the requested
  feed's form collapsed innermost first (`Specification.request`,
  `Form.collapse`, proved equivalent: `Form.collapse_equiv`), and the
  candidates pass the counts check, then a size check (the request no larger
  than the feed), then a colour-refinement histogram check
  (`Specification.histogramsAgree`); no check refuses a correspondence
  (`Rule.mem_candidates`), and `Rule.request_cost` bounds what is labelled by
  the established feeds. Residual cost, chosen by the requester: building the
  request's form and the counts check, polynomial in its length; and
  collapsing it, which runs only after some established feed passes the
  counts check, polynomial in its length times a function of the policy (an
  argument, not a theorem). No limit on a request's length. A read's
  feeds, exponential in its restorable conditions, are walked lazily and
  checked in order, and the read is refused at the first no rule shares
  (jinaga-spec#144, below). `Rule.feeds`,
  `tooManyWritings`, `writingLimit`, `flatSearch` and `Membership.lean` are
  deleted. What follows is phase 1's account.
  **Phase 1: cost is not yet bounded by the policy alone.** The request labels the
  requested feed itself, and the counts check pins only type multisets and
  role and condition-shape sets. Bounded by the policy: the candidates, the
  bijections per candidate, and the number of facts `k`; each test costs at
  most the worst labelling of a form with those counts. Not bounded: (a)
  the requester picks the symmetry of the form labelled (a star against a
  chain passes the counts check and costs more than the chain's labelling);
  (b) a condition repeated `n` times passes the counts check and is admitted
  at a cost superlinear in `n`. Phase-2 options, for the maintainer:
  a stronger pre-check that never refuses an equivalence (stable
  colour-refinement histograms); mapping guided by the established feed's
  colours; collapsing or refusing duplicate conditions in the request.
- **Anonymous readers are modelled** (decided 2026-12-05, jinaga-spec#118;
  response codes revised the same day). A read with no user is admitted by
  rules with no user query, as jinaga-server serves public data today. Every
  read endpoint (content read, `/read`, the feed endpoint) answers a refusal
  by the reader: **401 with `WWW-Authenticate: Bearer`** to an anonymous
  request no rule admits, and **403** to a named user no rule admits. This is
  GraphQL over HTTP's practice: a request with no credentials that is refused
  is refused for want of a token, even on an endpoint that serves anonymous
  requests. A refusal that reads no store and no reader, of the request's
  shape (no rule matches the content proof; a proof with no feeds, a feed no
  rule has, or a projection `projectsOutputs` refuses), is **403 to every
  reader**, since no token lifts it (revised 2026-12-05 on review). Each
  handler asks, in order: bound (400), the shape (403), the rules for the
  reader (401 or 403). On the content read an anonymous refusal is 401 only
  when a token could help, when some rule with a user query matches the
  proof (`Policy.matchesNamed`), and 403 otherwise (`admits_token_useless`;
  decided on the second review of #118). On `/read` and the feed endpoint an
  anonymous 401 already implies a rule with a user query has the feed
  (`Rule.names_none`). RR-2 (401 for a request with no token) now applies to
  writes only; reads follow #118. jinaga-server's `content-service.ts:106`
  still cites RR-2 for reads. Writes stay authenticated (401 with no user). `/load` refuses
  nothing; its record is keyed by the optional reader, so an anonymous
  record is never loadable by a user, nor a user's by an anonymous reader. A
  token presented but invalid or expired is the authentication layer's, and
  is not modelled.
- **Rooting is `isRootedDeep`** (decided 2026-12-05). jinaga.js relaxes its
  "first condition is a path condition" rule to it; the spec does not adopt
  the stricter rule.
- **Feeds withhold the details of an excluded entity** (decided by the
  maintainer on review of jinaga-spec#165 T17, 2026-12-11). A feed must not
  deliver facts a read reaches only through an entity it excludes, and
  neither must a rule's feeds. Three reasons: a negative condition is how a
  specification or a rule revokes or narrows access; under jinaga-spec#20's
  guard a purge stays invisible only if the purged root's descendants are
  withheld, or a feed resends purged facts to a peer that purged them; and
  replicas forward what they hold. The own-paths cut breaks it
  (`own-defer-hosted-deleted-folder`), so it is not switched. Stated as
  `Withholds` (T18), of the placed form, with rows guarded by every
  negative condition of their level; a cut that changes must keep
  `withholdChecks` passing on the vectors (`check-feeds mutants` asserts it).
- **A root's purge condition guards the root's other conditions** (decided
  by the maintainer on review of jinaga-spec#165 T18, 2026-12-11). A hold of
  an order is sent only for an order that is not cancelled, and the trigger
  itself is always sent (`withhold-purge-sibling-condition`). T19 states
  it (`Purge.lean`, `guardTrips`): each match's purge conditions are walked
  first and guard its other conditions. Rejected: the guard both ways (monotone
  cover fails) and the guard reversed (P and the purge statement fail).
- **Nested negative filters are a later stage** (decided 2026-12-11).
  Deleted, restored, deleted again (`withhold-deleted-again`) is a known gap
  of `Withholds`: `Passes` looks one level deep, so every cut sends the
  details. Feed filters that nest a negative inside a negative will be a
  stage of their own. Purges are unaffected: #20 forbids existential
  conditions in purge conditions.
- **Feeds must defer.** A new client skips the details of a deleted entity, and
  restorable deletes are common. The "levels" algorithm (no filters) was proved
  consistent and rejected for violating deferral: don't propose it again.
- **Port the proved algorithm; don't patch empirically.** Implementation bugs
  in jinaga.js and jinaga.net are fixed by porting the algorithm proved here
  (as with the inverse, where jinaga.js#338's proposed patch proved
  insufficient).
- **Ask which requirements are non-negotiable before simplifying one away.**
- **The fact_id commit-order problem is jinaga-server#203 and #207.** Don't
  file it again.
- **Proof simplicity** is in `CLAUDE.md`.
- **Unused givens are allowed** (jinaga-spec#60, decided 2026-11-23). A given
  no match uses causes no refusal: not in `isConnectedDeep`, `isConnected` or
  `invertSpecification`.
- **A disconnected feed is refused, not reordered** (jinaga-spec#55, option
  (A)). `buildFeeds` keeps written order, and `feed-builder.ts` refuses a
  specification `isConnectedDeep` refuses. Reordering cannot connect, cover,
  defer and not widen all at once (N and J!, `docs/findings.md`).

- **A reuse is allowed when it causes no ambiguity; implementations rename
  instead of refusing** (jinaga-spec#71, decided 2026-11-28). `WellFormed` is
  the language rule: a name may be declared again where no other declaration
  of it is in scope. A stage that needs each label declared once in each
  descendant (`DistinctLabels`), which today is `buildFeeds`, renames with
  `withDistinctLabels` (`DistinctLabels.lean`, jinaga.js's renaming) instead of
  refusing: the renamed specification has that property
  (`withDistinctLabels_distinct`) and reads the same results
  (`withDistinctLabels_reads`). The inverses and the split are proved without
  it, and keep it when the input has it (`inverses_distinct`,
  `split_distinct`), so renaming once on entry also serves a pipeline that
  runs them first. Two orderings matter: conditions on givens are reduced
  (`reduceGivenConditions`) before renaming, and `feed-builder.ts` refuses
  givens that still carry them; connectivity (`isConnectedDeep`) is checked
  after renaming, since it reads labels by name (`docs/findings.md`,
  "Renaming reused labels").
- **A disconnected proof is refused at RR-1** (jinaga-spec#74, decided
  2026-11-30). `Proof.bound` includes `isConnectedDeep`, so the spec agrees
  with jinaga-server, whose parser refuses one (jinaga-server#250, #261). No
  content theorem needs connectivity; it is checked because every endpoint
  refuses a disconnected specification.

- **Content is decided by the rules' own specifications** (jinaga-spec#88,
  decided 2026-12-04; replaces jinaga-spec#82's feed rule of 2026-12-03). A
  content read by a reader (a user or anonymous) with a bound proof is admitted iff
  some rule returns the key (`Policy.admits`): some descendant of the proof's
  specification has the canonical form of some descendant of the rule's share
  specification (`Specification.correspondences`, conditions, nested ones and
  the tuple included); under the assignment of givens that correspondence
  fixes, the rule names the reader (its user query yields them, or it has
  none); and under that assignment the rule descendant's matches have a
  solution, every condition applied, that binds one of its unknowns to the
  key (`Specification.keyProof`, checked with `Proof.confirms`). T4
  (`read_returned`) says the read returns only keys in Returned(u, G):
  never an ancestor (a banned document's revision does not open the banned
  prior), a given, or a fact bound only inside a condition (a Ban inside
  `!E`, a comment inside `E`). `admits_iff` (jinaga-spec#94, 2026-12-04)
  says exactly what the read decides: Returned, with the assignment held to
  those a correspondence of the proof fixes (`Rule.Assigns`), and three
  conditions Returned does not ask: the rule's user query bound, the givens
  held, and the rule's descendant passing `Specification.isKeyRunnable`
  (its key specification well formed). "No feeds" is no longer a refusal of its own:
  a rule `(d) { x [x = d] } => x` returns `x` to the users it names. The
  proof's projection plays no part (T5, `admits_erase`), so
  `key-through-a-field` is admitted as an instance of it, and the
  `isInput` test is gone from content: the key is admitted at any unknown
  the rule's solution binds, `alias-after-a-path` in either order of its
  conditions under its own rule. The feed rule was rejected because a proof
  can be covered by a rule's feeds without being the rule's specification:
  under a rule sharing documents with no Ban, the proof with the Ban as a
  match read the banned document (`ban-as-a-match`), and under a rule
  sharing documents with a comment, the comments (`comment-as-a-match`).
  jinaga-server#280 and #311 state the content rule for production and need
  restating against Returned.
- **A rule is read as its canonical form** (jinaga-spec#94, decided
  2026-12-04). A specification's meaning, the solutions of its matches, does
  not change when its matches are permuted consistently with scope
  (conjunction is commutative and associative), its conditions permuted, or
  its unknowns renamed within legal names; the canonical form quotients by
  exactly these, and #88 decides distribution by canonical form. So the
  content read asks of a rule's descendant only what is invariant under them:
  `Specification.isKeyRunnable`, its key specification well formed, not
  connected in written order (`isConnectedDeep`). `returns_indistinguishable`
  proves a rule returns what any indistinguishable writing of it returns, and
  `rule-feed-not-joined`, written document first, now returns the comment.
  #55's "refuse, not reorder" stands for the feeds a client subscribes to,
  which are the wire protocol, and for the proof a client sends (RR-1): its
  written order is part of the request. The content read never serves a
  rule's specification as feeds, so the order-dependent check guarded nothing
  it uses. A reserved label (`__f`) is still refused: no specification may
  declare one, so that refusal is syntactic. Validating a policy's rules
  (jinaga-spec#101) refuses such a rule at load (`Rule.check`,
  `notWellFormed`). The fact read, the feed
  endpoint and `Policy.Tupled` read a rule's feeds, which are no longer
  built in written order (next decision).
- **A rule's feeds are those of every connected writing of it**
  (superseded by jinaga-spec#165 T15b, 2026-12-11: a rule's feeds are the
  joined feeds of its feed form, `Rule.feeds`; kept as the record of
  jinaga-spec#104, decided 2026-12-04; since jinaga-spec#134 the decisions
  read `Rule.writingFeeds` through `Rule.established`, and its phase 2
  deleted `Rule.feeds`). `Rule.feeds` was the union of the
  feeds of the writings of the share specification
  (`Specification.writings`: for each level, each set of its matches and
  each match with a negative condition outside it, the set, then that
  match, then the rest, in the first orders the scope allows, and each
  match's existential conditions likewise; enumerated from the normal form,
  which names the unknowns canonically and sorts by a structural key, so
  that every legal renaming and reordering has the same one,
  `Specification.normalize_rewrites`) whose feeds are all joined and
  whose matches all have a path condition, one feed of each normal form
  (`firstOfNormalForms`); Tupled reads every feed of those writings
  (`Rule.writingFeeds`). Reason: two writings of a rule must distribute the
  same proofs and tuple the same facts, and a rule written in a connected
  order must keep its own feeds (T7). The relation is
  "same normal form", not `Specification.Indistinguishable`: two writings
  that differ in which end of a path condition carries it are
  indistinguishable and have different connected orders (`docs/findings.md`,
  "A rule's feeds are those of every writing of it"). Rejected: one
  canonical order (it drops other writings' feeds, breaking T7); refusing a
  rule not connected as written (jinaga.js, jinaga/jinaga.js#480). Cost:
  Tupled is wider for a rule with several connected writings whose feeds
  differ, so T1's bound is looser and T6's `Hidden` asks more; the writings
  are exponential, so #101 refuses a rule whose bound on them exceeds
  1000 (`docs/findings.md`). A rule some of whose matches have no path
  condition has no feeds, as jinaga.js refuses it. Canonical naming is
  canonical labelling (jinaga-spec#114, `Label.lean`): colour refinement
  (1-WL) of the specification's graph, individualization of the first
  smallest non-trivial cell, the leaf of least key with its trace first
  (`fullKey`), and invariant and automorphism pruning, which never change the
  result (`canonicalLeaf_least`). The hard cases (path trees 4x3, nests 4x3,
  lopsided trees of 4 and 5, eight alike negatives) take at most 0.7 s in
  compiled Lean and 0.33 s in the port; the cycle family of `m` cycles of
  three and `m` of four, polynomial, 34 s in Lean and 11.5 s in the port at
  `m` = 4. It needs no fuel, so the fuel and its refusal
  (`normalizationTooCostly`) are removed. A legal renaming is a function of
  names; one that names two sibling scopes' labels of one name apart is not
  covered. That the cut orders and the deduplication lose no feed is
  checked, not proved. Chosen without the user (the session could not ask);
  to be confirmed.
- **A policy is validated when it is loaded** (jinaga-spec#101, decided
  2026-12-04). `Policy.check` (`Content.lean`) names the first rule that
  `Rule.check` refuses, in the order: not well formed at some depth
  (`isWellFormedDeep`), a match without a path condition at some depth
  (`isRootedDeep`), and a user query not runnable (`Rule.userBound`,
`Specification.isRunnable`), cheapest first. (Until
  jinaga-spec#165 T15b a fourth refused a share with no connected writing,
  `Rule.isConnectable`; T15b replaced it with a check of the placed form,
  `notPlaceable`, which T15a's proofs made redundant and which was
  removed.) (The bound on its writings, `writingBound` over 1000, was deleted in
  jinaga-spec#134 phase 2: no rule is refused for its size.) Each test
  is proved to decide its hypothesis (`Proofs/PolicyCheck.lean`:
  `Rule.check_eq_none`, `Policy.isValid_iff`, `Policy.check_some`), and
  a loaded rule's user query is bound (`Rule.userBound`, refusal
  `userNotBound`, so no rule silently names nobody); `admits_local` and
  `read_local` take only "every rule's descendants well formed and
  rooted" (`Rule.Cuttable`), which a valid policy gives
  (`Policy.cuttable_of_isValid`). Ported as
  `checkRule`/`checkPolicy`/`loadPolicy`; each refusal has a vector
  (`refusal` in `rules`). The handlers stay total: they are defined on any
  policy and the loader keeps a refused one from reaching them, as
  jinaga.js's `validateSpecificationOrThrow` does for rootedness (it is
  stricter: a match's first condition must be a path condition). A proof whose match has
  no path condition is not bound (`Proof.bound`, 400), as jinaga.js's
  parser refuses it; `reads_local`, `readFacts_local` and `reads_relevant`
  lost that hypothesis. Not validated: that a user query projects one fact.
  The endpoints answer alike on a permutation of the store
  (`Proofs/StoreOrder.lean`), on unique fact ids, which every store a
  history builds has (`Replicator.run_idsUnique`): a save refuses a batch
  that gives one id to two facts (`isIdsUnique`). The `/load` record must
  hold only facts tupled for the user on the current store, a conformance
  requirement (`ports/typescript/README.md`); `load_local_of_tupled` derives
  T6 for `/load` from it, and `Session.refresh` gives it (`refresh_tupled`,
  a safety fact about one refresh: no history of saves, serves and refreshes
  is proved to keep it). Chosen without the user; to be confirmed.
- **Canonical forms replace skeletons** (jinaga-spec#88, decided 2026-12-04;
  replaces the skeleton departures of 2026-12-03). `Canonical.lean` merges
  facts a level's equalities join (union-find), but never two outer labels
  or two types, and never an equality inside a negative condition between
  facts from outside it; records which facts are in the tuple; and compares
  forms up to a bijection of labels, so match order, condition order and an
  alias merged by hand do not matter. A correspondence of two
  specifications fixes which given is which; a symmetric form relates each
  assignment its symmetries allow (`symmetric-givens`), and no other by type
  (`swapped-givens`, jinaga/jinaga.js#477): pinned by these vectors, and that the correspondences are exactly these is proved (`mem_correspondences`,
  jinaga-spec#114). Two givens equated by the
  matches stay two facts, both bound (`givens-equated`, `given-named-twice`).
  `e = d` after a path is the same fact as its hand-merged form
  (`merged-under-the-alias-rule`), and dropping it changes the form
  (`dropped-identity`, jinaga/jinaga.js#478). The correspondences are the
  bijections of the givens under which the two forms have one canonical key
  (`Form.canon`, jinaga-spec#114): exactly the bijections under which some
  bijection of the nodes makes the forms equivalent (`Form.equiv`;
  `mem_correspondences`, `correspondences_eq_search`), so sound
  (`correspondences_sound`) and complete. Equal canonical keys exactly when
  the forms are equivalent under the pairing of the givens (`canonKey_iff`,
  from `canonKey_sound` and `canonKey_complete`; `findings.md`, "What the
  canonical key decides"). No bijection of the nodes is tried: `Form.equiv`
  is only the meaning, in the proofs. The port's
  `canonical.ts` replaces `skeleton.ts`, and the probe's `skeleton` check is
  now `canonical`.
- **A fact read is decided per feed** (jinaga-spec#83, decided 2026-12-03;
  restated by jinaga-spec#88, 2026-12-04). `POST /read`
  (`Replicator.readFacts`, `FactRead.lean`) returns results to a
  reader (a user or anonymous) with a bound proof only if the proof has a feed and
  every feed has the canonical form of some rule's feed, tuple included, under
  whose assignment the rule names the reader (`Policy.distributes`; different
  feeds may use different rules), and the projection passes
  `Specification.projectsOutputs`: each projected label, at every depth, is
  not an input (`Specification.isInput`: a given, or an unknown its matches
  equate with one, in either order of its conditions), or a projected
  non-input of the same descendant reaches it by its own path condition
  `m->roles = l`. T3 (`reads_relevant`) says an admitted read reads only
  Relevant facts, which is why per-feed permission is enough for facts. The
  alias-beside-members feed, whose tuple holds the document the rule's does
  not, is refused (`alias-beside-members`). `projectsOutputs` reads no store,
  so its refusals are final and reveal nothing (`readFacts_final`); it is
  conservative, and a dynamic test was rejected because its refusal would
  reveal whether the result is empty. `field` and `hash` components are
  modelled: a row holds the fact the value is read from. The maintainer
  confirmed on 2026-12-03 that the exact inverses keep rows as fact
  identities, fields included (`projectsUnknowns`, `Exact.lean`); a port
  keying rows by value must count only fact and hash components
  (`docs/findings.md`, "Rows are fact identities").
- **Reactive is derived, not chosen** (jinaga-spec#65, decided 2026-11-30;
  restated by jinaga-spec#88, 2026-12-04). `Policy.reactive` (`Content.lean`)
  is: some rule's share specification matches the proof
  (`Policy.matches`, a shape test that reads no graph), and no way any rule
  matches it names the reader now (`Policy.names`). A proof no rule matches is
  Denied, final (`denied_final`). It is not a `Policy` field or parameter.
  - **Only the naming half holds a read.** A reader some rule names whose key
    no such rule returns is refused at once (RR-5), as `read` refuses it
    (`hold-admitted-at-once`). Holding it too would make every proof that
    names a fact it does not reach wait out the deadline for a 409 instead of
    a 403, and no theorem needs it: SEC-6 is about the granting facts.
  - **When a valid client is Reactive.** A client names the content fact
    by its hash, so it received the fact through a feed the rules admitted,
    and the store only grows. On one replicator its read is Reactive only
    after a revocation, or while its own granting save is in flight. A read
    from a replicator behind the one the client synced from is out of scope
    (decided 2026-11-30). A hold for `n` ticks is answered 409 at its `n`-th
    tick, so a replicator that does not want a revoked reader to wait asks
    for 0 ticks and gets 409 at once.
  - **Intersected feeds are not sound, and not modelled** (jinaga-spec#93,
    decided 2026-12-04). T1 does not extend to the feeds jinaga.js's
    `intersectForSubscribe` builds: on two fact read vectors
    (`comments-beside-a-shared-feed`, `removals-beside-a-shared-feed`) they
    hold facts no rule shares with the reader (`probe.mts intersect`, which
    runs jinaga.js's engine on a `MemoryStore`). jinaga-server's router, as
    read from its source and not run, serves those feeds to their owner
    through `feedPreVerified` with no check, so that bypass must go. The
    spec refuses each read, and each vector's `feeds` records what
    `Replicator.feed` answers for each feed of the read; the first vector's
    pins "one feed selects the rule", the second leak is shown only by the
    probe. `Replicator.feed` decides each page on the store at the time of
    the page; the lifted user query is what woke jinaga-server's stream when
    the authorizing fact arrived, and the wake-up rule below replaces it.
    jinaga/jinaga-server#323, item 4, now asks for the bypass to be removed
    (comment of 2026-12-04).
  - **A stream wakes on its feed's inverses and its rules' user queries**
    (jinaga-spec#102, decided 2026-12-04). A subscription is answered at once
    and stays open whatever the answer. A batch the store accepts wakes it
    (`Policy.wakesFeed`, `Wake.lean`) when a given of the feed arrives, when
    an inverse of the feed projecting every unknown (`tupleSpec`) has a
    candidate, or when the user query of a rule whose feeds correspond to the
    feed, under the assignment that correspondence fixes
    (`Policy.feedUserProofs`, defined on `Rule.assignments`, the list
    `Rule.covers` iterates, over the rule's established feeds, one of each
    class of the feeds of every connected writing, `Rule.established`,
    jinaga-spec#104 and #134), has a candidate row naming the reader
    (`Proof.mayChange`, the content cache's test). The feed endpoint
    answers 400 to a feed that is not bound (well formed, connected, the
    right number of givens: `Proof.bound`, as `/read` answers a proof,
    RR-1); such a stream never wakes (decided 2026-12-05 on PR #108,
    replacing "a feed that is not well formed wakes on every batch").
    jinaga-server validates a feed before it builds it, so this changes
    nothing it serves. A woken stream answers `Replicator.feed` on the new
    store. Proved: a batch that would change a page wakes the stream,
    a membership's removal and restore included (`feed_wakes`); every answer
    is the feed endpoint's then (`stream_served`, so T1, `stream_relevant`);
    and every open stream is current after any history (`stream_current`).
    Pages are whole: bookmarks and the session's waitlist are not modelled.
    jinaga-server's change is drafted in `docs/findings.md`, "What wakes a
    feed's stream"; it is not filed.
  - **Composition is not modelled.** The rules have neither rule
    composition (`canAuthorizeByComposition`) nor sub-feed admission
    (`skeletonContains`), nor query minimization: these are limits of the
    test, not principles, and a later test may admit them if it proves T1 to
    T7. A port must derive Reactive from the same matcher its admission uses.

## Open work (checked 2026-12-08)

- jinaga-spec#158, the feed log's append in one transaction (2026-12-22), on
  `claude/lucid-euler-834q9k`. `FeedLog.lean` states the merged append (lock
  the instance row to commit, insert the new tuples at `W + 1, …`, set `W`)
  and `Proofs/FeedLog.lean` proves it over every interleaving: `reach_dense`,
  `no_late_publication`, `caught`, `delivered`, `merged_refines` (a
  behavior of #158's three transactions, one way) and `ordered_no_cycle`.
  The rolling upgrade (#158's writers and the merged writer on one instance,
  the merged writer appending only when `N = W + 1`) keeps #158's invariant
  (`inv158_reach`), and a state with `N = W + 1` is one the merged theorems
  hold from (`merged_switch`). Seven mutants, each caught by a vector
  (`vectors/feed-log/`, `vectors/feed-log-upgrade/`); ported to
  `ports/typescript/feed-log.ts`. The pseudocode, the switch procedure, the
  lock order over instance and tuple rows and six divergences at `8fec256`
  are in `docs/findings.md`, "Feed log: the append in one transaction". Not
  filed. jinaga-server (`535681a`) now runs the merged writer alone: one
  process per database and no #158 writer, so it dropped the upgrade path,
  the `next_position ≠ W + 1` guard, the reservation table and the
  eviction's ordered tuple lock (its removal locks the instance rows
  first). The merged model's theorems from the empty log (`reach_inv`,
  `reach_dense`, `delivered`, `no_late_publication`, …) cover what it does
  now; `merged_switch`, `inv158_reach` with reservations, the
  `feed-log-upgrade` vectors and the `unguarded` mutant describe a path it
  lacks and stay as the model's history. Since `8192b40` each append,
  removal and eviction is one call of a plpgsql function that locks the
  instance rows in one query and writes in a second, outside a transaction
  block, so no lock is held while the server waits on Node; the call is
  still one transaction with no observable intermediate state, the model's
  `begin` then `commit` (`docs/findings.md`).

- The feed log's watermark cache (2026-12-22), on
  `claude/lucid-euler-834q9k`. `FeedLogCache.lean` states jinaga-server's
  per-process watermark cache (`watermark-cache.ts`) over one instance with
  generations, several processes, tokens, notifications with delay and
  listener failures; `Proofs/FeedLogCache.lean` proves `stutters` (the
  readers end as without the cache, the answered reads left out),
  `refill_mono`, `offer_refused`, `answers_le`, and liveness bounded by the
  save's return or the notification's delivery (`done_fresh`,
  `deliver_fresh`, `stale_in_flight`). Six mutants, each caught by a vector
  (`vectors/feed-log-cache/`); ported to `ports/typescript/feed-log-cache.ts`.
  One divergence at jinaga-server `1124cbc`: a `NOTIFY` payload over
  Postgres's 8000 bytes fails the append and the eviction that should
  recover it, leaving logs ready without the save's tuples
  (`docs/findings.md`, "Feed log: the watermark cache"). Not filed. It no
  longer applies: jinaga-server (`3fc146d`) now assumes one process per
  database and removed the notifications, the listener and its heartbeat,
  so the deployed configuration is the model's one-process case: its own
  commits, each followed by `done`, and no `deliver`. `done_fresh` is its
  liveness bound; the proofs are unchanged.

- The feed log's crash recovery (2026-12-23), on
  `claude/lucid-euler-834q9k`. The merged model has no crash between a
  save's commit and its log work, which jinaga-server leaves unrecovered
  (`feed-log.ts`, "Limits"). `FeedLogRecovery.lean` states a durable
  high-water mark `m` (an outbox in effect): `m := GREATEST(m, bound)`,
  `bound` the least of the largest fact id known committed, every
  outstanding save's floor (that number when it was issued) and every
  pending fact less one; at startup every committed fact above `m` reruns
  through the same calls, each writing only the generation its inverses
  read. `Proofs/FeedLogRecovery.lean` proves, over every interleaving of
  saves, out-of-order results and completions, failed calls, crashes,
  recoveries and re-initializations: `quiet_exact` (a quiet log serves
  exactly the feed's results), `high_safe`, `pending_cover`,
  `quiet_advance`, `reach_log` (every reachable log is the merged
  model's, so `reach_inv` and `reach_dense` hold), `replay_above`,
  `recovered_delivered` and `content_perm`. Evicting every log at startup is
  a re-initialization, covered. A review then found that a save can commit
  with its reply lost, and a dead process's insert can commit after
  recovery; the model now has both (`lost`, the ghost `flight`), with the
  protocol's fixes: a failed save's facts are looked up before its floor is
  dropped, and an epoch bumped at startup before `known` is read refuses
  stale inserts (`fence`). The same theorems hold, plus `admitted_awaited`,
  `bound_mono`/`early_advance` (an advance computed early) and `inv_deploy`;
  the generation is noted before the queries as its own step. Twelve
  mutants, each caught by a vector
  (`vectors/feed-log-recovery/`); ported to
  `ports/typescript/feed-log-recovery.ts`. Four divergences at
  jinaga-server `c75ee2b`: the crash gap; a save whose reply is lost is
  never logged (no crash needed); a call written into a generation
  newer than its inverses read, which serves an excluded tuple after a
  re-initialization (no crash needed); an initialization a crash interrupts
  is never finished (`docs/findings.md`, "Feed log: crash recovery", with
  the protocol and the ten assumptions the server must enforce; assumption
  9, that a failed save can no longer commit when it is looked up, is not
  enforced by the fence). All four were found in jinaga-server branch work,
  not its `main`, and fixed in that same work at `4753cd0`, so none is
  filed.

- jinaga-spec#165, the tiers of specifications, T1 (2026-12-08), on
  `claude/zealous-rubin-dxp9dk-t1-chain`. `isChain` (`Chain.lean`, ported to
  `ports/typescript/chain.ts`, vectors `vectors/chain/`) decides
  `Specification.Chain` (`isChain_iff`, `chainErrors_nil_iff`), each refusal
  located at a match with its clause. The tier is `isApart ∧ isChain` after
  reducing and renaming apart (`withDistinctLabels_apart`,
  `chain_tier_renamed`; `reused-label` is a chain not apart whose feeds
  differ). Proved, of an apart chain:
  `chain_canonFeeds` (`canonFeeds s = buildFeeds s`, the same list),
  `chain_hookedFeeds` and `chain_bridged` (no feed is a product), together
  `chain_tier`. Argued only: the per-feed tuple bound, and need-based
  deferral equal to positional on a chain (checked as `dependentFeeds s =
  buildFeeds s` on the vectors and 2,000 random chains). Decisions taken
  (`docs/tiers.md`): variant A for a child's first match; clause 3 counts
  existential conditions of either polarity (the issue's text says
  negative, its table either); clause 2 a lemma, kept in the check to locate
  refusals; the check reads the specification after
  `reduceGivenConditions`, so a condition on a given is refused, its moved
  conditions still naming the given and not the gate (for T3). Added: the
  path condition first (proof-only: no input is known on which feeds differ
  without it; a later stage should try to remove it), and no empty
  existential condition. Measured:
  jinaga.js 273/362, jinaga.net tests 57/75, docs 22/29, vectors 195/492
  (`scripts/measure-tiers/run.sh`). T2 (polar chains, `isPolarChain`: one
  positive and one negative existential condition per match, either order)
  is proved on `claude/zealous-rubin-dxp9dk-t2-positives`:
  `polarChain_tier`, with `canonFeeds s = buildFeeds s` and no
  normalization (`inCanonOrder_chainBy`, `buildFeeds_positivesLast`); any
  number of positive conditions, as the issue asked, was rejected (two tied
  positive conditions order by labelling). Measured: jinaga.js 278/362,
  others as T1. T3 is open; T4 to T6 are below.

- jinaga-spec#165, T3 (2026-12-08), on `claude/zealous-rubin-dxp9dk-t3-gate`
  (from T1's branch). `gateGivenConditions` (`Gate.lean`, ported to
  `ports/typescript/gate.ts`, vectors `vectors/gate/`) reduces the givens'
  conditions onto a gate and names the gate wherever the given was named;
  the tier is the chain rule through it (`isGateChain_iff`), checked by a
  client as `inGateTier`. Proved: `read_gateGivenConditions` (rows; the
  hypotheses of the reduction's theorem), `gate_tier` (T1's theorem through
  the gate, from `inGateTier`), `gateChain_of_chain`, `gate_binds_given`.
  Checked only: child specifications' results, and the reduction's feed
  keys. Does not fix jinaga/jinaga.js#449's own example (disconnected
  through the gate, refused). Decided (`docs/tiers.md`): name the gate (fix a) rather than teach
  the checkers that `x = g` joins (fix b), as a step after the reduction,
  not inside it (the inverse vectors would change). Measured: jinaga.js
  281/362 (T1 273; +8 one-match existence checks on the given), nothing
  more elsewhere.

- jinaga-spec#165, T4 (2026-12-08), on
  `claude/zealous-rubin-dxp9dk-t4-joins`, based on T2's branch.
  `isContextChain` (`ContextChain.lean`, ported to
  `ports/typescript/context-chain.ts`, vectors `vectors/context-chain/`): a
  chain whose first match of each level may also join the level's context,
  path conditions in any order, none twice, and at most one existential
  condition of each polarity on a match (T4 contains T2). Normalized by
  `Specification.sortPaths` (path conditions sorted, the positive condition
  last), which a client computes from label places and role names. Proved:
  `contextChain_canonFeeds` (`canonFeeds s = buildFeeds s.sortPaths`),
  `contextChain_bridged`, `contextChain_tier`, `contextChain_tier_renamed`,
  and a chain or polar chain is a context chain whose sort only moves its
  positive conditions last. The canonical-order argument and the hooked walk
  are proved once (`Proofs/ContextChainFeeds.lean`); T1's and T2's theorems
  are corollaries (`Proofs/ChainFeeds.lean`). Argued only: an extra join adds
  no fan-out. Rejected: any match may join the context (V2; feeds differ on
  jinaga.js's "J! ordered to reach c through x" and
  `documents-of-one-author`). Out of scope: the key gate. Measured:
  jinaga.js 307/362, jinaga.net tests 61/75, docs 27/29, vectors 268/536
  (T2: 278, 57, 22, 215; every T2 acceptance is a T4 one).

- jinaga-spec#165, T5 (2026-12-09), on
  `claude/zealous-rubin-dxp9dk-t5-several`, based on T4's branch.
  `isContextChainBy true` (`ContextChain.lean`, ported as
  `contextChainErrorsBy`/`isContextChainBy` in
  `ports/typescript/context-chain.ts`, vectors `vectors/context-chain/`):
  T4 with clause 3 dropped, any number of existential conditions on a
  match, in any order. The scope was widened to accept that the order of
  negative conditions changes which feeds are asked for, so the feeds are
  cut as written and nothing is claimed of `canonFeeds`. The check and the
  walk are general (`CtxLevel several`, `Hangs`); T4's predicate is
  defined as the `several = false` case (`Specification.ContextChain`), so
  the canonical-order argument reads `CtxLevel false` too. Proved, in
  every writing of an apart T5 read: `contextChainBy_linked`,
  `contextChainBy_productFree`, `contextChainBy_rooted`,
  `contextChainBy_cover`; collected by `contextChains_tier` and
  `contextChains_tier_renamed`; deferral is `feeds_defer`, which needs no
  tier. Measured: jinaga.js 316/362 (+9 over T4), jinaga.net tests 61/75,
  docs 27/29, vectors 329/559; the written readKey set varies with the
  writing on 5 of jinaga.js's 9 gains and on 109 of 263 random alias-free
  T5-only reads (`scripts/measure-tiers/order.mts`, `docs/tiers.md`, T5).
  Not modelled: jinaga.js's skeleton comparison in `DistributionEngine`;
  under the jinaga.js-like model (rule feeds as written) every read whose
  readKeys vary has a refused writing, under `Rule.established` none does
  but two with an ill-typed roleless join (measured).

- jinaga-spec#165, T6 (2026-12-09), on
  `claude/zealous-rubin-dxp9dk-t6-forks`, based on T5's branch. `isForked`
  (`ContextChain.lean`, ported as `forkErrors`/`isForked` in
  `ports/typescript/context-chain.ts`, vectors `vectors/context-chain/`):
  every later match of a level joins some match in scope that is not a
  given (an earlier match of its level or, in a condition or a child, a
  match of its context), any
  further path condition joins anything in scope, and an existential
  condition's first match joins its host while the condition may also name
  the earlier matches of its host's level; T5's other clauses. One
  predicate holds T4 to T6 (`LevelBy several forks`,
  `Specification.TierBy`, `tierErrorsBy`); T5's and T4's statements are
  unchanged and now corollaries. Proved, in every writing that keeps it
  forked: `tierBy_linked`, `tierBy_productFree`, `tierBy_rooted`,
  `tierBy_cover`; collected by `forked_tier` and `forked_tier_renamed`; a
  context chain is forked (`Specification.ContextChainBy.forks`). No cost
  gate (decided): the excess of the written cut over the dependent cut (K,
  `scripts/measure-tiers/cost.mts`) is measured and documented as a cost to
  warn of, not refused. Measured: jinaga.js 333/362 (+17 over T5),
  jinaga.net tests 71/75 (+10), docs 27/29, vectors 422/573 (+93), no
  product; the written cut is costlier than the dependent cut on 3, 1, 0 and
  13 of them, and in some writing of 234 of 826 random forked
  specifications (at most 5 unknowns; `docs/tiers.md`, T6). A later match in a
  condition or a child may join a match of its context (the host, the host
  level's earlier matches, the enclosing unknowns), never only a given.
  Beyond T6: a later match that joins only givens (a product, H3) and a
  level's first match that joins none of its targets; 4 of jinaga.js's 29
  refusals, 1 of jinaga.net's 4 and 28 of the vectors' 151 are not
  products, and need more than `Hooked` (`docs/findings.md`).

- jinaga-spec#165 T19, purge conditions (2026-12-15), on
  `claude/zealous-rubin-dxp9dk-t19-purge-guard`, after T18c. jinaga-spec#20's
  purge definitions (`Purge.lean`), the guard in the cut (`guardTrips`,
  `GrantCtx.purges`), cut G under purge conditions (`feedsUnder`) with
  cover, monotone cover, page, canonical and nodup, statement P under
  purge tags, and `purge_withheld` / `feedsUnder_purge`. `WithholdsP` drops
  the unused `witnessed` hypothesis. Vectors `vectors/purge/`, port
  `purge.ts`. jinaga.js guards by the written order (`purge-sibling-hold-first`,
  not filed), and accepts reads that leak purged facts (not filed). The
  stronghold (a check on the read with an unconditional purge theorem)
  stopped: no check on the read's text implies `purgeSpares`; the options
  (the model's roles in the policy, the crude refusal, the per-graph
  hypothesis, a change to #20) were superseded by purge on save and then
  by T19b. Open as well: passing a
  policy's purge conditions to the replicator's cuts, the rule side under
  them, hosted deferral and tier linkage of `feedsUnder`. See
  `docs/tiers.md`, T19. Purge on save, explored next (2026-12-15), keeps
  every store free of purged facts on every screened history, but
  convergence after the replica's own purge is false and #20's purge
  depends on arrival order (counterexamples in `check-feeds purge`);
  jinaga.js and jinaga-server keep a purged fact that arrives after its
  trigger (`probe.mts purge-save`, not filed). Stopped; its options are
  superseded by T19b (`docs/tiers.md`, T19, "Purge on save"). Trigger fetching, explored next (2026-12-15): a replica
  reads the purge condition of each root it holds. With a store of facts
  alone it fails convergence or arrival-order independence on six facts
  and one purge condition; a purge record per root (the ids each root's
  purge spares, decided on every fact saved, read by a replica holding the
  root) passes every screen, 10,000 random graphs included, for purge
  conditions `isTopped` decides. Holding a root's hash is not permission
  (as for `/load`); a policy-load check needs roles, a per-request one
  does not. Decided: T19 lands as it stands and purge records become T19b
  (`docs/tiers.md`, T19, "Trigger fetching"). Nothing in the spec changed.
  T19b dropped the records for guarded reads and purge on save (above).
- jinaga-spec#165 T18, withholding (2026-12-11), on
  `claude/zealous-rubin-dxp9dk-t18-withholding`, after T17. Stated:
  `Withholds s Fs` (`Withhold.lean`), of the placed form
  (`Specification.withholdForm`): each feed delivers from any part of a
  graph that keeps what the read reaches through entities it does not
  exclude (`Specification.reached`: rows guarded by every negative
  condition of their level, and witness contexts) what it delivers from the
  graph. Proved: `withholds_of_backed` and the sound check
  `withholds_of_checks` (`withholdChecks`), with `Specification.feeds_withholds`
  and the rule side `Rule.feedsBy_withholds`. The dependent cut of the
  placed form passes the check on every vector and random read screened;
  the written cut, and jinaga.js, send a match beside an excluded one
  (`withhold-product-revoked-membership`, not filed). Gaps decided: the
  purge sibling condition (T19) and nested negative filters (later stage),
  standing decisions above. Production leaks the statement approves: a
  partner's or item's own negative condition opens a path around an
  excluded row's guard. The user approved three fixes. Fix A, placement and
  the reduction naming the gate in the later matches, closed
  `withhold-frozen-group` and `withhold-closed-group-item`; open,
  `withhold-product-deleted-document` and
  `withhold-revoked-grant-on-the-match`, for the new cut (B) and statement
  (C). The user then adopted design (d), grants (standing decision
  above): `Grant.lean` states what a read permits (P) and `GrantFeeds.lean`
  cut G, checked on every feed case and random acyclic reads, ported.
  T18b made G production, with its proofs and the two grant refusals
  (merged, #186). T18c, on `claude/zealous-rubin-dxp9dk-t18c-restoring-check`,
  takes the check's witness contexts from the plain contexts of what a read
  permits, so production passes `withholdPChecks` on every bound read of the
  four corpora (`rand5.17` closed). Open: that every
  dependent feed passes the check (the induction is stopped until the
  maintainer replies). See `docs/tiers.md`, T18.
- jinaga-spec#165 T17, the own-paths cut's guarantees (2026-12-11), on
  `claude/zealous-rubin-dxp9dk-t17-own-page`, after T16. Not production.
  Proved: the page (`ownFeeds_local`), with `dependentFeeds_local` a
  corollary of the same generic `cutFeeds_local`, so `page_local` needs
  nothing more to read the own cut. Deferral: the dependency form is
  false (`own-defer-through-a-sibling-condition`); proved, deferral of what
  a feed binds (`ownFeeds_defer`) and the hosted positional form
  (`cutFeeds_defer_hosted`, generic). Lost: when a match needs an excluded
  one only through a negative condition, the own cut sends its facts,
  hosted or not, where the dependent cut withholds them
  (`own-defer-hosted-deleted-folder`), the mechanism that joins team
  alerts. Withholding is a requirement (standing decision above), so the
  own cut stays a candidate, not fit to switch; its generic proofs remain. The order statement
  (`ownFeeds_reorders`, `ownReadKeys_reorders`, from the generic
  `cutFeeds_reorders`). The rule side (`Rule.ownShares_read_reorders`, from
  the generic `Rule.sharesBy_read_reorders` over `Rule.feedsBy`).
  `check-feeds mutants` screens
  `ownFeeds` only for what is not proved of it (`ownUnproved`). See
  `docs/tiers.md`, T17.
- jinaga-spec#165 T16, the own-paths cut (2026-12-11), on
  `claude/zealous-rubin-dxp9dk-t16-own-paths`, after T15b. A candidate,
  not production: `ownFeeds` cuts each excluding feed at what its
  condition's own paths need (`Cut.ownFeed`), so team alerts' retraction
  feed is {t, m, c}, joined. Proved: cover under `dependentFeeds_cover`'s
  hypotheses (`ownFeeds_cover`, through the generic `cutFeeds_cover`),
  canonicity, labels once, no product in a tier. Fails, by design: theorem
  5. Screened, not proved: T7, deferral, the page, the rule side. Gains
  `placement-team-alerts` and `dependent-product-only-when-cut-rule`
  (`ownReadAdmitted`), loses no vector. See `docs/tiers.md`, T16.
- jinaga-spec#165 T15b, the switch (2026-12-11), on
  `claude/zealous-rubin-dxp9dk-t15-switch`, after T14. Reads and rules are
  cut alike: from the feed form (`Specification.feedForm`: placed onto the
  givens, renamed apart, collapsed), at what each condition depends on
  (`Specification.feeds = dependentFeeds ∘ withDistinctLabels`). A rule
  keeps each joined feed of its cut (`Rule.cut`, `Rule.feeds`); Tupled
  reads the whole cut, products included. `Proof.bound` and
  `Rule.userBound` check the placed form (`Specification.isBindable`), and
  the loader refuses a rule whose placed share is not well formed or rooted
  (`notPlaceable`, replacing `notConnectable`; removed again once T15a
  merged, as redundant). Deleted: the writings glue
  (`Rule.writingFeeds`, `connectedWritings`, `isFeedable`,
  `isConnectable`, `readsAs`), the T13 candidates, and the theorems on
  them. Proved again for the production definitions: T6 (`binds_local`
  through `Specification.feedForm_tracks`, `page_local`), T3
  (`reads_relevant`), T5 (`distributes_erase`, `Rule.established_erase`),
  and the rule side (`Rule.shares_read`, `Rule.shares_read_reorders`,
  `Policy.shares_read`). Vector decisions changed: gained
  `tagged-documents-tag-first-read`, `placement-sprint-board-plan-last`,
  `placement-catalog-product-first` (admitted and bound); lost
  `dependent-product-only-when-cut-rule`, `placement-team-alerts`; the
  content vector `rule-without-connected-order` now loads. Probe C: 425 of
  470 reads bound (423 before), 424 admitted (422 before). In a separate
  commit, `Proof.bound` also checks that every feed of the feed form is
  joined (`Policy.shares_bound`); a read with a product feed is refused
  400. Both that and refusing a read that names a given twice
  (`givensNamedOnce` in `isBindable`) were decided by the maintainer on
  review of jinaga-spec#181. After T15a merged, the placed form is no longer checked: written
  well-formedness and rootedness imply it (`Rule.Cuttable.placed`), so
  `isBindable` checks the written form well formed and rooted, and
  `notPlaceable` is gone. Connectedness is still checked on the placed
  form, per descendant only (`isConnectedEach`): the draft's
  `isConnectedDeep` also asked the placed form's feeds cut as written to be
  joined, and refused 1', 3' and the archived sprint board with 400. A
  user query is run, not cut: `Rule.userBound` asks
  `Specification.isRunnable`, without the feed conjunct. Not proved:
  renaming invariance of the cut, and that a rule written in another order
  decides alike (both checked on vectors). See `docs/tiers.md`, T15b.
- jinaga-spec#165 T15a, groundwork for the switch (2026-12-11), on
  `claude/zealous-rubin-dxp9dk-t15-groundwork`, after T14. Proved:
  `placeGivens` keeps every descendant well formed, rooted and hosted, and
  keeps `Specification.Apart` (`Proofs/PlacedForm.lean`). A save drops the
  facts the store holds and the repeats in the batch, stores the rest, and
  refuses a batch only on a collision or a missing predecessor
  (`Graph.accepts_newIn`, `Replicator.run_save`); the freshness check is
  gone (`fresh_of_accepts`). Nothing switched: `buildFeeds`, `Proof.feeds`,
  `Policy.shares`, `Rule.writingFeeds` and `Proof.bound` are unchanged. See
  `docs/tiers.md`, T15a.

- jinaga-spec#165 T14, placement onto the givens (2026-12-10), on
  `claude/zealous-rubin-dxp9dk-t14-placement`, after T13.
  `Specification.placeGivens`: each level placed (`place`), then each
  top-level condition that names no match lifted onto a gate bound to a
  given the level joins. Proved: it reads the same rows and results, child
  specifications included, in order and as often, for well-formed
  descendants on a graph that holds each fact once (`placeGivens_readsOf`),
  which every store a history builds is (`Replicator.run_nodup`: since
  T15a a save stores a fact it lists twice once), and as sets on any graph
  (`placeGivens_reads`).
  Measured: it removes the products of conditions that name only givens or
  are written late (examples 1 and 3; probe C's only read lost under the
  candidate pair is admitted once placed). False in general: family 2
  (`placement-team-alerts`) is still refused. `relocateConditions` differs
  from it (latest binder), so the inverses are unchanged. T15a proves
  that it keeps every descendant well formed. Nothing switched; whether
  `Proof.bound` would read the placed form is the user's decision. See
  `docs/tiers.md`, T14.

- jinaga-spec#165 T13, the rule side from the dependent cut (2026-12-10),
  on `claude/zealous-rubin-dxp9dk-t13-rule-side`, after T12. Option B of
  #165, chosen over proving `cutOrders` complete (#145). A candidate rule
  side, `Rule.dependentFeeds`: the rule's collapsed share cut with
  `dependentFeeds`, each feed kept when `isJoined`. Proved: the rule whose
  share collapses to the read's, or to the read's in another order (the
  forms collapsed, fact, field and hash projections dropped), shares
  each joined dependent feed of the read (`Rule.dependentShares_read`,
  `Rule.dependentShares_read_reorders`, `Policy.dependentShares_read`), no
  writing enumerated; joinedness does not depend on the writing
  (`isJoined_levelRel`, from `isConnected_iff`); nothing established is a
  product (`Rule.dependentEstablished_spec`); the candidate ignores fact,
  field and hash projections (`Specification.dependentCut_erase`).
  `dependent-unestablished-writing`'s {t, d} is established under it. Six
  rejected rule sides are mutants, each caught by a named vector.
  Nothing switched: `buildFeeds`, `Rule.writingFeeds` and `Policy.shares`
  keep their meaning. Not proved: renaming for the candidate (checked on
  every feed case). Of the relations normalize gives today's rule side, a
  probe found the candidate losing none; but a read whose written feeds are
  joined and which has a product dependent feed goes from admitted to
  refused (`dependent-product-only-when-cut-rule`), and what `Proof.bound`
  should then check is the user's decision. What a switch would change,
  content storage included, is in `docs/tiers.md`, T13.

- jinaga-spec#165 T12, theorem 5 for the dependent cut (2026-12-10), on
  `claude/zealous-rubin-dxp9dk-t12-theorem5`, after T11. Proved: every
  dependent feed of a read apart has the read key of a feed cut as written
  of some writing of the read, itself apart (`dependentFeeds_written`;
  renamed form `dependentFeeds_written_renamed`). Not that the rule that
  shares the read establishes the feed: false for some reads apart, whose
  writing `isFeedable` drops (vector `dependent-unestablished-writing`),
  and open for reads whose dependent feeds are all joined (the
  enumeration's completeness, #145; `isFeedable`; normalize and collapse).
  T12 left that open; T13 has since proved it for a candidate rule side.
  The writing puts before the
  condition only what it depends on (`focusL`), where the two cuts agree
  (`exclusions_written`); T7's `LevelRel` and `readKey_levelRel` do the
  rest. `check-feeds dependent` and `dependent-mutants` are removed, with
  `chainWrittenKeys`; the dependent mutants' vectors stay in `check-feeds
  mutants`. Not proved: relabel and legal for the dependent cut, that
  renaming keeps a read hosted, and #155.
  Reads still cut as written. See `docs/tiers.md`, T12.

- jinaga-spec#165 T11, the dependent cut's page (2026-12-10), on
  `claude/zealous-rubin-dxp9dk-t11-page`, after T10. Proved: a replica
  holding what the dependent feeds deliver finds, for each dependent feed,
  the solutions the replicator finds (`dependentFeeds_local`, of the read
  renamed first; `dependentFeeds_local_distinct` for a read whose
  descendants declare each label once), under `feeds_local`'s hypotheses
  and no other. The proof shows each filter of a dependent feed backed by
  the excluding feed at its condition, whose cut is inside what comes
  before the filter (`Backs`, `excluding_backs`): closure (a) is
  `around_closed`, closure (b) `needed_trans`. The page came off
  `check-feeds dependent`, which then screened theorem 5 only (T12 has since
  removed it); the vector
  `dependent-page-enclosing` and its mutant stay in `check-feeds mutants`.
  T11 did not prove theorem 5 (T12 has since proved it), relabel and
  legal, that renaming keeps a read hosted, or #155. Reads still cut as written. See
  `docs/tiers.md`, T11.

- jinaga-spec#165 T10, the dependent cut defers (2026-12-10), on
  `claude/zealous-rubin-dxp9dk-t10-open`, after T9. Proved: deferral in its
  dependency form (`dependentFeeds_defer`, renamed form
  `dependentFeeds_defer_renamed`): a dependent feed binding a label of a
  match that needs `m` passes `m`'s negative conditions. And the
  positional `feeds_defer` for a hosted read (each condition's first match
  joins the match it is written on; `isHostedDeep`; every tier's read is
  one) with only the givens bound (`dependentFeeds_defer_hosted`,
  `_renamed`; `dependentFeeds_defer_tier`). False: the positional form for a
  read that is not hosted (vector `dependent-positional-deferral`), or with
  a label but the givens bound (`dependent-positional-deferral-bound`).
  Unproved: that renaming keeps a read hosted (checked on every feed case). `buildFeeds`' mutants are now
  gated on `feeds_defer`'s conclusion (`positionalHolds`), not the weaker
  `violationsOn false`. Deferral came off `check-feeds dependent`. T10 did
  not prove theorem 5 or the page (T12 and T11 have since proved them); it
  still screened them, with no counterexample: the
  screen then checked the page on drop-one replicas and theorem 5 on reads
  with children, through `chainWrittenKeys`, checked equal to `writtenKeys`
  but not proved; a targeted search of about 150,000 reads found none
  either), relabel and legal (not attempted). The page needs closure (a):
  vector `dependent-page-enclosing` fails a cut without it. Reads still cut
  as written. See `docs/tiers.md`, T10.

- jinaga-spec#165 T9, the dependent cut is canonical (2026-12-10), on
  `claude/zealous-rubin-dxp9dk-t9-rest`, after T8. Proved: every dependent
  feed of a read apart is canonical (`dependentFeeds_canonical`), so
  `dependentReadKeys_reorders` no longer assumes it; every dependent feed
  binds each label once (`dependentFeeds_nodup`); and the renamed forms
  (`dependentFeeds_nodup_renamed`, `dependentFeeds_cover_renamed`,
  `dependentFeeds_canonical_renamed`). The cut's scoping never read
  rootedness, which `CutInv.next`, `walk_cover`, `feedsBy_cover` and
  `cut_partner` no longer assume. The `dependentCanonical` check, port
  and vector field went. T9 did not prove theorem 5, deferral or the page
  (T12, T10 and T11 have since proved them); it
  screened them by `check-feeds dependent` (no counterexample) and checked them on
  every feed vector; and relabel and legal (`buildFeeds_relabel`/`_legal`
  for this cut). The reordering generator (#155) is not added: `SameRead`
  reads the written cut, which reorders change; it matters only after a
  switch. Reads still cut as written. See `docs/tiers.md`, T9.

- jinaga-spec#165 T8, the dependent cut covers the read (2026-12-09), on
  `claude/zealous-rubin-dxp9dk-t8-cover`, stacked on T7. Proved: a replica
  holding what `dependentFeeds` delivers reads the read, under
  `feeds_cover`'s hypotheses (`dependentFeeds_cover`); every dependent feed
  of a tier apart is joined (`tierBy_dependent_linked`). The cover proof is
  one proof over the cut (`feedsBy_cover`, `walk_cover`, `CutInv`);
  `feeds_cover` is its written case, its statement unchanged. Not proved:
  that every dependent feed of a read apart is canonical (then screened by
  `check-feeds dependent`; T9 has since proved it), theorem 5 (T12 has since proved it), and deferral, page,
  nodup and renaming for the dependent cut (nodup and renaming proved in
  T9), so it is not yet fit to replace
  `buildFeeds`. Reads still cut as written: switching is the maintainer's
  decision, and what it would change (a read's feeds, keys and
  `Policy.shares`; not the rule side) is listed in `docs/tiers.md`, T8.

- jinaga-spec#165 T7, the dependent cut (2026-12-09), on
  `claude/zealous-rubin-dxp9dk-t7-dependent`, merged with T6. Proved: every
  writing apart that reorders a read apart (`Specification.Reorders`,
  decided by `isReorderOf`) has related `dependentFeeds`
  (`dependentFeeds_reorders`) and, when all are canonical
  (`dependentCanonical`; proved of every read apart in T9, and the
  hypothesis dropped), the same keys (`dependentReadKeys_reorders`).
  `place` is not needed for reorderings; moving a condition to another match
  still changes the keys. Not proved here: cover, joins (both
  since proved, T8) and canonicity of the dependent feeds (since proved,
  T9), and its K against the
  written cut (measured, never higher). Neither cut delivers a superset of
  the other's facts (`deliver.mts`). Reads still cut as written. See `docs/tiers.md`, T7.

- jinaga-spec#156, canonical order + written cut (2026-12-08, chosen by the
  maintainer over option B), on `claude/busy-knuth-o90u1a-canonical-order`.
  `Specification.canonOrder` (`CanonOrder.lean`) puts every level in one
  order that reads only its structure; `canonFeeds` renames apart, orders,
  collapses (`Specification.collapse`), orders again and cuts as written
  (`Specification.inCanonOrder`; collapsing first broke invariance,
  `repeated-condition-on-two-matches`, `repeated-condition-counted-twice`).
  Ported (`ports/typescript/canon-order.ts`); every feed vector carries
  `canonFeeds`; eleven mutants of the order, each caught by a named vector.
  Proved (`Proofs/CanonOrder.lean`): `canonOrder_reads`, `canonLevel_rooted`,
  `canonOrder_descendants`, and so `canonFeeds_nodup`, `canonFeeds_defer` (in
  canonical order), and, for walkable descendants and a fresh, settled batch,
  `canonFeeds_cover` and `canonFeed_converges`. Proved
  (`Proofs/CanonWriting.lean`): `canonFeeds_writing`, every writing
  (`Specification.WritingOf`, renamed apart, decided by `isWritingOf`) of a
  read whose descendants are well formed and whose givens are named once
  (`givensNamedOnce`) has `canonFeeds` of the same keys (`readKey`), feed
  for feed; seven of the eleven order mutants break it on a named vector,
  and two more are proved to keep it. Not proved: invariance together with
  each `ReadStep` (a collapse is not a writing; checked only on the feed
  vectors and two established rules that carry another writing), need-based
  deferral, T6/K2 and `Rule.LosesNoFeed`. **Fix F** (decided 2026-12-08):
  `Bridged s` is now "every feed of `canonFeeds s` is joined" (`isBridged`,
  `isBridged_iff`), so no feed of a bridged specification is a product
  (`canonFeeds_joined`, by definition), and every writing of a read is
  bridged alike (`bridged_writing`); the check on each condition's level it replaces accepted a
  product (`bridged-product-through-a-positive-condition`: a join through a
  positive condition placed after the condition). The developer's rule:
  every unknown is joined to the others, not only through a given; and no
  excluding feed in canonical order is a product. See `docs/findings.md`,
  "Fix F", with the comparison of the candidate fixes. Not switched: reads and rules still
  cut as written and refuse nothing new; #159's established cases are not
  brought over. Option B's code (`Place.lean`, `placedFeeds`) stays until the
  switch; its second branch, `claude/busy-knuth-o90u1a-whole-level-2`, is the
  unmerged fallback. See `docs/findings.md`, "Canonical order + written cut".

- jinaga-spec#156 option B (2026-12-08), first of two branches, on
  `claude/busy-knuth-o90u1a-whole-level`: the checks and the placement, not
  the switch. `isProductFree` and `isBridged` (`ProductFree.lean`, decided by
  `isProductFree_iff`, `isBridged_iff`) refuse a specification any of whose
  levels is a product, or with a negative condition joined to the matches it
  does not depend on only through matches that do. The developer's rule
  then: every unknown is joined to the others, not only through a given; and
  each negative condition is joined to the matches it does not depend on
  (since fix F, on the canonical-order branch: no excluding feed in
  canonical order is a product).
  ("Documents unless the group is closed" is refused: join the closure
  through a match, or read it separately.) `isProductFree` reads the
  specification renamed apart; `isBridged`, since 2026-12-08, the
  specification in canonical order (`Specification.inCanonOrder`): read as
  written, it turned on which end a path condition is written on
  (`bridged-reads-the-canonical-order`). `Specification.place` (`Place.lean`) moves each existential condition to
  the last match of its level it names; `placedFeeds` cuts the placed
  specification at what each condition depends on. Checked on the feed
  vectors, with three placement mutants and two cut mutants (options 3 and
  5) each caught by a named vector; no feed of `placedFeeds` on a
  product-free, bridged vector is a product. In [the #156 experiment](https://github.com/jinaga/jinaga-spec/issues/156#issuecomment-7499518783), not
  reproducible from the repository, one key class over every placement and
  order of each of 206 product-free, bridged specifications, against 25 with
  more than one for the cut unplaced. Proved: `place_correct`, the placed specification
  reads what it reads, when it and each child are well formed. Not proved:
  any of cover, deferral, page, nodup or renaming for `dependentFeeds`, so
  none transfers to `placedFeeds`. Reads and rules still cut as written. The switch (reads and
  rules fed by `placedFeeds`, refusing what fails the checks) is the second
  branch, after those proofs.

- jinaga-spec#156 option 2 (2026-12-07), for review on branch
  `claude/busy-knuth-o90u1a-dependency-cuts`. The feed walk is generic in
  where an excluding feed is cut (`buildFeedsBy dep`). `dependentFeeds` cuts
  at what each condition depends on (`Cut`, `priorMatches`); `buildFeeds` and
  `writtenFeeds` still cut as written. Proved for both cuts: `walkFeeds_eq`,
  the walk's pruning, and the feed shape (`buildFeedsBy_feedShape`); and that
  two canonical feeds differing only in match order and in which match each
  negative condition is written on are one established feed
  (`Specification.sameFeed_of_levelRel`), the last step of theorem 5. Checked
  on every feed vector, but not proved for `dependentFeeds`: relabel and
  legal (`buildFeeds_relabel`/`_legal` for this cut), and the
  reordering generator (#155). Cover is proved
  (`dependentFeeds_cover`, #165 T8); nodup, canonicity and the renamed
  forms of nodup, cover and canonicity (#165 T9); deferral in its
  dependency form, and positionally for a hosted read with the givens
  bound (#165 T10); the page (#165 T11); theorem 5, each dependent feed
  has a writing feed's key (`dependentFeeds_written`, #165 T12). Six mutants are each caught
  by a named vector. `buildFeeds` switches to `dependentFeeds` once those are
  proved. The first version of the cut was false of theorem 5
  (`needed-sibling-in-a-unit`) and was corrected; the plan for theorem 5's
  proof is in `docs/findings.md`, "Excluding feeds cut at what each condition
  depends on".

- jinaga-spec#144 (2026-12-07), for review on branch
  `claude/busy-knuth-o90u1a-read-feed-count`. A read's feeds are walked
  (`walkFeeds`, equal to `buildFeeds`: `walkFeeds_eq`), entering no branch
  that yields nothing (`levelWalk_ne_nil`; polynomial delay between feeds is
  an argument, not a theorem), and checked in that order; the read is
  refused at the first no rule shares or covers (`Policy.shares_lazily`,
  `Policy.distributes_lazily`); decisions are unchanged. A read's shared
  feeds, no two `SameReadFeed`, are at most `Σ (k(m+1))^k` over the
  policy's established feeds (`Policy.shared_count`): polynomial in the
  read's givens, of a degree the policy bounds. R4 is not met for permitted
  reads with shared restorations: the walk can yield one identity
  superpolynomially many times (121 against 75 distinct at n = 4, K = 1,
  under the cut as written; 40 against 21 in `read-shared-restorations`,
  31 before T15b), and a permitted read checks
  every one. Open as jinaga-spec#151 (`docs/findings.md`, "A read's feeds,
  checked lazily", D6).

- jinaga-spec#149 (2026-12-07), for review on branch
  `claude/busy-knuth-o90u1a-renaming-congruence`. A read's decisions are
  functions of its class: `SameRead`, the equivalence `ReadStep` generates
  (collapsing a repeat; a legal renaming of a read apart), keeps
  `Policy.shares` and `Policy.distributes` (`Policy.shares_sameRead`,
  `Policy.distributes_sameRead`), through the keys of the read's feeds
  (`Specification.readKey`, compared as a set). `undeletedTwice` and
  `undeletedDocuments` are one read (`undeletedTwice_sameRead`), and so are
  a read and the read renamed apart (`SameRead.withDistinctLabels`). Open:
  further generators (reordering, Form-equivalent conditions, #148), and
  renaming a read that is not apart, which waits on one lemma: a legal
  renaming commutes with `collapsed` up to a legal renaming between reads
  apart (`docs/findings.md`, "One read, written several ways").

- jinaga-spec#143 (2026-12-06), merged in #147. A repeated condition is
  collapsed before any feed is built, after renaming apart: a rule's share
  specification's normal form before its writings are taken, and a read
  (`docs/findings.md`, "A repeated condition is one condition"). Not
  proved, checked by vectors: a rule's established feed keys when a
  repeat is written differently (jinaga-spec#148). A read's decisions under
  a legal renaming of its labels are proved for reads apart (#149, above).

- jinaga-spec#134 (2026-12-06). Phase 1 is merged (#140): established
  feeds and the counts check, read by `Rule.covers`, `shares` and
  `distributes` and by the port's handlers, with vectors in
  `vectors/established/`. Phase 2 is merged (#142): the collapsed
  request, the size and histogram checks, the cost theorem
  (`Rule.request_cost`), and the deletion of `tooManyWritings`/`writingLimit`,
  `Rule.feeds` and `flatSearch`/`Membership.lean`. Its unproved claims are
  listed in `docs/findings.md`, "Open claims". This supersedes the S4 entry
  below.

- jinaga-spec#116 (S4) and #113 (S1) (2026-12-05). A rule's
  feeds have no polynomial characterization: one writing has `2^(n+1) − 1`
  feeds for `n` restorable deletes, the union over writings has
  `1 + e·2^(e−1)` for `e` negative conditions, and membership in the union
  is NP-hard (subgraph isomorphism). This is measured and argued, not
  proved: `docs/findings.md`, "A rule's feeds have no polynomial
  characterization", and `c4cca54:scripts/s4-measure/Measure.lean` (deleted since). Decided
  2026-12-05: #104's union stays the specification, and membership is
  decided on demand by an exact test that never materializes the union.
  Its worst-case cost is reported separately; it is NP-hard with one
  negative condition, by a reduction from directed Hamiltonian path.
  Branch `claude/busy-knuth-o90u1a-s4-membership` implements the test
  (`Membership.lean`, `ports/typescript/membership.ts`; `docs/findings.md`,
  "Membership decided on demand"). For a rule whose normal form is in a
  fragment (`Specification.isSearchFragment`: flat conditions, negative
  conditions on one match, no child specification, distinct labels) a
  search decides without listing the writings, falling back to the
  definition where the writing it plans is not one its check covers; any
  other rule is decided by the definition. Proved: the search is complete
  in the fragment (`flatSearch_complete`), and the dispatch equals the
  definition over every writing feed (`Rule.correspondencesOf_eq`), so
  coverage and sharing by it are the definition's (`Rule.searchCovers_iff`,
  `Rule.searchShares_iff`). Not
  proved: how often the search falls back (measured,
  `check-feeds membership-coverage`). The Hamiltonian reduction (moot since #134 phase 2) was checked
  on random graphs and named vectors, not formalized. Decided by
  jinaga-spec#134 (2026-12-06): `Rule.covers`, `shares` and `distributes`
  and the port's handlers read every writing feed, through the established
  feeds, not the search, and `flatSearch` is deleted in #134's phase 2.
  Phase 2 deleted them, with `writingBound` and `tooManyWritings`; since
  jinaga-spec#165 T15b no writing is enumerated: a rule's feeds are cut once,
  from its feed form (S1).

- jinaga-server's `/load` does not keep the session's duty
  (jinaga-spec#101, 2026-12-04): `DistributedFactCache` drops a recorded
  batch five minutes after recording it (`distributed-fact-cache.ts`), not
  when its facts stop being tupled for the user, so `/load` answers by the
  age of each page, not by what the user may see now (`docs/findings.md`,
  "A policy is validated when it is loaded"). Read from source, not run; an
  issue is drafted, not filed, waiting for the user.

- jinaga-spec#104 (2026-12-04): branch `claude/charming-albattani-2soufx-104`
  makes a rule's feeds, Tupled, Relevant, `distributes` and `shares`
  invariant under rewriting a rule to the same normal form, which every
  legal renaming and reordering has (decision above). Left: a renaming that
  is not a function of names (sibling scopes' labels of one name named
  apart); canonical keys replaced `Form.equiv` (jinaga-spec#114); that a writing reads as
  the rule does is checked (`Specification.readsAs`), not proved (its forms
  are equivalent, `Specification.form_rewrites`, jinaga-spec#130); that the
  cut orders and the deduplication lose no feed is checked (`check-feeds`),
  not proved. jinaga/jinaga.js#480 waits on the decision.
- jinaga-spec#45: superseded by jinaga-spec#60 (2026-11-24). Unused givens
  are allowed: `ConnectedDescendants` (`Connected.lean`) no longer asks that
  every given be used, and `isConnected` counts only the givens the matches
  use. The random feed vectors are filtered for `isConnectedDeep`, so
  `random-children-1` (a product, P's shape) is still not generated, but
  `random-2` (an unused given) is again. `isConnectedDeep_iff` proves the
  check decides `ConnectedDescendants`, whose feed clause asks that each feed
  be joined (`isJoined`). `isConnected_asFeed`, with no hypothesis now, makes
  the descendant clause at the specification itself exactly `isConnected`.
  jinaga.js accepts an unused given since jinaga/jinaga.js#442 and #443, so
  `run-vectors.ts` no longer excuses `unused-given` or `no-matches-two-givens`,
  nor `run-feed-vectors.ts` the feed vector `random-2`.
- jinaga-spec#18: the given-conditions label rule's wording in
  `vectors/README.md` and `GivenConditions.lean`, and a regression check; the
  code was fixed in `287ef39`.
- jinaga-spec#13: exactness when a batch's reads see later batches.
- jinaga-spec#20: purge and purge compliance.
- jinaga.js's `invertSpecification` and connectivity check differ from the
  spec in two known ways, which `inverse-diff.ts` counts instead of failing
  (jinaga-spec#95, 2026-12-04): jinaga/jinaga.js#450 (`shakeTree` throws for
  a given no match uses) and jinaga/jinaga.js#463
  (`detectDisconnectedSpecification` reads jinaga.js's own feeds, so it
  refuses and accepts different specifications from `isConnectedDeep`;
  `docs/findings.md`, "jinaga.js refuses by its own feeds"). Remove each
  excusal from `inverse-diff.ts` when its issue closes. CI still runs no
  jinaga.js cross-check, so only a local run with `JINAGA_JS` set shows a
  regression.
- jinaga.js and jinaga-server port the #88 rules: jinaga/jinaga.js#479
  (canonical forms in `DistributionEngine`, and the conformance pin) and
  jinaga/jinaga-server#323 (content policy, `/read`, SQL, intersected
  feeds).
- jinaga-server#233: both SQL builders seed `FROM` with only the first edge's
  given.
- jinaga.net: `read`, given arrival and `reduceGivenConditions` are ported
  (jinaga.net#311, #325, #329 closed). Left: re-pin `Vectors/` from `79d406a`,
  read a `hash` projection in the conformance loader, and rename reused labels
  (jinaga.net#395). Checked 2026-12-05 (`docs/compliance.md`).
- Library compliance, row by row, with the work list for each library:
  `docs/compliance.md` (assessed 2026-12-05).

## Cloud sessions

The repository runs in Claude Code on the web. `scripts/cloud-setup.sh`
installs elan, the pinned toolchain and the port's npm packages. It runs from
the SessionStart hook in `.claude/settings.json`. Paste the snippet in its
header comment into the environment's setup script so that the install is
snapshotted. Things that differ from a local session:

- The default network allowlist covers GitHub and npm but not Lean. elan
  reads the release index from `release.lean-lang.org` and downloads the
  toolchain from `releases.lean-lang.org`. Allow both in the environment's
  allowed domains (Limited network access), or `*.lean-lang.org`. Without
  them, elan fails with "Could not resolve host: ...lean-lang.org".
- `scripts/verify.sh` is the every-commit check, two to three minutes with a
  warm build (`lake exe vectors` is most of it): the Lean build, the axioms,
  the vectors, every mutant caught by a named vector (`lake exe check
  mutants`, `check-inverse mutants`, `check-feeds mutants`, and `lake exe
  vectors` for the content, fact read, stream, established feed, canonical
  labelling, cascade and connectivity mutants), and the TypeScript runners.
  One step is randomized, seeded: the dump cross-checks of the TypeScript
  ports against jinaga.js. `check-feeds dependent`, which screened the
  dependent cut's statements until they were proved, went when T12 proved
  the last, theorem 5. The drivers that screened proved statements
  on random inputs (`check`, `check-inverse`, `check-feeds` and
  `check-content` in full, and `scripts/audit.sh`, which ran them) were
  removed (jinaga-spec#106), each mutant they searched for being caught by a
  named vector, and `check-feeds claims` and `membership-coverage` were
  removed with `Rule.feeds` and the flat search (jinaga-spec#134 phase 2):
  the claims that still apply are open (`docs/findings.md`, "Open claims",
  jinaga-spec#145). A new mutant needs a named vector; distill one by hand,
  or with a throwaway search in the scratchpad.
- `verify.sh`'s TypeScript and cascade steps, and the `jinaga-conformance`
  probes, need jinaga.js, jinaga-cascade-core and jinaga-server checkouts. A
  session reaches only the repositories attached to it, so attach them and set
  `JINAGA_JS`, `CASCADE_CORE` and `JINAGA_SERVER` if they are not siblings.
  Otherwise those steps are skipped.
- `gh issue` and `gh pr` fail: the GitHub proxy blocks GraphQL. Use
  `gh api` REST endpoints instead (the `file-divergence` skill shows how).
- User-level memory, skills and MCP servers don't load; only this
  repository's `CLAUDE.md`, `.claude/` and this file do.
