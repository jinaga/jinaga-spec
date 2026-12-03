# Status and standing decisions

What a new session (local or cloud) needs to know that the code and
`docs/findings.md` don't say. Facts about open work carry the date they were
last checked; check the issue before acting on one.

## Standing decisions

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

- **Content is read through rules that cover every feed, at a non-input**
  (jinaga-spec#82, decided 2026-12-03; replaces the leaf rule of
  2026-12-02). A content read by an authenticated user with a bound proof is
  admitted iff (1) the proof's specification has at least one feed
  (`Specification.feeds`: `buildFeeds` after `withDistinctLabels`), and every
  feed has the skeleton (`Skeleton.lean`, jinaga.js's
  `skeletonOfSpecification`) of some feed of some rule's share specification,
  and, with each of that feed's givens given the fact of the feed's given at
  the same skeleton fact (`assignmentOf`), the rule's user query yields the
  reader, or the rule has none (`Policy.distributes`); different feeds may be covered by
  different rules, and no feeds is refused (`read_feedless`); and (2) some
  result binds the key to a projected label whose skeleton fact is not an
  input: not a given, and not an alias of a given by its first path
  condition (`Proof.includes`, `Specification.isInput`). The input test is
  on skeleton facts, not labels: a later `x = d`, on an unknown the walk
  already knows, adds no fact to the skeleton (only an identity edge), so
  that label is not an input (`alias-after-a-path`). The maintainer confirmed this on
  2026-12-03: only an alias that is a label's first path condition makes
  it an input; an alias after another path condition does not count. It
  holds for the fact read (#83) too, which uses the same `isInput`.
  Skeletons are compared by equality only; `skeletonContains` is out of
  scope. A rule is concrete data (`Rule`: a share specification and an
  optional user query), not a function the policy supplies.
  `read_authorized` (`Policy.ReadAuthorized`) states all of it. The leaf
  rule was rejected: it refused a key at an earlier unknown of a feed
  (`{doc=d comment=c}` with the key at `d`), which the requirement admits.
  jinaga-server#280 states the rule for production; don't weaken it to "any
  projected label" again.
- **The skeleton departs from jinaga.js on two bugs** (decided 2026-12-03,
  pending jinaga/jinaga.js#477 and #478). Both admitted reads the rule above
  does not. (1) Equal skeletons fix which given is which: the rule feed's
  input at fact index `k` takes the fact of the read's feed's input at fact
  index `k` (`assignmentOf`), where jinaga.js's `permutationsOf` tries every
  assignment of inputs of the same type and admits the owner of the second
  group through the swapped one (vector `swapped-givens`); an assignment
  that would give one rule given two facts, as a given named twice can, is
  refused (vector `given-named-twice`). (2) A path
  condition with no roles on an unknown the walk already knows (`e = d`) is
  an identity edge, an edge with no role, where jinaga.js's
  `addPathCondition` drops it, so a rule with `e = d` covered the same feed
  without it (vector `dropped-identity`). It adds no fact, so `isInput` is
  unchanged (`alias-after-a-path` still admits). A port follows the spec,
  not jinaga.js, on both; the conformance probe's `skeleton` check reports
  the second as a known divergence (`docs/findings.md`, "jinaga.js: two
  bugs, fixed in the spec").
- **A fact read returns only outputs and their ancestors** (jinaga-spec#83,
  decided 2026-12-03). `POST /read` (`Replicator.readFacts`, `FactRead.lean`)
  returns results to an authenticated user with a bound proof only if the
  proof is consistent with the rules exactly as for content
  (`Policy.distributes`: at least one feed, every feed `skeletonsEqual` to some
  rule's feed, the user query, under `assignmentOf`, yields the reader or the rule has none,
  different feeds may use different rules), and every fact it returns, as a
  fact, a field or a hash, at any depth of child specification, is bound to a
  projected label whose skeleton fact is not an input, or is an ancestor of
  such a fact (`readFacts_authorized`, `Policy.FactReadAuthorized`). The
  second half is checked structurally (`Specification.projectsOutputs`): each
  projected label is not an input, or a projected non-input of the same
  descendant reaches it by its own path condition `m->roles = l`. It reads no
  store, so its refusals are final and reveal nothing; it is conservative
  (refuses an ancestor reached through an unprojected label or from another
  descendant), and a dynamic test was rejected because its refusal would
  reveal whether the result is empty. Noninterference is claimed only for the
  structural refusals (no feeds, a feed no rule shares, or a projection
  `projectsOutputs` refuses: `readFacts_final`); every other answer depends on the store only through
  the user queries and the results (`readFacts_bound`). A banned reader is
  admitted with an empty result. `field` and `hash` components are modelled
  for this: a row holds the fact the value is read from. The maintainer
  confirmed on 2026-12-03 that (1) a content read whose key is bound only
  through a projected field is admitted, as through a fact projection
  (`content/key-through-a-field`), and (2) the exact inverses keep rows as
  fact identities, fields included (`projectsUnknowns`, `Exact.lean`); a
  port keying rows by value must count only fact and hash components
  (`docs/findings.md`, "Rows are fact identities").
- **Reactive is derived, not chosen** (jinaga-spec#65, decided 2026-11-30;
  restated for rules by jinaga-spec#82, 2026-12-03). `Policy.reactive`
  (`Content.lean`) is `!distributes`, the proof has a feed, and every feed
  has the skeleton of some rule's feed (`Rule.shares`): the state read
  through the user queries (`Proof.confirms`), and a static shape test,
  which reads no graph. A proof with no feeds is not Reactive: it is Denied, final
  (`denied_final`). It is not a `Policy` field or parameter. The three points
  the issue left open are settled so:
  - **Every feed, not any.** A feed whose skeleton no rule shares can never be
    distributed on any store, so a read with one is Denied, final
    (`denied_final`), and gets 403 at once. jinaga-server's shape test asks for
    *any* matching feed, so it would hold such a read until 409, never 403.
    That is a departure from `POST /feeds`, taken because a read that can
    never be admitted should not wait out its timeout to learn so, and because
    under "every", Reactive means each feed has a rule that could admit it.
  - **Only the `distributes` half holds a read.** A reader the rules admit
    whose proof does not include the key is refused at once (RR-5), as `read`
    refuses it (`hold-admitted-at-once`). Access is granted by the
    distribution rules; that the proof includes the key is the reader's own
    claim about which fact they reached, which RR-5 refuses at once. Holding
    it too would make every proof that names a fact it does not reach wait out
    the deadline for a 409 instead of a 403, and no theorem needs it: SEC-6
    is about the granting facts. A held read whose rules come to admit it but
    whose proof does not include the key is answered 403 by that save, since
    it is no longer Reactive.
  - **When a valid client is Reactive.** A client names the content fact
    by its hash, so it received the fact through a feed the rules admitted,
    and the store only grows. On one replicator its read is Reactive only
    after a revocation, or while its own granting save is in flight. A read
    from a replicator behind the one the client synced from is out of scope
    (decided 2026-11-30); there a missing content fact, or a missing fact
    that connects it to the givens, would be as Reactive as a missing
    membership, and the inclusion half could not be refused at once. A hold for
    `n` ticks is answered 409 at its `n`-th tick, so a replicator that does
    not want a revoked reader to wait asks for 0 ticks and gets 409 at once.
  - **Composition is not modelled.** The rules have neither rule
    composition (`canAuthorizeByComposition`) nor sub-feed admission
    (`skeletonContains`). Admission and Reactive both come from the same
    skeleton match (`Rule.covers_shares`), so they agree by construction. A port must derive
    Reactive from the same matcher its admission uses, not from
    jinaga-server's `findRulesForIntersection`, which requires skeleton
    equality and so calls Denied some reads a later fact could admit.

## Open work (checked 2026-11-22)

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
- jinaga-server#233: both SQL builders seed `FROM` with only the first edge's
  given.
- jinaga.net: its vectors are pinned to an older jinaga-spec commit and need
  a re-pin, then a port of `read`, given arrival and `reduceGivenConditions`
  (last checked 2026-10-27).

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
- `verify.sh`'s TypeScript and cascade steps, and the `jinaga-conformance`
  probes, need jinaga.js, jinaga-cascade-core and jinaga-server checkouts. A
  session reaches only the repositories attached to it, so attach them and set
  `JINAGA_JS`, `CASCADE_CORE` and `JINAGA_SERVER` if they are not siblings.
  Otherwise those steps are skipped.
- `gh issue` and `gh pr` fail: the GitHub proxy blocks GraphQL. Use
  `gh api` REST endpoints instead (the `file-divergence` skill shows how).
- User-level memory, skills and MCP servers don't load; only this
  repository's `CLAUDE.md`, `.claude/` and this file do.
