# 401 and 403 across the Jinaga repositories

First read on 2026-12-18 at: jinaga-spec `ac6eac2`, jinaga-server `b46a798`, jinaga.js `2e5c0b8`, jinaga-replicator `927fcca`. The issues that mention either code were read the same day.

The outside sources are RFC 9110, RFC 6750, RFC 9728, the OAuth 2.1 draft, RFC 6455, WHATWG HTML and Fetch, MDN, OWASP, Zalando, Microsoft's Azure guidelines, Google AIP-193 and GitHub's documentation. They were read from GitHub-hosted copies, because rfc-editor.org and ietf.org are blocked from this session. Stripe and the IANA close codes were seen only in search snippets.

Updated the same day with the maintainer's decisions and the issues filed from them:

- the reactive exception and registration: jinaga-spec#202 and #203, jinaga-server#354, and jinaga.js#503;
- jinaga-replicator's non-Bearer bypass and its missing security policy: jinaga-replicator#85 and #86;
- jinaga-server's remaining divergences: jinaga-server#355, #356 and #357;
- the stale fact-read table in jinaga-spec: jinaga-spec#204;
- the challenge, invalid tokens and no challenge on a 403 (§7 decisions 1–3): jinaga-spec#205, jinaga-server#324 (amended), jinaga-replicator#87 and #88;
- per-fact saves (§7 decision 4): jinaga-spec#206, jinaga.js#504 and jinaga-server#358. jinaga-replicator#41 was closed in their favor.

## 1. The rule

### 1.1 Reads (jinaga-spec#118)

`Content.lean:666-688`, `FactRead.lean:88-106` and `Serve.lean:61-74` state the rule for the content read, `POST /read` and the feed endpoint. Each one checks in this order:

| # | Check | Answer |
|---|---|---|
| 1 | The proof or feed is not bound | 400, to every reader |
| 2 | Refused whatever the store holds: the request's shape (no rule matches the proof, no rule has the feed, `projectsOutputs`) | 403, to every reader, with no challenge |
| 3 | The rules do not admit this reader, the reader is anonymous, and a token could help | 401 with `WWW-Authenticate: Bearer` |
| 4 | The rules do not admit this reader otherwise | 403 |
| 5 | Admitted, with nothing to return (content not uploaded) | 404, only after the reader is admitted (RR-5, SEC-5) |

"A token could help" is computed differently on different endpoints, but it means the same thing on each:

- **Content read:** `Policy.matchesNamed`. The proof `admits_token_useless` shows that, where it fails, a token changes nothing.
- **`/read` and feeds:** `u.isNone`. After check 2, an anonymous refusal already implies a rule with a user query.

Content writes answer 401 to any anonymous writer (RW-1), then 404 `fact_missing`, then 403 (RW-4). jinaga-spec does not model a presented but invalid or expired token (`Content.lean:98`).

### 1.2 The reactive exception (decided 2026-12-18; jinaga-spec#202)

A **reactive** reader is a user whom no rule names yet, though some rule has the feed's shape. The engine's code is `principal-excluded`. The fact that admits them may be in flight, and a replicator is one node in a distributed system whose quiescence it cannot know. So:

- **On a connection that can push again, a reactive reader is answered with an empty result, not 403.** The stream stays open and is sent the page once the reader is admitted. Such a connection is jinaga.js's long poll (`GET /feeds/:hash` with `Accept: application/x-jinaga-feed-stream`, used by `subscribe`) or a WebSocket subscription (on hold).
- **A one-shot request is still refused with 403.** That covers `POST /read`, one page fetched with a plain `GET /feeds/:hash` (used by `query`, by a `watch` that is not kept alive, and by #394's re-ask), and any retry an application builds over `query`.
- An anonymous reader is never reactive. It is answered 401.
- A feed no rule has is answered 403, to every reader.

A stream's refusals (400, 401, and 403 for shape) read no store. They are decided when the stream opens and are the status of that request, so a refused stream is never opened, and an open stream is sent only pages. A later page refused for any other reason would contradict jinaga-spec#202, so jinaga-server#354 closes the stream and logs it.

### 1.3 Registration (decided 2026-12-18; jinaga-spec#203)

`POST /feeds` registers a specification's feeds. It decides once for the whole specification, refusing only when some feed would never be admitted:

| Engine code | `POST /feeds` | Stream | One page |
|---|---|---|---|
| success | 200, `authorized` | page | page |
| `principal-excluded` | 200, `reactive` | empty, stays open | 403 |
| `not-authenticated` | 401 | 401 | 401 |
| `no-matching-rule`, `spec-more-restrictive-than-rule` | 403 | 403 | 403 |

A reactive client moves on to streaming. A client that will never be admitted learns so in one round trip. At test time, `JinagaTest` answers the same way, and it gives the developer the engine's full reason for a structural refusal (jinaga.js#503).

### 1.4 Against the standards

RFC 9110 §11.4 says a request for a protected resource that omits credentials SHOULD get 401 with a challenge. §15.5.4 reserves 403 for credentials judged insufficient, or for refusals unrelated to credentials. MDN, OWASP, Zalando, Stripe and Google all apply the same test: could authenticating change the outcome? Checks 2 and 3 are exactly that test, and they are proved.

The reactive exception departs from no standard. It answers a stream request that is not refused with what the reader may see now, which is nothing yet. No standard governs a refusal in the middle of a stream. WHATWG's EventSource treats any status other than 200 at connect as final, which matches answering the final refusals at open.

## 2. Where jinaga-spec departs from the standards, or lacked a rule

| # | Point | Status |
|---|---|---|
| S1 | A bare `Bearer` challenge. RFC 6750's grammar requires an auth-param; the OAuth 2.1 draft makes it optional; RFC 9728 adds `resource_metadata`, which would replace jinaga-replicator#44's custom hints. | jinaga-spec#205 (§7 decision 2) |
| S2 | No challenge on a 403 to a named user. RFC 6750 §3 literally says MUST. | jinaga-spec#205 (§7 decision 3) |
| S3 | Invalid or expired tokens are not modelled. RFC 6750 says 401 with `error="invalid_token"`. | jinaga-spec#205 (§7 decision 1) |
| S4 | A content write answers 404 `fact_missing` before 403. | Argued in the spec; no change |
| S5 | The fact-read check table in `docs/contracts.md:316-325` predates #118. | jinaga-spec#204 |
| S6 | A per-feed 401 can sit inside a request answered 403 or 400. | Follows from the definitions; worth a sentence in the docs |
| S7 | The stream model answered a reactive reader 403 and kept refused subscriptions open. | jinaga-spec#202 |
| S8 | Registration was not modelled. | jinaga-spec#203 |
| S9 | `docs/compliance.md` D6 misdescribes jinaga-server's `reactive` label, and D7 counts every empty poll as a divergence. | Corrected under #202 and #203 |

## 3. jinaga-server against the rule

A bare issue number in this section is jinaga-server's.

| Route | At `b46a798` | Rule | Owner |
|---|---|---|---|
| `POST /read`, anonymous, rules refuse | 403 | 401 with a challenge | #324 |
| Any 401 | no `WWW-Authenticate` in `src/` | `Bearer realm="…"`, plus `resource_metadata` when configured (jinaga-spec#205) | #324, amended |
| `GET /login` and `PUT /content`, no user | 401, no challenge | 401 with a challenge | #324 |
| Content read | 400, then 403 for shape, then 401 or 403, then 404 | matches | route pending: #283, PR #320 |
| `POST /feeds` | 200 always, with decisions | the §1.3 table | #354 |
| Long poll, refused | opens with 200 for every refusal | empty only when reactive; otherwise 401 or 403 at open | #354 |
| One page (plain `GET /feeds/:hash`), refused | an empty 200 | 403, or 401 | #354 |
| `POST /save` and `/write`, any refused fact | 403 for the whole batch | on request, 200 with a verdict per fact, `unauthenticated` where a token could help; otherwise unchanged | #358 |
| `POST /save`, invalid signatures | 403 | 400: a fact's signature is content, not a credential; on the per-fact path, the reason `invalid` | #355, #358 |
| `POST /load`, not distributed | 403 with the body "Unauthorized" | keep 403 with a body that names the refusal; the spec answers the subset, which waits on D9 (the server's served-facts record) | #356; D9 unfiled |
| Named user with no keystore row, on `/save`, `/load`, a feed page or a content route | 500, read from the code (`/read`, `/write` and `/feeds` create the row) | the answer the user gets after `/login` | #357 |
| Named user with no keystore configured | 403 from `AuthorizationNoOp` (inferred) | moot under #344 | #344 |
| Denial bodies | quote the rule specifications | withheld by default, under decision | #254, updated 2026-12-18: the status now carries the class, so withholding hides only the rule text |

The server cannot tell a missing token from an invalid one. It sees only whether `req.user` is set.

## 4. jinaga-replicator (the authentication layer)

A bare issue number in this section is jinaga-replicator's.

Unchanged by the decisions of §1.2 and §1.3. The last two rows are filed as jinaga-replicator#85:

| Case | At `927fcca` | Standard |
|---|---|---|
| No token, anonymous not allowed | 401 "No token", no challenge | 401 with `Bearer realm="…"`, no `error` (#87) |
| An invalid token (undecodable, wrong `iss` or `aud`, bad signature) | 401 with a text reason, no challenge | 401 with `error="invalid_token"` (#87) |
| An expired token | 401 "Invalid signature" (`authenticate.ts:142`) | 401 `invalid_token`, and the text says expired (#87) |
| JWKS unreachable | 503 with `Retry-After` | good practice |
| **An `Authorization` header not of the form `Bearer …`** | **passed through as anonymous, even with `allow-anonymous` off** (`authenticate.ts:79-82, 161-168`) | 401, or 400 `invalid_request` |
| Scheme case | `^Bearer ` is matched case-sensitively | RFC 9110 §11.1: the scheme is case-insensitive |

The non-Bearer bypass is a security defect. It was reproduced at 4.0.1 by calling the compiled middleware with `allow-anonymous` off. `Basic …`, `Token …`, `bearer x.y.z` and a bare `Bearer` all reached `next()` with no user. #85 answers any `Authorization` header other than a `Bearer` credential with 401, whether or not `allow-anonymous` is on, and accepts the scheme in any letter case. #85 is public, and the repository has no private way to report a vulnerability: #86 asks for a `SECURITY.md` and for private reporting to be turned on.

#87 gives every 401 the challenge and names each bad token's case. #88 publishes RFC 9728 metadata, adds `resource_metadata` to the challenge, and passes the realm and the URL to jinaga-server, so both send the same challenge. Once #88 lands, #44's custom hints are superseded.

## 5. jinaga.js

A bare issue number in this section is jinaga.js's.

| Path | At `2e5c0b8` | After jinaga.js#503 |
|---|---|---|
| `get`, `post` | reauthenticate once on 401; 403 raises `ForbiddenError`, with no retry | unchanged |
| A 403 on `POST /feeds` | `refusedAsNull` reads it as "wait for a rule" | `DistributionDeniedError`; `refusedAsNull` is deleted |
| A 401 on `POST /feeds` | rejects | `query` reads the local graph with a diagnostic; `subscribe` rejects |
| The stream | retries 401 and 403 forever, with no reauthentication | reauthenticates once on 401, then stops; stops on 403 |
| A refused page | `query` rejects | ends that feed's fetch; `query` reads the local graph |
| In-process `feeds` | refuses every failure and reports no decisions | decides as a replicator does, with per-feed decisions and the full reason for a structural refusal |
| In-process stream and page | `ForbiddenError` for everything | empty when reactive; 401 when `not-authenticated` |
| WebSocket | `ERR` with no code; drops a reactive subscription | on hold (its listeners make no check on each update) |
| `documentation/feeds.md`, `CLAUDE.md:40` | stale | corrected |
| `AuthenticationOffline` | checks the string `'Unauthorized'`, which nothing throws | unfiled |
| A save the replicator refuses | all or nothing; a refused batch is resent one fact per request, and a 401 stops the flush | jinaga.js#504: asks for verdicts, dequeues what was stored, parks or holds each refused fact by its reason |

The retry rule is stated twice, in jinaga.js `errors.ts` and in jinaga-replicator `subscriptions.ts`. Unfiled.

## 6. What is still open

1. **jinaga-replicator#44** should be closed or restated once jinaga-replicator#88 lands.
2. **Revocation.** A fact refused after its writer's authorization is revoked stays parked, now with its reason (jinaga.js#504). A jinaga.js issue should let the application read parked facts with their reasons, and abandon them. Whether abandoning also removes them from the local store is undecided.
3. **jinaga-spec `compliance.md` D9, the server's `/load` record.** The record drops facts after five minutes, lives in one process's memory, lets any user load what was served anonymously, and admits exact references only. It is drafted in `findings.md`, and unfiled. Until it is fixed, jinaga-server#356 keeps `/load`'s 403.
4. **Security policies elsewhere.** jinaga-server and jinaga-spec have no `SECURITY.md`, jinaga.js's names 2.5.x, and private reporting is off in all four repositories. An organization-wide policy in `jinaga/.github` would cover them. jinaga-replicator#86 is about jinaga-replicator alone.
5. **jinaga.js#128** asks for metadata instead of 403 on subscriptions. jinaga-server#354 and jinaga.js#503 settle its reactive half, and the rest conflicts with jinaga-spec#118. It should be closed or restated.
6. **The waking subscription in jinaga.js.** It may be redundant once no network refuses a reactive reader. Recorded in jinaga.js#503 as out of scope.
7. **Smaller items:** `AuthenticationOffline`'s string check, the retry rule stated twice, and S6's sentence in jinaga-spec's docs.
8. **The WebSocket transport.** On hold.

## 7. Decisions

**Made on 2026-12-18:**
- An anonymous reader gets 401.
- jinaga-replicator answers 401 to any `Authorization` header that is not a `Bearer` credential, whether or not `allow-anonymous` is on (jinaga-replicator#85).
- `/load` keeps its 403 until the server's record of served facts is exact (jinaga-server#356, D9).
- A reactive reader gets an empty result on a stream (the long poll counts as one) and 403 on a one-shot request (a plain page GET, `/read`, or a retry over `query`).
- A refusal that is not reactive is 403. A replicator has no knowledge that the system has quiesced.
- `POST /feeds` answers 200 when every feed is admitted or reactive, 403 when some feed's shape has no rule, and 401 to an anonymous reader whom only rules with a user query could admit.
- `query` reads the local graph on an auth-state refusal and throws only for a structural one.
- At test time, `JinagaTest` exposes distribution rule problems to the developer.
- jinaga-server#354 is a breaking change, shipped in a major release after jinaga.js#503.
- An open stream closes if it ever meets the impossible contradiction.

**Made on 2026-12-18, after the issues above:**
1. **Invalid and expired tokens belong to jinaga-replicator.** Every token that doesn't verify gets 401 with `error="invalid_token"`, and an `error_description` that names expiry as expiry: undecodable, wrong `iss` or `aud`, no subject, bad signature, unknown `kid`, expired. An unreachable JWKS endpoint stays 503. jinaga-spec keeps bad tokens out of its model, and states in its docs that whatever authenticates answers them this way before any rule runs.
2. **The challenge.** Every 401 carries `Bearer realm="…"` (configurable, default `jinaga`), so every answer meets RFC 6750. A deployment that publishes RFC 9728 metadata adds `resource_metadata="…"`. jinaga-server takes the URL as optional config. jinaga-replicator serves `/.well-known/oauth-protected-resource`, built from its `.provider` files, and jinaga-replicator#44 is restated onto RFC 9728, with `client_id` as an extension field.
3. **No challenge on a 403.** A Jinaga 403 is never about the token's privileges, so it carries neither a challenge nor `insufficient_scope`. jinaga-spec records this as a deliberate departure from the letter of RFC 6750 §3.
4. **Saves are decided per fact, on request (revised the same day).** A client that sends `Accept: application/x-jinaga-save-result+json` on `/save` gets 200 with a verdict per fact. The replicator stores every fact the engine accepts and reports each one it refuses, with a reason:
   - `unauthenticated`: an anonymous writer, where a rule for the type names a user;
   - `forbidden`: refused under the current rules and store;
   - `predecessor-refused`: a predecessor in the batch was refused;
   - one reason for each other failure that belongs to a single fact: a missing predecessor, a hash mismatch, a bad signature.

   What is stored is closed under predecessors, and doesn't depend on the batch's order. Failures of the whole request stay HTTP: 400 for a malformed body, 413, 401 for a bad token, and 5xx. A request without the header keeps today's all-or-nothing answer, 201 or 403. The per-fact reasons carry the read rule's 401/403 distinction, so the batch rule first proposed is dropped. It would have stalled jinaga.js, which treats a 401 as a connection failure. The content upload's RW-1 is unchanged. Revocation is not resolved by this: a refused fact stays parked until the application decides what to do with it.
