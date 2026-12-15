import JinagaSpec.Content
import JinagaSpec.Walk

/-!
# Admitting a read lazily (jinaga-spec#144)

A read's feeds are chosen by the requester: `n` restorable conditions give
`2^(n+1) − 1` of them, and nothing in the policy bounds `n`. The policy
admits a read when each of its feeds is shared (`Policy.shares`) or covered
(`Policy.distributes`). Admission checks the feeds in the order the walk
yields them (`Proof.walkFeeds`, `walkFeeds`), and stops at the first that is
not: it builds no feed after that one, and checks none.

- It decides what `Policy.shares` and `Policy.distributes` decide
  (`Proof.walkFeeds_eq`, `all_take_checked`).
- A refused read stops at the first feed that is not shared: every feed it
  checks before the last is shared (`checked_shared`).
- Of a read's shared feeds, no two of them `SameReadFeed`, there are at most
  `Σ (k(m + 1))^k` over the policy's established feeds
  (`Policy.shared_count`, `Proofs/Admit.lean`): polynomial in the read's
  givens `m`, of a degree `k` the policy bounds.
- That is a bound on distinct feeds, not on what admission checks. The walk
  can yield one feed identity superpolynomially many times (121 feeds
  against 75 distinct at n = 4, K = 1; `read-shared-restorations`, 40
  against 21; 31 under the cut as written, before T15b), and a permitted read checks every one. So the cost of a
  permitted read with shared restorations is not bounded by a polynomial in
  the policy: R4 is not met there, and that is open as jinaga-spec#151
  (`docs/findings.md`).

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-- A read's feeds, in the order the walk yields them: `Proof.feeds`
(`Proof.walkFeeds_eq`), built only as far as admission reads them. -/
def Proof.walkFeeds (p : Proof) : List Proof :=
  (walkFeedsBy (.grant (withDistinctLabels p.spec.feedForm).grantCtx) (withDistinctLabels p.spec.feedForm)).map p.feedProof

/-- How many of `fs` are checked, in order, to decide whether `ok` holds of
every one: up to and including the first it refuses, or all of them. -/
def checkedUntil {α : Type} (ok : α → Bool) : List α → Nat
  | [] => 0
  | f :: fs => if ok f then checkedUntil ok fs + 1 else 1

end JinagaSpec
