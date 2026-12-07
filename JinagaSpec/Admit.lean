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
- Every feed it checks before the last is shared, so the distinct feeds
  among them are bounded by the policy (`Policy.shared_count`,
  `Proofs/Admit.lean`). That the feeds it checks are so bounded, counted
  with their repeats, is open (`docs/findings.md`).

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-- A read's feeds, in the order the walk yields them: `Proof.feeds`
(`Proof.walkFeeds_eq`), built only as far as admission reads them. -/
def Proof.walkFeeds (p : Proof) : List Proof := (JinagaSpec.walkFeeds (withDistinctLabels p.spec.collapsed)).map p.feedProof

/-- How many of `fs` are checked, in order, to decide whether `ok` holds of
every one: up to and including the first it refuses, or all of them. -/
def checkedUntil {α : Type} (ok : α → Bool) : List α → Nat
  | [] => 0
  | f :: fs => if ok f then checkedUntil ok fs + 1 else 1

end JinagaSpec
