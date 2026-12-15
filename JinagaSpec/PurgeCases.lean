import JinagaSpec.FeedCases
import JinagaSpec.Purge

/-!
# Purge vectors (jinaga-spec#165 T19)

Each case is a read, the model's purge conditions (jinaga-spec#20), a graph
and the root whose purge is checked. `Vectors.lean` writes, for each, cut G
under the purge conditions (`Specification.feedsUnder`), what each feed
delivers, what the read permits under them, whether `withholdPChecks` and
`purgeSpares` pass, and what the purge keeps. `CheckFeeds.lean` screens the
statements and the guard's mutants on them.
-/
namespace JinagaSpec

open Build

structure PurgeCase where
  feed : FeedCase
  pcs : List PurgeCondition
  root : FactId
  /-- Whether the purge of `root` spares what the read permits: `false` on
  the negative vector of `purgeSpares`. -/
  spares : Bool := true

private def r := role

/-- An order is cancelled: its descendants may be purged, all but the cancellation. -/
def cancelPurge : PurgeCondition :=
  spec [("o", "Order")] [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]] (.composite [])

/-- A document is deleted. -/
def deletePurge : PurgeCondition :=
  spec [("d", "Document")] [unknown "x" "Deleted" [path [r "document" "Document"] "d"]] (.composite [])

def ordersUnlessHeld (cancelFirst : Bool) : Specification :=
  let c := notExists [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]]
  let h := notExists [unknown "h" "Hold" [path [r "order" "Order"] "o"]]
  spec [("s", "Store")] [unknown "o" "Order" ([path [r "store" "Store"] "s"] ++ if cancelFirst then [c, h] else [h, c])]
    (fact "o")

def purgeCases : List PurgeCase := [
  { feed := {
      name := "purge-sibling-guarded",
      description := "withhold-purge-sibling-condition, fixed (jinaga-spec#165 T19): a store's orders unless cancelled and unless held, the cancellation a purge condition (jinaga-spec#20). The order is cancelled and held. The purge condition guards the order's other condition: the hold's excluding feed holds the order filtered by its cancellation, so the hold is not sent, and the cancellation, the trigger, is. The purge of the order keeps the cancellation and drops the hold; the feeds deliver the same from the purged graph.",
      source := "jinaga/jinaga-spec#165",
      spec := ordersUnlessHeld true,
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩,
        ⟨3, "Hold", [("order", 1)]⟩] },
    pcs := [cancelPurge], root := 1 },
  { feed := {
      name := "purge-sibling-hold-first",
      description := "purge-sibling-guarded with the hold written first. The cut walks each match's purge conditions first (`Specification.purgeOrdered`), so the hold is guarded whichever is written first. jinaga.js, with no purge conditions, withholds the hold only when the cancellation is written first: its excluding feed holds the conditions written before it.",
      source := "jinaga/jinaga-spec#165",
      spec := ordersUnlessHeld false,
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩,
        ⟨3, "Hold", [("order", 1)]⟩] },
    pcs := [cancelPurge], root := 1 },
  { feed := {
      name := "purge-trigger-spared",
      description := "The same read on two orders: order 1 is cancelled and not held, order 3 is held and not cancelled. The cancellation, the trigger, is always sent: the purge condition's own excluding feed is never guarded. The hold of the order not cancelled is sent. The purge of order 1 keeps its cancellation.",
      source := "jinaga/jinaga-spec#165",
      spec := ordersUnlessHeld true,
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩,
        ⟨3, "Order", [("store", 0)]⟩, ⟨4, "Hold", [("order", 3)]⟩] },
    pcs := [cancelPurge], root := 1 },
  { feed := {
      name := "purge-with-grants",
      description := "A project's documents, given the user's membership in it, unless deleted and unless flagged, the deletion a purge condition. The membership is a grant of the document, written first (cut G, T18b). Document 3 is deleted and flagged: its flag is not sent, its deletion is. Document 6 is flagged: its flag is sent. The purge of document 3 keeps the deletion.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("p", "Project"), ("u", "User")]
        [unknown "m" "Membership" [path [r "project" "Project"] "p", path [r "user" "User"] "u"],
         unknown "d" "Document" [path [r "project" "Project"] "p",
           notExists [unknown "f" "Flag" [path [r "document" "Document"] "d"]],
           notExists [unknown "x" "Deleted" [path [r "document" "Document"] "d"]]]]
        (fact "d"),
      givens := [("p", 0), ("u", 1)],
      graph := [⟨0, "Project", []⟩, ⟨1, "User", []⟩, ⟨2, "Membership", [("project", 0), ("user", 1)]⟩,
        ⟨3, "Document", [("project", 0)]⟩, ⟨4, "Deleted", [("document", 3)]⟩, ⟨5, "Flag", [("document", 3)]⟩,
        ⟨6, "Document", [("project", 0)]⟩, ⟨7, "Flag", [("document", 6)]⟩] },
    pcs := [deletePurge], root := 3 },
  { feed := {
      name := "purge-unguarded-root",
      description := "Negative vector of `purgeSpares`: a store's orders unless held, with the cancellation a purge condition the read does not carry. The order is not guarded, so the read permits the hold of a cancelled order, which the purge removes: the purge does not spare what the read permits, and the feeds send the hold.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "o" "Order" [path [r "store" "Store"] "s",
        notExists [unknown "h" "Hold" [path [r "order" "Order"] "o"]]]] (fact "o"),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩,
        ⟨3, "Hold", [("order", 1)]⟩] },
    pcs := [cancelPurge], root := 1, spares := false }]

end JinagaSpec
