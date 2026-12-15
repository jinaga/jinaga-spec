import JinagaSpec.FeedCases
import JinagaSpec.Purge

/-!
# Purge vectors (jinaga-spec#165 T19)

Each case is a read, the model's purge conditions (jinaga-spec#20), a graph
and the root whose purge is checked. `Vectors.lean` writes, for each, cut G
under the purge conditions (`Specification.feedsUnder`), what each feed
delivers, what the read permits under them, whether `withholdPChecks` and
`purgeSpares` pass, and what the purge keeps. `CheckPurge.lean` screens the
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
    pcs := [cancelPurge], root := 1, spares := false },
  -- The review's four reads (jinaga-spec#165 T19): each is well formed and rooted at every depth, carries
  -- the purge condition on every match of the root's type, passes `withholdPChecks` under the purge tags
  -- and jinaga.js's `testSpecificationForCompliance`, and still sends a fact the purge removes.
  { feed := {
      name := "purge-positive-sibling",
      description := "Negative vector of `purgeSpares`: a store's orders that are paid, unless held and unless cancelled, the cancellation a purge condition. The order is cancelled, held and paid. The guard does not reach a positive condition: the payment is joined into the order's level, and the cancellation's own excluding feed, never guarded, sends it with the trigger. The purge of the order removes the payment.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "o" "Order" [path [r "store" "Store"] "s",
        exists' [unknown "p" "Paid" [path [r "order" "Order"] "o"]],
        notExists [unknown "h" "Hold" [path [r "order" "Order"] "o"]],
        notExists [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]]]] (fact "o"),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩,
        ⟨3, "Hold", [("order", 1)]⟩, ⟨4, "Paid", [("order", 1)]⟩] },
    pcs := [cancelPurge], root := 1, spares := false },
  { feed := {
      name := "purge-root-as-given",
      description := "Negative vector of `purgeSpares`: an order's holds, the order a given. A given carries no condition, so nothing guards the root: the hold of the cancelled order is sent, and the purge removes it.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("o", "Order")] [unknown "h" "Hold" [path [r "order" "Order"] "o"]] (fact "h"),
      givens := [("o", 1)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩,
        ⟨3, "Hold", [("order", 1)]⟩] },
    pcs := [cancelPurge], root := 1, spares := false },
  { feed := {
      name := "purge-line-by-product",
      description := "Negative vector of `purgeSpares`: a product's lines. A line points at an order and a product; the read reaches it through the product and never names the order, so nothing in its text says the line descends from a purgeable root. The line of the cancelled order is sent, and the purge removes it. Whether a line descends from an order is a fact of the model's roles, not of the read.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("p", "Product")] [unknown "l" "Line" [path [r "product" "Product"] "p"]] (fact "l"),
      givens := [("p", 0)],
      graph := [⟨0, "Product", []⟩, ⟨4, "Store", []⟩, ⟨1, "Order", [("store", 4)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩,
        ⟨3, "Line", [("order", 1), ("product", 0)]⟩] },
    pcs := [cancelPurge], root := 1, spares := false },
  { feed := {
      name := "purge-in-negative",
      description := "Negative vector of `purgeSpares`: a store's clerks with no order that is neither cancelled nor held. The guarded order is inside a negative condition, so its hold is a witness of a restoration at depth 2, which the guard does not reach: the hold of the cancelled order is sent, and the purge removes it.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "k" "Clerk" [path [r "store" "Store"] "s",
        notExists [unknown "o" "Order" [path [r "clerk" "Clerk"] "k",
          notExists [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]],
          notExists [unknown "h" "Hold" [path [r "order" "Order"] "o"]]]]]] (fact "k"),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨5, "Clerk", [("store", 0)]⟩, ⟨1, "Order", [("clerk", 5)]⟩,
        ⟨2, "Cancelled", [("order", 1)]⟩, ⟨3, "Hold", [("order", 1)]⟩] },
    pcs := [cancelPurge], root := 1, spares := false },
  -- No check of the read's text implies `purgeSpares`: on an untyped graph, a fact any read permits can
  -- descend from a cancelled root the read never names.
  { feed := {
      name := "purge-untyped-descendant",
      description := "Negative vector of `purgeSpares`: the read of purge-sibling-guarded, every match guarded, on a graph where order 5 also points, by a role the read never walks, at the cancelled order 1. Order 5 is not cancelled, so it is sent; the purge of order 1 removes its strict descendants by any role, order 5 among them. A model whose Order has no role of type Order rules this graph out; the read cannot.",
      source := "jinaga/jinaga-spec#165",
      spec := ordersUnlessHeld true,
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩,
        ⟨5, "Order", [("store", 0), ("split", 1)]⟩] },
    pcs := [cancelPurge], root := 1, spares := false },
  { feed := {
      name := "purge-two-valued-role",
      description := "Negative vector of `purgeSpares`: a store's orders unless cancelled, with each order's holds, every match of the root's type guarded. Hold 6's role `order` names the live order 5 and the cancelled order 1, as a well-typed model allows when a role may name several predecessors. The hold is sent through order 5; the purge of order 1 removes it.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "o" "Order" [path [r "store" "Store"] "s",
          notExists [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]]]]
        (.composite [.specification "holds" [unknown "h" "Hold" [path [r "order" "Order"] "o"]] (fact "h")]),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩,
        ⟨5, "Order", [("store", 0)]⟩, ⟨6, "Hold", [("order", 5), ("order", 1)]⟩] },
    pcs := [cancelPurge], root := 1, spares := false }]

end JinagaSpec
