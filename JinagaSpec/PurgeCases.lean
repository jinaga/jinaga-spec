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
  /-- Why the vector lies outside what T19b guarantees, or `""` (`docs/tiers.md`, T19b). -/
  givenUp : String := ""

private def r := role

/-- An order is cancelled: its descendants may be purged, all but the cancellation. -/
def cancelPurge : PurgeCondition :=
  spec [("o", "Order")] [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]] (.composite [])

/-- A document is deleted. -/
def deletePurge : PurgeCondition :=
  spec [("d", "Document")] [unknown "x" "Deleted" [path [r "document" "Document"] "d"]] (.composite [])

/-- A customer is purged once it has a note and a flag: two matches joined only
through the given, so not topped (`PurgeCondition.isTopped`). -/
def noteFlagPurge : PurgeCondition :=
  spec [("cu", "Customer")] [unknown "a" "Note" [path [r "customer" "Customer"] "cu"],
    unknown "d" "Flag" [path [r "customer" "Customer"] "cu"]] (.composite [])

/-- A cancellation is disputed: its root, the cancellation, is the trigger
of `cancelPurge`, so `[cancelPurge, disputePurge]` is not unchained. -/
def disputePurge : PurgeCondition :=
  spec [("c", "Cancelled")] [unknown "d" "Disputed" [path [r "cancelled" "Cancelled"] "c"]] (.composite [])

/-- A line is removed. -/
def removePurge : PurgeCondition :=
  spec [("l", "Line")] [unknown "x" "Removed" [path [r "line" "Line"] "l"]] (.composite [])

/-- An order is cancelled unless the cancellation is revoked: an existential
condition, so not of #20's shape (`PurgeCondition.isShaped`). -/
def revocablePurge : PurgeCondition :=
  spec [("o", "Order")] [unknown "c" "Cancelled" [path [r "order" "Order"] "o",
    notExists [unknown "v" "Revoked" [path [r "cancelled" "Cancelled"] "c"]]]] (.composite [])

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
    pcs := [cancelPurge], root := 1, spares := false,
    givenUp := "not a guarded read: the order carries no purge condition" },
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
    pcs := [cancelPurge], root := 1, spares := false,
    givenUp := "a guarded read, but the purge does not spare what it permits (`purgeSpares`): the cancellation's feed joins the payment the purge removes, so after the purge no feed sends the trigger" },
  { feed := {
      name := "purge-root-as-given",
      description := "Negative vector of `purgeSpares`: an order's holds, the order a given. A given carries no condition, so nothing guards the root: the hold of the cancelled order is sent, and the purge removes it.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("o", "Order")] [unknown "h" "Hold" [path [r "order" "Order"] "o"]] (fact "h"),
      givens := [("o", 1)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩,
        ⟨3, "Hold", [("order", 1)]⟩] },
    pcs := [cancelPurge], root := 1, spares := false,
    givenUp := "a secondary read given a purged root: its feeds deliver the hold before the purge and nothing after, so `/feeds` given the order answers differently once it is purged" },
  { feed := {
      name := "purge-line-by-product",
      description := "Negative vector of `purgeSpares`: a product's lines. A line points at an order and a product; the read reaches it through the product and never names the order, so nothing in its text says the line descends from a purgeable root. The line of the cancelled order is sent, and the purge removes it. Whether a line descends from an order is a fact of the model's roles, not of the read.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("p", "Product")] [unknown "l" "Line" [path [r "product" "Product"] "p"]] (fact "l"),
      givens := [("p", 0)],
      graph := [⟨0, "Product", []⟩, ⟨4, "Store", []⟩, ⟨1, "Order", [("store", 4)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩,
        ⟨3, "Line", [("order", 1), ("product", 0)]⟩] },
    pcs := [cancelPurge], root := 1, spares := false,
    givenUp := "a descendant reached around its root: the line is reached through its product, no feed of the read sends the cancellation, and a replica that held the line keeps it" },
  { feed := {
      name := "purge-in-negative",
      description := "Negative vector of `purgeSpares`: a store's clerks with no order that is neither cancelled nor held. The guarded order is inside a negative condition, so its hold is a witness of a restoration at depth 2, which the guard does not reach: the hold of the cancelled order is sent, and the purge removes it. A guarded read (the clerk carries no other negative condition), and its feeds send the trigger.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "k" "Clerk" [path [r "store" "Store"] "s",
        notExists [unknown "o" "Order" [path [r "clerk" "Clerk"] "k",
          notExists [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]],
          notExists [unknown "h" "Hold" [path [r "order" "Order"] "o"]]]]]] (fact "k"),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨5, "Clerk", [("store", 0)]⟩, ⟨1, "Order", [("clerk", 5)]⟩,
        ⟨2, "Cancelled", [("order", 1)]⟩, ⟨3, "Hold", [("order", 1)]⟩] },
    pcs := [cancelPurge], root := 1, spares := false,
    givenUp := "not a guarded read: the order is written inside a negative condition; nor does the purge spare what it permits (`purgeSpares`): the hold of the cancelled order is a witness of a restoration at depth 2, which the purge removes" },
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
    pcs := [cancelPurge], root := 1, spares := false,
    givenUp := "a descendant reached around its root: order 5 points at the cancelled order 1 by a role the read never walks" },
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
    pcs := [cancelPurge], root := 1, spares := false,
    givenUp := "a descendant reached around its root: the hold is reached through the live order its role also names" },
  -- T19b: guarded reads. A match of a root's type written inside an existential condition, beside a
  -- negative condition that can hold back its guard's excluding feed: these carry the purge condition on
  -- every match of the root's type, and are not guarded reads (clause (b) of `Match.isGuardedBy`).
  { feed := {
      name := "purge-guard-root-in-positive-condition",
      description := "Not a guarded read (jinaga-spec#165 T19b): a store's clerks that have an order not cancelled, unless suspended; the order is written inside a positive condition and carries the purge condition. The clerk is suspended and its order cancelled. The suspension's excluding feed holds the clerk's whole level, the order with it, so it sends order 2; the cancellation's feed holds the clerk filtered by its suspension, so the trigger is never sent: the feeds deliver a root and not its trigger.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "k" "Clerk" [path [r "store" "Store"] "s",
        exists' [unknown "o" "Order" [path [r "clerk" "Clerk"] "k",
          notExists [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]]]],
        notExists [unknown "z" "Suspended" [path [r "clerk" "Clerk"] "k"]]]] (fact "k"),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Clerk", [("store", 0)]⟩, ⟨2, "Order", [("clerk", 1)]⟩,
        ⟨3, "Cancelled", [("order", 2)]⟩, ⟨4, "Suspended", [("clerk", 1)]⟩] },
    pcs := [cancelPurge], root := 2,
    givenUp := "not a guarded read: the order is written inside a positive condition, beside the clerk's suspension, which holds back the cancellation's excluding feed" },
  { feed := {
      name := "purge-guard-root-in-negative-beside-another",
      description := "Not a guarded read (jinaga-spec#165 T19b): a store's clerks with no order that is not cancelled, unless suspended; the order is written inside a negative condition beside the suspension. The excluding feed of the order's condition sends order 2; the cancellation is a witness of its restoration, which completes the clerk's level only while the clerk is not suspended, so the trigger is never sent.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "k" "Clerk" [path [r "store" "Store"] "s",
        notExists [unknown "o" "Order" [path [r "clerk" "Clerk"] "k",
          notExists [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]]]],
        notExists [unknown "z" "Suspended" [path [r "clerk" "Clerk"] "k"]]]] (fact "k"),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Clerk", [("store", 0)]⟩, ⟨2, "Order", [("clerk", 1)]⟩,
        ⟨3, "Cancelled", [("order", 2)]⟩, ⟨4, "Suspended", [("clerk", 1)]⟩] },
    pcs := [cancelPurge], root := 2,
    givenUp := "not a guarded read: the order is written inside a negative condition, beside the clerk's suspension, which holds back the cancellation's restoration" },
  { feed := {
      name := "purge-guard-root-beside-root",
      description := "Not a guarded read (jinaga-spec#165 T19b): a store's clerks that have an order not cancelled and no line not removed; lines are roots too. The order is written inside a positive condition, the line inside a negative one beside it, each carrying its purge condition. Line 4 is live and order 2 cancelled. The line condition's excluding feed holds the clerk's whole level, the order with it, so it sends order 2; the cancellation's feed holds the clerk filtered by the line condition, which line 4 fails, so the trigger is never sent.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "k" "Clerk" [path [r "store" "Store"] "s",
        exists' [unknown "o" "Order" [path [r "clerk" "Clerk"] "k",
          notExists [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]]]],
        notExists [unknown "l" "Line" [path [r "clerk" "Clerk"] "k",
          notExists [unknown "x" "Removed" [path [r "line" "Line"] "l"]]]]]] (fact "k"),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Clerk", [("store", 0)]⟩, ⟨2, "Order", [("clerk", 1)]⟩,
        ⟨3, "Cancelled", [("order", 2)]⟩, ⟨4, "Line", [("clerk", 1)]⟩] },
    pcs := [cancelPurge, removePurge], root := 2,
    givenUp := "not a guarded read: the line is written inside a negative condition beside the order, and holds back the cancellation's excluding feed" },
  { feed := {
      name := "purge-guard-root-in-root",
      description := "Not a guarded read (jinaga-spec#165 T19b): a store's orders not cancelled that have a line not removed; lines are roots too. The line is written inside a positive condition on the order, beside the order's own purge condition. Order 2 is cancelled and its line 4 removed. The cancellation's excluding feed holds the order's whole level, the line with it, so it sends line 4; the removal's feed holds the order filtered by its cancellation, so the removal is never sent: the feeds deliver a root and not its trigger.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "k" "Clerk" [path [r "store" "Store"] "s"],
        unknown "o" "Order" [path [r "clerk" "Clerk"] "k",
          notExists [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]],
          exists' [unknown "l" "Line" [path [r "order" "Order"] "o",
            notExists [unknown "x" "Removed" [path [r "line" "Line"] "l"]]]]]] (fact "o"),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Clerk", [("store", 0)]⟩, ⟨2, "Order", [("clerk", 1)]⟩,
        ⟨3, "Cancelled", [("order", 2)]⟩, ⟨4, "Line", [("order", 2)]⟩, ⟨5, "Removed", [("line", 4)]⟩] },
    pcs := [cancelPurge, removePurge], root := 4,
    givenUp := "not a guarded read: the line is written inside a condition on the order, beside the order's purge condition, which holds back the removal's excluding feed" },
  { feed := {
      name := "purge-guard-root-in-root-kept",
      description := "Not a guarded read (jinaga-spec#165 T19b): as purge-guard-root-in-root, but the line is reached from the clerk, and belongs to an order of another store. The cancelled order's purge does not remove line 4, so the purge keeps a root whose removal the feeds never send.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "k" "Clerk" [path [r "store" "Store"] "s"],
        unknown "o" "Order" [path [r "clerk" "Clerk"] "k",
          notExists [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]],
          exists' [unknown "l" "Line" [path [r "clerk" "Clerk"] "k",
            notExists [unknown "x" "Removed" [path [r "line" "Line"] "l"]]]]]] (fact "o"),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Clerk", [("store", 0)]⟩, ⟨2, "Order", [("clerk", 1)]⟩,
        ⟨3, "Cancelled", [("order", 2)]⟩, ⟨8, "Store", []⟩, ⟨7, "Clerk", [("store", 8)]⟩, ⟨6, "Order", [("clerk", 7)]⟩,
        ⟨4, "Line", [("order", 6), ("clerk", 1)]⟩, ⟨5, "Removed", [("line", 4)]⟩] },
    pcs := [cancelPurge, removePurge], root := 4,
    givenUp := "not a guarded read: the line is written inside a condition on the order, beside the order's purge condition, which holds back the removal's excluding feed" },
  { feed := {
      name := "purge-unguarded-root-in-child",
      description := "Not a guarded read (jinaga-spec#165 T19b): a store's clerks, each with its orders and their holds, the cancellation a purge condition; the order is written only in a child specification, without the purge condition. The order is cancelled and held. The child's feeds send the hold, which the purge removes. jinaga.js's `testSpecificationForCompliance` reads only the top-level matches, so it admits the read.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "k" "Clerk" [path [r "store" "Store"] "s"]]
        (.composite [.fact "k" "k", .specification "orders" [unknown "o" "Order" [path [r "clerk" "Clerk"] "k"]]
          (.composite [.fact "o" "o", .specification "holds" [unknown "h" "Hold" [path [r "order" "Order"] "o"]] (fact "h")])]),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Clerk", [("store", 0)]⟩, ⟨2, "Order", [("clerk", 1)]⟩,
        ⟨3, "Cancelled", [("order", 2)]⟩, ⟨4, "Hold", [("order", 2)]⟩] },
    pcs := [cancelPurge], root := 2, spares := false,
    givenUp := "not a guarded read: the order, written in a child specification, carries no purge condition" },
  { feed := {
      name := "purge-path-through-root",
      description := "Negative vector of `Specification.isGuardedRead` (jinaga-spec#165 T19b): a store's lines, reached by `l->order: Order->store: Store = s`, a path through the order's type. No match binds the order, so no feed carries the cancellation, and the purge of the cancelled order removes line 3, which the read permits (`purgeSpares` fails). The path is refused, as jinaga.js's `testSpecificationForCompliance` refuses it (`hasIntermediateType`).",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "l" "Line" [path [r "order" "Order", r "store" "Store"] "s"]] (fact "l"),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩,
        ⟨3, "Line", [("order", 1)]⟩] },
    pcs := [cancelPurge], root := 1, spares := false,
    givenUp := "not a guarded read: a path passes through the order's type" },
  { feed := {
      name := "purge-trigger-is-root",
      description := "Negative vector of `isUnchained` (jinaga-spec#165 T19b): a store's orders unless cancelled, and a cancellation is purged once disputed, so the cancellation is both a trigger and a root. The read is guarded, and its feeds send the cancellation, but never its dispute: the dispute's match is inside a purge condition, which no read guards.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "o" "Order" [path [r "store" "Store"] "s",
        notExists [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]]]] (fact "o"),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩,
        ⟨3, "Disputed", [("cancelled", 2)]⟩] },
    pcs := [cancelPurge, disputePurge], root := 1,
    givenUp := "the purge conditions are not unchained: the cancellation is a trigger and a root" },
  -- The purge conditions' checks (`isShaped`, `isTopped`) and the graph's (`sparesTriggers`).
  { feed := {
      name := "purge-condition-not-topped",
      description := "Negative vector of `PurgeCondition.isTopped` (jinaga-spec#165 T19b): a customer is purged once it has a note and a flag, two matches joined only through the given. A result's facts are not all below one of them. The only evidence that this matters is a history that also breaks `Graph.sparesTriggers` (`check-feeds purge`, `a purge condition not topped, breaking sparesTriggers`): the cancellation's purge removes the note, so purge on save depends on the order facts arrive in. Whether `isTopped` is needed once `sparesTriggers` holds is open.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "cu" "Customer" [path [r "store" "Store"] "s",
        notExists [unknown "a" "Note" [path [r "customer" "Customer"] "cu"],
          unknown "d" "Flag" [path [r "customer" "Customer"] "cu"]]]] (fact "cu"),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Customer", [("store", 0)]⟩, ⟨2, "Note", [("customer", 1)]⟩,
        ⟨3, "Flag", [("customer", 1)]⟩, ⟨4, "Order", [("customer", 1)]⟩] },
    pcs := [noteFlagPurge], root := 1,
    givenUp := "the purge condition is not topped" },
  { feed := {
      name := "purge-condition-with-existential",
      description := "Negative vector of `PurgeCondition.isShaped` (jinaga-spec#165 T19b, jinaga-spec#20): an order is cancelled unless its cancellation is revoked. A revocation arriving after the purge makes the trigger disappear, and the facts the purge removed do not come back.",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "o" "Order" [path [r "store" "Store"] "s",
        notExists [unknown "c" "Cancelled" [path [r "order" "Order"] "o",
          notExists [unknown "v" "Revoked" [path [r "cancelled" "Cancelled"] "c"]]]]]] (fact "o"),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨2, "Cancelled", [("order", 1)]⟩] },
    pcs := [revocablePurge], root := 1,
    givenUp := "the purge condition is not of #20's shape" },
  { feed := {
      name := "purge-triggers-not-spared",
      description := "Negative vector of `Graph.sparesTriggers` (jinaga-spec#165 T19b): a store's orders unless cancelled, with their lines. Order 1 is cancelled by a fact (2) that also points at order 7, which is cancelled (8): the purge of order 7 removes order 1's trigger. Purge on save then keeps line 3 or not depending on the order the facts arrive in (`check-feeds purge`, `one purge condition, a trigger purged by another root`).",
      source := "jinaga/jinaga-spec#165",
      spec := spec [("s", "Store")] [unknown "o" "Order" [path [r "store" "Store"] "s",
          notExists [unknown "c" "Cancelled" [path [r "order" "Order"] "o"]]]]
        (.composite [.fact "o" "o", .specification "lines" [unknown "l" "Line" [path [r "order" "Order"] "o"]] (fact "l")]),
      givens := [("s", 0)],
      graph := [⟨0, "Store", []⟩, ⟨1, "Order", [("store", 0)]⟩, ⟨7, "Order", [("store", 0)]⟩,
        ⟨8, "Cancelled", [("order", 7)]⟩, ⟨2, "Cancelled", [("order", 1), ("other", 7)]⟩, ⟨3, "Line", [("order", 1)]⟩] },
    pcs := [cancelPurge], root := 1,
    givenUp := "the graph breaks `sparesTriggers`: a purge removes another root's trigger, and keeps that root" }]


end JinagaSpec
