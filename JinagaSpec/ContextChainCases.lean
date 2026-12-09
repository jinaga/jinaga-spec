import JinagaSpec.ChainCases
import JinagaSpec.ContextChain
import JinagaSpec.FeedCases

/-!
# Named cases for the context-chain rule (jinaga-spec#165, T4)

Each is a specification, its givens' conditions included, and the refusals
`ConditionedSpecification.contextChainErrors` gives it: none for a context
chain, else each located at the clause it breaks. `lake exe vectors` writes one
vector per case (`vectors/context-chain/`), and checks that each mutant of the
rule (`contextChainMutants`, `Vectors.lean`) decides some case otherwise.
-/
namespace JinagaSpec

open Build

structure ContextChainCase where
  name : String
  description : String
  source : String
  spec : ConditionedSpecification
  errors : List ChainError
  /-- The feeds cut as written are the feeds in canonical order. -/
  written : Bool := true
  /-- The feeds of its path conditions sorted (`Specification.sortPaths`), cut
  as written, are the feeds in canonical order. -/
  sorted : Bool := true
  /-- The sixth tier accepts it (`isForked`, read after the givens'
  conditions are reduced). -/
  forked : Bool := true

private def r (n t : Name) : Role := role n t
private def plain (s : Specification) : ConditionedSpecification := .ofSpecification s

/-- An office's employees who are a user, the two givens joined in the other
order than they are given, and their open tasks. -/
def ctxTwoGivens : Specification :=
  spec [("p1", "Office"), ("p2", "User")]
    [unknown "u" "Employee" [path [r "user" "User"] "p2", path [r "office" "Office"] "p1"],
     unknown "t" "Task" [path [r "employee" "Employee"] "u", notExists [unknown "d" "Done" [path [r "task" "Task"] "t"]]]]
    (fact "t")

/-- A topic's messages a user has not read: the negative condition joins the
message and the user, a given. -/
def ctxUnread (swapped : Bool) : Specification :=
  let read := unknown "rd" "Read" (if swapped then [path [r "user" "User"] "u", path [r "message" "Message"] "m"]
    else [path [r "message" "Message"] "m", path [r "user" "User"] "u"])
  spec [("u", "User"), ("t", "Topic")]
    [unknown "m" "Message" (if swapped then [notExists [read], path [r "topic" "Topic"] "t"]
      else [path [r "topic" "Topic"] "t", notExists [read]])]
    (fact "m")

/-- A group's items and their entries, with the notes on each entry that an
author wrote on its item: the child's match joins the entry, the item and the
author, a given. -/
def ctxChild : Specification :=
  spec [("g", "Group"), ("w", "User")]
    [unknown "a" "Item" [path [r "group" "Group"] "g"],
     unknown "b" "Entry" [path [r "item" "Item"] "a"]]
    (.composite [.fact "b" "b", .specification "notes"
      [unknown "c" "Note" [path [r "entry" "Entry"] "b", path [r "item" "Item"] "a", path [r "author" "User"] "w"]] (fact "c")])

/-- jinaga.js `connectedDescendantsSpec.ts`, "J! ordered to reach c through x". -/
def ctxLaterJoin : Specification :=
  spec [("p1", "R"), ("p2", "A")]
    [unknown "u" "A" [path [r "a" "A"] "p2"],
     unknown "x" "B" [path [r "u" "A"] "u"],
     unknown "c" "A" [path [] "x" [r "c" "A"], path [r "r" "R"] "p1", notExists [unknown "e" "E" [path [r "c" "A"] "c"]]]]
    (fact "x")

/-- The key gate: a location's records not updated there, and their marks.
The negative condition's match joins the location, another match of the level
holding the record, besides the record. -/
def ctxKeyGate : Specification :=
  spec [("g", "Group")]
    [unknown "l" "Location" [path [r "group" "Group"] "g"],
     unknown "rc" "Record" [path [r "location" "Location"] "l",
       notExists [unknown "up" "Update" [path [r "record" "Record"] "rc", path [r "location" "Location"] "l"]]],
     unknown "m" "Mark" [path [r "record" "Record"] "rc"]]
    (fact "m")

/-- A topic's messages that have a reaction and that a user has not read:
the positive condition written before the negative one, whose match joins the
message and the user, a given. -/
def ctxPolarBy (rx rd : Name) : Specification :=
  spec [("u", "User"), ("t", "Topic")]
    [unknown "m" "Message" [path [r "topic" "Topic"] "t",
      exists' [unknown rx "Reaction" [path [r "message" "Message"] "m"]],
      notExists [unknown rd "Read" [path [r "user" "User"] "u", path [r "message" "Message"] "m"]]]]
    (fact "m")

def ctxPolar : Specification := ctxPolarBy "rx" "rd"

/-- An item with a negative condition whose match joins the context (the
group, a given) and not the item it is written on: its excluding feed holds
the item and the close, joined by nothing but the given. -/
def ctxConditionJoinsContext : Specification :=
  spec [("g", "Group")]
    [unknown "a" "Item" [path [r "group" "Group"] "g", notExists [unknown "d" "Close" [path [r "group" "Group"] "g"]]]]
    (fact "a")

/-- A group's items and entries, the entry joining the group and not the item:
the feed holding both is a product. -/
def ctxLaterJoinsContextOnly : Specification :=
  spec [("g", "Group")]
    [unknown "a" "Item" [path [r "group" "Group"] "g"],
     unknown "b" "Entry" [path [r "group" "Group"] "g"]]
    (fact "b")

/-- An item's negative condition whose level is a product: its second match
joins the group, a given, and not the first. -/
def ctxInnerProduct : Specification :=
  spec [("g", "Group")]
    [unknown "a" "Item" [path [r "group" "Group"] "g",
      notExists [unknown "d" "Delete" [path [r "item" "Item"] "a"], unknown "e" "Note" [path [r "group" "Group"] "g"]]]]
    (fact "a")

/-- A group's items, with a tag, with a comment, and not deleted: two positive
conditions and a negative one on one match. -/
def ctxTwoPositivesNegative : Specification :=
  spec [("g", "Group")]
    [unknown "a" "Item" [path [r "group" "Group"] "g",
      exists' [unknown "t" "Tag" [path [r "item" "Item"] "a"]],
      notExists [unknown "d" "Delete" [path [r "item" "Item"] "a"]],
      exists' [unknown "c" "Comment" [path [r "item" "Item"] "a"]]]]
    (fact "a")

/-- A group's items not deleted unless restored, and not purged: a negative
condition holding two negative conditions. -/
def ctxNestedNegatives : Specification :=
  spec [("g", "Group")]
    [unknown "a" "Item" [path [r "group" "Group"] "g",
      notExists [unknown "d" "Delete" [path [r "item" "Item"] "a",
        notExists [unknown "rs" "Restore" [path [r "delete" "Delete"] "d"]],
        notExists [unknown "pg" "Purge" [path [r "delete" "Delete"] "d"]]]]]]
    (fact "a")

/-- The alias counterexample: two negative conditions of one type, the second
holding a roleless join, an alias of its first match. -/
def ctxAliasInCondition : Specification :=
  spec [("g", "G")]
    [unknown "a" "A" [path [r "g" "G"] "g",
      notExists [unknown "x" "X" [path [r "a" "A"] "a"]],
      notExists [unknown "x2" "X" [path [r "a" "A"] "a"], unknown "y" "X" [path [] "x2"]]]]
    (fact "a")

/-- A group's items neither closed, locked nor archived: three negative
conditions on one match. -/
def ctxThreeNegatives : Specification :=
  spec [("g", "Group")]
    [unknown "a" "Item" [path [r "group" "Group"] "g",
      notExists [unknown "d" "Close" [path [r "item" "Item"] "a"]],
      notExists [unknown "x" "Lock" [path [r "item" "Item"] "a"]],
      notExists [unknown "v" "Archive" [path [r "item" "Item"] "a"]]]]
    (fact "a")

/-- Two negative conditions on one match whose unknowns share the name `x`. -/
def ctxNegativesReuseLabel : Specification :=
  spec [("g", "Group")]
    [unknown "a" "Item" [path [r "group" "Group"] "g",
      notExists [unknown "x" "Close" [path [r "item" "Item"] "a"]],
      notExists [unknown "x" "Lock" [path [r "item" "Item"] "a"]]]]
    (fact "a")

/-- A group's items not deleted unless restored, and not locked: a negative
condition beside one that holds a negative condition. -/
def ctxBesideNested : Specification :=
  spec [("g", "Group")]
    [unknown "a" "Item" [path [r "group" "Group"] "g",
      notExists [unknown "d" "Delete" [path [r "item" "Item"] "a",
        notExists [unknown "rs" "Restore" [path [r "delete" "Delete"] "d"]]]],
      notExists [unknown "x" "Lock" [path [r "item" "Item"] "a"]]]]
    (fact "a")

/-- A group's items, each with its entries neither closed nor locked: two
negative conditions in a child specification. -/
def ctxChildNegatives : Specification :=
  spec [("g", "Group")]
    [unknown "a" "Item" [path [r "group" "Group"] "g"]]
    (.composite [.fact "a" "a", .specification "entries"
      [unknown "b" "Entry" [path [r "item" "Item"] "a",
        notExists [unknown "d" "Close" [path [r "entry" "Entry"] "b"]],
        notExists [unknown "x" "Lock" [path [r "entry" "Entry"] "b"]]]] (fact "b")])

/-- jinaga.js `restoringFeedSiblingConditionsSpec.ts` (J247): a tenant's
events, each with a deletion that has a restore, and a name: the name joins
the event, an earlier match, not the restore before it. A fork (T6). -/
def forkTree : Specification :=
  spec [("t", "Tenant")]
    [unknown "e" "Event" [path [r "tenant" "Tenant"] "t"],
     unknown "d" "Delete" [path [r "event" "Event"] "e"],
     unknown "x" "Restore" [path [r "delete" "Delete"] "d"],
     unknown "n" "Name" [path [r "event" "Event"] "e"]]
    (fact "n")

/-- A project's tasks and their assignments to a user, a given: a later match
joins the match before it and the context. -/
def forkLaterContext : Specification :=
  spec [("p", "Project"), ("u", "User")]
    [unknown "t" "Task" [path [r "project" "Project"] "p"],
     unknown "a" "Assignment" [path [r "task" "Task"] "t", path [r "user" "User"] "u"]]
    (fact "a")

/-- jinaga.js `joinedNotExistsRevisionSpec.ts` (J307): an item's values with
no later value and not synced, the synced condition naming the item, an
earlier match of the value's level, besides the value. -/
def forkConditionNamesEarlier : Specification :=
  spec [("r", "Root")]
    [unknown "i" "Item" [path [r "root" "Root"] "r"],
     unknown "v" "Value" [path [r "item" "Item"] "i",
       notExists [unknown "n" "Value" [path [r "prior" "Value"] "v"]],
       notExists [unknown "y" "Synced" [path [r "item" "Item"] "i", path [r "value" "Value"] "v"]]]]
    (fact "v")

/-- A group's items, a tag and a comment on each, and a link between the two:
the link joins two earlier matches, a diamond. -/
def forkDiamond : Specification :=
  spec [("g", "Group")]
    [unknown "a" "Item" [path [r "group" "Group"] "g"],
     unknown "b" "Tag" [path [r "item" "Item"] "a"],
     unknown "c" "Comment" [path [r "item" "Item"] "a"],
     unknown "d" "Link" [path [r "tag" "Tag"] "b", path [r "comment" "Comment"] "c"]]
    (fact "d")

/-- The fork the probe called H3: a later match joins a given, an earlier
unknown that is not a match of its level, and no match: the feed holding both
is a product. -/
def forkJoinsGiven : Specification :=
  spec [("g", "R")]
    [unknown "a" "A" [path [r "r" "R"] "g"],
     unknown "b" "B" [path [] "g" [r "b" "B"]]]
    (.composite [.fact "a" "a", .fact "b" "b"])

/-- The excess pair (the probe's H1 and H2): a fork from `a` to `b` and `c`,
`c` carrying a negative condition. Written with `b` first, the excluding feed
of `c`'s condition, cut at the feed so far, holds `b`, which the condition
does not name; written with `c` first, it does not. -/
def forkExcess (bFirst : Bool) : Specification :=
  let b := unknown "b" "B" [path [r "a" "A"] "a"]
  let c := unknown "c" "C" [path [r "a" "A"] "a", notExists [unknown "d" "D" [path [r "c" "C"] "c"]]]
  spec [("g", "R")]
    ([unknown "a" "A" [path [r "r" "R"] "g"]] ++ if bFirst then [b, c] else [c, b])
    (.composite [.fact "b" "b", .fact "c" "c"])

/-- A fork inside a negative condition: an item not deleted with both a
restore and a purge of the deletion. -/
def forkInCondition : Specification :=
  spec [("g", "Group")]
    [unknown "a" "Item" [path [r "group" "Group"] "g",
      notExists [unknown "d" "Delete" [path [r "item" "Item"] "a"],
        unknown "x" "Restore" [path [r "delete" "Delete"] "d"],
        unknown "y" "Purge" [path [r "delete" "Delete"] "d"]]]]
    (fact "a")

/-- A child specification of each item: its tags, each tag's notes, and the
comments on each tag (`onTag`), a fork from the tag; or the comments on the
item (`!onTag`), a later match that joins only an enclosing unknown. -/
def forkInChild (onTag : Bool) : Specification :=
  spec [("g", "Group")]
    [unknown "a" "Item" [path [r "group" "Group"] "g"]]
    (.composite [.fact "a" "a", .specification "rest"
      [unknown "b" "Tag" [path [r "item" "Item"] "a"],
       unknown "n" "Note" [path [r "tag" "Tag"] "b"],
       unknown "c" "Comment" [if onTag then path [r "tag" "Tag"] "b" else path [r "item" "Item"] "a"]] (fact "c")])

/-- A negative condition whose later match joins a match of its context
and no earlier match of its own level (the reviewer's counterexample to T6 as
first stated): an item with no deletion together with a purge of the item
(`onHost`, the purge joins the host), or of the tag the item joins (`!onHost`,
an earlier match of the host's level). -/
def forkConditionLaterJoinsContext (onHost : Bool) : Specification :=
  let purge := unknown "x" "Purge" (if onHost then [path [r "item" "Item"] "a"] else [path [r "tag" "Tag"] "b"])
  let neg := notExists [unknown "d" "Delete" [path [r "item" "Item"] "a"], purge]
  if onHost then
    spec [("g", "Group")] [unknown "a" "Item" [path [r "group" "Group"] "g", neg]] (fact "a")
  else
    spec [("g", "Group")]
      [unknown "b" "Tag" [path [r "group" "Group"] "g"], unknown "a" "Item" [path [r "tag" "Tag"] "b", neg]]
      (fact "a")

def contextChainCases : List ContextChainCase := [
  { name := "walk", description := "A chain: sorted already.",
    source := "jinaga-spec#165", spec := .ofSpecification chainWalk, errors := [] },
  { name := "two-givens",
    description := "The first match joins both givens, the second written first: cut as written, the feeds differ from the canonical ones in their text, not their keys; sorted, they are the same.",
    source := "jinaga-spec#165", spec := plain ctxTwoGivens, errors := [], written := false },
  { name := "unread", description := "A negative condition's match joins the match it is written on and a given; the canonical order joins the given first.",
    source := "jinaga-spec#165", spec := plain (ctxUnread false), errors := [], written := false },
  { name := "path-after-existential",
    description := "The same, the path condition written after the negative condition, and the given joined first in it: sorted already.",
    source := "jinaga-spec#165", spec := plain (ctxUnread true), errors := [] },
  { name := "child-joins-context",
    description := "A child's match joins the last enclosing unknown, an earlier one, and a given.",
    source := "jinaga-spec#165", spec := plain ctxChild, errors := [], written := false },
  { name := "later-match-joins-the-context",
    description := "Clause 1: a later match joins a given besides the match before it; the canonical order starts elsewhere, and the feeds, sorted, still differ.",
    source := "jinaga.js connectedDescendantsSpec.ts, \"J! ordered to reach c through x\"; jinaga.net FeedBuilderTest.cs:336",
    spec := plain ctxLaterJoin, errors := [⟨.joinsBefore, "c", ["x", "p1"]⟩], written := false, sorted := false },
  { name := "documents-of-one-author",
    description := "Clause 1: the second document joins the group, a given, and the first document; sorted, the feeds differ from the canonical ones.",
    source := "jinaga/jinaga-spec#156", spec := plain (sharedAuthor false),
    errors := [⟨.joinsBefore, "d2", ["g", "d1"]⟩], written := false, sorted := false },
  { name := "key-gate",
    description := "Clauses 1 and 2: a negative condition's match joins an earlier match of the enclosing level besides its host (the key gate, a later stage). Here, sorted, the feeds are the canonical ones; the rule refuses it as out of scope.",
    source := "jinaga-spec#165", spec := plain ctxKeyGate,
    errors := [⟨.namesOnlyHost, "rc", ["l"]⟩, ⟨.joinsBefore, "up", ["rc", "l"]⟩], written := false },
  { name := "repeated-path",
    description := "Clause 1: a path condition written twice on one match; the canonical order keeps it once.",
    source := "jinaga-spec#165",
    spec := plain (spec [("g", "Group")]
      [unknown "a" "Item" [path [r "group" "Group"] "g", path [r "group" "Group"] "g",
        notExists [unknown "d" "Close" [path [r "item" "Item"] "a"]]]] (fact "a")),
    errors := [⟨.joinsBefore, "a", ["g", "g"]⟩], written := false, sorted := false, forked := false },
  { name := "two-negatives", description := "Clause 3: two negative conditions on one match.",
    source := "jinaga-spec#165",
    spec := plain (spec [("g", "Group")]
      [unknown "a" "Item" [path [r "group" "Group"] "g",
        notExists [unknown "d" "Close" [path [r "item" "Item"] "a"]],
        notExists [unknown "x" "Lock" [path [r "item" "Item"] "a"]]]] (fact "a")),
    errors := [⟨.onePerPolarity, "a", []⟩] },
  { name := "unread-and-reacted",
    description := "A positive and a negative condition on one match (T2's clause 3'), the positive written first, the negative's match joining a given: sorted, the negative comes first.",
    source := "jinaga-spec#165", spec := plain ctxPolar, errors := [] },
  { name := "polar-reused-label",
    description := "The same, both existential conditions' unknowns named x: a context chain, not apart. Cut as written, sorted or not, its feeds are not the canonical ones; renamed apart, they are (`contextChain_tier_renamed`).",
    source := "jinaga-spec#165", spec := plain (ctxPolarBy "x" "x"), errors := [], written := false, sorted := false },
  { name := "two-positives-and-negative",
    description := "T5: two positive conditions and a negative one on one match, the negative written between them.",
    source := "jinaga-spec#165", spec := plain ctxTwoPositivesNegative, errors := [⟨.onePerPolarity, "a", []⟩], written := false, sorted := false },
  { name := "nested-negatives",
    description := "T5: a negative condition holding two negative conditions, the restore and the purge of the delete.",
    source := "jinaga-spec#165", spec := plain ctxNestedNegatives, errors := [⟨.onePerPolarity, "d", []⟩], written := false, sorted := false },
  { name := "alias-in-condition",
    description := "T5: two negative conditions of one type, the second holding a roleless join, an alias of its first match. Cut as written, it has other feeds than the canonical ones, in either order; its two writings ask for the same keys.",
    source := "jinaga-spec#165", spec := plain ctxAliasInCondition, errors := [⟨.onePerPolarity, "a", []⟩], written := false, sorted := false },
  { name := "three-negatives",
    description := "T5: three negative conditions on one match. Each excluding feed is cut at the feed so far, so the reversed writing asks for other feeds.",
    source := "jinaga-spec#165", spec := plain ctxThreeNegatives, errors := [⟨.onePerPolarity, "a", []⟩], written := false, sorted := false },
  { name := "negatives-reuse-label",
    description := "T5: two negative conditions on one match, their unknowns both named x (after jinaga.js specificationValidationSpec.ts, \"lets sibling existential conditions reuse a name\", with two types): not apart; renamed apart, it is `two-negatives`.",
    source := "jinaga.js specificationValidationSpec.ts; jinaga-spec#165", spec := plain ctxNegativesReuseLabel, errors := [⟨.onePerPolarity, "a", []⟩], written := false, sorted := false },
  { name := "negative-beside-nested-negative",
    description := "T5: a negative condition beside one that holds a negative condition; the two writings ask for a different number of feeds.",
    source := "jinaga-spec#165", spec := plain ctxBesideNested, errors := [⟨.onePerPolarity, "a", []⟩] },
  { name := "child-negatives",
    description := "T5: two negative conditions on a child specification's match; the order dependence reaches child specifications.",
    source := "jinaga-spec#165", spec := plain ctxChildNegatives, errors := [⟨.onePerPolarity, "b", []⟩] },
  { name := "condition-joins-context",
    description := "Clause 1: a negative condition's match joins the context, a given, and not the match it is written on. Its excluding feed is a product.",
    source := "jinaga-spec#165", spec := plain ctxConditionJoinsContext, errors := [⟨.joinsBefore, "d", ["g"]⟩], forked := false },
  { name := "later-match-joins-only-the-context",
    description := "Clause 1: a later match joins the context, a given, and not the match before it. Its feed is a product.",
    source := "jinaga-spec#165", spec := plain ctxLaterJoinsContextOnly, errors := [⟨.joinsBefore, "b", ["g"]⟩], written := false, sorted := false, forked := false },
  { name := "condition-level-product",
    description := "Clause 1, inside a condition: the condition's second match joins a given and not the first. Its excluding feed is a product.",
    source := "jinaga-spec#165", spec := plain ctxInnerProduct, errors := [⟨.joinsBefore, "e", ["g"]⟩], forked := false },
  { name := "fork-tree",
    description := "T6: the name joins the event, an earlier match, not the restore before it (a tree).",
    source := "jinaga.js restoringFeedSiblingConditionsSpec.ts (J247)", spec := plain forkTree,
    errors := [⟨.joinsBefore, "n", ["e"]⟩], written := false, sorted := false },
  { name := "fork-later-joins-context",
    description := "T6: a later match joins the match before it and a given (`a->user = u`).",
    source := "jinaga-spec#165", spec := plain forkLaterContext,
    errors := [⟨.joinsBefore, "a", ["t", "u"]⟩], written := false, sorted := false },
  { name := "fork-condition-names-earlier",
    description := "T6: a negative condition's match joins its host and an earlier match of the host's level, beside another negative condition.",
    source := "jinaga.js joinedNotExistsRevisionSpec.ts (J307)", spec := plain forkConditionNamesEarlier,
    errors := [⟨.onePerPolarity, "v", []⟩, ⟨.namesOnlyHost, "v", ["i"]⟩, ⟨.joinsBefore, "y", ["i", "v"]⟩],
    written := false, sorted := false },
  { name := "fork-diamond",
    description := "T6: the link joins two earlier matches, a tag and a comment of one item (a diamond).",
    source := "jinaga-spec#165", spec := plain forkDiamond,
    errors := [⟨.joinsBefore, "c", ["a"]⟩, ⟨.joinsBefore, "d", ["b", "c"]⟩], written := false, sorted := false },
  { name := "fork-joins-given",
    description := "T6 refuses: a later match joins a given and no match of its level. Its feed and its level are products.",
    source := "jinaga-spec#165 (the T6 probe's H3)", spec := plain forkJoinsGiven,
    errors := [⟨.joinsBefore, "b", ["g"]⟩], written := false, sorted := false, forked := false },
  { name := "fork-excess-written-before",
    description := "T6: a fork from a to b and c, c carrying a negative condition, b written first. The excluding feed, cut at the feed so far, holds b, which the condition does not name: one more unknown than the cut at what it depends on.",
    source := "jinaga-spec#165 (the T6 probe's H1)", spec := plain (forkExcess true),
    errors := [⟨.joinsBefore, "c", ["a"]⟩], written := false, sorted := false },
  { name := "fork-excess-written-after",
    description := "T6: the same read, c written first: the excluding feed holds a, c and d only, as the cut at what the condition depends on.",
    source := "jinaga-spec#165 (the T6 probe's H2)", spec := plain (forkExcess false),
    errors := [⟨.joinsBefore, "b", ["a"]⟩] },
  { name := "fork-in-condition",
    description := "T6: a negative condition's level forks: the restore and the purge both join the deletion.",
    source := "jinaga-spec#165", spec := plain forkInCondition,
    errors := [⟨.joinsBefore, "y", ["d"]⟩], written := false, sorted := false },
  { name := "fork-in-child",
    description := "T6: a child specification's level forks: the notes and the comments both join the tag.",
    source := "jinaga-spec#165", spec := plain (forkInChild true),
    errors := [⟨.joinsBefore, "c", ["b"]⟩], written := false, sorted := false },
  { name := "child-later-joins-enclosing",
    description := "T6: a child's later match joins an enclosing unknown, a match of its context, and no match of its level.",
    source := "jinaga-spec#165", spec := plain (forkInChild false),
    errors := [⟨.joinsBefore, "c", ["a"]⟩], written := false, sorted := false },
  { name := "condition-later-joins-host",
    description := "T6: a negative condition's later match joins the condition's host, a match of its context, and no match of its own level.",
    source := "jinaga-spec#165 (T6 review)", spec := plain (forkConditionLaterJoinsContext true),
    errors := [⟨.joinsBefore, "x", ["a"]⟩] },
  { name := "condition-later-joins-earlier",
    description := "T6: a negative condition's later match joins an earlier match of its host's level, and no match of its own level.",
    source := "jinaga-spec#165 (T6 review)", spec := plain (forkConditionLaterJoinsContext false),
    errors := [⟨.namesOnlyHost, "a", ["b"]⟩, ⟨.joinsBefore, "x", ["b"]⟩] }]

-- Every case's refusals are the ones it states.
#guard contextChainCases.all fun c => c.spec.contextChainErrors == c.errors
-- And the sixth tier accepts exactly the cases marked forked.
#guard contextChainCases.all fun c => c.spec.forkErrors.isEmpty == c.forked

end JinagaSpec
