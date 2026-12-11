import JinagaSpec.ContentCases
import JinagaSpec.Wake

/-!
# Named cases for the feed endpoint's streams (jinaga-spec#102)

Each is a history of saves and subscriptions on the content cases' model and
store (`ContentCases.lean`), under their rules: a reader subscribes to the
feed of a group's documents, and saves follow. `lake exe vectors` writes one
vector per case (`vectors/feed-stream/`): the answer each request sends, a
subscription's at once and a save's to each stream it wakes
(`Streams.step`, `Wake.lean`). Each case names the mutants of the streams
(`streamMutants`, `ContentMutants.lean`) it must catch, and the generator
refuses a case that does not catch them, or a set of cases that leaves a
mutant uncaught.

The issue's two cases: a subscription refused, then the reader's membership
saved, which wakes the stream and serves the page; and the same with the
membership removed, then restored. A document saved while the reader is
refused wakes the stream, which answers 403 again. A batch no inverse of the
feed or of a corresponding rule's user query reaches wakes nothing, nor does
another reader's membership; a feed whose givens arrive in a batch wakes; and
a feed that is not bound (not well formed, or with the wrong number of
givens) is answered 400 and never wakes. A rule wakes a stream
through the feeds of an order other than the one it is written in
(jinaga-spec#104). An anonymous subscriber is refused with 401 where only
rules with user queries share the feed, and woken only by the feed's own
tuples; under a rule with no user query it is served; a feed no rule has
is refused 403 to it, as to a user (jinaga-spec#118).
-/
namespace JinagaSpec

open Build

inductive StreamStep where
  | save (B : List Fact)
  | subscribe (user : Option User) (givens : List FactId)

structure StreamCase where
  name : String
  description : String
  source : String := "jinaga-spec#102"
  rules : List Rule := defaultRules
  /-- The feed every subscription is to. -/
  feed : Specification
  steps : List StreamStep
  /-- Labels of the streams' mutants (`streamMutants`) this case must catch. -/
  catches : List String

/-- The streams read only the rules. -/
def StreamCase.policy (c : StreamCase) : Policy where
  hash := id
  contentHash _ := none
  fits _ _ := false
  mayCreate _ _ _ := false
  rules := c.rules

def StreamCase.requests (c : StreamCase) : List StreamRequest :=
  c.steps.map fun
    | .save B => .event (.save B)
    | .subscribe u gs => .subscribe u { spec := c.feed, givens := gs }

namespace StreamCases

open ContentCases

/-- The one feed of `documentsInGroup`: a group's documents. -/
def groupDocuments : Specification := documentsInGroup.feeds.headD documentsInGroup

def save (f : Fact) : StreamStep := .save [f]

/-- `(g: Group) { d: Document [ d->group: Group = g ] d: Document [ d->group: Group = g ] } => d`:
a feed that declares `d` twice, so it is not well formed. -/
def documentsDeclaredTwice : Specification :=
  let d := unknown "d" "Document" [path [role "group" "Group"] "g"]
  spec [("g", "Group")] [d, d] (fact "d")

/-- The feed of `commentsAndTags` written comments first that stops at the
hidden comments: a group's documents' hidden comments, with no tag. Only the
comments-first writing has it (jinaga-spec#104). -/
def hiddenComments : Specification :=
  ((commentsAndTags false).feeds.find? fun f =>
    f.matchList.any (·.unknown.name == "h") && !f.matchList.any (·.unknown.name == "t")).getD (commentsAndTags false)

/-- The comment on the plan, hidden. -/
def planCommentHidden : Fact := { id := 60, type := "Hidden", predecessors := [("comment", 21)] }

def make (name description : String) (steps : List StreamStep) (catches : List String := [])
    (feed : Specification := groupDocuments) : StreamCase :=
  { name, description, feed, steps := .save initialFacts :: save plan :: steps, catches }

end StreamCases

open ContentCases StreamCases in
def streamCases : List StreamCase := [
  make "membership-arrives"
    "Eve subscribes to group A's documents. No rule names her, so the subscription is answered 403 and stays open. Her membership of group A is saved: the documents do not change, but the rule's user query now names her, so the batch wakes the stream and it serves the plan. A stream that wakes only on the feed's own inverses never asks again."
    [.subscribe eve [1], save eveInA]
    ["stream_current: wake only on the feed's own inverses",
     "feed_forbidden: refuse a user 401"],
  make "membership-removed"
    "Eve, a member of group A, subscribes and is served the plan. Her membership is removed: the user query loses her, a candidate of its negative existential condition, so the batch wakes the stream, which answers 403. The removal is undone, and the stream wakes and serves the plan again. A stream that wakes only on the results a user query gains misses the removal; one that serves a woken page without the distribution check serves the plan after it."
    [save eveInA, .subscribe eve [1], save eveRemoved, save eveRestored]
    ["stream_current: wake on a user query's gained results only",
     "stream_served: serve a woken page without the distribution check"],
  make "document-while-refused"
    "Eve subscribes to group A's documents and is refused. A document is saved in group A: the feed's own inverse wakes the stream, and the page is checked again, so she is refused again. A stream that serves a woken page without the distribution check gives her both documents."
    [.subscribe eve [1], save notes]
    ["stream_served: serve a woken page without the distribution check"],
  make "unrelated-save"
    "Alice subscribes to group A's documents and is served the plan. A document in group B and a tombstone of the plan are saved: no inverse of the feed, and no inverse of the user query of a rule whose feeds correspond to it, reaches either, so neither wakes the stream."
    [.subscribe alice [1], save spoof, save planTombstone]
    ["precision: wake on every batch"],
  make "another-member-joins"
    "Alice subscribes to group A's documents. Eve's membership of group A is saved: a candidate of the rule's user query, but its row names Eve, not Alice, so whether the rule names Alice cannot change, and her stream is not woken. Eve's own stream is."
    [.subscribe alice [1], .subscribe eve [1], save eveInA]
    ["precision: wake on a user query's candidates for any reader"],
  make "group-arrives"
    "Alice subscribes to the documents of group C before the store holds it, and is refused. Group C, its minutes and her membership arrive in one batch: a given of the feed arrives, and so does her membership, so the stream wakes and serves the minutes."
    [.subscribe alice [3], .save [groupC, minutes, aliceInC]],
  make "feed-not-well-formed"
    "Alice subscribes to a feed that declares `d` twice. It is not well formed, so it is not bound, and the feed endpoint answers 400 on every store, as `/read` answers a proof (RR-1). A document saved in group A cannot change that answer, so it wakes nothing. A stream that wakes on a feed that is not bound sends the 400 again."
    [.subscribe alice [1], save notes]
    ["precision: wake a stream of a feed that is not bound"]
    (feed := documentsDeclaredTwice),
  make "feed-wrong-givens"
    "Alice, a member of group A, subscribes to group A's documents with two givens for the feed's one. The feed is not bound, so the answer is 400, though its specification is a rule's feed and the rule names her: an endpoint that answers it as a bound feed serves her the plan. A document saved in group A wakes nothing."
    [.subscribe alice [1, 2], save notes]
    ["RR-1: answer a feed that is not bound as one that is",
     "precision: wake a stream of a feed that is not bound"],
  { make "membership-arrives-other-writing"
    "One rule shares, with a group's members, a group's documents' comments not hidden beside their tags not removed, written tags first. Cut as written, the two orders' feeds differ: comments first, the feed that stops at the hidden comments holds no tag, and only that order has it. A rule's feeds are cut at what each condition depends on from its feed form (`Rule.feeds`, jinaga-spec#165 T15), whichever order it is written in, one of each class established (`Rule.established`, jinaga-spec#134). The plan's comment is saved and hidden, and Eve subscribes to group A's hidden comments, the comments-first feed: no rule names her, so she is refused. Her membership of group A is saved: the rule's user query, under the assignment the comments-first feed fixes, now names her, so the batch wakes the stream and it serves the hidden comment. A stream that wakes on the user queries of the rule's feeds in the order it is written finds none, and never asks again; a port that builds the rule's feeds in that order refuses her throughout."
    [.save [planComment, planCommentHidden], .subscribe eve [1], save eveInA]
    ["stream_current: wake on the user queries of a rule's feeds in the order it is written"]
    (feed := hiddenComments)
    with rules := [{ share := commentsAndTags true, user := some groupMembers }]
         source := "jinaga-spec#102, jinaga-spec#104" },
  { make "anonymous-subscriber"
    "An anonymous reader (no user, jinaga-spec#118) subscribes to group A's documents, which the rules share only with its members: refused with 401 and the challenge `WWW-Authenticate: Bearer`, and the stream stays open. Eve's membership of group A is a candidate of the rules' user query, but no user query names an anonymous reader, so it wakes nothing. A document saved in group A wakes the stream through the feed's own inverse, and it is refused again. A stream that lets a user query name an anonymous reader serves it the plan; one that wakes on a user query's candidates for any reader wakes it on the membership."
    [.subscribe none [1], save eveInA, save notes]
    ["stream_served: a rule with a user query names an anonymous reader",
     "precision: wake on a user query's candidates for any reader",
     "feed_unauthenticated: refuse an anonymous subscriber 403"]
    with source := "jinaga-spec#118" },
  { make "anonymous-public-subscriber"
    "A rule with no user query shares a group's documents with everyone. An anonymous reader and Eve, a user who is a member of no group, subscribe to group A's documents, and both are served the plan. A document saved in group A wakes both streams, and both are served it (jinaga-spec#118)."
    [.subscribe none [1], .subscribe eve [1], save notes]
    with source := "jinaga-spec#118", rules := [{ share := documentsInGroup, user := none }] },
  { make "anonymous-feed-no-rule-has"
    "No rule shares anything. An anonymous reader and Eve subscribe to group A's documents: no rule has a feed one with it (`Rule.shares`), which reads no store and no token, so both are refused 403, the anonymous reader with no challenge, since a token would not lift it. A document saved in group A wakes both streams through the feed's own inverse, and both are refused 403 again (jinaga-spec#118)."
    [.subscribe none [1], .subscribe eve [1], save notes]
    ["feed_forbidden: refuse an anonymous subscriber 401 a feed no rule has"]
    with source := "jinaga-spec#118", rules := [] }
]

end JinagaSpec
