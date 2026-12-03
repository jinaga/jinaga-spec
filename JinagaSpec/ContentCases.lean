import JinagaSpec.Build
import JinagaSpec.Content

/-!
# Named cases for the content store

Each is a history of saves, uploads and reads on one model, documents in
groups: `(g: Group) { d: Document [ d->group: Group = g ] } => d`, the same
documents as a child specification of their group, and proofs that project
a fact no feed delivers as its leaf (jinaga-spec#82). `lake exe
vectors` writes one content vector per case (`vectors/content/`): every
upload's and read's response from `Replicator.write` and `Replicator.read`, and
the objects stored at the end. The cached replicator (`ContentCache.lean`)
must give the same responses (`cached_read`), so every vector checks a cache
too. Each case names the mutants of `ContentMutants.lean` it must catch, the
handlers' and the cache's, and the generator refuses a case that does not
catch them, or a set of cases that leaves a mutant uncaught.

A save is a batch of facts, stored only if it is fresh (`isFresh`) and names
no predecessor outside the store and the batch (`isClosed`).

The policy is data, so that a port's harness can supply it in place of its
model, rules and hash function:

* the hash of bytes is `"#"` followed by the bytes;
* a content fact's content hash and maximum size are listed in `content`; a
  fact not listed is not content-bearing;
* the authorization rules let a user create exactly the facts `writers` pairs
  them with;
* the distribution rules are `rules`: a feed of the proof (`Proof.feeds`) is
  covered by each rule whose givens have the same types as the feed's, in
  order, run with the facts the proof binds to the feed's givens
  (`Policy.covers`). A user may read when every feed has a rule that names
  them (`Policy.distributes`). A Group feed's rule is membership in the
  group, a Document feed's membership in the document's group, which a
  `Removal` revokes and a `Restore` of that removal gives back
  (`groupMembers`, `documentGroupMembers`), and a Member feed's the
  membership's own user (`memberUser`). A feed no rule matches is never
  covered.

Every case starts from the same store: the users' facts, both groups, Alice a
member of group A and Mallory of group B. Eve is a member of neither.

A `hold` is a read that, while Reactive, waits up to its ticks for the facts
that would admit it, and a `tick` is time passing (`ContentHold.lean`).
-/
namespace JinagaSpec

open Build

inductive ContentStep where
  | event (e : Event)
  | read (user : Option User) (key : FactId) (givens : List FactId)
  | hold (user : Option User) (key : FactId) (givens : List FactId) (ticks : Nat)
  | tick

def documentsInGroup : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"]] (fact "d")

/-- The same documents, as a child specification of their group:
`(g: Group) { } => { documents = { d: Document [ d->group: Group = g ] } => d }`. -/
def groupWithDocuments : Specification :=
  spec [("g", "Group")] []
    (.composite [.specification "documents" [unknown "d" "Document" [path [role "group" "Group"] "g"]] (fact "d")])

/-- `(g: Group) { d: Document [ d->group: Group = g ] } => { group = g, document = d }`:
a given and an unknown, both projected. -/
def groupAndDocument : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"]]
    (.composite [.fact "group" "g", .fact "document" "d"])

/-- The documents not deleted: `(g: Group) { d: Document [ d->group: Group = g,
!E { x: Deleted [ x->document: Document = d ] } ] } => d`. -/
def liveDocumentsInGroup : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g",
    notExists [unknown "x" "Deleted" [path [role "document" "Document"] "d"]]]] (fact "d")

/-- `(g: Group) { } => g`. -/
def theGroup : Specification := spec [("g", "Group")] [] (fact "g")

/-- `(d: Document) { } => d`: the content fact as its own given. -/
def theDocument : Specification := spec [("d", "Document")] [] (fact "d")

/-- A child specification that declares its parent's unknown again:
`(g: Group) { d: Document [ d->group: Group = g ] } => { again = { d: Document [ d->group: Group = g ] } => d }`.
The top level is well formed; the child, as a descendant, is not. -/
def redeclaringChild : Specification :=
  let documents := [unknown "d" "Document" [path [role "group" "Group"] "g"]]
  spec [("g", "Group")] documents (.composite [.specification "again" documents (fact "d")])

/-- A specification that declares the label the replicator pins the content
fact to: `(g: Group) { __f: Document [ __f->group: Group = g ] } => __f`. -/
def declaresPinLabel : Specification :=
  spec [("g", "Group")] [unknown pinLabel "Document" [path [role "group" "Group"] "g"]] (fact pinLabel)

/-- A proof whose second match joins nothing:
`(g: Group) { d: Document [ d->group: Group = g ] x: Group } => d`. It is well
formed and, on a store with any group, yields every document of `g`, but its
results are a product of two components, which no endpoint accepts. -/
def disconnectedDocuments : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"], unknown "x" "Group" []]
    (fact "d")

/-- The current members of a group, the distribution rule for its documents:
`(g: Group) { m: Member [ m->group: Group = g->groupOf, !E { r: Removal [ r->member: Member = m,
!E { s: Restore [ s->removal: Removal = r ] } ] } ] u: Jinaga.User [ u = m->user: Jinaga.User ] } => u`.
The group is a fact of type `group`, reached from the given by `groupOf`. A
`Removal` of the membership revokes it, and a `Restore` of the removal gives it
back. -/
def membersOf (given : Name × Name) (group : Name) (groupOf : List Role) : Specification :=
  spec [given] [
    unknown "m" "Member" [path [role "group" group] given.1 groupOf,
      notExists [unknown "r" "Removal" [path [role "member" "Member"] "m",
        notExists [unknown "s" "Restore" [path [role "removal" "Removal"] "r"]]]]],
    unknown "u" "Jinaga.User" [path [] "m" [role "user" "Jinaga.User"]]] (fact "u")

/-- The current members of the given group. -/
def groupMembers : Specification := membersOf ("g", "Group") "Group" []

/-- The current members of the given document's group. -/
def documentGroupMembers : Specification := membersOf ("d", "Document") "Group" [role "group" "Group"]

/-- A membership's own user: `(m: Member) { u: Jinaga.User [ u = m->user: Jinaga.User ] } => u`. -/
def memberUser : Specification :=
  spec [("m", "Member")] [unknown "u" "Jinaga.User" [path [] "m" [role "user" "Jinaga.User"]]] (fact "u")

/-- The rules every case uses, chosen per feed by its givens' types. -/
def defaultRules : List Specification := [groupMembers, documentGroupMembers, memberUser]

/-- `(d: Document) { x: Document [ x = d ] } => x`: the document, reached by
identity. No feed: the match walks no successor. -/
def aliasDocument : Specification :=
  spec [("d", "Document")] [unknown "x" "Document" [path [] "d"]] (fact "x")

/-- `(d: Document) { g: Group [ g = d->group: Group ] } => g`: the document's
group, reached by a predecessor walk. No feed. -/
def documentGroup : Specification :=
  spec [("d", "Document")] [unknown "g" "Group" [path [] "d" [role "group" "Group"]]] (fact "g")

/-- `(d: Document) { x: Document [ x = d ] m: Member [ m->group: Group = x->group: Group ] }
=> { doc = x mem = m }`: one feed, whose leaf is `m`; the document is
projected, but only reached by identity. -/
def aliasAndMembers : Specification :=
  spec [("d", "Document")] [unknown "x" "Document" [path [] "d"],
    unknown "m" "Member" [path [role "group" "Group"] "x" [role "group" "Group"]]]
    (.composite [.fact "doc" "x", .fact "mem" "m"])

/-- `(g: Group) { d: Document [ d->group: Group = g ] c: Comment [ c->doc: Document = d ] }
=> { doc = d comment = c }`: one feed, whose leaf is `c`; `d` is an earlier
unknown of it. -/
def documentsAndComments : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
    unknown "c" "Comment" [path [role "doc" "Document"] "d"]]
    (.composite [.fact "doc" "d", .fact "comment" "c"])

/-- `(x: Group) { d: Document [ d->group: Group = x->group: Group ] } => d`:
the documents beside the given's group. Its walk from `x` reads `x`'s
predecessors, not its type, so with `x` bound to a document it finds that
document's group's documents, though the store does not hold `x` as a
Group. -/
def documentsBesideGroup : Specification :=
  spec [("x", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "x" [role "group" "Group"]]] (fact "d")

/-- `(m: Member) { d: Document [ d->group: Group = m->group: Group ] } => d`:
the documents of a membership's group, whose feed's given is the membership. -/
def documentsOfMember : Specification :=
  spec [("m", "Member")] [unknown "d" "Document" [path [role "group" "Group"] "m" [role "group" "Group"]]] (fact "d")

/-- `(g: Group, d: Document) { x: Document [ x->group: Group = g ] } =>
{ doc = x comments = { c: Comment [ c->doc: Document = x c->doc: Document = d ] } => c }`:
two feeds, `x` from the group, and `x, c` from the group and the document,
which no rule matches. -/
def commentsOnBoth : Specification :=
  spec [("g", "Group"), ("d", "Document")] [unknown "x" "Document" [path [role "group" "Group"] "g"]]
    (.composite [.fact "doc" "x", .specification "comments"
      [unknown "c" "Comment" [path [role "doc" "Document"] "x", path [role "doc" "Document"] "d"]] (fact "c")])

structure ContentCase where
  name : String
  description : String
  source : String
  /-- Content key, content hash, maximum size in characters. -/
  content : List (FactId × Hash × Nat)
  writers : List (User × FactId)
  /-- The distribution rules, chosen per feed by its givens' types. -/
  rules : List Specification := defaultRules
  /-- The specification every read's proof runs. -/
  spec : Specification := documentsInGroup
  steps : List ContentStep
  /-- Labels of the mutants (`ContentMutants.lean`) this case must catch. -/
  catches : List String

def ContentCase.policy (c : ContentCase) : Policy where
  hash b := "#" ++ b
  contentHash f := (c.content.find? (·.1 == f.id)).map (·.2.1)
  fits f b := (c.content.find? (·.1 == f.id)).any (b.length ≤ ·.2.2)
  mayCreate u _ f := c.writers.contains (u, f.id)
  distribution f gs := (c.rules.filter fun r => r.given.map (·.type) == f.given.map (·.type)).map
    fun r => { spec := r, givens := gs }

namespace ContentCases

def alice : User := 100
def mallory : User := 101
def eve : User := 102

def groupA : Fact := { id := 1, type := "Group", predecessors := [] }
def groupB : Fact := { id := 2, type := "Group", predecessors := [] }
/-- Alice's plan, in group A. -/
def plan : Fact := { id := 10, type := "Document", predecessors := [("group", 1)] }
/-- Mallory's document in group B, naming the same content hash as `plan`. -/
def spoof : Fact := { id := 11, type := "Document", predecessors := [("group", 2)] }
/-- A document in group A whose maximum size is four characters. -/
def notes : Fact := { id := 12, type := "Document", predecessors := [("group", 1)] }
/-- The plan, deleted. -/
def planDeleted : Fact := { id := 30, type := "Deleted", predecessors := [("document", 10)] }
/-- A fact of a type that is not content-bearing. -/
def comment : Fact := { id := 20, type := "Comment", predecessors := [("document", 10)] }

def content : List (FactId × Hash × Nat) :=
  [(10, "#plan", 100), (11, "#plan", 100), (12, "#notes!", 4), (13, "#minutes", 100)]
def writers : List (User × FactId) := [(alice, 10), (alice, 12), (alice, 13), (alice, 20), (mallory, 11)]

def save (f : Fact) : ContentStep := .event (.save [f])
def hold (u : Option User) (key : FactId) (givens : List FactId) (ticks : Nat) : ContentStep :=
  .hold u key givens ticks
def saveAll (B : List Fact) : ContentStep := .event (.save B)

def user (u : User) : Fact := { id := u, type := "Jinaga.User", predecessors := [] }
def member (id : FactId) (group : Fact) (u : User) : Fact :=
  { id, type := "Member", predecessors := [("group", group.id), ("user", u)] }
def removal (id : FactId) (m : Fact) : Fact := { id, type := "Removal", predecessors := [("member", m.id)] }
def restore (id : FactId) (r : Fact) : Fact := { id, type := "Restore", predecessors := [("removal", r.id)] }

def aliceInA : Fact := member 40 groupA alice
def malloryInB : Fact := member 41 groupB mallory
/-- Alice's membership of group A, removed. -/
def aliceRemoved : Fact := removal 42 aliceInA
/-- The removal, undone. -/
def aliceRestored : Fact := restore 43 aliceRemoved

/-- Eve's membership of group A, its removal, and the removal undone. -/
def eveInA : Fact := member 45 groupA eve
def eveRemoved : Fact := removal 46 eveInA
def eveRestored : Fact := restore 47 eveRemoved

/-- A comment on the plan. -/
def planComment : Fact := { id := 21, type := "Comment", predecessors := [("doc", 10)] }

/-- Group C, its minutes, and Alice's membership of it, which arrive together. -/
def groupC : Fact := { id := 3, type := "Group", predecessors := [] }
def minutes : Fact := { id := 13, type := "Document", predecessors := [("group", 3)] }
def aliceInC : Fact := member 44 groupC alice

/-- The store every case starts from, saved as one batch. -/
def initial : List ContentStep :=
  [saveAll [user alice, user mallory, user eve, groupA, groupB, aliceInA, malloryInB]]
def write (u : Option User) (key : FactId) (o : Bytes) : ContentStep := .event (.write u key o)

/-- Alice's plan saved and uploaded. -/
def planStored : List ContentStep := [save plan, write alice 10 "plan"]

def make (name description source : String) (steps : List ContentStep) (catches : List String := [])
    (spec : Specification := documentsInGroup) : ContentCase :=
  { name, description, source, content, writers, spec, steps := initial ++ steps, catches }

end ContentCases

open ContentCases in
def contentCases : List ContentCase := [
  make "upload-then-read"
    "Before the upload an admitted reader gets 404 not_uploaded; the upload is stored; a repeat is accepted and changes nothing; then the reader gets the bytes."
    "RW-8, RR-7, SEC-1"
    [save plan, .read alice 10 [1], write alice 10 "plan", write alice 10 "plan", .read alice 10 [1]],
  make "no-token"
    "Without a valid token both endpoints answer 401, and nothing is stored."
    "RW-1, RR-2"
    [save plan, write none 10 "plan", .read none 10 [1]],
  make "writer-not-authorized"
    "Eve may not create the plan, so her upload of the right bytes is refused and nothing is stored."
    "RW-4, SEC-3"
    [save plan, write eve 10 "plan", .read alice 10 [1]]
    ["SEC-3: authorize the fact's presence, not the writer"],
  make "bytes-do-not-match"
    "Bytes whose hash is not the content hash are refused with 422, and nothing is stored."
    "RW-5, SEC-2"
    [save plan, write alice 10 "plam", .read alice 10 [1]]
    ["SEC-2: store bytes without hashing them"],
  make "too-large"
    "Bytes that match the content hash but exceed the declared maximum are refused with 413."
    "MD-2, RW-6"
    [save notes, write alice 12 "notes!", .read alice 12 [1]],
  make "too-large-and-mismatched"
    "Bytes that exceed the declared maximum and also do not match the content hash are refused with 413, not 422: the constraints are checked first, since an oversized stream is aborted before its hash is known. Nothing is stored."
    "RW-6, RW-5"
    [save notes, write alice 12 "notex", .read alice 12 [1]]
    ["write_tooLarge: check the hash before the constraints"],
  make "not-content-bearing"
    "A fact whose type is not declared content-bearing takes no object: 422."
    "RW-3"
    (planStored ++ [save comment, write alice 20 "x"]),
  make "fact-missing"
    "An upload for a fact the store does not hold yet is refused, and accepted once the fact is saved."
    "RW-2, CW-8"
    [write alice 10 "plan", save plan, write alice 10 "plan", .read alice 10 [1]],
  make "spoof-same-hash"
    "Mallory, who knows the plan's hash, mints a document in her own group naming it. Her read of that document is admitted, and gets 404: no object was ever uploaded under its key. Her read of the plan is 403."
    "ST-1, SEC-4"
    (planStored ++ [save spoof, .read mallory 11 [2], .read mallory 10 [2]])
    ["SEC-4: look an object up by its content hash"],
  make "hash-shortcut"
    "Mallory uploads no bytes for her document, counting on the replicator already holding bytes of that hash. Refused with 422; her read stays 404."
    "ST-3, SEC-3"
    (planStored ++ [save spoof, write mallory 11 "", .read mallory 11 [2]])
    ["SEC-3: map a key to stored bytes of the same hash"],
  make "repeat-by-refused-writer"
    "Eve, who may create neither document, uploads to one that holds an object and one that does not. Both are 403: a refused writer does not learn which is stored."
    "RW-4, RW-8, SEC-5"
    (planStored ++ [save notes, write eve 10 "plan", write eve 12 "x"])
    ["SEC-5: answer a repeat upload before checking the writer"],
  make "reader-not-distributed"
    "Eve's proof's feed delivers the plan as its leaf, but the distribution rules do not cover that feed for her: 403."
    "RR-3, SEC-1"
    (planStored ++ [.read eve 10 [1]])
    ["SEC-1: no distribution check"],
  make "proof-does-not-yield"
    "The rules cover Mallory's feed for group B, but it does not deliver the plan, which is in group A: 403."
    "RR-4, SEC-1"
    (planStored ++ [.read mallory 10 [2]])
    ["SEC-1: no yields check"],
  make "no-existence-leak"
    "To a reader the rules do not admit, a stored object and a missing one get the same 403."
    "RR-5, SEC-5"
    (planStored ++ [save notes, .read eve 10 [1], .read eve 12 [1]])
    ["SEC-5: answer 404 before checking the proof"],
  make "child-specification-yields"
    "Alice's proof reaches the plan through a child specification of its group, as a client's nested query does. The child's feed delivers the plan as its leaf, and the rules cover it for her, so she gets the bytes; Eve, who is not a member, gets 403; the same proof for group B does not deliver the plan."
    "RR-4, CR-1"
    (planStored ++ [.read alice 10 [1], .read eve 10 [1], .read mallory 10 [2]])
    ["read_admitted: feeds of the top-level specification only, ignoring child specifications"]
    groupWithDocuments,
  make "unbound-given"
    "A proof that binds fewer givens, or more, than the specification declares is refused with 400."
    "RR-1"
    (planStored ++ [.read alice 10 [], .read alice 10 [1, 1]]),
  make "ill-formed-child-specification"
    "The proof's child specification declares `d` again, which its parent declares. The top level is well formed, but the child, as a specification of its own, is not: 400."
    "RR-1"
    (planStored ++ [.read alice 10 [1]])
    ["RR-1: check only the top-level specification"]
    redeclaringChild,
  make "reserved-label"
    "The proof's specification declares `__f`, the label the replicator pins the content fact to: 400."
    "RR-1"
    (planStored ++ [.read alice 10 [1]]) [] declaresPinLabel,
  make "disconnected-proof"
    "The proof's specification is well formed but not connected: a second match joins nothing to the given. It yields the plan, yet the proof is refused with 400, as every endpoint that takes a specification refuses a disconnected one."
    "RR-1"
    (planStored ++ [.read alice 10 [1]])
    ["RR-1: skip the connectedness check"]
    disconnectedDocuments,
  make "given-and-unknown-projected"
    "The proof projects the group, a given, and the document, an unknown. The plan is the leaf of the proof's one feed, confirmed by pinning `d` to it, so Alice gets the bytes. The group is projected, but a given is never a leaf, so no feed delivers it: 403."
    "RR-4, jinaga-spec#82"
    (planStored ++ [.read alice 10 [1], .read alice 1 [1]])
    ["SEC-1: confirm the key at any projected label"]
    groupAndDocument,
  make "pinned-match-keeps-conditions"
    "The proof's document match also asks that the document is not deleted. Pinning `d` to the plan keeps that condition: Alice gets the bytes until the plan is deleted, then 403."
    "RR-4"
    (planStored ++ [.read alice 10 [1], save planDeleted, .read alice 10 [1]])
    ["SEC-1: drop the pinned match's own conditions"]
    liveDocumentsInGroup,
  make "given-not-held"
    "The proof binds its Group given to the plan, a Document. The store does not hold it as a Group, so its feed delivers nothing, though a solution of its matches binds the leaf to the plan: the walk from the given reads its predecessors, not its type. The vector's `delivers` is false; a check that skips the givens being held confirms it. The rule, run with the same given, names no one: 403."
    "RR-4"
    (planStored ++ [.read alice 10 [10]])
    ["confirmsLeaf_eq_delivers: skip the check that the givens are held"]
    documentsBesideGroup,
  make "content-fact-as-given"
    "`(d: Document) { } => d` with `d` bound to the plan names the plan, but it has no feed, and a given is never a leaf: 403 for Alice, a member of the plan's group, and for Eve. A replicator that synthesizes a feed for each projected given (jinaga/jinaga-server#311) serves Alice."
    "RR-4, SEC-1, jinaga-spec#82"
    (planStored ++ [.read alice 10 [10], .read eve 10 [10]])
    ["SEC-1: synthesize a feed for each projected given, and let it confirm the given"] theDocument,
  make "alias-not-a-leaf"
    "`(d: Document) { x: Document [x = d] } => x` reaches the plan by identity. It has no feed, so it is refused, for Alice, a member of the plan's group, and for Eve: 403. Production admitted it (jinaga/jinaga-server#280): with no feeds the distribution check was vacuous, and the plan was confirmed at any projected label."
    "RR-3, RR-4, jinaga-spec#82"
    (planStored ++ [.read alice 10 [10], .read eve 10 [10]])
    ["SEC-1: distribute a proof with no feeds, and confirm at any projected label"] aliasDocument,
  make "predecessor-not-a-leaf"
    "`(d: Document) { g: Group [g = d->group: Group] } => g` reaches the plan's group by a predecessor walk. It has no feed, so it is refused, for Alice and for Eve: 403."
    "RR-3, RR-4, jinaga-spec#82"
    (planStored ++ [.read alice 1 [10], .read eve 1 [10]])
    ["SEC-1: distribute a proof with no feeds, and confirm at any projected label"] documentGroup,
  make "alias-beside-a-feed"
    "`(d: Document) { x: Document [x = d] m: Member [m->group: Group = x->group: Group] } => { doc = x mem = m }` has one feed, whose leaf is the membership `m`. The plan is projected, as `x`, but reached by identity, so no feed delivers it: 403 for Alice, whom the rules cover, and for Eve."
    "RR-4, jinaga-spec#82"
    (planStored ++ [.read alice 10 [10], .read eve 10 [10]])
    ["SEC-1: confirm the key at any projected label"] aliasAndMembers,
  make "earlier-unknown-of-a-feed"
    "`(g: Group) { d: Document [d->group: Group = g] c: Comment [c->doc: Document = d] } => { doc = d comment = c }` has one feed, whose leaf is the comment. The plan is `d`, an earlier unknown of it, so the feed does not deliver it as its leaf: 403 for Alice, whom the rules cover, and for Eve."
    "RR-4, jinaga-spec#82"
    (planStored ++ [save planComment, .read alice 10 [1], .read eve 10 [1]])
    ["SEC-1: confirm the key at an earlier unknown of a feed"] documentsAndComments,
  make "leaf-of-a-feed"
    "`(g: Group) { d: Document [d->group: Group = g] } => d` has one feed, whose leaf is the plan. The rules cover it for Alice, a member of group A, who gets the bytes, and not for Eve: 403."
    "RR-3, RR-4, jinaga-spec#82"
    (planStored ++ [.read alice 10 [1], .read eve 10 [1]]),
  make "rules-asked-of-every-feed"
    "The proof has two feeds: the documents of group A, which the rules cover for Alice, and their comments that also name the plan, from the group and the plan, which no rule matches. The comment is the leaf of the second feed, and that feed is not covered, so Alice is refused: 403, at once even when she asks to be held, since a feed no rule matches can never be covered."
    "RR-3, RR-6, jinaga-spec#82"
    (planStored ++ [save planComment, .read alice 21 [1, 10], hold alice 21 [1, 10] 2])
    ["SEC-1: ask the rules about the first feed only"] commentsOnBoth,
  make "given-not-in-store"
    "Alice's proof names a group the store does not hold: neither the proof nor the rule run with it reads anything, so 403."
    "RR-4"
    (planStored ++ [.read alice 10 [3]]),
  make "membership-revoked"
    "Alice reads the plan; then her membership of group A is removed, and her next read is 403. A cache must drop her entry on the removal: a fact of neither the plan's type nor any type the reader's proof names, which the rule's negative existential condition reads."
    "NF-2, SEC-7"
    (planStored ++ [.read alice 10 [1], save aliceRemoved, .read alice 10 [1]])
    ["cached_read: invalidate only on a fact of the content fact's type",
     "cached_read: never invalidate on a revocation",
     "cached_read: invalidate on the reader's proof only, never the rules"],
  make "membership-restored"
    "Alice's membership is removed and she is refused; then the removal is undone, and she gets the plan again. SEC-7 as written would forbid that second answer; a cache must drop the refusal."
    "NF-2, SEC-7"
    (planStored ++ [save aliceRemoved, .read alice 10 [1], save aliceRestored, .read alice 10 [1]])
    ["cached_read: keep the entries the rules refused"],
  make "given-arrives"
    "Eve's proof is the documents of her membership's group, `(m: Member) { d: Document [d->group: Group = m->group: Group] } => d`, bound to her membership of group A, and the rule for its feed the membership's own user. Before the membership is saved she is refused; once it is, she is admitted. Only the membership arriving as the given of both the feed and the rule changes either."
    "NF-2, RR-4"
    (planStored ++ [.read eve 10 [45], save eveInA, .read eve 10 [45]])
    ["cached_read: ignore a given arriving in the batch"]
    documentsOfMember,
  make "batch-arrives-together"
    "Group C, its minutes and Alice's membership of it arrive in one batch. Before it Alice is refused the minutes; after it she is admitted, and told nothing is uploaded. No fact of the batch read without the others finds the change."
    "NF-2, CR-3"
    [.read alice 13 [3], saveAll [groupC, minutes, aliceInC], .read alice 13 [3]]
    ["cached_read: read each fact of a batch alone"],
  make "batch-not-fresh"
    "A batch that repeats a fact the store holds is not fresh, and is not stored: the plan in it is not saved, so its upload is refused. A replicator first drops the facts it already holds; the plan alone is fresh, and is stored."
    "NF-2, RW-2"
    [saveAll [groupA, plan], write alice 10 "plan", save plan, write alice 10 "plan", .read alice 10 [1]]
    ["save_fresh: store a batch without checking it is fresh"],
  make "batch-not-closed"
    "A batch that names a predecessor neither the store nor the batch holds is not stored: Alice's membership of group C, saved before group C, is refused. Stored, it would name group C, so no batch holding group C, and the minutes in it, would be fresh again. Saved after group C, the membership is stored, and Alice reads the minutes."
    "NF-2"
    [save aliceInC, saveAll [groupC, minutes], save aliceInC, write alice 13 "minutes", .read alice 13 [3]]
    ["run_closed: store a batch that names a predecessor not stored"],
  make "hold-admitted-at-once"
    "A read that asks to be held is answered at once when it is not Reactive: Alice, whom the rules admit, gets the plan; Mallory, whose proof the rules let her run but which does not deliver the plan, gets 403 at once. Only the distribution half of a decision holds a read."
    "RR-6, RR-5"
    (planStored ++ [hold alice 10 [1] 2, hold mallory 10 [2] 2]),
  make "hold-membership-arrives"
    "Eve's read of the plan is Reactive: the rules do not admit her, but the rule's membership could. It is held; her membership arrives within the deadline, and the save answers her read with the plan. A replicator that refuses a Reactive read at once answers 403; one that wakes only on saves of the plan's type never wakes her."
    "RR-6, SEC-6"
    (planStored ++ [hold eve 10 [1] 2, .tick, save eveInA, .tick, .tick, .tick])
    ["held_not_forbidden: answer 403 while Reactive", "held_live: wake only on saves of the content fact's type"],
  make "hold-times-out"
    "Eve's read held for two ticks is answered 409 at the second, still Reactive. A read that asks for no ticks, while still Reactive, is answered 409 at once. Her membership arrives after, and changes nothing for those reads; a new read is answered at once."
    "RR-6"
    (planStored ++ [hold eve 10 [1] 2, .tick, .tick, hold eve 10 [1] 0, save eveInA, hold eve 10 [1] 2])
    ["held_expires: never time out"],
  make "hold-revoked"
    "Eve's membership arrives already revoked, in the batch that holds its removal: her read is woken, still Reactive, and stays held, not refused. The removal is undone, and she gets the plan."
    "RR-6, SEC-6, SEC-7"
    (planStored ++ [hold eve 10 [1] 3, saveAll [eveInA, eveRemoved], .tick, save eveRestored])
    ["held_not_forbidden: answer 403 while Reactive"],
  make "hold-object-uploaded"
    "Eve's read of the plan is held before any object is uploaded under its key. Alice uploads it mid-hold, and Eve's membership then admits her: she gets the bytes, looked up when the read is answered. Whether the read is held does not depend on there being an object."
    "RR-6, RR-7, SEC-5"
    [save plan, hold eve 10 [1] 3, write alice 10 "plan", save eveInA]
    ["held_live: look up the object when the hold starts",
     "held_noninterference: decide the hold by reading objects"]
]

end JinagaSpec
