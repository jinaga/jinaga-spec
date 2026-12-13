import JinagaSpec.ContentCases
import JinagaSpec.FactRead
import JinagaSpec.EstablishedCases

/-!
# Named cases for the fact read

Each is a history of saves and fact reads (`Replicator.readFacts`) on the
content cases' model and store (`ContentCases.lean`): groups, documents,
memberships, and a user's documents with bans and unbans, under the content
cases' rules unless a case names its own. `lake exe vectors` writes one
vector per case (`vectors/fact-read/`): every read's answer, with the
results it returns, and the feed endpoint's answer to the same user for each
feed of the read (`Replicator.feed`, `Serve.lean`). Each case names the mutants of the fact read
(`factMutants`, `ContentMutants.lean`) it must catch, and the generator
refuses a case that does not catch them, or a set of cases that leaves a
mutant uncaught.

The proofs the issue lists (jinaga-spec#83): the four that production
answers a reader no rule shares the facts with, each refused; the three that
a member must be admitted to and a non-member refused; and the ban and unban
of the maintainer's restatement. Three more break one rule each: a projected
input that only a field and a hash name, one that only a child specification
names, and a proof whose two feeds are covered by different rules.

The feed cases of jinaga-spec#88: an `e = d` after a path and its hand-merged
form, each served under the other's rule; matches in the other order, served;
and the alias-beside-members feed, whose tuple holds a fact the rule's does
not, refused.

The intersection cases of jinaga-spec#93: reads the fact read refuses, on
which the feeds of jinaga.js's `intersectForSubscribe` hold facts no rule
shares with the reader. jinaga-server's router, as read from its source and
not run, serves those feeds to their owner through `feedPreVerified` with no
distribution check. The `intersect` check of
`.claude/skills/jinaga-conformance/scripts/probe.mts` runs jinaga.js's engine
on both cases and reports them.

The anonymous cases of jinaga-spec#118: an anonymous reader (no user) is
served under a rule with no user query, and refused with 401 under rules with
user queries, where a user no rule names is refused with 403. A `load` step
asks `/load` (`Replicator.load`) with the record of every page served so far
(`Session.serve`): each reader, anonymous or not, loads only from its own.
-/
namespace JinagaSpec

open Build

/-- A save; a fact read, whose feeds the feed endpoint answers the same
reader, each page recorded as served to it (`Session.serve`); or `/load`
(`Replicator.load`) of `ids` by a reader, from what was served to it. -/
inductive FactReadStep where
  | save (B : List Fact)
  | read (user : Option User) (givens : List FactId)
  | load (user : Option User) (ids : List FactId)

/-- `(g: Group) { d: Document [d->group: Group = g] p: Group [p = d->group: Group] }
=> { doc = d parent = p }`: one feed, `[d, p]`, which walks on from each
document to its group. `p` is not an input: its first path condition starts
from `d`. -/
def documentAndParent : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
    unknown "p" "Group" [path [] "d" [role "group" "Group"]]]
    (.composite [.fact "doc" "d", .fact "parent" "p"])

/-- `aliasAndMembers`, with the document projected only as a field and a hash:
`(d: Document) { x: Document [x = d] m: Member [m->group: Group = x->group: Group] }
=> { mem = m title = x.title id = #x }`. -/
def aliasFieldAndHash : Specification :=
  spec [("d", "Document")] [unknown "x" "Document" [path [] "d"],
    unknown "m" "Member" [path [role "group" "Group"] "x" [role "group" "Group"]]]
    (.composite [.fact "mem" "m", .field "title" "x" "title", .hash "id" "x"])

/-- `aliasAndMembers`, with the members and the document projected only in a
child specification: `(d: Document) { x: Document [x = d] } =>
{ members = { m: Member [m->group: Group = x->group: Group] } => { doc = x mem = m } }`. -/
def aliasInChild : Specification :=
  spec [("d", "Document")] [unknown "x" "Document" [path [] "d"]]
    (.composite [.specification "members"
      [unknown "m" "Member" [path [role "group" "Group"] "x" [role "group" "Group"]]]
      (.composite [.fact "doc" "x", .fact "mem" "m"])])

/-- `(g: Group) { d: Document [d->group: Group = g] } => { doc = d title = d.title id = #d grp = #g }`:
a group's documents, each as a fact, a field and a hash, and the group as a
hash. Its one feed is `documentsInGroup`'s. -/
def documentFieldsAndHashes : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"]]
    (.composite [.fact "doc" "d", .field "title" "d" "title", .hash "id" "d", .hash "grp" "g"])

/-- `archivedDocuments` merged by hand: `(g: Group) { d: Document [d->group: Group = g,
d->archive: Archive->group: Group = g] } => d`. The same canonical form. -/
def archivedMerged : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g",
    path [role "archive" "Archive", role "group" "Group"] "g"]] (fact "d")

/-- `(g: Group) { m: Member [m->group: Group = g] d: Document [d->group: Group = g] } => { doc = d mem = m }`:
a group's members and documents. -/
def membersThenDocuments : Specification :=
  spec [("g", "Group")] [unknown "m" "Member" [path [role "group" "Group"] "g"],
    unknown "d" "Document" [path [role "group" "Group"] "g"]] (.composite [.fact "doc" "d", .fact "mem" "m"])

/-- `membersThenDocuments` with its matches in the other order. -/
def documentsThenMembers : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
    unknown "m" "Member" [path [role "group" "Group"] "g"]] (.composite [.fact "doc" "d", .fact "mem" "m"])

/-- `aliasAndMembers` projecting only the members: `(d: Document) { x: Document [x = d]
m: Member [m->group: Group = x->group: Group] } => m`. Its feed holds `x`, the
document, in its tuple, where `documentMembers`' does not. -/
def aliasMembersOnly : Specification :=
  { aliasAndMembers with projection := fact "m" }

structure FactReadCase where
  name : String
  description : String
  source : String
  rules : List Rule := defaultRules
  spec : Specification
  steps : List FactReadStep
  /-- Labels of the fact read's mutants (`factMutants`) this case must catch. -/
  catches : List String

/-- The fact read reads only the rules. -/
def FactReadCase.policy (c : FactReadCase) : Policy where
  hash := id
  contentHash _ := none
  fits _ _ := false
  mayCreate _ _ _ := false
  rules := c.rules

namespace FactReadCases

open ContentCases

def read (u : User) (givens : List FactId) : FactReadStep := .read (some u) givens
/-- A read with no user: an anonymous reader (jinaga-spec#118). -/
def anonymous (givens : List FactId) : FactReadStep := .read none givens
/-- A rule with no user query sharing a group's documents with everyone. -/
def publicDocuments : List Rule := [{ share := documentsInGroup, user := none }]
def save (f : Fact) : FactReadStep := .save [f]

/-- A pair of groups A and B, a document of group A in it, and its deletion
(jinaga-spec#134). -/
def pairAB : Fact := { id := 60, type := "Pair", predecessors := [("group", 1), ("group", 2)] }
def pairedDoc : Fact := { id := 61, type := "Document", predecessors := [("pair", 60), ("group", 1)] }
def pairedDocDeleted : Fact := { id := 62, type := "Deleted", predecessors := [("document", 61)] }

/-- A project, a sprint, the project's plan in the sprint, and a task of the
project (jinaga-spec#165 T15). -/
def sbProject : Fact := { id := 70, type := "Project", predecessors := [] }
def sbSprint : Fact := { id := 71, type := "Sprint", predecessors := [] }
def sbPlan : Fact := { id := 72, type := "Plan", predecessors := [("project", 70), ("sprint", 71)] }
def sbTask : Fact := { id := 73, type := "Task", predecessors := [("project", 70)] }

/-- An organization and a team lead (jinaga-spec#165 T15). -/
def taOrg : Fact := { id := 80, type := "Organization", predecessors := [] }
def taLead : Fact := { id := 81, type := "User", predecessors := [] }

def make (name description : String) (spec : Specification) (steps : List FactReadStep)
    (catches : List String := []) (rules : List Rule := defaultRules) : FactReadCase :=
  { name, description, source := "jinaga-spec#83", spec, rules, steps := .save initialFacts :: steps, catches }

end FactReadCases

open ContentCases FactReadCases in
def factReadCases : List FactReadCase := [
  make "documents-of-a-group"
    "`(g: Group) { d: Document [d->group: Group = g] } => d`: Alice, a member of group A, reads its documents. Mallory, a member of group B, and Eve, a member of neither, are refused: the rule's user query, run with group A, names neither. A replicator that skips the user query admits them."
    documentsInGroup [save plan, read alice [1], read mallory [1], read eve [1]]
    ["readFacts_authorized: skip the user query"],
  make "document-and-its-group"
    "`(g: Group) { d: Document [d->group: Group = g] } => { doc = d group = g }`: the group is a given, so an input, but each document's own path condition reaches it, so it is an ancestor of a fact the result binds to a label that is not an input. Alice reads both; Eve is refused."
    groupAndDocument [save plan, read alice [1], read eve [1]],
  make "document-and-its-parent"
    "`(g: Group) { d: Document [d->group: Group = g] p: Group [p = d->group: Group] } => { doc = d parent = p }`, under a rule with the same share specification shared with the group's members. Its one feed walks on from each document to its group, which no other rule's feed does. `p` is not an input, since its first path condition starts from `d`. Alice reads both; Eve is refused."
    documentAndParent [save plan, read alice [1], read eve [1]] []
    (defaultRules ++ [{ share := documentAndParent, user := some groupMembers }]),
  make "ban-and-unban"
    "`(u: Jinaga.User) { d: Document [d->owner: Jinaga.User = u, !E { x: Ban [x->user: Jinaga.User = u, !E { r: Unban [r->ban: Ban = x] }] }] } => d`, under a rule with the same share specification shared with the user. Alice reads her memo; banned, she is admitted and reads no results (200, empty): the result applies the ban; unbanned, she reads it again; with a second ban in force, she reads none. Eve is refused."
    ownDocuments [save memo, read alice [alice], save aliceBanned, read alice [alice], save aliceUnbanned,
      read alice [alice], save aliceBannedAgain, read alice [alice], read eve [alice]],
  make "the-document"
    "`(d: Document) { } => d` projects only its given, and has no feeds: refused, for Alice, a member of the plan's group, and for Eve. Production returned the plan (jinaga/jinaga-server#321)."
    theDocument [save plan, read alice [10], read eve [10]],
  make "alias-without-feeds"
    "`(d: Document) { x: Document [x = d] } => x` reaches the plan by identity. It has no feeds, and `x` is an input: refused for Alice and Eve. Production returned the plan (jinaga/jinaga-server#321)."
    aliasDocument [save plan, read alice [10], read eve [10]],
  make "predecessor-without-feeds"
    "`(d: Document) { g: Group [g = d->group: Group] } => g` reaches the plan's group by a predecessor walk. `g` is not an input, but the proof has no feeds: refused for Alice and Eve. There is no vacuous success. Production returned the group (jinaga/jinaga-server#321)."
    documentGroup [save plan, read alice [10], read eve [10]]
    ["readFacts_feedless: admit a proof with no feeds"],
  make "alias-of-a-given"
    "`(d: Document) { x: Document [x = d] m: Member [m->group: Group = x->group: Group] } => { doc = x mem = m }`, under a rule with the same share specification shared with the document's group's members, which names Alice. But `x` is an alias of the given, so an input, and it is not an ancestor of a membership: refused for Alice too, on every store. Under the rule sharing a document's group's memberships alone, its feed is not covered either: `x = d` puts the given in the feed's tuple. Production returned the plan beside the memberships (jinaga/jinaga-server#321)."
    aliasAndMembers [save plan, read alice [10], read eve [10]]
    ["readFacts_authorized: admit a projected input when any projected label is not one",
     "readFacts_authorized: decide whether a label is an input by its name",
     "readFacts_authorized: return every projected fact"]
    [{ share := aliasAndMembers, user := some documentGroupMembers }],
  make "alias-as-a-field-and-a-hash"
    "`(d: Document) { x: Document [x = d] m: Member [m->group: Group = x->group: Group] } => { mem = m title = x.title id = #x }`: the alias of the given is projected only as a field and a hash, which reveal it as much as the fact does. Under a rule with the same share specification, refused for Alice. A result holds, for a field or a hash, the fact it is read from."
    aliasFieldAndHash [save plan, read alice [10]]
    ["readFacts_authorized: ignore fields and hashes"]
    [{ share := aliasFieldAndHash, user := some documentGroupMembers }],
  make "fields-and-hashes-admitted"
    "`(g: Group) { d: Document [d->group: Group = g] } => { doc = d title = d.title id = #d grp = #g }`: `d` is not an input, and `g`, a given, is reached by `d`'s own path condition. Alice reads the plan's row, `[10, 10, 10, 1]`: a field or a hash holds the fact it is read from. Eve is refused."
    documentFieldsAndHashes [save plan, read alice [1], read eve [1]],
  make "alias-in-a-child"
    "`(d: Document) { x: Document [x = d] } => { members = { m: Member [m->group: Group = x->group: Group] } => { doc = x mem = m } }`: the alias of the given is projected only in a child specification. Under a rule with the same share specification, refused for Alice."
    aliasInChild [save plan, read alice [10]]
    ["readFacts_authorized: check the top-level specification only"]
    [{ share := aliasInChild, user := some documentGroupMembers }],
  make "sub-feed-not-covered"
    "The only rule shares the authors of a group's documents. The proof's feed, the group's documents, is a sub-feed of it (jinaga.js's `skeletonContains`), but its canonical form is not the rule feed's: Alice is refused. Equality only."
    documentsInGroup [save plan, read alice [1]]
    ["readFacts_authorized: cover a feed by a rule feed that contains it"]
    [{ share := documentAuthors, user := some groupMembers }],
  make "feeds-covered-by-different-rules"
    "`(g: Group) { d: Document [d->group: Group = g] } => { doc = d comments = { c: Comment [c->doc: Document = d] } => c }` has two feeds, which two different rules share with Alice. She reads the plan and its comment. No one rule shares both."
    documentsWithComments [save plan, save planComment, read alice [1]]
    ["readFacts_bound: ask one rule to cover every feed"],
  { make "comments-beside-a-shared-feed"
    "The only rule shares a group's documents with its members. `(g: Group) { d: Document [d->group: Group = g] } => { doc = d comments = { c: Comment [c->doc: Document = d] } => c }` has that feed and a second, the documents with their comments, which no rule shares: Alice, a member, is refused the read, and of its feeds the feed endpoint serves her the first and refuses the second. jinaga.js's intersection (`intersectForSubscribe`) takes the rule because one feed matches, and lifts its user query into the whole specification; jinaga-server's router, as read from its source, serves her every feed of the result unchecked (`feedPreVerified`), the comment included (jinaga-spec#93). An anonymous reader is refused the read 403, with no challenge, since no rule has the second feed (`Policy.shares`), which no token would change; of its feeds, the first, which a rule with a user query has, is refused 401 with the challenge, and the second 403 (jinaga-spec#118)."
    documentsWithComments [save plan, save planComment, read alice [1], anonymous [1]]
    ["readFacts_authorized: admit when some feed is covered",
     "readFacts_final: refuse an anonymous reader 401 a proof Policy.shares refuses"]
    [{ share := documentsInGroup, user := some groupMembers }] with source := "jinaga-spec#93" },
  { make "removals-beside-a-shared-feed"
    "The only rule shares a group's documents with its members that no unrestored `Removal` revokes. Eve was a member of group A and is removed. Mallory, a member of group B, and Eve ask for group A's documents: each is refused the read and its one feed. jinaga.js's intersection (`intersectForSubscribe`) lifts the rule's user query into the specification; the feed of its negative condition, group A's memberships with their removals, has no `distributionUser`, so it holds Eve's membership and its removal whoever asks, and jinaga-server's router, as read from its source, serves it to Mallory unchecked (`feedPreVerified`) (jinaga-spec#93)."
    documentsInGroup [save plan, save eveInA, save eveRemoved, read mallory [1], read eve [1]] []
    [{ share := documentsInGroup, user := some groupMembers }] with source := "jinaga-spec#93" },
  make "swapped-givens"
    "`(a: Group, b: Group) { d: Document [d->primary: Group = a, d->secondary: Group = b] } => d`, under a rule with the same share specification shared with the owner of `a`. Alice owns group 4 and Mallory group 5: Alice reads the document primary in 4 and secondary in 5; Mallory is refused. jinaga.js admits her through the swapped assignment (jinaga/jinaga.js#477)."
    primaryAndSecondary [.save ownedFacts, read alice [4, 5], read mallory [4, 5]]
    ["readFacts_authorized: try every type-matching assignment of the givens"]
    [{ share := primaryAndSecondary, user := some firstOwner }],
  make "givens-equated"
    "`(a: Group, b: Group) { x: Group [x = a, x = b] d: Document [d->group: Group = x] } => d`, under a rule with the same share specification shared with the owner of `b`. The two givens stay two facts of the canonical form, so the rule's user query takes both: Alice, with group 4 for both, reads its documents; Mallory, with 5 and 4, is refused. Merging the givens binds only `a`, and refuses Alice."
    documentsOfBoth [.save ownedFacts, read alice [4, 4], read mallory [5, 4]]
    ["readFacts_bound: merge two givens the matches equate, binding the first"]
    [{ share := documentsOfBoth, user := some secondOwner }],
  make "given-named-twice"
    "The rule shares, with the owner of `b`, the comments in `b` on documents primary in `a` and not flagged in `b`; the proof puts the comment in a third group `c`. jinaga.js's skeletons are equal, but the canonical forms are not: the proof's feed uses three givens, the rule's two. So Alice, the owner of group 4, is refused the comments of group 8. The rule's own specification is admitted (`comments-in-the-shared-group`)."
    commentsInC [.save twiceFacts, read alice [5, 4, 8], read mallory [5, 4, 8]]
    []
    [{ share := commentsInB, user := some secondOwner }],
  make "comments-in-the-shared-group"
    "The rule's own specification, with the comment in `b`, group 4: Alice, its owner, reads her comment; Mallory is refused."
    commentsInB [.save twiceFacts, read alice [5, 4], read mallory [5, 4]] []
    [{ share := commentsInB, user := some secondOwner }],
  make "dropped-identity"
    "The rule shares a group's documents that are in one of its archives (`e = d`) with the group's owner. Alice's proof drops `e = d`, and would return Mallory's document of group 5 in group 4's archive: its canonical form is not the rule's, so she is refused. jinaga.js drops `e = d` from the skeleton, and admits her (jinaga/jinaga.js#478). The rule's own specification is admitted (`archived-documents`)."
    (archivedDocuments false) [.save ownedFacts, read alice [4]]
    ["readFacts_authorized: drop a zero-role path condition on a known unknown"]
    [{ share := archivedDocuments, user := some groupOwner }],
  make "archived-documents"
    "The rule's own share specification, a group's documents that are in one of its archives, shared with the group's owner: Alice, who owns group 4, reads its document in its archive, and not Mallory's document of group 5 in the same archive. Mallory is refused."
    archivedDocuments [.save ownedFacts, read alice [4], read mallory [4]] []
    [{ share := archivedDocuments, user := some groupOwner }],
  { make "merged-under-the-alias-rule"
    "The rule shares a group's documents in one of its archives, written with `e = d` after a path (`archivedDocuments`). Alice's proof merges `e` into `d` by hand: `(g: Group) { d: Document [d->group: Group = g, d->archive: Archive->group: Group = g] } => d`. The canonical forms are equal, so she reads group 4's document in its archive; Mallory is refused. jinaga.js keeps a separate fact for `e`, and refuses Alice."
    archivedMerged [.save ownedFacts, read alice [4], read mallory [4]] []
    [{ share := archivedDocuments, user := some groupOwner }] with source := "jinaga-spec#88, jinaga/jinaga.js#478" },
  { make "alias-under-the-merged-rule"
    "`merged-under-the-alias-rule` the other way round: the rule is the hand-merged form, and Alice reads with `e = d` after a path. She is served; Mallory is refused."
    archivedDocuments [.save ownedFacts, read alice [4], read mallory [4]] []
    [{ share := archivedMerged, user := some groupOwner }] with source := "jinaga-spec#88, jinaga/jinaga.js#478" },
  { make "reordered-matches"
    "The rule shares a group's members and documents, members first, with the group's members. Alice reads them with the documents first. The canonical forms are equal: she reads the plan with her membership; Eve is refused. jinaga.js numbers facts in the order it walks them (jinaga/jinaga.js#362)."
    documentsThenMembers [save plan, read alice [1], read eve [1]] []
    [{ share := membersThenDocuments, user := some groupMembers }] with source := "jinaga-spec#88, jinaga/jinaga.js#362" },
  { make "alias-beside-members"
    "The rule shares a document's group's members with them: `(d: Document) { m: Member [m->group: Group = d->group: Group] } => m`, whose feed's tuple is `[m]`. Alice's proof writes the document again beside the members, `(d: Document) { x: Document [x = d] m: Member [m->group: Group = x->group: Group] } => m`: its feed's tuple holds the document, which the rule's does not, so the canonical forms differ and she is refused, though her projection names only `m`. jinaga.js's skeletons are equal, and it admits the feed."
    aliasMembersOnly [save plan, read alice [10]] []
    [{ share := documentMembers, user := some documentGroupMembers }] with source := "jinaga-spec#88" },
  make "match-without-a-path"
    "`(g: Group) { d: Document [E { c: Comment [c->document: Document = d, c->document: Document->group: Group = g] }] } => d`: a group's documents that have a comment in the group, `d` reached only through the existential condition. It is well formed and connected, but `d` has no path condition, which jinaga.js's parser refuses, and so does RR-1 (`Proof.bound`, `isRootedDeep`, jinaga-spec#101): 400 for Alice and for Eve. T3 (`reads_relevant`) and T6 on the fact read (`readFacts_local`) assume every match has a path condition."
    documentsCommentedInGroup [save plan, save comment, read alice [1], read eve [1]],
  make "proof-names-a-given-twice"
    "`(g: Group, g: Group) { d: Document [d->group: Group = g] } => d`: a group's documents with the given named twice, read with group A for both by Alice, a member, and by Eve. Well formed, connected and rooted, but two givens share a name, which the rule side's theorem (`Policy.shares_bound`) assumes they do not: RR-1 refuses it (`Proof.bound`, `givensNamedOnce`, jinaga-spec#165 T15b): 400 for both."
    documentsInGroupNamedTwice [save plan, read alice [1, 1], read eve [1, 1]],
  { make "sprint-board-placed"
    "The rule shares the sprint board with everyone (`sprintBoard`, jinaga-spec#165 T14, example 1): a project's tasks, unless done, and unless the sprint is frozen, given a plan for the project in the sprint. Alice reads the same. The freeze names only the sprint, a given, and is written on the task: cut as written, or collapsed but not placed, its excluding feed holds the task and the freeze with nothing joining them, a product no rule establishes. Placed onto the givens (`Specification.placeGivens`) before it is cut (`Specification.feedForm`, `Rule.cut`, jinaga-spec#165 T15), the freeze moves to a gate bound to the sprint, which the plan joins to the project: every feed of the read is joined, and the rule establishes each of them. Alice is served the task. The feed endpoint places each feed again, and the complete feed's gate, placed again, leaves a gate bound to the sprint's gate; `Specification.grantCtx` reads it as a gate of the sprint, so the plan stays a grant of the task and that feed is bound and served (jinaga-spec#165 T18b; a port that reads only gates bound to a given refuses it 400). A replicator that cuts the rule as written, or without placing it, refuses her."
    (sprintBoard false) [save sbProject, save sbSprint, save sbPlan, save sbTask, read alice [70, 71]]
    ["readFacts_bound: cut a rule as it is written", "readFacts_bound: cut a rule without placing its givens"]
    [{ share := sprintBoard false, user := none }] with source := "jinaga-spec#165" },
  { make "sprint-board-plan-last-placed"
    "The sprint board of `sprint-board-placed` with the plan written after the task (`sprintBoard true`, jinaga-spec#165 T14, example 1'), as rule and read. Written so, the read's feeds cut as written are products, so `isConnectedDeep` of the placed form, which also asks the feeds cut as written to be joined, refused it; `Proof.bound` asks the placed form only that every descendant be connected (`isConnectedEach`) and its feed form's feeds be joined, which they are once the freeze moves to a gate bound to the sprint. Alice was served the task. Since cut G (jinaga-spec#165 T18b) the proof is refused with 400: the plan joins the sprint, which the task does not reach, so it is a grant of the task, written after it (`isGrantsBefore`)."
    (sprintBoard true) [save sbProject, save sbSprint, save sbPlan, save sbTask, read alice [70, 71]]
    []
    [{ share := sprintBoard true, user := none }] with source := "jinaga-spec#165" },
  { make "sprint-board-archived-placed"
    "The sprint board of `sprint-board-placed` with a second condition on a given, the project unarchived (`sprintBoard false true`, jinaga-spec#165 T14), as rule and read. Placed onto the givens, the archive goes to a gate bound to the project and the freeze to one bound to the sprint, and every descendant of the placed form is connected. Cut at what each condition depends on, every feed of its feed form was joined, and Alice was served the task. Cut G (jinaga-spec#165 T18b) holds the project's gate in the freeze's feed, a grant of the sprint's gate, with nothing joining the two gates: a product, which the feed endpoint would refuse. So the read is refused with 400 (`Proof.bound`), and so is that feed, rather than the read served and its feed refused."
    (sprintBoard false true) [save sbProject, save sbSprint, save sbPlan, save sbTask, read alice [70, 71]]
    []
    [{ share := sprintBoard false true, user := none }] with source := "jinaga-spec#165" },
  { make "team-alerts-product"
    "The rule shares team alerts with everyone (`teamAlerts`, jinaga-spec#165 T14, example 2), and Alice reads the same. The resolution names the alert and the project, both unknowns, so the alert depends on the project: cut at what it depends on, the retraction's excluding feed holds the project, the team, the alert and the retraction, without the assignment that joins the project to the team: a product, placed or not. A rule keeps only its joined feeds (`Rule.feeds`, jinaga-spec#165 T15), so no established feed would correspond to that feed of Alice's read; and a proof whose feed form has a product feed is not bound (`Proof.bound`, jinaga-spec#165 T15b), so she is refused 400 before any rule is consulted."
    teamAlerts [save taOrg, save taLead, read alice [80, 81]]
    []
    [{ share := teamAlerts, user := none }] with source := "jinaga-spec#165" },
  { make "feeds-of-another-order"
    "The rule shares a group's documents' comments not hidden beside their tags not removed, comments first, with the group's members. Alice reads the same, tags first. Cut as written, the two orders' feeds differ: comments first, the feed that stops at the hidden comments holds no tag; tags first, the one that stops at the removed tags holds no comment. Cut at what each condition depends on (jinaga-spec#165 T15), each condition's feed holds what it depends on whichever order the matches are written in (`Specification.feedsBy_reorders`, of the dependent cut; cut G, production since jinaga-spec#165 T18b, keeps it here, the comments and the tags joining no given the other does not), so the rule establishes each of Alice's feeds and she is served; Eve is refused. A replicator that cuts the rule as it is written refuses Alice."
    (commentsAndTags true) [save plan, read alice [1], read eve [1]]
    ["readFacts_bound: cut a rule as it is written"]
    [{ share := commentsAndTags false, user := some groupMembers }] with source := "jinaga-spec#104" },
  { make "anonymous-reads-public"
    "The only rule shares a group's documents with everyone: no user query. A read with no user is anonymous (jinaga-spec#118) and is served the plan, as jinaga-server serves public data; Alice, a named user, is served the same."
    documentsInGroup [save plan, anonymous [1], read alice [1]]
    ["readFacts_bound: refuse every anonymous read 401"] publicDocuments with source := "jinaga-spec#118" },
  { make "anonymous-not-shared"
    "The rules share a group's documents only with its members, each through a user query, which never names an anonymous reader: its read and its feed are refused with 401 and the challenge `WWW-Authenticate: Bearer`, since a token is what it lacks (jinaga-spec#118). Alice, a member, is served; Eve, a user no rule names, is refused with 403."
    documentsInGroup [save plan, anonymous [1], read alice [1], read eve [1]]
    ["readFacts_authorized: a rule with a user query names an anonymous reader",
     "readFacts_authorized: read an anonymous reader as Alice",
     "readFacts_unauthenticated: refuse an anonymous reader 403",
     "readFacts_forbidden: refuse a user 401"] with source := "jinaga-spec#118" },
  { make "anonymous-projects-a-given"
    "`(d: Document) { x: Document [x = d] m: Member [m->group: Group = x->group: Group] } => { doc = x mem = m }`, under a rule with the same share specification shared with everyone. Its feed is shared, but `x` is an alias of the given, so an input, and `projectsOutputs` refuses the projection: a check that reads no store and no token. So the read is refused 403 to every reader, an anonymous one and Alice alike, with no challenge (jinaga-spec#118)."
    aliasAndMembers [save plan, anonymous [10], read alice [10]]
    ["readFacts_final: refuse an anonymous reader 401 a proof projectsOutputs or Policy.shares refuses"]
    [{ share := aliasAndMembers, user := none }] with source := "jinaga-spec#118" },
  { make "anonymous-unbound-proof"
    "A group's documents, run with two givens for its one: not bound (RR-1). An anonymous reader is answered 400, as Alice is, and so is each feed: a proof is checked before the rules are, and a token would not make it bound (jinaga-spec#118)."
    documentsInGroup [save plan, anonymous [1, 1], read alice [1, 1]]
    ["readFacts_bound: refuse an anonymous reader the rules do not let read 401 before checking the proof"]
    with source := "jinaga-spec#118" },
  { make "load-anonymous-record"
    "Under a rule sharing a group's documents with everyone, an anonymous reader is served the plan's feed and loads the plan and its group, an ancestor. Alice was served nothing: she loads nothing, though the record is public. The record is keyed by the optional reader (`Replicator.load`); jinaga-server's `DistributedFactCache` lets any user load a batch recorded for no user."
    documentsInGroup [save plan, anonymous [1], .load none [10, 1], .load (some alice) [10, 1]]
    ["load_served: let every user load a page served to an anonymous reader"] publicDocuments
    with source := "jinaga-spec#118" },
  { make "tied-givens-second-correspondence"
    "The rule `groupPair`, `(a: Group, b: Group) { p: Pair [p->group: Group = a, p->group: Group = b] } => p`, shared with the members of `a`. A pair of groups A and B is saved, and Alice, a member of A, reads the same feed with its givens named otherwise, `g1` as B and `g2` as A. Two correspondences relate the feed to the rule's, in this order: `g1` as `a`, which reads the members of B, and `g1` as `b`, which reads those of A. Only the second names Alice, so she is served, and only because every correspondence is tried, not the first (jinaga-spec#134); Eve is refused."
    groupPairRequested [save pairAB, read alice [2, 1], read eve [2, 1]]
    ["readFacts_bound: take only the first correspondence"]
    [{ share := groupPair, user := some firstGroupMembers }] with source := "jinaga-spec#134" },
  { make "swapped-rule-givens"
    "The rule `pairedDocuments`: a pair of groups `a` and `b`, a document of each, each not deleted, shared with the members of `a`. Its feed that stops at `x`'s deletion and the one that stops at `y`'s are one feed only with `a` and `b` swapped, so both are established feeds (jinaga-spec#134). A document of group A in the pair, and its deletion, are saved, and Alice, a member of A, and Mallory, a member of B, read the deletion, `g1` as A and `g2` as B. Under the first feed `g1` is `a`, A, which names Alice; under the second `g1` is `b`, so `a` is B, which names Mallory. Both are served; Eve is refused. A replicator that keeps one rule feed of each class of isomorphism, ignoring which of the rule's givens each given is, keeps one of the two and refuses Alice or Mallory."
    pairedDeletions [save pairAB, save pairedDoc, save pairedDocDeleted, read alice [1, 2], read mallory [1, 2], read eve [1, 2]]
    ["readFacts_bound: keep one rule feed of each isomorphism class, ignoring which of the rule's givens each given is"]
    [{ share := pairedDocuments, user := some firstGroupMembers }] with source := "jinaga-spec#134" },
  { make "load-named-record"
    "Under the rules sharing a group's documents with its members, Alice is served the plan's feed and loads the plan and its group. An anonymous reader loads none of it: a page served to a user is never loadable without one (`Replicator.load`)."
    documentsInGroup [save plan, read alice [1], .load (some alice) [10, 1], .load none [10, 1]]
    ["load_served: let an anonymous reader load every page"] with source := "jinaga-spec#118" }
]

end JinagaSpec
