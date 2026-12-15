import JinagaSpec.Build
import JinagaSpec.Content

/-!
# Named cases for the content store

Each is a history of saves, uploads and reads on one model, documents in
groups: `(g: Group) { d: Document [ d->group: Group = g ] } => d`, the same
documents as a child specification of their group, proofs with no feeds or
whose key is a given, a user's documents with bans and unbans
(jinaga-spec#82), and the content vectors jinaga-spec#88 lists: a banned
document, both rows of its table, a banned prior, a given refused unless the
rule matches it, `alias-after-a-path` in both orders, symmetric givens, and
projections that change nothing. `lake exe
vectors` writes one content vector per case (`vectors/content/`): every
upload's and read's response from `Replicator.write` and `Replicator.read`, and
the objects stored at the end. The cached replicator (`ContentCache.lean`)
must give the same responses (`cached_read`), so every vector checks a cache
too. Each case names the mutants of `ContentMutants.lean` it must catch, the
handlers' and the cache's, and the generator refuses a case that does not
catch them, or a set of cases that leaves a mutant uncaught.

A save is a batch of facts. The facts of it the store does not hold, each
once (`Graph.newIn`), are stored if they name no predecessor outside the store
and themselves (`isClosed`) and no two different facts share an id
(`isIdsUnique`); otherwise nothing is.

The policy is data, so that a port's harness can supply it in place of its
model, rules and hash function:

* the hash of bytes is `"#"` followed by the bytes;
* a content fact's content hash and maximum size are listed in `content`; a
  fact not listed is not content-bearing;
* the authorization rules let a user create exactly the facts `writers` pairs
  them with;
* the distribution rules are `rules`, each a share specification and a user
  query, or none to share with everyone (`Rule`). A read is admitted when a
  descendant of the proof's specification has the canonical form of a
  descendant of a rule's share specification, the rule names the reader under
  the assignment that correspondence fixes, and the rule's descendant, run
  with that assignment, binds the key to an unknown (`Rule.returns`). The default rules
  share a group's documents, its live documents, and its documents with
  their comments with the group's members, which a `Removal` revokes and a
  `Restore` of that removal gives back (`groupMembers`); a document's group's
  memberships with that group's members (`documentGroupMembers`); a
  membership's group's documents with the membership's own user
  (`memberUser`); and a user's documents not banned with the user
  (`theUser`). A proof no rule's specification matches is never admitted.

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

/-- `(g: Group, g: Group) { d: Document [ d->group: Group = g ] } => d`: a
group's documents, with the given named twice. Well formed, connected and
rooted, but its givens are not named once (`givensNamedOnce`). -/
def documentsInGroupNamedTwice : Specification :=
  spec [("g", "Group"), ("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"]] (fact "d")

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

/-- `(g: Group, u: Jinaga.User) { d: Document [ d->group: Group = g,
!E { x: Deleted [ x->document: Document = d ] } ] m: Member [ m->group: Group = g,
m->user: Jinaga.User = u ] } => d`: a group's live documents, given the
user's membership, written after them. The membership joins the user, which
the document does not, so it is a grant of the document
(`GrantCtx.grants`), and the document has a negative condition: a grant
written after what it grants (`Specification.isGrantsBefore` fails,
jinaga-spec#165 T18b). -/
def grantWrittenAfter : Specification :=
  spec [("g", "Group"), ("u", "Jinaga.User")]
    [unknown "d" "Document" [path [role "group" "Group"] "g",
       notExists [unknown "x" "Deleted" [path [role "document" "Document"] "d"]]],
     unknown "m" "Member" [path [role "group" "Group"] "g", path [role "user" "Jinaga.User"] "u"]] (fact "d")

/-- `(g: Group, u: Jinaga.User) { d: Document [ d->group: Group = g,
!E { y: Deleted [ y->document: Document = d, !E { z: Restore [
z->deleted: Deleted = y, !E { w: Redelete [ w->restore: Restore = z ] } ]
q: Member [ q->user: Jinaga.User = u, q->group: Group = g, !E { x: Revoked [
x->member: Member = q ] } ] } ] } ] } => d`: a group's documents unless
deleted, a deletion cancelled by a restore, unless redeleted, beside the
user's live membership. In the restoration's level the membership joins the
user, which the restore does not, so it is a grant of the restore, which has
a negative condition: a grant written after what it grants, in a level the
walk cuts below the top (`restorationLevels`, `Specification.isGrantsBefore`
fails, jinaga-spec#165 T18b). -/
def grantAfterInRestoration : Specification :=
  spec [("g", "Group"), ("u", "Jinaga.User")]
    [unknown "d" "Document" [path [role "group" "Group"] "g",
      notExists [unknown "y" "Deleted" [path [role "document" "Document"] "d",
        notExists [unknown "z" "Restore" [path [role "deleted" "Deleted"] "y",
            notExists [unknown "w" "Redelete" [path [role "restore" "Restore"] "z"]]],
          unknown "q" "Member" [path [role "user" "Jinaga.User"] "u", path [role "group" "Group"] "g",
            notExists [unknown "x" "Revoked" [path [role "member" "Member"] "q"]]]]]]]] (fact "d")

/-- `(g: Group, u: Jinaga.User) { d: Document [ d->group: Group = g ]
m: Member [ m->group: Group = g, m->user: Jinaga.User = u, !E { x: Hidden [
x->document: Document = d, !E { r: Restored [ r->hidden: Hidden = x,
r->member: Member = m ] } ] } ] } => m`: the user's memberships of the group
beside each document of it the member has not hidden, or has hidden and
restored. Bound as cut G checks a read, but its restored feed
`{d, m [!E {x}]}`, placed as a feed of its own, moves the hiding onto the
document, and the membership, which joins the user, is then a grant of the
document written after it (`Specification.isFeedBindable` fails of the feed,
jinaga-spec#165 T18b). -/
def feedNotBindable : Specification :=
  spec [("g", "Group"), ("u", "Jinaga.User")]
    [unknown "d" "Document" [path [role "group" "Group"] "g"],
     unknown "m" "Member" [path [role "group" "Group"] "g", path [role "user" "Jinaga.User"] "u",
       notExists [unknown "x" "Hidden" [path [role "document" "Document"] "d",
         notExists [unknown "r" "Restored" [path [role "hidden" "Hidden"] "x", path [role "member" "Member"] "m"]]]]]]
    (fact "m")

/-- `(g: Group, u: Jinaga.User) { d: Document [ d->group: Group = g,
E { a: Access [ a->document: Document = d, a->user: Jinaga.User = u,
!E { q: Revoked [ q->access: Access = a ] } ] },
!E { x: Deleted [ x->document: Document = d ] } ] } => d`: a group's live
documents the user has access to, unless revoked. The access joins the user,
which the document does not: a grant of the document, written as a positive
condition on it (`Specification.isGrantsOutside` fails, jinaga-spec#165
T18b, as `withhold-revoked-grant-on-the-match`). -/
def grantOnHost : Specification :=
  spec [("g", "Group"), ("u", "Jinaga.User")]
    [unknown "d" "Document" [path [role "group" "Group"] "g",
       exists' [unknown "a" "Access" [path [role "document" "Document"] "d", path [role "user" "Jinaga.User"] "u",
         notExists [unknown "q" "Revoked" [path [role "access" "Access"] "a"]]]],
       notExists [unknown "x" "Deleted" [path [role "document" "Document"] "d"]]]] (fact "d")

/-- `grantOnHost` with the deletion on a holder of the document inside a
second positive condition, a nested host: the document has no negative
condition of its own, but its unit does, outside the access
(`Specification.isGrantsOutside` fails, as
`withhold-revoked-grant-beside-a-nested-host`). -/
def grantBesideNestedHost : Specification :=
  spec [("g", "Group"), ("u", "Jinaga.User")]
    [unknown "d" "Document" [path [role "group" "Group"] "g",
       exists' [unknown "a" "Access" [path [role "document" "Document"] "d", path [role "user" "Jinaga.User"] "u",
         notExists [unknown "q" "Revoked" [path [role "access" "Access"] "a"]]]],
       exists' [unknown "h" "Holder" [path [role "document" "Document"] "d",
         notExists [unknown "x" "Deleted" [path [role "holder" "Holder"] "h"]]]]]] (fact "d")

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

/-- A proof whose second match joins nothing to the first:
`(g: Group, h: Group) { d: Document [ d->group: Group = g ] x: Group [ x = h ] } => d`.
It is well formed, every match has a path condition, and with `h` held it
yields every document of `g`, but its results are a product of two
components, which no endpoint accepts. -/
def disconnectedDocuments : Specification :=
  spec [("g", "Group"), ("h", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
    unknown "x" "Group" [path [] "h"]] (fact "d")

/-- `q` beside a match that joins nothing, `x: Group`: well formed, not
connected, so no proof of it is bound. -/
def besideAGroup (q : Specification) : Specification :=
  { q with matchList := q.matchList ++ [unknown "x" "Group" []] }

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

/-- `(d: Document) { x: Document [ x = d ] } => x`: the document, reached by
identity. No feed: the match walks no successor. -/
def aliasDocument : Specification :=
  spec [("d", "Document")] [unknown "x" "Document" [path [] "d"]] (fact "x")

/-- `(d: Document) { g: Group [ g = d->group: Group ] } => g`: the document's
group, reached by a predecessor walk. No feed. -/
def documentGroup : Specification :=
  spec [("d", "Document")] [unknown "g" "Group" [path [] "d" [role "group" "Group"]]] (fact "g")

/-- `(d: Document) { x: Document [ x = d ] m: Member [ m->group: Group = x->group: Group ] }
=> { doc = x mem = m }`: one feed; the document is projected, but `x` is an
alias of the given, which no rule's solution binds. -/
def aliasAndMembers : Specification :=
  spec [("d", "Document")] [unknown "x" "Document" [path [] "d"],
    unknown "m" "Member" [path [role "group" "Group"] "x" [role "group" "Group"]]]
    (.composite [.fact "doc" "x", .fact "mem" "m"])

/-- `(g: Group) { d: Document [ d->group: Group = g ] c: Comment [ c->doc: Document = d ] }
=> { doc = d comment = c }`: one feed, `[d, c]`. -/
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

/-- `(d: Document) { m: Member [ m->group: Group = d->group: Group ] } => m`:
the memberships of a document's group. -/
def documentMembers : Specification :=
  spec [("d", "Document")] [unknown "m" "Member" [path [role "group" "Group"] "d" [role "group" "Group"]]] (fact "m")

/-- `(u: Jinaga.User) { } => u`: the user. -/
def theUser : Specification := spec [("u", "Jinaga.User")] [] (fact "u")

/-- A user's documents, not banned: `(u: Jinaga.User) { d: Document [ d->owner: Jinaga.User = u,
!E { x: Ban [ x->user: Jinaga.User = u, !E { r: Unban [ r->ban: Ban = x ] } ] } ] } => d`.
A `Ban` of the user hides them, and an `Unban` of that ban gives them back.
Three feeds: the documents and the bans (excluding), the documents not banned
(filtered), and the documents, bans and unbans (restoring). -/
def ownDocuments : Specification :=
  spec [("u", "Jinaga.User")] [unknown "d" "Document" [path [role "owner" "Jinaga.User"] "u",
    notExists [unknown "x" "Ban" [path [role "user" "Jinaga.User"] "u",
      notExists [unknown "r" "Unban" [path [role "ban" "Ban"] "x"]]]]]] (fact "d")

/-- The rules every case uses unless it names its own. -/
def defaultRules : List Rule := [
  { share := documentsInGroup, user := some groupMembers },
  { share := liveDocumentsInGroup, user := some groupMembers },
  { share := documentsAndComments, user := some groupMembers },
  { share := documentMembers, user := some documentGroupMembers },
  { share := documentsOfMember, user := some memberUser },
  { share := ownDocuments, user := some theUser }]

/-- `(g: Group) { d: Document [ d->group: Group = g ] } =>
{ doc = d comments = { c: Comment [ c->doc: Document = d ] } => c }`: two
feeds, the documents and their comments, shared by two different rules. -/
def documentsWithComments : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"]]
    (.composite [.fact "doc" "d", .specification "comments"
      [unknown "c" "Comment" [path [role "doc" "Document"] "d"]] (fact "c")])

/-- `(g: Group) { d: Document [ d->group: Group = g ] a: Jinaga.User [ a = d->author: Jinaga.User ] } => a`:
the authors of a group's documents. Its one feed walks on from each document
to a predecessor, so the feed of `documentsInGroup` is a sub-feed of it
(jinaga.js's `skeletonContains`), but not equal to it. -/
def documentAuthors : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
    unknown "a" "Jinaga.User" [path [] "d" [role "author" "Jinaga.User"]]] (fact "a")

/-- A user's documents without a ban of a role `banRole`:
`(u: Jinaga.User) { d: Document [ d->owner: Jinaga.User = u, !E { x: Ban [ x->banRole: Jinaga.User = u ] } ] } => d`. -/
def unbannedBy (banRole : Name) : Specification :=
  spec [("u", "Jinaga.User")] [unknown "d" "Document" [path [role "owner" "Jinaga.User"] "u",
    notExists [unknown "x" "Ban" [path [role banRole "Jinaga.User"] "u"]]]] (fact "d")

/-- `(u: Jinaga.User) { d: Document [ d->owner: Jinaga.User = u ] x: Ban [ x->banRole: Jinaga.User = u ] } => x`:
the bans of a user who owns a document. Its feed has the canonical form of the
excluding feed of `unbannedBy banRole`. -/
def bansOfOwner (banRole : Name) : Specification :=
  spec [("u", "Jinaga.User")] [unknown "d" "Document" [path [role "owner" "Jinaga.User"] "u"],
    unknown "x" "Ban" [path [role banRole "Jinaga.User"] "u"]] (fact "x")

/-- `(g: Group, d: Document) { x: Document [ x->group: Group = g, x = d ] } => x`:
the document `d`, if it is in `g`. `x = d` is `x`'s second path condition, on
a fact the walk already knows, so it adds no fact to jinaga.js's skeleton,
only an identity edge (which jinaga.js drops, jinaga/jinaga.js#478). In the
canonical form, `x` is merged with the given `d`, and is in the tuple. -/
def aliasAfterPath : Specification :=
  spec [("g", "Group"), ("d", "Document")]
    [unknown "x" "Document" [path [role "group" "Group"] "g", path [] "d"]] (fact "x")

/-- `(p1: Company) { u1: Office [ u1->company: Company = p1, !E { u2: Ban [ u2->office: Office = p1->company: Company ] } ] } => u1`:
a bound proof whose not-exists condition compares an `Office` with a
`Company`. jinaga.js's skeleton throws on it. -/
def typeMismatch : Specification :=
  spec [("p1", "Company")] [unknown "u1" "Office" [path [role "company" "Company"] "p1",
    notExists [unknown "u2" "Ban" [path [role "office" "Office"] "p1" [role "company" "Company"]]]]] (fact "u1")

/-- `(g: Group) { x: Document [ E { c: Comment [ c->doc: Document = x, c->group: Group = g ] } ] y: Note [ y->doc: Document = x ] } => y`:
a bound proof whose feed names `x` before the walk reaches it. jinaga.js's
skeleton throws on it. -/
def labelBeforeWalk : Specification :=
  spec [("g", "Group")] [unknown "x" "Document" [exists' [unknown "c" "Comment"
      [path [role "doc" "Document"] "x", path [role "group" "Group"] "g"]]],
    unknown "y" "Note" [path [role "doc" "Document"] "x"]] (fact "y")

/-- `(g: Group) { c: Comment [ c->group: Group = g ] d: Document [ d = c->doc: Document ] } => d`:
the documents the comments in a group name, by a predecessor walk. -/
def documentsNamedInGroup : Specification :=
  spec [("g", "Group")] [unknown "c" "Comment" [path [role "group" "Group"] "g"],
    unknown "d" "Document" [path [] "c" [role "doc" "Document"]]] (fact "d")

/-- `(g: Group) { d: Document [ d->group: Group = g, E { c: Comment [ c->doc: Document = d ] } ] } => d`:
a group's documents that have a comment. Its one feed, `[d, c]`, is
`documentsAndComments`' feed, but the specification keeps the comment in a
condition. -/
def commentedDocuments : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g",
    exists' [unknown "c" "Comment" [path [role "doc" "Document"] "d"]]]] (fact "d")

/-- `(g: Group) { d: Document [ d->group: Group = g ] } => { title = d.title }`:
a group's documents, projected only as a field. -/
def documentTitles : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"]]
    (.composite [.field "title" "d" "title"])

/-- `(a: Group, b: Group) { d: Document [ d->primary: Group = a d->secondary: Group = b ] } => d`:
the documents whose primary group is `a` and secondary group `b`. Both
givens are groups, so only the correspondence tells them apart. -/
def primaryAndSecondary : Specification :=
  spec [("a", "Group"), ("b", "Group")]
    [unknown "d" "Document" [path [role "primary" "Group"] "a", path [role "secondary" "Group"] "b"]] (fact "d")

/-- `(a: Group, b: Group) { u: Jinaga.User [ u = a->owner: Jinaga.User ] } => u`:
the owner of the first group. -/
def firstOwner : Specification :=
  spec [("a", "Group"), ("b", "Group")] [unknown "u" "Jinaga.User" [path [] "a" [role "owner" "Jinaga.User"]]]
    (fact "u")

/-- `(a: Group, b: Group) { u: Jinaga.User [ u = b->owner: Jinaga.User ] } => u`:
the owner of the second group. -/
def secondOwner : Specification :=
  spec [("a", "Group"), ("b", "Group")] [unknown "u" "Jinaga.User" [path [] "b" [role "owner" "Jinaga.User"]]]
    (fact "u")

/-- `(a: Group, …) { d: Document [ d->primary: Group = a, !E { x: Flag [ x->document: Document = d,
x->group: Group = b ] } ] e: Comment [ e->doc: Document = d, e->group: Group = <commentGroup> ] } => e`:
the comments in a group on documents primary in `a` and not flagged in `b`.
jinaga.js's walk first meets `b` inside the not-exists condition and forgets
it there, so a second mention of a group is a second input of its skeleton. -/
def flaggedComments (given : List (Name × Name)) (commentGroup : Name) : Specification :=
  spec given [unknown "d" "Document" [path [role "primary" "Group"] "a",
      notExists [unknown "x" "Flag" [path [role "document" "Document"] "d", path [role "group" "Group"] "b"]]],
    unknown "e" "Comment" [path [role "doc" "Document"] "d", path [role "group" "Group"] commentGroup]] (fact "e")

/-- The rule's share specification: the comment is in `b`, the group it is shared through. -/
def commentsInB : Specification := flaggedComments [("a", "Group"), ("b", "Group")] "b"
/-- The same with a third group `c` for the comment: jinaga.js's skeleton is
the rule's, but its two inputs at `b`'s position are two different givens. -/
def commentsInC : Specification := flaggedComments [("a", "Group"), ("b", "Group"), ("c", "Group")] "c"

/-- `(g: Group) { u: Jinaga.User [ u = g->owner: Jinaga.User ] } => u`: the group's owner. -/
def groupOwner : Specification :=
  spec [("g", "Group")] [unknown "u" "Jinaga.User" [path [] "g" [role "owner" "Jinaga.User"]]] (fact "u")

/-- `(g: Group) { d: Document [ d->group: Group = g ] e: Document [ e->archive: Archive->group: Group = g ] } => e`,
and, with `identity`, `e = d` in `e`'s match too: a group's documents that
are in one of its archives. Without `e = d`, every document in one of the
group's archives, whatever its group. jinaga.js's skeletons of the two are
equal (jinaga/jinaga.js#478); the spec's are not. -/
def archivedDocuments (identity : Bool := true) : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
    unknown "e" "Document" ([path [role "archive" "Archive", role "group" "Group"] "g"] ++
      if identity then [path [] "d"] else [])] (fact "e")

/-- `(g: Group) { x: Group [ x = g ] d: Document [ d->group: Group = x ] } => d`:
a group's documents, with the group itself in the feed's tuple, as `x`. -/
def documentsBesideItsGroup : Specification :=
  spec [("g", "Group")] [unknown "x" "Group" [path [] "g"], unknown "d" "Document" [path [role "group" "Group"] "x"]]
    (fact "d")

/-- `(g: Group) { d: Document [ d->group: Group = g, !E { x: Deleted [ x->document: Document = d ] },
!E { y: Hidden [ y->document: Document = d ] } ] } => d`: a group's documents
neither deleted nor hidden, the two conditions in either order. -/
def liveVisibleDocuments (deletedFirst : Bool) : Specification :=
  let deleted := notExists [unknown "x" "Deleted" [path [role "document" "Document"] "d"]]
  let hidden := notExists [unknown "y" "Hidden" [path [role "document" "Document"] "d"]]
  spec [("g", "Group")]
    [unknown "d" "Document" ([path [role "group" "Group"] "g"] ++ if deletedFirst then [deleted, hidden] else [hidden, deleted])]
    (fact "d")

/-- `(a: Group, b: Group) { x: Group [ x = a, x = b ] d: Document [ d->group: Group = x ] } => d`:
the documents of a group that is both givens. -/
def documentsOfBoth : Specification :=
  spec [("a", "Group"), ("b", "Group")]
    [unknown "x" "Group" [path [] "a", path [] "b"], unknown "d" "Document" [path [role "group" "Group"] "x"]] (fact "d")

/-- `(g: Group) { d: Document [ d->group: Group = g, !E { b: Ban [ b->doc: Document = d ] } ] } => d`:
a group's documents not banned. -/
def unbannedDocuments : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g",
    notExists [unknown "b" "Ban" [path [role "doc" "Document"] "d"]]]] (fact "d")

/-- `(g: Group) { d: Document [ d->group: Group = g ] b: Ban [ b->doc: Document = d ] } => d`:
a group's banned documents, the ban a match where `unbannedDocuments` has a
condition. Its feed is the excluding feed of `unbannedDocuments`. -/
def bannedDocuments : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
    unknown "b" "Ban" [path [role "doc" "Document"] "d"]] (fact "d")

/-- `(g: Group) { d: Document [ d->group: Group = g ] c: Comment [ c->doc: Document = d ] } => c`:
a group's documents' comments, the comment a match where `commentedDocuments`
has a condition. -/
def commentsOfDocuments : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
    unknown "c" "Comment" [path [role "doc" "Document"] "d"]] (fact "c")

/-- `aliasAfterPath` with its two conditions in the other order:
`(g: Group, d: Document) { x: Document [ x = d, x->group: Group = g ] } => x`. -/
def aliasBeforePath : Specification :=
  spec [("g", "Group"), ("d", "Document")]
    [unknown "x" "Document" [path [] "d", path [role "group" "Group"] "g"]] (fact "x")

/-- `(a: Group, b: Group) { d: Document [ d->group: Group = a, d->group: Group = b ] } => d`:
the documents in both groups. Swapping the givens gives the same
specification. -/
def documentsInBoth : Specification :=
  spec [("a", "Group"), ("b", "Group")]
    [unknown "d" "Document" [path [role "group" "Group"] "a", path [role "group" "Group"] "b"]] (fact "d")

/-- `(g: Group, u: Jinaga.User) { d: Document [ d->group: Group = g ]
a: Author [ a->user: Jinaga.User = u, !E { x: Ban [ x->author: Author = a ] } ]
c: Comment [ c->doc: Document = d, c->author: Author = a ] } => c`: the
comments on a group's documents by the user's authors not banned; with
`authorFirst`, the author's match before the document's. The two have one
canonical form, so a rule written either way returns the same keys
(`returns_indistinguishable`). Document first, the feed that stops at the ban
holds the document and the author with nothing yet joining them, so the
specification is not connected (`isConnectedDeep`), and a proof written so is
refused (RR-1); author first, that feed is the author and the ban, and it is. -/
def commentsByAuthor (authorFirst : Bool) : Specification :=
  let document := unknown "d" "Document" [path [role "group" "Group"] "g"]
  let author := unknown "a" "Author" [path [role "user" "Jinaga.User"] "u",
    notExists [unknown "x" "Ban" [path [role "author" "Author"] "a"]]]
  spec [("g", "Group"), ("u", "Jinaga.User")]
    ((if authorFirst then [author, document] else [document, author]) ++
      [unknown "c" "Comment" [path [role "doc" "Document"] "d", path [role "author" "Author"] "a"]]) (fact "c")

/-- `(g: Group) { d: Document [ d->group: Group = g, !E { x: Deleted [
x->document: Document = d ] }, !E { y: Hidden [ y->document: Document = d ] } ] } => d`,
`y` named `second`: a group's documents neither deleted nor hidden. Named
`x`, the two sibling conditions declare one label, which `isWellFormed`
allows; renaming one of them apart is no function of names, so the two
writings may have different normal forms (jinaga-spec#104). -/
def undeletedUnhidden (second : Name) : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g",
    notExists [unknown "x" "Deleted" [path [role "document" "Document"] "d"]],
    notExists [unknown second "Hidden" [path [role "document" "Document"] "d"]]]] (fact "d")

/-- `(g: Group) { d: Document [ d->group: Group = g ]
c: Comment [ c->doc: Document = d, !E { h: Hidden [ h->comment: Comment = c ] } ]
t: Tag [ t->doc: Document = d, !E { x: Removed [ x->tag: Tag = t ] } ] } => { comment = c tag = t }`:
a group's documents' comments not hidden beside their tags not removed; with
`tagsFirst`, the tag's match before the comment's. Both orders connect every
feed, and their feeds differ: comments first, the feed that stops at the
hidden comments holds no tag; tags first, the one that stops at the removed
tags holds no comment (jinaga-spec#104). -/
def commentsAndTags (tagsFirst : Bool) : Specification :=
  let document := unknown "d" "Document" [path [role "group" "Group"] "g"]
  let comment := unknown "c" "Comment" [path [role "doc" "Document"] "d",
    notExists [unknown "h" "Hidden" [path [role "comment" "Comment"] "c"]]]
  let tag := unknown "t" "Tag" [path [role "doc" "Document"] "d",
    notExists [unknown "x" "Removed" [path [role "tag" "Tag"] "t"]]]
  spec [("g", "Group")] (document :: if tagsFirst then [tag, comment] else [comment, tag])
    (.composite [.fact "comment" "c", .fact "tag" "t"])

/-- `(g: Group) { d: Document [ E { c: Comment [ c->document: Document = d, c->document: Document->group: Group = g ] } ] } => d`:
a group's documents that have a comment in the group, `d` reached only through
the existential condition, with no path condition of its own. -/
def documentsCommentedInGroup : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [exists' [unknown "c" "Comment"
      [path [role "document" "Document"] "d", path [role "document" "Document", role "group" "Group"] "g"]]]] (fact "d")

/-- `(g: Group, u: Jinaga.User) { d: Document [ d->group: Group = g ]
a: Author [ a->user: Jinaga.User = u, !E { x: Ban [ x->author: Author = a ] } ] } => d`:
a group's documents beside a user's authors not banned. Nothing joins a
document to an author, so in either order the feed of both is a product.
Cut at what each condition depends on (jinaga-spec#165 T15), the ban's feed
holds only the author and the ban, and is joined; the rule keeps it and
drops the product (`Rule.feeds`). -/
def documentsBesideAuthors : Specification :=
  spec [("g", "Group"), ("u", "Jinaga.User")]
    [unknown "d" "Document" [path [role "group" "Group"] "g"],
     unknown "a" "Author" [path [role "user" "Jinaga.User"] "u",
       notExists [unknown "x" "Ban" [path [role "author" "Author"] "a"]]]] (fact "d")

/-- `(g: Group, u: Jinaga.User) { d: Document [ d->group: Group = g ],
a: Author [ a->user: Jinaga.User = u, !E { x: Hide [ x->author: Author = a,
x->document: Document = d ] } ] } => d`: a group's documents beside a user's
authors who have not hidden them. Placed onto its givens it is well formed,
connected and rooted, and so is each of its feeds, but the feed that carries the
hiding as a filter joins the document and the author only through that filter:
its path conditions alone leave it a product (`isJoined`). -/
def documentsBesideUnhidingAuthors : Specification :=
  spec [("g", "Group"), ("u", "Jinaga.User")]
    [unknown "d" "Document" [path [role "group" "Group"] "g"],
     unknown "a" "Author" [path [role "user" "Jinaga.User"] "u",
       notExists [unknown "x" "Hide" [path [role "author" "Author"] "a", path [role "document" "Document"] "d"]]]] (fact "d")

/-- A group's documents beside a user's authors' comments not hidden from the
document and not retracted, each author credited on the document: the
shape of team alerts (jinaga-spec#165 T14, example 2). Placed onto its givens
it is well formed, connected and rooted, but the retraction's feed holds the
document and the comment without the credit that joins them, so it is a
product (`isJoined`). -/
def commentsBesideCredits : Specification :=
  spec [("g", "Group"), ("u", "Jinaga.User")]
    [unknown "d" "Document" [path [role "group" "Group"] "g"],
     unknown "a" "Author" [path [role "user" "Jinaga.User"] "u"],
     unknown "z" "Credit" [path [role "author" "Author"] "a", path [role "document" "Document"] "d"],
     unknown "c" "Comment" [path [role "author" "Author"] "a",
       notExists [unknown "x" "Hide" [path [role "comment" "Comment"] "c", path [role "document" "Document"] "d"]],
       notExists [unknown "y" "Retraction" [path [role "comment" "Comment"] "c"]]]] (fact "d")

/-- `(g: Group) { d: Document [ d->group: Group = g ] } => { group = g }`: a
group's documents, projecting only the group. -/
def documentsProjectingGroup : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"]] (.composite [.fact "group" "g"])

/-- `(g: Group) { u: Jinaga.User [ E { m: Member [ m->group: Group = g,
m->user: Jinaga.User = u ] } ] } => u`: the users with a membership of the
group, `u` reached only through the existential condition. As a user query it
is not bound (`Rule.userBound`), and would name nobody. -/
def membersWithoutAPath : Specification :=
  spec [("g", "Group")] [unknown "u" "Jinaga.User" [exists' [unknown "m" "Member"
    [path [role "group" "Group"] "g", path [role "user" "Jinaga.User"] "u"]]]] (fact "u")

/-- `lopsided m`: under a given folder `g`, `m` subfolders, the `i`th with
`i` subfolders of its own, all of one type, each match joined to its parent
by a path condition: `(g: Folder) { c1: Folder [c1->parent: Folder = g]
c1_1: Folder [c1_1->parent: Folder = c1] c2: Folder [c2->parent: Folder = g]
c2_1: … } => c1`. No match has a negative condition, so the rule has one
writing (bound 1), but its leaves tie with no symmetry across their parents,
so naming the unknowns canonically branches on every tie
(jinaga-spec#104's cost table). -/
def lopsided (m : Nat) : Specification :=
  spec [("g", "Folder")] ((List.range m).flatMap fun i =>
    unknown s!"c{i + 1}" "Folder" [path [role "parent" "Folder"] "g"] ::
      (List.range (i + 1)).map fun j => unknown s!"c{i + 1}_{j + 1}" "Folder" [path [role "parent" "Folder"] s!"c{i + 1}"])
    (fact "c1")

/-- The kinds of mark that take a document out of `unmarkedDocuments`. -/
def markTypes : List String :=
  ["Deleted", "Archived", "Hidden", "Locked", "Flagged", "Expired", "Retracted", "Superseded"]

/-- `(g: Group) { d: Document [ d->group: Group = g, !E { x1: Deleted [
x1->document: Document = d ] }, …, !E { x8: Superseded [ … ] } ] } => d`: a
group's documents with none of eight marks. Eight negative conditions on one
match: 9 feeds and 9 established feeds, cut at what each condition depends
on (`load-eight-negatives`), which a loader builds once (jinaga-spec#134). -/
def unmarkedDocuments : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" (path [role "group" "Group"] "g" ::
    (markTypes.zipIdx.map fun (t, i) => notExists [unknown s!"x{i + 1}" t [path [role "document" "Document"] "d"]]))] (fact "d")

structure ContentCase where
  name : String
  description : String
  source : String
  /-- Content key, content hash, maximum size in characters. -/
  content : List (FactId × Hash × Nat)
  writers : List (User × FactId)
  /-- The distribution rules. -/
  rules : List Rule := defaultRules
  /-- The specification every read's proof runs. -/
  spec : Specification := documentsInGroup
  steps : List ContentStep
  /-- Labels of the mutants (`ContentMutants.lean`) this case must catch. -/
  catches : List String
  /-- The rules written another way: the same answers, the same Relevant(u, G).
  Checked by the generator (`contentRewriteHolds`), not proved. -/
  rewritten : List Rule := []
  /-- Fact reads (`Replicator.readFacts`) of `spec`, on the store the steps
  end with, each by a user or an anonymous reader (`none`). -/
  factReads : List (Option User × List FactId) := []

def ContentCase.policy (c : ContentCase) : Policy where
  hash b := "#" ++ b
  contentHash f := (c.content.find? (·.1 == f.id)).map (·.2.1)
  fits f b := (c.content.find? (·.1 == f.id)).any (b.length ≤ ·.2.2)
  mayCreate u _ f := c.writers.contains (u, f.id)
  rules := c.rules

namespace ContentCases

def alice : User := 100
def mallory : User := 101
def eve : User := 102

def groupA : Fact := { id := 1, type := "Group", predecessors := [] }
def groupB : Fact := { id := 2, type := "Group", predecessors := [] }
/-- Alice's plan, in group A. -/
def plan : Fact := { id := 10, type := "Document", predecessors := [("group", 1)] }
/-- A document in group B with the plan's id: a collision, or a forgery. -/
def planInB : Fact := { id := 10, type := "Document", predecessors := [("group", 2)] }
/-- Mallory's document in group B, naming the same content hash as `plan`. -/
def spoof : Fact := { id := 11, type := "Document", predecessors := [("group", 2)] }
/-- A document in group A whose maximum size is four characters. -/
def notes : Fact := { id := 12, type := "Document", predecessors := [("group", 1)] }
/-- The plan, deleted. -/
def planDeleted : Fact := { id := 30, type := "Deleted", predecessors := [("document", 10)] }
/-- A fact of a type that is not content-bearing. -/
def comment : Fact := { id := 20, type := "Comment", predecessors := [("document", 10)] }

/-- A tombstone of the plan: a fact of a type no rule's specification names. -/
def planTombstone : Fact := { id := 33, type := "Tombstone", predecessors := [("document", 10)] }

def content : List (FactId × Hash × Nat) :=
  [(10, "#plan", 100), (11, "#plan", 100), (12, "#notes!", 4), (13, "#minutes", 100), (14, "#memo", 100),
    (19, "#rev", 100), (21, "#note", 100)]
def writers : List (User × FactId) :=
  [(alice, 10), (alice, 12), (alice, 13), (alice, 14), (alice, 19), (alice, 20), (alice, 21), (mallory, 11)]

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

/-- Alice's memo, which she owns; a ban of Alice; that ban undone; and a
second ban. -/
def memo : Fact := { id := 14, type := "Document", predecessors := [("owner", alice)] }
def aliceBanned : Fact := { id := 50, type := "Ban", predecessors := [("user", alice)] }
def aliceUnbanned : Fact := { id := 51, type := "Unban", predecessors := [("ban", 50)] }
def aliceBannedAgain : Fact := { id := 52, type := "Ban", predecessors := [("user", alice)] }
/-- Mallory's comment in group B, naming Alice's plan from group A. -/
def malloryComment : Fact := { id := 22, type := "Comment", predecessors := [("group", 2), ("doc", 10)] }

/-- Group 4, owned by Alice, and group 5, owned by Mallory; a document whose
primary group is 4 and secondary 5; an archive of group 4; and two documents
in it, one of group 4 and one of group 5. -/
def ownedA : Fact := { id := 4, type := "Group", predecessors := [("owner", alice)] }
def ownedB : Fact := { id := 5, type := "Group", predecessors := [("owner", mallory)] }
def shared : Fact := { id := 15, type := "Document", predecessors := [("primary", 4), ("secondary", 5)] }
def archiveA : Fact := { id := 6, type := "Archive", predecessors := [("group", 4)] }
def report : Fact := { id := 16, type := "Document", predecessors := [("group", 4), ("archive", 6)] }
def stray : Fact := { id := 17, type := "Document", predecessors := [("group", 5), ("archive", 6)] }
/-- Group 8, owned by Mallory; a document primary in group 5; a comment on it
in group 8, Mallory's, and one in group 4, Alice's. -/
def ownedC : Fact := { id := 8, type := "Group", predecessors := [("owner", mallory)] }
def primaryInB : Fact := { id := 18, type := "Document", predecessors := [("primary", 5)] }
def commentInC : Fact := { id := 25, type := "Comment", predecessors := [("doc", 18), ("group", 8)] }
def commentInA : Fact := { id := 26, type := "Comment", predecessors := [("doc", 18), ("group", 4)] }
def twiceFacts : List Fact := [ownedA, ownedB, ownedC, primaryInB, commentInC, commentInA]
/-- The owned groups and their documents, saved as one batch. -/
def ownedFacts : List Fact := [ownedA, ownedB, shared, archiveA, report, stray]

/-- Alice as an author, and her reply to the plan. -/
def aliceAuthor : Fact := { id := 9, type := "Author", predecessors := [("user", alice)] }
def reply : Fact := { id := 27, type := "Comment", predecessors := [("doc", 10), ("author", 9)] }

/-- A ban of the plan; a revision of the plan, whose prior is the plan. -/
def planBanned : Fact := { id := 31, type := "Ban", predecessors := [("doc", 10)] }
def revision : Fact := { id := 19, type := "Document", predecessors := [("group", 1), ("prior", 10)] }
/-- A document primary in group 5 and secondary in group 4, Mallory's. -/
def reversed : Fact := { id := 24, type := "Document", predecessors := [("primary", 5), ("secondary", 4)] }
/-- A document in both owned groups. -/
def linkedDoc : Fact := { id := 23, type := "Document", predecessors := [("group", 4), ("group", 5)] }

/-- The store every case starts from. -/
def initialFacts : List Fact := [user alice, user mallory, user eve, groupA, groupB, aliceInA, malloryInB]
/-- The store every case starts from, saved as one batch. -/
def initial : List ContentStep := [saveAll initialFacts]
def write (u : Option User) (key : FactId) (o : Bytes) : ContentStep := .event (.write u key o)

/-- Alice's plan saved and uploaded. -/
def planStored : List ContentStep := [save plan, write alice 10 "plan"]

/-- The content keys and writers of the owned groups' documents, with the
others. -/
def owned : List (FactId × Hash × Nat) :=
  content ++ [(15, "#shared", 100), (16, "#report", 100), (17, "#stray", 100), (23, "#linked", 100), (24, "#reversed", 100),
    (25, "#c", 100), (26, "#a", 100)]
def ownedWriters : List (User × FactId) :=
  writers ++ [(alice, 15), (alice, 16), (mallory, 17), (alice, 23), (mallory, 24), (mallory, 25), (alice, 26)]

def make (name description source : String) (steps : List ContentStep) (catches : List String := [])
    (spec : Specification := documentsInGroup) (rules : List Rule := defaultRules) : ContentCase :=
  { name, description, source, content, writers, spec, rules, steps := initial ++ steps, catches }

end ContentCases

open ContentCases in
def contentCases : List ContentCase := [
  make "upload-then-read"
    "Before the upload an admitted reader gets 404 not_uploaded; the upload is stored; a repeat is accepted and changes nothing; then the reader gets the bytes."
    "RW-8, RR-7, SEC-1"
    [save plan, .read alice 10 [1], write alice 10 "plan", write alice 10 "plan", .read alice 10 [1]],
  make "no-token"
    "Without a valid token an upload is answered 401, and nothing is stored: Alice, admitted, then gets 404 not_uploaded. Writes stay authenticated; a read without one is anonymous (jinaga-spec#118, `anonymous-not-shared`)."
    "RW-1, jinaga-spec#118"
    [save plan, write none 10 "plan", .read alice 10 [1]],
  make "anonymous-not-shared"
    "The rules share a group's documents only with its members, each through a user query. A read with no user is anonymous, and a rule with a user query never names it: refused with 401 and the challenge `WWW-Authenticate: Bearer`, since a token is what it lacks, and not held, since no save can make such a rule name it (`denied_final`). Alice, a member, still gets the plan; Eve, a user no rule names, is refused with 403. A replicator that reads the anonymous reader as some fixed user, Alice, or lets a user query admit it, serves the plan (jinaga-spec#118)."
    "jinaga-spec#118, RR-5, RR-6"
    (planStored ++ [.read none 10 [1], hold none 10 [1] 1, .tick, .read alice 10 [1], .read eve 10 [1]])
    ["read_returned: a rule with a user query names an anonymous reader",
     "read_returned: read an anonymous reader as Alice",
     "Holding.run_valid: hold an anonymous read that only a rule with a user query matches",
     "read_unauthenticated: refuse an anonymous read 403",
     "read_forbidden: refuse a user 401"],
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
  make "tombstone-outside-the-rules"
    "A `Tombstone` names the plan. No rule's specification names a tombstone, so it is no fact the rules give any reader, and it changes no answer: Alice reads the plan as before (T6, `admits_local`). A store that hides tombstoned content tells her that the tombstone exists."
    "jinaga-spec#92"
    [save plan, write alice 10 "plan", .read alice 10 [1], save planTombstone, .read alice 10 [1]]
    ["admits_local: refuse the content of a fact a `Tombstone` names"],
  make "removal-of-another-member"
    "Eve joins group A, and her membership is removed. The removal is of a type the rules' user queries read, but it is in no tuple of a feed a rule shares with Alice, and the rules name Alice as before: it is outside Relevant(Alice, G), and her read of the plan is answered as before (T6, `admits_local`). A store that refuses a group's readers while any member's removal stands tells Alice that Eve was removed."
    "jinaga-spec#92"
    [save plan, write alice 10 "plan", save eveInA, .read alice 10 [1], save eveRemoved, .read alice 10 [1]]
    ["admits_local: refuse every reader while another user's membership is removed"],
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
    "Eve's proof is the specification of the rule for a group's documents, and the rule's solution for group A binds the plan, but the rule's user query, run with group A, does not name her: 403."
    "RR-3, T4"
    (planStored ++ [.read eve 10 [1]])
    ["read_returned: admit every read", "read_returned: skip the user query"],
  make "proof-does-not-yield"
    "The rule for a group's documents names Mallory for group B, but its solution for group B does not bind the plan, which is in group A: 403."
    "RR-4, T4"
    (planStored ++ [.read mallory 10 [2]])
    ["read_returned: no check that the rule's solution binds the key"],
  make "no-existence-leak"
    "To a reader the rules do not admit, a stored object and a missing one get the same 403."
    "RR-5, SEC-5"
    (planStored ++ [save notes, .read eve 10 [1], .read eve 12 [1]])
    ["SEC-5: answer 404 before checking the proof"],
  make "child-specification-yields"
    "Alice's proof reaches the plan through a child specification of its group, as a client's nested query does. The child, with its parent's matches, has the canonical form of the rule for a group's documents, and that rule's solution binds the plan, so she gets the bytes; Eve, who is not a member, gets 403; for group B the rule's solution does not bind the plan."
    "RR-4, CR-1"
    (planStored ++ [.read alice 10 [1], .read eve 10 [1], .read mallory 10 [2]])
    ["read_admitted: match the proof's specification only, not its child specifications"]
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
    "The proof's specification is well formed, and every match has a path condition, but it is not connected: its second match, `x: Group [x = h]`, joins nothing to the first, `d: Document [d->group: Group = g]`. With groups A and B it yields the plan, yet the proof is refused with 400, as every endpoint that takes a specification refuses a disconnected one."
    "RR-1"
    (planStored ++ [.read alice 10 [1, 2]])
    ["RR-1: skip the connectedness check"]
    disconnectedDocuments,
  make "product-feed-proof"
    "The proof's specification, a group's documents beside a user's authors' comments, is well formed, connected and rooted, placed onto its givens or not. But the feed of the comments' retractions holds the document and the comment without the credit that joins them: a product, which no rule establishes (`Rule.feeds`). The proof is refused with 400 (`Proof.bound`, jinaga-spec#165 T15b). That feed, placed as a feed of its own, is not connected either, so the feed endpoint would refuse it too (`Specification.isFeedBindable`): a mutant that skips the joined check is still refused here, and `joined-through-negation-proof` catches it."
    "RR-1, jinaga-spec#165"
    (planStored ++ [.read alice 10 [1, alice]])
    (spec := commentsBesideCredits),
  make "joined-through-negation-proof"
    "The proof's specification, a group's documents beside a user's authors who have not hidden them (`documentsBesideUnhidingAuthors`), is well formed, connected and rooted, placed onto its givens or not, and so is each of its feeds. But the feed that carries the hiding joins the document and the author only through the hiding's filter: its path conditions alone leave it a product, which no rule establishes (`isJoined`). The proof is refused with 400 (`Proof.bound`, jinaga-spec#165 T15b, T18b)."
    "RR-1, jinaga-spec#165"
    (planStored ++ [.read alice 10 [1, alice]])
    ["RR-1: skip the check that every feed of the placed read is joined"]
    documentsBesideUnhidingAuthors,
  make "grant-written-after-proof"
    "The proof's specification, a group's live documents given the user's membership of the group, written after them (`grantWrittenAfter`), is well formed, connected and rooted, and every feed of it is joined. But the membership joins the user, which the document does not: it is a grant of the document, and the document has a negative condition. Cut G holds a host's grants in the walk's own states, and the walk has not reached a grant written after its host, so the proof is refused with 400 (`Proof.bound`, `Specification.isGrantsBefore`, jinaga-spec#165 T18b). For the developer: write a grant before what it grants. Written membership first, the read is bound."
    "RR-1, jinaga-spec#165"
    (planStored ++ [.read alice 10 [1, alice]])
    ["RR-1: skip the check that a grant is written before what it grants"]
    grantWrittenAfter,
  make "feed-not-bindable-proof"
    "The proof's specification, the user's memberships of a group beside each of its documents the member has not hidden, or has hidden and restored (`feedNotBindable`), passes every check the feed endpoint makes of a feed: well formed, connected, rooted, every feed of cut G joined, and no grant written after what it grants. But one of its feeds does not: the restored feed, the membership with the document's hiding as a filter, placed as a feed of its own, moves the hiding onto the document, and the membership, which joins the user and does not need the document there, is a grant of the document written after it. The feed endpoint would refuse that feed with 400, so the read is refused with 400 too (`Proof.bound`, `Specification.isBindable`, jinaga-spec#165 T18b), and a bound read never has a feed the endpoint refuses (`Replicator.feed_of_bound`)."
    "RR-1, jinaga-spec#165"
    (planStored ++ [.read alice 10 [1, alice]])
    ["RR-1: skip the check that every feed passes the feed endpoint's check"]
    feedNotBindable,
  make "grant-on-host-proof"
    "The proof's specification, a group's live documents the user has access to, unless revoked (`grantOnHost`), writes the access, a grant of the document, as a positive condition on it. The feed of the deletion and the access's own would guard each other, and a replica would not converge, so the proof is refused with 400 (`Proof.bound`, `Specification.isGrantsOutside`, jinaga-spec#165 T18b). For the developer: write a grant as a match of its own, before what it grants."
    "RR-1, jinaga-spec#165"
    (planStored ++ [.read alice 10 [1, alice]])
    ["RR-1: skip the check that no grant is written as a condition on its host"]
    grantOnHost,
  make "rule-grant-written-after"
    "The rule shares, with everyone, a group's live documents given the user's membership, written after them (`grantWrittenAfter`). A loader refuses the policy, naming the rule (`refusal` `grantAfter`, `Rule.check`, jinaga-spec#165 T18b): write a grant before what it grants. Run all the same, Alice's proof, a group's documents, has another canonical form: 403."
    "jinaga-spec#165"
    (planStored ++ [.read alice 10 [1]])
    [] documentsInGroup [{ share := grantWrittenAfter, user := none }],
  make "grant-beside-nested-host-proof"
    "The proof's specification, a group's documents the user has access to, unless revoked, with a holder not deleted (`grantBesideNestedHost`), writes the access, a grant of the document, as a positive condition on it, beside the holder's positive condition, which carries a negative condition of its own. The document has none, but its unit does, outside the access, so the holder's deletion and the access's revocation would guard each other as in `grant-on-host-proof`. The proof is refused with 400 (`Proof.bound`, `Specification.isGrantsOutside`, jinaga-spec#165 T18b)."
    "RR-1, jinaga-spec#165"
    (planStored ++ [.read alice 10 [1, alice]])
    ["RR-1: skip the check that no grant is written as a condition on its host"]
    grantBesideNestedHost,
  make "rule-grant-beside-nested-host"
    "The rule shares, with everyone, a group's documents the user has access to, unless revoked, with a holder not deleted (`grantBesideNestedHost`). A loader refuses the policy, naming the rule (`refusal` `grantInside`, `Rule.check`, jinaga-spec#165 T18b). Run all the same, Alice's proof, a group's documents, has another canonical form: 403."
    "jinaga-spec#165"
    (planStored ++ [.read alice 10 [1]])
    [] documentsInGroup [{ share := grantBesideNestedHost, user := none }],
  make "rule-grant-on-host"
    "The rule shares, with everyone, a group's live documents the user has access to, unless revoked, the access a positive condition (`grantOnHost`). A loader refuses the policy, naming the rule (`refusal` `grantInside`, `Rule.check`, jinaga-spec#165 T18b): write a grant as a match of its own. Run all the same, Alice's proof, a group's documents, has another canonical form: 403."
    "jinaga-spec#165"
    (planStored ++ [.read alice 10 [1]])
    [] documentsInGroup [{ share := grantOnHost, user := none }],
  make "grant-after-in-restoration-proof"
    "The proof's specification, a group's documents unless deleted, a deletion cancelled by a restore unless redeleted, beside the user's live membership (`grantAfterInRestoration`), writes the membership after the restore in the restoration's level. The membership joins the user, which the restore does not, so it is a grant of the restore, written after it, in a level the walk cuts below the top (`restorationLevels`). The proof is refused with 400 (`Proof.bound`, `Specification.isGrantsBefore`, jinaga-spec#165 T18b). For the developer: write a grant before what it grants, at every depth."
    "RR-1, jinaga-spec#165"
    (planStored ++ [.read alice 10 [1, alice]])
    ["RR-1: skip the check that a grant is written before what it grants"]
    grantAfterInRestoration,
  make "rule-grant-after-in-restoration"
    "The rule shares, with everyone, a group's documents unless deleted, a deletion cancelled by a restore unless redeleted, beside the user's live membership, written after the restore in the restoration's level (`grantAfterInRestoration`). A loader refuses the policy, naming the rule (`refusal` `grantAfter`, `Rule.check`, `restorationLevels`, jinaga-spec#165 T18b). Run all the same, Alice's proof, a group's documents, has another canonical form: 403."
    "jinaga-spec#165"
    (planStored ++ [.read alice 10 [1]])
    [] documentsInGroup [{ share := grantAfterInRestoration, user := none }],
  make "user-query-with-a-product-feed"
    "The rule shares a group's documents beside a user's authors' comments (`commentsBesideCredits`) with the users its user query, the same specification, names. Cut into feeds, the user query would have a product feed (`product-feed-proof`), but a user query is run as written (`Proof.confirms`), never cut into feeds, so the loader asks it only to be well formed, connected and rooted (`Specification.isRunnable`, `Rule.userBound`): the policy loads (`refusal` null). Alice's proof, a group's documents, has another canonical form than the rule's: 403."
    "RR-1, jinaga-spec#165"
    (planStored ++ [.read alice 10 [1]])
    [] documentsInGroup [{ share := commentsBesideCredits, user := some commentsBesideCredits }],
  make "given-and-unknown-projected"
    "The proof projects the group, a given, and the document, an unknown, and has the canonical form of the rule for a group's documents. The rule's solution binds the plan to `d`, so Alice gets the bytes. It binds the group to no unknown: a given is not returned, projected or not, so 403."
    "RR-4, T4, jinaga-spec#88"
    (planStored ++ [.read alice 10 [1], .read alice 1 [1]])
    ["read_returned: bind the key to a given too"]
    groupAndDocument,
  make "pinned-match-keeps-conditions"
    "The proof's document match also asks that the document is not deleted, as the rule for a group's live documents does. The rule's solution applies that condition: Alice gets the bytes until the plan is deleted, then 403."
    "RR-4, T4"
    (planStored ++ [.read alice 10 [1], save planDeleted, .read alice 10 [1]])
    ["read_returned: drop the rule's conditions when binding the key"]
    liveDocumentsInGroup,
  make "given-not-held"
    "The proof, the rule's own specification, binds its Group given to the plan, a Document. The store does not hold it as a Group, so the rule's specification is not run, though a solution of its matches binds `d` to the plan: the walk from the given reads its predecessors, not its type. 403."
    "RR-4"
    (planStored ++ [.read alice 10 [10]])
    ["admits_iff: skip the check that the rule's givens are held"]
    documentsBesideGroup [{ share := documentsBesideGroup, user := none }],
  make "user-query-not-bound"
    "The rule shares a group's documents with its members, but its user query also matches `x: Group`, joined to nothing: well formed, not connected, so not bound. Run all the same, it yields Alice, a member of group A. A user query that is not bound names no one: 403 for Alice. A loader refuses the policy (`refusal` `userNotBound`, jinaga-spec#101)."
    "RR-3, jinaga-spec#94"
    (planStored ++ [.read alice 10 [1]])
    ["admits_iff: run a rule's user query without checking it is bound"]
    documentsInGroup [{ share := documentsInGroup, user := some (besideAGroup groupMembers) }],
  make "rule-without-connected-order"
    "The rule shares, with everyone, a group's documents beside a user's authors not banned. Nothing joins a document to an author, so in either order the feed of both is a product: until jinaga-spec#165 T15 the rule had no writing that connected every feed, and a loader refused the policy as not connectable. Cut at what each condition depends on, the ban's feed holds only the author and the ban, joined, and the rule keeps it, dropping the product (`Rule.feeds`). The share is well formed and rooted, so the policy loads (`refusal` null, `Rule.check`). The content read matches rules by their canonical forms, and Alice's proof, a group's documents, has another: 403."
    "T6, jinaga-spec#104"
    (planStored ++ [.read alice 10 [1]])
    [] documentsInGroup [{ share := documentsBesideAuthors, user := none }],
  make "rule-declares-reserved-label"
    "The rule shares a group's documents with its members, and names the document `__f`, the label the replicator pins the content fact to. Labels aside it is the proof's specification, so the canonical forms are equal and the proof is bound, but the rule's key specification is not well formed, and is not run: 403 for Alice, a member. A loader refuses the policy, naming the rule (`refusal` `notWellFormed`, `Rule.check`, jinaga-spec#101)."
    "RR-4, jinaga-spec#94"
    (planStored ++ [.read alice 10 [1]])
    ["admits_iff: run a rule's key specification without checking it is well formed"]
    documentsInGroup [{ share := declaresPinLabel, user := some groupMembers }],
  make "rule-match-without-a-path"
    "The rule shares, with the group's members, a group's documents that have a comment in the group, `(g: Group) { d: Document [E { c: Comment [c->document: Document = d, c->document: Document->group: Group = g] }] } => d`: `d` has no path condition, only the existential condition reaches it. A loader refuses the policy, naming the rule (`refusal` `notRooted`, `Rule.check`, jinaga-spec#101), as jinaga.js refuses the rule when it loads it. Run all the same, the rule has no feeds, and Alice's proof, a group's documents, has another canonical form: 403."
    "jinaga-spec#101"
    (planStored ++ [.read alice 10 [1]])
    [] documentsInGroup [{ share := documentsCommentedInGroup, user := some groupMembers }],
  make "rule-user-query-without-a-path"
    "The rule shares a group's documents with the users who have a membership of the group, its user query written `(g: Group) { u: Jinaga.User [E { m: Member [m->group: Group = g, m->user: Jinaga.User = u] }] } => u`: `u` has no path condition. A query `Proof.bound` refuses counts for nothing (`Rule.names`), so the rule names nobody: a loader refuses the policy, naming the rule (`refusal` `userNotBound`, `Rule.check`, jinaga-spec#101), as jinaga.js refuses the rule when it loads it. Run all the same, Alice, a member, is refused: 403."
    "jinaga-spec#101"
    (planStored ++ [.read alice 10 [1]])
    [] documentsInGroup [{ share := documentsInGroup, user := some membersWithoutAPath }],
  make "rule-lopsided-tree"
    "The rule shares, with everyone, a lopsided tree of folders under a given folder: four subfolders, the first with one subfolder of its own, the second with two, the third with three and the fourth with four, all of one type (`lopsided 4`). It is well formed and rooted, has no user query, and has one writing (bound 1). Its unknowns tie in ways no symmetry resolves, and the fuelled search of jinaga-spec#104 took more than 10,000 steps to name them, so a loader refused it. Canonical labelling (jinaga-spec#114) refines the tree's colours until the parents differ by how many subfolders they have, and reaches one leaf: the policy loads (`refusal` null)."
    "jinaga-spec#101, jinaga-spec#104"
    planStored
    [] documentsInGroup [{ share := lopsided 4, user := none }],
  make "rule-with-eight-marks"
    "The rule shares, with the group's members, a group's documents with none of eight marks: one match with eight negative conditions, `(g: Group) { d: Document [d->group: Group = g, !E { x1: Deleted [x1->document: Document = d] }, …, !E { x8: Superseded [x8->document: Document = d] }] } => d`. Cut at what each condition depends on it has 9 feeds and 9 established feeds (`load-eight-negatives`; cut as written, of every writing, it had 6930 and 1025 before jinaga-spec#165 T15), and the loader refuses no rule for its size (jinaga-spec#113, jinaga-spec#134): the policy's complexity is its author's choice, paid once at load, and it bounds what a request costs. The policy loads (`refusal` null). Alice's proof, a group's documents, has another canonical form: 403."
    "jinaga-spec#101, jinaga-spec#104, jinaga-spec#134"
    (planStored ++ [.read alice 10 [1]])
    [] documentsInGroup [{ share := unmarkedDocuments, user := some groupMembers }],
  { make "rule-feed-not-joined"
    "The rule shares, with everyone, the comments on a group's documents by a user's authors not banned, its document match written before its author match. In that order the feed that stops at the ban holds a document and an author with nothing joining them, so the rule's specification, as feeds, is not connected. Alice's proof writes the author first: the same canonical form, connected in that order, and bound. The content read evaluates the rule's specification and never serves it as feeds, and the order of its matches is not part of its meaning, so the rule returns her reply to the plan, as it does written author first: 200. Her fact read of the same proof is not in this vector: since cut G (jinaga-spec#165 T18b) it is refused. The document and the author each join a given the other does not, a pure product, so the match written first is the grant (`GrantCtx.grants`), and the rule written document first cuts other feeds than the proof written author first; the rule written author first serves it. Before T18b the rule's feeds did not depend on that order up to keys (`Specification.feedsBy_reorders`, of the dependent cut), and the fact read was served under both writings."
    "RR-4, jinaga-spec#94"
    (planStored ++ [saveAll [aliceAuthor, reply], write alice 27 "reply", .read alice 27 [1, alice]])
    ["returns_indistinguishable: refuse a rule's key specification whose feeds, in the order written, are not joined"]
    (commentsByAuthor true) [{ share := commentsByAuthor false, user := none }]
    with content := content ++ [(27, "#reply", 100)], writers := writers ++ [(alice, 27)] },
  { make "rule-reuses-a-label"
    "The rule shares a group's documents neither deleted nor hidden, its two negative conditions each declaring a label named `x`, which well-formedness allows. Written with the second named `y` (`rewritten`), it is the same rule, but no renaming of names takes one writing to the other, so their normal forms differ (`normalForm`): `normalize_rewrites` covers renamings that are functions of names. Their feeds are the same up to those names all the same: Alice's fact read of a group's documents is served under both, and Relevant(u, G) is the same (`relevant`)."
    "jinaga-spec#104"
    (planStored ++ [.read alice 10 [1]])
    [] (undeletedUnhidden "x") [{ share := undeletedUnhidden "x", user := none }]
    with rewritten := [{ share := undeletedUnhidden "y", user := none }], factReads := [(alice, [1])] },
  make "content-fact-as-given"
    "`(d: Document) { } => d` with `d` bound to the plan names the plan, and a rule with the same share specification names the members of the plan's group. Its solutions bind no unknown, so they return nothing: 403 for Alice, a member, and for Eve. A rule that means to share a given's content matches it (`alias-shares-a-given`)."
    "RR-4, T4, jinaga-spec#88"
    (planStored ++ [.read alice 10 [10], .read eve 10 [10]])
    [] theDocument [{ share := theDocument, user := some documentGroupMembers }],
  make "alias-shares-a-given"
    "`(d: Document) { x: Document [x = d] } => x`, under a rule with the same share specification shared with the members of the document's group. The rule matches the given as the unknown `x`, so its solution returns the plan: Alice, a member, gets the bytes; Eve gets 403. The specification has no feeds: content is decided by whole specifications."
    "RR-3, RR-4, T7, jinaga-spec#88"
    (planStored ++ [.read alice 10 [10], .read eve 10 [10]])
    [] aliasDocument [{ share := aliasDocument, user := some documentGroupMembers }],
  make "alias-without-feeds"
    "`(d: Document) { x: Document [x = d] } => x` reaches the plan by identity. No rule's share specification has its canonical form, so no rule returns anything through it: 403 for Alice, a member of the plan's group, and for Eve. Production admitted it (jinaga/jinaga-server#280): with no feeds the distribution check was vacuous, and the plan was confirmed at any projected label."
    "RR-3, RR-4, jinaga-spec#88"
    (planStored ++ [.read alice 10 [10], .read eve 10 [10]])
    [] aliasDocument,
  make "predecessor-without-feeds"
    "`(d: Document) { g: Group [g = d->group: Group] } => g` reaches the plan's group by a predecessor walk. Its result includes the group, but no rule's share specification has its canonical form, so it is refused, for Alice and for Eve: 403. There is no vacuous success."
    "RR-3, jinaga-spec#88"
    (planStored ++ [.read alice 1 [10], .read eve 1 [10]])
    [] documentGroup,
  make "alias-of-a-given"
    "`(d: Document) { x: Document [x = d] m: Member [m->group: Group = x->group: Group] } => { doc = x mem = m }` projects the plan, as `x`, an alias of the given. The rule sharing a document's group's memberships names Alice, but its canonical form has no `x` in its tuple, so it is not the proof's; and its solutions bind only memberships: 403 for Alice, and for Eve."
    "RR-4, T4, jinaga-spec#88"
    (planStored ++ [.read alice 10 [10], .read eve 10 [10]])
    [] aliasAndMembers,
  make "key-at-an-earlier-unknown"
    "`(g: Group) { d: Document [d->group: Group = g] c: Comment [c->doc: Document = d] } => { doc = d comment = c }` has the canonical form of the rule sharing a group's documents with their comments. The plan is `d`, an unknown, and the rule's solution binds it once the plan has a comment: Alice, a member, gets the bytes; Eve gets 403."
    "RR-4, jinaga-spec#88"
    (planStored ++ [save planComment, .read alice 10 [1], .read eve 10 [1]])
    [] documentsAndComments,
  make "documents-of-a-group"
    "`(g: Group) { d: Document [d->group: Group = g] } => d` is the share specification of the rule for a group's documents, shared with its members. Alice, a member of group A, gets the bytes, and Eve 403."
    "RR-3, RR-4, T7"
    (planStored ++ [.read alice 10 [1], .read eve 10 [1]]),
  make "feeds-covered-by-different-rules"
    "`(g: Group) { d: Document [d->group: Group = g] } => { doc = d comments = { c: Comment [c->doc: Document = d] } => c }` has two descendants: the documents, which one rule shares, and, through the child specification, the documents with their comments, which another shares. Each names Alice, so she reads the plan, through the first, and its comment, through the second."
    "RR-3, CR-1, jinaga-spec#88"
    (planStored ++ [save planComment, write alice 21 "note", .read alice 10 [1], .read alice 21 [1]])
    ["read_admitted: match the proof's specification only, not its child specifications"] documentsWithComments,
  make "names-and-key-from-one-rule"
    "The proof's specification, a group's documents, is one rule's, shared with the group's members; its child specification, the documents with their comments, is another's, shared with the group's owner. Group A has no owner. Alice reads the plan through the first. The second's solution binds her comment, but that rule does not name her, and the first does not bind it: 403. The rule that names the reader must be the one that returns the key."
    "RR-3, RR-4, T4, jinaga-spec#88"
    (planStored ++ [save planComment, write alice 21 "note", .read alice 10 [1], .read alice 21 [1]])
    ["read_returned: name the reader and bind the key through different matches"] documentsWithComments
    [{ share := documentsInGroup, user := some groupMembers }, { share := documentsAndComments, user := some groupOwner }],
  make "sub-feed-not-covered"
    "The only rule shares a group's documents with their comments. The proof, the group's documents, is contained in it (as in jinaga.js's `skeletonContains`, jinaga/jinaga.js#204), but its canonical form is not the rule's: 403 for Alice, a member, though the rule's solution binds the plan once it has a comment. Equality only."
    "RR-3, jinaga-spec#88"
    (planStored ++ [save planComment, .read alice 10 [1]])
    ["admits_iff: match a rule specification that contains the proof's"] documentsInGroup
    [{ share := documentsAndComments, user := some groupMembers }],
  make "filter-differs-from-rule"
    "The proof is Alice's documents with no ban against her. One rule shares her documents with no ban she issued: the same facts and edges as the proof, but its not-exists condition walks another role. Another shares her documents beside the bans against her: the proof's excluding feed. Neither has the proof's canonical form: 403. A comparison that ignores not-exists conditions admits her."
    "RR-3, jinaga-spec#88"
    [save memo, write alice 14 "memo", .read alice 14 [alice]]
    ["admits_iff: ignore not-exists conditions"] (unbannedBy "user")
    [{ share := unbannedBy "issuer", user := some theUser }, { share := bansOfOwner "user", user := some theUser }],
  { make "shared-with-everyone"
    "A rule with no user query shares a group's documents with everyone: Eve, a member of no group, gets the plan, and so does an anonymous reader, with no token (jinaga-spec#118). Production publishes public data this way. The fact read of the same proof serves both too, and Relevant(u, G) is the same for each: tupled by the rule with no user query (`Policy.tupled_none`)."
    "RR-3, jinaga-spec#118"
    (planStored ++ [.read eve 10 [1], .read none 10 [1]])
    ["read_admitted: refuse every anonymous read 401"] documentsInGroup [{ share := documentsInGroup, user := none }]
    with rewritten := [{ share := documentsInGroup, user := none }], factReads := [(eve, [1]), (none, [1])] },
  make "anonymous-no-rule-matches"
    "`(d: Document) { x: Document [x = d] } => x` reaches the plan by identity, and no rule's share specification has its canonical form. Whether some rule matches a proof reads no store and no token, so the refusal is 403 to every reader: Alice, Eve, and an anonymous reader alike, with no challenge, since a token would not lift it (jinaga-spec#118)."
    "jinaga-spec#118, RR-3"
    (planStored ++ [.read none 10 [10], .read alice 10 [10], .read eve 10 [10]])
    ["read_forbidden: refuse an anonymous read no rule matches 401"] aliasDocument,
  make "anonymous-public-rule-not-returned"
    "The only rule shares a group's documents with everyone: no user query. An anonymous reader asks, with group A's documents, for the content of Mallory's document in group B, which no solution binds: refused 403 with no challenge, as Eve is. No rule with a user query matches the proof, so every rule that does names every reader, and a token would change nothing (`admits_token_useless`, jinaga-spec#118)."
    "jinaga-spec#118, RR-4"
    (planStored ++ [save spoof, .read none 11 [1], .read eve 11 [1], .read none 10 [1]])
    ["read_forbidden: refuse every anonymous read the rules do not admit 401"] documentsInGroup
    [{ share := documentsInGroup, user := none }],
  make "anonymous-unbound-proof"
    "A group's documents, `(g: Group) { d: Document [d->group: Group = g] } => d`, run with two givens for its one: not bound (RR-1). An anonymous reader is answered 400, as Alice is: a proof is checked before the rules are, and a token would not make it bound (jinaga-spec#118)."
    "jinaga-spec#118, RR-1"
    (planStored ++ [.read none 10 [1, 1], .read alice 10 [1, 1]])
    ["RR-1: refuse an anonymous read the rules do not admit 401 before checking the proof"],
  make "ban-and-unban"
    "`(u: Jinaga.User) { d: Document [d->owner: Jinaga.User = u, !E { x: Ban [x->user: Jinaga.User = u, !E { r: Unban [r->ban: Ban = x] }] }] } => d`, under a rule with the same share specification shared with the user. The rule's solution applies every condition, the nested one included. Alice reads her memo; she is banned, and refused; the ban is undone, and she reads it again; a second ban is still in force, and she is refused."
    "RR-3, RR-4, T4, jinaga-spec#88"
    [save memo, write alice 14 "memo", .read alice 14 [alice], save aliceBanned, .read alice 14 [alice],
      save aliceUnbanned, .read alice 14 [alice], save aliceBannedAgain, .read alice 14 [alice], .read eve 14 [alice]]
    ["read_returned: drop the rule's conditions when binding the key",
     "read_admitted: drop the conditions inside the rule's conditions when binding the key"] ownDocuments,
  make "nested-condition-differs"
    "The proof is Alice's documents with no ban against her that is not undone. The only rule shares her documents with no ban against her at all: the same, but for the condition inside its condition. The canonical forms differ there: 403, before any ban. A comparison that ignores conditions inside conditions admits her."
    "RR-3, jinaga-spec#88"
    [save memo, write alice 14 "memo", .read alice 14 [alice]]
    ["admits_iff: take the conditions' keys without the conditions inside them"] ownDocuments [{ share := unbannedBy "user", user := some theUser }],
  make "banned-document"
    "`(g: Group) { d: Document [d->group: Group = g, !E { b: Ban [b->doc: Document = d] }] } => d`, under a rule with the same share specification shared with the group's members. Alice reads the plan; once it is banned, she is refused it, though she may still receive the plan and the ban as facts; the plan's revision, not banned, she reads."
    "RR-3, RR-4, T4, jinaga-spec#88"
    (planStored ++ [save revision, write alice 19 "rev", .read alice 10 [1], save planBanned, .read alice 10 [1],
      .read alice 19 [1]])
    ["read_returned: drop the rule's conditions when binding the key"] unbannedDocuments
    [{ share := unbannedDocuments, user := some groupMembers }],
  make "banned-prior"
    "Under the rule for a group's documents not banned, the plan is banned and its revision is not. The plan is the revision's prior, a predecessor, and so an ancestor of a fact the rule returns, but the rule's solution does not bind it: 403 for Alice. Ancestors are not returned."
    "RR-4, T4, jinaga-spec#88"
    (planStored ++ [saveAll [revision, planBanned], write alice 19 "rev", .read alice 19 [1], .read alice 10 [1]])
    [] unbannedDocuments [{ share := unbannedDocuments, user := some groupMembers }],
  make "ban-as-a-match"
    "The first row of jinaga-spec#88's table. The rule shares a group's documents not banned. The proof is a group's banned documents, `(g: Group) { d: Document [d->group: Group = g] b: Ban [b->doc: Document = d] } => d`: its feed is one of the rule's, but the ban is a match, where the rule has a condition, so its canonical form is not the rule's. The plan, banned, is refused to Alice."
    "RR-3, T4, jinaga-spec#88"
    (planStored ++ [save planBanned, .read alice 10 [1]])
    ["read_returned: decide by feeds, and the key's place in the proof's results"] bannedDocuments
    [{ share := unbannedDocuments, user := some groupMembers }],
  make "comment-as-a-match"
    "The second row of jinaga-spec#88's table. The rule shares a group's documents that have a comment, `(g: Group) { d: Document [d->group: Group = g, E { c: Comment [c->doc: Document = d] }] } => d`. The proof is the comments on a group's documents: the comment is a match, where the rule has a condition, so its canonical form is not the rule's. The comment is bound only inside the rule's condition: refused to Alice."
    "RR-3, T4, jinaga-spec#88"
    (planStored ++ [save planComment, write alice 21 "note", .read alice 21 [1]])
    ["read_returned: decide by feeds, and the key's place in the proof's results"] commentsOfDocuments
    [{ share := commentedDocuments, user := some groupMembers }],
  make "alias-after-a-path"
    "`(g: Group, d: Document) { x: Document [x->group: Group = g, x = d] } => x`, under a rule with the same share specification shared with everyone. `x = d` equates `x` with the given `d`, but `x` is an unknown of the rule's matches, so its solution returns the plan: Eve reads it with group A, and not with group B."
    "RR-4, T7, jinaga-spec#88"
    (planStored ++ [.read eve 10 [1, 10], .read eve 10 [2, 10]])
    [] aliasAfterPath [{ share := aliasAfterPath, user := none }],
  make "alias-before-a-path"
    "`alias-after-a-path` with the two conditions of `x` in the other order, `x [x = d, x->group: Group = g]`, under the rule with the first order: the canonical forms are equal, and Eve reads the plan with group A, not with group B."
    "RR-4, T7, jinaga-spec#88"
    (planStored ++ [.read eve 10 [1, 10], .read eve 10 [2, 10]])
    [] aliasBeforePath [{ share := aliasAfterPath, user := none }],
  { make "swapped-givens"
    "`(a: Group, b: Group) { d: Document [d->primary: Group = a, d->secondary: Group = b] } => d`, under a rule with the same share specification shared with the owner of `a`. Alice owns group 4 and Mallory group 5; the document is primary in 4 and secondary in 5. The canonical forms fix which given is which: the rule's `a` is the proof's `a`, so Alice reads the document and Mallory is refused. Mallory's own document, primary in 5 and secondary in 4, she reads with the groups in that order, and is refused with them in Alice's order. jinaga.js tries every assignment of givens of the same type, and admits her through the swapped one (jinaga/jinaga.js#477)."
    "RR-3, jinaga-spec#88, jinaga/jinaga.js#477"
    [saveAll (ownedFacts ++ [reversed]), write alice 15 "shared", write mallory 24 "reversed", .read alice 15 [4, 5],
      .read mallory 15 [4, 5], .read mallory 24 [5, 4], .read mallory 24 [4, 5]]
    ["admits_iff: try every type-matching assignment of the givens"] primaryAndSecondary
    [{ share := primaryAndSecondary, user := some firstOwner }] with content := owned, writers := ownedWriters },
  { make "symmetric-givens"
    "`(a: Group, b: Group) { d: Document [d->group: Group = a, d->group: Group = b] } => d`, under a rule with the same share specification shared with the owner of `a`. Swapping the givens gives the same canonical form, so both assignments correspond: with groups 5 and 4, the rule names Mallory, who owns 5, and, under the swapped assignment, Alice, who owns 4. Both read the document; Eve is refused."
    "RR-3, jinaga-spec#88"
    [saveAll (ownedFacts ++ [linkedDoc]), write alice 23 "linked", .read alice 23 [5, 4], .read mallory 23 [5, 4],
      .read eve 23 [5, 4]]
    ["read_admitted: take only the first correspondence"] documentsInBoth
    [{ share := documentsInBoth, user := some firstOwner }] with content := owned, writers := ownedWriters },
  { make "given-named-twice"
    "The rule shares, with the owner of `b`, the comments in `b` on documents primary in `a` and not flagged in `b`. The proof is the same with the comment in a third group `c`. jinaga.js's walk meets `b` first inside the not-exists condition and forgets it there, so the rule's skeleton has two inputs for `b` where the proof's has `b` and `c`, and the skeletons are equal. The canonical forms are not: the proof's has three givens, the rule's two. Alice, the owner of group 4, is refused Mallory's comment in group 8, and so is Mallory."
    "RR-3, jinaga-spec#88, jinaga/jinaga.js#477"
    [saveAll twiceFacts, write mallory 25 "c", .read alice 25 [5, 4, 8], .read mallory 25 [5, 4, 8]]
    [] commentsInC
    [{ share := commentsInB, user := some secondOwner }] with content := owned, writers := ownedWriters },
  { make "comments-in-the-shared-group"
    "The positive control of `given-named-twice`: the rule's own specification, with the comment in `b`, group 4. Alice, its owner, reads her comment; Mallory is refused."
    "RR-3, jinaga-spec#82, jinaga/jinaga.js#477"
    [saveAll twiceFacts, write alice 26 "a", .read alice 26 [5, 4], .read mallory 26 [5, 4]]
    [] commentsInB
    [{ share := commentsInB, user := some secondOwner }] with content := owned, writers := ownedWriters },
  { make "dropped-identity"
    "The rule shares a group's documents that are in one of its archives, `(g: Group) { d: Document [d->group: Group = g] e: Document [e->archive: Archive->group: Group = g, e = d] } => e`, with the group's owner. Alice's proof drops `e = d`: every document in one of the group's archives, whatever its group, beside each of the group's documents. Its canonical form is not the rule's, so she is refused Mallory's document of group 5 in group 4's archive, and her own too. jinaga.js drops `e = d` from the skeleton, so it admits her (jinaga/jinaga.js#478)."
    "RR-3, jinaga-spec#88, jinaga/jinaga.js#478"
    [saveAll ownedFacts, write alice 16 "report", write mallory 17 "stray", .read alice 17 [4], .read alice 16 [4]]
    ["admits_iff: drop a zero-role path condition on a known unknown"] (archivedDocuments false)
    [{ share := archivedDocuments, user := some groupOwner }] with content := owned, writers := ownedWriters },
  { make "archived-documents"
    "The rule's own share specification, `(g: Group) { d: Document [d->group: Group = g] e: Document [e->archive: Archive->group: Group = g, e = d] } => e`, under that rule, shared with the group's owner: Alice, who owns group 4, reads its document in its archive; Mallory is refused it. The rule's solution does not bind Mallory's document of group 5 in the same archive: 403 for Alice too."
    "RR-3, RR-4, T7"
    [saveAll ownedFacts, write alice 16 "report", write mallory 17 "stray", .read alice 16 [4], .read mallory 16 [4],
      .read alice 17 [4]]
    [] archivedDocuments
    [{ share := archivedDocuments, user := some groupOwner }] with content := owned, writers := ownedWriters },
  make "group-in-the-tuple"
    "`(g: Group) { x: Group [x = g] d: Document [d->group: Group = x] } => d` reads the documents of a group, as the rule for a group's documents does, but `x = g` puts the group, a given, in its tuple, where the rule's has only the document. The canonical forms differ in their tuples: 403 for Alice, a member."
    "RR-3, jinaga-spec#88"
    (planStored ++ [.read alice 10 [1]])
    ["admits_iff: ignore the facts of the tuple merged into givens"] documentsBesideItsGroup,
  make "conditions-in-either-order"
    "A rule shares a group's documents neither deleted nor hidden, with its members. Alice's proof is the same with its two not-exists conditions in the other order. The canonical forms pair conditions by a bijection, so they are equal: Alice reads the plan, and Eve is refused."
    "RR-3, T7, jinaga-spec#88"
    (planStored ++ [.read alice 10 [1], .read eve 10 [1]])
    ["read_admitted: compare the conditions' keys as a list, in the order written"] (liveVisibleDocuments false)
    [{ share := liveVisibleDocuments true, user := some groupMembers }],
  { make "givens-equated"
    "`(a: Group, b: Group) { x: Group [x = a, x = b] d: Document [d->group: Group = x] } => d`, under a rule with the same share specification shared with the owner of `b`. The two givens are two facts of the canonical form, equated by edges, never merged, so the rule's user query takes both: Alice, with group 4 for both, reads its report; Mallory, with group 5 for `a` and 4 for `b`, is refused. Merging the givens binds only `a`, leaves the user query's `b` unbound, and refuses Alice."
    "RR-3, jinaga-spec#88"
    [saveAll ownedFacts, write alice 16 "report", .read alice 16 [4, 4], .read mallory 16 [5, 4]]
    ["read_admitted: merge two givens the matches equate, binding the first"] documentsOfBoth
    [{ share := documentsOfBoth, user := some secondOwner }] with content := owned, writers := ownedWriters },
  make "type-mismatch"
    "`(p1: Company) { u1: Office [u1->company: Company = p1, !E { u2: Ban [u2->office: Office = p1->company: Company] }] } => u1` is bound, but its not-exists condition compares an `Office` with a `Company`. jinaga.js's skeleton throws on it; the spec's canonical form has the edge, and no rule's specification has its form: 403."
    "RR-3, jinaga-spec#88"
    (planStored ++ [.read alice 10 [1]])
    [] typeMismatch,
  make "proof-names-a-given-twice"
    "`(g: Group, g: Group) { d: Document [d->group: Group = g] } => d`, the rule's share specification with its given named twice, read by Alice, a member, with group A for both. It is well formed, connected and rooted, but two givens share a name, so which fact the walk starts from depends on how a replicator binds them, and the rule side's theorem (`Policy.shares_bound`) assumes each given named once. RR-1 refuses it (`Proof.bound`, `givensNamedOnce`, jinaga-spec#165 T15b): 400."
    "RR-1, jinaga-spec#165"
    (planStored ++ [.read alice 10 [1, 1]])
    ["RR-1: skip the check that the givens are named once"] documentsInGroupNamedTwice,
  make "label-before-walk"
    "`(g: Group) { x: Document [E { c: Comment [c->doc: Document = x, c->group: Group = g] }] y: Note [y->doc: Document = x] } => y` is well formed and connected, but `x` has no path condition: only the existential condition reaches it. jinaga.js's parser refuses such a match, and so does RR-1 (`Proof.bound`, `isRootedDeep`, jinaga-spec#101): 400. T3 (`reads_relevant`) assumes every match has a path condition."
    "RR-1, jinaga-spec#101"
    (planStored ++ [.read alice 10 [1]])
    ["RR-1: skip the check that every match has a path condition"] labelBeforeWalk,
  make "comment-names-another-groups-document"
    "Mallory, a member of group B only, saves a comment in group B that names Alice's plan, from group A, and reads the plan with `(g: Group) { c: Comment [c->group: Group = g] d: Document [d = c->doc: Document] } => d` from group B. The result includes the plan, but no rule's specification has its canonical form: 403."
    "RR-3, jinaga-spec#88"
    (planStored ++ [save malloryComment, .read mallory 10 [2]])
    [] documentsNamedInGroup,
  make "commented-documents"
    "`(g: Group) { d: Document [d->group: Group = g, E { c: Comment [c->doc: Document = d] }] } => d`: its one feed is that of the rule sharing a group's documents with their comments, but its canonical form keeps the comment inside a condition, where the rule has it as an unknown. No rule's specification has its form: 403 for Alice, before the plan has a comment and after."
    "RR-3, RR-4, jinaga-spec#88"
    (planStored ++ [.read alice 10 [1], save planComment, .read alice 10 [1], .read eve 10 [1]])
    [] commentedDocuments,
  make "key-through-a-field"
    "`(g: Group) { d: Document [d->group: Group = g] } => { title = d.title }` projects the documents only as a field. Projections play no part: the proof has the canonical form of the rule for a group's documents, whose solution binds the plan. Alice, a member, gets the bytes; Eve gets 403."
    "RR-4, T5, jinaga-spec#88"
    (planStored ++ [.read alice 10 [1], .read eve 10 [1]])
    [] documentTitles,
  make "projection-of-the-group"
    "`(g: Group) { d: Document [d->group: Group = g] } => { group = g }` projects only the group. Projections play no part: the proof has the canonical form of the rule for a group's documents, whose solution binds the plan to `d`. Alice, a member, gets the bytes; Eve gets 403. A check of the key at the labels the proof projects refuses Alice."
    "RR-4, T5, jinaga-spec#88"
    (planStored ++ [.read alice 10 [1], .read eve 10 [1]])
    ["admits_erase: check the key at the labels the proof projects"] documentsProjectingGroup,
  make "rules-asked-of-every-feed"
    "The proof has two descendants: the documents of group A, and, through the child specification, their comments that also name the plan, from the group and the plan. No rule's specification has the second's canonical form, and the first's rule binds only documents, so Alice is refused her comment: 403, at once even when she asks to be held, since no rule returns the comment through the second however the store grows."
    "RR-3, RR-6, jinaga-spec#88"
    (planStored ++ [save planComment, write alice 21 "note", .read alice 21 [1, 10], hold alice 21 [1, 10] 2])
    [] commentsOnBoth,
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
     "cached_read: never invalidate on a user query"],
  make "deleted-behind-the-projection"
    "Alice reads the plan with the documents of group A not deleted, projecting only the group; then the plan is deleted, and her next read is 403. A cache must drop her entry on the deletion: the rule's specification, run for the plan, changes, though no result of her proof names the plan."
    "NF-2, T5"
    (planStored ++ [.read alice 10 [1], save planDeleted, .read alice 10 [1]])
    ["cached_read: invalidate on the reader's proof, not the rules' specifications"]
    { liveDocumentsInGroup with projection := .composite [.fact "group" "g"] },
  make "membership-restored"
    "Alice's membership is removed and she is refused; then the removal is undone, and she gets the plan again. SEC-7 as written would forbid that second answer; a cache must drop the refusal."
    "NF-2, SEC-7"
    (planStored ++ [save aliceRemoved, .read alice 10 [1], save aliceRestored, .read alice 10 [1]])
    ["cached_read: keep the entries the rules refused"],
  make "given-arrives"
    "Eve's proof is the documents of her membership's group, `(m: Member) { d: Document [d->group: Group = m->group: Group] } => d`, bound to her membership of group A, and the rule that shares it the membership's own user. Before the membership is saved she is refused; once it is, she is admitted. Only the membership arriving as the given of both the rule's specification and its user query changes either."
    "NF-2, RR-4"
    (planStored ++ [.read eve 10 [45], save eveInA, .read eve 10 [45]])
    ["cached_read: ignore a given arriving in the batch"]
    documentsOfMember,
  make "batch-arrives-together"
    "Group C, its minutes and Alice's membership of it arrive in one batch. Before it Alice is refused the minutes; after it she is admitted, and told nothing is uploaded. No fact of the batch read without the others finds the change."
    "NF-2, CR-3"
    [.read alice 13 [3], saveAll [groupC, minutes, aliceInC], .read alice 13 [3]]
    ["cached_read: read each fact of a batch alone"],
  { make "batch-repeats-stored"
    "A batch that repeats facts the store holds stores the rest: group A, held from the start, and the plan, saved before, are dropped, and the plan's revision is stored, so Alice's upload of it is stored and her fact read of group A's documents finds the plan and the revision. The save adds only the revision. A save that refused the batch, as one that is not fresh, would leave the revision unsaved; one that stored the batch whole would hold group A and the plan twice (`Replicator.run_save`, `Replicator.run_nodup`; jinaga.js's `MemoryStore.save` skips a fact it holds)."
    "NF-2, RW-2, jinaga-spec#165"
    [save plan, saveAll [groupA, plan, revision], write alice 19 "rev", .read alice 19 [1]]
    ["run_save: refuse a batch that repeats a fact the store holds", "run_nodup: store again a fact the store holds"]
    documentsInGroup [{ share := documentsInGroup, user := none }]
    with rewritten := [{ share := documentsInGroup, user := none }], factReads := [(alice, [1])] },
  { make "batch-repeats-a-fact"
    "A batch that lists the plan twice stores it once: the save adds the plan, Alice's upload of it is stored, and her fact read of group A's documents finds it. A save that refused the batch would leave the plan unsaved; one that stored it whole would hold the plan twice (`Replicator.run_save`, `Replicator.run_nodup`; jinaga.js's `MemoryStore.save` skips a fact it has seen earlier in the batch)."
    "NF-2, RW-2, jinaga-spec#165"
    [saveAll [plan, plan], write alice 10 "plan", .read alice 10 [1]]
    ["run_save: refuse a batch that lists a fact twice", "run_nodup: store a fact the batch lists twice, twice"]
    documentsInGroup [{ share := documentsInGroup, user := none }]
    with rewritten := [{ share := documentsInGroup, user := none }], factReads := [(alice, [1])] },
  make "batch-ids-not-unique"
    "A batch that gives the plan's id to two different facts, the plan in group A and a document in group B, is not stored: which of them the store found for the id would depend on their order, and the store-order theorems assume no id names two facts (`Graph.IdsUnique`, `Replicator.run_idsUnique`, jinaga-spec#101). Its upload is refused. The plan alone is stored, and Alice reads it. A later batch that brings the document in group B with the plan's revision collides with the stored plan, and is refused whole too: the revision is not saved, so its upload is refused (`Replicator.run_save`). Dropping the facts whose ids the store or the batch already holds, rather than the facts themselves, would swallow both collisions."
    "NF-2, jinaga-spec#101, jinaga-spec#165"
    [saveAll [plan, planInB], write alice 10 "plan", save plan, write alice 10 "plan", saveAll [planInB, revision],
      write alice 19 "rev", .read alice 10 [1]]
    ["run_idsUnique: store a batch that gives one id to two facts",
     "run_save: drop the facts whose ids are stored or earlier in the batch, so a collision is swallowed"],
  make "batch-not-closed"
    "A batch that names a predecessor neither the store nor the batch holds is not stored: Alice's membership of group C, saved before group C, is refused. Stored, it would leave the store not closed: a fact naming a predecessor the store does not hold (`Replicator.run_closed`), on which what a later save adds need not be fresh. Saved after group C, the membership is stored, and Alice reads the minutes."
    "NF-2"
    [save aliceInC, saveAll [groupC, minutes], save aliceInC, write alice 13 "minutes", .read alice 13 [3]]
    ["run_closed: store a batch that names a predecessor not stored"],
  make "hold-admitted-at-once"
    "A read that asks to be held is answered at once when it is not Reactive: Alice, whom the rules admit, gets the plan; Mallory, whom the rule names for group B but whose solution there does not bind the plan, gets 403 at once. Only the naming half of a decision holds a read."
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
