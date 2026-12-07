import JinagaSpec.ContentCases
import JinagaSpec.FeedCases

/-!
# Established feed vectors (jinaga-spec#134)

Rules and requested feeds for the established feed vectors
(`vectors/established/`). A **load** case pins a rule's established feeds
(`Rule.established`): how many writing feeds there are, how many established
feeds they make, and, when there are few, each one's text. A **request** case
adds a requested feed and pins the size of its request
(`Specification.request`, collapsed), which established feeds the counts,
size and histogram checks leave in turn (`Rule.candidates`), and every
correspondence of the feed to each (`Specification.requestCorrespondences`). Each case names the mutants of the
established feeds (`establishedMutants`, `ContentMutants.lean`) it must
catch; the generator refuses a case that does not catch them, or a set of
cases that leaves a mutant uncaught.

The fact read cases `tied-givens-second-correspondence` and `swapped-rule-givens`
(`FactReadCases.lean`) run two of these rules through the whole read, with a
store and readers.
-/
namespace JinagaSpec

open Build ContentCases

/-- `(a: Group, b: Group) { p: Pair [ p->group: Group = a, p->group: Group = b ] } => p`:
a pair of groups, symmetric in its two givens. -/
def groupPair : Specification :=
  spec [("a", "Group"), ("b", "Group")]
    [unknown "p" "Pair" [path [role "group" "Group"] "a", path [role "group" "Group"] "b"]] (fact "p")

/-- The same, with its givens and its unknown named otherwise:
`(g1: Group, g2: Group) { q: Pair [ q->group: Group = g1, q->group: Group = g2 ] } => q`. -/
def groupPairRequested : Specification :=
  spec [("g1", "Group"), ("g2", "Group")]
    [unknown "q" "Pair" [path [role "group" "Group"] "g1", path [role "group" "Group"] "g2"]] (fact "q")

/-- A pair of one group, requested with one given:
`(g: Group) { q: Pair [ q->group: Group = g ] } => q`. Its forms' facts are
`groupPair`'s feed's, two groups and a pair, with the same roles; only its
used givens differ. -/
def onePair : Specification :=
  spec [("g", "Group")] [unknown "q" "Pair" [path [role "group" "Group"] "g"]] (fact "q")

/-- The current members of the first of two groups:
`(a: Group, b: Group) { m: Member [ m->group: Group = a, … ] u: Jinaga.User [ u = m->user: Jinaga.User ] } => u`. -/
def firstGroupMembers : Specification :=
  { membersOf ("a", "Group") "Group" [] with given := givens [("a", "Group"), ("b", "Group")] }

/-- A pair of groups and a document of each, each not deleted:
`(a: Group, b: Group) { p: Pair [ p->group: Group = a, p->group: Group = b ]
x: Document [ x->pair: Pair = p, x->group: Group = a, !E { dx: Deleted [ dx->document: Document = x ] } ]
y: Document [ y->pair: Pair = p, y->group: Group = b, !E { dy: Deleted [ dy->document: Document = y ] } ] } => x`.
Symmetric: swapping `a` with `b` and `x` with `y` gives it again. So the
writing that places `x` before `y` has the feed that stops at `x`'s
deletion, and the writing that places `y` first has the one that stops at
`y`'s, and the two are one feed only with `a` and `b` swapped. -/
def pairedDocuments : Specification :=
  let doc (x d : Name) (g : Name) : Match :=
    unknown x "Document" [path [role "pair" "Pair"] "p", path [role "group" "Group"] g,
      notExists [unknown d "Deleted" [path [role "document" "Document"] x]]]
  spec [("a", "Group"), ("b", "Group")]
    [unknown "p" "Pair" [path [role "group" "Group"] "a", path [role "group" "Group"] "b"],
      doc "x" "dx" "a", doc "y" "dy" "b"] (fact "x")

/-- The deletions of a document of the first of two paired groups:
`(g1: Group, g2: Group) { q: Pair [ q->group: Group = g1, q->group: Group = g2 ]
z: Document [ z->pair: Pair = q, z->group: Group = g1 ] d: Deleted [ d->document: Document = z ] } => d`.
One with `pairedDocuments`' feed that stops at `x`'s deletion, `g1` as `a`;
and with the one that stops at `y`'s, `g1` as `b`. -/
def pairedDeletions : Specification :=
  spec [("g1", "Group"), ("g2", "Group")]
    [unknown "q" "Pair" [path [role "group" "Group"] "g1", path [role "group" "Group"] "g2"],
      unknown "z" "Document" [path [role "pair" "Pair"] "q", path [role "group" "Group"] "g1"],
      unknown "d" "Deleted" [path [role "document" "Document"] "z"]] (fact "d")

/-- A group's documents not deleted: `(g: Group) { d: Document [ d->group: Group = g,
!E { x: Deleted [ x->document: Document = d ] } ] } => d`. -/
def undeletedDocuments : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g",
    notExists [unknown "x" "Deleted" [path [role "document" "Document"] "d"]]]] (fact "d")

/-- The same, with the negative condition written twice:
`(g: Group) { d: Document [ d->group: Group = g, !E { x1: Deleted [ … ] }, !E { x2: Deleted [ … ] } ] } => d`. -/
def undeletedTwice : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g",
    notExists [unknown "x1" "Deleted" [path [role "document" "Document"] "d"]],
    notExists [unknown "x2" "Deleted" [path [role "document" "Document"] "d"]]]] (fact "d")

/-- A group's documents and a comment on each: one more fact than any feed
of `undeletedDocuments`. -/
def documentComments : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
    unknown "c" "Comment" [path [role "document" "Document"] "d"],
    unknown "r" "Reply" [path [role "comment" "Comment"] "c"]] (fact "r")

/-- A group's documents' deletions, reached through `owner` where the rule's
reach them through `group`: as many facts as the rule's feed that stops at
the deletion, of the same types, under other roles. -/
def ownedDeletions : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "owner" "Group"] "g"],
    unknown "x" "Deleted" [path [role "document" "Document"] "d"]] (fact "x")

/-- The marks of `markedByRole`, one type under five roles. -/
def markRoles : List String := ["deleted", "archived", "hidden", "locked", "flagged"]

/-- `(g: Group) { d: Document [ d->group: Group = g, !E { m1: Mark [ m1->deleted: Document = d ] }, …,
!E { m5: Mark [ m5->flagged: Document = d ] } ] } => d`: five negative
conditions of one type on one match, told apart only by their roles. A
mapping that pairs facts by type alone pairs every mark with every other;
colour refinement pairs each only with the mark of its role. -/
def markedByRole : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" (path [role "group" "Group"] "g" ::
    (markRoles.zipIdx.map fun (r, i) => notExists [unknown s!"m{i + 1}" "Mark" [path [role r "Document"] "d"]]))] (fact "d")

/-- `markedByRole`'s feed that stops at the fourth mark, filtered by the four
others, its marks written in reverse order. -/
def markedByRoleFeed : Specification :=
  let mark (i : Nat) : Condition :=
    notExists [unknown s!"n{i + 1}" "Mark" [path [role (markRoles.getD i "") "Document"] "e"]]
  spec [("h", "Group")] [unknown "e" "Document" (path [role "group" "Group"] "h" ::
      ([4, 2, 1, 0].map mark)),
    unknown "k" "Mark" [path [role "locked" "Document"] "e"]] (fact "k")

/-- Three tags on a document, each not removed:
`(g: Group) { d: Document [ d->group: Group = g ] t1: Tag [ t1->document: Document = d, !E { r1: Removal [ r1->tag: Tag = t1 ] } ] … t3 } => d`.
The tags are alike, so the writings that order them differently have feeds
that differ only in which tag is which. -/
def threeTags : Specification :=
  let tag (i : Nat) : Match :=
    unknown s!"t{i}" "Tag" [path [role "document" "Document"] "d",
      notExists [unknown s!"r{i}" "Removal" [path [role "tag" "Tag"] s!"t{i}"]]]
  spec [("g", "Group")] (unknown "d" "Document" [path [role "group" "Group"] "g"] :: [1, 2, 3].map tag) (fact "d")

/-- A group's documents not deleted, or deleted and restored:
`(g: Group) { d: Document [ d->group: Group = g, !E { x: Deleted [ x->document: Document = d,
!E { r: Restored [ r->deleted: Deleted = x ] } ] } ] } => d`. -/
def restorableDocuments : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g",
    notExists [unknown "x" "Deleted" [path [role "document" "Document"] "d",
      notExists [unknown "r" "Restored" [path [role "deleted" "Deleted"] "x"]]]]]] (fact "d")

/-- The same, with the restoration written twice inside the deletion:
`… !E { x: Deleted [ x->document: Document = d, !E { r1: Restored [ … ] }, !E { r2: Restored [ … ] } ] } …`. -/
def restorableTwice : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g",
    notExists [unknown "x" "Deleted" [path [role "document" "Document"] "d",
      notExists [unknown "r1" "Restored" [path [role "deleted" "Deleted"] "x"]],
      notExists [unknown "r2" "Restored" [path [role "deleted" "Deleted"] "x"]]]]]] (fact "d")

/-- Two documents of a group, the second while the first is not flagged:
`(g: Group) { d: Document [ d->group: Group = g ] e: Document [ e->group: Group = g,
!E { f: Flag [ f->target: Document = d ] } ] } => e`. -/
def flaggedPair : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
    unknown "e" "Document" [path [role "group" "Group"] "g",
      notExists [unknown "f" "Flag" [path [role "target" "Document"] "d"]]]] (fact "e")

/-- The same, the second document not flagged either:
`… e: Document [ e->group: Group = g, !E { f: Flag [ f->target: Document = d ] },
!E { f2: Flag [ f2->target: Document = e ] } ] …`. Its two conditions' counts
agree, one flag and one role each, but they flag different documents. -/
def flaggedPairBoth : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
    unknown "e" "Document" [path [role "group" "Group"] "g",
      notExists [unknown "f" "Flag" [path [role "target" "Document"] "d"]],
      notExists [unknown "f2" "Flag" [path [role "target" "Document"] "e"]]]] (fact "e")

/-- A document with no linked pair of an `A` and a `B` on it, the `B` naming
the `A`, written from the `A`: `!E { a: A [ a->doc = d ], b: B [ b->doc = d,
b->a = a ] }` (the reviewer's counterexample on jinaga-spec#147). -/
def linkedFromA : Condition := notExists [unknown "a" "A" [path [role "doc" "Document"] "d"],
  unknown "b" "B" [path [role "doc" "Document"] "d", path [role "a" "A"] "a"]]

/-- The same condition written from the `B`: `!E { b2: B [ b2->doc = d ],
a2: A [ a2->doc = d, a2 = b2->a ] }`. Its `repeatKey` is `linkedFromA`'s. -/
def linkedFromB : Condition := notExists [unknown "b2" "B" [path [role "doc" "Document"] "d"],
  unknown "a2" "A" [path [role "doc" "Document"] "d", path [] "b2" [role "a" "A"]]]

/-- `linkedFromB` under `linkedFromA`'s labels, `b` and `a`: written beside
`linkedFromA`, the share binds each label twice (the reviewer's original
counterexample on jinaga-spec#147). -/
def linkedFromBReused : Condition := notExists [unknown "b" "B" [path [role "doc" "Document"] "d"],
  unknown "a" "A" [path [role "doc" "Document"] "d", path [] "b" [role "a" "A"]]]

/-- The documents of a group with the conditions `cs`. -/
def unlinkedDocuments (cs : List Condition) : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" ([path [role "group" "Group"] "g"] ++ cs)] (fact "d")

/-- A chain of three nodes under a group:
`(g: Group) { a: Node [ a->group: Group = g ] b: Node [ b->parent: Node = a ] c: Node [ c->parent: Node = b ] } => c`. -/
def nodeChain : Specification :=
  spec [("g", "Group")] [unknown "a" "Node" [path [role "group" "Group"] "g"],
    unknown "b" "Node" [path [role "parent" "Node"] "a"], unknown "c" "Node" [path [role "parent" "Node"] "b"]] (fact "c")

/-- A star of three nodes under a group, `c->parent: Node = a` where the
chain has `b`: as many facts of each type, the same roles, the same size. -/
def nodeStar : Specification :=
  spec [("g", "Group")] [unknown "a" "Node" [path [role "group" "Group"] "g"],
    unknown "b" "Node" [path [role "parent" "Node"] "a"], unknown "c" "Node" [path [role "parent" "Node"] "a"]] (fact "c")

/-- A group's documents not deleted, a deletion with a reason:
`(g: Group) { d: Document [ d->group: Group = g, !E { x: Deleted [ x->document: Document = d ]
y: Reason [ y->deleted: Deleted = x ] } ] } => d`. -/
def deletedWithReason : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g",
    notExists [unknown "x" "Deleted" [path [role "document" "Document"] "d"],
               unknown "y" "Reason" [path [role "deleted" "Deleted"] "x"]]]] (fact "d")

/-- Its filtered feed, the reason's path condition written again from the
deletion's end: `w`, one with `x`, has `w = y->deleted: Deleted`. Its form's
condition has the path condition `y->deleted = x` and the same one written
`x = y->deleted`, one edge. -/
def deletedWithReasonBothEnds : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g",
    notExists [unknown "x" "Deleted" [path [role "document" "Document"] "d"],
               unknown "y" "Reason" [path [role "deleted" "Deleted"] "x"],
               unknown "w" "Deleted" [path [] "x", path [] "y" [role "deleted" "Deleted"]]]]] (fact "d")

/-- The reasons for a group's documents' deletions: `deletedWithReason`'s
facts at the top level, no condition. -/
def reasonOfDeletion : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
    unknown "x" "Deleted" [path [role "document" "Document"] "d"],
    unknown "y" "Reason" [path [role "deleted" "Deleted"] "x"]] (fact "y")

/-- The same with the reason's path condition written again from the
deletion's end, at the top level. -/
def reasonOfDeletionBothEnds : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
    unknown "x" "Deleted" [path [role "document" "Document"] "d"],
    unknown "y" "Reason" [path [role "deleted" "Deleted"] "x"],
    unknown "w" "Deleted" [path [] "x", path [] "y" [role "deleted" "Deleted"]]] (fact "y")

/-- A group's documents, for each `i` of `is` not deleted by a `Deleted{i}`
unless it is restored by a `Restored{i}`: `(g: Group) { d: Document [ d->group: Group = g,
!E { x1: Deleted1 [ x1->document: Document = d, !E { r1: Restored1 [ r1->deleted: Deleted1 = x1 ] } ] }, … ] } => d`.
Its conditions differ, so none is collapsed: with `n` of them it has
`2^(n+1) − 1` feeds (jinaga-spec#144). -/
def restorableBy (is : List Nat) : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" (path [role "group" "Group"] "g" :: is.map fun i =>
    notExists [unknown s!"x{i}" s!"Deleted{i}" [path [role "document" "Document"] "d",
      notExists [unknown s!"r{i}" s!"Restored{i}" [path [role "deleted" s!"Deleted{i}"] s!"x{i}"]]]])] (fact "d")

/-- A group's documents and, for each project of `ps`, the document's tags in
it: `(g: Group, p1: Project, …) { d: Document [ d->group: Group = g ] } =>
{ tagsp1 = { tp1: Tag [ tp1->document: Document = d, tp1->project: Project = p1 ] } => tp1, … }`.
With one project, `q`, it has 2 established feeds, the documents' and the
tags'; with `n`, it has `n + 1` feeds, each one of those 2 at other givens. -/
def projectTags (ps : List Name) : Specification :=
  spec ([("g", "Group")] ++ ps.map (·, "Project")) [unknown "d" "Document" [path [role "group" "Group"] "g"]]
    (.composite (.fact "document" "d" :: ps.map fun p =>
      .specification s!"tags{p}" [unknown s!"t{p}" "Tag" [path [role "document" "Document"] "d", path [role "project" "Project"] p]]
        (fact s!"t{p}")))

/-- A group's documents, not deleted unless restored, under `n` deletion
conditions that share `K` restorations (`R0 … R{K-1}`) and each have one of
their own (`S{i}`): `(g: Group) { d: Document [ d->group: Group = g,
!E { x1: Deleted [ x1->document: Document = d, !E { a1_0: R0 [ a1_0->deleted: Deleted = x1 ] }, …,
!E { s1: S1 [ s1->deleted: Deleted = x1 ] } ] }, … ] } => d`. The conditions
differ, so none is collapsed; their levels are one, and so are the shared
restorations. So the walk yields one feed along several paths: a filter
taken twice, and two conditions restored through the same restoration in
either order (jinaga-spec#144, the reviewer's family). -/
def sharedRestorations (n K : Nat) : Specification :=
  spec [("g", "Group")] [unknown "d" "Document" (path [role "group" "Group"] "g" :: (List.range' 1 n).map fun i =>
    notExists [unknown s!"x{i}" "Deleted" ([path [role "document" "Document"] "d"] ++
      (List.range K).map (fun j => notExists [unknown s!"a{i}_{j}" s!"R{j}" [path [role "deleted" "Deleted"] s!"x{i}"]]) ++
      [notExists [unknown s!"s{i}" s!"S{i}" [path [role "deleted" "Deleted"] s!"x{i}"]]])])] (fact "d")

/-- An author of the user's, not banned: `r: Author [ r->user: Jinaga.User = u, !E { x: Ban [ x->author: Author = r ] } ]`. -/
def unbannedAuthor : Match :=
  unknown "r" "Author" [path [role "user" "Jinaga.User"] "u", notExists [unknown "x" "Ban" [path [role "author" "Author"] "r"]]]

/-- A group's albums, the user's memberships in them, the user's authors not
banned, the memberships' photos not hidden, and the group's banners, the
matches in the order `order` of `[d, a, r, p, b]` (jinaga-spec#145):
`(g: Group, u: Jinaga.User) { d: Album [ d->group: Group = g ]
a: Membership [ a->album: Album = d, a->user: Jinaga.User = u ]
r: Author [ r->user: Jinaga.User = u, !E { x: Ban [ x->author: Author = r ] } ]
p: Photo [ p->membership: Membership = a, !E { h: Hidden [ h->photo: Photo = p ] } ]
b: Banner [ b->group: Group = g ] }`. The feed that stops at a photo's hiding
with the album, the membership and the author before the photo is joined
only by the membership, so the author's ban is cut after it. -/
def albumIn (order : List Nat) : Specification :=
  let ms := [unknown "d" "Album" [path [role "group" "Group"] "g"],
    unknown "a" "Membership" [path [role "album" "Album"] "d", path [role "user" "Jinaga.User"] "u"],
    unbannedAuthor,
    unknown "p" "Photo" [path [role "membership" "Membership"] "a",
      notExists [unknown "h" "Hidden" [path [role "photo" "Photo"] "p"]]],
    unknown "b" "Banner" [path [role "group" "Group"] "g"]]
  spec [("g", "Group"), ("u", "Jinaga.User")] (order.filterMap (ms[·]?)) (.composite [])

/-- A group's sites, not quarantined unless `albumIn`'s matches are found for
the quarantine (jinaga-spec#145): `(g: Group, u: Jinaga.User) { s: Site [ s->group = g,
!E { q: Quarantine [ q->site = s, !E { d: Album [ d->group = g ] a: Membership [ … ]
r: Author [ … ] p: Photo [ … ] b: Banner [ … ] } ] } ] } => s`. The restored level is
`albumIn`'s, entered after the site and its quarantine: whether its cuts are
joined reads the feed that enters it, through the match's conditions. -/
def restoredAlbum : Specification :=
  spec [("g", "Group"), ("u", "Jinaga.User")]
    [unknown "s" "Site" [path [role "group" "Group"] "g",
      notExists [unknown "q" "Quarantine" [path [role "site" "Site"] "s", notExists (albumIn [0, 1, 2, 3, 4]).matchList]]]]
    (fact "s")

/-- A group's facts of `n` types, none with a negative condition:
`(g: Group) { t0: T0 [ t0->group = g ] … } => t0`. Nothing cuts its level, so it
has one writing, found without enumerating the level's `2ⁿ` sets
(`prefixOrders`, jinaga-spec#145). -/
def plainMatches (n : Nat) : Specification :=
  spec [("g", "Group")] ((List.range n).map fun i => unknown s!"t{i}" s!"T{i}" [path [role "group" "Group"] "g"]) (fact "t0")

/-- Matches of three givens, in the order `order` of
`[r, a, e, b, k, l, c]` (jinaga-spec#145): the user's authors not banned,
the group's albums and banners, the venue's badges not banned to the author,
the keys of an author and a badge, the links of an album and a badge, and the
links' comments not hidden:
`(g: Group, u: Jinaga.User, v: Venue) { r: Author [ r->user = u, !E { x: Ban [ x->author = r ] } ]
a: Album [ a->group = g ] e: Banner [ e->group = g ]
b: Badge [ b->venue = v, !E { y: BadgeBan [ y->badge = b, y->author = r ] } ]
k: Key [ k->author = r, k->badge = b ] l: Link [ l->album = a, l->badge = b ]
c: Comment [ c->link = l, !E { h: Hidden [ h->comment = c ] } ] }`.
The badge's ban is joined to the author only once the badge is placed, by
the key or by the ban itself; placing the album or the link first, which a
greedy order prefers, cuts the author's ban as a product. -/
def jumpIn (order : List Nat) : Specification :=
  let ms := [unbannedAuthor,
    unknown "a" "Album" [path [role "group" "Group"] "g"],
    unknown "e" "Banner" [path [role "group" "Group"] "g"],
    unknown "b" "Badge" [path [role "venue" "Venue"] "v",
      notExists [unknown "y" "BadgeBan" [path [role "badge" "Badge"] "b", path [role "author" "Author"] "r"]]],
    unknown "k" "Key" [path [role "author" "Author"] "r", path [role "badge" "Badge"] "b"],
    unknown "l" "Link" [path [role "album" "Album"] "a", path [role "badge" "Badge"] "b"],
    unknown "c" "Comment" [path [role "link" "Link"] "l",
      notExists [unknown "h" "Hidden" [path [role "comment" "Comment"] "c"]]]]
  spec [("g", "Group"), ("u", "Jinaga.User"), ("v", "Venue")] (order.filterMap (ms[·]?)) (.composite [])

/-- The user's keys to a group and, as a child specification, the group's
albums, the user's authors not banned, and the group's banners
(jinaga-spec#145): `(g: Group, u: Jinaga.User) { k: Key [ k->group = g, k->user = u ] } =>
{ albums = { d: Album [ d->group = g ] r: Author [ r->user = u, !E { x: Ban [ x->author = r ] } ]
q: Banner [ q->group = g ] } }`. The child's feed that stops at the ban with
the album before the author is joined only through the parent's key. -/
def keyedAlbums : Specification :=
  spec [("g", "Group"), ("u", "Jinaga.User")]
    [unknown "k" "Key" [path [role "group" "Group"] "g", path [role "user" "Jinaga.User"] "u"]]
    (.composite [.specification "albums" [unknown "d" "Album" [path [role "group" "Group"] "g"], unbannedAuthor,
      unknown "q" "Banner" [path [role "group" "Group"] "g"]] (.composite [])])

/-- A group's albums, the user's keys to them, the user's authors not banned
unless the ban is lifted for the album, and the album's memberships of the
author not hidden (jinaga-spec#145):
`(g: Group, u: Jinaga.User) { d: Album [ d->group = g ] k: Key [ k->album = d, k->user = u ]
r: Author [ r->user = u, !E { x: Ban [ x->author = r, !E { z: Unban [ z->ban = x, z->album = d ] } ] } ]
a: Membership [ a->album = d, a->author = r, !E { h: Hidden [ h->membership = a ] } ] }`. Every
feed of a writing that joins every feed holds the key. -/
def keyedMemberships : Specification :=
  spec [("g", "Group"), ("u", "Jinaga.User")]
    [unknown "d" "Album" [path [role "group" "Group"] "g"],
      unknown "k" "Key" [path [role "album" "Album"] "d", path [role "user" "Jinaga.User"] "u"],
      unknown "r" "Author" [path [role "user" "Jinaga.User"] "u",
        notExists [unknown "x" "Ban" [path [role "author" "Author"] "r",
          notExists [unknown "z" "Unban" [path [role "ban" "Ban"] "x", path [role "album" "Album"] "d"]]]]],
      unknown "a" "Membership" [path [role "album" "Album"] "d", path [role "author" "Author"] "r",
        notExists [unknown "h" "Hidden" [path [role "membership" "Membership"] "a"]]]] (.composite [])

/-- `keyedMemberships`' feed with no key: `(g: Group, u: Jinaga.User) { d: Album [ d->group = g ]
r: Author [ r->user = u, !E { x: Ban [ x->author = r ] } ] a: Membership [ a->album = d, a->author = r ]
h: Hidden [ h->membership = a ] }`. Joined, but no writing of the rule that
joins every feed has it: the writing it is cut from cuts a product, the ban
without the key's join (`docs/findings.md`). -/
def keylessHiding : Specification :=
  spec [("g", "Group"), ("u", "Jinaga.User")]
    [unknown "d" "Album" [path [role "group" "Group"] "g"], unbannedAuthor,
      unknown "a" "Membership" [path [role "album" "Album"] "d", path [role "author" "Author"] "r"],
      unknown "h" "Hidden" [path [role "membership" "Membership"] "a"]] (fact "h")

structure EstablishedCase where
  name : String
  description : String
  rule : Rule
  /-- The requested feed of a request case; none for a load case. -/
  feed : Option Specification := none
  /-- A read whose feeds (`Specification.collapsed`, `Proof.feeds`) are each
  requested of the rule (jinaga-spec#143). -/
  read : Option Specification := none
  /-- The rule's share specification written another way, with the rule's
  user query: its established feeds, their feed keys and the read's
  admission are compared with the rule's (jinaga-spec#143). -/
  rewritten : Option Specification := none
  /-- Whether the vector gives whether the loader finds the rule connectable
  (`Rule.isConnectable`). -/
  connectable : Bool := false
  /-- Whether the vector gives how many of the read's feeds are distinct
  (`readDistinct`, by `Specification.feedKey`). -/
  countDistinct : Bool := false
  /-- A renaming of the read's labels, as pairs (`renamingOf`): the read
  renamed, whether the renaming is legal, whether the read is apart and the
  renamed read well formed, and,
  when both are well formed, whether their feeds have the same keys and the
  renamed read's admission (jinaga-spec#149). -/
  relabelBy : List (Name × Name) := []
  /-- Whether the vector gives the read's feeds cut at what each condition
  depends on (`dependentFeeds`, jinaga-spec#156), and its admission with them. -/
  dependentRead : Bool := false
  /-- The established feed mutants (`establishedMutants`) it must catch. -/
  catches : List String := []
  /-- Whether the generator checks `Rule.LosesNoFeed` and `Rule.KeepsItsFeeds`
  on the rule (`losesNoFeedWith`, `keepsItsFeedsWith`): they hold, and each
  writings mutant it catches but the one that keeps each joined feed of every
  writing breaks one of them (jinaga-spec#145). -/
  claims : Bool := false

/-- A group's documents, with a second group given and not used:
`(g: Group, h: Group) { d: Document [ d->group: Group = g ] } => d`. -/
def documentsOfFirstGroup : Specification :=
  spec [("g", "Group"), ("h", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"]] (fact "d")

/-- The rule of jinaga-spec#156: a group's documents, each unless deleted,
with the group's tags as a child specification:
`(g: Group) { d: Document [ d->group: Group = g, !E { x: Deleted [ x->document: Document = d ] } ] } => { document = d, tags = { t: Tag [ t->group: Group = g ] } => t }`. -/
def documentsWithTags : Specification :=
  spec [("g", "Group")]
    [unknown "d" "Document" [path [role "group" "Group"] "g",
      notExists [unknown "x" "Deleted" [path [role "document" "Document"] "d"]]]]
    (.composite [.fact "document" "d", .specification "tags" [unknown "t" "Tag" [path [role "group" "Group"] "g"]] (fact "t")])

def establishedCases : List EstablishedCase := [
  { name := "tagged-documents-read"
    description := "The rule `documentsWithTags` and the read `taggedDocuments`, the document written before the tag (jinaga-spec#156, counterexample 1). Its feeds, {d, x} and {d !x, t}, are each shared, so it is admitted, cut as written or at what each condition depends on (`dependentReadAdmitted`)."
    rule := { share := documentsWithTags, user := none }
    read := some (taggedDocuments false)
    dependentRead := true },
  { name := "tagged-documents-tag-first-read"
    description := "The rule `documentsWithTags` and the same read with the tag written first, which its scope allows (jinaga-spec#156, counterexample 1). Cut as written, the deletion's excluding feed is {t, d, x}, which no feed of the rule corresponds to: the read is refused, though it reads nothing the rule does not share. Cut at what the deletion depends on, it is {d, x}, and the read is admitted (`dependentReadAdmitted`), as it is written the other way."
    rule := { share := documentsWithTags, user := none }
    read := some (taggedDocuments true)
    dependentRead := true },
  { name := "load-swapped-givens"
    description := "The rule `pairedDocuments`: a pair of groups and a document of each, each not deleted, symmetric in its givens. Its 6 writing feeds make 5 established feeds. The feed that stops at `x`'s deletion and the one that stops at `y`'s are one feed only with the givens `a` and `b` swapped, so they are two established feeds: the rule's user query reads `a`, and under the one a reader's given is `a`, under the other `b`. A loader that keeps one feed of each class of isomorphism, ignoring which of the rule's givens each given is, keeps 3."
    rule := { share := pairedDocuments, user := some firstGroupMembers }
    catches := ["established: one feed of each isomorphism class, ignoring which given is which"]
    claims := true },
  { name := "load-three-tags"
    description := "The rule `threeTags`: three alike tags on a document, each not removed. Its connected writings order the tags every way, and many of their feeds differ only in which tag is which: its 24 writing feeds make 4 established feeds. A loader that drops a writing feed only when it is written alike keeps 21."
    rule := { share := threeTags, user := none }
    catches := ["established: drop a writing feed only when it is written alike"] },
  { name := "load-eight-negatives"
    description := "The rule with eight negative conditions on one match (`rule-with-eight-marks`, `unmarkedDocuments`), which the loader accepts: it refuses no rule for its size (jinaga-spec#113, jinaga-spec#134). Its 6930 writing feeds make 1025 established feeds, `1 + 8 · 2⁷`, each mark's type telling them apart."
    rule := { share := unmarkedDocuments, user := some groupMembers } },
  { name := "tied-givens-second-correspondence"
    description := "The rule `groupPair`, symmetric in its two givens of one type, and the same feed requested with its givens named otherwise. Both bijections of the givens are correspondences, in this order: `g1` as `a`, then `g1` as `b`. A rule whose user query reads `a` names a reader under only one of them (the fact read case of the same name), so every correspondence is kept, not the first."
    rule := { share := groupPair, user := some firstGroupMembers }
    feed := some groupPairRequested
    catches := ["established: keep only the first correspondence",
      "established: pair the givens in the order they are written"] },
  { name := "swapped-rule-givens"
    description := "The rule `pairedDocuments` and the feed `pairedDeletions`: a pair of groups, a document of the first, and its deletion. It is one with two established feeds: the one that stops at `x`'s deletion, `g1` as `a`, and the one that stops at `y`'s, `g1` as `b`. Under a user query that reads `a`, a member of the first group is named under the one and a member of the second under the other (the fact read case of the same name), so the request does not stop at the first established feed that corresponds."
    rule := { share := pairedDocuments, user := some firstGroupMembers }
    feed := some pairedDeletions
    catches := ["established: stop at the first established feed that corresponds",
      "established: every bijection of the givens once the feeds are equivalent, ignoring start facts",
      "request: histogram with the givens in the order they are written"] },
  { name := "counts-larger-than-every-feed"
    description := "The rule `undeletedDocuments`, whose feeds have at most two facts, and a requested feed of three: a group's documents, their comments and the comments' replies. The counts check leaves no established feed, so no correspondence is computed for this feed."
    rule := { share := undeletedDocuments, user := none }
    feed := some documentComments
    catches := ["established: compute a correspondence to every established feed"] },
  { name := "counts-other-roles"
    description := "The rule `undeletedDocuments` and a feed with as many facts as its feed that stops at the deletion, of the same types, the document reached through `owner` instead of `group`. The counts check refuses it on its roles alone, before any correspondence is computed."
    rule := { share := undeletedDocuments, user := none }
    feed := some ownedDeletions
    catches := ["established: count the facts only"] },
  { name := "counts-condition-twice"
    description := "The rule `undeletedDocuments` and its filtered feed with the negative condition written twice. Two alike conditions are one, as the canonical key reads conditions as a set, so the feed is one with the rule's filtered feed. A counts check that counted the conditions, not compared them as a set, would refuse it. The request is collapsed before it is labelled: the repeat dropped, it is no larger than the rule's feed, and the size check leaves it. Labelled as written, it is larger, and the size check would refuse it."
    rule := { share := undeletedDocuments, user := none }
    feed := some undeletedTwice
    catches := ["established: count the conditions", "request: skip the collapse"] },
  { name := "counts-fewer-givens"
    description := "The rule `groupPair`, a pair of two groups, and the feed `onePair`, a pair of one group requested with one given. Its form has the facts and roles of the rule's feed, two groups and a pair, but it uses one given, not two: the counts check compares the used givens' types too, and leaves no established feed."
    rule := { share := groupPair, user := none }
    feed := some onePair
    catches := ["established: counts ignore the used givens' types"] },
  { name := "symmetric-marks"
    description := "The rule `markedByRole`, five negative conditions of one type on one match told apart by their roles, and its feed that stops at the fourth mark, filtered by the four others written in reverse order. A mapping that pairs facts by type alone tries every pairing of the marks; colour refinement, which the canonical labelling runs, tells each mark by its role. The counts check leaves one of the 81 established feeds (`1 + 5 · 2⁴`, from 300 writing feeds), by the roles of the marks, and it corresponds."
    rule := { share := markedByRole, user := none }
    feed := some markedByRoleFeed },
  { name := "collapse-nested-repeat"
    description := "The rule `restorableDocuments`, a group's documents not deleted or restored, and its filtered feed with the restoration written twice inside the deletion. The request is collapsed innermost first: the repeat inside the deletion dropped, its size is 9; collapsed at the top level only, 12. A feed's filter holds no condition of its own (the rule's filtered feed is `!E { x: Deleted [ x->document = d ] }`), so no established feed's counts agree with this request, and it is refused before it is labelled either way: this vector pins the request's size. `collapse-edge-both-ends` catches the same mutant by admission, with a repeat inside a condition of a feed's filter."
    rule := { share := restorableDocuments, user := none }
    feed := some restorableTwice
    catches := ["request: collapse the top level only"] },
  { name := "collapse-conditions-that-differ"
    description := "The rule `flaggedPair`, the second of two documents while the first is not flagged, and the feed `flaggedPairBoth`, which flags the second too. Its two conditions' counts agree with the rule's one condition, so the counts check leaves the rule's filtered feed; but they are not one condition, so the request keeps both, is larger than that feed, and the size check refuses it. A collapse that dropped a condition whose counts agree with one before it would drop the second flag and admit a feed the rule does not have. Without the size check, the request would be labelled and correspond to nothing."
    rule := { share := flaggedPair, user := none }
    feed := some flaggedPairBoth
    catches := ["request: collapse conditions whose counts agree", "request: no size check"] },
  { name := "histogram-star-against-chain"
    description := "The rule `nodeChain`, a chain of three nodes under a group, and the feed `nodeStar`, a star of three. Their counts agree, three nodes and the roles `group` and `parent`, and they are of one size; but the star's first node has two children, and colour refinement tells it from every node of the chain. The histogram check refuses it before it is labelled."
    rule := { share := nodeChain, user := none }
    feed := some nodeStar
    catches := ["request: no histogram check"] },
  { name := "collapse-edge-both-ends"
    description := "The rule `deletedWithReason`, a group's documents not deleted with a reason, and its filtered feed with the reason's path condition written again from the deletion's end (`deletedWithReasonBothEnds`). The two are one edge, read from either end (`formEdgeKey`), so the request keeps one and is the rule's filtered feed, size 8, and corresponds. The repeat is inside the filter's condition, one level deep, where the counts check lets it through: collapsed at the top level only the request keeps both, size 9, and the size check refuses a feed the rule has; so does deduplicating path conditions as written, which does not see that the two are one."
    rule := { share := deletedWithReason, user := none }
    feed := some deletedWithReasonBothEnds
    catches := ["request: collapse the top level only", "request: deduplicate path conditions as written"] },
  { name := "collapse-edge-both-ends-top"
    description := "The rule `reasonOfDeletion`, the reasons for a group's documents' deletions, and its feed with the reason's path condition written again from the deletion's end, at the top level (`reasonOfDeletionBothEnds`). The request keeps one of the two, size 7, and corresponds; deduplicating path conditions as written keeps both, size 8, and the size check refuses it."
    rule := { share := reasonOfDeletion, user := none }
    feed := some reasonOfDeletionBothEnds
    catches := ["request: deduplicate path conditions as written"] },
  { name := "repeated-condition-rule"
    description := "The rule `undeletedTwice`, `undeletedDocuments` with its negative condition written twice under two labels (jinaga-spec#143). Its share specification is collapsed before its writings are taken (`Rule.connectedWritings`), so it has `undeletedDocuments`' 2 writing feeds and 2 established feeds. Built without the collapse, or collapsed only on the read's side, or with only conditions written alike collapsed (the two declare `x1` and `x2`), or with each feed collapsed after it is built, it has 3: the feed `d [!E {x1}], x2 [x2->document = d]` crosses the two copies, a feed `undeletedDocuments` does not have."
    rule := { share := undeletedTwice, user := none }
    catches := ["repeated: no collapse", "repeated: collapse the read only", "repeated: collapse conditions written alike",
      "repeated: collapse after building the feeds"]
    claims := true },
  { name := "repeated-condition-read"
    description := "The rule `undeletedDocuments` and the read `undeletedTwice`, which means what the rule's share specification means (jinaga-spec#143). The read is collapsed before its feeds are built, so its 2 feeds are the rule's, each shared, and the read is admitted. Built without the collapse, or collapsed only on the rule's side, or with only conditions written alike collapsed, or with each feed collapsed after it is built, the read has 3 feeds, the second of them `d [!E {x1}], x2 [x2->document = d]`, which no established feed of the rule corresponds to, so the read is refused under one writing of the rule and admitted under the other."
    rule := { share := undeletedDocuments, user := none }
    read := some undeletedTwice
    catches := ["repeated: no collapse", "repeated: collapse the rule only", "repeated: collapse conditions written alike",
      "repeated: collapse after building the feeds"] },
  { name := "repeated-condition-nested-rule"
    description := "The rule `restorableTwice`, the restoration written twice inside the deletion. The collapse is innermost first: the repeat inside the condition is dropped, and the rule has `restorableDocuments`' 3 writing feeds and 3 established feeds. Collapsed at the top level only, the two restorations are kept, and the rule has a writing feed more."
    rule := { share := restorableTwice, user := none }
    catches := ["repeated: collapse the top level only"] },
  { name := "repeated-condition-nested-read"
    description := "The rule `restorableDocuments` and the read `restorableTwice`. Collapsed innermost first, the read has the rule's 3 feeds, each shared. Collapsed at the top level only it has 4, two of them one feed (the restoration `r1` and the restoration `r2`): the requester chooses how many requests one read makes."
    rule := { share := restorableDocuments, user := none }
    read := some restorableTwice
    catches := ["repeated: collapse the top level only"] },
  { name := "repeated-conditions-that-differ"
    description := "The rule `flaggedPair` and the read `flaggedPairBoth`, whose two negative conditions have agreeing counts but flag different documents. They are not one condition, so the read keeps both: of its 3 feeds the first is shared, the two that read the second document's flag are not, and the read is refused. A collapse that dropped a condition whose counts agree with one before it would read `flaggedPair` instead, a read that means something else, and admit it."
    rule := { share := flaggedPair, user := none }
    read := some flaggedPairBoth
    catches := ["repeated: collapse conditions whose counts agree", "read: check every feed before deciding",
      "read: admit at the first shared feed"] },
  { name := "repeated-condition-reordered"
    description := "The rule with `linkedFromA` and then `linkedFromB`, one condition written from either end, and the same rule with the two in the other order (`rewritten`), which has the same normal form (the reviewer's counterexample on jinaga-spec#147). The share's normal form is collapsed, so both orders keep the same copy and have the same established feeds (`Rule.established_rewrites`), and the read with `linkedFromA` once is admitted under both. Collapsed as written, each keeps the copy written first, and the two orders have different established feeds, of the same feed keys."
    rule := { share := unlinkedDocuments [linkedFromA, linkedFromB], user := none }
    rewritten := some (unlinkedDocuments [linkedFromB, linkedFromA])
    read := some (unlinkedDocuments [linkedFromA])
    catches := ["repeated: collapse the share as written"]
    claims := true },
  { name := "repeated-condition-written-differently"
    description := "The rule with `linkedFromA` once, and the rule with `linkedFromB` and then `linkedFromA` (`rewritten`): the same rule with the condition written again from the other end. Their normal forms collapse to different normal forms, the second keeping the copy from `B`, so their established feeds differ as written; their feed keys are the same, and the read with `linkedFromA` once is admitted under both. That rules such as these always have established feeds of the same feed keys is not proved (`docs/findings.md`, \"A repeated condition is one condition\")."
    rule := { share := unlinkedDocuments [linkedFromA], user := none }
    rewritten := some (unlinkedDocuments [linkedFromB, linkedFromA])
    read := some (unlinkedDocuments [linkedFromA]) },
  { name := "repeated-condition-reused-labels"
    description := "The rule with `linkedFromA` and then the same condition written from `B` under the same labels `a` and `b` (`linkedFromBReused`), which well-formedness allows. The share binds each label twice, so it is not canonical, and the content read never reads it; the writings of its normal form renamed apart and collapsed bind each once and are canonical. The loader compares a writing with the share only at the share's canonical descendants (`Specification.readsAs`), so it finds the rule connectable, as it did before the collapse, and the read with `linkedFromA` once is admitted. Compared at every descendant, the share's correspondences (none) differ from the writing's, and the rule would be refused as not connectable."
    rule := { share := unlinkedDocuments [linkedFromA, linkedFromBReused], user := none }
    read := some (unlinkedDocuments [linkedFromA])
    connectable := true
    catches := ["repeated: compare a writing with the share at every descendant, canonical or not"] },
  { name := "renamed-read"
    description := "The rule `undeletedDocuments` and the read `undeletedDocuments` with `x` named `x1` and `d` named `doc` (jinaga-spec#149). The renaming is legal, the read is apart and the renamed read well formed, so the renamed read's feeds are the read's feeds renamed and have the same keys (`Specification.readKeys_relabel`), and it is admitted as the read is (`Policy.shares_sameRead`). Keyed by their text, the two reads' feeds differ."
    rule := { share := undeletedDocuments, user := none }
    read := some undeletedDocuments
    relabelBy := [("x", "x1"), ("d", "doc")]
    catches := ["renaming: key a read's feeds by their text"] },
  { name := "renamed-read-child"
    description := "The rule `documentsWithComments` and the same specification as the read, whose comments are a child specification, with `d` named `e` and `c` named `k` (jinaga-spec#149). The renaming reaches into the child specification, so the renamed read is well formed, its feeds have the read's keys, and both are admitted. Renamed at the top level only, the child still names `d`, which is no longer in scope, and declares `c`, which its projection no longer names: the renamed read is not well formed."
    rule := { share := documentsWithComments, user := none }
    read := some documentsWithComments
    relabelBy := [("d", "e"), ("c", "k")]
    catches := ["renaming: relabel skips child specifications"]
    claims := true },
  { name := "renaming-onto-a-given"
    description := "The read `documentsOfFirstGroup`, which declares the given `h` and does not use it, with `d` named `h` (jinaga-spec#149). The renaming names an unknown as a given, so it is not legal (`Specification.LegalRenaming`), and the renamed read is not well formed. A legality check that tells apart the labels of the matches and projection but not the givens' names finds it legal."
    rule := { share := undeletedDocuments, user := none }
    read := some documentsOfFirstGroup
    relabelBy := [("d", "h")]
    catches := ["renaming: legality ignores the givens' names"] },
  { name := "renaming-merges-labels"
    description := "The read `undeletedDocuments` with `x` named `d` (jinaga-spec#149): two labels made one, so the renaming is not legal, and the renamed read is not well formed. A legality check that only keeps the givens finds it legal."
    rule := { share := undeletedDocuments, user := none }
    read := some undeletedDocuments
    relabelBy := [("x", "d")]
    catches := ["renaming: legality without injectivity"] },
  { name := "renaming-moves-a-given"
    description := "The read `undeletedDocuments` with its given `g` named `h` where its matches name it (jinaga-spec#149). A renaming keeps the givens, as the read's facts are bound to them by name, so it is not legal, and the renamed read names `h`, which is not in scope. A legality check that only tells labels apart finds it legal."
    rule := { share := undeletedDocuments, user := none }
    read := some undeletedDocuments
    relabelBy := [("g", "h")]
    catches := ["renaming: legality lets a given be renamed"] },
  { name := "renaming-a-read-not-apart"
    description := "The read with `linkedFromA` and then the same condition from `B` under the same labels (`linkedFromBReused`), with `d` named `e` (jinaga-spec#149). It declares `a` and `b` twice, so it is not apart, and a renaming is a generator of `SameRead` only from a read apart (`ReadStep.rename`): no theorem says the renamed read is decided alike. On this read it is. The two are one read by collapsing, renaming the collapsed read, and collapsing back, if the renamed read collapses to the collapsed read renamed; that holds here when evaluated, but is not proved, for this read or in general (`docs/findings.md`, \"One read, written several ways\")."
    rule := { share := unlinkedDocuments [linkedFromA], user := none }
    read := some (unlinkedDocuments [linkedFromA, linkedFromBReused])
    relabelBy := [("d", "e")] },
  { name := "renaming-moves-onto-another-given"
    description := "The read `documentsOfFirstGroup`, a document of the first of two groups, with the first given `g` named `h` where its matches name it (jinaga-spec#149). Both reads are well formed and apart, but the renamed read reads the documents of the second group: the renaming is not legal, as it does not keep the givens, and the keys of the two reads' feeds differ. A renaming that moves a given is not one writing of a read."
    rule := { share := undeletedDocuments, user := none }
    read := some documentsOfFirstGroup
    relabelBy := [("g", "h")] },
  { name := "renaming-to-a-reserved-name"
    description := "The read `undeletedDocuments` with `x` named `__x` (jinaga-spec#149). The renaming is legal, as it keeps the givens and tells the labels apart, but the renamed read is not well formed: `__` begins the names the spec reserves for itself. So `ReadStep.rename` asks, besides legality, that the renamed read be well formed."
    rule := { share := undeletedDocuments, user := none }
    read := some undeletedDocuments
    relabelBy := [("x", "__x")] },
  { name := "cut-order-product-elsewhere"
    description := "The rule and the read `albumIn [0, 1, 2, 3, 4]`: an album, the user's membership in it, the user's author not banned, a photo of the membership not hidden, and a banner (jinaga-spec#145). The read's feed that stops at the photo's hiding holds the album, the membership and the author before the photo. The rule's writings take that set in an order whose every cut so far is joined, the membership before the author (`prefixOrders`), so every writing of the rule (`rewritten`, the banner first and the author last) has that feed, and the read is admitted. Taken in its first order, the album, the author, the membership, the set cuts the author's ban with the album and the author alone, a product: the writing does not join every feed and is dropped, and with it the feed, so the read is refused under every writing of the rule."
    rule := { share := albumIn [0, 1, 2, 3, 4], user := none }
    read := some (albumIn [0, 1, 2, 3, 4])
    rewritten := some (albumIn [4, 0, 1, 3, 2])
    catches := ["writings: each cut set in its first order"]
    claims := true },
  { name := "jump"
    description := "The rule `jumpIn [0, 1, 2, 3, 4, 5, 6]` and the read `jumpIn [0, 3, 4, 1, 5, 6, 2]`: the author, the badge, the key, the album, the link, the comment, the banner (jinaga-spec#145). Its feed that stops at the comment's hiding holds every match but the banner. An order of that set with every cut so far joined places the badge before the album and the link: the album placed first joins nothing, and the link placed before the badge's ban is cut leaves the ban joined to the author only through the badge. The rule's writings find one (`prefixOrders`), and the read is admitted. Placed in its first order, or greedily, each step taking the first match whose cut is joined there, the set's order cuts the author's ban or the badge's as a product, and the read is refused."
    rule := { share := jumpIn [0, 1, 2, 3, 4, 5, 6], user := none }
    read := some (jumpIn [0, 3, 4, 1, 5, 6, 2])
    catches := ["writings: each cut set in its first order", "writings: each cut set placed greedily"]
    claims := true },
  { name := "child-context"
    description := "The rule and the read `keyedAlbums`: the user's keys to a group and, as a child specification, the group's albums, the user's authors not banned, and the group's banners (jinaga-spec#145). The child's feed that stops at the ban with the album placed before the author holds the parent's key, which joins the album to the author; the child's orders are chosen in the context of the partial feeds that enter it (`levelThrough`), so the rule has the feed and the read is admitted. Chosen with no enclosing context, the album and the author are a product, the order is dropped, and the read is refused."
    rule := { share := keyedAlbums, user := none }
    read := some keyedAlbums
    catches := ["writings: prefix sets with no enclosing context"]
    claims := true },
  { name := "restored-album"
    description := "The rule and the read `restoredAlbum`: a group's sites, not quarantined unless `albumIn`'s matches are found for the quarantine (jinaga-spec#145). The restored level, `albumIn`'s matches, is a sequence of a match's conditions: its orders are chosen in the context of the feed that enters it, the site and its quarantine, so that the album, under the group, and the author, under the user, are joined through the site (`levelThrough`, `negThrough`). The rule has 35 writing feeds, 11 established, and the read is admitted. Chosen with no context entering a match's conditions, the restored level's every cut is a product, no writing joins every feed, the rule has no writing feed, and the read is refused."
    rule := { share := restoredAlbum, user := none }
    read := some restoredAlbum
    catches := ["writings: prefix sets with no context entering a match's conditions"]
    claims := true },
  { name := "load-many-plain-matches"
    description := "The rule `plainMatches 33`: 33 matches under the group, none with a negative condition (jinaga-spec#145). Nothing cuts its level, so its one writing is its first order, each match in its only writing, and the level's 2^33 sets are not enumerated (`prefixOrders`): 1 writing feed, 1 established feed. A port that fills the prefix sets of every sequence cannot load it: 2^33 sets, more than an array holds."
    rule := { share := plainMatches 33, user := none } },
  { name := "keyless-hiding"
    description := "The rule `keyedMemberships` and the requested feed `keylessHiding`: the album, the author not banned, the membership and its hiding, with no key (jinaga-spec#145). The rule's only order that joins every feed places the key before the author: placed after, the feed that stops at the author's ban, unless lifted for the album, is a product. So no established feed is keyless, and the request is refused. Keeping each joined feed of every writing, whether or not the writing joins every feed, establishes the keyless feed, which a ban the user cannot see changes: an author's active ban, with no key, filters the feed (`admits_local`, T6)."
    rule := { share := keyedMemberships, user := none }
    feed := some keylessHiding
    catches := ["writings: keep each joined feed of every writing"]
    claims := true },
  { name := "read-restorable-twelve"
    description := "The rule `restorableBy [1]`, a group's documents not deleted unless restored, and the read `restorableBy [1, …, 12]` with 12 such conditions, each of other types (jinaga-spec#144). The read has 2^13 − 1 = 8191 feeds, chosen by the requester and bounded by nothing in the policy. They are checked in the order the walk yields them, and the read is refused at the second, the first that reads `Deleted2`: 2 checked. Checking every feed before deciding checks 8191."
    rule := { share := restorableBy [1], user := none }
    read := some (restorableBy (List.range' 1 12))
    catches := ["read: check every feed before deciding"] },
  { name := "read-many-children"
    description := "The rule `projectTags [q]`, a group's documents and their tags in a project, with 2 established feeds, and the read `projectTags [p1, p2, p3, p4]`, the tags in each of 4 projects (jinaga-spec#144). Its 5 feeds are distinct, each shared, the 4 tag feeds by one established feed at different givens, and the read is admitted. So a read has more distinct feeds than its policy has established feeds: a limit of a read's feeds to the rule's established feeds refuses a read the policy admits (docs/findings.md)."
    rule := { share := projectTags ["q"], user := none }
    read := some (projectTags ["p1", "p2", "p3", "p4"])
    catches := ["read: refuse a read with more feeds than the rule has established feeds"]
    claims := true },
  { name := "read-shared-restorations"
    description := "The rule and the read `sharedRestorations 3 1`: three deletion conditions sharing one restoration, each with one of its own (jinaga-spec#144). The read has 40 feeds, of which 31 are distinct (`readDistinct`): the walk yields some feeds along more than one path. The read is admitted, and all 40 are checked. With n conditions and K shared restorations the feeds grow as (K + 2)^n and the distinct ones as about 2^n · C(n + K, K) (121 and 75 at n = 4, K = 1, measured with the port; the rule's load takes too long for a vector there). Whether the walk can yield each distinct feed once is open, jinaga-spec#151 (docs/findings.md, D6)."
    rule := { share := sharedRestorations 3 1, user := none }
    read := some (sharedRestorations 3 1)
    countDistinct := true }
]

end JinagaSpec
