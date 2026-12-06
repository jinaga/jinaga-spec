import JinagaSpec.ContentCases

/-!
# Established feed vectors (jinaga-spec#134)

Rules and requested feeds for the established feed vectors
(`vectors/established/`). A **load** case pins a rule's established feeds
(`Rule.established`): how many writing feeds there are, how many established
feeds they make, and, when there are few, each one's text. A **request** case
adds a requested feed and pins which established feeds the counts check
leaves (`Rule.candidates`) and every correspondence of the feed to each
(`Specification.correspondences`). Each case names the mutants of the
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

structure EstablishedCase where
  name : String
  description : String
  rule : Rule
  /-- The requested feed of a request case; none for a load case. -/
  feed : Option Specification := none
  /-- The established feed mutants (`establishedMutants`) it must catch. -/
  catches : List String := []

def establishedCases : List EstablishedCase := [
  { name := "load-swapped-givens"
    description := "The rule `pairedDocuments`: a pair of groups and a document of each, each not deleted, symmetric in its givens. Its 6 writing feeds make 5 established feeds. The feed that stops at `x`'s deletion and the one that stops at `y`'s are one feed only with the givens `a` and `b` swapped, so they are two established feeds: the rule's user query reads `a`, and under the one a reader's given is `a`, under the other `b`. A loader that keeps one feed of each class of isomorphism, ignoring which of the rule's givens each given is, keeps 3."
    rule := { share := pairedDocuments, user := some firstGroupMembers }
    catches := ["established: one feed of each isomorphism class, ignoring which given is which"] },
  { name := "load-three-tags"
    description := "The rule `threeTags`: three alike tags on a document, each not removed. Its connected writings order the tags every way, and many of their feeds differ only in which tag is which: its 24 writing feeds make 4 established feeds. A loader that drops a writing feed only when it is written alike keeps 21."
    rule := { share := threeTags, user := none }
    catches := ["established: drop a writing feed only when it is written alike"] },
  { name := "load-eight-negatives"
    description := "The rule with eight negative conditions on one match (`rule-with-too-many-writings`, `unmarkedDocuments`), which the loader still refuses for its writings (jinaga-spec#113; removing that refusal is the second phase of jinaga-spec#134). Its 6930 writing feeds make 1025 established feeds, `1 + 8 · 2⁷`, each mark's type telling them apart."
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
      "established: every bijection of the givens once the feeds are equivalent, ignoring start facts"] },
  { name := "counts-larger-than-every-feed"
    description := "The rule `undeletedDocuments`, whose feeds have at most two facts, and a requested feed of three: a group's documents, their comments and the comments' replies. The counts check leaves no established feed, so no correspondence is computed for this feed. A feed whose counts agree with an established feed's is still labelled itself, at a cost the policy's counts bound only by its number of facts, and a feed that repeats a condition is not bounded by them at all (docs/findings.md, \"Established feeds\", Cost)."
    rule := { share := undeletedDocuments, user := none }
    feed := some documentComments
    catches := ["established: compute a correspondence to every established feed"] },
  { name := "counts-other-roles"
    description := "The rule `undeletedDocuments` and a feed with as many facts as its feed that stops at the deletion, of the same types, the document reached through `owner` instead of `group`. The counts check refuses it on its roles alone, before any correspondence is computed."
    rule := { share := undeletedDocuments, user := none }
    feed := some ownedDeletions
    catches := ["established: count the facts only"] },
  { name := "counts-condition-twice"
    description := "The rule `undeletedDocuments` and its filtered feed with the negative condition written twice. Two alike conditions are one, as the canonical key reads conditions as a set, so the feed is one with the rule's filtered feed. A counts check that counted the conditions, not compared them as a set, would refuse it."
    rule := { share := undeletedDocuments, user := none }
    feed := some undeletedTwice
    catches := ["established: count the conditions"] },
  { name := "counts-fewer-givens"
    description := "The rule `groupPair`, a pair of two groups, and the feed `onePair`, a pair of one group requested with one given. Its form has the facts and roles of the rule's feed, two groups and a pair, but it uses one given, not two: the counts check compares the used givens' types too, and leaves no established feed."
    rule := { share := groupPair, user := none }
    feed := some onePair
    catches := ["established: counts ignore the used givens' types"] },
  { name := "symmetric-marks"
    description := "The rule `markedByRole`, five negative conditions of one type on one match told apart by their roles, and its feed that stops at the fourth mark, filtered by the four others written in reverse order. A mapping that pairs facts by type alone tries every pairing of the marks; colour refinement, which the canonical labelling runs, tells each mark by its role. The counts check leaves one of the 81 established feeds (`1 + 5 · 2⁴`, from 300 writing feeds), by the roles of the marks, and it corresponds."
    rule := { share := markedByRole, user := none }
    feed := some markedByRoleFeed }
]

end JinagaSpec
