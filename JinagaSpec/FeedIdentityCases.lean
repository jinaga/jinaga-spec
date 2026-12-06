import JinagaSpec.FeedIdentity
import JinagaSpec.ContentCases

/-!
# Feed identity vectors (jinaga-spec#115)

Feeds for the feed identity vectors (`vectors/feed-identity/`): pairs that
are one feed written two ways, which must have one identity, and pairs that
are not, which must not. Each feed is a specification with no projection and
the fact each given starts from, by name, as jinaga.js's `computeFeedHash`
takes them. A case with no other feed has no identity (`Feed.of`).
-/
namespace JinagaSpec

open JinagaSpec.Build

/-- A specification as a feed: no projection. -/
def feedOf (given : List (Name × Name)) (ms : List Match) : Specification := spec given ms (.composite [])

def groupA : FactRef := { type := "Group", hash := "hashOfGroupA" }
def groupB : FactRef := { type := "Group", hash := "hashOfGroupB" }

/-- A group's documents and its members, two sibling matches, the documents
first or the members first. -/
def documentsAndMembers (membersFirst : Bool) : Specification :=
  let d := unknown "d" "Document" [path [role "group" "Group"] "g"]
  let m := unknown "m" "Member" [path [role "group" "Group"] "g"]
  feedOf [("g", "Group")] (if membersFirst then [m, d] else [d, m])

def alice : FactRef := { type := "Jinaga.User", hash := "hashOfAlice" }
def plan : FactRef := { type := "Document", hash := "hashOfPlan" }

/-- A user's memberships in a group, the givens declared user first or group
first. -/
def membershipsOf (userFirst : Bool) : Specification :=
  feedOf (if userFirst then [("u", "Jinaga.User"), ("g", "Group")] else [("g", "Group"), ("u", "Jinaga.User")])
    [unknown "m" "Member" [path [role "group" "Group"] "g", path [role "user" "Jinaga.User"] "u"]]

/-- Documents primary in `a`, secondary in `b` and tertiary in `c`, the
givens declared in that order or the reverse. -/
def primarySecondaryTertiary (reversed : Bool) : Specification :=
  let given := [("a", "Group"), ("b", "Group"), ("c", "Group")]
  feedOf (if reversed then given.reverse else given)
    [unknown "d" "Document" [path [role "primary" "Group"] "a", path [role "secondary" "Group"] "b",
      path [role "tertiary" "Group"] "c"]]

def groupC : FactRef := { type := "Group", hash := "hashOfGroupC" }

/-- The documents in each of three groups: every exchange of the givens is a
symmetry. -/
def documentsInAll : Specification :=
  feedOf [("a", "Group"), ("b", "Group"), ("c", "Group")]
    [unknown "d" "Document" [path [role "group" "Group"] "a", path [role "group" "Group"] "b",
      path [role "group" "Group"] "c"]]

/-- A chain of three groups, `a`, `b`, `c`, a document in each two
neighbours: exchanging the ends is the only symmetry other than none. -/
def chainOfGroups : Specification :=
  feedOf [("a", "Group"), ("b", "Group"), ("c", "Group")]
    [unknown "d" "Document" [path [role "group" "Group"] "a", path [role "group" "Group"] "b"],
     unknown "e" "Document" [path [role "group" "Group"] "b", path [role "group" "Group"] "c"]]

/-- A feed case: a feed and, for a pair, another, with whether the two are one
feed (`same`). A start lists the fact of each given by name; a given it
leaves out has no fact, and the feed no identity (`Feed.of`). -/
structure FeedIdentityCase where
  name : String
  description : String
  feed : Specification
  start : List (Name × FactRef)
  other : Option (Specification × List (Name × FactRef)) := none
  same : Bool := true

def feedIdentityCases : List FeedIdentityCase := [
  { name := "swapped-sibling-matches"
    description := "A group's documents and its members, two sibling matches, written in either order: one feed, so one identity. jinaga.js's `computeFeedHash` numbers the skeleton in written order and gives two."
    feed := documentsAndMembers false, start := [("g", groupA)]
    other := some (documentsAndMembers true, [("g", groupA)]) },
  { name := "swapped-conditions"
    description := "A group's documents neither deleted nor hidden, the two negative conditions in either order: one identity. jinaga.js gives two."
    feed := { liveVisibleDocuments true with projection := .composite [] }, start := [("g", groupA)]
    other := some ({ liveVisibleDocuments false with projection := .composite [] }, [("g", groupA)]) },
  { name := "renamed"
    description := "The documents and members feed with every label renamed, the given included: one identity."
    feed := documentsAndMembers false, start := [("g", groupA)]
    other := some (feedOf [("group", "Group")] [unknown "doc" "Document" [path [role "group" "Group"] "group"],
      unknown "member" "Member" [path [role "group" "Group"] "group"]], [("group", groupA)]) },
  { name := "givens-in-another-order"
    description := "Documents primary in `a` and secondary in `b`, and the same with the givens declared `b` first, each given starting from the same group as before: one feed, one identity. Taking the start facts in the order the givens are written gives two, and so does jinaga.js."
    feed := { primaryAndSecondary with projection := .composite [] }, start := [("a", groupA), ("b", groupB)]
    other := some ({ primaryAndSecondary with given := primaryAndSecondary.given.reverse, projection := .composite [] },
      [("a", groupA), ("b", groupB)]) },
  { name := "different-forms"
    description := "A group's documents, and its members: two forms, two identities, from the same group."
    feed := feedOf [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"]], start := [("g", groupA)]
    other := some (feedOf [("g", "Group")] [unknown "m" "Member" [path [role "group" "Group"] "g"]], [("g", groupA)])
    same := false },
  { name := "different-start-facts"
    description := "A group's documents, from group A and from group B: one form, two identities. Ignoring the start facts gives one."
    feed := documentsAndMembers false, start := [("g", groupA)]
    other := some (documentsAndMembers false, [("g", groupB)]), same := false },
  { name := "group-in-the-tuple"
    description := "A group's documents, and the same with the group in the tuple as `x`, `x = g`: the second feed delivers the group as well, so two identities. Merging `x` into the given, which ignores the tuple, gives one."
    feed := { documentsInGroup with projection := .composite [] }, start := [("g", groupA)]
    other := some ({ documentsBesideItsGroup with projection := .composite [] }, [("g", groupA)]), same := false },
  { name := "symmetric-givens"
    description := "The documents in both of two groups, `d->group = a, d->group = b`, from A and B, and from B and A: exchanging the givens is a symmetry of the feed, so the two assignments are one feed, with one identity. Colouring the givens by type alone and listing their start facts in the order the labelling numbers them gives two, and so does ordering the givens by the first assignment that gives the least form. jinaga.js gives two."
    feed := { documentsInBoth with projection := .composite [] }, start := [("a", groupA), ("b", groupB)]
    other := some ({ documentsInBoth with projection := .composite [] }, [("a", groupB), ("b", groupA)]) },
  { name := "symmetric-three-givens"
    description := "The documents in each of three groups from A, B and C, and from C, A and B: every exchange of the givens is a symmetry of the feed, so one feed, one identity. Colouring the givens by type alone and listing their start facts in the order the labelling numbers them gives two."
    feed := documentsInAll, start := [("a", groupA), ("b", groupB), ("c", groupC)]
    other := some (documentsInAll, [("a", groupC), ("b", groupA), ("c", groupB)]) },
  { name := "chain-reversed"
    description := "A chain of three groups with a document in each two neighbours, from A, B and C, and from C, B and A: exchanging the ends is a symmetry of the feed, so one feed, one identity."
    feed := chainOfGroups, start := [("a", groupA), ("b", groupB), ("c", groupC)]
    other := some (chainOfGroups, [("a", groupC), ("b", groupB), ("c", groupA)]) },
  { name := "chain-other-middle"
    description := "The chain of three groups from A, B and C, and from B, A and C: no symmetry moves the middle, so two feeds, two identities."
    feed := chainOfGroups, start := [("a", groupA), ("b", groupB), ("c", groupC)]
    other := some (chainOfGroups, [("a", groupB), ("b", groupA), ("c", groupC)]), same := false },
  { name := "swapped-givens"
    description := "Documents primary in `a` and secondary in `b`, from A and B, and from B and A: no symmetry exchanges the givens, so two feeds, two identities."
    feed := { primaryAndSecondary with projection := .composite [] }, start := [("a", groupA), ("b", groupB)]
    other := some ({ primaryAndSecondary with projection := .composite [] }, [("a", groupB), ("b", groupA)])
    same := false },
  { name := "givens-of-two-types"
    description := "A user's memberships in a group, the givens declared user first and group first: one identity. The labelling distinguishes the givens by type and start fact, however they are written. jinaga.js gives two."
    feed := membershipsOf false, start := [("g", groupA), ("u", alice)]
    other := some (membershipsOf true, [("g", groupA), ("u", alice)]) },
  { name := "alias-in-either-order"
    description := "The document `d`, if it is in `g`, as `x [x->group = g, x = d]` and as `x [x = d, x->group = g]`: one canonical form, in which `x` is merged with the given `d`, so one identity. jinaga.js gives two."
    feed := { aliasAfterPath with projection := .composite [] }, start := [("g", groupA), ("d", plan)]
    other := some ({ aliasBeforePath with projection := .composite [] }, [("g", groupA), ("d", plan)]) },
  { name := "unused-given"
    description := "A group's documents, and the same with a second given `h` that no match uses, from either group: the form is taken inside the givens the matches use, so one feed, one identity. Numbering every given, used or not, gives two."
    feed := feedOf [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"]], start := [("g", groupA)]
    other := some (feedOf [("g", "Group"), ("h", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"]],
      [("g", groupA), ("h", groupB)]) },
  { name := "tied-givens"
    description := "Documents primary in `a` and secondary in `b`, both from group A, and the same with the givens declared `b` first: one feed, one identity. The two givens have one type and one start fact, so only the form tells them apart, which the canonical labelling does. Under the design before jinaga-spec#129, which keyed the form inside each ordering of the givens, taking the first ordering the givens' types and start facts allow, rather than the least key, gives two."
    feed := { primaryAndSecondary with projection := .composite [] }, start := [("a", groupA), ("b", groupA)]
    other := some ({ primaryAndSecondary with given := primaryAndSecondary.given.reverse, projection := .composite [] },
      [("a", groupA), ("b", groupA)]) },
  { name := "three-tied-givens"
    description := "Documents primary in `a`, secondary in `b` and tertiary in `c`, from A, A and B, and the same with the givens declared `c, b, a`, so their start facts written B, A, A: one feed, one identity. `a` and `b` tie; `c`, with another start fact, is told apart by its colour."
    feed := primarySecondaryTertiary false, start := [("a", groupA), ("b", groupA), ("c", groupB)]
    other := some (primarySecondaryTertiary true, [("a", groupA), ("b", groupA), ("c", groupB)]) },
  { name := "swapped-out-of-scope"
    description := "A group's documents and their comments, `d [d->group = g]` then `c [c->document = d]`, and the same with the two matches swapped. Swapping is a writing (`Specification.Rewrites`), and the forms are equivalent (`Specification.form_rewrites`), but the swapped feed names `d` before declaring it, so it is not canonical (`Specification.canonical` asks that each match name only labels in scope) and has no identity (`Feed.of`). A writing of a canonical feed need not be canonical."
    feed := feedOf [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
      unknown "c" "Comment" [path [role "document" "Document"] "d"]], start := [("g", groupA)]
    other := some (feedOf [("g", "Group")] [unknown "c" "Comment" [path [role "document" "Document"] "d"],
      unknown "d" "Document" [path [role "group" "Group"] "g"]], [("g", groupA)])
    same := false },
  { name := "missing-start"
    description := "A feed whose given has no start fact: no feed, so no identity (`Feed.of`)."
    feed := documentsAndMembers false, start := [("h", groupA)] },
  { name := "not-canonical"
    description := "A feed that declares `d` twice: it cannot be put in canonical form (`Specification.canonical`), so it has no identity (`Feed.of`)."
    feed := feedOf [("g", "Group")] [unknown "d" "Document" [path [role "group" "Group"] "g"],
      unknown "d" "Document" [path [role "group" "Group"] "g"]], start := [("g", groupA)] }
]

end JinagaSpec
