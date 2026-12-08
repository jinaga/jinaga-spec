import JinagaSpec.Cases
import JinagaSpec.EstablishedCases
import JinagaSpec.ProductFree

/-!
# Well-formed specifications option B refuses (jinaga-spec#156)

Each is well formed, and violates `productFree` or `bridged`
(`ProductFree.lean`): cut at what each condition depends on, one of its feeds
would be a product. The generator writes them with the well-formedness
vectors, which state `productFree` and `bridged` for every specification.
-/
namespace JinagaSpec

open Build in
/-- A group's documents with a note and its tags with a note, each note's
condition declaring `x` (jinaga-spec#156, review): the two conditions are
siblings, so the reuse is well formed. Joined by name, `level` would join the
two notes; renamed apart, the document and the tag are joined only through
the given. -/
def notedDocumentsAndTags : Specification :=
  spec [("g", "Group")]
    [unknown "d" "Doc" [path [role "group" "Group"] "g", exists' [unknown "x" "Note" [path [role "doc" "Doc"] "d"]]],
     unknown "t" "Tag" [path [role "group" "Group"] "g", exists' [unknown "x" "Note2" [path [role "tag" "Tag"] "t"]]]]
    (.composite [.fact "d" "d", .fact "t" "t"])

open Build in
/-- The comments on a group's noted documents by a user's authors not banned,
the note's condition and the ban's both declaring `x` (jinaga-spec#156,
review). -/
def notedComments : Specification :=
  spec [("g", "Group"), ("u", "Jinaga.User")]
    [unknown "d" "Document" [path [role "group" "Group"] "g", exists' [unknown "x" "Note" [path [role "doc" "Document"] "d"]]],
     unknown "a" "Author" [path [role "user" "Jinaga.User"] "u", notExists [unknown "x" "Ban" [path [role "author" "Author"] "a"]]],
     unknown "c" "Comment" [path [role "doc" "Document"] "d", path [role "author" "Author"] "a"]] (fact "c")

open Build in
/-- A group's documents unless the group is closed (jinaga-spec#156, review). -/
def documentsUnlessClosed : Specification :=
  spec [("g", "Group")]
    [unknown "d" "Doc" [path [role "group" "Group"] "g", notExists [unknown "x" "Closed" [path [role "group" "Group"] "g"]]]]
    (fact "d")

open Build in
/-- A group's `x`s unless noted, its `w`s, and the `y`s of an `x` and a `w`,
the `y`–`w` condition written on `y` (jinaga-spec#156). -/
def bridgedAsWritten : Specification :=
  spec [("g", "Group")]
    [unknown "x" "X" [path [role "group" "Group"] "g", notExists [unknown "n" "N" [path [role "x" "X"] "x"]]],
     unknown "w" "W" [path [role "group" "Group"] "g"],
     unknown "y" "Y" [path [role "x" "X"] "x", path [role "w" "W"] "w"]]
    (.composite [.fact "x" "x", .fact "w" "w", .fact "y" "y"])

open Build in
/-- A group's documents unless deleted, and its tags with a label of the
document (jinaga-spec#156). -/
def labelledTags : Specification :=
  spec [("g", "Group")]
    [unknown "d" "Document" [path [role "group" "Group"] "g", notExists [unknown "x" "Deleted" [path [role "document" "Document"] "d"]]],
     unknown "t" "Tag" [path [role "group" "Group"] "g",
       exists' [unknown "l" "Label" [path [role "document" "Document"] "d", path [role "tag" "Tag"] "t"]]]]
    (.composite [.fact "document" "d", .fact "tag" "t"])

def productCases : List WellFormedCase := [
  { name := "sibling-notes-share-a-name"
    description := "A group's documents with a note and its tags with a note, the two sibling conditions each declaring x, which well-formedness allows. Read by name, the notes would join the document to the tag; renamed apart (`withDistinctLabels`), as the checks read it, the document and the tag are joined only through the given, a product."
    source := "jinaga/jinaga-spec#156, review"
    spec := notedDocumentsAndTags
    violates := ["productFree"] },
  { name := "noted-comments-share-a-name"
    description := "The comments on a group's noted documents by a user's authors not banned, the note's and the ban's conditions both declaring x. Read by name, the note would join the ban to the document. Renamed apart, the feed that stops at the ban, written after the document, is not connected (`isConnectedDeep`, which read labels by name before this review and found it connected). As written, the ban and the document, which does not depend on the author, are joined only through the comment, which does; in canonical order, as `isBridged` reads it, the author, with its ban, comes first, and the comment and then the document, found from it, depend on it: bridged."
    source := "jinaga/jinaga-spec#156, review"
    spec := notedComments
    violates := ["connected"] },
  { name := "documents-unless-the-group-is-closed"
    description := "A group's documents unless the group is closed. The closure is joined to the document only through the given: the condition's level is a product, and the condition is not joined to the document it does not depend on. Join it through a match, or read the closure separately."
    source := "jinaga/jinaga-spec#156, review"
    spec := documentsUnlessClosed
    violates := ["productFree", "bridged"] },
  { name := "tagged-documents-product"
    description := "A group's documents, each unless deleted, and the group's tags (jinaga-spec#156, counterexample 1). The document and the tag are joined only through the given: the read is their product, so it is not product-free; and the deletion, which names only the document, is joined to the tag only through the given, so it is not bridged either."
    source := "jinaga/jinaga-spec#156"
    spec := taggedDocuments false
    violates := ["productFree", "bridged"] },
  { name := "child-joined-only-through-a-given"
    description := "A group's documents unless deleted, with the group's tags as a child specification (`documentsWithTags`, jinaga-spec#156). The child's tag is joined to the parent's document only through the given, so the child's level, in the context of its parent's, is a product."
    source := "jinaga/jinaga-spec#156"
    spec := documentsWithTags
    violates := ["productFree"] },
  { name := "rule-feed-not-joined"
    description := "The comments on a group's documents by a user's authors not banned, the author written first (`commentsByAuthor`, RR-4). Connected as written: the feed that stops at the ban holds only the author. But every unknown is joined to the others through the comment, which depends on the author the ban names: the ban's units and the document, which does not depend on the author, are joined only through it. Written with the document first, the same read is not connected. Read as written, it is not bridged; read in canonical order, as `isBridged` reads it, the author, with its ban, comes first, and the comment and then the document, found from it, depend on it, so the ban's excluding feed holds only the author and the ban: bridged."
    source := "RR-4, jinaga/jinaga-spec#94"
    spec := commentsByAuthor true
    violates := [] },
  { name := "keyless-hiding"
    description := "A group's albums, the user's authors not banned, their memberships and the memberships' hidings (`keylessHiding`, jinaga-spec#145). As written, the album comes before the author, and the feed that stops at the ban is not connected. Read as written, the ban names the author, and the album, which does not depend on it, is joined to it only through the membership, which does: not bridged. In canonical order, as `isBridged` reads it, the author, with its ban, comes first, and the membership and then the album, found from it, depend on it: bridged."
    source := "jinaga/jinaga-spec#145"
    spec := keylessHiding
    violates := ["connected"] },
  { name := "bridged-reads-the-canonical-order"
    description := "A group's xs unless noted, its ws, and the ys of an x and a w, the y–w condition written on y (jinaga-spec#156). A unit depends on what a condition names when a path condition written on it reaches it. Read as written, w writes no condition, so it does not depend on x, and it is joined to the note only through y, which does: not bridged. The same read with y before w and `w = y->w` written on w would be bridged. Read in canonical order, as `isBridged` reads it, each path condition is on its later end, w depends on x through y, and every writing is bridged."
    source := "jinaga/jinaga-spec#156"
    spec := bridgedAsWritten
    violates := [] },
  { name := "deletion-joined-through-a-label"
    description := "A group's documents unless deleted, and its tags with a label of the document (jinaga-spec#156). The level is joined through the label, so it is product-free; but the tag does not depend on the document, and is joined to the deletion only through the label, which does: not bridged. In canonical order the document, with its deletion, comes first, and the tag is joined to it only through the given, so a deletion's excluding feed placed after the tag would be a product."
    source := "jinaga/jinaga-spec#156"
    spec := labelledTags
    violates := ["bridged"] },
  { name := "bridged-product-through-a-positive-condition"
    description := "A group's authors with a profile, its boards' messages unless deleted, and its hubs with a link of an author and a board (`linkedAuthorsAndBoards`, jinaga-spec#156). Product-free, since the link joins the author to the board, and bridged, since the deletion, its message and the units that do not depend on the message (the author, the board, the hub and the link) are joined through the link. Yet the deletion's excluding feed in canonical order, {a, p, b, m, d}, is a product: the link, a positive condition on the hub, comes after it (the feed vector of the same name)."
    source := "jinaga/jinaga-spec#156"
    spec := linkedAuthorsAndBoards
    violates := [] }]

end JinagaSpec
