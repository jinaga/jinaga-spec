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

def productCases : List WellFormedCase := [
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
    description := "The comments on a group's documents by a user's authors not banned, the author written first (`commentsByAuthor`, RR-4). Connected as written: the feed that stops at the ban holds only the author. But every unknown is joined to the others through the comment, which depends on the author the ban names: the ban's units and the document, which does not depend on the author, are joined only through it. Written with the document first, the same read is not connected, so it is not bridged, whichever order it is written in."
    source := "RR-4, jinaga/jinaga-spec#94"
    spec := commentsByAuthor true
    violates := ["bridged"] },
  { name := "keyless-hiding"
    description := "A group's albums, the user's authors not banned, their memberships and the memberships' hidings (`keylessHiding`, jinaga-spec#145). The ban names the author; the album does not depend on it, and is joined to it only through the membership, which does: not bridged. As written, the album comes before the author, and the feed that stops at the ban is not connected either."
    source := "jinaga/jinaga-spec#145"
    spec := keylessHiding
    violates := ["connected", "bridged"] }]

end JinagaSpec
