import JinagaSpec.Grant
import JinagaSpec.GrantCheck

/-!
# Cut G: an excluding feed carries its host's grants (jinaga-spec#165, T18b)

The dependent cut (`dependentFeeds`) cuts a condition's excluding feed at
what the condition depends on: the host and the matches it needs, with the
states of their conditions. Cut G (`Cutting.grant`) cuts it at the host
naming its grants written before it (`Cutting.hostOf`): so the feed also
holds each grant and what it needs, each in the state the walk has it in,
filtered by its negative conditions or restored. It never holds a partner
that is not a grant. So a deletion of a document travels only with a live
membership: *a grant travels with what it grants*.

A grant's states are the walk's own, so a membership revoked and reinstated
carries the deletion in its restored state (`grant-reinstated-membership`):
filtering the grant by its negative conditions' levels alone, as T18's
screened definition did, withheld the deletion from a replica that held
the document, which then never converged.

A grant written after its host is not held: the walk has not reached it.
`isGrantsBefore` decides that every grant is written before its host, at
the top level and in each child specification; what a read permits is
withheld only then.
-/
namespace JinagaSpec

/-- **Cut G of a form**: each excluding feed with its host's grants. -/
abbrev grantFeeds (s : Specification) : List Specification := buildFeedsBy (.grant s.grantCtx) s

/-- Cut G of a read: of its placed form, renamed apart, as production cuts
(`Specification.withholdForm`). -/
def Specification.grantFeeds (s : Specification) : List Specification := JinagaSpec.grantFeeds s.withholdForm

end JinagaSpec
