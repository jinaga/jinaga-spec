import JinagaSpec.GrantCheck

namespace JinagaSpec

/-- **`isGrantsBefore_iff`.** `Specification.isGrantsBefore` decides
`Specification.GrantsBefore`. -/
theorem isGrantsBefore_iff (s : Specification) : s.isGrantsBefore = true ↔ s.GrantsBefore := by
  simp [Specification.isGrantsBefore, Specification.GrantsBefore, GrantCtx.grantsBefore, List.isEmpty_iff, Classical.or_iff_not_imp_left]

/-- **`isGrantsOutside_iff`.** `Specification.isGrantsOutside` decides
`Specification.GrantsOutside`. -/
theorem isGrantsOutside_iff (s : Specification) : s.isGrantsOutside = true ↔ s.GrantsOutside := by
  simp [Specification.isGrantsOutside, Specification.GrantsOutside, GrantCtx.grantsOutside, List.isEmpty_iff, Classical.or_iff_not_imp_left]

end JinagaSpec
