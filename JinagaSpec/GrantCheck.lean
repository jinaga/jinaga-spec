import JinagaSpec.Feeds

/-!
# The two refusals cut G needs (jinaga-spec#165 T18b)

The user decided on 2026-12-12 to refuse two writings of a read or a rule's
share, each at the top level and in each child specification at every
depth (`Projection.childLevels`), in the read's check
(`Specification.isBindable`) and the loader's (`Rule.check`):

* **A grant written after what it grants** (`Specification.isGrantsBefore`).
  Cut G holds a host's grants in the walk's own states, and the walk has
  not reached a grant written after its host. For the developer: *write a
  grant before what it grants*.
* **A grant written as a positive condition on its host**
  (`Specification.isGrantsOutside`, `withhold-revoked-grant-on-the-match`).
  Guarding the host's excluding feed by the grant's conditions, while the
  grant's own excluding feeds are guarded by the host's, would send neither
  when both happen, and the replica would not converge. For the developer:
  *write a grant as a match of its own, not inside a condition*.

Each decides a proposition (`isGrantsBefore_iff`, `isGrantsOutside_iff`,
`Proofs/GrantCheck.lean`).
-/
namespace JinagaSpec

/-- The match lists of the child specifications of `p`, at every depth. -/
def Projection.childLevels : Projection → List (List Match)
  | p => p.children.attach.flatMap fun ⟨c, _⟩ => c.1 :: c.2.childLevels
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- The levels of `s`: its matches, then each child specification's, at every depth. -/
def Specification.grantLevels (s : Specification) : List (List Match) := s.matchList :: s.projection.childLevels

/-- Each grant of a match of the level `L` with a negative condition is
written before it: only an excluding feed carries grants. -/
def GrantCtx.grantsBefore (k : GrantCtx) (L : List Match) : Bool :=
  L.all fun m => (negativesOf [m]).isEmpty ||
    (k.grants L m).all fun p => (beforeIn L m).any (·.unknown.name == p.unknown.name)

/-- **Each grant is written before what it grants**, at every level. For
the developer: *write a grant before what it grants*. -/
def Specification.isGrantsBefore (s : Specification) : Bool := s.grantLevels.all s.grantCtx.grantsBefore

/-- What `isGrantsBefore` decides (`isGrantsBefore_iff`). -/
def Specification.GrantsBefore (s : Specification) : Prop :=
  ∀ L ∈ s.grantLevels, ∀ m ∈ L, negativesOf [m] ≠ [] →
    ∀ p ∈ s.grantCtx.grants L m, ∃ q ∈ beforeIn L m, q.unknown.name = p.unknown.name

/-- The matches inside the positive conditions of `m`, a match of the level
`L`, that grant it access: each joins a given that `m`'s own paths and the
matches it needs do not reach, and has negative conditions of its own. -/
def GrantCtx.innerGrants (k : GrantCtx) (L : List Match) (m : Match) : List Match :=
  let hr := k.reach (needed m (beforeIn L m) ++ [m.paths])
  (flatten [m]).drop 1 |>.filter fun p => !p.negatives.isEmpty && (k.reach [p.paths]).any (!hr.contains ·)

/-- No match of `L` with a negative condition holds a grant inside a
positive condition. -/
def GrantCtx.grantsOutside (k : GrantCtx) (L : List Match) : Bool :=
  L.all fun m => m.negatives.isEmpty || (k.innerGrants L m).isEmpty

/-- **No grant is written as a positive condition on its host**, at every
level. For the developer: *write a grant as a match of its own, not inside
a condition*. -/
def Specification.isGrantsOutside (s : Specification) : Bool := s.grantLevels.all s.grantCtx.grantsOutside

/-- What `isGrantsOutside` decides (`isGrantsOutside_iff`). -/
def Specification.GrantsOutside (s : Specification) : Prop :=
  ∀ L ∈ s.grantLevels, ∀ m ∈ L, m.negatives ≠ [] → s.grantCtx.innerGrants L m = []

end JinagaSpec
