import JinagaSpec.Feeds

/-!
# The two refusals cut G needs (jinaga-spec#165 T18b)

The user decided on 2026-12-12 to refuse two writings of a read or a rule's
share, each at every level the walk cuts: the top level, each child
specification at every depth (`Projection.childLevels`), and each
restoration below them (`restorationLevels`), in the read's check
(`Specification.isBindable`) and the loader's (`Rule.check`):

* **A grant written after what it grants** (`Specification.isGrantsBefore`).
  Cut G holds a host's grants in the walk's own states, and the walk has
  not reached a grant written after its host. For the developer: *write a
  grant before what it grants*.
* **A grant written as a positive condition on its host**
  (`Specification.isGrantsOutside`, `withhold-revoked-grant-on-the-match`).
  Guarding the host's excluding feed by the grant's conditions, while the
  grant's own excluding feeds are guarded by the host's, would send neither
  when both happen, and the replica would not converge. The host may be
  the unit's match or a match inside another of its positive conditions. For the developer:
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

/-- The levels the walk cuts below the level `ms` (`levelFeeds`, `negFeeds`):
the level of each negative condition of a negative condition of one of its
matches (a restoration), and the levels below that one, at every depth. -/
def restorationLevels : List Match → List (List Match)
  | [] => []
  | m :: rest =>
    ((negativesOf [m]).attach.flatMap fun ⟨ns, _⟩ => (negativesOf ns).attach.flatMap fun ⟨ns', _⟩ =>
      ns' :: restorationLevels ns') ++ restorationLevels rest
termination_by ms => sizeOf ms
decreasing_by
  all_goals simp_wf
  · rename_i h1 h2
    exact Nat.lt_trans (sizeOf_negativesOf _ h2) (sizeOf_negativesOf_unit _ h1)
  · omega

/-- The levels of `s` the walk cuts (`buildFeedsBy`): its matches and each
child specification's, at every depth, and the restorations below each. -/
def Specification.grantLevels (s : Specification) : List (List Match) :=
  (s.matchList :: s.projection.childLevels).flatMap fun L => L :: restorationLevels L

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

/-- No unit of `L` holds a grant inside a positive condition beside a
negative condition outside that grant: on the unit's match itself, or on
another match inside its positive conditions (a nested host). Only the
grant's own negative conditions, and those of matches inside it, may share
its unit. -/
def GrantCtx.grantsOutside (k : GrantCtx) (L : List Match) : Bool :=
  L.all fun m => (k.innerGrants L m).all fun p => (negativesOf [m]).length == (negativesOf [p]).length

/-- **No grant is written as a positive condition on its host**, at every
level. For the developer: *write a grant as a match of its own, not inside
a condition*. -/
def Specification.isGrantsOutside (s : Specification) : Bool := s.grantLevels.all s.grantCtx.grantsOutside

/-- What `isGrantsOutside` decides (`isGrantsOutside_iff`). -/
def Specification.GrantsOutside (s : Specification) : Prop :=
  ∀ L ∈ s.grantLevels, ∀ m ∈ L, ∀ p ∈ s.grantCtx.innerGrants L m, (negativesOf [m]).length = (negativesOf [p]).length

end JinagaSpec
