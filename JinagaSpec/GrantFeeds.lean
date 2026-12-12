import JinagaSpec.Grant

/-!
# Cut G: an excluding feed carries its host's grants (jinaga-spec#165, T18)

The dependent cut (`dependentFeeds`) cuts a condition's excluding feed at
what the condition depends on: the host and the matches it needs. Cut G adds
the host's grant closure (`GrantCtx.closure`), each match with the states of
its negative conditions as filters, never a partner that is not a grant, and
never a partner's successor. So a deletion of a document travels only with
a live membership: *a grant travels with what it grants*. A grant's own
excluding feeds do not hold its host (the earlier match is the grant of a
pure product), so no two excluding feeds guard each other.

The walk is `levelFeeds`'s, at the dependent cut, with the unit's cut
extended (`grantUnit`); a level other than the top one has the same givens
and gates, and no gate of its own.
-/
namespace JinagaSpec

/-- A match with its negative conditions as filters. -/
def Match.withFilters (x : Match) : Match :=
  .mk x.unknown (x.paths.conditions ++ x.negatives.map fun ns => .existential false (level ns))

/-- The dependent cut of the unit `m`, with its grant closure in the level
`before ++ m :: rest` after it, each with its states. -/
def grantUnit (k : GrantCtx) (X P before : List Match) (m : Match) (rest : List Match) : Cut :=
  let c := Cut.unit X P before m
  let extra := (flatten (k.closure (before ++ m :: rest) m)).map Match.withFilters
  { c with baseOf := fun seed => c.baseOf seed ++ extra }

mutual
  /-- `levelFeeds` at the dependent cut, each unit cut with its grants. -/
  def grantLevelFeeds (g : GrantCtx) (k : List Match → List (List Match)) (X P before : List Match) :
      List Match → List (List Match)
    | [] => k P
    | m :: rest =>
      grantNegFeeds g (fun Q => grantLevelFeeds g k X Q (before ++ [m]) rest)
        (grantUnit g X P before m rest) (P ++ level [m]) (negativesOf [m])
  termination_by ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  /-- `negFeeds` at the dependent cut. -/
  def grantNegFeeds (g : GrantCtx) (k : List Match → List (List Match)) (c : Cut) (Q : List Match) :
      List (List Match) → List (List Match)
    | [] => k Q
    | ns :: rest =>
      let E := c.feed ++ level ns
      E :: (grantNegFeeds g k (c.next ns none) (addLast (.existential false (level ns)) Q) rest ++
        (negativesOf ns).attach.flatMap fun ⟨ns', _h⟩ =>
          grantLevelFeeds g (fun Q' => grantNegFeeds g k (c.next ns (some (Q'.drop Q.length))) Q' rest)
            E (Q ++ level ns) [] ns')
  termination_by negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

/-- `projectionFeeds` with each level cut with its grants. -/
def grantProjectionFeeds (g : GrantCtx) : Projection → List Match → List (List Match)
  | p, P => P :: p.children.attach.flatMap fun ⟨c, _⟩ => grantLevelFeeds g (grantProjectionFeeds g c.2) P P [] c.1
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- **Cut G of a form**: each excluding feed with its host's grants. -/
def grantFeeds (s : Specification) : List Specification :=
  feedsOf s (grantLevelFeeds s.grantCtx (grantProjectionFeeds s.grantCtx s.projection) [] [] [] s.matchList)

/-- Cut G of a read: of its placed form, renamed apart, as production cuts
(`Specification.withholdForm`). -/
def Specification.grantFeeds (s : Specification) : List Specification := JinagaSpec.grantFeeds s.withholdForm

end JinagaSpec
