import JinagaSpec.Feeds

/-!
# The walk: a read's feeds, entering no branch that yields none (jinaga-spec#144)

`buildFeeds` builds every partial feed of a specification and then drops each
feed that walks no successor edge (`traversesSuccessors`): such a feed
delivers only predecessors of the givens, which a replica already holds. A
document reached as a predecessor, under one deletion and `n` flags that
walk only to predecessors, each with a restoration of its own, builds
`2^(n+2) − 1` partial feeds and keeps one, the deletion's
(`predecessor-only-restorable`, `vectors/feeds/`). What it builds is chosen by the requester, and the policy
bounds none of it.

**The walk** (`walkFeeds`) makes the same feeds in the same order
(`walkFeeds_eq`, `Proofs/Walk.lean`), and enters no branch that yields
nothing. It follows `levelFeeds`, `negFeeds` and `projectionFeeds` step for step, and
goes into a branch only when the branch yields a feed: when the partial feed
it starts from already walks a successor edge, or when something the branch
can add does (`deepWalks`, `projectionGrows`). What a branch can add does not
depend on the partial feed it starts from, so the test reads the
specification, not the walk: every match of a level, and of each negative
condition at any depth, is in some feed of the branch. The continuation `k`
comes with `kg`, whether what it adds can walk a successor edge.

So every branch the walk enters yields a feed (`levelWalk_ne_nil`,
`negWalk_ne_nil`, proved). It still builds partial feeds it does not keep: at
each negative condition it visits, the excluding feed (`E`), to test it.
Hence, by an argument and not a theorem, the work between two feeds it yields
is polynomial in the specification: each node visited builds a bounded
number of partial feeds, and each branch entered reaches a feed within the
depth of the recursion. The vectors pin how many it builds (`built`,
`vectors/feeds/`). A read is admitted by checking its feeds in the
order the walk yields them, and refused at the first one no rule shares or
covers (`Policy.shares`, `Policy.distributes`, read lazily: jinaga-spec#144,
`docs/findings.md`).

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-- Some match of the level `ms`, or of one of its negative conditions at any
depth, walks a successor edge: whether a walk through `ms` can add a feed
that walks one. -/
def deepWalks (ms : List Match) : Bool :=
  walksSuccessor (level ms) || (negativesOf ms).attach.any fun ⟨ns, _⟩ => deepWalks ns
termination_by sizeOf ms
decreasing_by exact sizeOf_negativesOf _ ‹_›

/-- Some child specification of the projection, at any depth, can add a feed
that walks a successor edge. -/
def projectionGrows : Projection → Bool
  | p => p.children.attach.any fun ⟨c, _⟩ => deepWalks c.1 || projectionGrows c.2
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

mutual
  /-- `levelFeeds`, yielding only the feeds that walk a successor edge. `k`
  is the walk of what follows the level, and `kg` whether it can add a feed
  that walks one. -/
  def levelWalk (k : List Match → List (List Match)) (kg : Bool) (P : List Match) : List Match → List (List Match)
    | [] => k P
    | m :: rest => negWalk (fun Q => levelWalk k kg Q rest) (kg || deepWalks rest) (P ++ level [m]) (negativesOf [m])
  termination_by ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  /-- `negFeeds`, yielding only the feeds that walk a successor edge: the
  excluding feed if it walks one, and each branch, filtered or restored, only
  if it yields a feed. -/
  def negWalk (k : List Match → List (List Match)) (kg : Bool) (Q : List Match) : List (List Match) → List (List Match)
    | [] => k Q
    | ns :: rest =>
      let after := kg || rest.any deepWalks
      let E := Q ++ level ns
      (if walksSuccessor E then [E] else []) ++
        ((if walksSuccessor Q || after then negWalk k kg (addLast (.existential false (level ns)) Q) rest else []) ++
          (negativesOf ns).attach.flatMap fun ⟨ns', _h⟩ =>
            if walksSuccessor E || after || deepWalks ns' then levelWalk (fun Q' => negWalk k kg Q' rest) after E ns'
            else [])
  termination_by negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

/-- `projectionFeeds`, yielding only the feeds that walk a successor edge:
the positive feed if it walks one, and each child specification's walk only
if it yields a feed. -/
def projectionWalk : Projection → List Match → List (List Match)
  | p, P => (if walksSuccessor P then [P] else []) ++ p.children.attach.flatMap fun ⟨c, _⟩ =>
      if walksSuccessor P || deepWalks c.1 || projectionGrows c.2 then levelWalk (projectionWalk c.2) (projectionGrows c.2) P c.1
      else []
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- **The walk**: the partial feeds of a specification it builds, each one a
feed (`walkFeeds`). -/
def walk (s : Specification) : List (List Match) :=
  levelWalk (projectionWalk s.projection) (projectionGrows s.projection) [] s.matchList

/-- The feeds of a specification, as `buildFeeds` makes them (`walkFeeds_eq`),
entering no branch that yields none. -/
def walkFeeds (s : Specification) : List Specification := (walk s).map (asFeed s.given)

end JinagaSpec
