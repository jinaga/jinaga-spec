import JinagaSpec.Feeds
import JinagaSpec.WellFormed
import JinagaSpec.NormalForm

/-!
# The writings of a specification (jinaga-spec#104)

A specification's meaning, the solutions of its matches, does not depend on
the order its matches are written in, as long as the scope allows it, nor on
the order of each match's conditions (jinaga-spec#94). Its feeds do: a feed is
cut at a negative condition, and holds the matches written before it
(`Feeds.lean`). Until jinaga-spec#165 T15 a rule's feeds were those of every
order it could be written in, cut as written; they are now its placed,
collapsed form cut G (`Rule.feeds`, `Content.lean`, jinaga-spec#165 T18b).
Cut at what each condition depends on, no order of writing changes the feeds
up to keys (`Specification.feedsBy_reorders`). Cut G does not: where two
matches each join a given the other does not, the one written first is the
grant, and the two orders cut other feeds (`grant-pure-product-membership-first`).
That it keeps the feeds everywhere else is checked on the feed vectors'
reorderings (`CheckFeeds`), not proved. The writings are kept to state theorem 5
(`dependentFeeds_written`, of the dependent cut; of cut G it is checked on the
feed vectors) and to check the vectors' other orders.

**A writing** of a specification (`Specification.writings`) is the
specification with

* the matches of each level (its own, those of each existential condition at
  any depth, and those of each child specification) in an order that puts
  each match after every match of its level whose unknown it names
  (`Match.needs`);
* the existential conditions of each match in any order, after its path
  conditions;

that is well formed (`isWellFormedDeep`). Only the order of the existential
conditions is varied: a feed reads a match's path conditions as a set
(`level`, `Canonical.lean`), but its negative conditions in order
(`negFeeds`), and its positive ones' matches where they are lifted
(`flatten`).

**Sets, not orders.** Not every such order is enumerated. A feed is cut at a
negative condition, and holds the matches written before it: which matches
come before each cut, not their order. So of a level's orders the writings
take, for each set of its matches and each match outside it that holds a
negative condition (`Match.cuts`), the set in the first order its scope
allows, then that match, then the rest likewise (`cutOrders`): at most
`2ⁿ · n` orders of `n` matches, not `n!`. A match's existential conditions
likewise, but for one with no negative condition at any depth
(`Condition.isPlain`), which is written in one place. The feeds this loses differ from one it keeps only in the order of
their matches and in which match a filter is written on. That it loses no
feed up to equivalence is an open claim (jinaga-spec#145), not proved and no
longer checked at random; every feed vector still exercises it in part, since
`lake exe vectors` requires each dependent feed to have the key of a feed of
an enumerated writing (`docs/findings.md`, "Open claims").

**The same writings for every writing.** The writings are enumerated from the
specification's normal form (`Specification.normalize`, `NormalForm.lean`),
which drops its projections but its child specifications, names its unknowns
canonically, and sorts the matches of every level and the conditions of every
match. Two specifications one of which is the other written again
(`Specification.Rewrites`: renamed legally and reordered) have the same normal
form (`Specification.normalize_rewrites`), so the same writings.

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-! ## Orders -/

/-- Each item of `xs`, with the others in order. -/
def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: (picks xs).map fun (y, ys) => (y, x :: ys)

/-- The first order of `xs` that puts each item after every item of `xs` it
`needs`: each time, the first item that needs none of those left; none if
there is no such order, for `n` at least the length of `xs`. -/
def firstOrder {α : Type} (needs : α → α → Bool) : Nat → List α → Option (List α)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, xs => ((picks xs).find? fun (x, rest) => !rest.any (needs x)).bind fun (x, rest) =>
    (firstOrder needs n rest).map (x :: ·)

/-- Each way of putting each item of `xs` in one list or the other, both in
the order of `xs`. -/
def splits {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs => (splits xs).flatMap fun (s, r) => [(s, x :: r), (x :: s, r)]

/-- The orders of `xs` whose cuts a level's feeds need: `xs` in its first
order, and for each set `s` of its items and each item `c` outside it that
`cuts`, `s` in its first order, then `c`, then the rest in theirs; each once.
Items are numbered, so that two orders are compared by their numbers. With
no item that cuts, the first order alone, the sets not enumerated: the work
is proportional to the orders' count before they are made unique,
`1 + c · 2ⁿ⁻¹` for `c` items that cut. -/
def cutOrders (needs : Nat → Nat → Bool) (cuts : Nat → Bool) (n : Nat) : List (List Nat) :=
  let first (xs : List Nat) := firstOrder needs xs.length xs
  if !(List.range n).any cuts then (first (List.range n)).toList else
  ((first (List.range n)).toList ++ (splits (List.range n)).flatMap fun (s, r) => (picks r).filterMap fun (c, rest) =>
    if cuts c then (first s).bind fun a => (first rest).map fun b => a ++ c :: b else none).eraseDups

/-- Every way of taking one item of each list, in order. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (choices xss).map (x :: ·)

/-- The match has a negative condition, at any depth of positive condition:
the level's feeds are cut at it (`negativesOf`, `Feeds.lean`). -/
def Match.cuts (m : Match) : Bool := !(negativesOf [m]).isEmpty

/-- A positive existential condition with no negative condition at any
depth: its matches join the level (`flatten`), and where it is written among
the conditions changes no feed. -/
def Condition.isPlain : Condition → Bool
  | .existential true ms => (negativesOf ms).isEmpty
  | _ => false

/-! ## Writings -/

mutual
  /-- The writings of the level `ms`: its matches in the orders whose cuts
  its feeds need (`cutOrders`), each match written each way. -/
  def levelWritings (ms : List Match) : List (List Match) :=
    let ws := matchWritings ms
    (cutOrders (fun i j => ws[i]?.any fun x => ws[j]?.any fun y => x.1.needs y.1)
      (fun i => ws[i]?.any (·.1.cuts)) ws.length).flatMap fun o => choices (o.filterMap (ws[·]?.map (·.2)))
  termination_by (sizeOf ms, 1)

  /-- Each match, with every writing of it. -/
  def matchWritings : List Match → List (Match × List Match)
    | [] => []
    | .mk u cs :: rest => (.mk u cs, (conditionWritings cs).map (.mk u ·)) :: matchWritings rest
  termination_by ms => (sizeOf ms, 0)

  /-- The writings of a match's conditions: its path conditions, then its
  plain existential conditions (`Condition.isPlain`) in their order, then the
  others in the orders whose cuts its feeds need (`cutOrders`: a negative
  condition's feeds are filtered by those before it); each written each way. -/
  def conditionWritings (cs : List Condition) : List (List Condition) :=
    let ws := existentialWritings cs
    let (plain, others) := ws.partition (·.1.isPlain)
    (cutOrders (fun _ _ => false) (fun _ => true) others.length).flatMap fun o =>
      (choices ((plain ++ o.filterMap (others[·]?)).map (·.2))).map (cs.filter (·.isPath) ++ ·)
  termination_by (sizeOf cs, 1)

  /-- Each existential condition, with every writing of it. -/
  def existentialWritings : List Condition → List (Condition × List Condition)
    | [] => []
    | .path _ :: cs => existentialWritings cs
    | .existential e ms :: cs => (.existential e ms, (levelWritings ms).map (.existential e ·)) :: existentialWritings cs
  termination_by cs => (sizeOf cs, 0)
end

mutual
  def projectionWritings : Projection → List Projection
    | .fact l => [.fact l]
    | .composite cs => (componentWritings cs).map .composite

  /-- Every writing of the components: each child specification's matches
  written as a level, and its projection likewise. -/
  def componentWritings : List Component → List (List Component)
    | [] => [[]]
    | .specification n ms p :: cs => (levelWritings ms).flatMap fun ms' => (projectionWritings p).flatMap fun p' =>
      (componentWritings cs).map (.specification n ms' p' :: ·)
    | c :: cs => (componentWritings cs).map (c :: ·)
end

/-- The writings of the normal form `n` (`Specification.writings`). -/
def writingsOf (n : Specification) : List Specification :=
  ((levelWritings n.matchList).flatMap fun ms => (projectionWritings n.projection).map fun p =>
    { n with matchList := ms, projection := p }).filter isWellFormedDeep

/-- The writings of the specification in an order the scope allows, its
fact, field and hash projections dropped: the matches of its normal form, at
every level, in the orders that put a match after those whose unknowns it
names and whose cuts its feeds need (`cutOrders`), and its existential
conditions in the orders whose cuts its feeds need, a plain one in one
place (`Condition.isPlain`);
each well formed. Two specifications with the same normal form have the same
writings (`writings_normalize`). -/
def Specification.writings (s : Specification) : List Specification := writingsOf s.normalize

end JinagaSpec
