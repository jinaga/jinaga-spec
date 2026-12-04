import JinagaSpec.Feeds
import JinagaSpec.WellFormed

/-!
# The writings of a specification (jinaga-spec#104)

A specification's meaning, the solutions of its matches, does not depend on
the order its matches are written in, as long as the scope allows it, nor on
the order of each match's conditions (jinaga-spec#94). Its feeds do: a feed is
cut at a negative condition, and holds the matches written before it
(`Feeds.lean`). So a rule's feeds are not those of the order it happens to be
written in, but those of every order it could be written in
(`Rule.feeds`, `Content.lean`), and two writings of a rule have the same
feeds by construction.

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
their matches and in which match a filter is written on; `check-feeds`
compares the writings' feeds with those of every order.

**The same writings for every writing.** The writings are enumerated from the
specification's normal form (`Specification.normalize`), which sorts the
matches of every level and the conditions of every match by their key
(`matchKey`, `conditionKey`): the match or condition written out as numbers,
names as their characters' code points, so that two keys are equal only for
equal matches (`matchKey_prefixFree`, `Proofs/Writings.lean`). Text would not do:
`->a: T->b: U = g` is the text of a path condition through roles `a` and `b`,
and of one through a role named `a: T->b`. Two specifications that differ only
in those orders (`Specification.Reorders`) have the same normal form
(`Specification.normalize_reorders`), so the same writings, whatever order
either is written in. Renaming is not covered: the keys hold the labels'
names.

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
Items are numbered, so that two orders are compared by their numbers. -/
def cutOrders (needs : Nat → Nat → Bool) (cuts : Nat → Bool) (n : Nat) : List (List Nat) :=
  let first (xs : List Nat) := firstOrder needs xs.length xs
  ((first (List.range n)).toList ++ (splits (List.range n)).flatMap fun (s, r) => (picks r).filterMap fun (c, rest) =>
    if cuts c then (first s).bind fun a => (first rest).map fun b => a ++ c :: b else none).eraseDups

/-- Every way of taking one item of each list, in order. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (choices xss).map (x :: ·)

/-- The match names the other's unknown, so it is written after it: in a path
condition, or from inside an existential condition. -/
def Match.needs (m m' : Match) : Bool :=
  m.conditions.any fun c => c.freeLabels.contains m'.unknown.name

/-- The match has a negative condition, at any depth of positive condition:
the level's feeds are cut at it (`negativesOf`, `Feeds.lean`). -/
def Match.cuts (m : Match) : Bool := !(negativesOf [m]).isEmpty

/-- A positive existential condition with no negative condition at any
depth: its matches join the level (`flatten`), and where it is written among
the conditions changes no feed. -/
def Condition.isPlain : Condition → Bool
  | .existential true ms => (negativesOf ms).isEmpty
  | _ => false

/-! ## Projections

A feed has no projection: it reads a specification's matches, and its child
specifications' (`projectionFeeds`). So a writing drops the fact, field and
hash projections, at every depth, and keeps the child specifications. -/

mutual
  def Projection.erase : Projection → Projection
    | .fact _ => .composite []
    | .composite cs => .composite (Component.eraseList cs)
  def Component.eraseList : List Component → List Component
    | [] => []
    | .specification n ms p :: cs => .specification n ms p.erase :: Component.eraseList cs
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => Component.eraseList cs
end

/-- The specification with its fact, field and hash projections dropped, at
every depth; its child specifications kept. -/
def Specification.erase (s : Specification) : Specification := { s with projection := s.projection.erase }

/-! ## The normal form

A match or condition is sorted by its key: itself written out as a list of
numbers, which two different matches never share. Each list is written as
`1` before each item and `0` at its end; a name as the list of its
characters' code points; a condition with a tag, `0` for a path and `1` for
an existential condition, and an existential condition's `exists` as `1` or
`0`. Keys are compared as lists of numbers, item by item. -/

/-- The list, each item written out by `key`: `1` before each, `0` after the last. -/
def listKey {α : Type} (key : α → List Nat) : List α → List Nat
  | [] => [0]
  | x :: xs => 1 :: key x ++ listKey key xs

/-- A name as its characters' code points. -/
def nameKey (n : Name) : List Nat := listKey (fun c => [c.toNat]) n.toList

def labelKey (l : Label) : List Nat := nameKey l.name ++ nameKey l.type

def roleKey (r : Role) : List Nat := nameKey r.name ++ nameKey r.predecessorType

def pathKey (pc : PathCondition) : List Nat :=
  listKey roleKey pc.rolesLeft ++ nameKey pc.labelRight ++ listKey roleKey pc.rolesRight

mutual
  def conditionKey : Condition → List Nat
    | .path pc => 0 :: pathKey pc
    | .existential e ms => 1 :: (if e then 1 else 0) :: matchesKey ms

  def matchKey : Match → List Nat
    | .mk u cs => labelKey u ++ conditionsKey cs

  def matchesKey : List Match → List Nat
    | [] => [0]
    | m :: ms => 1 :: matchKey m ++ matchesKey ms

  def conditionsKey : List Condition → List Nat
    | [] => [0]
    | c :: cs => 1 :: conditionKey c ++ conditionsKey cs
end

/-- The matches, sorted by their key. -/
def sortMatches (ms : List Match) : List Match :=
  ms.mergeSort fun a b => matchKey a ≤ matchKey b

/-- The conditions, sorted by their key. -/
def sortConditions (cs : List Condition) : List Condition :=
  cs.mergeSort fun a b => conditionKey a ≤ conditionKey b

mutual
  /-- Each match with its conditions in normal form, sorted. -/
  def normalizeEach : List Match → List Match
    | [] => []
    | .mk u cs :: rest => .mk u (sortConditions (normalizeConditions cs)) :: normalizeEach rest

  /-- Each existential condition with its matches in normal form, sorted. -/
  def normalizeConditions : List Condition → List Condition
    | [] => []
    | .path pc :: cs => .path pc :: normalizeConditions cs
    | .existential e ms :: cs => .existential e (sortMatches (normalizeEach ms)) :: normalizeConditions cs
end

mutual
  def normalizeProjection : Projection → Projection
    | .fact l => .fact l
    | .composite cs => .composite (normalizeComponents cs)

  /-- Each child specification with its matches in normal form, sorted. The
  components keep their order. -/
  def normalizeComponents : List Component → List Component
    | [] => []
    | .specification n ms p :: cs =>
      .specification n (sortMatches (normalizeEach ms)) (normalizeProjection p) :: normalizeComponents cs
    | c :: cs => c :: normalizeComponents cs
end

/-- The specification with the matches of every level and the conditions of
every match sorted by their key: the same for two writings of it
(`Specification.normalize_reorders`). -/
def Specification.normalize (s : Specification) : Specification :=
  { s with matchList := sortMatches (normalizeEach s.matchList), projection := normalizeProjection s.projection }

/-! ## Reorderings

What the normal form forgets: the order of the matches of every level and of
the conditions of every match. A relation for the proofs
(`Specification.normalize_reorders`); nothing computes it. -/

mutual
  /-- Each match of `ms` is its partner in `ms'`, its conditions in any order,
  each reordered likewise. -/
  def ReordersMatches : List Match → List Match → Prop
    | [], [] => True
    | .mk u cs :: ms, .mk u' cs' :: ms' =>
      u = u' ∧ (∃ l, ReordersConditions cs l ∧ l.Perm cs') ∧ ReordersMatches ms ms'
    | _, _ => False

  /-- Each condition of `cs` is its partner in `cs'`: the same path condition,
  or an existential condition with its matches in any order, each reordered
  likewise. -/
  def ReordersConditions : List Condition → List Condition → Prop
    | [], [] => True
    | .path pc :: cs, .path pc' :: cs' => pc = pc' ∧ ReordersConditions cs cs'
    | .existential e ms :: cs, .existential e' ms' :: cs' =>
      e = e' ∧ (∃ l, ReordersMatches ms l ∧ l.Perm ms') ∧ ReordersConditions cs cs'
    | _, _ => False
end

mutual
  def ReordersProjection : Projection → Projection → Prop
    | .fact l, .fact l' => l = l'
    | .composite cs, .composite cs' => ReordersComponents cs cs'
    | _, _ => False

  /-- Each component of `cs` is its partner in `cs'`: the same, or a child
  specification with its matches in any order, each reordered likewise. -/
  def ReordersComponents : List Component → List Component → Prop
    | [], [] => True
    | .specification n ms p :: cs, .specification n' ms' p' :: cs' =>
      n = n' ∧ (∃ l, ReordersMatches ms l ∧ l.Perm ms') ∧ ReordersProjection p p' ∧ ReordersComponents cs cs'
    | .specification .. :: _, _ :: _ | _ :: _, .specification .. :: _ => False
    | c :: cs, c' :: cs' => c = c' ∧ ReordersComponents cs cs'
    | _, _ => False
end

/-- `t` is `s` with the matches of every level and the conditions of every
match in any order: what `Specification.normalize` forgets. A writing of `s`
in another order its scope allows is one. -/
def Specification.Reorders (s t : Specification) : Prop :=
  s.given = t.given ∧ (∃ l, ReordersMatches s.matchList l ∧ l.Perm t.matchList) ∧
    ReordersProjection s.projection t.projection

/-- Structural equality of specifications, as `Match.beqList` and
`Projection.beq` are. -/
def Specification.beq (s t : Specification) : Bool :=
  s.given == t.given && Match.beqList s.matchList t.matchList && Projection.beq s.projection t.projection

/-- The specifications but those whose normal form is that of one before
them or of one in `seen`'s, which holds normal forms. -/
def firstOfNormalForms (seen : List Specification) : List Specification → List Specification
  | [] => []
  | f :: fs =>
    let n := f.normalize
    if seen.any n.beq then firstOfNormalForms seen fs else f :: firstOfNormalForms (n :: seen) fs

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

/-- The writings of the specification in an order the scope allows, its
fact, field and hash projections dropped: the matches of its normal form, at
every level, in the orders that put a match after those whose unknowns it
names and whose cuts its feeds need (`cutOrders`), and its existential
conditions in the orders whose cuts its feeds need, a plain one in one
place (`Condition.isPlain`);
each well formed. Two specifications with the same normal form have the same
writings (`writings_normalize`). -/
def Specification.writings (s : Specification) : List Specification :=
  let n := s.erase.normalize
  ((levelWritings n.matchList).flatMap fun ms => (projectionWritings n.projection).map fun p =>
    { n with matchList := ms, projection := p }).filter isWellFormedDeep

/-! ## A bound on the writings

The writings are exponential in the matches of a level and the conditions of
a match. A loader refuses a rule whose share specification has too many to
enumerate (`RuleRefusal.tooManyWritings`, `Content.lean`), on a bound
computed without enumerating them, from the counts `cutOrders` and `choices`
multiply:

* a level of `n` matches, `c` of them cuts (`Match.cuts`):
  `(1 + c · 2ⁿ⁻¹) ·` the product of its matches' bounds;
* a match with `e` existential conditions that are not plain
  (`Condition.isPlain`): `min(e!, 1 + e · 2ᵉ⁻¹) ·` the product of the bounds
  of the levels of all its existential conditions;
* a specification: its matches' bound, as a level, times the product of the
  bounds of its child specifications' levels, at every depth.

Not proved to bound `Specification.writings`: `check-feeds` checks it. -/

/-- `n!`. -/
def factorial (n : Nat) : Nat := (List.range n).foldl (fun a i => a * (i + 1)) 1

mutual
  /-- The bound on the writings of a level. -/
  def levelBound (ms : List Match) : Nat :=
    (1 + (ms.filter (·.cuts)).length * 2 ^ (ms.length - 1)) * matchesBound ms
  termination_by (sizeOf ms, 1)

  /-- The product of the matches' bounds. -/
  def matchesBound : List Match → Nat
    | [] => 1
    | .mk _ cs :: rest => conditionsBound cs * matchesBound rest
  termination_by ms => (sizeOf ms, 0)

  /-- The bound on the writings of a match's conditions. -/
  def conditionsBound (cs : List Condition) : Nat :=
    let e := (cs.filter fun c => !c.isPath && !c.isPlain).length
    min (factorial e) (1 + e * 2 ^ (e - 1)) * existentialsBound cs
  termination_by (sizeOf cs, 1)

  /-- The product of the bounds of the existential conditions' levels. -/
  def existentialsBound : List Condition → Nat
    | [] => 1
    | .path _ :: cs => existentialsBound cs
    | .existential _ ms :: cs => levelBound ms * existentialsBound cs
  termination_by cs => (sizeOf cs, 0)
end

mutual
  def projectionBound : Projection → Nat
    | .fact _ => 1
    | .composite cs => componentsBound cs

  /-- The product of the child specifications' bounds. -/
  def componentsBound : List Component → Nat
    | [] => 1
    | .specification _ ms p :: cs => levelBound ms * projectionBound p * componentsBound cs
    | _ :: cs => componentsBound cs
end

/-- The bound on the writings of the specification (above). It does not
depend on the order of any level or of any match's conditions. -/
def Specification.writingBound (s : Specification) : Nat :=
  levelBound s.matchList * projectionBound s.projection

/-- The most writings a loader enumerates for a rule (jinaga-spec#104's
limit): about a second in the TypeScript port. -/
def writingLimit : Nat := 1000

end JinagaSpec
