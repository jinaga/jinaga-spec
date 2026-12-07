import JinagaSpec.Feeds
import JinagaSpec.WellFormed
import JinagaSpec.NormalForm
import JinagaSpec.Connected

/-!
# The writings of a specification (jinaga-spec#104, jinaga-spec#145)

A specification's meaning, the solutions of its matches, does not depend on
the order its matches are written in, as long as the scope allows it, nor on
the order of each match's conditions (jinaga-spec#94). Its feeds do: a feed is
cut at a negative condition, and holds the matches written before it
(`Feeds.lean`). So a rule's feeds are not those of the order it happens to be
written in, but those of every order it could be written in that connects
every feed (`Rule.writingFeeds`, `Content.lean`), and two writings of a rule
have the same feeds by construction.

**A writing** of a specification (`Specification.writings`) is the
specification with the matches of each level, and the existential conditions
of each match, in an order the scope allows, that is well formed
(`isWellFormedDeep`).

**Sets, not orders.** Not every order is enumerated. A feed is cut at a
negative condition, and holds what is written before it: which matches and
conditions come before each cut, as a set, not their order. So the writings
take, of the orders of a sequence the feeds walk in order, one for each set
that some order can put before a cut with every feed cut so far joined, then
the cut, then the rest in an order that joins every feed after it
(`prefixOrders`): at most `1 + c · 2ⁿ⁻¹` set and cut pairs of `n` items,
`c` of them cuts, not `n!` orders, each giving one order for each writing of
the cut accepted there; found in time exponential in `n` (`prefixOrders`,
"Cost").

**Which orders.** A set's order is not the first its scope allows
(jinaga-spec#145). That order can put a match whose cut is a product (an
author before the membership that joins it to the album) before the cut the
set is for, so that the writing does not connect every feed and is dropped,
and with it the feed of the set (`cut-order-product-elsewhere`). Nor is it
chosen greedily: placing a match that joins what is placed before one whose
negative condition joins it otherwise can make that one's cut a product
(`jump`). A set is kept when some order of it has every cut so far joined
(`reach`), and a set after a cut when some order of the rest from there does
(`tail`): whether a cut is joined reads the set before it, not its order.
That every feed of an order that connects every feed is so a feed of a kept
order is the claim `Rule.LosesNoFeed` (jinaga-spec#145, item 1), not proved:
it is checked on the established vectors that set `claims`.

**In context.** Whether a cut inside a nested sequence is joined depends on
what the feed holds when it enters the sequence: a child specification's cut
can be joined only through a match of its parent (`child-context`), a
condition's cut inside a restoring feed only through the feed it restores
(`restored-album`). So each sequence is ordered in the context of the
partial feeds that enter it (`levelThrough`, `negThrough`).

The sequences the feeds walk in order, and so the ones ordered here:
* the matches of the specification, of each child specification, and of each
  negative condition of a negative condition (`levelWritings`), each match
  placed with its level (`level`) and then its negative conditions walked;
* the negative conditions of a match, then its positive conditions that hold
  one, whose matches are already in the level and whose negative conditions
  are walked after the match's own (`conditionWritings`, `liftedWritings`).
A negative condition's own matches are a set to the feeds (`level`): only
the negative conditions inside it are walked in order (`insideWritings`).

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

/-- Every way of taking one item of each list, in order. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (choices xss).map (x :: ·)

/-- **The orders of a sequence whose cuts its feeds need**, by prefix sets
(bit sets of the positions of `items`). An item is placed after a set when
every item it `needs` is in the set; it is placed in one of its writings, as
`writes` gives them after the order placed so far, that `ok` accepts there.

* `reach`: for each set, an order of it placed so, if there is one: the first
  item, by position, that can be placed last, after the order of the rest.
* `steps`: for each set `reach` orders and each item that can be placed
  after it, the item's writings `ok` accepts there, computed once.
* `tail`: for each set `reach` orders, the positions of the items outside it
  in an order they can be placed in after it, if there is one: the first
  item, by position, that can be placed next, then the rest after it.

The orders: the whole sequence (`tail` of the empty set), and for each set
`reach` orders and each item outside it that `cuts`, the set's order, then
each writing of the item `ok` accepts there, then the rest in `tail`'s order.
The rest is written after the prefix the order actually has (`complete`):
each item in its first writing `ok` accepts after it, an order dropped if one
has none. So every order returned is placed so, whatever `writes` and `ok`
read of the prefix; that they read only its set is what makes `tail` find
the rest (`Rule.LosesNoFeed`, not proved). Each order once.

**With no item that cuts**, the sets are not enumerated: the sequence in its
first order (`firstOrder`), each item in its first writing. No feed is cut
in it, so `ok` accepts every writing (its callers' `ok` reads only the feeds
cut there, and with no negative condition there are none), and the sets'
orders are this one: the same orders.

**Cost.** In a sequence of `n` items some of which cut, `2ⁿ` sets, and for
each set `reach` orders, `writes` and `ok` once for each of the `n` items;
then, for each order returned, `writes` and `ok` once for each item after
the cut: exponential in the items of one sequence with a cut, paid once per
rule, when its policy is loaded (`Rule.writingFeeds`). -/
def prefixOrders {α β : Type} [BEq α] (items : List β) (needs : β → β → Bool) (cuts : β → Bool)
    (writes : List α → β → List α) (ok : List α → α → Bool) : List (List α) :=
  if !items.any cuts then
    ((firstOrder needs items.length items).bind fun xs =>
      xs.foldlM (fun o x => (writes o x).head?.map (o ++ [·])) []).toList
  else
  let n := items.length
  let N := 2 ^ n
  let fits (T i : Nat) : Bool := match items[i]? with
    | none => false
    | some x => !T.testBit i && (List.range n).all fun j => j == i || T.testBit j || !(items[j]?.any (needs x))
  let accepted (o : List α) (i : Nat) : List α := (items[i]?).toList.flatMap fun x => (writes o x).filter (ok o)
  let stepsOf (steps : Array (Array (List α))) (T i : Nat) : List α := ((steps[T]?).bind (·[i]?)).getD []
  let (reach, steps) := (List.range N).foldl (fun ((reach, steps) : Array (Option (List α)) × Array (Array (List α))) T =>
    let r := if T == 0 then some [] else (List.range n).findSome? fun i =>
      if T.testBit i then (reach[T - 2 ^ i]?).join.bind fun o => (stepsOf steps (T - 2 ^ i) i).head?.map (o ++ [·])
      else none
    (reach.push r, steps.push ((List.range n).map fun i => match r with
      | some o => if fits T i then accepted o i else []
      | none => []).toArray)) (#[], #[])
  let tail : Array (Option (List Nat)) := (List.range N).reverse.foldl (fun acc T => acc.set! T
    (if T + 1 == N then some [] else (List.range n).findSome? fun i =>
      (acc[T + 2 ^ i]?).join.bind fun t => if (stepsOf steps T i).isEmpty then none else some (i :: t)))
    (Array.replicate N none)
  let complete (o : List α) (is : List Nat) : Option (List α) :=
    is.foldlM (fun o i => (accepted o i).head?.map (o ++ [·])) o
  ((tail[0]?).join.toList.filterMap (complete []) ++ (List.range N).flatMap fun T => (reach[T]?).join.toList.flatMap fun o =>
    (List.range n).flatMap fun i => if items[i]?.any cuts then
      (tail[T + 2 ^ i]?).join.toList.flatMap fun t => (stepsOf steps T i).filterMap fun x => complete (o ++ [x]) t
    else []).eraseDups

/-- The match has a negative condition, at any depth of positive condition:
the level's feeds are cut at it (`negativesOf`, `Feeds.lean`). -/
def Match.cuts (m : Match) : Bool := !(negativesOf [m]).isEmpty

/-- A positive existential condition with no negative condition at any
depth: its matches join the level (`flatten`), and where it is written among
the conditions changes no feed. -/
def Condition.isPlain : Condition → Bool
  | .existential true ms => (negativesOf ms).isEmpty
  | _ => false

/-- A condition the feeds walk in order: a negative condition, or a positive
one that holds one (`Condition.isPlain`). -/
def Condition.isWalked : Condition → Bool
  | .path _ => false
  | c => !c.isPlain

/-- A positive condition, which a match's negative conditions come before in
its feeds (`negativesOf`). -/
def Condition.isPositive : Condition → Bool
  | .existential true _ => true
  | _ => false

/-! ## The feeds a sequence is entered with -/

mutual
  /-- The partial feeds `levelFeeds` hands `k`: those that walk through the
  level `ms` after `P`, each match filtered or restored at each negative
  condition, but not the excluding feeds, which stop. A copy of
  `levelFeeds` with its excluding feeds left out, rather than a parameter of
  it: every proof about `levelFeeds` unfolds it. -/
  def levelThrough (k : List Match → List (List Match)) (P : List Match) : List Match → List (List Match)
    | [] => k P
    | m :: rest => negThrough (fun Q => levelThrough k Q rest) (P ++ level [m]) (negativesOf [m])
  termination_by ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  /-- The partial feeds `negFeeds` hands `k`. -/
  def negThrough (k : List Match → List (List Match)) (Q : List Match) : List (List Match) → List (List Match)
    | [] => k Q
    | ns :: rest =>
      negThrough k (addLast (.existential false (level ns)) Q) rest ++
        (negativesOf ns).attach.flatMap fun ⟨ns', _h⟩ =>
          levelThrough (fun Q' => negThrough k Q' rest) (Q ++ level ns) ns'
  termination_by negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

/-- The excluding feeds of the level `ms` after `P`, each cut at the feed so
far, as a rule's writing cuts them (`writtenFeeds`). -/
def levelStops (P ms : List Match) : List (List Match) := levelFeeds false (fun _ => []) [] P [] ms

/-- The excluding feeds of the negative conditions `negs` after `Q`, each cut
at the feed so far. -/
def negStops (Q : List Match) (negs : List (List Match)) : List (List Match) :=
  negFeeds false (fun _ => []) ⟨[], [], []⟩ Q negs

/-- Every feed of `fs` that walks a successor edge, as a feed of `given`, is
joined (`isJoined`): none is a product. -/
def joinedAll (given : List Label) (fs : List (List Match)) : Bool :=
  fs.all fun f => !walksSuccessor f || isJoined (asFeed given f)

/-- The partial feeds after walking `ms` from each of `ctx`. -/
def through (ctx : List (List Match)) (ms : List Match) : List (List Match) :=
  ctx.flatMap fun P => levelThrough (fun Q => [Q]) P ms

/-! ## Writings -/

theorem sizeOf_conditions_lt {m : Match} {ms : List Match} (h : m ∈ ms) : sizeOf m.conditions < sizeOf ms := by
  have := List.sizeOf_lt_of_mem h
  cases m; simp [Match.conditions] at *; omega

theorem sizeOf_existential_lt {e : Bool} {ns : List Match} {cs : List Condition} (h : Condition.existential e ns ∈ cs) :
    sizeOf ns < sizeOf cs := by
  have := List.sizeOf_lt_of_mem h
  simp at this; omega

mutual
  /-- The writings of the level `ms`, walked match by match, entered with the
  partial feeds `ctx`: its matches in the orders whose cuts its feeds need
  (`prefixOrders`), a match placed when every feed cut so far is joined, each
  match written as its conditions allow in the context it is placed in. -/
  def levelWritings (given : List Label) (ctx : List (List Match)) (ms : List Match) : List (List Match) :=
    prefixOrders ms.attach (fun a b => a.1.needs b.1) (fun a => a.1.cuts)
      (fun o a => conditionWritings given ((through ctx o).map (· ++ level [a.1])) a.1.unknown a.1.conditions)
      (fun o x => joinedAll given (ctx.flatMap fun P => levelStops P (o ++ [x])))
  termination_by sizeOf ms
  decreasing_by exact sizeOf_conditions_lt a.2

  /-- The writings of the match `u` with conditions `cs`, its negative
  conditions entered with the partial feeds `ctx`: its path conditions and
  plain conditions (`Condition.isPlain`) in their order, then its negative
  conditions, then its positive conditions that hold one, in the orders
  whose cuts its feeds need (`prefixOrders`), each written in the context it
  is placed in. -/
  def conditionWritings (given : List Label) (ctx : List (List Match)) (u : Label) (cs : List Condition) :
      List Match :=
    (choices (cs.attach.filter (!·.1.isWalked) |>.map fun c => match c with
      | ⟨.existential e ms, _h⟩ => (insideWritings given [] ms).map (.existential e ·)
      | ⟨.path p, _⟩ => [.path p])).flatMap fun fixed =>
    let negs (o : List Condition) := negativesOf [.mk u (fixed ++ o)]
    (prefixOrders (cs.attach.filter (·.1.isWalked)) (fun a b => a.1.isPositive && !b.1.isPositive) (fun _ => true)
      (fun o c => match c with
        | ⟨.existential true ms, _h⟩ =>
          (liftedWritings given (ctx.flatMap fun Q => negThrough (fun Q => [Q]) Q (negs o)) ms).map (.existential true ·)
        | ⟨.existential false ms, _h⟩ =>
          (insideWritings given ((ctx.flatMap fun Q => negThrough (fun Q => [Q]) Q (negs o)).map (· ++ level ms)) ms).map
            (.existential false ·)
        | ⟨.path p, _⟩ => [.path p])
      (fun o x => joinedAll given (ctx.flatMap fun Q => negStops Q (negs (o ++ [x]))))).map
      fun o => .mk u (fixed ++ o)
  termination_by sizeOf cs
  decreasing_by all_goals first | exact sizeOf_existential_lt _h | (simp_wf; have := sizeOf_existential_lt _h; omega)

  /-- The writings of a positive condition's matches `ms`, which are in the
  level already: their negative conditions walked in their order, entered
  with the partial feeds `ctx`. -/
  def liftedWritings (given : List Label) (ctx : List (List Match)) (ms : List Match) : List (List Match) :=
    prefixOrders ms.attach (fun a b => a.1.needs b.1) (fun a => a.1.cuts)
      (fun o a => conditionWritings given (ctx.flatMap fun Q => negThrough (fun Q => [Q]) Q (negativesOf o))
        a.1.unknown a.1.conditions)
      (fun o x => joinedAll given (ctx.flatMap fun Q => negStops Q (negativesOf (o ++ [x]))))
  termination_by sizeOf ms
  decreasing_by exact sizeOf_conditions_lt a.2

  /-- The writings of a negative condition's matches `ms`, a set to its feeds
  (`level`), in their first order: each negative condition inside them, at
  any depth of positive condition, is walked from the partial feeds `ctx`. -/
  def insideWritings (given : List Label) (ctx : List (List Match)) (ms : List Match) : List (List Match) :=
    match firstOrder (fun a b => a.1.needs b.1) ms.length ms.attach with
    | none => []
    | some o => choices (o.map fun a => (choices (a.1.conditions.attach.map fun c => match c with
        | ⟨.existential true ns, _h⟩ => (insideWritings given ctx ns).map (.existential true ·)
        | ⟨.existential false ns, _h⟩ => (levelWritings given ctx ns).map (.existential false ·)
        | ⟨.path p, _⟩ => [.path p])).map (.mk a.1.unknown ·))
  termination_by sizeOf ms
  decreasing_by all_goals exact Nat.lt_trans (sizeOf_existential_lt _h) (sizeOf_conditions_lt a.2)
end

mutual
  /-- Every writing of the projection, its child specifications entered with
  the partial feeds `ctx` that complete their parent. -/
  def projectionWritings (given : List Label) (ctx : List (List Match)) : Projection → List Projection
    | .fact l => [.fact l]
    | .composite cs => (componentWritings given ctx cs).map .composite

  /-- Every writing of the components: each child specification's matches
  written as a level, and its projection after them. -/
  def componentWritings (given : List Label) (ctx : List (List Match)) : List Component → List (List Component)
    | [] => [[]]
    | .specification n ms p :: cs => (levelWritings given ctx ms).flatMap fun ms' =>
      (projectionWritings given (through ctx ms') p).flatMap fun p' =>
        (componentWritings given ctx cs).map (.specification n ms' p' :: ·)
    | c :: cs => (componentWritings given ctx cs).map (c :: ·)
end

/-- The writings of the normal form `n` (`Specification.writings`). -/
def writingsOf (n : Specification) : List Specification :=
  ((levelWritings n.given [[]] n.matchList).flatMap fun ms =>
    (projectionWritings n.given (through [[]] ms) n.projection).map fun p =>
      { n with matchList := ms, projection := p }).filter isWellFormedDeep

/-- The writings of the specification in an order the scope allows, its
fact, field and hash projections dropped: the matches of its normal form, at
every level, and the existential conditions of each match, in the orders by
prefix sets whose cuts its feeds need (`prefixOrders`), each well formed. Two
specifications with the same normal form have the same writings
(`writings_normalize`). -/
def Specification.writings (s : Specification) : List Specification := writingsOf s.normalize

end JinagaSpec
