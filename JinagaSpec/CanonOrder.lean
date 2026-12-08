import JinagaSpec.Place
import JinagaSpec.NormalForm
import JinagaSpec.DistinctLabels
import JinagaSpec.Established

/-!
# The canonical order (jinaga-spec#156, "canonical order + written cut")

Cut as written (`writtenFeeds`), an excluding feed holds the whole feed so
far, so a read's feeds depend on the order of its matches and on where each
condition is written. The canonical order fixes both before the feeds are
cut: every level's matches are put in one order that reads only the level's
structure, each path condition is written on the later of its two ends, and
each existential condition on the last match of its level it names. The
specification is renamed apart and put in canonical order, a condition
written twice is then kept once (`Specification.collapse`), the order is
computed again, and the feeds are cut as written (`canonFeeds`). The developer's rule:

> Matches are put in a canonical order: the cheapest join from the givens
> first, then matches with more conditions, then structure. A condition's
> excluding feed is everything before it.

A read is refused when one of its feeds in canonical order would be a
product (`ProductFree`, `Bridged`, `ProductFree.lean`, fix F of
jinaga-spec#156):

> Every unknown is joined to the others, not only through a given; and no
> excluding feed in canonical order is a product.

A positive condition joins what it names only once it is placed, on the last
match it names, so two matches joined only through it are not joined in an
excluding feed cut before it (`bridged-product-through-a-positive-condition`).

**A level.** The specification's matches, a child specification's (its
context the givens and its parent's matches, in canonical order), or an
existential condition's (its context the labels around it, in canonical
order). Its matches are ordered greedily (`levelOrder`). Of the matches not
yet placed, the candidates are

1. those joined by a path condition to a placed match of the level, if there
   is one; else
2. those joined to a placed match or to the context; else
3. all of them (never, for a well-formed level whose matches each have a
   path condition: the first match not placed, as written, is joined to the
   context or to a match written before it, which is placed).

Of the candidates, the one of least key (`unitKey`) is placed next. The key
compares, in order:

a. the cost of the cheapest join from the context (`dists`): the fan-out
   steps (a step reaching a match through a role of its own: a successor),
   then the roles walked, lexicographically; a match no join reaches last;
b. more negative conditions of the level naming the match first, then more
   positive ones;
c. the structure (`structKey`): the match's type, and the sorted keys of its
   path conditions, each as its own roles, the other end's type (or its
   position in the context) and the other end's roles. No label's name, and
   not where a condition is written;
d. the match's place in the canonical labelling of the specification
   (`Specification.leafOrder`, `NormalForm.lean`), with each path condition
   written on both ends and each existential condition on every match it
   names (`spreadSpec`), so that it reads neither the order, nor the
   names, nor where a condition is written. It decides only ties: matches
   of one type, with the same path conditions and as many conditions naming
   them (`deleted-and-archived-documents`).

**Where conditions go** (`arrange`). A path condition is written on its later
end, reversed if that is the other one; an existential condition, negative
or positive, on the last match of its level it names (`hostOf`), the first
if it names none, its own level put in canonical order first. A match's path
conditions are sorted by their other end's place in the context, then roles;
its existential conditions negative first, then by the structure of their
matches, then by the labelling.

`canonOrder` alone does not read the same of every writing: criterion (b)
counts a condition written twice as two (`repeated-condition-counted-twice`).
What `Specification.inCanonOrder` reads, the specification ordered,
collapsed and ordered again, is meant to be the same for every writing, but
the labelling, which decides the ties, is canonical only up to the
specification's symmetries: that every writing has feeds of the same keys is
checked on the vectors, not proved. Written in the same portable subset as
`Split.lean`.
-/
namespace JinagaSpec

/-! ## A level's structure -/

/-- The path conditions of a level's matches, each with the label of the match
it is written on. -/
def unitEdges (ms : List Match) : List Edge :=
  ms.flatMap fun m => m.conditions.filterMap fun
    | .path pc => some (m.unknown.name, pc)
    | .existential .. => none

/-- The path conditions among the conditions. -/
def pathsOf (cs : List Condition) : List PathCondition :=
  cs.filterMap fun | .path pc => some pc | .existential .. => none

/-- The existential conditions of a level's matches, in order. -/
def existentials (ms : List Match) : List Condition := ms.flatMap fun m => m.conditions.filter (!·.isPath)

/-- A path condition of the edges joins `x` and `y`, in either direction. -/
def joins (es : List Edge) (x y : Name) : Bool :=
  es.any fun (a, pc) => (a == x && pc.labelRight == y) || (a == y && pc.labelRight == x)

/-- A cost: fan-out steps, then roles walked. -/
abbrev Cost := Nat × Nat

/-- The lesser cost, lexicographically, of two that may be missing. -/
def minCost : Option Cost → Option Cost → Option Cost
  | none, c => c
  | some a, none => some a
  | some a, some b => if b.1 < a.1 || (b.1 == a.1 && b.2 < a.2) then some b else some a

/-- The cost of `x`, read from the costs `d` of the nodes. -/
def costOf (nodes : List Name) (d : List (Option Cost)) (x : Name) : Option Cost :=
  match indexIn x nodes with
  | some i => d.getD i none
  | none => none

/-- The cost of reaching `x` by one path condition of `es` from a node of cost
`d`: a step adds a fan-out when the roles on `x`'s side are not empty (`x` is
reached as a successor), and the roles on both sides. -/
def relaxCost (es : List Edge) (d : Name → Option Cost) (x : Name) : Option Cost :=
  es.foldl (fun acc (a, pc) =>
    let len := pc.rolesLeft.length + pc.rolesRight.length
    let viaRight := if a == x then (d pc.labelRight).map fun c => (c.1 + (if pc.rolesLeft.isEmpty then 0 else 1), c.2 + len) else none
    let viaLeft := if pc.labelRight == x then (d a).map fun c => (c.1 + (if pc.rolesRight.isEmpty then 0 else 1), c.2 + len) else none
    minCost acc (minCost viaRight viaLeft)) (d x)

/-- **The cheapest join** of each node, the context then the units, from the
context: the context costs nothing, and each round lets every path condition
lower a cost (Bellman-Ford). As many rounds as units, since a cheapest join
visits each unit once. -/
def dists (ctx units : List Name) (es : List Edge) : List (Option Cost) :=
  let nodes := ctx ++ units
  (List.range units.length).foldl (fun d _ => nodes.map (relaxCost es (costOf nodes d)))
    (nodes.map fun x => if ctx.contains x then some (0, 0) else none)

/-- How many of the conditions are existential with the flag `e` and name `x`. -/
def naming (cs : List Condition) (e : Bool) (x : Name) : Nat :=
  cs.countP fun c => match c with
    | .existential e' _ => e' == e && c.freeLabels.contains x
    | .path _ => false

/-- An end of a path condition: its place in the context, or its type. -/
def endKey (ctx : List Name) (ms : List Match) (x : Name) : List Nat :=
  match indexIn x ctx with
  | some p => [0, p]
  | none => 1 :: nameKey (((ms.find? (·.unknown.name == x)).map (·.unknown.type)).getD "")

/-- The path conditions of the level at `x`, each from `x`'s side: its roles,
the other end, the other end's roles. A path condition from `x` to itself
counts from both sides. -/
def edgeKeys (ctx : List Name) (ms : List Match) (x : Name) : List (List Nat) :=
  (unitEdges ms).flatMap fun (a, pc) =>
    (if a == x then [listKey roleKey pc.rolesLeft ++ endKey ctx ms pc.labelRight ++ listKey roleKey pc.rolesRight] else []) ++
    (if pc.labelRight == x then [listKey roleKey pc.rolesRight ++ endKey ctx ms a ++ listKey roleKey pc.rolesLeft] else [])

/-- **The structure of a match** of the level: its type, and the keys of its
path conditions, sorted. No label's name, and not where a condition is written. -/
def structKey (ctx : List Name) (ms : List Match) (m : Match) : List Nat :=
  nameKey m.unknown.type ++ listKey id (sortKeys (edgeKeys ctx ms m.unknown.name))

/-- **The key of a match of the level** (`ms`, in the context `ctx`, its
cheapest joins `d`): its cost, the negative and then the positive conditions
of the level that name it (more first), its structure, and its rank in the
labelling. -/
def unitKey (rank : Name → Nat) (ctx : List Name) (ms : List Match) (d : Name → Option Cost) (m : Match) : List Nat :=
  let x := m.unknown.name
  let cs := existentials ms
  (match d x with
    | some (f, l) => [0, f, l]
    | none => [1, 0, 0]) ++
    [cs.length - naming cs false x, cs.length - naming cs true x] ++ structKey ctx ms m ++ [rank x]

/-! ## The order of a level -/

/-- The next unit to place, of the units `rest` (indices), after `placed`:
of the candidates (joined to a placed unit; else joined to a placed unit or
the context; else any), the one of least key. -/
def pickNext (joined : Nat → Nat → Bool) (toCtx : Nat → Bool) (key : Nat → List Nat)
    (placed rest : List Nat) : Nat :=
  let c1 := rest.filter fun u => placed.any (joined u)
  let c2 := rest.filter fun u => toCtx u || placed.any (joined u)
  let cands := if !c1.isEmpty then c1 else if !c2.isEmpty then c2 else rest
  match cands with
  | [] => 0
  | c :: cs => minByKey key c cs

/-- The units placed one at a time (`pickNext`), at most `n` times. -/
def greedy (joined : Nat → Nat → Bool) (toCtx : Nat → Bool) (key : Nat → List Nat) :
    Nat → List Nat → List Nat → List Nat
  | 0, placed, rest => placed ++ rest
  | _ + 1, placed, [] => placed
  | n + 1, placed, rest@(_ :: _) =>
    let x := pickNext joined toCtx key placed rest
    greedy joined toCtx key n (placed ++ [x]) (rest.erase x)

/-- **The canonical order of a level**, as indices into it. -/
def levelOrder (rank : Name → Nat) (ctx : List Name) (ms : List Match) : List Nat :=
  let es := unitEdges ms
  let units := ms.map (·.unknown.name)
  let d := costOf (ctx ++ units) (dists ctx units es)
  let name := fun i => (units.getD i "")
  greedy (fun i j => joins es (name i) (name j)) (fun i => es.any fun (a, pc) => a == name i && ctx.contains pc.labelRight)
    (fun i => match ms[i]? with
      | some m => unitKey rank ctx ms d m
      | none => [])
    ms.length [] (List.range ms.length)

/-- The items of `L` at the indices, in their order. -/
def permuteBy {α : Type} (idx : List Nat) (L : List α) : List α := idx.filterMap (L[·]?)

/-- The names of a level's matches in canonical order. -/
def orderedNames (rank : Name → Nat) (ctx : List Name) (ms : List Match) : List Name :=
  (permuteBy (levelOrder rank ctx ms) ms).map (·.unknown.name)

/-! ## Where conditions go -/

/-- The path conditions written on the `i`th match of `L` once each is written
on its later end: as written if that is the match it is written on, or the
other end is not a match of `L`; reversed if the other end is later. -/
def homed (L : List Match) (i : Nat) : List PathCondition :=
  let units := L.map (·.unknown.name)
  (unitEdges L).filterMap fun (a, pc) =>
    match indexIn a units, indexIn pc.labelRight units with
    | some ia, some ib =>
      if ia < ib then (if ib == i then some ⟨pc.rolesRight, a, pc.rolesLeft⟩ else none)
      else if ia == i then some pc else none
    | some ia, none => if ia == i then some pc else none
    | none, _ => none

/-- The order of a match's path conditions: its other end's place in the
context `ctx`, then its roles. -/
def pathSortKey (ctx : List Name) (pc : PathCondition) : List Nat :=
  ((indexIn pc.labelRight ctx).getD ctx.length) :: listKey roleKey pc.rolesLeft ++ listKey roleKey pc.rolesRight

/-- The order of a match's existential conditions: negative first, then the
structure of their matches, in canonical order, then the rank of the first. -/
def condSortKey (rank : Name → Nat) (ctx : List Name) : Condition → List Nat
  | .path _ => []
  | .existential e ns =>
    (if e then 1 else 0) :: listKey id (ns.map (structKey ctx ns)) ++ [(ns.head?.map (rank ·.unknown.name)).getD 0]

/-- **A level in canonical order, its conditions placed** (`L`, its own
levels already canonical, in the context `ctx` followed by its matches): each
path condition on its later end (`homed`), each existential condition on the
last match it names (`hostOf`), each match's conditions sorted. -/
def arrange (rank : Name → Nat) (ctx : List Name) (L : List Match) : List Match :=
  let cs := existentials L
  L.zipIdx.map fun (m, i) => .mk m.unknown
    (((homed L i).mergeSort fun a b => pathSortKey ctx a ≤ pathSortKey ctx b).map .path ++
      (cs.filter (hostOf L · == i)).mergeSort fun a b => condSortKey rank ctx a ≤ condSortKey rank ctx b)

/-- One level put in canonical order (`levelOrder`), its matches `inner`
being its own with their existential conditions' levels already canonical,
in the context `ctx`. -/
def levelStep (rank : Name → Nat) (ctx : List Name) (ms inner : List Match) : List Match :=
  arrange rank (ctx ++ orderedNames rank ctx ms) (permuteBy (levelOrder rank ctx ms) inner)

mutual
  /-- Each existential condition's level of the matches put in canonical
  order, in the context `ctx`. -/
  def canonIn (rank : Name → Nat) (ctx : List Name) : List Match → List Match
    | [] => []
    | .mk u cs :: rest => .mk u (canonConds rank ctx cs) :: canonIn rank ctx rest

  def canonConds (rank : Name → Nat) (ctx : List Name) : List Condition → List Condition
    | [] => []
    | .path pc :: cs => .path pc :: canonConds rank ctx cs
    | .existential e ns :: cs =>
      .existential e (levelStep rank ctx ns (canonIn rank (ctx ++ orderedNames rank ctx ns) ns)) ::
        canonConds rank ctx cs
end

/-- **A level in canonical order**, at every depth, in the context `ctx`. -/
def canonLevel (rank : Name → Nat) (ctx : List Name) (ms : List Match) : List Match :=
  levelStep rank ctx ms (canonIn rank (ctx ++ orderedNames rank ctx ms) ms)

mutual
  /-- Each child specification in canonical order, in the context `ctx` of the
  givens and its parent's matches. -/
  def canonProjection (rank : Name → Nat) (ctx : List Name) : Projection → Projection
    | .fact l => .fact l
    | .composite cs => .composite (canonComponents rank ctx cs)

  def canonComponents (rank : Name → Nat) (ctx : List Name) : List Component → List Component
    | [] => []
    | .specification n ms p :: cs =>
      .specification n (canonLevel rank ctx ms) (canonProjection rank (ctx ++ orderedNames rank ctx ms) p) ::
        canonComponents rank ctx cs
    | c :: cs => c :: canonComponents rank ctx cs
end

/-! ## The labelling that decides ties -/

/-- A level written as every writing of it is alike: each path condition
between two of its matches written on both ends, a path condition from a
match to itself both ways, and each existential condition on every match of
the level it names (on every match if it names none). -/
def spreadStep (L : List Match) : List Match :=
  let es := unitEdges L
  let cs := existentials L
  let units := L.map (·.unknown.name)
  L.map fun m =>
    let x := m.unknown.name
    .mk m.unknown (m.conditions.filter (·.isPath) ++
      (es.filter fun (_, pc) => pc.labelRight == x).map (fun (a, pc) => .path ⟨pc.rolesRight, a, pc.rolesLeft⟩) ++
      cs.filter fun c => c.freeLabels.contains x || !units.any c.freeLabels.contains)

mutual
  def spreadIn : List Match → List Match
    | [] => []
    | .mk u cs :: rest => .mk u (spreadConds cs) :: spreadIn rest

  def spreadConds : List Condition → List Condition
    | [] => []
    | .path pc :: cs => .path pc :: spreadConds cs
    | .existential e ns :: cs => .existential e (spreadStep (spreadIn ns)) :: spreadConds cs
end

mutual
  def spreadProjection : Projection → Projection
    | .fact l => .fact l
    | .composite cs => .composite (spreadComponents cs)

  def spreadComponents : List Component → List Component
    | [] => []
    | .specification n ms p :: cs => .specification n (spreadStep (spreadIn ms)) (spreadProjection p) :: spreadComponents cs
    | c :: cs => c :: spreadComponents cs
end

/-- The specification spread at every level (`spreadStep`), its fact, field and
hash projections dropped. -/
def spreadSpec (s : Specification) : Specification :=
  { s.erase with matchList := spreadStep (spreadIn s.matchList), projection := spreadProjection s.erase.projection }

/-- **`t` is a writing of `s`** (jinaga-spec#156): renamed apart
(`withDistinctLabels`) and spread (`spreadSpec`), `s` with its labels renamed
legally sorts as `t`. So `t` is `s` with the matches of each level and the
conditions of each match in any order, each path condition between two
matches on either end, each existential condition on any match at or after
the last one it names (any match if it names none), and its unknowns renamed
legally, a label declared again in another scope included; its fact, field
and hash projections aside. A condition written twice is spread twice:
collapsing it is not a writing (`repeated-negative-condition`). -/
def Specification.WritingOf (s t : Specification) : Prop :=
  ∃ ρ, (spreadSpec (withDistinctLabels s)).LegalRenaming ρ ∧
    ((spreadSpec (withDistinctLabels s)).relabel ρ).sorted = (spreadSpec (withDistinctLabels t)).sorted

/-- `Specification.WritingOf`, decided (`Specification.isWritingOf_iff`): the
two renamed apart and spread have one normal form. -/
def Specification.isWritingOf (s t : Specification) : Bool :=
  specKey (spreadSpec (withDistinctLabels s)).normalize == specKey (spreadSpec (withDistinctLabels t)).normalize

/-- Each label's place in the order `o`, a label not in it after every one. -/
def rankIn (o : List Name) (x : Name) : Nat := (indexIn x o).getD o.length

/-! ## The specification in canonical order -/

/-- **The specification in canonical order**: every level, at every depth, in
canonical order, its conditions placed (`canonLevel`), with ties decided by
each label's place in the labelling of the specification spread
(`spreadSpec`, `Specification.leafOrder`), computed once.

It asks that no two matches, at any depth, declare the same label: apply it
to the specification renamed apart (`withDistinctLabels`), as `canonFeeds`
does (`canonOrder_reads` assumes `DistinctLabels` of every descendant).
Otherwise the order can put a match before a condition that declares its
label again: `(g: G) { d: D [ d->group: G = g, !E { x: X [ x->d: D = d ] } ] x: X [ x = g->owner: X ] }`
in canonical order places `x` first, and the condition on `d` then declares
`x` in its scope, so the result is not well formed. -/
def Specification.canonOrder (s : Specification) : Specification :=
  let rank := rankIn (spreadSpec s).leafOrder
  let ctx := s.given.map (·.name)
  { s with matchList := canonLevel rank ctx s.matchList,
           projection := canonProjection rank (ctx ++ orderedNames rank ctx s.matchList) s.projection }

/-- **A read or a rule in canonical order** (jinaga-spec#156): the specification
renamed apart, in canonical order, collapsed (`Specification.collapse`: a
condition written twice on a match is kept once), in canonical order again,
and cut as written. Without the collapse, a condition written twice is a
sibling the written cut keeps (`repeated-negative-condition`). The collapse
is per match, so it comes after the order: the order puts each existential
condition on its host, so a condition written twice, on any two matches, is
then written twice on one (`repeated-condition-on-two-matches`). Collapsed
before the order instead, a condition written twice on two matches is kept
twice and counts twice in the order's key (criterion b), and written twice
on one match counts once: two writings get different orders
(`repeated-condition-counted-twice`). So the order is computed again, from
the specification with each condition once. -/
def Specification.inCanonOrder (s : Specification) : Specification :=
  (withDistinctLabels s).canonOrder.collapse.canonOrder

/-- **The feeds of a read or a rule**: the specification in canonical order
(`Specification.inCanonOrder`), cut as written. -/
def canonFeeds (s : Specification) : List Specification := writtenFeeds s.inCanonOrder

end JinagaSpec
