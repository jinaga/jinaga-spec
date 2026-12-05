import JinagaSpec.Split

/-!
# The normal form of a specification (jinaga-spec#104)

Two writings of a rule mean the same and must have the same feeds: the
matches of each level in another order its scope allows, the conditions of
each match in another order, and the unknowns under other names. The normal
form (`Specification.normalize`) forgets all three, and the rule's writings
are enumerated from it (`Specification.writings`, `Writings.lean`), so two
writings of a rule have the same writings, and so the same feeds, by
construction.

**Order.** The normal form sorts the matches of every level and the
conditions of every match by their key (`matchKey`, `conditionKey`): the
match or condition written out as numbers, names as their characters' code
points, so that two keys are equal only for equal matches
(`matchKey_prefixFree`, `Proofs/NormalForm.lean`). Text would not do:
`->a: T->b: U = g` is the text of a path condition through roles `a` and `b`,
and of one through a role named `a: T->b`. Two specifications that differ
only in those orders (`Specification.Reorders`) sort alike
(`Specification.sorted_reorders`).

**Names.** Sorting reads the unknowns' names, so the normal form first names
them canonically (`Specification.leastNamed`): the unknowns are numbered, the
first `u0`, the next `u1`, and so on (`canonicalName`; `u` gains `_` until no
given's name begins with it), in the numbering whose sorted specification
has the least key (`specKey`). The numberings are not all tried. They are
found one unknown at a time, individualization and refinement as in
canonical graph labelling: the next unknown is each of those whose number,
the unknowns not yet numbered all named `u` alike, gives the least key so
far (`orderings`). Where one does, that is the only one tried; where several
tie, each is, and the least of what they lead to is taken. A choice reads
only the givens' names, the types, roles and structure of the matches and
conditions, and the numbers already given, never an unknown's own name, so
two specifications that differ in their unknowns' names (a legal renaming,
`Specification.LegalRenaming`) have the same normal form
(`Specification.normalize_relabel`), and so do two that differ in order too
(`Specification.Rewrites`, `Specification.normalize_rewrites`).

A renaming is a function of names: every occurrence of a label is renamed
alike. Two sibling existential conditions, or two child specifications, may
each declare a label of one name (`isWellFormed`), and a renaming that gives
them different names is not one: the normal form keeps the two sharing a
name, so that rule and the one with the two names apart may have different
normal forms (`docs/findings.md`).

The givens keep their names: a given's identity is its position, so a
renaming of the givens is another rule.

Ties need two unknowns that the numbers so far do not tell apart: two
alike, which lead to the same normal form, or two whose difference lies
further from the numbered ones than the names `u` show (`tiedUnknowns`,
`NormalFormCases.lean`). The search skips a tied unknown that a checked
symmetry of the specification takes a kept one to
(`Specification.symmetric`), which leaves the least key unchanged
(`Specification.mem_named_namings`); a tie with no symmetry the candidates
find, or that is no symmetry, multiplies the work by the number of tied
unknowns. Trees joined by path conditions still branch so: a leaf under the
parent of the numbered one and a leaf under another tie, the parents both
named `u`. A policy normalizes each rule and each of its writing feeds,
once, when it is loaded, and refuses a rule whose searches take more than
`normalizeFuel` steps (`Rule.normalizesWithin`, `Content.lean`), counted
with the fuel before any is searched without it
(`Specification.normalizeWithin`).

The normal form drops the fact, field and hash projections (`erase`): a feed
reads none of them, and two rules that differ only in what they project have
the same feeds.

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-! ## Projections

A feed has no projection: it reads a specification's matches, and its child
specifications' (`projectionFeeds`). So the normal form drops the fact, field
and hash projections, at every depth, and keeps the child specifications. -/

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

/-! ## Keys

A specification, match or condition is sorted by its key: itself written out
as a list of numbers, which two different ones never share. Each list is
written as `1` before each item and `0` at its end; a name as the list of its
characters' code points; a condition with a tag, `0` for a path and `1` for
an existential condition, and an existential condition's `exists` as `1` or
`0`; a projection and a component likewise with a tag. Keys are compared as
lists of numbers, item by item. -/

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

mutual
  def projectionKey : Projection → List Nat
    | .fact l => 0 :: nameKey l
    | .composite cs => 1 :: componentsKey cs

  def componentKey : Component → List Nat
    | .fact n l => 0 :: nameKey n ++ nameKey l
    | .field n l f => 1 :: nameKey n ++ nameKey l ++ nameKey f
    | .hash n l => 2 :: nameKey n ++ nameKey l
    | .specification n ms p => 3 :: nameKey n ++ matchesKey ms ++ projectionKey p

  def componentsKey : List Component → List Nat
    | [] => [0]
    | c :: cs => 1 :: componentKey c ++ componentsKey cs
end

def specKey (s : Specification) : List Nat :=
  listKey labelKey s.given ++ matchesKey s.matchList ++ projectionKey s.projection

/-! ## Sorting -/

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
every match sorted by their key: the same for every order of them
(`Specification.sorted_reorders`). -/
def Specification.sorted (s : Specification) : Specification :=
  { s with matchList := sortMatches (normalizeEach s.matchList), projection := normalizeProjection s.projection }

/-! ## Reorderings

What sorting forgets: the order of the matches of every level and of the
conditions of every match. A relation for the proofs
(`Specification.sorted_reorders`); nothing computes it. -/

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
match in any order. A writing of `s` in another order its scope allows is
one. -/
def Specification.Reorders (s t : Specification) : Prop :=
  s.given = t.given ∧ (∃ l, ReordersMatches s.matchList l ∧ l.Perm t.matchList) ∧
    ReordersProjection s.projection t.projection

/-! ## Labels and renaming -/

/-- Every label the specification's matches and projection declare or name,
at every depth, its child specifications' included; not its givens. -/
def Specification.labelsIn (s : Specification) : List Name :=
  declaredInMatches s.matchList ++ usedInMatches s.matchList ++ s.projection.allLabels

mutual
  /-- Each label `x` the matches declare or name, at every depth, named `f x`. -/
  def relabelMatches (f : Name → Name) : List Match → List Match
    | [] => []
    | .mk u cs :: ms => .mk { u with name := f u.name } (relabelConditions f cs) :: relabelMatches f ms

  def relabelConditions (f : Name → Name) : List Condition → List Condition
    | [] => []
    | .path pc :: cs => .path { pc with labelRight := f pc.labelRight } :: relabelConditions f cs
    | .existential e ms :: cs => .existential e (relabelMatches f ms) :: relabelConditions f cs
end

mutual
  def relabelProjection (f : Name → Name) : Projection → Projection
    | .fact l => .fact (f l)
    | .composite cs => .composite (relabelComponents f cs)

  def relabelComponents (f : Name → Name) : List Component → List Component
    | [] => []
    | .fact n l :: cs => .fact n (f l) :: relabelComponents f cs
    | .field n l x :: cs => .field n (f l) x :: relabelComponents f cs
    | .hash n l :: cs => .hash n (f l) :: relabelComponents f cs
    | .specification n ms p :: cs =>
      .specification n (relabelMatches f ms) (relabelProjection f p) :: relabelComponents f cs
end

/-- The specification with each label `x` of its matches and projection named
`f x`; its givens as they are. -/
def Specification.relabel (f : Name → Name) (s : Specification) : Specification :=
  { s with matchList := relabelMatches f s.matchList, projection := relabelProjection f s.projection }

/-- `ρ` renames the unknowns of `s` legally: it keeps every given's name, and
gives different names to different labels of `s` and its givens. So it names
no unknown as a given, or as another unknown. -/
def Specification.LegalRenaming (s : Specification) (ρ : Name → Name) : Prop :=
  (∀ l ∈ s.given, ρ l.name = l.name) ∧
    ∀ x ∈ s.labelsIn ++ s.given.map (·.name), ∀ y ∈ s.labelsIn ++ s.given.map (·.name), ρ x = ρ y → x = y

/-- `t` is `s` written again: its unknowns renamed legally, and the matches of
every level and the conditions of every match in any order. -/
def Specification.Rewrites (s t : Specification) : Prop :=
  ∃ ρ, s.LegalRenaming ρ ∧ (s.relabel ρ).Reorders t

/-! ## Canonical names -/

/-- Where `x` first is in `xs`, if it is there. -/
def indexIn (x : Name) : List Name → Option Nat
  | [] => none
  | y :: ys => if y == x then some 0 else (indexIn x ys).map (· + 1)

/-- `u`, with as many `_` after it as it takes for no given's name to begin
with it (character by character): the start of every canonical name, so
that none is a given's (`unknownPrefix_not_prefix`). -/
def unknownPrefix (given : List Label) : Name :=
  let longest := given.foldl (fun n l => max n l.name.length) 0
  let start (k : Nat) : Name := "u" ++ "".pushn '_' k
  start (((List.range longest).find? fun k => !given.any fun l => (start k).toList.isPrefixOf l.name.toList).getD
    longest)

/-- The labels of `s` that are not givens: the unknowns, once each. -/
def Specification.unknowns (s : Specification) : List Name :=
  (s.labelsIn.filter fun x => !s.given.any (·.name == x)).eraseDups

/-- The name of `x` once the unknowns `named` are numbered in order: the
`i`th is `base` followed by `i`, an unknown not yet numbered is `base`, and a
given keeps its name. -/
def canonicalName (base : Name) (unknowns named : List Name) (x : Name) : Name :=
  match indexIn x named with
  | some i => base ++ toString i
  | none => if unknowns.contains x then base else x

/-- `s` with the unknowns `named` numbered in order, the others all `base`,
then sorted. -/
def Specification.named (s : Specification) (named : List Name) : Specification :=
  (s.relabel (canonicalName (unknownPrefix s.given) s.unknowns named)).sorted

/-- The items of `tied` but those a kept one before them stands for
(`same v u`): each kept once its predecessors are. -/
def pruneTied (same : Name → Name → Bool) (tied : List Name) : List Name :=
  tied.foldl (fun kept u => if kept.any (same · u) then kept else kept ++ [u]) []

/-- The orders of `r` after `p` that the search finds: each time, each item
of those left whose `score` after those before it is least, but those an
item kept before them stands for (`same p v u`); `p` itself once none is
left, for `n` at least the length of `r`. -/
def orderings (score : List Name → Name → List Nat) (same : List Name → Name → Name → Bool) :
    Nat → List Name → List Name → List (List Name)
  | _, p, [] => [p]
  | 0, _, _ :: _ => []
  | n + 1, p, r@(_ :: _) =>
    let scored := r.map fun u => (u, score p u)
    let tied := (scored.filter fun (_, k) => scored.all fun (_, k') => k ≤ k').map (·.1)
    (pruneTied (same p) tied).flatMap fun u => orderings score same n (p ++ [u]) (r.filter (· != u))

/-- `orderings`, its work counted: `some` of what is left of `fuel` once the
search has taken one from it at each order it extends, with the orders it
finds (`orderingsWithin_orderings`), or `none` if it runs out. -/
def orderingsWithin (score : List Name → Name → List Nat) (same : List Name → Name → Name → Bool) :
    Nat → Nat → List Name → List Name → Option (Nat × List (List Name))
  | fuel, _, p, [] => some (fuel, [p])
  | fuel, 0, _, _ :: _ => some (fuel, [])
  | fuel, n + 1, p, r@(_ :: _) =>
    if fuel = 0 then none else
    let scored := r.map fun u => (u, score p u)
    let tied := (scored.filter fun (_, k) => scored.all fun (_, k') => k ≤ k').map (·.1)
    (pruneTied (same p) tied).foldlM (fun (f, os) u =>
      (orderingsWithin score same f n (p ++ [u]) (r.filter (· != u))).map fun (f', os') => (f', os ++ os'))
      (fuel - 1, [])

/-- The item of `x :: xs` with the least key; the first of them, if several. -/
def minByKey {α : Type} (key : α → List Nat) : α → List α → α
  | x, [] => x
  | x, y :: ys => minByKey key (if key x ≤ key y then x else y) ys

/-- The renaming that exchanges the `i`th of `o` and the `i`th of `o'`. -/
def exchange (o o' : List Name) (x : Name) : Name :=
  match indexIn x o, indexIn x o' with
  | some i, _ => o'.getD i x
  | none, some i => o.getD i x
  | none, none => x

mutual
  /-- The matches that enclose the match of `x`, outermost first, and it, by
  their unknowns and the labels declared in their conditions at any depth, if
  one of `ms` declares `x` at any depth. -/
  def enclosingMatches (x : Name) : List Match → Option (List (Name × List Name))
    | [] => none
    | .mk u cs :: ms =>
      if u.name == x then some [(u.name, declaredInConditions cs)]
      else ((enclosingConditions x cs).map ((u.name, declaredInConditions cs) :: ·)).orElse fun _ =>
        enclosingMatches x ms

  def enclosingConditions (x : Name) : List Condition → Option (List (Name × List Name))
    | [] => none
    | .path _ :: cs => enclosingConditions x cs
    | .existential _ ms :: cs => (enclosingMatches x ms).orElse fun _ => enclosingConditions x cs
end

mutual
  def enclosingProjection (x : Name) : Projection → Option (List (Name × List Name))
    | .fact _ => none
    | .composite cs => enclosingComponents x cs

  def enclosingComponents (x : Name) : List Component → Option (List (Name × List Name))
    | [] => none
    | .specification _ ms p :: cs =>
      ((enclosingMatches x ms).orElse fun _ => enclosingProjection x p).orElse fun _ => enclosingComponents x cs
    | _ :: cs => enclosingComponents x cs
end

/-- The matches that enclose the match of `x` in its level, outermost first,
and it: each by its unknown and the labels declared under it. -/
def Specification.enclosing (s : Specification) (x : Name) : List (Name × List Name) :=
  ((enclosingMatches x s.matchList).orElse fun _ => enclosingProjection x s.projection).getD []

/-- The labels of a chain of enclosing matches, outermost first (as
`enclosing` gives them): the chain itself, then the other labels declared
under the outermost, in the order written. -/
def alignedLabels (e : List (Name × List Name)) : List Name :=
  let chain := e.map (·.1)
  chain ++ ((e.head?.map (·.2)).getD []).filter (· ∉ chain)

/-- The label the match of `x` in `ms` names in its first path condition, if
`ms` holds one for `x`. -/
def pathParent (ms : List Match) (x : Name) : Option Name :=
  (ms.find? (·.unknown.name == x)).bind fun m => m.conditions.findSome? fun
    | .path pc => some pc.labelRight
    | .existential .. => none

/-- `x`, then the match of `ms` it names first in a path condition, and so on
while one of `ms` holds it, at most `n` times: the chain from `x` up the
level's path conditions, innermost first. -/
def pathChain (ms : List Match) : Nat → Name → List Name
  | 0, x => [x]
  | n + 1, x =>
    match pathParent ms x with
    | some y => if ms.any (·.unknown.name == y) then x :: pathChain ms n y else [x]
    | none => [x]

/-- `xs`, then the unknowns of the matches of `ms` that name one of them in a
path condition, and so on, `n` times: the level's matches below `xs`. -/
def pathBelow (ms : List Match) : Nat → List Name → List Name
  | 0, _ => []
  | n + 1, xs =>
    let next := (ms.filter fun m => m.conditions.any fun
      | .path pc => xs.contains pc.labelRight
      | .existential .. => false).map (·.unknown.name)
    xs ++ if next.isEmpty then [] else pathBelow ms n next

/-- The labels of the subtree of the level `ms` under the `k`th of the chain
`c` (`pathChain`): the chain from there down, then the other matches below
it (`pathBelow`) in the order written, then the labels each declares in its
conditions. -/
def pathLabels (ms : List Match) (c : List Name) (k : Nat) : List Name :=
  let chain := (c.take (k + 1)).reverse
  let below := chain ++ ((pathBelow ms ms.length ((c.drop k).take 1)).filter (· ∉ chain)).eraseDups
  below ++ below.flatMap fun x => ((ms.find? (·.unknown.name == x)).map (declaredInConditions ·.conditions)).getD []

/-- `σ` is a symmetry of `s` that keeps `p`: it maps the unknowns to
unknowns, undoing itself; it keeps the givens' names and those of `p`; and
`s` renamed by it sorts as `s` does. -/
def Specification.isSymmetry (s : Specification) (p : List Name) (σ : Name → Name) : Bool :=
  s.unknowns.all (fun x => s.unknowns.contains (σ x) && σ (σ x) == x) &&
    s.given.all (fun l => σ l.name == l.name) && p.all (fun x => σ x == x) &&
    specKey (s.relabel σ).sorted == specKey s.sorted

/-- The search's score: the key of `s` with `p` numbered, then `u`. -/
def Specification.score (s : Specification) (p : List Name) (u : Name) : List Nat :=
  specKey (s.named (p ++ [u]))

/-- `u` is `v` after `p` up to a symmetry of `s` that keeps `p`, by one of the
renamings tried, the cheapest first: the two exchanged; or the matches of
the two, or those that enclose them one level out at a time (`enclosing`),
exchanged with the labels declared under them, the chains down to `v` and
`u` paired first, the rest in the order written (`alignedLabels`); or, in
the specification's own level, the matches below the two, or below those
they name through path conditions one step up at a time (`pathChain`),
exchanged likewise (`pathLabels`). Only the check (`isSymmetry`) matters to
the normal form: a symmetry these miss costs a branch of the search, never
a different result. -/
def Specification.symmetric (s : Specification) (p : List Name) (v u : Name) : Bool :=
  let holds (σ : Name → Name) := σ v == u && s.isSymmetry p σ
  let ev := s.enclosing v
  let eu := s.enclosing u
  let ms := s.matchList
  let cv := pathChain ms ms.length v
  let cu := pathChain ms ms.length u
  holds (exchange [v] [u]) ||
    (List.range (min ev.length eu.length)).any (fun k =>
      holds (exchange (alignedLabels (ev.drop (ev.length - (k + 1)))) (alignedLabels (eu.drop (eu.length - (k + 1)))))) ||
    (List.range (min cv.length cu.length)).any fun k => holds (exchange (pathLabels ms cv k) (pathLabels ms cu k))

/-- The numberings of the unknowns of `s` the search finds: each time, each
unknown whose number gives the least key so far, but one a symmetry of `s`
takes a kept one to. -/
def Specification.namings (s : Specification) : List (List Name) :=
  orderings s.score s.symmetric s.unknowns.length [] s.unknowns

/-- `s` under the numbering of its unknowns, of the orders `os`, whose sorted
specification has the least key. -/
def Specification.leastOf (s : Specification) (os : List (List Name)) : Specification :=
  match os.map s.named with
  | [] => s.sorted
  | n :: ns => minByKey specKey n ns

/-- `s` under the numbering of its unknowns, of those the search finds, whose
sorted specification has the least key. The search finds one at least, so
`leastOf`'s first case is never taken (`Chosen.exists`,
`Specification.mem_named_namings`). -/
def Specification.leastNamed (s : Specification) : Specification := s.leastOf s.namings

/-- **The normal form**: the specification with its fact, field and hash
projections dropped, its unknowns named canonically, and the matches of
every level and the conditions of every match sorted. The same for every
writing of it (`Specification.normalize_rewrites`). -/
def Specification.normalize (s : Specification) : Specification := s.erase.leastNamed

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

/-- The specifications but those that sort as one before them, or as one of
`seen`, which holds sorted specifications. One that sorts as another has its
normal form (`Specification.normalize_sorted`): dropping it first saves
normalizing it, and leaves `firstOfNormalForms` as it is. -/
def firstOfSorted (seen : List Specification) : List Specification → List Specification
  | [] => []
  | f :: fs =>
    let o := f.sorted
    if seen.any o.beq then firstOfSorted seen fs else f :: firstOfSorted (o :: seen) fs

/-- The normal form of `s` (`Specification.normalizeWithin_normalize`), and
what is left of `fuel` once its search has taken a step from it for each
order it extends; or `none` if it runs out. -/
def Specification.normalizeWithin (fuel : Nat) (s : Specification) : Option (Specification × Nat) :=
  let e := s.erase
  (orderingsWithin e.score e.symmetric fuel e.unknowns.length [] e.unknowns).map fun (f, os) => (e.leastOf os, f)

end JinagaSpec
