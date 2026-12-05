import JinagaSpec.Split
import JinagaSpec.Label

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
given's name begins with it), in the order of the canonical leaf of
`Label.lean` (jinaga-spec#114): colour refinement of the specification's graph
(`Specification.graph`), individualization of the target cell's unknowns, and
of the leaves found, the one whose sorted specification has the least key
(`specKey`). The graph compares names only for equality, so two
specifications that differ in their unknowns' names (a legal renaming,
`Specification.LegalRenaming`, decided by `Specification.isLegalRenaming`)
have the same normal form (`Specification.normalize_relabel`), and so do two
that differ in order too (`Specification.Rewrites`,
`Specification.normalize_rewrites`); two have the same normal form exactly
when both are writings of one specification
(`Specification.normalize_eq_iff`).

A renaming is a function of names: every occurrence of a label is renamed
alike. Two sibling existential conditions, or two child specifications, may
each declare a label of one name (`isWellFormed`), and a renaming that gives
them different names is not one: the normal form keeps the two sharing a
name, so that rule and the one with the two names apart may have different
normal forms (`docs/findings.md`).

The givens keep their names: a given's identity is its position, so a
renaming of the givens is another rule.

The search needs no fuel: refinement runs at most a round per node, and
the search (`canonicalLeaf`, `Label.lean`) skips a branch whose trace the best
leaf so far beats, or whose first leaf's key a searched branch's first leaf
has, which never changes the result (`canonicalLeaf_least`).
`Specification.normalizeWithin` keeps its fuel for `Rule.normalizesWithin`
until jinaga-spec#113 removes it.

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

/-- Decides `LegalRenaming` (`Specification.isLegalRenaming_iff`): both
quantify over the finitely many labels of `s` and its givens. -/
def Specification.isLegalRenaming (s : Specification) (ρ : Name → Name) : Bool :=
  let D := s.labelsIn ++ s.given.map (·.name)
  s.given.all (fun l => ρ l.name == l.name) && D.all fun x => D.all fun y => ρ x != ρ y || x == y

/-- The renaming a list of pairs gives: `x` to the name it is paired with
first, a name it does not pair kept. -/
def renamingOf (r : List (Name × Name)) (x : Name) : Name := ((r.find? (·.1 == x)).map (·.2)).getD x

/-- `t` is `s` written again: its unknowns renamed legally, and the matches of
every level and the conditions of every match in any order. -/
def Specification.Rewrites (s t : Specification) : Prop :=
  ∃ ρ, s.LegalRenaming ρ ∧ (s.relabel ρ).Reorders t

/-! ## Canonical names -/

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

/-! ## The graph the search refines

The search reads a specification as a coloured graph (`Specification.graph`):
its givens and labels, and an edge for each thing the specification says of
them (`edgesMatches`). Each label's declaration is an edge from it to itself,
labelled with its type and the scopes it is declared in, outermost first
(`[0, flag]` an existential condition, `1 :: name` a child specification); a
path condition `x->roles = y->roles'` an edge from `x` to `y` labelled with
both role lists, and its reverse; an existential condition of the match of
`x` an edge from `x` to each unknown it declares, labelled with its flag, and
its reverse. A given is coloured by its position, and an individualized
unknown by its place in the order; the other unknowns alike. Names are
compared only for equality, so a renamed specification has the renamed graph
(`Specification.edges_relabel`), and a reordered one the same edges
(`Specification.edges_reorders`). -/

/-- The edges from an existential condition of the match of `x` with the flag
`e`: to each unknown it declares, and back. -/
def scopeEdges (x : Name) (e : Bool) (ms : List Match) : List (Name × List Nat × Name) :=
  ms.flatMap fun m => [(x, [3, if e then 1 else 0], m.unknown.name), (m.unknown.name, [4, if e then 1 else 0], x)]

mutual
  /-- The edges of the matches, declared in the scopes `ctx`. -/
  def edgesMatches (ctx : List (List Nat)) : List Match → List (Name × List Nat × Name)
    | [] => []
    | .mk u cs :: ms =>
      (u.name, 0 :: listKey id ctx ++ nameKey u.type, u.name) :: edgesConditions ctx u.name cs ++ edgesMatches ctx ms

  /-- The edges of the conditions of the match of `x`. -/
  def edgesConditions (ctx : List (List Nat)) (x : Name) : List Condition → List (Name × List Nat × Name)
    | [] => []
    | .path pc :: cs =>
      (x, 1 :: listKey roleKey pc.rolesLeft ++ listKey roleKey pc.rolesRight, pc.labelRight) ::
        (pc.labelRight, 2 :: listKey roleKey pc.rolesLeft ++ listKey roleKey pc.rolesRight, x) ::
          edgesConditions ctx x cs
    | .existential e ms :: cs =>
      scopeEdges x e ms ++ edgesMatches (ctx ++ [[0, if e then 1 else 0]]) ms ++ edgesConditions ctx x cs
end

mutual
  def edgesProjection (ctx : List (List Nat)) : Projection → List (Name × List Nat × Name)
    | .fact _ => []
    | .composite cs => edgesComponents ctx cs

  /-- The edges of the child specifications, each in its own scope. -/
  def edgesComponents (ctx : List (List Nat)) : List Component → List (Name × List Nat × Name)
    | [] => []
    | .specification n ms p :: cs =>
      edgesMatches (ctx ++ [1 :: nameKey n]) ms ++ edgesProjection (ctx ++ [1 :: nameKey n]) p ++ edgesComponents ctx cs
    | _ :: cs => edgesComponents ctx cs
end

/-- The edges of the specification: of its matches, and of its child
specifications. -/
def Specification.edges (s : Specification) : List (Name × List Nat × Name) :=
  edgesMatches [] s.matchList ++ edgesProjection [] s.projection

/-- The specification as a coloured graph, the unknowns `p` individualized in
order: the `i`th coloured `[0, i]`, the `i`th given `[1, i]`, every other
label `[2]`. -/
def Specification.graph (s : Specification) (p : List Name) : CGraph where
  nodes := (s.given.map (·.name) ++ s.labelsIn).eraseDups
  colour x := match indexIn x p with
    | some i => [0, i]
    | none => match indexIn x (s.given.map (·.name)) with
      | some i => [1, i]
      | none => [2]
  edges := s.edges

/-! ## The search -/

/-- The unknowns the search individualizes next, after `p`, of those `r` left:
the target cell of the graph refined (`targetCell`, `Label.lean`). -/
def Specification.cell (s : Specification) (p r : List Name) : List Name := targetCell (s.graph p).colours r

/-- The invariant of the node `p` (`CGraph.invariant`): the refined graph's
signatures, sorted. -/
def Specification.inv (s : Specification) (p : List Name) : List Nat := (s.graph p).invariant

/-- The key of a leaf, after its trace: the specification under its
numbering, sorted. -/
def Specification.leafKey (s : Specification) (o : List Name) : List Nat := specKey (s.named o)

/-- `s` under the numbering of its unknowns the search finds canonical
(`canonicalLeaf`, `Label.lean`): of the leaves it finds, the one of least
key, its trace first (`fullKey`). The search always finds one
(`canonicalLeaf_found`), so the second case is never taken. -/
def Specification.leastNamed (s : Specification) : Specification :=
  match canonicalLeaf s.cell s.inv s.leafKey s.unknowns with
  | some (o, _) => s.named o
  | none => s.sorted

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

/-- The normal form of `s` and `fuel`, untouched. Canonical labelling needs no
fuel (jinaga-spec#114); this stays, trivially satisfied, until
`Rule.normalizesWithin` and its refusal go (jinaga-spec#113). -/
def Specification.normalizeWithin (fuel : Nat) (s : Specification) : Option (Specification × Nat) :=
  some (s.normalize, fuel)

end JinagaSpec
