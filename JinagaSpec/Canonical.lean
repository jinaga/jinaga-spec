import JinagaSpec.Reorder
import JinagaSpec.DistinctLabels
import JinagaSpec.NormalForm

/-!
# Canonical forms (jinaga/jinaga-spec#88)

Two specifications are *equivalent* when they have the same canonical form:
the same facts, related by the same path conditions, with the same givens and
the same facts in the tuple, whatever their labels are called, in whatever
order their matches and conditions are written, and whether an alias is
written as a separate label or merged by hand. The distribution rules compare
a reader's feed with a rule's feed, and a reader's specification with a
rule's, by this relation. It replaces the skeleton comparison of
jinaga/jinaga-spec#82, which numbered facts in walk order
(jinaga/jinaga.js#362), dropped an identity (jinaga/jinaga.js#478), tried
every assignment of givens of a type (jinaga/jinaga.js#477), ignored the
tuple, and flattened conditions into matches.

## The form of a level

A *level* is a list of matches: the specification's own, or those of one
existential condition, inside the labels of the levels around it (`outer`).

1. **Merge equal facts.** A path condition with no roles, `x = y`, written on
   one of the level's unknowns, says that `x` and `y` are one fact. The
   level's unknowns that such equalities join, together with the outer labels
   they join, are a class (`closure`). If all of a class's labels have one
   type, and it holds at most one outer label, the class is one fact
   (`mergeTarget`): the outer label if it has one, and otherwise one of its
   unknowns. A class that joins two outer labels is not merged: merging
   inside a condition would make the condition state that the outer facts are
   equal, and so `!E { b [b->doc = d] x [x = d, x = e] }` would become
   `!E { b [b->doc = d] }`. Its equalities stay as path conditions. A
   specification's givens are its outer labels, so two givens are never one
   fact, and each keeps its own place in the correspondence (below).
2. **Record what is left** (`Form`): the level's facts (`nodes`, one per
   class merged into an unknown, each with its type); the outer facts an
   unknown was merged into, which must then be facts of the unknown's type
   (`typed`); every path condition, between the facts its labels stand for,
   less the equalities merging made trivial (`edges`); and the level's
   existential conditions, each the form of its own level (`conds`), with the
   flag that says whether it must have a solution.

The facts a specification's tuple holds are its top level's `nodes` and
`typed`: each is the fact of some unknown, and every unknown stands for one of
them. So two equivalent specifications have the same unknowns in the tuple.

Projections play no part: a form reads only the givens and the matches. A
child specification is compared as a descendant (`Specification.descendants`),
a specification whose matches go on from its parent's.

## Equivalence

`Form.equiv π F F'` says that `F` and `F'` are one form under the
correspondence `π` of their labels: related nodes, related typed facts and
related edges (an edge may be written from either end), and for each
condition of either, a condition of the other with the same flag that is
equivalent under `π` extended by some bijection of the conditions' own nodes
(`bijections`). Two specifications correspond under a bijection `γ` of the
givens their matches use (`Specification.correspondences`), when some
bijection of their top-level nodes, added to `γ`, makes their forms
equivalent.

The correspondences do not try every bijection of the top-level nodes: they
pair the nodes by their places in the two forms' canonical orders
(`Form.canon`, the procedure of `Label.lean`), and keep a bijection of the
givens when `Form.equiv` confirms the pairing, so every correspondence found
is one (`correspondences_sound`); that none is missed is checked
(`check-feeds claims`), not proved. Nested conditions are still related by
trying each bijection. An implementation may decide the relation any other
way, provided it relates exactly the same pairs and yields the same
correspondences of givens. A correspondence fixes which given
of one specification is which given of the other: a rule's given takes the
fact of the reader's given it corresponds to, and a symmetric form is meant
to relate each given assignment its symmetries allow, and no other; that the
correspondences are exactly those is checked (`check-feeds claims`), not
proved.

A form is taken only of a level that binds each label once, none of them
already in scope, and names only labels in scope (`Specification.canonical`).
A specification renamed by `withDistinctLabels` from a well-formed one is such
a level; one that is not is equivalent to nothing.

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-- The canonical form of a level. -/
inductive Form where
  | mk (exists_ : Bool) (nodes : List Label) (typed : List Label) (edges : List Edge) (conds : List Form)

def Form.flag : Form → Bool
  | .mk e .. => e

def Form.nodes : Form → List Label
  | .mk _ ns .. => ns

def Form.typed : Form → List Label
  | .mk _ _ ts .. => ts

def Form.edges : Form → List Edge
  | .mk _ _ _ es _ => es

def Form.conds : Form → List Form
  | .mk _ _ _ _ cs => cs

/-! ## Merging -/

/-- The equalities the level's matches state: `x = y`, a path condition on the
unknown `x` with no roles. -/
def equalities (ms : List Match) : List (Name × Name) :=
  ms.flatMap fun m => m.conditions.filterMap fun
    | .path pc => if pc.rolesLeft.isEmpty && pc.rolesRight.isEmpty then some (m.unknown.name, pc.labelRight) else none
    | .existential .. => none

/-- One step of the closure: the labels and every label an equality joins to
one of them. -/
def linked (eqs : List (Name × Name)) (xs : List Name) : List Name :=
  xs ++ eqs.filterMap fun (a, b) => if xs.contains a then some b else if xs.contains b then some a else none

/-- The labels the equalities join to `x`: one step for each equality, and one
more, which reaches every one of them. -/
def closure (eqs : List (Name × Name)) (x : Name) : List Name :=
  (List.range (eqs.length + 1)).foldl (fun xs _ => linked eqs xs) [x]

/-- The label the level merges its unknown `x` into: the one outer label of
its class, or else its first unknown, if the class has one type and at most
one outer label; otherwise `x` itself. -/
def mergeTarget (outer locals : List Label) (eqs : List (Name × Name)) (x : Name) : Name :=
  let c := closure eqs x
  let os := outer.filter (c.contains ·.name)
  let ls := locals.filter (c.contains ·.name)
  match ls.head? with
  | none => x
  | some l => if (os ++ ls).all (·.type == l.type) && os.length ≤ 1 then (os.head?.map (·.name)).getD l.name else x

/-- A path condition with no roles between a fact and itself. -/
def Edge.trivial (e : Edge) : Bool := e.2.rolesLeft.isEmpty && e.2.rolesRight.isEmpty && e.1 == e.2.labelRight

/-- `z` is one of the level's unknowns. -/
def isLocalIn (ms : List Match) (z : Name) : Bool := ms.any (·.unknown.name == z)

/-- The label the level merges each of its unknowns into. -/
def levelTarget (outer : List Label) (ms : List Match) : Name → Name :=
  mergeTarget outer (ms.map (·.unknown)) (equalities ms)

/-- The fact a label stands for, inside the level: an unknown, the label it is
merged into, as the fact an outer label stands for (`rep`) if it is outer. -/
def levelRep (rep : Name → Name) (outer : List Label) (ms : List Match) (z : Name) : Name :=
  if isLocalIn ms z then
    (if isLocalIn ms (levelTarget outer ms z) then levelTarget outer ms z else rep (levelTarget outer ms z))
  else rep z

/-- Each unknown as the fact it stands for, with its type: those merged into
an unknown (`nodes := true`), or into an outer label (`nodes := false`). -/
def levelFacts (rep : Name → Name) (outer : List Label) (ms : List Match) (nodes : Bool) : List Label :=
  (ms.filterMap fun m =>
    if isLocalIn ms (levelTarget outer ms m.unknown.name) == nodes then
      some { m.unknown with name := levelRep rep outer ms m.unknown.name }
    else none).eraseDups

/-- The level's path conditions, between the facts their labels stand for,
less those merging made trivial. -/
def levelEdges (rep : Name → Name) (outer : List Label) (ms : List Match) : List Edge :=
  ((ms.flatMap fun m => m.conditions.filterMap fun
      | .path pc => some (levelRep rep outer ms m.unknown.name, { pc with labelRight := levelRep rep outer ms pc.labelRight })
      | .existential .. => none).filter (!·.trivial)).eraseDups

mutual
  /-- The form of the level `ms`, with the flag `e`, inside the labels `outer`.
  `rep` says which fact each outer label stands for. -/
  def levelForm (e : Bool) (rep : Name → Name) (outer : List Label) (ms : List Match) : Form :=
    .mk e (levelFacts rep outer ms true) (levelFacts rep outer ms false) (levelEdges rep outer ms)
      (condForms (levelRep rep outer ms) (outer ++ ms.map (·.unknown)) ms)
  termination_by (sizeOf ms, 1)

  /-- The forms of the existential conditions of the matches. -/
  def condForms (rep : Name → Name) (outer : List Label) : List Match → List Form
    | [] => []
    | .mk _ cs :: rest => condFormsOf rep outer cs ++ condForms rep outer rest
  termination_by ms => (sizeOf ms, 0)

  def condFormsOf (rep : Name → Name) (outer : List Label) : List Condition → List Form
    | [] => []
    | .path _ :: cs => condFormsOf rep outer cs
    | .existential e ms :: cs => levelForm e rep outer ms :: condFormsOf rep outer cs
  termination_by cs => (sizeOf cs, 0)
end

/-! ## Equivalence -/

/-- Every bijection of the labels `xs` onto the labels `ys` that keeps types,
as pairs of names: each label of `xs`, in order, with a label of `ys` of its
type not yet taken. -/
def bijections : List Label → List Label → List (List (Name × Name))
  | [], [] => [[]]
  | [], _ :: _ => []
  | x :: xs, ys => (ys.filter (·.type == x.type)).eraseDups.flatMap fun y =>
    (bijections xs (ys.erase y)).map ((x.name, y.name) :: ·)

/-- `λ` pairs labels new to `π`, each once on each side. -/
def fresh (lam π : List (Name × Name)) : Bool :=
  (lam.map (·.1)).Nodup && (lam.map (·.2)).Nodup &&
    lam.all fun (a, b) => π.all fun (c, d) => a != c && b != d

def related (π : List (Name × Name)) (a b : Name) : Bool := π.contains (a, b)

def labelRelated (π : List (Name × Name)) (l l' : Label) : Bool := related π l.name l'.name && l.type == l'.type

/-- The same path condition under `π`, as written or from its other end. -/
def edgeRelated (π : List (Name × Name)) (e e' : Edge) : Bool :=
  (related π e.1 e'.1 && related π e.2.labelRight e'.2.labelRight &&
      e.2.rolesLeft == e'.2.rolesLeft && e.2.rolesRight == e'.2.rolesRight) ||
    (related π e.1 e'.2.labelRight && related π e.2.labelRight e'.1 &&
      e.2.rolesLeft == e'.2.rolesRight && e.2.rolesRight == e'.2.rolesLeft)

/-- Each item of `xs` is related to some item of `ys`, and each item of `ys`
to some item of `xs`. -/
def sameUnder {α β : Type} (r : α → β → Bool) (xs : List α) (ys : List β) : Bool :=
  xs.all (fun x => ys.any (r x)) && ys.all fun y => xs.any (r · y)

/-- `F` and `F'` are one form under the correspondence `π`, which relates
their nodes and every label around them. -/
def Form.equiv (π : List (Name × Name)) : Form → Form → Bool
  | .mk e ns ts es cs, .mk e' ns' ts' es' cs' =>
    e == e' && sameUnder (labelRelated π) ns ns' && sameUnder (labelRelated π) ts ts' &&
      sameUnder (edgeRelated π) es es' &&
      cs.attach.all (fun c => cs'.any fun c' =>
        (bijections c.1.nodes c'.nodes).any fun lam => fresh lam π && Form.equiv (lam ++ π) c.1 c') &&
      cs'.all fun c' => cs.attach.any fun c =>
        (bijections c.1.nodes c'.nodes).any fun lam => fresh lam π && Form.equiv (lam ++ π) c.1 c'
termination_by F _ => sizeOf F
decreasing_by all_goals (have := List.sizeOf_lt_of_mem c.2; simp; omega)

/-! ## Specifications -/

/-- Every label the matches declare, at any depth, is declared once and none
is in `scope`, and every label they name is in scope: the levels a form is
taken of. -/
def bindsOnceDeep (scope : List Name) (ms : List Match) : Bool :=
  (declaredMatches ms).Nodup && (declaredMatches ms).all (!scope.contains ·) && isScopedMatches scope ms

/-- The givens of the specification that its matches use. -/
def Specification.usedGiven (s : Specification) : List Label := usedGivens s.given s.matchList

/-- The specification can be put in canonical form: the givens its matches
use have distinct names, and its matches bind each label once, none of them
one of those givens, and name only labels in scope. -/
def Specification.canonical (s : Specification) : Bool :=
  (s.usedGiven.map (·.name)).Nodup && bindsOnceDeep (s.usedGiven.map (·.name)) s.matchList

/-- The specification's canonical form: its matches, inside the givens they
use. -/
def Specification.form (s : Specification) : Form := levelForm true id s.usedGiven s.matchList

/-! ## Canonical labelling of a form

The procedure of `Label.lean`, run on a form: it orders the form's nodes
canonically (`Form.canon`), and a correspondence of two forms pairs the nodes
the two orders put in the same place. -/

/-- How a level's key writes the label `x`, its nodes ordered `o` inside the
labels `outer`: the `i`th node `[1, i]`, the `i`th outer label `[0, i]`, any
other label by its name. -/
def formNum (outer o : List Name) (x : Name) : List Nat :=
  match indexIn x o with
  | some i => [1, i]
  | none => match indexIn x outer with
    | some i => [0, i]
    | none => 2 :: nameKey x

/-- An edge's key, from whichever end gives the lesser key: a path condition
may be written from either end. -/
def formEdgeKey (num : Name → List Nat) (e : Edge) : List Nat :=
  let k₁ := listKey id [num e.1, listKey roleKey e.2.rolesLeft, listKey roleKey e.2.rolesRight, num e.2.labelRight]
  let k₂ := listKey id [num e.2.labelRight, listKey roleKey e.2.rolesRight, listKey roleKey e.2.rolesLeft, num e.1]
  if k₁ ≤ k₂ then k₁ else k₂

/-- The keys, sorted, each once: the same for every order and repetition. -/
def setKey (ks : List (List Nat)) : List Nat := listKey id (sortKeys ks).eraseDups

/-- The type of the node `x`. -/
def nodeType (ns : List Label) (x : Name) : Name := ((ns.find? (·.name == x)).map (·.type)).getD ""

/-- The key of a level under the order `o` of its nodes: its flag, its nodes'
types in that order, and its typed facts, edges and conditions' keys, each a
set. -/
def levelKey (outer o : List Name) (e : Bool) (ns ts : List Label) (es : List Edge) (conds : List (List Nat)) :
    List Nat :=
  (if e then 1 else 0) :: listKey (fun x => nameKey (nodeType ns x)) o ++
    setKey (ts.map fun l => formNum outer o l.name ++ nameKey l.type) ++ setKey (es.map (formEdgeKey (formNum outer o))) ++
    setKey conds

/-- The graph refinement reads of a form inside the labels `outer`, the nodes
`p` individualized: the outer labels coloured by their place, the other nodes
by their type; an edge for each path condition from each end, labelled with
the roles at that end and then at the other; and an edge from each outer label
a node is merged into to itself, labelled with its type. -/
def formGraph (outer : List Name) (F : Form) (p : List Name) : CGraph where
  nodes := (outer ++ F.nodes.map (·.name)).eraseDups
  colour x := match indexIn x p with
    | some i => [0, i]
    | none => match indexIn x outer with
      | some i => [1, i]
      | none => 2 :: nameKey (nodeType F.nodes x)
  edges := F.typed.map (fun l => (l.name, 1 :: nameKey l.type, l.name)) ++
    F.edges.flatMap fun e =>
      [(e.1, 0 :: listKey roleKey e.2.rolesLeft ++ listKey roleKey e.2.rolesRight, e.2.labelRight),
        (e.2.labelRight, 0 :: listKey roleKey e.2.rolesRight ++ listKey roleKey e.2.rolesLeft, e.1)]

/-- **The canonical order** of a form's nodes inside the labels `outer`, and
its key: the canonical leaf of `canonicalLeaf` (`Label.lean`), each leaf's key
its level's (`levelKey`), each condition's key its own canonical key inside
the outer labels and the nodes in the leaf's order. -/
def Form.canon (outer : List Name) : Form → List Name × List Nat
  | .mk e ns ts es cs =>
    let key (o : List Name) : List Nat :=
      levelKey outer o e ns ts es (cs.attach.map fun c => (Form.canon (outer ++ o) c.1).2)
    match canonicalLeaf (fun p r => targetCell (formGraph outer (.mk e ns ts es cs) p).colours r)
        (fun p => (formGraph outer (.mk e ns ts es cs) p).invariant) key (ns.map (·.name)) with
    | some l => l
    | none => (ns.map (·.name), key (ns.map (·.name)))
termination_by F => sizeOf F
decreasing_by (have := List.sizeOf_lt_of_mem c.2; simp; omega)

/-- Each correspondence of `s`'s used givens to `t`'s under which the two are
equivalent: a bijection `γ` of the givens that keeps types, under which the
two forms, their nodes paired by their places in the canonical orders
(`Form.canon`), are equivalent. Empty unless both can be put in canonical
form. The pairing is the only one tried. That two equivalent forms have the
same canonical key, and that the canonical orders then pair the nodes as
some equivalence does, is checked (`check-feeds claims`), not proved. -/
def Specification.correspondences (s t : Specification) : List (List (Name × Name)) :=
  let F := s.form
  let F' := t.form
  if s.canonical && t.canonical then
    (bijections s.usedGiven t.usedGiven).filter fun γ =>
      let lam := F.nodes.map fun l =>
        (l.name, alignWith (F'.canon (γ.map (·.2))).1 (F.canon (γ.map (·.1))).1 l.name)
      (lam.map (·.2)).isPerm (F'.nodes.map (·.name)) && fresh lam γ && F.equiv (lam ++ γ) F'
  else []

/-- The facts a correspondence `γ` gives the givens of the second
specification: each takes the fact `env` binds to the given of the first it
corresponds to. -/
def assignment (γ : List (Name × Name)) (env : Env) : Env :=
  fun b => match γ.find? (·.2 == b) with
    | some p => env p.1
    | none => none

/-- The specifications are equivalent. -/
def Specification.equivalent (s t : Specification) : Bool := !(s.correspondences t).isEmpty

/-- The label is an input of the specification: a given, or an unknown its
own matches equate with one (`x = d`, directly or through other unknowns),
in either order of its conditions. Its fact is the given's. -/
def Specification.isInput (s : Specification) (l : Name) : Bool :=
  (closure (equalities s.matchList) l).any fun x => s.given.any (·.name == x)

end JinagaSpec
