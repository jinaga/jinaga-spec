import JinagaSpec.CanonKey

/-!
# Established feeds (jinaga-spec#134)

A rule's feeds are the feeds of every connected writing of its share
specification (`Rule.writingFeeds`, jinaga-spec#104). There are exponentially
many writings, and many of their feeds are one feed written differently. The
replicator enumerates them once, when it loads the policy, and keeps one feed
of each class: the **established feeds** (`Rule.established`,
`Content.lean`). A requested feed is then tested against them, never against
the writings.

**One class.** Two writing feeds of a rule are one established feed when they
use the same givens and their forms are equivalent with each given paired
with itself (`Specification.SameFeed`, `Form.EquivUnder`): types, roles,
negative conditions as nested structure, and each given standing for the
rule's given of its name. A rule's given is its own colour, as a requested
feed's given is coloured by its start fact (`Feed.colour`): a writing feed
equivalent to another only when two of the rule's givens swap places is a
different feed, since the rule's user query reads its givens by name
(`swapped-givens`, `docs/findings.md`). The test compares one canonical key
per feed (`Specification.feedKey`): `Form.canon` inside the used givens in
their order, which decides that equivalence (`canonKey_iff`).

**A request** (`Rule.candidates`, `Rule.assignments`). The counts check
(`Specification.countsAgree`) drops every established feed whose counts
differ from the requested feed's: the types of the used givens, and at each
level the types of the facts, the roles of the path conditions, and the
counts of the conditions, compared as a set. It reads no labelling, in time
polynomial in the two feeds, and an equivalence never fails it
(`countsAgree_of_correspondence`). So a requested feed with more facts than
every established feed is refused before any correspondence is computed
(`Rule.candidates_larger`). The feeds left are tested by
`Specification.correspondences`, which keeps every bijection `γ` of the givens
under which the forms are equivalent, and the rule is asked to name the
reader under each one: not only the first, since with givens of one type
the rule may name the reader under only some (`tied-givens-second-correspondence`).

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-- The items but those whose key one before them has, or one of `seen` is:
the first of each key. -/
def firstOfKeys {α β : Type} [BEq β] (key : α → β) (seen : List β) : List α → List α
  | [] => []
  | f :: fs => if seen.contains (key f) then firstOfKeys key seen fs else f :: firstOfKeys key (key f :: seen) fs

/-- A rule's feed as an established feed: the givens its matches use, each
the rule's given of its name, and its canonical key inside them, in that
order. Two canonical feeds have one exactly when they are one established
feed (`Specification.feedKey_eq_iff`). -/
def Specification.feedKey (f : Specification) : List Label × List Nat :=
  (f.usedGiven, (f.form.canon (f.usedGiven.map (·.name))).2)

/-- The established feeds of a list of feeds: the canonical ones, the first of
each established feed (`Specification.feedKey`). A feed that is not
canonical is equivalent to no feed, so it covers nothing. -/
def establish (fs : List Specification) : List Specification :=
  firstOfKeys Specification.feedKey [] (fs.filter (·.canonical))

/-- Two path conditions have the same roles, as written or from the other
end. -/
def rolesRelated (e e' : Edge) : Bool :=
  (e.2.rolesLeft == e'.2.rolesLeft && e.2.rolesRight == e'.2.rolesRight) ||
    (e.2.rolesLeft == e'.2.rolesRight && e.2.rolesRight == e'.2.rolesLeft)

/-- The counts of two forms agree: their facts have the same types, as many of
each; their path conditions the same roles, compared as a set; and each
condition's counts agree with some condition of the other's, both ways.
Conditions are compared as a set, as the canonical key compares them
(`setKey`): two equivalent conditions are one. -/
def Form.countsAgree : Form → Form → Bool
  | .mk _ ns _ es cs, .mk _ ns' _ es' cs' =>
    (ns.map (·.type)).isPerm (ns'.map (·.type)) && sameUnder rolesRelated es es' &&
      cs.attach.all (fun c => cs'.any (Form.countsAgree c.1)) &&
      cs'.all fun c' => cs.attach.any fun c => Form.countsAgree c.1 c'
termination_by F _ => sizeOf F
decreasing_by all_goals (have := List.sizeOf_lt_of_mem c.2; simp; omega)

/-- **The counts check** of a requested feed `f` against an established feed
`e`: the givens their matches use have the same types, as many of each, and
their forms' counts agree (`Form.countsAgree`). Every equivalence passes it
(`countsAgree_of_correspondence`). -/
def Specification.countsAgree (f e : Specification) : Bool :=
  (f.usedGiven.map (·.type)).isPerm (e.usedGiven.map (·.type)) && f.form.countsAgree e.form

/-! ## The request (jinaga-spec#134, phase 2)

A requested feed is written by the requester, who may repeat a condition, a
path condition or a typed fact any number of times: the canonical key reads
each as a set (`setKey`), so the repeats change neither its meaning nor its
key. The request is therefore collapsed first (`Form.collapse`): at each
level, innermost first, each repeat dropped. What is left is no larger than
any feed it corresponds to (`Form.collapse_size`), so a request larger than
an established feed is refused (`Rule.candidates`) before it is labelled,
and labelling it costs no more than labelling that feed
(`Rule.request_cost`). -/

/-- **The collapsed form** inside the labels `O`: its typed facts each once;
its path conditions the first of each edge key (`formEdgeKey`, which reads an
edge from either end), its nodes numbered in order; and its conditions, each
collapsed itself inside its nodes and `O`, the first of each canonical key
there (`Form.canon`). It means what the form means (`Form.collapse_sat`), and
has its key inside any order of `O` (`Form.collapse_key`). -/
def Form.collapse (O : List Name) : Form → Form
  | .mk e ns ts es cs =>
    let N := ns.map (·.name) ++ O
    .mk e ns ts.eraseDups (firstOfKeys (formEdgeKey (formNum O (ns.map (·.name)))) [] es)
      (firstOfKeys (fun c => (c.canon N).2) [] (cs.attach.map fun c => c.1.collapse N))
termination_by F => sizeOf F
decreasing_by (have := List.sizeOf_lt_of_mem c.2; simp; omega)

/-- The size of a form: one for each level, fact, typed fact and path
condition, at every depth. -/
def Form.size : Form → Nat
  | .mk _ ns ts es cs => 1 + ns.length + ts.length + es.length + (cs.attach.map fun c => c.1.size).sum
termination_by F => sizeOf F
decreasing_by (have := List.sizeOf_lt_of_mem c.2; simp; omega)

/-- **The request** of a requested feed: its form, collapsed inside its used
givens. -/
def Specification.request (f : Specification) : Form := f.form.collapse (f.usedGiven.map (·.name))

/-- A form's colour-refinement **histogram** inside the labels `O`: the
invariant of its graph (`formGraph`, `CGraph.invariant`), each outer label
coloured by its place in `O`, no node by a colour of its own. Stable
refinement, no individualization: polynomial in the form, and the same for
equivalent forms (`Form.histogram_of_key`). -/
def Form.histogram (O : List Name) (F : Form) : List Nat := (formGraph O noColour F).invariant

/-- **The histogram check** of a requested feed `f` against an established
feed `e`: under some bijection `γ` of their used givens, the request's
histogram inside `γ`'s first names is the feed's inside its second. Every
correspondence passes it (`histogramsAgree_of_correspondence`). -/
def Specification.histogramsAgree (f e : Specification) : Bool :=
  (bijections f.usedGiven e.usedGiven).any fun γ => f.request.histogram (γ.map (·.1)) == e.form.histogram (γ.map (·.2))

/-- The correspondences of the requested feed `f` to the established feed
`e`, as `Specification.correspondences` but labelling the request
(`Specification.request`), not the form as written: the same ones
(`requestCorrespondences_eq`). -/
def Specification.requestCorrespondences (f e : Specification) : List (List (Name × Name)) :=
  if f.canonical && e.canonical then
    (bijections f.usedGiven e.usedGiven).filter fun γ =>
      (f.request.canon (γ.map (·.1))).2 == (e.form.canon (γ.map (·.2))).2
  else []

end JinagaSpec
