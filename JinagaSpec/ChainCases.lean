import JinagaSpec.Build
import JinagaSpec.Chain

/-!
# Named cases for the chain rule (jinaga-spec#165, T1)

Each is a specification, its givens' conditions included, and the refusals
`ConditionedSpecification.chainErrors` gives it: none for a chain, else each
located at the clause it breaks. `lake exe vectors` writes one vector per case
(`vectors/chain/`), and checks that each mutant of the rule (`chainMutants`,
`Vectors.lean`) decides some case otherwise.
-/
namespace JinagaSpec

open Build

structure ChainCase where
  name : String
  description : String
  source : String
  spec : ConditionedSpecification
  errors : List ChainError
  /-- The feeds cut as written have other keys (`readKey`) than the feeds in
  canonical order. -/
  differs : Bool := false

private def r (n t : Name) : Role := role n t
private def plain (s : Specification) : ConditionedSpecification := .ofSpecification s

/-- A group's open items and their notes: `g ← a ← b [!d]`, with a child `c`
on `b`. -/
def chainWalk : Specification :=
  spec [("g", "Group")]
    [unknown "a" "Item" [path [r "group" "Group"] "g"],
     unknown "b" "Entry" [path [r "item" "Item"] "a",
       notExists [unknown "d" "Close" [path [r "entry" "Entry"] "b"]]]]
    (.composite [.fact "b" "b", .specification "notes" [unknown "c" "Note" [path [r "entry" "Entry"] "b"]] (fact "c")])

/-- The child joins `a`, not the last match `b` (variant A): the feed
`{a, b, c}` forks at `a`, so it is not a chain, and is still joined. -/
def chainChildJoinsEarlier : Specification :=
  { chainWalk with projection := .composite [.fact "b" "b",
      .specification "tags" [unknown "c" "Tag" [path [r "item" "Item"] "a"]] (fact "c")] }

/-- A positive condition whose level is a chain with a negative condition of
its own: `a [E {x ← a, y ← x [!z]}]`. -/
def chainNested : Specification :=
  spec [("g", "Group")]
    [unknown "a" "Item" [path [r "group" "Group"] "g",
      exists' [unknown "x" "Review" [path [r "item" "Item"] "a"],
        unknown "y" "Approval" [path [r "review" "Review"] "x",
          notExists [unknown "z" "Revoke" [path [r "approval" "Approval"] "y"]]]]]]
    (fact "a")

/-- With no match, a child's first match joins a given; its own child joins
the child's unknown. -/
def chainChildrenOfGiven : Specification :=
  spec [("g", "Group")] []
    (.composite [.specification "items" [unknown "a" "Item" [path [r "group" "Group"] "g"]]
      (.composite [.fact "a" "a", .specification "entries"
        [unknown "b" "Entry" [path [r "item" "Item"] "a"]] (fact "b")])])

def chainCases : List ChainCase := [
  { name := "walk", description := "Each match joins the one before it; one negative condition, and a child on the last match.",
    source := "jinaga-spec#165", spec := plain chainWalk, errors := [] },
  { name := "child-joins-earlier",
    description := "A child joins an earlier unknown of the enclosing level, not its last (variant A).",
    source := "jinaga.net MultiProjectionTest.cs:134", spec := plain chainChildJoinsEarlier, errors := [] },
  { name := "nested-existential", description := "A positive condition whose level is a chain with a negative condition.",
    source := "jinaga-spec#165", spec := plain chainNested, errors := [] },
  { name := "children-of-given", description := "No match: a child joins the given, and its child joins the child.",
    source := "jinaga-spec#165", spec := plain chainChildrenOfGiven, errors := [] },
  { name := "child-joins-given",
    description := "Clause 1: a child's first match joins the given although the specification has matches.",
    source := "jinaga-spec#165",
    spec := plain { chainWalk with projection := .composite [
      .specification "others" [unknown "c" "Item" [path [r "group" "Group"] "g"]] (fact "c")] },
    errors := [⟨.joinsBefore, "c", ["g"]⟩] },
  { name := "names-earlier", description := "Clause 1: a match joins an earlier match, not the one before it.",
    source := "jinaga-spec#165",
    spec := plain { chainWalk with
      matchList := chainWalk.matchList ++ [unknown "c" "Tag" [path [r "item" "Item"] "a"]], projection := fact "c" },
    errors := [⟨.joinsBefore, "c", ["a"]⟩] },
  { name := "two-paths", description := "Clause 1: a match with two path conditions.",
    source := "jinaga-spec#165",
    spec := plain (spec [("g", "Group")]
      [unknown "a" "Item" [path [r "group" "Group"] "g"],
       unknown "b" "Entry" [path [r "item" "Item"] "a", path [r "group" "Group"] "g"]] (fact "b")),
    errors := [⟨.joinsBefore, "b", ["a", "g"]⟩] },
  { name := "path-not-first", description := "Clause 1: a match's path condition is written after its existential condition.",
    source := "jinaga-spec#165",
    spec := plain (spec [("g", "Group")]
      [unknown "a" "Item" [notExists [unknown "d" "Close" [path [r "item" "Item"] "a"]], path [r "group" "Group"] "g"]]
      (fact "a")),
    errors := [⟨.joinsBefore, "a", ["g"]⟩] },
  { name := "names-second-outside",
    description := "Clause 2: an existential condition's second match names an earlier match, not the one it is written on.",
    source := "jinaga-spec#165",
    spec := plain (spec [("g", "Group")]
      [unknown "a" "Item" [path [r "group" "Group"] "g"],
       unknown "b" "Entry" [path [r "item" "Item"] "a",
         notExists [unknown "d" "Close" [path [r "entry" "Entry"] "b"], unknown "e" "Lock" [path [r "item" "Item"] "a"]]]]
      (fact "b")),
    errors := [⟨.namesOnlyHost, "b", ["a"]⟩, ⟨.joinsBefore, "e", ["a"]⟩] },
  { name := "empty-existential",
    description := "Clause 2: an existential condition with no match, on the second match: in canonical order it is hosted at the first, and the feeds differ.",
    source := "jinaga-spec#165",
    spec := plain (spec [("g", "Group")]
      [unknown "a" "Item" [path [r "group" "Group"] "g"],
       unknown "b" "Entry" [path [r "item" "Item"] "a", notExists []]] (fact "b")),
    errors := [⟨.namesOnlyHost, "b", []⟩], differs := true },
  { name := "reused-label",
    description := "A chain whose sibling negative conditions both declare `d`: not apart, and its feeds cut as written differ from the canonical ones; renamed apart, it is a chain apart.",
    source := "jinaga-spec#165, review",
    spec := plain (spec [("g", "Group")]
      [unknown "a" "Item" [path [r "group" "Group"] "g",
        notExists [unknown "d" "Close" [path [r "item" "Item"] "a"]]],
       unknown "b" "Entry" [path [r "item" "Item"] "a",
        notExists [unknown "d" "Close" [path [r "entry" "Entry"] "b"]]]] (fact "b")),
    errors := [], differs := true },
  { name := "two-negatives", description := "Clause 3: two negative conditions on one match.",
    source := "jinaga-spec#165",
    spec := plain (spec [("g", "Group")]
      [unknown "a" "Item" [path [r "group" "Group"] "g",
        notExists [unknown "d" "Close" [path [r "item" "Item"] "a"]],
        notExists [unknown "x" "Lock" [path [r "item" "Item"] "a"]]]] (fact "a")),
    errors := [⟨.oneExistential, "a", []⟩] },
  { name := "negative-and-positive",
    description := "Clause 3: a positive and a negative condition on one match (the issue's text counts only negatives).",
    source := "jinaga-spec#165",
    spec := plain (spec [("g", "Group")]
      [unknown "a" "Item" [path [r "group" "Group"] "g",
        exists' [unknown "x" "Review" [path [r "item" "Item"] "a"]],
        notExists [unknown "d" "Close" [path [r "item" "Item"] "a"]]]] (fact "a")),
    errors := [⟨.oneExistential, "a", []⟩] },
  { name := "given-condition",
    description := "A condition on the given: reduced onto a gate `given`, whose condition still names `g`. The reduction names the gate in the matches (jinaga-spec#165, T18), so the first match joins the gate, not `g`; the condition naming `g` is still refused.",
    source := "jinaga-spec#165",
    spec := { given := [({ name := "g", type := "Group" }, [(false, [unknown "d" "Close" [path [r "group" "Group"] "g"]])])],
              matchList := [unknown "a" "Item" [path [r "group" "Group"] "g"]], projection := fact "a" },
    errors := [⟨.namesOnlyHost, "given", ["g"]⟩, ⟨.joinsBefore, "d", ["g"]⟩] },
  { name := "given-condition-alone",
    description := "A condition on the given and no match: refused all the same, since the moved condition names `g`, not the gate.",
    source := "jinaga-spec#165",
    spec := { given := [({ name := "g", type := "Group" }, [(false, [unknown "d" "Close" [path [r "group" "Group"] "g"]])])],
              matchList := [], projection := fact "g" },
    errors := [⟨.namesOnlyHost, "given", ["g"]⟩, ⟨.joinsBefore, "d", ["g"]⟩] }]

-- Every case's refusals are the ones it states.
#guard chainCases.all fun c => c.spec.chainErrors == c.errors

end JinagaSpec
