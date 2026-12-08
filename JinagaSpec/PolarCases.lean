import JinagaSpec.ChainCases

/-!
# Named cases for the polar chain rule (jinaga-spec#165, T2)

Each is a specification and the refusals `ConditionedSpecification.polarChainErrors`
gives it: none for a polar chain, else each located at the clause it breaks.
`lake exe vectors` writes one vector per case (`vectors/polar-chain/`), and
checks that each mutant of the rule (`polarMutants`, `Vectors.lean`) decides
some case otherwise. The chain cases (`ChainCases.lean`) are checked too:
each chain is a polar chain (`isChain_polar`).
-/
namespace JinagaSpec

open Build

private def r (n t : Name) : Role := role n t
private def plain (s : Specification) : ConditionedSpecification := .ofSpecification s

/-- `g ← a [cs]`, projecting `a`. -/
def onItem (cs : List Condition) : Specification :=
  spec [("g", "Group")] [unknown "a" "Item" (path [r "group" "Group"] "g" :: cs)] (fact "a")

/-- `E {b: Tag ← a}` or `!E {…}`. -/
def onA (e : Bool) (n t : Name) (inner : List Condition := []) : Condition :=
  .existential e [unknown n t (path [r "item" "Item"] "a" :: inner)]

/-- `!E {x: t ← n}`. -/
def notOn (n tn x t : Name) : Condition := notExists [unknown x t [path [r (tn.toLower) tn] n]]

def polarCases : List ChainCase := [
  { name := "negative-then-positive",
    description := "A negative and a positive condition on one match, negative first: the canonical order.",
    source := "jinaga-spec#165", spec := plain (onItem [onA false "d" "Close", onA true "b" "Tag"]), errors := [] },
  { name := "positive-then-negative",
    description := "A positive and a negative condition on one match, positive first: canonical order moves the positive last, and the feeds are the same.",
    source := "jinaga.js test/specification/specificationParserSpec.ts (item [E {tag}, !E {del}])",
    spec := plain (onItem [onA true "b" "Tag", onA false "d" "Close"]), errors := [] },
  { name := "positive-with-negative-beside-negative",
    description := "A positive condition whose match has a negative condition of its own, beside a negative condition on the host: the flattened unit has two negative conditions, on different matches.",
    source := "jinaga.js test/specification/feedBuilderSpec.ts (Account, Mirror, Freeze)",
    spec := plain (onItem [onA true "b" "Tag" [notOn "b" "Tag" "x" "Untag"], onA false "d" "Close"]), errors := [] },
  { name := "polar-inside-negative",
    description := "A negative condition whose match carries a positive and a negative condition: clause 3' at depth.",
    source := "jinaga.js test/specification/feedBuilderSpec.ts",
    spec := plain (onItem [onA false "d" "Close" [
      .existential true [unknown "y" "Reopen" [path [r "close" "Close"] "d", notOn "y" "Reopen" "z" "Cancel"]],
      notOn "d" "Close" "u" "Undo"]]), errors := [] },
  { name := "polar-reused-label",
    description := "A positive and a negative condition on one match that both declare `b`: a polar chain, not apart, and its feeds cut as written differ from the canonical ones; renamed apart, it is a polar chain apart.",
    source := "jinaga-spec#165, review",
    spec := plain (onItem [onA true "b" "Tag", onA false "b" "Close"]), errors := [], differs := true },
  { name := "two-positives-repeated",
    description := "Clause 3': two positive conditions of the same shape on one match: canonical order collapses the repeat, and the feeds differ.",
    source := "jinaga-spec#165", spec := plain (onItem [onA true "b" "Tag", onA true "c" "Tag"]),
    errors := [⟨.onePerPolarity, "a", []⟩], differs := true },
  { name := "two-positives-sorted",
    description := "Clause 3': two positive conditions, each with a negative condition of another type, written in the order canonical order does not sort them in: canonical order sorts them by structure, the written cut keeps the written order, and the feeds differ.",
    source := "jinaga-spec#165, review",
    spec := plain (onItem [onA true "c" "Tag" [notOn "c" "Tag" "y" "Untag"], onA true "b" "Tag" [notOn "b" "Tag" "x" "Del"]]),
    errors := [⟨.onePerPolarity, "a", []⟩], differs := true },
  { name := "two-positives-repeated-inner",
    description := "Clause 3': two positive conditions of the same shape, each with a negative condition: canonical order collapses the repeat, and the feeds differ.",
    source := "jinaga-spec#165",
    spec := plain (onItem [onA true "c" "Tag" [notOn "c" "Tag" "y" "Untag"], onA true "b" "Tag" [notOn "b" "Tag" "x" "Untag"]]),
    errors := [⟨.onePerPolarity, "a", []⟩], differs := true },
  { name := "two-positives-distinct",
    description := "Clause 3': two positive conditions of different shapes and no negatives: refused, although the feeds are the same.",
    source := "jinaga-spec#165", spec := plain (onItem [onA true "c" "Zed", onA true "b" "Tag"]),
    errors := [⟨.onePerPolarity, "a", []⟩] },
  { name := "two-negatives",
    description := "Clause 3': two negative conditions on one match.",
    source := "jinaga-spec#165", spec := plain (onItem [onA false "d" "Close", onA false "x" "Lock"]),
    errors := [⟨.onePerPolarity, "a", []⟩] },
  { name := "two-positives-and-negative",
    description := "Clause 3': two positive conditions beside a negative one.",
    source := "jinaga-spec#165", spec := plain (onItem [onA true "b" "Tag", onA true "c" "Zed", onA false "d" "Close"]),
    errors := [⟨.onePerPolarity, "a", []⟩] },
  { name := "two-negatives-inside-positive",
    description := "Clause 3' at depth: a positive condition whose match has two negative conditions, written in the order canonical order does not sort them in: the feeds differ.",
    source := "jinaga-spec#165",
    spec := plain (onItem [onA true "b" "Tag" [notOn "b" "Tag" "x" "Untag", notOn "b" "Tag" "y" "Hide"]]),
    errors := [⟨.onePerPolarity, "b", []⟩], differs := true }]

-- Every case's refusals are the ones it states.
#guard polarCases.all fun c => c.spec.polarChainErrors == c.errors

end JinagaSpec
