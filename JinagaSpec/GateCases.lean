import JinagaSpec.Build
import JinagaSpec.Gate

/-!
# Named cases for the third tier (jinaga-spec#165, T3)

Each is a specification with conditions on its givens, and the refusals
`ConditionedSpecification.gateChainErrors` gives it: none when, through its
gate, it is a chain, else each located at the clause it breaks. `lake exe
vectors` writes one vector per case (`vectors/gate/`), and checks that each
mutant of the tier (`gateMutants`, `Vectors.lean`) decides some case
otherwise, or accepts one on which its feeds are a product or differ from the
canonical ones.
-/
namespace JinagaSpec

open Build

structure GateCase where
  name : String
  description : String
  source : String
  spec : ConditionedSpecification
  errors : List ChainError
  /-- Through the gate, the feeds cut as written have other keys than the
  feeds in canonical order. -/
  differs : Bool := false
  /-- A graph on which, at every prefix, the gated specification's results,
  child specifications' included, are checked against the reduction's (the
  given bound to fact 0). -/
  graph : List Fact := []

private def r (n t : Name) : Role := role n t
private def g : Label := { name := "g", type := "Group" }
private def h : Label := { name := "h", type := "Channel" }
private def closed (l : Name) : List Match := [unknown "d" "Close" [path [r "group" "Group"] l]]
private def item : Match := unknown "a" "Item" [path [r "group" "Group"] "g"]
/-- A group, an item of it, and its closing. -/
private def groupGraph : List Fact := [⟨0, "Group", []⟩, ⟨1, "Item", [("group", 0)]⟩, ⟨2, "Close", [("group", 0)]⟩]

def gateCases : List GateCase := [
  { name := "given-condition",
    description := "A negative condition on the given, and a match that joins it: through the gate, a chain `given ← a`.",
    source := "jinaga-spec#165",
    spec := { given := [(g, [(false, closed "g")])], matchList := [item], projection := fact "a" },
    errors := []
    graph := groupGraph },
  { name := "given-condition-alone",
    description := "A condition on the given, no match, the given projected: the projection names the gate.",
    source := "jinaga.js storageConformanceInterleavingSpec.ts",
    spec := { given := [(g, [(false, closed "g")])], matchList := [], projection := fact "g" },
    errors := []
    graph := groupGraph },
  { name := "given-condition-positive",
    description := "A positive condition on the given.",
    source := "jinaga.js storageConformanceInterleavingSpec.ts",
    spec := { given := [(g, [(true, closed "g")])], matchList := [item], projection := fact "a" },
    errors := []
    graph := groupGraph },
  { name := "given-condition-nested",
    description := "A positive condition on the given whose level has a negative condition of its own: a closure not reopened.",
    source := "jinaga.js storageConformanceInterleavingSpec.ts",
    spec := { given := [(g, [(true, [unknown "d" "Close" [path [r "group" "Group"] "g",
                notExists [unknown "o" "Reopen" [path [r "close" "Close"] "d"]]]])])],
              matchList := [item], projection := fact "a" },
    errors := []
    graph := groupGraph ++ [⟨3, "Reopen", [("close", 2)]⟩] },
  { name := "given-condition-child",
    description := "A condition on the given, no match, and a child specification that joins the given: through the gate, the child joins the gate.",
    source := "jinaga-spec#165",
    spec := { given := [(g, [(false, closed "g")])], matchList := [],
              projection := .composite [.specification "items" [item] (fact "a")] },
    errors := []
    graph := groupGraph },
  { name := "given-condition-shares-a-name",
    description := "The condition and the match both declare `a`: through the gate, not apart; renamed apart, a chain apart.",
    source := "jinaga-spec#165",
    spec := { given := [(g, [(false, [unknown "a" "Close" [path [r "group" "Group"] "g"]])])], matchList := [item],
              projection := fact "a" },
    errors := []
    differs := true },
  { name := "given-condition-other-given",
    description := "A condition on one given, and a match that joins the other: the gate and the match are joined only through givens, so a feed is a product.",
    source := "jinaga-spec inverse/given-condition-gained",
    spec := { given := [(g, [(true, closed "g")]), (h, [])],
              matchList := [unknown "t" "Task" [path [r "channel" "Channel"] "h"]], projection := fact "t" },
    errors := [⟨.joinsBefore, "t", ["h"]⟩] },
  { name := "given-condition-two",
    description := "Two conditions on the given: both land on the gate (a later stage).",
    source := "jinaga.js storageConformanceInterleavingSpec.ts",
    spec := { given := [(g, [(true, closed "g"), (false, [unknown "p" "Lead" [path [r "group" "Group"] "g"]])])],
              matchList := [item], projection := fact "a" },
    errors := [⟨.oneExistential, "given", []⟩] },
  { name := "given-conditions-on-two-givens",
    description := "A condition on each of two givens: both land on the gate, and the second names its own given.",
    source := "jinaga-spec#165",
    spec := { given := [(g, [(false, closed "g")]), (h, [(false, [unknown "m" "Mute" [path [r "channel" "Channel"] "h"]])])],
              matchList := [item], projection := fact "a" },
    errors := [⟨.oneExistential, "given", []⟩, ⟨.namesOnlyHost, "given", ["h"]⟩, ⟨.joinsBefore, "m", ["h"]⟩] },
  { name := "given-condition-names-other-given",
    description := "A condition on one given that names the other given too.",
    source := "jinaga.js storageConformanceInterleavingSpec.ts",
    spec := { given := [(h, []), (g, [(true, [unknown "o" "Item" [path [r "group" "Group"] "g", path [r "channel" "Channel"] "h"]])])],
              matchList := [], projection := fact "h" },
    errors := [⟨.namesOnlyHost, "given", ["h"]⟩, ⟨.joinsBefore, "o", ["given", "h"]⟩] }]

-- Every case's refusals are the ones it states.
#guard gateCases.all fun c => c.spec.gateChainErrors == c.errors

end JinagaSpec
