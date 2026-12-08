import JinagaSpec.Feeds
import JinagaSpec.Established

/-!
# Canonical placement (jinaga-spec#156, option B)

A level's existential conditions may be written on any of its matches that
has every label they name in scope, and every such writing reads the same:
a level's matches are a conjunction (`evalMatches_iff`). Cut at what each
condition depends on (`dependentFeeds`), the match a condition is written on
still decides its excluding feed, since the cut keeps the matches its host's
unit needs (#156, "the dependency cut depends on where a condition is
placed"). So before the feeds are cut, every existential condition, negative
or positive, at every level, is moved to one match fixed by what it names:

* **the last match of its level that it names**, in the order written. On a
  well-formed specification that is the deepest one it names, the named
  match that reaches every other named one by path conditions, when there
  is one: a match is written after every match it names. When there is
  none, the matches it names fork, and the last is taken.
* **the first match of its level**, if it names none.

Which match it was written on is never read (`hostOf`), so every placement of
a level's conditions is placed alike up to the order of the conditions on a
match: `rehost` keeps the order written. The placements have the same feed
keys, as sets, on the vectors; that is not proved. A level here is a list of matches as
written: the specification's, a child specification's, or an existential
condition's. A positive condition moves with its matches; a condition inside
it that names none of its matches stays inside it, on its first match.

`Specification.place` reads what the specification reads (`place_correct`,
`Proofs/Place.lean`).
-/
namespace JinagaSpec

/-- Where a condition goes among the matches of its level: the last match it
names, in the order written, or the first if it names none. -/
def hostOf : List Match → Condition → Nat
  | [], _ => 0
  | _ :: ms, c => if ms.any (c.freeLabels.contains ·.unknown.name) then hostOf ms c + 1 else 0

/-- The level with each existential condition of its matches moved to its
host (`hostOf`): each match keeps its path conditions, then holds the
existential conditions whose host it is, in the order they were written. -/
def rehost (ms : List Match) : List Match :=
  let cs := ms.flatMap fun m => m.conditions.filter (!·.isPath)
  ms.zipIdx.map fun (m, i) => .mk m.unknown (m.conditions.filter (·.isPath) ++ cs.filter (hostOf ms · == i))

mutual
  /-- Each match with the matches of its existential conditions placed. -/
  def placeIn : List Match → List Match
    | [] => []
    | .mk u cs :: rest => .mk u (placeInConditions cs) :: placeIn rest

  def placeInConditions : List Condition → List Condition
    | [] => []
    | .path pc :: cs => .path pc :: placeInConditions cs
    | .existential e ms :: cs => .existential e (rehost (placeIn ms)) :: placeInConditions cs
end

/-- A level placed: every existential condition at every depth on its host. -/
def placeLevel (ms : List Match) : List Match := rehost (placeIn ms)

mutual
  /-- The projection with each child specification's matches placed. -/
  def placeProjection : Projection → Projection
    | .fact l => .fact l
    | .composite cs => .composite (placeComponents cs)

  def placeComponents : List Component → List Component
    | [] => []
    | .specification n ms p :: cs => .specification n (placeLevel ms) (placeProjection p) :: placeComponents cs
    | c :: cs => c :: placeComponents cs
end

/-- **The specification placed** (`placeLevel`), at every level. -/
def Specification.place (s : Specification) : Specification :=
  { s with matchList := placeLevel s.matchList, projection := placeProjection s.projection }

/-- A feed's identity among option B's feeds: its feed key
(`Specification.feedKey`), if it is canonical, and otherwise its matches. A
feed key names one established feed only of a canonical feed
(`Specification.feedKey_eq_iff`); two feeds of a specification with the same
matches are the same feed. -/
def Specification.placedKey (f : Specification) : Option (List Label × List Nat) × List Match :=
  if f.canonical then (some f.feedKey, []) else (none, f.matchList)

/-- **The feeds of option B** (jinaga-spec#156): the specification placed,
then each excluding feed cut at what its condition depends on, the first of
each identity (`Specification.placedKey`). Cut at what a condition depends
on, a unit that does not need an earlier unit has the same excluding feeds
whether that unit's condition was filtered or restored, so the walk makes
them twice (`excluding-feed-twice`); a feed has one identity. Defined and
checked on the feed vectors; not yet what a read or a rule is fed by. -/
def placedFeeds (s : Specification) : List Specification :=
  firstOfKeys Specification.placedKey [] (dependentFeeds s.place)

end JinagaSpec
