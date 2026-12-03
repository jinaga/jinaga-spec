import JinagaSpec.GivenConditions

/-!
# Text form

Prints a specification in the text form of `describeSpecification`
(`src/specification/description.ts`), so a vector can be read, and so a port
can check its own printer against this one. Composite components print sorted
by name in code-point order (`String ≤`). jinaga.net sorts the same way
(`StringComparer.Ordinal`). jinaga.js sorts with `localeCompare`, which differs
on names that differ in case (jinaga/jinaga.js#438).
-/
namespace JinagaSpec

def indentOf (depth : Nat) : String :=
  String.join (List.replicate depth "    ")

def describeRoles (roles : List Role) : String :=
  String.join (roles.map fun r => s!"->{r.name}: {r.predecessorType}")

mutual
  def describeMatches (depth : Nat) : List Match → String
    | [] => ""
    | m :: ms => describeMatch depth m ++ describeMatches depth ms

  def describeMatch (depth : Nat) : Match → String
    | .mk unknown conditions =>
      s!"{indentOf depth}{unknown.name}: {unknown.type} [\n" ++
        describeConditions unknown.name (depth + 1) conditions ++
        s!"{indentOf depth}]\n"

  def describeConditions (unknown : Name) (depth : Nat) : List Condition → String
    | [] => ""
    | c :: cs => describeCondition unknown depth c ++ describeConditions unknown depth cs

  def describeCondition (unknown : Name) (depth : Nat) : Condition → String
    | .path c =>
      s!"{indentOf depth}{unknown}{describeRoles c.rolesLeft} = {c.labelRight}{describeRoles c.rolesRight}\n"
    | .existential e ms =>
      s!"{indentOf depth}{if e then "" else "!"}E \{\n" ++
        describeMatches (depth + 1) ms ++
        s!"{indentOf depth}}\n"
end

mutual
  partial def describeProjection (depth : Nat) : Projection → String
    | .fact label => label
    | .composite components =>
      let sorted := components.mergeSort fun a b => a.name ≤ b.name
      "{\n" ++ String.join (sorted.map fun c => s!"    {indentOf depth}{c.name} = {describeComponent (depth + 1) c}\n") ++
        s!"{indentOf depth}}"

  /-- A child specification prints as its matches, then its projection. -/
  partial def describeComponent (depth : Nat) : Component → String
    | .fact _ label => label
    | .field _ label f => s!"{label}.{f}"
    | .hash _ label => s!"#{label}"
    | .specification _ ms p =>
      let projection := match p with
        | .composite [] => ""
        | p => " => " ++ describeProjection depth p
      "{\n" ++ describeMatches (depth + 1) ms ++ s!"{indentOf depth}}{projection}"
end

/-- A given, and its conditions in brackets if it has any. -/
def describeGiven (depth : Nat) : Label × List GivenCondition → String
  | (l, []) => s!"{l.name}: {l.type}"
  | (l, gcs) =>
    s!"{l.name}: {l.type} [\n" ++
      String.join (gcs.map fun (e, ms) => describeCondition l.name (depth + 1) (.existential e ms)) ++
      s!"{indentOf depth}]"

def describeConditioned (c : ConditionedSpecification) (depth : Nat := 0) : String :=
  let given := ", ".intercalate (c.given.map (describeGiven depth))
  let projection :=
    match c.projection with
    | .composite [] => ""
    | p => " => " ++ describeProjection depth p
  s!"{indentOf depth}({given}) \{\n" ++ describeMatches (depth + 1) c.matchList ++
    s!"{indentOf depth}}{projection}\n"

def describeSpecification (s : Specification) (depth : Nat := 0) : String :=
  describeConditioned (.ofSpecification s) depth

end JinagaSpec
