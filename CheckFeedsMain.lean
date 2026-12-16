import CheckPurge

/-! `lake exe check-feeds`: the feed mutants (`CheckFeeds.lean`) and the
purge screens (`CheckPurge.lean`). -/
open JinagaSpec Build

def main (args : List String) : IO UInt32 := do
  match args with
  | "mutants" :: _ =>
    for (name, a, b) in writtenTwice do
      unless a.normalize.beq b.normalize do throw <| IO.userError s!"{name} has two normal forms"
    let normal ← reportMutants "normal form" <| normalFormMutants.map fun (label, mu) =>
      (label, (writtenTwice.filter fun (_, a, b) => !(mu a).beq (mu b)).map (·.1))
    let withhold ← withholdOnCases (feedCases.map fun c => { c with spec := withDistinctLabels c.spec })
    return max (max (max normal (← mutantsOnCases)) withhold) (← purgeScreens)
  | ["withhold", seeds, n] => withholdScreen seeds.toNat! n.toNat!
  | ["trigger", seeds, n] => triggerScreen seeds.toNat! n.toNat!
  | ["reach", seeds, n] => reachScreen seeds.toNat! n.toNat!
  | ["guarded", seeds, n] => guardedOnScreen seeds.toNat! n.toNat!
  | ["nested", seeds, n] => do
    for (k, (t, f)) in (← nestedScreen seeds.toNat! n.toNat!).toList.mergeSort (fun a b => a.1 ≤ b.1) do
      IO.println s!"  {k}: fails on {f} of {t}"
    return 0
  | ["purge"] => purgeScreens
  | _ => IO.println "usage: check-feeds mutants"; return 2
