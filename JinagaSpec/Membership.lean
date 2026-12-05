import JinagaSpec.Content

/-!
# Is a feed one of a rule's? (jinaga-spec#116, S4)

A rule's feeds are those of every connected writing of its share
specification (`Rule.feeds`, `Rule.writingFeeds`, jinaga-spec#104). There can
be exponentially many, and deciding whether a feed is one of them is NP-hard
(`docs/findings.md`, "A rule's feeds have no polynomial characterization"). So a
replicator does not list them: given the feed a reader asks for, it searches
for a writing that has it (`Specification.correspondsSomewhere`), driven by
the requested feed, and checks what it finds against the definitions.

**The search.** Given the rule's normal form `n`, the requested feed `f` and
a correspondence `γ` of `f`'s givens to `n`'s:

1. *Compile the rule* (`layoutLevel`): every match at any depth, with the level
   it is in, and every level with where it is (the specification's own or a
   child's, a positive existential condition of a match, a negative one).
2. *Pin the givens* by `γ`.
3. *Embed the feed's matches* (`embed`): map each, one to one, to a match of the
   rule of its type, so that each of its path conditions, written on either
   end, is one of the rule's between the images (roles included). Matches are
   taken in an order that keeps each next to one already mapped
   (`embedOrder`), so that a path condition narrows the next one's candidates.
4. *Map each filter* of the feed (a negative condition it carries) to a
   negative condition of the rule of the same types (`assignFilters`). Not
   one to one: a feed's filters are compared as a set (`Form.equiv`), so
   two alike filters are one (`eight-negatives-filter-twice`).
5. *Plan a writing* (`stopPlans`): the matches and conditions the embedding
   touched are those written before the cut at which the feed stops, if it
   stops; the plan cuts there, at every level the feed walked to reach it
   (`Layout.stopAt`), and writes everything else in its first order.
6. *Check* (`Witness.check`): write the plan (`writeSpec`), ask that the
   writing be well formed and connect every feed (`Specification.isFeedable`),
   and that one of its feeds correspond to `f` under `γ` and the bijection the
   embedding gives (`Specification.correspondsUnder`).

A specification the search does not cover (`Specification.isSearchable`: an
equality between labels, a path condition with no roles, which the canonical
form merges; or a label declared twice, by sibling conditions or child
specifications, which the plan could not tell apart and a writing's feeds
rename, `rule-reuses-a-label`) is decided by the definition itself, over
every writing (`writingFeedsOf`).

**What is proved** (`Proofs/Membership.lean`): every plan writes one of
`Specification.writings` (`writeSpec_mem`), so the search is *sound*: a feed
it finds corresponds to a feed of a connected writing
(`correspondsSomewhere_sound`). That it is *complete*, finding one whenever a
feed of some connected writing corresponds, is checked (`check-feeds claims`),
not proved. Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-! ## Writing a plan -/

/-- The level's key: the name of its first match's unknown. -/
def levelKey (ms : List Match) : Option Name := ms.head?.map (·.unknown.name)

/-- An existential condition's key: its level's. -/
def Condition.key : Condition → Option Name
  | .existential _ ms => levelKey ms
  | .path _ => none

/-- Where to cut a writing: for a level (by key), the match cut at (by
unknown); for a match (by unknown), the existential condition cut at (by key);
and the matches and the existential conditions written before a cut. -/
structure Plan where
  levelCuts : List (Name × Name) := []
  condCuts : List (Name × Name) := []
  matchesBefore : List Name := []
  condsBefore : List Name := []

/-- An order of `n` items that `cutOrders` lists: with a cut `c` that `cuts`,
the items other than `c` that come `before`, in their first order, then `c`,
then the rest in theirs; otherwise every item in its first order. -/
def planOrder (needs : Nat → Nat → Bool) (cuts : Nat → Bool) (n : Nat) (cut : Option Nat)
    (before : Nat → Bool) : Option (List Nat) :=
  let first (xs : List Nat) := firstOrder needs xs.length xs
  let ahead (i : Nat) := i != cut.getD n && before i
  match cut with
  | some c =>
    if c < n && cuts c then
      (first ((List.range n).filter ahead)).bind fun a =>
        (first (((List.range n).filter (!ahead ·)).erase c)).map fun b => a ++ c :: b
    else first (List.range n)
  | none => first (List.range n)

mutual
  /-- The writing of the level `ms` the plan picks: its matches in `planOrder`,
  each written as the plan says. -/
  def writeLevel (p : Plan) (ms : List Match) : Option (List Match) :=
    (writeMatches p ms).bind fun ws =>
      (planOrder (fun i j => ms[i]?.any fun x => ms[j]?.any fun y => x.needs y) (fun i => ms[i]?.any (·.cuts))
        ms.length ((levelKey ms).bind fun k => (p.levelCuts.lookup k).bind fun c => (ms.map (·.unknown.name)).idxOf? c)
        (fun i => ms[i]?.any fun m => p.matchesBefore.contains m.unknown.name)).map fun o => o.filterMap (ws[·]?)
  termination_by (sizeOf ms, 1)

  /-- Each match, its conditions written as the plan says. -/
  def writeMatches (p : Plan) : List Match → Option (List Match)
    | [] => some []
    | .mk u cs :: rest => (writeConditions p u.name cs).bind fun cs' => (writeMatches p rest).map (.mk u cs' :: ·)
  termination_by ms => (sizeOf ms, 0)

  /-- The conditions of the match `owner` as `conditionWritings` writes them:
  its path conditions, its plain existential conditions, then the others in
  `planOrder`, each written as the plan says. -/
  def writeConditions (p : Plan) (owner : Name) (cs : List Condition) : Option (List Condition) :=
    (writeExistentials p cs).bind fun ws =>
      let (plain, others) := ws.partition (·.1.isPlain)
      (planOrder (fun _ _ => false) (fun _ => true) others.length
        ((p.condCuts.lookup owner).bind fun k => (others.map (·.1.key)).idxOf? (some k))
        (fun i => others[i]?.any fun c => c.1.key.any p.condsBefore.contains)).map fun o =>
          cs.filter (·.isPath) ++ (plain ++ o.filterMap (others[·]?)).map (·.2)
  termination_by (sizeOf cs, 1)

  /-- Each existential condition, with its writing. -/
  def writeExistentials (p : Plan) : List Condition → Option (List (Condition × Condition))
    | [] => some []
    | .path _ :: cs => writeExistentials p cs
    | .existential e ms :: cs =>
      (writeLevel p ms).bind fun ms' => (writeExistentials p cs).map ((.existential e ms, .existential e ms') :: ·)
  termination_by cs => (sizeOf cs, 0)
end

mutual
  def writeProjection (p : Plan) : Projection → Option Projection
    | .fact l => some (.fact l)
    | .composite cs => (writeComponents p cs).map .composite

  def writeComponents (p : Plan) : List Component → Option (List Component)
    | [] => some []
    | .specification n ms q :: cs => (writeLevel p ms).bind fun ms' => (writeProjection p q).bind fun q' =>
      (writeComponents p cs).map (.specification n ms' q' :: ·)
    | c :: cs => (writeComponents p cs).map (c :: ·)
end

/-- The writing of the normal form `n` the plan picks: one of
`Specification.writings` when it is well formed (`writeSpec_mem`). -/
def writeSpec (p : Plan) (n : Specification) : Option Specification :=
  (writeLevel p n.matchList).bind fun ms => (writeProjection p n.projection).map fun q =>
    { n with matchList := ms, projection := q }

/-! ## Checking a correspondence -/

/-- `lam` is one of `bijections xs ys`, checked without listing them. -/
def isBijection : List Label → List Label → List (Name × Name) → Bool
  | [], ys, [] => ys.isEmpty
  | x :: xs, ys, (a, b) :: lam =>
    a == x.name && (((ys.filter (·.type == x.type)).eraseDups.find? (·.name == b)).any fun y => isBijection xs (ys.erase y) lam)
  | _, _, _ => false

/-- `γ` is one of `s.correspondences t`, under the bijection `lam` of their
top-level facts (`correspondences_of_correspondsUnder`). -/
def Specification.correspondsUnder (s t : Specification) (γ lam : List (Name × Name)) : Bool :=
  s.canonical && t.canonical && isBijection s.usedGiven t.usedGiven γ &&
    isBijection s.form.nodes t.form.nodes lam && fresh lam γ && s.form.equiv (lam ++ γ) t.form

/-- What the search found: a plan, which of its writing's feeds, and the
bijection of the top-level facts. -/
structure Witness where
  plan : Plan
  feed : Nat
  lam : List (Name × Name)

/-- The plan writes a writing of `n` that connects every feed, whose
`feed`th feed corresponds to `f` under `γ` and `lam`. -/
def Witness.check (n f : Specification) (γ : List (Name × Name)) (w : Witness) : Bool :=
  match writeSpec w.plan n with
  | none => false
  | some W => isWellFormedDeep W && W.isFeedable && (W.feeds[w.feed]?.any fun f' => f.correspondsUnder f' γ w.lam)

/-! ## The rule's layout -/

/-- Where a level is: the specification's own or a child specification's, a
positive existential condition of a match, or a negative one. -/
inductive LevelKind where
  | root
  | positive (owner : Name)
  | negative (owner : Name)

/-- Every match of a specification at any depth with its level's key, every
level with where it is, and every negative condition with its key, its match,
and its matches. -/
structure Layout where
  sites : List (Match × Name) := []
  levels : List (Name × LevelKind) := []
  negatives : List (Name × Name × List Match) := []

def Layout.append (a b : Layout) : Layout :=
  { sites := a.sites ++ b.sites, levels := a.levels ++ b.levels, negatives := a.negatives ++ b.negatives }

mutual
  def layoutLevel (kind : LevelKind) (ms : List Match) : Layout :=
    match levelKey ms with
    | none => {}
    | some k => let l := layoutMatches k ms; { l with levels := (k, kind) :: l.levels }
  termination_by (sizeOf ms, 1)

  def layoutMatches (k : Name) : List Match → Layout
    | [] => {}
    | .mk u cs :: rest => (({ sites := [(.mk u cs, k)] } : Layout).append (layoutConditions u.name cs)).append (layoutMatches k rest)
  termination_by ms => (sizeOf ms, 0)

  def layoutConditions (owner : Name) : List Condition → Layout
    | [] => {}
    | .path _ :: cs => layoutConditions owner cs
    | .existential e ms :: cs =>
      let l := layoutLevel (if e then .positive owner else .negative owner) ms
      let l := if e then l else { l with negatives := ((levelKey ms).getD "", owner, ms) :: l.negatives }
      l.append (layoutConditions owner cs)
  termination_by cs => (sizeOf cs, 0)
end

mutual
  def layoutProjection : Projection → Layout
    | .fact _ => {}
    | .composite cs => layoutComponents cs

  def layoutComponents : List Component → Layout
    | [] => {}
    | .specification _ ms q :: cs => ((layoutLevel .root ms).append (layoutProjection q)).append (layoutComponents cs)
    | _ :: cs => layoutComponents cs
end

def Specification.layout (n : Specification) : Layout := (layoutLevel .root n.matchList).append (layoutProjection n.projection)

def Layout.levelOf (L : Layout) (x : Name) : Option Name := (L.sites.find? (·.1.unknown.name == x)).map (·.2)

def Layout.kindOf (L : Layout) (k : Name) : Option LevelKind := L.levels.lookup k

/-- Every path condition of the layout's matches, on the match it is written on. -/
def Layout.edges (L : Layout) : List Edge :=
  L.sites.flatMap fun (m, _) => m.conditions.filterMap fun
    | .path pc => some (m.unknown.name, pc)
    | .existential .. => none

/-- Up from the match `m` through positive levels to the negative condition
it is in, and that condition's match: the restore that walks a level of `m`'s. -/
def Layout.enclosingNegative (L : Layout) : Nat → Name → Option (Name × Name)
  | 0, _ => none
  | fuel + 1, m => (L.levelOf m).bind fun k =>
    match L.kindOf k with
    | some (.positive o) => L.enclosingNegative fuel o
    | some (.negative o) => some (k, o)
    | _ => none

/-- Cut at the match `k` at its level, and at every level the walk to it went
through: a positive level is walked within its match, a negative one by
restoring the negative condition it is in. -/
def Layout.cutAt (L : Layout) : Nat → Name → Plan → Plan
  | 0, _, p => p
  | fuel + 1, k, p =>
    match L.levelOf k with
    | none => p
    | some lk =>
      let p := { p with levelCuts := (lk, k) :: p.levelCuts }
      match L.kindOf lk with
      | some (.positive o) => L.cutAt fuel o p
      | some (.negative o) =>
        match L.enclosingNegative fuel o with
        | some (N, q) => L.cutAt fuel q { p with condCuts := (q, N) :: p.condCuts }
        | none => p
      | _ => p

/-! ## The search -/

/-- The path condition `(a, pc)`, written on either end, is one of `edges`. -/
def edgeIn (edges : List Edge) (a : Name) (pc : PathCondition) : Bool :=
  edges.any fun (a', pc') => (a' == a && pc' == pc) ||
    (a' == pc.labelRight && pc'.labelRight == a && pc'.rolesLeft == pc.rolesRight && pc'.rolesRight == pc.rolesLeft)

/-- The path conditions between `x` and the labels `φ` maps hold of the rule
when `x` is `u`. -/
def fits (ruleEdges feedEdges : List Edge) (φ : List (Name × Name)) (x u : Name) : Bool :=
  feedEdges.all fun (a, pc) =>
    let img (y : Name) := if y == x then some u else φ.lookup y
    if a == x || pc.labelRight == x then
      match img a, img pc.labelRight with
      | some a', some b' => edgeIn ruleEdges a' { pc with labelRight := b' }
      | _, _ => true
    else true

/-- The path conditions between `x` and the labels `placed`. -/
def linkCount (edges : List Edge) (placed : List Name) (x : Name) : Nat :=
  (edges.filter fun (a, pc) => (a == x && placed.contains pc.labelRight) || (pc.labelRight == x && placed.contains a)).length

/-- The feed's matches, each next the first with the most path conditions to
those before it. -/
def embedOrder (edges : List Edge) : Nat → List Name → List Match → List Match
  | _, _, [] => []
  | 0, _, ms => ms
  | fuel + 1, placed, m :: ms =>
    let best := ms.foldl (fun b c => if linkCount edges placed c.unknown.name > linkCount edges placed b.unknown.name then c else b) m
    best :: embedOrder edges fuel (best.unknown.name :: placed) ((m :: ms).erase best)

/-- Each one-to-one map of the matches `xs` to the sites of their types under
which every path condition fits, extending `φ`, handed to `k` until it finds
something. -/
def embed {α : Type} (sites : List (Match × Name)) (ruleEdges feedEdges : List Edge)
    (k : List (Name × Name) → Option α) : List Match → List (Name × Name) → Option α
  | [], φ => k φ
  | x :: xs, φ =>
    (sites.filter fun (m, _) => m.unknown.type == x.unknown.type && !(φ.any (·.2 == m.unknown.name)) &&
        fits ruleEdges feedEdges φ x.unknown.name m.unknown.name).findSome? fun (m, _) =>
      embed sites ruleEdges feedEdges k xs ((x.unknown.name, m.unknown.name) :: φ)

/-- The same types, as many of each. -/
def sameTypes (xs ys : List Match) : Bool :=
  xs.length == ys.length && xs.all fun x =>
    (xs.filter (·.unknown.type == x.unknown.type)).length == (ys.filter (·.unknown.type == x.unknown.type)).length

/-- Each map of the feed's filters to the rule's negative conditions of the
same types, handed to `k` with their keys. -/
def assignFilters {α : Type} (negs : List (Name × Name × List Match)) (k : List Name → Option α) :
    List (List Match) → List Name → Option α
  | [], used => k used
  | flt :: rest, used =>
    (negs.filter fun (_, _, ms) => sameTypes (level ms) flt).findSome? fun (key, _, _) =>
      assignFilters negs k rest (key :: used)

/-- The matches of the level `k` that the match `c` needs, at any remove. -/
def Layout.needed (L : Layout) (k : Name) (c : Match) : List Name :=
  let items := (L.sites.filter (·.2 == k)).map (·.1)
  (List.range items.length).foldl (fun acc _ =>
    acc ++ ((items.filter fun x => !acc.contains x.unknown.name &&
      (c :: items.filter (acc.contains ·.unknown.name)).any (·.needs x)).map (·.unknown.name)).eraseDups) []

/-- The plans an embedding gives: the touched matches and conditions written
before the cut; and no cut, or one at each negative condition touched of a
touched match. A feed that stops at no cut of a level is the same in every
writing of it that connects every feed, so for each match that cuts, the plan
that writes before it only what it needs is tried too. -/
def stopPlans (L : Layout) (touched conds : List Name) : List Plan :=
  let base : Plan := { matchesBefore := touched, condsBefore := conds }
  base :: (touched.flatMap fun k =>
    (L.negatives.filter fun (key, owner, _) => owner == k && conds.contains key).map fun (key, _, _) =>
      L.cutAt (L.sites.length + 1) k { base with condCuts := [(k, key)] }) ++
    (L.sites.filter (·.1.cuts)).map fun (c, k) =>
      { base with levelCuts := [(k, c.unknown.name)], matchesBefore := L.needed k c }

/-- The search for a writing of `n` with a feed that corresponds to `f` under
`γ`: each embedding, each assignment of filters, each plan, each feed of the
plan's writing, until one checks. -/
def searchWitness (n f : Specification) (γ : List (Name × Name)) : Option Witness :=
  let L := n.layout
  let ruleEdges := L.edges
  let feedEdges := f.matchList.flatMap fun m => m.conditions.filterMap fun
    | .path pc => some (m.unknown.name, pc)
    | .existential .. => none
  let nodes := f.form.nodes
  embed L.sites ruleEdges feedEdges (fun φ =>
      let touched := φ.map (·.2)
      assignFilters L.negatives (fun keys =>
          let conds := keys ++ touched.filterMap fun x => (L.levelOf x).bind fun k =>
            match L.kindOf k with
            | some .root | none => none
            | _ => some k
          let lam := nodes.map fun x => (x.name, (φ.lookup x.name).getD x.name)
          (stopPlans L touched conds).findSome? fun p =>
            (writeSpec p n).bind fun W =>
              if isWellFormedDeep W && W.isFeedable then
                (W.feeds.zipIdx.find? fun (f', _) => f.correspondsUnder f' γ lam).map fun (_, i) =>
                  { plan := p, feed := i, lam }
              else none)
        (f.matchList.flatMap Match.negatives) [])
    (embedOrder feedEdges f.matchList.length [] f.matchList) (γ.map fun (a, b) => (a, b))

/-! ## Deciding -/

mutual
  /-- Some path condition at any depth has no roles: an equality, which the
  canonical form merges. -/
  def hasEqualityMatches : List Match → Bool
    | [] => false
    | .mk _ cs :: rest => hasEqualityConditions cs || hasEqualityMatches rest

  def hasEqualityConditions : List Condition → Bool
    | [] => false
    | .path pc :: cs => (pc.rolesLeft.isEmpty && pc.rolesRight.isEmpty) || hasEqualityConditions cs
    | .existential _ ms :: cs => hasEqualityMatches ms || hasEqualityConditions cs
end

/-- No two matches at any depth, of any level or child specification,
declare one label, and none declares a given's: each match and each level
has its own name, and the feeds of a writing keep them (`withDistinctLabels`
renames nothing). -/
def Specification.namesApart (s : Specification) : Bool :=
  let names := s.layout.sites.map (·.1.unknown.name)
  names.eraseDups.length == names.length && !names.any (s.given.map (·.name)).contains

/-- The search covers the rule's normal form `n` and the feed `f`: neither has
an equality at any depth, and each declares each label once
(`Specification.namesApart`). -/
def Specification.isSearchable (n f : Specification) : Bool :=
  !hasEqualityMatches n.matchList && !(n.descendants.any (hasEqualityMatches ·.matchList)) &&
    !hasEqualityMatches f.matchList && n.namesApart && f.namesApart

/-- **Some feed of a connected writing of the normal form `n` corresponds to
`f` under `γ`**, decided by the search, which lists no writing, when it covers
them (`Specification.isSearchable`), and otherwise by every writing's feeds
(`writingFeedsOf`). -/
def Specification.correspondsSomewhere (n f : Specification) (γ : List (Name × Name)) : Bool :=
  if n.isSearchable f then (searchWitness n f γ).any (·.check n f γ)
  else (writingFeedsOf n).any fun f' => (f.correspondences f').contains γ

/-- Every one-to-one map of `xs` into `ys` that keeps types. -/
def injections : List Label → List Label → List (List (Name × Name))
  | [], _ => [[]]
  | x :: xs, ys => (ys.filter (·.type == x.type)).eraseDups.flatMap fun y =>
    (injections xs (ys.erase y)).map ((x.name, y.name) :: ·)

/-- **The correspondences of the feed to the rule's feeds**, found without
listing them: each map of the feed's givens into the share specification's
under which some feed of a connected writing corresponds
(`Specification.correspondsSomewhere`). -/
def Rule.correspondencesOf (R : Rule) (f : Specification) : List (List (Name × Name)) :=
  let n := R.share.normalize
  (injections f.usedGiven n.given).filter (n.correspondsSomewhere f)

/-- `Rule.assignments`, by the search. -/
def Rule.searchAssignments (R : Rule) (f : Proof) : List Env :=
  (R.correspondencesOf f.spec).map fun γ => assignment γ (f.spec.bindGivens f.givens)

/-- `Rule.covers`, by the search. -/
def Rule.searchCovers (R : Rule) (u : User) (f : Proof) (g : Graph) : Bool :=
  (R.searchAssignments f).any (R.names g u)

/-- `Rule.shares`, by the search. -/
def Rule.searchShares (R : Rule) (f : Specification) : Bool := !(R.correspondencesOf f).isEmpty

/-- `Policy.distributes`, by the search. -/
def Policy.searchDistributes (P : Policy) (u : User) (p : Proof) (g : Graph) : Bool :=
  !p.feeds.isEmpty && p.feeds.all fun f => P.rules.any (·.searchCovers u f g)

end JinagaSpec
