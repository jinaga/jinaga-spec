import JinagaSpec.Content
import JinagaSpec.CanonKey

/-!
# Is a feed one of a rule's? (jinaga-spec#116, S4)

A rule's feeds are those of every connected writing of its share
specification (`Rule.feeds`, `Rule.writingFeeds`, jinaga-spec#104). There can
be exponentially many, and deciding whether a feed is one of them is NP-hard
(`docs/findings.md`, "A rule's feeds have no polynomial characterization"). So
for a rule in the fragment below a replicator does not list them: given the
feed a reader asks for, it searches for a writing that has it, driven by the
requested feed, and checks what it finds against the definitions. Every other
rule is decided by the definition, over every writing (`writingFeedsOf`).

**The fragment** (`Specification.isSearchFragment`, of the rule's normal form
`n`): the specification's own matches only, no child specification; each
match's conditions are path conditions with roles and negative conditions on
one match whose conditions are path conditions with roles to the match that
holds it; and every label is declared once, none a given's. It holds
`unmarkedDocuments`, the Hamiltonian rules (`hamRule`) and `commentsAndTags`.

**The search** (`flatSearch`), for a requested feed `f` that can be put in
canonical form, and a correspondence `γ` of its givens to `n`'s:

1. *Embed the feed's form* (`embedNodes`): map each node of `f.form`, one to
   one, to a match of `n` of its type, so that each edge of the form, written
   on either end, is one of `n`'s between the images (roles included). Nodes
   are taken in an order that keeps each next to one already mapped
   (`nodeOrder`), so that an edge narrows the next one's candidates. The form
   merges `f`'s equalities, so they need no other treatment.
2. *Plan a writing* (`flatCut`, `flatKeep`, `flatPlan`): if the embedding
   touches the match of a negative condition, the feed stops at it, so cut
   `n`'s matches at the condition's owner, with the touched matches before
   it, and the owner's conditions at the condition, with before it each other
   negative condition of the owner whose form some filter of the feed's form
   is equivalent to. Otherwise write every level in its first order.
3. *Check* (`flatCheck`): the plan's writing (`writeSpec`) is well formed,
   connects every feed, and has feeds that can be put in canonical form, and
   one of them corresponds to `f` under `γ` and the bijection the embedding
   gives (`Specification.correspondsUnder`): `found`. If the writing is not
   one the check covers, the verdict is `unknown`, and the definition decides.

**What is proved** (`Proofs/Membership.lean`), relative to
`Rule.writingFeeds`, the feeds of every connected writing, not to
`Rule.feeds`, which keeps one writing of each normal form: in the fragment
the search decides exactly what the definition does (`flatCorresponds_iff`).
Every plan writes one of `Specification.writings` (`writeSpec_mem`), so what
it finds is a feed of a connected writing; and when some feed of a connected
writing corresponds, the embedding the correspondence gives is one the search
tries, and the writing it plans has a feed with the same nodes, the same
edges, and the filters of that feed together with others the requested
feed's form accounts for. So `Rule.correspondencesOf`, which dispatches
between the search and the definition, is the definition over every writing
feed (`Rule.correspondencesOf_eq`), and coverage and sharing by it are exactly
the definition's (`Rule.searchCovers_iff`, `Rule.searchShares_iff`). How
often the search answers `unknown`, so that the definition is enumerated for
a rule in the fragment, is measured (`check-feeds membership-coverage`), not
proved. Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-- Every feed of every writing of the normal form `n` that connects every
feed: `Rule.writingFeeds` of a rule whose share specification has the
normal form `n`. -/
def writingFeedsOf (n : Specification) : List Specification :=
  ((writingsOf n).filter Specification.isFeedable).flatMap Specification.feeds

/-! ## Writing a plan -/

/-- The level's key: the name of its first match's unknown. -/
def levelName (ms : List Match) : Option Name := ms.head?.map (·.unknown.name)

/-- An existential condition's key: its level's. -/
def Condition.key : Condition → Option Name
  | .existential _ ms => levelName ms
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
        ms.length ((levelName ms).bind fun k => (p.levelCuts.lookup k).bind fun c => (ms.map (·.unknown.name)).idxOf? c)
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


/-! ## The fragment the search decides exactly -/

/-- A path condition with roles: not an equality, which the canonical form
would merge. -/
def PathCondition.hasRoles (pc : PathCondition) : Bool := !(pc.rolesLeft.isEmpty && pc.rolesRight.isEmpty)

/-- A condition of the match `owner` in the fragment: a path condition with
roles, or a negative existential condition on one match whose conditions are
path conditions with roles to `owner`. -/
def Condition.isFlat (owner : Name) : Condition → Bool
  | .path pc => pc.hasRoles
  | .existential false [.mk _ cs] => cs.all fun
    | .path pc => pc.hasRoles && pc.labelRight == owner
    | .existential .. => false
  | .existential .. => false

/-- **The fragment the search decides** (`Specification.flatCorresponds`):
the specification's matches only, each with conditions `Condition.isFlat`,
no child specification, and every label declared once, none a given's. -/
def Specification.isSearchFragment (n : Specification) : Bool :=
  n.matchList.all (fun m => m.conditions.all (Condition.isFlat m.unknown.name)) && n.projection.children.isEmpty &&
    (declaredMatches n.matchList).Nodup && !(declaredMatches n.matchList).any (n.given.map (·.name)).contains

/-- Every match of the fragment: the specification's own, with none, and the
match of each negative condition, with its owner's unknown. -/
def flatSites (ms : List Match) : List (Match × Option Name) :=
  ms.flatMap fun m => (m, none) :: m.negatives.flatten.map fun x => (x, some m.unknown.name)

/-- The path conditions of the matches, each on its match. -/
def pathEdges (ms : List Match) : List Edge :=
  ms.flatMap fun m => m.conditions.filterMap fun
    | .path pc => some (m.unknown.name, pc)
    | .existential .. => none

/-- The edges between `x` and the labels `placed`. -/
def edgeCount (edges : List Edge) (placed : List Name) (x : Name) : Nat :=
  (edges.filter fun (a, pc) => (a == x && placed.contains pc.labelRight) || (pc.labelRight == x && placed.contains a)).length

/-- The nodes, each next the first with the most edges to those before it,
so that each edge narrows the next node's candidates. -/
def nodeOrder (edges : List Edge) : Nat → List Name → List Label → List Label
  | _, _, [] => []
  | 0, _, xs => xs
  | fuel + 1, placed, x :: xs =>
    let best := xs.foldl (fun b c => if edgeCount edges placed c.name > edgeCount edges placed b.name then c else b) x
    best :: nodeOrder edges fuel (best.name :: placed) ((x :: xs).erase best)

/-- Each one-to-one map of the nodes `xs` to the sites of their types under
which every edge fits, extending `φ`, handed to `k` until it finds something. -/
def embedNodes {α : Type} (sites : List Match) (ruleEdges feedEdges : List Edge)
    (k : List (Name × Name) → Option α) : List Label → List (Name × Name) → Option α
  | [], φ => k φ
  | x :: xs, φ =>
    (sites.filter fun m => m.unknown.type == x.type && !(φ.any (·.2 == m.unknown.name)) &&
        fits ruleEdges feedEdges φ x.name m.unknown.name).findSome? fun m =>
      embedNodes sites ruleEdges feedEdges k xs ((x.name, m.unknown.name) :: φ)

/-- What the check of one embedding says. -/
inductive Verdict where
  /-- A writing has a feed that corresponds. -/
  | found
  /-- The writing the embedding plans is not one the check covers (not
  well formed, not connected, or a feed that cannot be put in canonical
  form): the definition decides. -/
  | unknown
deriving DecidableEq

/-- The plan an embedding gives in the fragment, if the feed it maps to
stops at a negative condition: cut the specification's matches at the
condition's owner `o`, writing before it those the embedding touched; cut
`o`'s conditions at the condition, writing before it the negative conditions
`keep` names. With none, every level in its first order. -/
def flatPlan (rootKey : Option Name) (touched : List Name) : Option (Name × Name) → List Name → Plan
  | none, _ => {}
  | some (o, x), keep =>
    { levelCuts := rootKey.toList.map (·, o), matchesBefore := touched, condCuts := [(o, x)], condsBefore := keep }

/-- Where the feed the embedding maps to stops: at no negative condition, if
it touches the match of none; at the match `x` of a negative condition of
`o`, if it touches that one only; and nowhere the search covers otherwise. -/
def flatCut (sites : List (Match × Option Name)) (touched : List Name) : Option (Option (Name × Name)) :=
  match sites.filter fun (m, o) => o.isSome && touched.contains m.unknown.name with
  | [] => some none
  | [(x, some o)] => some (some (o, x.unknown.name))
  | _ => none

/-- The negative conditions of `o` other than the cut `x` to write before
it: each whose form some condition of the feed's form `F` is equivalent to,
under `lam` and `γ`. -/
def flatKeep (sites : List (Match × Option Name)) (F : Form) (π : List (Name × Name)) :
    Option (Name × Name) → List Name
  | none => []
  | some (o, x) => (sites.filter fun (t, o') => o' == some o && t.unknown.name != x &&
      F.conds.any fun c => (bijections c.nodes (levelForm false id [] [t]).nodes).any fun lam' =>
        fresh lam' π && c.equiv (lam' ++ π) (levelForm false id [] [t])).map (·.1.unknown.name)

/-- The verdict on the writing of `n` the plan `p` gives: `found` if it is
one the check covers and a feed of it corresponds to `f` under `γ` and
`lam`; `unknown` if it is not one the check covers; none otherwise. -/
def flatCheck (n f : Specification) (γ lam : List (Name × Name)) (p : Plan) : Option Verdict :=
  match writeSpec p n with
  | none => some .unknown
  | some W =>
    if isWellFormedDeep W && W.isFeedable && W.feeds.all (·.canonical) then
      if W.feeds.any fun f' => f.correspondsUnder f' γ lam then some .found else none
    else some .unknown

/-- The verdict of the embedding `φ` of the feed's form into the fragment
`n`, under the correspondence of givens `γ`. -/
def flatVerdict (n f : Specification) (γ φ : List (Name × Name)) : Option Verdict :=
  let sites := flatSites n.matchList
  let lam := f.form.nodes.map fun x => (x.name, (φ.lookup x.name).getD x.name)
  (flatCut sites (lam.map (·.2))).bind fun c =>
    flatCheck n f γ lam (flatPlan (levelName n.matchList) (lam.map (·.2)) c (flatKeep sites f.form (lam ++ γ) c))

/-- The search in the fragment: some embedding whose verdict is `found`, or
`unknown`, the first it meets. -/
def flatSearch (n f : Specification) (γ : List (Name × Name)) : Option Verdict :=
  let F := f.form
  let sites := flatSites n.matchList
  embedNodes (sites.map (·.1)) (pathEdges (sites.map (·.1))) F.edges (flatVerdict n f γ)
    (nodeOrder F.edges F.nodes.length [] F.nodes) γ

/-- **Some feed of a connected writing of the fragment `n` corresponds to `f`
under `γ`** (`flatCorresponds_iff`): none if `f` cannot be put in canonical
form; otherwise the search's verdict, and the definition where the search
meets a writing it does not cover. -/
def Specification.flatCorresponds (n f : Specification) (γ : List (Name × Name)) : Bool :=
  f.canonical && match flatSearch n f γ with
    | some .found => true
    | some .unknown => (writingFeedsOf n).any fun f' => (f.correspondences f').contains γ
    | none => false


/-! ## Deciding -/

/-- Every one-to-one map of `xs` into `ys` that keeps types. -/
def injections : List Label → List Label → List (List (Name × Name))
  | [], _ => [[]]
  | x :: xs, ys => (ys.filter (·.type == x.type)).eraseDups.flatMap fun y =>
    (injections xs (ys.erase y)).map ((x.name, y.name) :: ·)

/-- The correspondences the definition gives, over every writing
(`writingFeedsOf`), each map of the feed's givens into the normal form's
once. -/
def Rule.writingCorrespondences (R : Rule) (f : Specification) : List (List (Name × Name)) :=
  let n := R.share.normalize
  (injections f.usedGiven n.given).filter fun γ => (writingFeedsOf n).any fun f' => (f.correspondences f').contains γ

/-- **The correspondences of the feed to the rule's feeds**: for a rule
whose normal form is in the fragment (`Specification.isSearchFragment`), found
by the search, which lists no writing; for any other, by the definition. The
same as the definition's (`Rule.correspondencesOf_eq`). -/
def Rule.correspondencesOf (R : Rule) (f : Specification) : List (List (Name × Name)) :=
  let n := R.share.normalize
  (injections f.usedGiven n.given).filter fun γ =>
    if n.isSearchFragment then n.flatCorresponds f γ
    else (writingFeedsOf n).any fun f' => (f.correspondences f').contains γ

/-- `Rule.assignments`, by `Rule.correspondencesOf`. -/
def Rule.searchAssignments (R : Rule) (f : Proof) : List Env :=
  (R.correspondencesOf f.spec).map fun γ => assignment γ (f.spec.bindGivens f.givens)

/-- `Rule.covers`, by `Rule.correspondencesOf`. -/
def Rule.searchCovers (R : Rule) (u : Option User) (f : Proof) (g : Graph) : Bool :=
  (R.searchAssignments f).any (R.names g u)

/-- `Rule.shares`, by `Rule.correspondencesOf`. -/
def Rule.searchShares (R : Rule) (f : Specification) : Bool := !(R.correspondencesOf f).isEmpty

/-- `Policy.distributes`, by `Rule.correspondencesOf`. -/
def Policy.searchDistributes (P : Policy) (u : Option User) (p : Proof) (g : Graph) : Bool :=
  !p.feeds.isEmpty && p.feeds.all fun f => P.rules.any (·.searchCovers u f g)

end JinagaSpec
