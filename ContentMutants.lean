import JinagaSpec
import CheckGen

/-!
# Mutants of the content store

One read handler, one write handler and one save step, parameterized over the
rule each mutant breaks, for `lake exe vectors`, which checks that the
content vectors catch each one. Each breaks one of `read_returned` (T4),
`admits_iff`, `admits_erase` (T5), `admits_local` (T6), `read_admitted`,
SEC-2 to SEC-5, `read_badRequest`, `Replicator.save_fresh`,
`Replicator.run_closed` and the hold's theorems, all proved. A
mutant labelled `admits_iff:` admits more than the rules do, but only what
some rule's own specification returns, so `read_returned` does not tell it
apart: it tries an assignment no correspondence fixes, or skips a check
`Policy.Returned` does not ask, which `admits_iff` rules out
(jinaga-spec#94). Each of those checks has its mutant: that the rule's user
query is bound (`Rule.names_iff`), and the parts of `Specification.Binds`,
that the store holds the givens the rule's descendant uses, and that it
passes `Specification.isKeyRunnable`, its key specification well formed. The
last fails for a bound proof: a rule may name an unknown with a reserved
label, which the canonical form does not record.

The mutant labelled `returns_indistinguishable:` is the decision as it stood
before 2026-12-04: it also asked that the rule's key specification be
connected (`isConnectedDeep`), whose feeds are cut in the order the matches
are written. A rule connected only in another order then returned nothing,
though it has the canonical form of one that returns (`rule-feed-not-joined`).
The mutants labelled `admits_local:` let a refusal depend on a fact outside
Relevant(u, G), which T6 rules out (jinaga-spec#92): a fact of a type no rule
reads, and a `Removal`, a type the user queries read, of another user's
membership.

The mutants of the anonymous reader (jinaga-spec#118, `Anonymous`) read a
read with no user otherwise than `Rule.names`: a rule with a user query names
it, it is read as a fixed user, every read of it is refused, or it is held while
a rule with a user query matches, or it is refused 401 before its proof is
checked. The mutants of the refusal (`Refusal`) answer a refused anonymous
reader 403, or a refused user 401, or answer a refusal that reads no store
(the proof's shape: no rule matches it, a feed no rule has, a projection
`projectsOutputs` refuses) 401 to an anonymous reader. The fact read's
mutants also share the `/load` record across readers, as jinaga-server's
`DistributedFactCache` does.
-/
open JinagaSpec

-- To memoize per specification (`Prepared`).
deriving instance BEq for Condition, Match
deriving instance BEq for Projection, Component
deriving instance BEq for Specification

/-- The correspondences of one specification to another. -/
abbrev Corrs := List (List (Name × Name))

/-- How a mutant reads an anonymous reader (jinaga-spec#118). `named` is
`Rule.names`: only a rule with no user query names it. -/
inductive Anonymous where
  | named
  /-- A rule with a user query names it too, as if it named everyone. -/
  | everyRule
  /-- It is read as the user `u`. -/
  | asUser (u : User)
  /-- Every read endpoint refuses it with 401, as before jinaga-spec#118,
  even where a rule with no user query admits it. -/
  | refused
  /-- It is Reactive, as a user is: held while a rule matches that does not
  name it. -/
  | held
  /-- It is refused 401 when the rules do not let it read, before its proof
  is checked: an unbound proof is 401, not 400. -/
  | challengedFirst
deriving BEq

/-- The code a mutant refuses a reader with (jinaga-spec#118). `byReader` is
`Response.refused`: 401, with the challenge, to an anonymous reader, and 403
to a user. -/
inductive Refusal where
  | byReader
  /-- 403 to every reader. -/
  | forbidden
  /-- 401 to every reader. -/
  | unauthenticated
deriving BEq

/-- The refusal answers `u` 401, not 403. -/
def Refusal.unauthenticates : Refusal → Option User → Bool
  | .byReader, u => u.isNone
  | .forbidden, _ => false
  | .unauthenticated, _ => true

/-- A specification, as a comparison reads it: transformed (`Corr.pre`), its
canonical form, and whether it is in canonical form. Computed once per
specification, not once per pair compared. -/
structure Prep where
  spec : Specification
  form : Form
  canonical : Bool

/-- How the decision compares specifications: `Specification.correspondences`
is `cmp` on the canonical forms of `pre` of each, with `pre` the identity,
against each rule's feeds: `ruleFeeds` of the rule and its connected
writings (`Rule.connectedWritings`), `Rule.established` by default; a mutant changes
any of them. -/
structure Corr where
  pre : Specification → Specification := id
  cmp : Prep → Prep → Corrs
  ruleFeeds : Rule → List Specification → List Specification := fun _ ws => establish (ws.flatMap (·.feeds))

def Corr.prep (c : Corr) (s : Specification) : Prep :=
  let s := c.pre s
  { spec := s, form := s.form, canonical := s.canonical }

/-! ## Mutants of the comparison

One comparison of canonical forms, parameterized over what it compares
(`Compare`), and transforms of the specifications compared. With no field
changed and no transform, `Compare.cmp` is meant to be
`Specification.correspondences` (the same key comparison). `lake exe vectors` does not compare the two directly: it compares the
unchanged mutant family's answers on every content vector with the
specification's handlers' (`checkContentCases`). -/

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (sublists xs).flatMap fun ys => [x :: ys, ys]

/-- What a mutant of the comparison of canonical keys compares. -/
structure Compare where
  /-- The facts of the tuple merged into outer labels (`Form.typed`). -/
  typed : Bool := true
  /-- The conditions. -/
  conds : Bool := true
  /-- The conditions inside conditions, in each condition's key. -/
  nested : Bool := true
  /-- Compare the conditions' keys also as a list, in the order written. -/
  ordered : Bool := false
  /-- Ask only that the first form be the second's with some of its nodes. -/
  within : Bool := false

/-- Every label a form names, at any depth. -/
partial def JinagaSpec.Form.mentions : Form → List Name
  | .mk _ ns ts es cs =>
    ns.map (·.name) ++ ts.map (·.name) ++ es.flatMap (fun e => [e.1, e.2.labelRight]) ++ cs.flatMap Form.mentions

/-- The form with only the nodes `keep`, and what names none of the others. -/
def JinagaSpec.Form.restrict (keep : List Label) : Form → Form
  | .mk e ns ts es cs =>
    let gone := (ns.filter fun l => !keep.any (·.name == l.name)).map (·.name)
    .mk e keep (ts.filter fun l => !gone.contains l.name)
      (es.filter fun d => !gone.contains d.1 && !gone.contains d.2.labelRight)
      (cs.filter fun c => !c.mentions.any gone.contains)

/-- The form as `c` reads it. -/
def Compare.form (c : Compare) : Form → Form
  | .mk e ns ts es cs => .mk e ns (if c.typed then ts else []) es
      (if !c.conds then [] else if c.nested then cs else cs.map fun | .mk e' ns' ts' es' _ => .mk e' ns' ts' es' [])

/-- The canonical key of the form inside `O`, as `c` reads it: with no field
changed, `Form.canon`'s. -/
def Compare.key (c : Compare) (O : List Name) (F : Form) : List Nat :=
  let F := c.form F
  let (o, k) := F.canon O
  if c.ordered then k ++ listKey id (F.conds.map fun x => (x.canon (O ++ o)).2) else k

/-- `Specification.correspondences`, comparing keys as `c` reads them. -/
def Compare.cmp (c : Compare) (s t : Prep) : Corrs :=
  -- Within the second, the first is the second with some of its nodes.
  let targets := if c.within then (sublists t.form.nodes).map (t.form.restrict ·) else [t.form]
  if s.canonical && t.canonical then
    (bijections s.spec.usedGiven t.spec.usedGiven).filter fun γ =>
      let k := c.key (γ.map (·.1)) s.form
      targets.any (c.key (γ.map (·.2)) · == k)
  else []

instance : Inhabited Corr := ⟨{ cmp := ({} : Compare).cmp }⟩

/-- `Prepared`'s memo of the rules: each rule, its feeds, and its share
specification's descendants, each with its `Prep`. -/
abbrev Rules := List (Rule × List Prep × List (Specification × Prep))

/-- The rules of `P`, given each one's connected writings, enumerated once
(`Prepared.writings`). -/
def Corr.rules (c : Corr) (P : Policy) (writings : List (List Specification)) : Rules :=
  (P.rules.zip writings).map fun (R, ws) =>
    (R, (c.ruleFeeds R ws).map c.prep, R.share.descendants.map fun d => (d, c.prep d))

/-- What `Policy.admits` and `Policy.distributes` compute from the
specifications alone, once: each rule's feeds and descendants, the feeds of
the proofs' specifications with their correspondences to each rule's feeds,
the descendants of the proofs' specifications with their correspondences to
each rule's descendants, and whether each user query and each rule
descendant's `keySpec` is bound. The vectors ask for the decision on
every read of every mutant. With
`specs`, `contents` and `bounds` empty, nothing is memoized but the rules:
`Prepared.admits`, `Prepared.distributes` and `Prepared.reactive` are
meant to be `Policy.admits`, `Policy.distributes` and `Policy.reactive`.
`lake exe vectors` does not compare the two directly: it compares the
unchanged mutant family's answers on every content vector with the
specification's handlers' (`checkContentCases`). -/
structure Prepared where
  policy : Policy
  /-- The comparison: `Specification.correspondences`, or a mutant's. -/
  corr : Corr := default
  /-- `Rule.connectedWritings` of each rule of `policy`. -/
  writings : List (List Specification)
  rules : Rules
  /-- Each feed of each specification, its fact, field and hash projections
  dropped (`Specification.erase`, whose feeds are the specification's,
  `feeds_erase`), with `corr` to each rule's feeds, rule by rule. -/
  specs : List (Specification × List (Specification × List (List Corrs))) := []
  /-- Each specification, its fact, field and hash projections dropped
  (`Specification.erase`), rule by rule, with each descendant of it, each
  descendant of the rule's share specification, and `corr` of the one to the
  other. Neither the correspondences nor what the decision reads of the
  descendants depends on those projections (`correspondences_key`), so a
  specification shares its entry with every other that differs from it only
  there: `admits_erase`'s reads among them. -/
  contents : List (Specification × List (List (Specification × Specification × Corrs))) := []
  /-- `isWellFormedDeep` and `isConnectedDeep` of each user query and key
  specification (the second for a user query, and for the mutant that asks
  it of a key specification). -/
  bounds : List (Specification × Bool × Bool) := []
  /-- How an anonymous reader is read: `named`, or a mutant's. -/
  anonymous : Anonymous := .named
  /-- The code a refusal carries: `byReader`, or a mutant's. -/
  refusal : Refusal := .byReader
  /-- The code a refusal that reads no store carries (the proof's shape):
  `forbidden`, or a mutant's. -/
  shape : Refusal := .forbidden

/-- `corr` of the feed `f` to each rule's feeds, rule by rule. -/
def Prepared.corrsOf (k : Prepared) (f : Specification) : List (List Corrs) :=
  let a := k.corr.prep f
  k.rules.map fun (_, rfs, _) => rfs.map (k.corr.cmp a)

/-- `Rule.contentMatches`' pairs of descendants for the specification `s`, rule by rule. -/
def Prepared.contentsOf (k : Prepared) (s : Specification) : List (List (Specification × Specification × Corrs)) :=
  let ds := s.descendants.map fun d => (d, k.corr.prep d)
  k.rules.map fun (_, _, rds) => ds.flatMap fun (d, a) => rds.map fun (d', b) => (d, d', k.corr.cmp a b)

/-- `k` with the comparison `c`, memoized again for the same specifications:
their feeds' if `feeds`, and their descendants' if `contents`. A mutant of
the fact read asks only the first, and one of the content read only the
second. -/
def Prepared.withCorr (k : Prepared) (c : Corr) (feeds contents : Bool) : Prepared :=
  let k := { k with corr := c, rules := c.rules k.policy k.writings }
  { k with specs := if feeds then k.specs.map (fun (s, fs) => (s, fs.map fun (f, _) => (f, k.corrsOf f))) else [],
           contents := if contents then k.contents.map (fun (s, _) => (s, k.contentsOf s)) else [] }

/-- `P` prepared, with the feeds and descendants of `specs`, and `Proof.bound`
of the user queries and the rules' `keySpec`s. -/
def Prepared.of (P : Policy) (specs : List Specification := []) (memo : Bool := false) : Prepared :=
  let bounds := if memo then
      ((P.rules.filterMap (·.user)) ++ P.rules.flatMap (·.share.descendants.map (·.keySpec))).map fun q =>
        (q, isWellFormedDeep q, isConnectedDeep q && isRootedDeep q)
    else []
  let writings := P.rules.map Rule.connectedWritings
  let k : Prepared := { policy := P, writings, rules := (default : Corr).rules P writings, bounds }
  let erased := (specs.map (·.erase)).eraseDups
  { k with specs := erased.map (fun s => (s, s.feeds.map fun f => (f, k.corrsOf f))),
           contents := erased.map fun s => (s, k.contentsOf s) }

/-- The feeds of `p`, each with its correspondences to each rule's feeds. -/
def Prepared.feeds (k : Prepared) (p : Proof) : List (Proof × List (List Corrs)) :=
  let fs := match k.specs.find? (·.1 == p.spec.erase) with
    | some (_, fs) => fs
    | none => p.spec.feeds.map fun f => (f, k.corrsOf f)
  fs.map fun (f, cs) => (p.feedProof f, cs)

/-- `Proof.bound`; a mutant leaves out the check that the specification is
well formed, or that it is connected and rooted. -/
def Prepared.bound (k : Prepared) (q : Proof) (wellFormed connected : Bool := true) : Bool :=
  let (w, c) := match k.bounds.find? (·.1 == q.spec) with
    | some (_, b) => b
    | none => (isWellFormedDeep q.spec, isConnectedDeep q.spec && isRootedDeep q.spec)
  q.givens.length == q.spec.given.length && (!wellFormed || w) && (!connected || c)

/-- `Rule.contentMatches`, rule by rule, each with the proof's descendant it
comes from. -/
def Prepared.contentMatches (k : Prepared) (p : Proof) : List (Rule × List (Specification × Specification × Env)) :=
  let cs := match k.contents.find? (·.1 == p.spec.erase) with
    | some (_, cs) => cs
    | none => k.contentsOf p.spec
  (k.rules.zip cs).map fun ((R, _, _), ts) =>
    (R, ts.flatMap fun (d, d', γs) => γs.map fun γ => (d, d', assignment γ (d.bindGivens p.givens)))

/-- An anonymous reader is refused 401 by `k`'s mutant before its proof is
checked: every one (`refused`), or one the rules do not let read, as
`admitted` decides (`challengedFirst`). -/
def Prepared.refuses (k : Prepared) (u : Option User) (admitted : Unit → Bool) : Bool :=
  u.isNone && (k.anonymous == .refused || k.anonymous == .challengedFirst && !admitted ())

/-- A refusal by the rules: 401 or 403, as `k`'s mutant answers `u`. -/
def Prepared.refused {α} (k : Prepared) (u : Option User) (unauthenticated forbidden : α)
    (tokenHelps : Bool := true) : α :=
  let unauth := match k.refusal with
    | .byReader => u.isNone && tokenHelps
    | r => r.unauthenticates u
  if unauth then unauthenticated else forbidden

/-- A refusal that reads no store: 403, or 401 as `k`'s mutant answers `u`. -/
def Prepared.misshapen {α} (k : Prepared) (u : Option User) (unauthenticated forbidden : α) : α :=
  if k.shape.unauthenticates u then unauthenticated else forbidden

/-- `Rule.names`; a mutant runs a user query that is not `bound`, or reads
an anonymous reader otherwise (`Anonymous`). -/
def Prepared.names (k : Prepared) (R : Rule) (g : Graph) (u : Option User) (a : Env) (bound : Bool := true) : Bool :=
  let u := match k.anonymous, u with
    | .asUser v, none => some v
    | _, u => u
  R.user.isNone || (u.isNone && k.anonymous == .everyRule) ||
    (R.userProof a).any fun q => (!bound || k.bound q) && u.any (q.confirms g)

/-- jinaga.js's alias (jinaga/jinaga.js#478): a path condition with no roles
that is not its match's first adds no fact, so it is dropped. -/
partial def dropAliases : List Match → List Match :=
  List.map fun
    | .mk u (c :: cs) => .mk u (c :: (cs.filter fun
        | .path pc => !(pc.rolesLeft.isEmpty && pc.rolesRight.isEmpty)
        | .existential .. => true).map fun
          | .existential e ms => .existential e (dropAliases ms)
          | c => c)
    | m => m

/-- Merge labels from outside a level that its matches equate: each becomes
the first outer label of its class, so a pair of givens `x = a, x = b`
binds only `a`, and `x = d, x = e` inside a negative condition becomes a
condition on `d` alone. -/
partial def mergeOuter (outer : List Name) (ms : List Match) : List Match :=
  let eqs := equalities ms
  let ren (z : Name) : Name :=
    if outer.contains z then (outer.find? fun o => (closure eqs z).contains o).getD z else z
  let inner := outer ++ ms.map (·.unknown.name)
  ms.map fun
    | .mk u cs => .mk u (cs.map fun
      | .path pc => .path { pc with labelRight := ren pc.labelRight }
      | .existential e ms' => .existential e (mergeOuter inner ms'))

def JinagaSpec.Specification.mapMatches (f : Specification → List Match → List Match) (s : Specification) : Specification :=
  { s with matchList := f s s.matchList }

/-- A comparison mutant, with no transform. -/
def comparing (c : Compare) : Corr := { cmp := c.cmp }

/-- jinaga.js's `permutationsOf` (jinaga/jinaga.js#477): every assignment of
the givens by type, once some correspondence exists. -/
def everyAssignment : Corr :=
  { cmp := fun s t => if (({} : Compare).cmp s t).isEmpty then [] else bijections s.spec.usedGiven t.spec.usedGiven }

/-- jinaga.js's aliases (jinaga/jinaga.js#478), dropped from a rule as it is
written, before its writings sort its conditions. -/
def jinagaAliases : Corr :=
  { (default : Corr) with pre := (·.mapMatches fun _ => dropAliases),
                          ruleFeeds := fun R _ => Rule.established { R with share := R.share.mapMatches fun _ => dropAliases } }

/-- Two givens a specification equates merged into the first. -/
def mergeGivens : Corr := { (default : Corr) with pre := (·.mapMatches fun s => mergeOuter (s.given.map (·.name))) }

/-- A rule's feeds from the feeds of some of its writings, chosen from the
rule and its connected writings (jinaga-spec#104). -/
def ruleFeedsOf (writings : Rule → List Specification → List Specification) : Corr :=
  { (default : Corr) with ruleFeeds := fun R ws => (writings R ws).flatMap (·.feeds) }

/-- One feed of each class of plain isomorphism (jinaga-spec#134's mutant):
two feeds are one class when some bijection of their givens, whichever of
the rule's givens each is, makes them equivalent (`Specification.equivalent`),
not only the one that pairs each given with itself. -/
def plainIsomorphism (fs : List Specification) : List Specification :=
  (fs.filter (·.canonical)).foldl (fun kept f => if kept.any (·.equivalent f) then kept else kept ++ [f]) []

/-- The order a rule is written in, if it connects every feed; otherwise the
first connected writing. -/
def writtenOrFirst (R : Rule) (ws : List Specification) : List Specification :=
  if R.share.erase.isFeedable then [R.share.erase] else ws.take 1

/-- The facts tupled for `u` on `g` (`Policy.Tupled`), each rule with its
feeds: those of every tuple of a feed of a rule, run with givens under which
the rule names `u`. The assignments tried give each given a fact of `g` of
its type. -/
def tupledBy (rules : List (Rule × List Specification)) (g : Graph) (u : Option User) : List FactId :=
  (rules.flatMap fun (R, feeds) =>
    let envs : List Env := R.share.given.foldr (fun l envs => envs.flatMap fun e =>
      (g.filter (·.type == l.type)).map fun f => e.bind l.name f.id) [fun _ => none]
    (envs.filter fun a => R.user.isNone || (R.userProof a).any fun q => u.any (q.yields g)).flatMap fun a =>
      feeds.flatMap fun f => (f.tuples g a).flatten).eraseDups

/-- Relevant(u, g) (`Policy.Relevant`): the facts tupled for `u`, and their ancestors. -/
def relevantTo (P : Policy) (g : Graph) (u : Option User) : List FactId :=
  closure g (tupledBy (P.rules.map fun R => (R, R.writingFeeds)) g u)

/-! ## Mutants of the distribution rules' check on feeds

`Policy.distributes`, which the fact read and the feed endpoint ask, not the
content read. -/

/-- What a mutant of `Policy.distributes` changes. With no field changed,
`Distribution.distributes` is meant to be `Policy.distributes`.
`lake exe vectors` does not compare the two directly: it compares the
unchanged mutant family's answers on every content vector with the
specification's handlers' (`checkContentCases`). -/
structure Distribution where
  /-- The rule's user query must name the reader. -/
  users : Bool := true
  /-- One rule must cover every feed. -/
  oneRule : Bool := false
  /-- A proof with no feeds is distributed. -/
  vacuous : Bool := false
  /-- One covered feed admits the proof, and serves every feed of it. -/
  someFeed : Bool := false

/-- `Rule.assignments`, from the feed's correspondences to the rule's feeds. -/
def assignmentsOf (cs : List Corrs) (f : Proof) : List Env :=
  cs.flatMap fun c => c.map fun γ => assignment γ (f.spec.bindGivens f.givens)

/-- `Rule.covers`, with the user query `m` makes. -/
def Distribution.covers (m : Distribution) (k : Prepared) (R : Rule) (cs : List Corrs) (u : Option User)
    (f : Proof) (g : Graph) : Bool :=
  (assignmentsOf cs f).any fun a => !m.users || k.names R g u a

/-- Some rule covers the feed `f` of a proof, with its correspondences to each rule's feeds. -/
def Distribution.coversFeed (m : Distribution) (k : Prepared) (g : Graph) (u : Option User) :
    Proof × List (List Corrs) → Bool
  | (f, css) => (k.rules.zip css).any fun ((R, _, _), cs) => m.covers k R cs u f g

def Distribution.distributes (m : Distribution) (k : Prepared) (g : Graph) (u : Option User) (p : Proof) : Bool :=
  match k.feeds p with
  | [] => m.vacuous
  | fs =>
    if m.oneRule then k.rules.zipIdx.any fun ((R, _, _), i) => fs.all fun (f, css) => m.covers k R (css.getD i []) u f g
    else (if m.someFeed then fs.any else fs.all) (m.coversFeed k g u)

/-- `Policy.shares`, the shape test, as the mutant reads it: whether the
proof's feeds (some of them, with `someFeed`; none, with `vacuous`) are each
one with some rule's feed. -/
def Distribution.shares (m : Distribution) (k : Prepared) (p : Proof) : Bool :=
  match k.feeds p with
  | [] => m.vacuous
  | fs => (if m.someFeed then fs.any else fs.all) fun (_, css) => css.any (·.any (!·.isEmpty))

/-- Whether each feed of `p` is served to `u`: some rule covers it, as
`Replicator.feed` asks; with `someFeed`, some rule covers some feed of `p`. -/
def Distribution.serves (m : Distribution) (k : Prepared) (g : Graph) (u : Option User) (p : Proof) : List Bool :=
  let own := (k.feeds p).map (m.coversFeed k g u)
  if m.someFeed then own.map fun _ => own.any id else own

/-- `Policy.distributes`. -/
def Prepared.distributes (k : Prepared) (u : Option User) (p : Proof) (g : Graph) : Bool :=
  ({} : Distribution).distributes k g u p

/-- `Policy.shares`. -/
def Prepared.shares (k : Prepared) (p : Proof) : Bool :=
  ({} : Distribution).shares k p

/-! ## Mutants of the content decision -/

/-- `ms` with every condition but path conditions dropped. -/
def dropConditions (ms : List Match) : List Match :=
  ms.map fun m => .mk m.unknown (m.conditions.filter fun | .path _ => true | _ => false)

/-- `ms` with the conditions inside its conditions dropped. -/
def dropNested (ms : List Match) : List Match :=
  ms.map fun m => .mk m.unknown (m.conditions.map fun
    | .existential e ms' => .existential e (dropConditions ms')
    | c => c)

/-- `d.keySpec`, projecting the givens too. -/
def keySpecWithGivens (d : Specification) : Specification :=
  let cs : List Component := (d.matchList.map (·.unknown.name) ++ d.usedGiven.map (·.name)).map fun n => .fact n n
  { d.keySpec with projection := .composite cs }

/-- What a mutant of `Policy.admits` changes. With no field changed,
`Admission.admits` is meant to be `Policy.admits`: it reads the key proof,
which `keyProof_sound` and `keyProof_complete` prove equal to
`Proof.confirms`. `lake exe vectors` does not compare the two directly: it compares the
unchanged mutant family's answers on every content vector with the
specification's handlers' (`checkContentCases`). -/
structure Admission where
  /-- The rule must name the reader. -/
  users : Bool := true
  /-- The rule's user query must be bound. -/
  userBound : Bool := true
  /-- The rule's solution must bind the key. -/
  key : Bool := true
  /-- The store must hold the givens the rule's descendant uses. -/
  held : Bool := true
  /-- The rule descendant's key specification must be well formed. -/
  keyWellFormed : Bool := true
  /-- The rule descendant's key specification must be connected
  (`isConnectedDeep`), its feeds cut in the order its matches are written:
  the decision before 2026-12-04. -/
  keyConnected : Bool := false
  /-- What the key check runs of the rule's descendant. -/
  keySpec : Specification → Specification := Specification.keySpec
  /-- Every descendant of the proof is matched, not only the specification itself. -/
  children : Bool := true
  /-- The naming and the key may come from different matches. -/
  split : Bool := false
  /-- The key is checked with the reader's own proof, at the labels it projects. -/
  ownProof : Bool := false
  /-- The decision is by feeds: the rules distribute the proof, and the proof
  yields the key (jinaga-spec#82). -/
  byFeeds : Bool := false

def Admission.admits (m : Admission) (k : Prepared) (g : Graph) (u : Option User) (key : FactId) (p : Proof) : Bool :=
  if m.byFeeds then k.distributes u p g && p.confirms g key else
  let ms := (k.contentMatches p).flatMap fun (R, ts) =>
    (ts.filter fun (d, _, _) => m.children || d.matchList.length == p.spec.matchList.length).map fun (_, d', a) =>
      (R, d', a)
  let names (R : Rule) (a : Env) : Bool := !m.users || k.names R g u a m.userBound
  -- `d.keyProof a` bound and confirming the key, read as `keyProof_sound`
  -- and `keyProof_complete` prove it: the givens held, and a solution binding
  -- a projected label to the key. Pinning each unknown in turn, as
  -- `Proof.confirms` does, dominated the check's time.
  let binds (d : Specification) (a : Env) : Bool := !m.key ||
    if m.ownProof then p.confirms g key
    else
      let q := m.keySpec d
      ((d.usedGiven.mapM fun l => a l.name).any fun givens =>
          k.bound { spec := d.keySpec, givens } m.keyWellFormed m.keyConnected) &&
        (!m.held || d.usedGiven.all (g.has a)) &&
        (evalMatches g a q.matchList).any fun σ => q.projection.labels.any (σ · == some key)
  if m.split then ms.any (fun (R, _, a) => names R a) && ms.any fun (_, d, a) => binds d a
  else ms.any fun (R, d, a) => names R a && binds d a

/-- `Policy.matches`, the shape test, as the mutant reads it: some rule
matches a descendant it compares (`byFeeds`: `Policy.shares`). -/
def Admission.matches (m : Admission) (k : Prepared) (p : Proof) : Bool :=
  if m.byFeeds then k.shares p
  else (k.contentMatches p).any fun (_, ts) =>
    ts.any fun (d, _, _) => m.children || d.matchList.length == p.spec.matchList.length

/-- `Policy.admits`. -/
def Prepared.admits (k : Prepared) (g : Graph) (u : Option User) (key : FactId) (p : Proof) : Bool :=
  ({} : Admission).admits k g u key p

/-- `Policy.matches`. -/
def Prepared.matches (k : Prepared) (p : Proof) : Bool :=
  ({} : Admission).matches k p

/-- `Policy.matchesNamed`: some rule with a user query matches the proof. -/
def Prepared.matchesNamed (k : Prepared) (p : Proof) : Bool :=
  (k.contentMatches p).any fun (R, ts) => R.user.isSome && !ts.isEmpty

/-- `Policy.reactive`; the mutant `held` lets an anonymous reader be Reactive. -/
def Prepared.reactive (k : Prepared) (u : Option User) (p : Proof) (g : Graph) : Bool :=
  let ms := k.contentMatches p
  (u.isSome || k.anonymous == .held) && ms.any (!·.2.isEmpty) && !ms.any fun (R, ts) => ts.any fun (_, _, a) => k.names R g u a

/-- `Policy.userProofs`. -/
def Prepared.userProofs (k : Prepared) (p : Proof) : List Proof :=
  (k.contentMatches p).flatMap fun (R, ts) => ts.filterMap fun (_, _, a) => R.userProof a

/-- `Policy.keyProofs`. -/
def Prepared.keyProofs (k : Prepared) (p : Proof) : List Proof :=
  (k.contentMatches p).flatMap fun (_, ts) => ts.filterMap fun (_, d, a) => d.keyProof a

/-- `Policy.wakes`. -/
def Prepared.wakes (k : Prepared) (g : Graph) (B : List Fact) (h : Held) : Bool :=
  (k.keyProofs h.proof).any (·.mayChange g B h.key) || (k.userProofs h.proof).any fun q => h.user.any (q.mayChange g B)

/-- What a mutant changes. With no field changed, `readWith`, `writeWith` and
`stepWith` are `Replicator.read`, `Replicator.write` and `Replicator.step`, which `lake exe
vectors` confirms on every content vector. The specification's own handlers stay unparameterized. -/
structure Mutant where
  /-- Which proofs a read accepts (RR-1); `none` is `Proof.bound`. -/
  bound : Option (Proof → Bool) := none
  /-- How a read finds the object for a key. -/
  lookup : Policy → Replicator → FactId → Option Bytes := fun _ r k => r.objects.lookup k
  /-- Whether the rules let a reader have the key's content (RR-3, RR-4). -/
  admits : Prepared → Graph → Option User → FactId → Proof → Bool := fun k g u key p => k.admits g u key p
  /-- Whether some rule matches the proof: the shape test, which reads no store. -/
  shaped : Prepared → Proof → Bool := Prepared.matches
  /-- Whether a token could help an anonymous reader the rules refuse. -/
  tokenHelps : Prepared → Proof → Bool := Prepared.matchesNamed
  /-- The correspondences the decision compares with, once per history (`Prepared.withCorr`). -/
  corr : Option Corr := none
  /-- How an anonymous reader is read. -/
  anonymous : Anonymous := .named
  /-- The code a refusal carries. -/
  refusal : Refusal := .byReader
  /-- The code a refusal that reads no store carries. -/
  shape : Refusal := .forbidden
  /-- Answer 404 before checking the proof. -/
  existenceFirst : Bool := false
  /-- Whether the writer may create the fact. -/
  mayCreate : Policy → User → Graph → Fact → Bool := Policy.mayCreate
  /-- Compare the uploaded bytes with the content hash. -/
  checkHash : Bool := true
  /-- Compare the bytes with the content hash before checking the constraints. -/
  hashFirst : Bool := false
  /-- Answer a repeat upload (RW-8) before checking the writer. -/
  repeatFirst : Bool := false
  /-- Bytes that do not match take the stored bytes of the same hash instead. -/
  hashShortcut : Bool := false
  /-- A save stores a batch only if it is fresh. -/
  checkFresh : Bool := true
  /-- A save stores a batch only if the store and the batch hold every
  predecessor it names. -/
  checkClosed : Bool := true
  /-- A save stores a batch only if it gives no id to two different facts. -/
  checkIdsUnique : Bool := true

/-- `k` with `m`'s correspondences. -/
def Mutant.prepare (m : Mutant) (k : Prepared) : Prepared :=
  let k := { k with anonymous := m.anonymous, refusal := m.refusal, shape := m.shape }
  match m.corr with
  | some c => k.withCorr c (feeds := false) (contents := true)
  | none => k

/-- `Replicator.read`, with the rules `m` changes. The decision reads only the
fact store (its fields take a `Graph`), so a caller that asks the same read
of several states with one store may pass it as `decided`. -/
def readWith (m : Mutant) (P : Policy) (r : Replicator) (user : Option User) (key : FactId) (p : Proof)
    (decided : Option Bool := none) (k : Prepared := .of P) : Response :=
  let admitted := fun (_ : Unit) => decided.getD (m.admits k r.store user key p)
  if k.refuses user admitted then .unauthenticated
  else if !(m.bound.getD Proof.bound) p then .badRequest
  else if m.existenceFirst && (m.lookup P r key).isNone then .notUploaded
  else if !m.shaped k p then k.misshapen user .unauthenticated .forbidden
  else if !admitted () then k.refused user .unauthenticated .forbidden (m.tokenHelps k p)
  else match m.lookup P r key with
    | none => .notUploaded
    | some o => .ok o

def writeWith (m : Mutant) (P : Policy) (r : Replicator) (user : Option User) (key : FactId) (o : Bytes) :
    Replicator × Response :=
  match user with
  | none => (r, .unauthenticated)
  | some u =>
    match r.store.factOf key with
    | none => (r, .factMissing)
    | some f =>
      if m.repeatFirst && (r.objects.lookup key).isSome then (r, .alreadyStored)
      else if !m.mayCreate P u r.store f then (r, .forbidden)
      else match P.contentHash f with
      | none => (r, .unprocessable)
      | some h =>
        if !m.hashFirst && !P.fits f o then (r, .tooLarge) else
        let known := if m.hashShortcut then (r.objects.find? fun (_, b) => P.hash b == h).map (·.2) else none
        let o := if P.hash o != h then known.getD o else o
        if m.checkHash && P.hash o != h then (r, .unprocessable)
        else if m.hashFirst && !P.fits f o then (r, .tooLarge)
        else match r.objects.lookup key with
          | some _ => (r, .alreadyStored)
          | none => ({ r with objects := (key, o) :: r.objects }, .stored)

def stepWith (m : Mutant) (P : Policy) (r : Replicator) : Event → Replicator
  | .save B =>
    if (!m.checkFresh || isFresh r.store B) && (!m.checkClosed || isClosed r.store B) &&
        (!m.checkIdsUnique || isIdsUnique B) then
      { r with store := r.store ++ B }
    else r
  | .write u key o => (writeWith m P r u key o).1

/-- The spoof: any object stored under a key whose fact has the same content
hash. -/
def byContentHash (P : Policy) (r : Replicator) (k : FactId) : Option Bytes :=
  match (r.store.factOf k).bind P.contentHash with
  | none => none
  | some h => (r.objects.find? fun (k', _) => (r.store.factOf k').bind P.contentHash == some h).map (·.2)

/-- Mutants of the content decision. -/
def admissionMutants : List (String × Admission) := [
  ("read_returned: skip the user query", { users := false }),
  ("read_returned: no check that the rule's solution binds the key", { key := false }),
  ("read_returned: decide by feeds, and the key's place in the proof's results", { byFeeds := true }),
  ("read_returned: name the reader and bind the key through different matches", { split := true }),
  ("read_returned: bind the key to a given too", { keySpec := keySpecWithGivens }),
  ("read_returned: drop the rule's conditions when binding the key",
    { keySpec := fun d => (d.mapMatches fun _ => dropConditions).keySpec }),
  ("read_admitted: drop the conditions inside the rule's conditions when binding the key",
    { keySpec := fun d => (d.mapMatches fun _ => dropNested).keySpec }),
  ("read_admitted: match the proof's specification only, not its child specifications", { children := false }),
  ("admits_erase: check the key at the labels the proof projects", { ownProof := true }),
  ("admits_iff: skip the check that the rule's givens are held", { held := false }),
  ("admits_iff: run a rule's user query without checking it is bound", { userBound := false }),
  ("admits_iff: run a rule's key specification without checking it is well formed", { keyWellFormed := false }),
  ("returns_indistinguishable: refuse a rule's key specification whose feeds, in the order written, are not joined",
    { keyConnected := true })
]

/-- Mutants of the correspondence. Those labelled `admits_iff:` change which
specifications match, or under which assignment, but each admits only what
some rule's own specification returns, under some assignment that names the
reader: `read_returned` allows them, and `admits_iff` does not, since the
assignment is not one a correspondence fixes (`Rule.Assigns`). -/
def corrMutants : List (String × Corr) := [
  ("admits_iff: match a rule specification that contains the proof's", comparing { within := true }),
  ("admits_iff: ignore not-exists conditions", comparing { conds := false }),
  ("admits_iff: take the conditions' keys without the conditions inside them", comparing { nested := false }),
  ("admits_iff: ignore the facts of the tuple merged into givens", comparing { typed := false }),
  ("read_admitted: compare the conditions' keys as a list, in the order written", comparing { ordered := true }),
  ("admits_iff: try every type-matching assignment of the givens", everyAssignment),
  ("admits_iff: drop a zero-role path condition on a known unknown", jinagaAliases),
  ("read_admitted: merge two givens the matches equate, binding the first", mergeGivens),
  ("read_admitted: take only the first correspondence", { cmp := fun s t => (({} : Compare).cmp s t).take 1 })
]

def mutants : List (String × Mutant) :=
  admissionMutants.map (fun (label, a) => (label, { admits := a.admits, shaped := a.matches })) ++
  corrMutants.map (fun (label, c) => (label, { corr := some c })) ++ [
  ("read_returned: admit every read", { admits := fun _ _ _ _ _ => true, shaped := fun _ _ => true }),
  ("admits_local: refuse the content of a fact a `Tombstone` names",
    { admits := fun k g u key p => k.admits g u key p &&
        !g.any fun x => x.type == "Tombstone" && x.predecessors.any (·.2 == key) }),
  ("admits_local: refuse every reader while another user's membership is removed",
    { admits := fun k g u key p => k.admits g u key p &&
        !g.any fun x => x.type == "Removal" && x.predecessors.any fun (_, m) =>
          (g.factOf m).any fun f => f.predecessors.lookup "user" != u }),
  ("RR-1: check only the top-level specification",
    { bound := some fun p => p.givens.length == p.spec.given.length && isWellFormed p.spec }),
  ("RR-1: skip the connectedness check",
    { bound := some fun p => p.givens.length == p.spec.given.length && isWellFormedDeep p.spec && isRootedDeep p.spec }),
  ("RR-1: skip the check that every match has a path condition",
    { bound := some fun p => p.givens.length == p.spec.given.length && isWellFormedDeep p.spec && isConnectedDeep p.spec }),
  ("SEC-2: store bytes without hashing them", { checkHash := false }),
  ("SEC-3: authorize the fact's presence, not the writer", { mayCreate := fun _ _ _ _ => true }),
  ("SEC-3: map a key to stored bytes of the same hash", { hashShortcut := true }),
  ("SEC-4: look an object up by its content hash", { lookup := byContentHash }),
  ("SEC-5: answer 404 before checking the proof", { existenceFirst := true }),
  ("SEC-5: answer a repeat upload before checking the writer", { repeatFirst := true }),
  ("write_tooLarge: check the hash before the constraints", { hashFirst := true }),
  ("save_fresh: store a batch without checking it is fresh", { checkFresh := false }),
  ("run_closed: store a batch that names a predecessor not stored", { checkClosed := false }),
  ("run_idsUnique: store a batch that gives one id to two facts", { checkIdsUnique := false }),
  ("read_returned: a rule with a user query names an anonymous reader", { anonymous := .everyRule }),
  ("read_returned: read an anonymous reader as Alice", { anonymous := .asUser 100 }),
  ("read_admitted: refuse every anonymous read 401", { anonymous := .refused }),
  ("read_unauthenticated: refuse an anonymous read 403", { refusal := .forbidden }),
  ("read_forbidden: refuse a user 401", { refusal := .unauthenticated }),
  ("read_forbidden: refuse an anonymous read no rule matches 401", { shape := .byReader }),
  ("read_forbidden: refuse every anonymous read the rules do not admit 401", { tokenHelps := fun _ _ => true }),
  ("RR-1: refuse an anonymous read the rules do not admit 401 before checking the proof",
    { anonymous := .challengedFirst })
]


/-! ## Mutants of the fact read

One fact read handler (`Replicator.readFacts`, `FactRead.lean`),
parameterized over the distribution check (`Distribution`, and the
correspondence mutants), and over the structural check on the projected
labels. With no field changed, `readFactsWith` is `Replicator.readFacts`,
which `lake exe vectors` confirms on every fact read vector. -/

/-- The labels whose facts a projection names as facts, ignoring fields and
hashes. -/
def factLabels : Projection → List Name
  | .fact l => [l]
  | .composite cs => cs.filterMap fun | .fact _ l => some l | _ => none

/-- What a mutant of `Specification.projectsOutputs` changes. -/
structure Outputs where
  /-- The specifications checked: every descendant, or fewer. -/
  descendants : Specification → List Specification := Specification.descendants
  /-- The labels a descendant's projection names. -/
  labels : Projection → List Name := Projection.labels
  /-- Whether a label is an input. -/
  isInput : Specification → Name → Bool := Specification.isInput
  /-- An input label needs a label that is not one, projected beside it. -/
  witness : Bool := true
  /-- That label must reach it (`Specification.reaches`). -/
  reach : Bool := true

def Outputs.check (o : Outputs) (s : Specification) : Bool :=
  (o.descendants s).all fun d => (o.labels d.projection).all fun l =>
    !o.isInput d l || !o.witness || (o.labels d.projection).any fun m => !o.isInput d m && (!o.reach || d.reaches m l)

structure FactMutant where
  /-- Whether the distribution rules let a reader run the proof, and serve each of its feeds. -/
  distribution : Distribution := {}
  /-- The correspondences the decision compares with, once per history (`Prepared.withCorr`). -/
  corr : Option Corr := none
  /-- The structural check on the projected labels. -/
  outputs : Outputs := {}
  /-- The shape check asks `Policy.shares`, as well as `projectsOutputs`. -/
  checkShares : Bool := true
  /-- How an anonymous reader is read. -/
  anonymous : Anonymous := .named
  /-- The code a refusal carries, by the fact read and the feed endpoint. -/
  refusal : Refusal := .byReader
  /-- The code a refusal that reads no store carries. -/
  shape : Refusal := .forbidden
  /-- Whether a reader may load what a page served to the recorded reader
  named: the same reader (`Replicator.load`), or a mutant's. -/
  loads : Option User → Option User → Bool := (· == ·)

def FactMutant.prepare (m : FactMutant) (k : Prepared) : Prepared :=
  let k := { k with anonymous := m.anonymous, refusal := m.refusal, shape := m.shape }
  match m.corr with
  | some c => k.withCorr c (feeds := true) (contents := false)
  | none => k

/-- `Replicator.readFacts`, with the checks `m` makes. -/
def readFactsWith (m : FactMutant) (k : Prepared) (r : Replicator) (user : Option User) (p : Proof)
    (bound : Proof → Bool := Proof.bound) : ReadResponse :=
  let admitted := fun (_ : Unit) => m.distribution.distributes k r.store user p
  if k.refuses user admitted then .unauthenticated
  else if !bound p then .badRequest
  else if !((!m.checkShares || m.distribution.shares k p) && m.outputs.check p.spec) then
    k.misshapen user .unauthenticated .forbidden
  else if !admitted () then k.refused user .unauthenticated .forbidden
  else .results (p.spec.readsOf r.store (p.spec.bindGivens p.givens))

/-- `Replicator.load`, with the records `m` lets a reader load. -/
def loadWith (m : FactMutant) (r : Replicator) (served : Served) (u : Option User) (ids : List FactId) : List Fact :=
  let reach := r.store.ancestorsOf ((served.filter (m.loads ·.1 u)).map (·.2))
  r.store.filter fun x => ids.contains x.id && reach.contains x.id

/-- A fact read's answer, comparable: the status, and the results as sets at
every depth (`Result.key`). -/
def JinagaSpec.ReadResponse.key : ReadResponse → Nat × List String
  | .results rs => (200, ((rs.map Result.key).eraseDups.mergeSort (· ≤ ·)))
  | .badRequest => (400, [])
  | .unauthenticated => (401, [])
  | .forbidden => (403, [])

def factMutants : List (String × FactMutant) := [
  ("readFacts_feedless: admit a proof with no feeds",
    { distribution := { vacuous := true } }),
  ("readFacts_authorized: admit a projected input when any projected label is not one",
    { outputs := { reach := false } }),
  ("readFacts_authorized: decide whether a label is an input by its name",
    { outputs := { isInput := fun d l => d.given.any (·.name == l) } }),
  ("readFacts_authorized: cover a feed by a rule feed that contains it",
    { corr := some (comparing { within := true }) }),
  ("readFacts_authorized: return every projected fact", { outputs := { witness := false } }),
  ("readFacts_bound: ask one rule to cover every feed",
    { distribution := { oneRule := true } }),
  ("readFacts_authorized: skip the user query", { distribution := { users := false } }),
  ("readFacts_authorized: admit when some feed is covered", { distribution := { someFeed := true } }),
  ("readFacts_authorized: ignore fields and hashes", { outputs := { labels := factLabels } }),
  ("readFacts_authorized: check the top-level specification only", { outputs := { descendants := fun s => [s] } }),
  ("readFacts_authorized: try every type-matching assignment of the givens",
    { corr := some everyAssignment }),
  ("readFacts_authorized: drop a zero-role path condition on a known unknown",
    { corr := some jinagaAliases }),
  ("readFacts_bound: merge two givens the matches equate, binding the first",
    { corr := some mergeGivens }),
  ("readFacts_bound: build a rule's feeds in the order it is written",
    { corr := some (ruleFeedsOf fun R _ => [R.share]) }),
  ("readFacts_bound: build a rule's feeds in the order it is written if that connects them, else in the first connected order",
    { corr := some (ruleFeedsOf writtenOrFirst) }),
  ("readFacts_bound: build a rule's feeds in one connected order, the first of its normal form",
    { corr := some (ruleFeedsOf fun _ ws => ws.take 1) }),
  ("readFacts_bound: keep one rule feed of each isomorphism class, ignoring which of the rule's givens each given is",
    { corr := some { (default : Corr) with ruleFeeds := fun _ ws => plainIsomorphism (ws.flatMap (·.feeds)) } }),
  ("readFacts_bound: take only the first correspondence",
    { corr := some { cmp := fun s t => (({} : Compare).cmp s t).take 1 } }),
  ("readFacts_authorized: a rule with a user query names an anonymous reader", { anonymous := .everyRule }),
  ("readFacts_authorized: read an anonymous reader as Alice", { anonymous := .asUser 100 }),
  ("readFacts_bound: refuse every anonymous read 401", { anonymous := .refused }),
  ("readFacts_unauthenticated: refuse an anonymous reader 403", { refusal := .forbidden }),
  ("readFacts_forbidden: refuse a user 401", { refusal := .unauthenticated }),
  ("readFacts_final: refuse an anonymous reader 401 a proof projectsOutputs or Policy.shares refuses",
    { shape := .byReader }),
  ("readFacts_final: refuse an anonymous reader 401 a proof Policy.shares refuses", { checkShares := false }),
  ("readFacts_bound: refuse an anonymous reader the rules do not let read 401 before checking the proof",
    { anonymous := .challengedFirst }),
  ("load_served: let every user load a page served to an anonymous reader",
    { loads := fun recorded u => recorded == u || recorded.isNone }),
  ("load_served: let an anonymous reader load every page", { loads := fun recorded u => recorded == u || u.isNone })
]


/-! ## Mutants of the cache

One cached replicator, parameterized over how a save invalidates
(`ContentCache.lean`). With no field changed, `cachedStepWith` is
`Cached.step` and `candidatesWith` is `candidates`, which `lake exe vectors`
confirms on every content vector, with `bound` a memo of `Proof.bound`. Each mutant
is a way to invalidate too little. -/

/-- A batch's candidates (`candidates`, `Reorder.lean`), parameterized over the
inverses, whether a given arriving in the batch counts, and the graph each
fact's inverses read. -/
def candidatesWith (inv : Specification → List Specification) (arrival : Bool)
    (graph : Graph → List Fact → Fact → Graph) (s : Specification) (env : Env) (g : Graph) (B : List Fact) :
    List Row :=
  let inverses := (inv s).map reorderOrSelf
  B.flatMap fun f =>
    let new := graph g B f
    if arrival && s.given.any (env ·.name == some f.id) then s.read new env
    else inverses.flatMap (·.evaluate new (pinEnv s env f))

structure CacheMutant where
  /-- Which proofs a read accepts (RR-1); `none` is `Proof.bound`. -/
  bound : Option (Proof → Bool) := none
  inverses : Specification → List Specification := JinagaSpec.inverses
  /-- A given arriving in the batch makes every result a candidate. -/
  arrival : Bool := true
  /-- The graph a fact's inverses read: the store and the whole batch. -/
  graph : Graph → List Fact → Fact → Graph := fun g B _ => g ++ B
  /-- The user queries are checked (`Policy.userProofs`). -/
  rules : Bool := true
  /-- The rules' own specifications are checked for the key (`Policy.keyProofs`). -/
  keys : Bool := true
  /-- The reader's proof is checked for the key instead. -/
  ownProof : Bool := false
  /-- An entry the rules refused is invalidated too. -/
  refused : Bool := true
  /-- Any fact may invalidate, not only one of the content fact's type. -/
  anyType : Bool := true

def CacheMutant.mayChange (m : CacheMutant) (p : Proof) (g : Graph) (B : List Fact) (k : FactId) : Bool :=
  p.spec.descendants.any fun d =>
    (candidatesWith m.inverses m.arrival m.graph d (d.bindGivens p.givens) g B).any (·.contains (some k))

def CacheMutant.invalidates (m : CacheMutant) (k : Prepared) (g : Graph) (B : List Fact) (e : Entry) : Bool :=
  (m.refused || e.admitted) &&
    (m.anyType || B.any fun f => ((g ++ B).factOf e.key).any (·.type == f.type)) &&
    (m.ownProof && m.mayChange e.proof g B e.key || m.keys && (k.keyProofs e.proof).any (m.mayChange · g B e.key) ||
      m.rules && (k.userProofs e.proof).any fun q => e.user.any (m.mayChange q g B))

/-- `Cached.admits`, with `k` for `P`. -/
def cachedAdmits (k : Prepared) (c : Cached) (u : Option User) (key : FactId) (p : Proof) : Cached × Bool :=
  match c.cache.find? fun e => e.user == u && e.key == key && e.proof.beq p with
  | some e => (c, e.admitted)
  | none =>
    let a := k.admits c.replicator.store u key p
    ({ c with cache := { user := u, proof := p, key, admitted := a } :: c.cache }, a)

/-- `Cached.read`, with `m.bound` for `Proof.bound`. -/
def cachedReadWith (m : CacheMutant) (k : Prepared) (c : Cached) (user : Option User) (key : FactId) (p : Proof) :
    Cached × Response :=
  if !(m.bound.getD Proof.bound) p then (c, .badRequest)
  else if !k.matches p then (c, .forbidden)
  else
    let (c, a) := cachedAdmits k c user key p
    (c, if !a then .refused user (k.matchesNamed p)
      else match c.replicator.objects.lookup key with
        | none => .notUploaded
        | some o => .ok o)

def cachedStepWith (m : CacheMutant) (k : Prepared) (c : Cached) : Request → Cached
  | .event (.save B) =>
    if c.replicator.store.accepts B then
      { replicator := c.replicator.step k.policy (.save B), cache := c.cache.filter (!m.invalidates k c.replicator.store B ·) }
    else c
  | .read u key p => (cachedReadWith m k c u key p).1
  | q => c.step k.policy q

def cacheMutants : List (String × CacheMutant) := [
  ("cached_read: invalidate only on a fact of the content fact's type", { anyType := false }),
  ("cached_read: ignore a given arriving in the batch", { arrival := false }),
  ("cached_read: read each fact of a batch alone", { graph := fun g _ f => g ++ [f] }),
  ("cached_read: never invalidate on a revocation", { inverses := inversesFor true }),
  ("cached_read: keep the entries the rules refused", { refused := false }),
  ("cached_read: never invalidate on a user query", { rules := false }),
  ("cached_read: invalidate on the reader's proof, not the rules' specifications", { keys := false, ownProof := true })
]


/-! ## Mutants of the hold

One holding read endpoint, parameterized over how it holds, wakes, answers and
times out (`ContentHold.lean`). Each held read keeps the object stored under
its key when it was held, which only the mutant that answers with it reads.
With no field changed, `holdStepWith` is `Holding.step`, which
`lake exe vectors` confirms on every content vector, with `bound` a memo of
`Proof.bound`. -/

/-- `Policy.holds`, with `bound` for `Proof.bound`. -/
def holdsWith (bound : Proof → Bool) (k : Prepared) (g : Graph) (u : Option User) (p : Proof) : Bool :=
  bound p && k.reactive u p g

structure HoldMutant where
  /-- Which proofs a read accepts (RR-1); `none` is `Proof.bound`. -/
  bound : Option (Proof → Bool) := none
  /-- Whether a read is held, given which proofs a read accepts. -/
  holds : (Proof → Bool) → Prepared → Replicator → Option User → FactId → Proof → Bool :=
    fun b k r u _ p => holdsWith b k r.store u p
  /-- Which held reads an accepted save wakes. -/
  wakes : Prepared → Graph → List Fact → Held → Bool := Prepared.wakes
  /-- Answer a woken read with the object stored when it was held. -/
  atStart : Bool := false
  /-- The deadline's tick answers 409, and a hold for no ticks at once. -/
  expires : Bool := true
  /-- How an anonymous reader is read. -/
  anonymous : Anonymous := .named

structure MHolding where
  replicator : Replicator
  held : List (Held × Option Bytes)
  now : Nat
  count : Nat

def MHolding.empty : MHolding := { replicator := .empty, held := [], now := 0, count := 0 }

/-- `Replicator.read`, with `m.bound` for `Proof.bound`. -/
def HoldMutant.read (m : HoldMutant) (k : Prepared) (r : Replicator) (user : Option User) (key : FactId) (p : Proof) :
    Response :=
  readWith { bound := m.bound } k.policy r user key p (k := k)

def HoldMutant.answer (m : HoldMutant) (k : Prepared) (r : Replicator) (x : Held) (start : Option Bytes) :
    Response :=
  match m.read k r x.user x.key x.proof, m.atStart, start with
  | .ok _, true, some o | .notUploaded, true, some o => .ok o
  | .ok _, true, none | .notUploaded, true, none => .notUploaded
  | resp, _, _ => resp

def holdStepWith (m : HoldMutant) (k : Prepared) (h : MHolding) (q : Request) : MHolding × List (Held × Response) :=
  let k := { k with anonymous := m.anonymous }
  let h' := { h with count := h.count + 1 }
  let holds := m.holds (m.bound.getD Proof.bound) k
  match q with
  | .event (.save B) =>
    let r := h.replicator.step k.policy (.save B)
    if h.replicator.store.accepts B then
      let (answered, held) := h.held.partition fun (x, _) =>
        m.wakes k h.replicator.store B x && !holds r x.user x.key x.proof
      ({ h' with replicator := r, held }, answered.map fun (x, start) => (x, m.answer k r x start))
    else ({ h' with replicator := r }, [])
  | .event e => ({ h' with replicator := h.replicator.step k.policy e }, [])
  | .read .. => (h', [])
  | .hold user key p ticks =>
    let x : Held := { id := h.count, user, key, proof := p, deadline := h.now + ticks }
    if !holds h.replicator user key p then (h', [(x, m.read k h.replicator user key p)])
    else if m.expires && ticks == 0 then (h', [(x, .undecided)])
    else ({ h' with held := h.held ++ [(x, h.replicator.objects.lookup key)] }, [])
  | .tick =>
    let (expired, held) := h.held.partition fun (x, _) => m.expires && x.deadline ≤ h.now + 1
    ({ h' with held, now := h.now + 1 }, expired.map fun (x, _) => (x, .undecided))

def holdMutants : List (String × HoldMutant) := [
  ("held_not_forbidden: answer 403 while Reactive", { holds := fun _ _ _ _ _ _ => false }),
  ("held_noninterference: decide the hold by reading objects",
    { holds := fun b k r u key p => holdsWith b k r.store u p && (r.objects.lookup key).isSome }),
  ("held_live: wake only on saves of the content fact's type",
    { wakes := fun _ g B x => B.any fun f => ((g ++ B).factOf x.key).any (·.type == f.type) }),
  ("held_live: look up the object when the hold starts", { atStart := true }),
  ("held_expires: never time out", { expires := false }),
  ("Holding.run_valid: hold an anonymous read that only a rule with a user query matches", { anonymous := .held })
]


/-! ## Mutants of the feed endpoint's streams (jinaga-spec#102)

One streaming endpoint, parameterized over which saved batches wake a stream
and whether a woken page is checked (`Wake.lean`). With no field changed,
`streamStepWith` is `Streams.step`, which `lake exe vectors` confirms on
every stream vector. A mutant labelled `stream_`
breaks the statement it names; the others wake too often, or trust what no
theorem covers, and only a vector tells them apart. -/

/-- A feed's answer, comparable: its tuples as a set. -/
def JinagaSpec.FeedResponse.key : FeedResponse → FeedResponse
  | .page ts => .page (ts.eraseDups.mergeSort (· ≤ ·))
  | resp => resp

/-- `Policy.feedUserProofs`, from the feed's correspondences to each rule's feeds. -/
def Prepared.feedUserProofs (k : Prepared) (f : Proof) (css : List (List Corrs)) : List Proof :=
  (k.rules.zip css).flatMap fun ((R, _, _), cs) => (assignmentsOf cs f).filterMap R.userProof

/-- `corrsOf` the feed `f`, memoized if it is a feed of one of `k`'s specifications. -/
def Prepared.feedCorrs (k : Prepared) (f : Specification) : List (List Corrs) :=
  ((k.specs.findSome? fun (_, fs) => fs.find? (·.1 == f)).map (·.2)).getD (k.corrsOf f)

/-- `Replicator.feed`, from the feed's correspondences to each rule's feeds;
without `check`, the tuples whoever asks; without `badRequest`, a feed that
is not bound answered as one that is. -/
def Prepared.feed (k : Prepared) (r : Replicator) (u : Option User) (f : Proof) (css : List (List Corrs))
    (check badRequest : Bool := true) : FeedResponse :=
  let covered := fun (_ : Unit) => ({} : Distribution).coversFeed k r.store u (f, css)
  if k.refuses u covered then .unauthenticated
  else if badRequest && !k.bound f then .badRequest
  else if check && !css.any (·.any (!·.isEmpty)) then k.misshapen u .unauthenticated .forbidden
  else if !check || covered () then .page (f.spec.tuples r.store (f.spec.bindGivens f.givens))
  else k.refused u .unauthenticated .forbidden

structure StreamMutant where
  /-- A given of the feed arriving in the batch wakes the stream. -/
  anchor : Bool := true
  /-- A candidate of the feed's own inverses wakes it. -/
  own : Bool := true
  /-- Only a stream of a bound feed wakes. -/
  gate : Bool := true
  /-- A candidate of the user query of a rule whose feeds correspond wakes it. -/
  users : Bool := true
  /-- The user queries' inverses: for gained and lost results. -/
  userInverses : Specification → List Specification := inverses
  /-- Only a user query's candidate row naming the reader wakes it. -/
  reader : Bool := true
  /-- Every accepted batch wakes it. -/
  every : Bool := false
  /-- A woken page is checked, as `Replicator.feed` checks it. -/
  check : Bool := true
  /-- A feed that is not bound is answered 400, as `Replicator.feed` answers it. -/
  badRequest : Bool := true
  /-- The comparison the wake-up's user queries are found with, if not the
  decision's (`Policy.feedUserProofs` iterates `Rule.covers`' assignments). -/
  wakeCorr : Option Corr := none
  /-- How an anonymous reader is read. -/
  anonymous : Anonymous := .named
  /-- The code a refusal carries. -/
  refusal : Refusal := .byReader
  /-- The code a refusal that reads no store carries. -/
  shape : Refusal := .forbidden

/-- `Policy.wakesFeed`, with the wake-ups `m` makes. -/
def StreamMutant.wakes (m : StreamMutant) (k : Prepared) (g : Graph) (B : List Fact) (u : Option User) (f : Proof)
    (css : List (List Corrs)) : Bool :=
  let s := f.spec.tupleSpec
  let env := f.spec.bindGivens f.givens
  let (k, css) := match m.wakeCorr with
    | some c => let k := k.withCorr c false false; (k, k.corrsOf f.spec)
    | none => (k, css)
  (!m.gate || k.bound f) && (m.every || (m.anchor && B.any fun b => s.given.any (env ·.name == some b.id)) ||
    (m.own && !(candidates s env g B).isEmpty) ||
    (m.users && (k.feedUserProofs f css).any fun q => q.spec.descendants.any fun d =>
      (candidatesWith m.userInverses true (fun g B _ => g ++ B) d (d.bindGivens q.givens) g B).any fun row =>
        !m.reader || u.any (row.contains ∘ some)))

/-- `Streams`, each open stream with its feed's correspondences to each rule's feeds. -/
structure MStreams where
  replicator : Replicator
  subs : List (Subscription × List (List Corrs)) := []
  count : Nat := 0

/-- `Streams.step`, with the wake-ups and the check `m` makes. -/
def streamStepWith (m : StreamMutant) (k : Prepared) (s : MStreams) :
    StreamRequest → MStreams × List (Nat × FeedResponse) :=
  let k := { k with anonymous := m.anonymous, refusal := m.refusal, shape := m.shape }
  fun
  | .event (.save B) =>
    let r := s.replicator.step k.policy (.save B)
    if s.replicator.store.accepts B then
      let woken := fun ((x, css) : Subscription × List (List Corrs)) => m.wakes k s.replicator.store B x.user x.feed css
      let answer := fun ((x, css) : Subscription × List (List Corrs)) => k.feed r x.user x.feed css m.check m.badRequest
      let subs := s.subs.map fun xc => if woken xc then ({ xc.1 with last := answer xc }, xc.2) else xc
      ({ s with replicator := r, subs, count := s.count + 1 },
        (s.subs.filter woken).map fun xc => (xc.1.id, answer xc))
    else ({ s with replicator := r, count := s.count + 1 }, [])
  | .event e => ({ s with replicator := s.replicator.step k.policy e, count := s.count + 1 }, [])
  | .subscribe u f =>
    let css := k.feedCorrs f.spec
    let x : Subscription := { id := s.count, user := u, feed := f, last := k.feed s.replicator u f css (badRequest := m.badRequest) }
    ({ s with subs := s.subs ++ [(x, css)], count := s.count + 1 }, [(x.id, x.last)])

def streamMutants : List (String × StreamMutant) := [
  ("stream_current: wake only on the feed's own inverses", { users := false }),
  ("stream_current: wake on a user query's gained results only", { userInverses := inversesFor true }),
  ("stream_served: serve a woken page without the distribution check", { check := false }),
  ("precision: wake on every batch", { every := true }),
  ("precision: wake on a user query's candidates for any reader", { reader := false }),
  ("RR-1: answer a feed that is not bound as one that is", { badRequest := false }),
  ("precision: wake a stream of a feed that is not bound", { gate := false }),
  ("stream_current: wake on the user queries of a rule's feeds in the order it is written",
    { wakeCorr := some (ruleFeedsOf fun R _ => [R.share]) }),
  ("stream_served: a rule with a user query names an anonymous reader", { anonymous := .everyRule }),
  ("feed_unauthenticated: refuse an anonymous subscriber 403", { refusal := .forbidden }),
  ("feed_forbidden: refuse a user 401", { refusal := .unauthenticated }),
  ("feed_forbidden: refuse an anonymous subscriber 401 a feed no rule has", { shape := .byReader })
]

/-! ## Mutants of the writings (jinaga-spec#145)

The writings (`Specification.writings`, `Writings.lean`), parameterized over
how a sequence's orders are chosen (`Orders`, `prefixOrders`' arguments) and
the partial feeds a nested sequence is entered with. With `prefixOrders` and
the context kept, they are `writingsOf`. -/

/-- How a sequence's orders are chosen, from `prefixOrders`' arguments. -/
abbrev Orders := ∀ {α β : Type} [BEq α], List β → (β → β → Bool) → (β → Bool) →
  (List α → β → List α) → (List α → α → Bool) → List (List α)

/-- Each way of putting each item of `xs` in one list or the other, both in
the order of `xs`. -/
def splits {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs => (splits xs).flatMap fun (s, r) => [(s, x :: r), (x :: s, r)]

/-- How the items at the positions `is` are placed after the order `o`: the
orders that extend it. -/
abbrev Place := ∀ {α β : Type}, List β → (β → β → Bool) → (List α → β → List α) → (List α → α → Bool) →
  List α → List Nat → List (List α)

/-- Orders by sets, not by prefix sets: all the items placed by `place`, and
for each set of them and each item outside it that cuts, the set placed by
`place`, then each writing of the item, then the rest placed by `place`. -/
def setOrders (place : Place) : Orders := fun items needs cuts writes ok =>
  let pl := place items needs writes ok
  (pl [] (List.range items.length) ++ (splits (List.range items.length)).flatMap fun (s, r) =>
    (picks r).flatMap fun (c, rest) => match items[c]? with
      | some x => if cuts x then (pl [] s).flatMap fun o => (writes o x).flatMap fun w => pl (o ++ [w]) rest else []
      | none => []).eraseDups

/-- Whether the item at `i` needs the one at `j`. -/
def needsAt {β : Type} (items : List β) (needs : β → β → Bool) (i j : Nat) : Bool :=
  (items[i]?).any fun x => (items[j]?).any (needs x)

/-- The items in their first order (`firstOrder`), each in every writing:
the writings as they stood before jinaga-spec#145. -/
def placeFirst : Place := fun items needs writes _ o is =>
  match firstOrder (needsAt items needs) is.length is with
  | none => []
  | some js => js.foldl (fun os j => os.flatMap fun o' => ((items[j]?).toList.flatMap (writes o')).map (o' ++ [·])) [o]

/-- The items placed greedily: each time, the first item whose items it needs
are placed and that has a writing `ok` accepts, in the first such writing;
else the first item whose items it needs are placed, in its first writing. -/
def placeGreedy : Place := fun items needs writes ok o is =>
  let rec go : Nat → List _ → List Nat → Option (List _)
    | _, o, [] => some o
    | 0, _, _ :: _ => none
    | n + 1, o, is =>
      let free := is.filter fun i => !is.any fun j => j != i && needsAt items needs i j
      let step (i : Nat) := ((items[i]?).toList.flatMap (writes o)).map ((i, ·))
      let good := free.flatMap fun i => (step i).filter (ok o ·.2)
      ((good ++ free.flatMap step).head?).bind fun (i, w) => go n (o ++ [w]) (is.erase i)
  (go is.length o is).toList

/-- Every order of the items that places each after every item it needs, each
item in every writing: every writing, up to the order of a negative
condition's matches, which its feeds read as a set (`level`). -/
def placeAll : Place := fun items needs writes _ o is =>
  let rec go : Nat → List _ → List Nat → List (List _)
    | _, o, [] => [o]
    | 0, _, _ :: _ => []
    | n + 1, o, is => (is.filter fun i => !is.any fun j => j != i && needsAt items needs i j).flatMap fun i =>
        ((items[i]?).toList.flatMap (writes o)).flatMap fun w => go n (o ++ [w]) (is.erase i)
  go is.length o is

/-- Every order of a sequence (`placeAll`). -/
def allOrders : Orders := fun items needs _ writes ok => placeAll items needs writes ok [] (List.range items.length)

/-- `prefixOrders`, if what `writes` and `ok` accept after a placed set does
not depend on the set's order; else none (jinaga-spec#145). For every order
of every set of the items placed so (each item after the items it needs, in
a writing `ok` accepts there), the writings of each item `ok` accepts after
it are compared with those after every other order of the same set.
`prefixOrders` reads one order of each set (`reach`) and finds the rest after
it (`tail`); its orders are placed so whatever the prefix (`complete`), but
that it finds them all rests on this. -/
def setOnlyOrders : Orders := fun items needs cuts writes ok =>
  let n := items.length
  let fitsU (used : List Nat) (i : Nat) : Bool :=
    !used.contains i && (List.range n).all fun j => j == i || used.contains j || !needsAt items needs i j
  let sig (p : List _) (used : List Nat) := (List.range n).map fun i =>
    if fitsU used i then (items[i]?).toList.flatMap fun x => (writes p x).filter (ok p) else []
  let rec go : Nat → List _ → List Nat → List (Nat × List (List _))
    | 0, _, _ => []
    | f + 1, p, used =>
      let s := sig p used
      ((used.map (2 ^ ·)).sum, s) :: ((List.range n).filter (fitsU used)).flatMap fun i =>
        (s[i]?.getD []).flatMap fun w => go f (p ++ [w]) (used ++ [i])
  let sorted := (go (n + 1) [] []).mergeSort fun a b => a.1 ≤ b.1
  if (sorted.zip sorted.tail).all fun (a, b) => a.1 != b.1 || a.2 == b.2 then prefixOrders items needs cuts writes ok
  else []

mutual
  def levelWritingsWith (O : Orders) (nest : Bool → List (List Match) → List (List Match)) (given : List Label)
      (ctx : List (List Match)) (ms : List Match) : List (List Match) :=
    O ms.attach (fun a b => a.1.needs b.1) (fun a => a.1.cuts)
      (fun o a => conditionWritingsWith O nest given ((through ctx o).map (· ++ level [a.1])) a.1.unknown a.1.conditions)
      (fun o x => joinedAll given (ctx.flatMap fun P => levelStops P (o ++ [x])))
  termination_by sizeOf ms
  decreasing_by exact sizeOf_conditions_lt a.2

  def conditionWritingsWith (O : Orders) (nest : Bool → List (List Match) → List (List Match)) (given : List Label)
      (ctx : List (List Match)) (u : Label) (cs : List Condition) : List Match :=
    (choices (cs.attach.filter (!·.1.isWalked) |>.map fun c => match c with
      | ⟨.existential e ms, _h⟩ => (insideWritingsWith O nest given [] ms).map (.existential e ·)
      | ⟨.path p, _⟩ => [.path p])).flatMap fun fixed =>
    let negs (o : List Condition) := negativesOf [.mk u (fixed ++ o)]
    (O (cs.attach.filter (·.1.isWalked)) (fun a b => a.1.isPositive && !b.1.isPositive) (fun _ => true)
      (fun o c => match c with
        | ⟨.existential true ms, _h⟩ =>
          (liftedWritingsWith O nest given (nest true (ctx.flatMap fun Q => negThrough (fun Q => [Q]) Q (negs o))) ms).map
            (.existential true ·)
        | ⟨.existential false ms, _h⟩ =>
          (insideWritingsWith O nest given
            ((nest true (ctx.flatMap fun Q => negThrough (fun Q => [Q]) Q (negs o))).map (· ++ level ms)) ms).map
            (.existential false ·)
        | ⟨.path p, _⟩ => [.path p])
      (fun o x => joinedAll given (ctx.flatMap fun Q => negStops Q (negs (o ++ [x]))))).map
      fun o => .mk u (fixed ++ o)
  termination_by sizeOf cs
  decreasing_by all_goals first | exact sizeOf_existential_lt _h | (simp_wf; have := sizeOf_existential_lt _h; omega)

  def liftedWritingsWith (O : Orders) (nest : Bool → List (List Match) → List (List Match)) (given : List Label)
      (ctx : List (List Match)) (ms : List Match) : List (List Match) :=
    O ms.attach (fun a b => a.1.needs b.1) (fun a => a.1.cuts)
      (fun o a => conditionWritingsWith O nest given (ctx.flatMap fun Q => negThrough (fun Q => [Q]) Q (negativesOf o))
        a.1.unknown a.1.conditions)
      (fun o x => joinedAll given (ctx.flatMap fun Q => negStops Q (negativesOf (o ++ [x]))))
  termination_by sizeOf ms
  decreasing_by exact sizeOf_conditions_lt a.2

  def insideWritingsWith (O : Orders) (nest : Bool → List (List Match) → List (List Match)) (given : List Label)
      (ctx : List (List Match)) (ms : List Match) : List (List Match) :=
    match firstOrder (fun a b => a.1.needs b.1) ms.length ms.attach with
    | none => []
    | some o => choices (o.map fun a => (choices (a.1.conditions.attach.map fun c => match c with
        | ⟨.existential true ns, _h⟩ => (insideWritingsWith O nest given ctx ns).map (.existential true ·)
        | ⟨.existential false ns, _h⟩ => (levelWritingsWith O nest given ctx ns).map (.existential false ·)
        | ⟨.path p, _⟩ => [.path p])).map (.mk a.1.unknown ·))
  termination_by sizeOf ms
  decreasing_by all_goals exact Nat.lt_trans (sizeOf_existential_lt _h) (sizeOf_conditions_lt a.2)
end

mutual
  def projectionWritingsWith (O : Orders) (nest : Bool → List (List Match) → List (List Match)) (given : List Label)
      (ctx : List (List Match)) : Projection → List Projection
    | .fact l => [.fact l]
    | .composite cs => (componentWritingsWith O nest given ctx cs).map .composite

  def componentWritingsWith (O : Orders) (nest : Bool → List (List Match) → List (List Match)) (given : List Label)
      (ctx : List (List Match)) : List Component → List (List Component)
    | [] => [[]]
    | .specification n ms p :: cs => (levelWritingsWith O nest given (nest false ctx) ms).flatMap fun ms' =>
      (projectionWritingsWith O nest given (through ctx ms') p).flatMap fun p' =>
        (componentWritingsWith O nest given ctx cs).map (.specification n ms' p' :: ·)
    | c :: cs => (componentWritingsWith O nest given ctx cs).map (c :: ·)
end

/-- The writings of `s`, their orders chosen by `O`, each nested sequence
entered with the partial feeds `nest` makes of those that enter it: `nest
true` for a match's condition, `nest false` for a child specification. -/
def writingsWith (O : Orders) (nest : Bool → List (List Match) → List (List Match)) (s : Specification) :
    List Specification :=
  let n := s.normalize
  ((levelWritingsWith O nest n.given [[]] n.matchList).flatMap fun ms =>
    (projectionWritingsWith O nest n.given (through [[]] ms) n.projection).map fun p =>
      { n with matchList := ms, projection := p }).filter isWellFormedDeep

/-- A rule's writing feeds, its writings `writingsWith O nest`. -/
def writingFeedsBy (O : Orders) (nest : Bool → List (List Match) → List (List Match)) (R : Rule) : List Specification :=
  ((writingsWith O nest R.share.normalize.collapsed).filter Specification.isFeedable).flatMap Specification.feeds

/-- Each label of `s` but its givens, with `_r` after it: a legal renaming
of the writings `losesNoFeedWith` reads, their labels being canonical. -/
def renamedApart (s : Specification) : Name → Name := fun x => if s.given.any (·.name == x) then x else x ++ "_r"

/-- The keys of the writing feeds `ws` include the key of every feed of every
writing of the rule (`allOrders`) that joins every feed, and of the same
writing renamed legally (`renamedApart`): `Rule.LosesNoFeed`, checked. Its
`w` ranges over the collapsed normal form renamed legally and reordered; the
check reads every order of every walked sequence (`allOrders`, a negative
condition's own matches, a set to its feeds, in one order) and one renaming
of each, as that a legal renaming keeps a feed's key is proved only of a
canonical feed (`Specification.LegalRenaming.readKey`). -/
def losesNoFeedWith (ws : List Specification) (R : Rule) : Bool :=
  let keys := ws.map Specification.feedKey
  ((writingsWith allOrders (fun _ ctx => ctx) R.share.normalize.collapsed).filter Specification.isFeedable).all fun w =>
    w.isLegalRenaming (renamedApart w) && [w, w.relabel (renamedApart w)].all fun v =>
      !v.isFeedable || v.feeds.all fun f => keys.contains f.feedKey

/-- The keys of the writing feeds `ws` include the key of every feed of the
rule's share specification, collapsed, if it is well formed and joins every
feed: `Rule.KeepsItsFeeds`, checked. -/
def keepsItsFeedsWith (ws : List Specification) (R : Rule) : Bool :=
  !(isWellFormedDeep R.share && R.share.collapsed.isFeedable) ||
    R.share.collapsed.feeds.all fun f => (ws.map Specification.feedKey).contains f.feedKey

/-! ## Mutants of the established feeds (jinaga-spec#134)

One load and one request, parameterized over how the established feeds are
kept, the counts check, how the request is collapsed (`collapseWith`), the
size and histogram checks, the correspondences, and whether the request
stops at the first established feed that corresponds. With no field changed
they are `Rule.established` (`establishHashed_eq`), `Rule.candidates` and
`Specification.requestCorrespondences`. -/

/-- `establish`, comparing a hash of each feed's key before the key: the same
feeds (`establishHashed_eq`), in time the generator can afford on the 6930
writing feeds of `load-eight-negatives`, where comparing whole keys, which
share long prefixes, is quadratic in them. -/
def establishHashed (fs : List Specification) : List Specification :=
  firstOfKeys (fun f => (hash f.feedKey.2, f.feedKey)) [] (fs.filter (·.canonical))

theorem establishHashed_eq : establishHashed = establish := funext fun _ =>
  firstOfKeys_congr (fun _ _ => ⟨fun h => (Prod.mk.inj h).2, fun h => by rw [h]⟩) [] _

/-- The first of each class of `xs` under `same`, in order. -/
def firstBy {α : Type} (same : α → α → Bool) (xs : List α) : List α :=
  xs.foldl (fun kept x => if kept.any (same · x) then kept else kept ++ [x]) []

/-- The path conditions `Form.collapse` keeps of a level of nodes `ns`
inside the labels `O`: the first of each edge key. -/
def keyEdges (O ns : List Name) (es : List Edge) : List Edge := firstOfKeys (formEdgeKey (formNum O ns)) [] es

/-- `Form.collapse`, its path conditions those `edges` keeps, its conditions
kept the first of each class under `same` inside the labels around them,
and collapsed themselves only if `deep`. With `keyEdges`, `same` one
canonical key and `deep`, `Form.collapse`. -/
def collapseWith (edges : List Name → List Name → List Edge → List Edge) (same : List Name → Form → Form → Bool)
    (deep : Bool) (O : List Name) : Form → Form
  | .mk e ns ts es cs =>
    let N := ns.map (·.name) ++ O
    .mk e ns ts.eraseDups (edges O (ns.map (·.name)) es)
      (firstBy (same N) (cs.attach.map fun c => if deep then collapseWith edges same deep N c.1 else c.1))
termination_by F => sizeOf F
decreasing_by (have := List.sizeOf_lt_of_mem c.2; simp; omega)

/-- The correspondences of `f` to `e`, labelling the form `r` in place of `f`'s
request: `Specification.requestCorrespondences` when `r` is the request. -/
def labelWith (f : Specification) (r : Form) (e : Specification) : List (List (Name × Name)) :=
  if f.canonical && e.canonical then
    (bijections f.usedGiven e.usedGiven).filter fun γ => (r.canon (γ.map (·.1))).2 == (e.form.canon (γ.map (·.2))).2
  else []

/-! ### Repeated conditions (jinaga-spec#143) -/

mutual
  /-- `collapseMatches`, each match keeping the first of its conditions of
  each key under `key`, an existential condition's matches collapsed only if
  `deep`. With `repeatKey` and `deep`, `collapseMatches`. -/
  def collapseMatchesWith {β : Type} [BEq β] (key : List Label → Condition → β) (deep : Bool) (L : List Label) :
      List Match → List Match
    | [] => []
    | .mk u cs :: rest =>
      .mk u (firstOfKeys (key (u :: L)) [] (collapseEachWith key deep (u :: L) cs)) :: collapseMatchesWith key deep (u :: L) rest

  def collapseEachWith {β : Type} [BEq β] (key : List Label → Condition → β) (deep : Bool) (L : List Label) :
      List Condition → List Condition
    | [] => []
    | .path pc :: cs => .path pc :: collapseEachWith key deep L cs
    | .existential e ms :: cs =>
      .existential e (if deep then collapseMatchesWith key deep L ms else ms) :: collapseEachWith key deep L cs
end

/-- A specification's matches collapsed as `collapseMatchesWith` does. -/
def collapseSpecWith {β : Type} [BEq β] (key : List Label → Condition → β) (deep : Bool) (s : Specification) :
    Specification :=
  { s with matchList := collapseMatchesWith key deep s.given s.matchList }

/-- A read's feeds, built from its specification renamed apart and then
changed by `K`: with `Specification.collapse`, `Specification.collapsed`'s. -/
def readFeedsWith (K : Specification → Specification) (s : Specification) : List Specification :=
  (K (withDistinctLabels s)).feeds

/-- `Specification.readsAs` comparing every pair of descendants, canonical or
not: what it was before jinaga-spec#143. -/
def readsAsEvery (s W : Specification) : Bool :=
  s.descendants.length == W.descendants.length &&
    (s.descendants.zip W.descendants).all fun (d, d') =>
      d.isKeyRunnable == d'.isKeyRunnable && d.correspondences d == d.correspondences d' &&
        d'.correspondences d' == d'.correspondences d

/-- A rule's writing feeds, its writings those of its share specification's
normal form renamed apart and changed by `K`: with `Specification.collapse`,
`Rule.writingFeeds`. -/
def writingFeedsWith (K : Specification → Specification) (R : Rule) : List Specification :=
  ((K (withDistinctLabels R.share.normalize)).writings.filter Specification.isFeedable).flatMap Specification.feeds

/-- The key of a condition by what its counts read: a path condition as
written, an existential condition by its flag and its unknowns' types. -/
def countsKey (_ : List Label) : Condition → List Nat
  | .path pc => 0 :: pathKey pc
  | .existential e ms => 1 :: (if e then 1 else 0) :: ms.flatMap fun m => nameKey m.unknown.type

/-- How a read is admitted, given its feeds `fs` in the order the walk yields
them and whether some established feed of `est` shares each (`Policy.shares`,
read lazily, jinaga-spec#144, `Policy.shares_lazily`): check them in order,
and refuse at the first none shares. The decision, and how many feeds were
checked (`checkedUntil`). -/
def admitLazily (_est : List Specification) (shared : Specification → Bool) (fs : List Specification) : Bool × Nat :=
  (!fs.isEmpty && (fs.take (checkedUntil shared fs)).all shared, checkedUntil shared fs)

structure EstablishedMutant where
  establish : List Specification → List Specification := establishHashed
  counts : Specification → Specification → Bool := Specification.countsAgree
  /-- The form the size check, the histogram check and the labelling read. -/
  request : Specification → Form := Specification.request
  size : Bool := true
  /-- The histogram check, of the request `r` of `f` against `e`. -/
  histogram : Specification → Form → Specification → Bool := fun f r e =>
    (bijections f.usedGiven e.usedGiven).any fun γ => r.histogram (γ.map (·.1)) == e.form.histogram (γ.map (·.2))
  /-- The correspondences of `f`, its request `r`, to `e`. -/
  correspondences : Specification → Form → Specification → List (List (Name × Name)) := labelWith
  firstFeed : Bool := false
  /-- The rule's writing feeds, the load reads. -/
  writingFeeds : Rule → List Specification := Rule.writingFeeds
  /-- A read's feeds, each a requested feed. -/
  readFeeds : Specification → List Specification := fun s => s.collapsed.feeds
  /-- How a read is admitted, and how many of its feeds are checked. -/
  admitRead : List Specification → (Specification → Bool) → List Specification → Bool × Nat := admitLazily
  /-- Whether the loader finds the rule connectable. -/
  connectable : Rule → Bool := Rule.isConnectable
  /-- A read with its labels renamed (jinaga-spec#149). -/
  relabel : (Name → Name) → Specification → Specification := Specification.relabel
  /-- Whether a renaming of a read is legal. -/
  legal : Specification → (Name → Name) → Bool := Specification.isLegalRenaming
  /-- What a read's decisions read of one of its feeds. -/
  readKey : Specification → String := fun f => toString (repr f.readKey)

/-- What a request answers: the request's size; the places of the
established feeds the counts check leaves, of those the size check leaves,
and of those the histogram check leaves; and each of the last with its
correspondences, those with none left out; only the first, if the mutant
stops there. The correspondences are computed by labelling the mutant's
request, inside the givens of each bijection, against each feed. -/
def EstablishedMutant.answer (m : EstablishedMutant) (est : List Specification) (f : Specification) :
    Nat × List Nat × List Nat × List Nat × List (Nat × List (List (Name × Name))) :=
  let r := m.request f
  let counted := ((List.range est.length).zip est).filter fun (_, e) => m.counts f e
  let sized := counted.filter fun (_, e) => !m.size || decide (r.size ≤ e.form.size)
  let candidates := sized.filter fun (_, e) => m.histogram f r e
  let found := (candidates.map fun (i, e) => (i, m.correspondences f r e)).filter (!·.2.isEmpty)
  (r.size, counted.map (·.1), sized.map (·.1), candidates.map (·.1), if m.firstFeed then found.take 1 else found)

/-- A read with its labels renamed, its child specifications left as written. -/
def relabelSkippingChildren (f : Name → Name) (s : Specification) : Specification :=
  { s with matchList := relabelMatches f s.matchList,
           projection := match s.projection with
             | .fact l => .fact (f l)
             | .composite cs => .composite (cs.map fun
                 | .fact n l => .fact n (f l)
                 | .field n l x => .field n (f l) x
                 | .hash n l => .hash n (f l)
                 | c => c) }

/-- Whether `ρ` tells apart the labels `D`. -/
def tellsApart (ρ : Name → Name) (D : List Name) : Bool := D.all fun x => D.all fun y => ρ x != ρ y || x == y

def establishedMutants : List (String × EstablishedMutant) := [
  ("writings: each cut set in its first order", { writingFeeds := writingFeedsBy (setOrders placeFirst) fun _ ctx => ctx }),
  ("writings: each cut set placed greedily", { writingFeeds := writingFeedsBy (setOrders placeGreedy) fun _ ctx => ctx }),
  ("writings: prefix sets with no enclosing context", { writingFeeds := writingFeedsBy prefixOrders fun _ _ => [[]] }),
  ("writings: prefix sets with no context entering a match's conditions",
    { writingFeeds := writingFeedsBy prefixOrders fun cond ctx => if cond then [[]] else ctx }),
  ("writings: keep each joined feed of every writing",
    { writingFeeds := fun R => (((writingsWith (setOrders placeFirst) (fun _ ctx => ctx) R.share.normalize.collapsed).filter
        isRootedDeep).flatMap Specification.feeds).filter isJoined }),
  ("established: one feed of each isomorphism class, ignoring which given is which",
    { establish := plainIsomorphism }),
  ("established: drop a writing feed only when it is written alike",
    { establish := fun fs => firstOfKeys (describeSpecification ·) [] (fs.filter (·.canonical)) }),
  ("established: keep only the first correspondence",
    { correspondences := fun f r e => (labelWith f r e).take 1 }),
  ("established: stop at the first established feed that corresponds", { firstFeed := true }),
  ("established: compute a correspondence to every established feed", { counts := fun _ _ => true }),
  ("established: count the facts only",
    { counts := fun f e => f.form.nodes.length == e.form.nodes.length }),
  ("established: count the conditions",
    { counts := fun f e => f.countsAgree e && f.form.conds.length == e.form.conds.length }),
  ("established: counts ignore the used givens' types", { counts := fun f e => f.form.countsAgree e.form }),
  ("established: every bijection of the givens once the feeds are equivalent, ignoring start facts",
    { correspondences := fun f _ e => if f.equivalent e then bijections f.usedGiven e.usedGiven else [] }),
  ("established: pair the givens in the order they are written",
    { correspondences := fun f _ e =>
        if f.equivalent e then [(f.usedGiven.map (·.name)).zip (e.usedGiven.map (·.name))] else [] }),
  ("request: skip the collapse", { request := (·.form) }),
  ("request: collapse the top level only",
    { request := fun f => collapseWith keyEdges (fun N c c' => (c.canon N).2 == (c'.canon N).2) false (f.usedGiven.map (·.name)) f.form }),
  ("request: collapse conditions whose counts agree",
    { request := fun f => collapseWith keyEdges (fun _ c c' => c.countsAgree c') true (f.usedGiven.map (·.name)) f.form }),
  ("request: deduplicate path conditions as written",
    { request := fun f => collapseWith (fun _ _ es => es.eraseDups) (fun N c c' => (c.canon N).2 == (c'.canon N).2) true
        (f.usedGiven.map (·.name)) f.form }),
  ("request: no size check", { size := false }),
  ("repeated: no collapse", { writingFeeds := writingFeedsWith id, readFeeds := readFeedsWith id }),
  ("repeated: collapse the read only", { writingFeeds := writingFeedsWith id }),
  ("repeated: compare a writing with the share at every descendant, canonical or not",
    { connectable := fun R => R.connectedWritings.any (readsAsEvery R.share) }),
  ("repeated: collapse the share as written",
    { writingFeeds := fun R => (R.share.collapse.writings.filter Specification.isFeedable).flatMap Specification.feeds }),
  ("repeated: collapse the rule only", { readFeeds := readFeedsWith id }),
  ("repeated: collapse the top level only",
    { writingFeeds := writingFeedsWith (collapseSpecWith repeatKey false),
      readFeeds := readFeedsWith (collapseSpecWith repeatKey false) }),
  ("repeated: collapse conditions written alike",
    { writingFeeds := writingFeedsWith (collapseSpecWith (fun _ c => conditionKey c) true),
      readFeeds := readFeedsWith (collapseSpecWith (fun _ c => conditionKey c) true) }),
  ("repeated: collapse conditions whose counts agree",
    { writingFeeds := writingFeedsWith (collapseSpecWith countsKey true),
      readFeeds := readFeedsWith (collapseSpecWith countsKey true) }),
  ("repeated: collapse after building the feeds",
    { writingFeeds := fun R => (writingFeedsWith id R).map Specification.collapse,
      readFeeds := fun s => s.feeds.map Specification.collapse }),
  ("read: check every feed before deciding", { admitRead := fun _ sh fs => (!fs.isEmpty && fs.all sh, fs.length) }),
  ("read: admit at the first shared feed",
    { admitRead := fun _ sh fs => match fs.findIdx? sh with | some i => (true, i + 1) | none => (false, fs.length) }),
  ("read: refuse a read with more feeds than the rule has established feeds",
    { admitRead := fun est sh fs => if fs.length > est.length then (false, 0) else admitLazily est sh fs }),
  ("renaming: key a read's feeds by their text", { readKey := describeSpecification }),
  ("renaming: relabel skips child specifications", { relabel := relabelSkippingChildren }),
  ("renaming: legality ignores the givens' names",
    { legal := fun s ρ => s.given.all (fun l => ρ l.name == l.name) && tellsApart ρ s.labelsIn }),
  ("renaming: legality without injectivity", { legal := fun s ρ => s.given.all fun l => ρ l.name == l.name }),
  ("renaming: legality lets a given be renamed", { legal := fun s ρ => tellsApart ρ (s.labelsIn ++ s.given.map (·.name)) }),
  ("request: no histogram check", { histogram := fun _ _ _ => true }),
  ("request: histogram with the givens in the order they are written",
    { histogram := fun f r e => r.histogram (f.usedGiven.map (·.name)) == e.form.histogram (e.usedGiven.map (·.name)) })
]
