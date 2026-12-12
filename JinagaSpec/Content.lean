import JinagaSpec.WellFormed
import JinagaSpec.Reorder
import JinagaSpec.Connected
import JinagaSpec.DistinctLabels
import JinagaSpec.Canonical
import JinagaSpec.PlaceGivens
import JinagaSpec.Established
import JinagaSpec.GrantCheck

/-!
# Distribution-based content storage

The replicator's content store, from "Distribution-Based Content Storage:
Functional Requirements" (Nov 20, 2026). A content fact names an object by the
hash of its bytes. The object itself is never part of a fact: the replicator
keeps it beside the fact store, indexed by the content fact's own id, the
*content key* (ST-1), never by the content hash.

Two endpoints change or read that index:

* `Replicator.write` (RW-1 to RW-9): store an object under a content key, once
  the writer is authorized to create the fact and the bytes match its hash.
* `Replicator.read` (RR-1 to RR-7): return the object under a content key, once
  some rule's share specification matches the proof, names the reader, and
  binds the content fact to one of its unknowns on the current store
  (jinaga/jinaga-spec#88).

What a fact's fields hold and how a writer is authorized are not modelled
here: `Policy` takes each as a parameter, and the theorems
(`Proofs/Content.lean`) hold for every policy. The fact store already models
authorization rules (`Store.lean`). A policy names, for a fact, its content
hash (none if its type is not content-bearing, MD-1); for bytes, their hash;
whether an object fits the declared constraints (MD-2); whether a user may
create a fact; and the distribution rules (RR-3), each a share specification
and a user query (`Rule`). The user queries are specifications, read on the
store with the same engine as every other proof, so a save invalidates a
cached decision exactly as it invalidates any other query
(`ContentCache.lean`).

## The rule (jinaga-spec#88)

A reader may have a fact's content when the fact is in the result of a
specification the reader may query, at the time of the read. The proof says
which:

1. **A rule's specification matches the proof.** Some descendant of the
   proof's specification (`Specification.descendants`: the specification and
   each child specification, with the matches on the way) has the canonical
   form of some descendant of a rule's share specification
   (`Specification.correspondences`, `Canonical.lean`): positive and negative
   conditions kept as conditions, nested ones included, and the same unknowns
   in the tuple. Projections play no part: fact, field and hash projections
   only decide what the application sees.
2. **The rule names the reader** under the assignment of givens that
   correspondence fixes: its user query yields the reader, or it has none
   (`Rule.names`). No other assignment by type is tried
   (jinaga/jinaga.js#477).
3. **The rule's solution binds the key to an unknown.** The rule's
   descendant, run on the current store with those givens, has a solution
   that binds one of its unknowns to the content fact, every condition
   applied (`Specification.keyProof`). An ancestor of such a fact, a given,
   and a fact bound only inside a condition are not enough: a rule that means
   to share a given's content matches it, as in `x: Document [x = d]`.

`Rule.returns` is the three together, and `Policy.admits` asks it of some
rule. Content is not decided by feeds: a feed flattens conditions into
matches, so a proof can be covered feed by feed without being the rule's
specification (`Proofs/Content.lean`, `read_returned`).

Feeds and specifications are compared by canonical form only; jinaga.js's
sub-feed relaxation (`skeletonContains`, jinaga/jinaga.js#204), rule
composition (`canAuthorizeByComposition`) and the removal of redundant
matches are not modelled.

A read whose decision may still change is held (RR-6): `Policy.reactive`
says when, and `ContentHold.lean` models the hold. Chunked uploads and the
client are out of scope.

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-- An object's bytes. -/
abbrev Bytes := String
/-- A hash of bytes, as stored in a content fact's content hash field. -/
abbrev Hash := String
/-- A user, by the id of their user fact. -/
abbrev User := FactId

/-! A reader is an `Option User`: `some u`, a user behind a valid token, or
`none`, an anonymous reader (jinaga-spec#118). Every read endpoint takes one:
an anonymous reader is admitted only by rules with no user query
(`Rule.names`), which share with everyone. A read no rule admits is refused
with 403 to a user, and with 401 and the challenge `WWW-Authenticate: Bearer`
to an anonymous reader: the whole request is refused for want of a token, as
GraphQL over HTTP answers a request with no credentials, though the same
endpoint serves anonymous reads that a rule with no user query admits. Writes
still need a user (`Replicator.write`, 401). A token presented but invalid or
expired is the authentication layer's, and is not modelled. -/

/-- A reader's proof: a specification and the given facts it is run with. -/
structure Proof where
  spec : Specification
  givens : List FactId

/-- A distribution rule, `share(share).with(user)`: the rule's feeds
(`Rule.established`: its share specification's joined feeds, one of each
class) may be read by the users its user query projects, run with the same
givens. A rule with no user query shares with everyone. -/
structure Rule where
  share : Specification
  user : Option Specification

/-- What the content store reads from the model and its rules. -/
structure Policy where
  /-- The hash of an object's bytes. Abstract here; in Jinaga, the fact hash's
  digest and encoding applied to the raw bytes (`vectors/content-hash/`). -/
  hash : Bytes → Hash
  /-- The fact's content hash field, if its type is declared content-bearing. -/
  contentHash : Fact → Option Hash
  /-- The object meets the declared size and media-type constraints. -/
  fits : Fact → Bytes → Bool
  /-- The authorization rules let the user create the fact, on this store. -/
  mayCreate : User → Graph → Fact → Bool
  /-- The distribution rules (RR-3). -/
  rules : List Rule

/-! ## Feeds -/

/-- The feeds of a specification: cut G (`Cutting.grant`, jinaga-spec#165
T18b), each excluding feed cut at its host naming its grants, so that *a
grant travels with what it grants*, renamed first (`withDistinctLabels`,
jinaga/jinaga-spec#71). The feeds endpoint, the fact read and the rules all
cut this way, from the form `Specification.feedForm` gives. Which feeds it
asks for depends on the written order only where two matches each join a
given the other does not (a pure product): the one written first is the
grant (`GrantCtx.grants`). Elsewhere a reordering keeps the dependent cut's
feeds (`Specification.dependentFeeds_reorders`, `docs/tiers.md` T18b). -/
def Specification.feeds (s : Specification) : List Specification :=
  buildFeedsBy (.grant (withDistinctLabels s).grantCtx) (withDistinctLabels s)

/-- Each feed of cut G of the form `t`, beside the feed the dependent cut
takes at the same place of the walk (`grantPairs_fst`: the first of each is
cut G's feed, in order). -/
def grantPairs (t : Specification) : List (Specification × Specification) :=
  (((levelFeeds (.grant t.grantCtx) (projectionFeeds (.grant t.grantCtx) t.projection) [] [] [] t.matchList).zip
    (levelFeeds .dependent (projectionFeeds .dependent t.projection) [] [] [] t.matchList)).map
      fun (F, D) => (asFeed t.given F, asFeed t.given D)).filter (traversesSuccessors ·.1)

/-- **A feed of cut G is served** when it is joined (`isJoined`), or is a
*grant product*: a product only because it carries a grant, the dependent
cut's feed at its place being joined. The one exception to #55 the user
admitted (jinaga-spec#165 T18): every other product stays refused. -/
def servedPair (q : Specification × Specification) : Bool := isJoined q.1 || isJoined q.2

/-- The feeds of a specification that are served (`servedPair`): what a
rule establishes (`Rule.feeds`), and what a read must have as all its feeds
(`Specification.isBindable`). -/
def Specification.servedFeeds (s : Specification) : List Specification :=
  ((grantPairs (withDistinctLabels s)).filter servedPair).map (·.1)

/-- The feeds of a writing cut as it is written (`JinagaSpec.writtenFeeds`,
each excluding feed cut at the feed so far), renamed first. No decision
reads them since jinaga-spec#165 T15; theorem 5 (`dependentFeeds_written`)
relates them to `Specification.feeds`, and jinaga.js's `buildFeeds` still
cuts this way. -/
def Specification.writtenFeeds (s : Specification) : List Specification := JinagaSpec.writtenFeeds (withDistinctLabels s)

/-- The facts the proof binds to the feed's givens. A feed keeps the givens it
uses, under their names (`asFeed`; `withDistinctLabels` keeps givens). -/
def Proof.feedGivens (p : Proof) (f : Specification) : List FactId :=
  f.given.filterMap fun l => p.spec.bindGivens p.givens l.name

/-- The feed `f`, run with the facts the proof binds to its givens. -/
def Proof.feedProof (p : Proof) (f : Specification) : Proof := { spec := f, givens := p.feedGivens f }

/-- The specification a read or a rule is built from: renamed apart
(`withDistinctLabels`), then with its repeated conditions collapsed
(`Specification.collapse`, jinaga-spec#143). It reads what the specification
reads (`Specification.collapsed_readsOf`). A specification that declares
each label once and its collapse give the same one
(`Specification.collapse_collapsed`), and so do two such specifications whose
collapses are equal (`Specification.collapsed_congr`). -/
def Specification.collapsed (s : Specification) : Specification := (withDistinctLabels s).collapse

/-- **The form a read or a rule is cut from** (jinaga-spec#165 T15): placed
onto its givens (`Specification.placeGivens`, T14), then renamed apart and
collapsed (`Specification.collapsed`). It reads what the specification
reads, on the store of any history (`Replicator.placeGivens_readsOf`) and as
sets on any graph (`placeGivens_reads`, `Specification.collapsed_reads`). -/
def Specification.feedForm (s : Specification) : Specification := s.placeGivens.collapsed

/-- The proof's feeds, each run with the facts the proof binds to its givens:
the feeds of its specification's feed form (`Specification.feedForm`). -/
def Proof.feeds (p : Proof) : List Proof := p.spec.feedForm.feeds.map p.feedProof

/-! ### A read's class (jinaga-spec#149) -/

/-- **What a read's decisions read of one of its feeds**: nothing of a feed
that is not canonical, which corresponds to no feed; of a canonical one, its
givens and its feed key (`Specification.feedKey`). -/
def Specification.readKey (f : Specification) : Option (List Label × List Label × List Nat) :=
  if f.canonical then some (f.given, f.feedKey) else none

/-- The keys of a read's feeds: what its decisions read of them. -/
def Specification.readKeys (s : Specification) : List (Option (List Label × List Label × List Nat)) :=
  s.feedForm.feeds.map Specification.readKey

/-- Whether a read is apart (`Specification.Apart`, `Specification.isApart_iff`): it and
each child specification are well formed and declare each label once, and its
givens are named once. -/
def Specification.isApart (s : Specification) : Bool :=
  isWellFormedDeep s && isDistinctLabelsDeep s && decide (s.given.map (·.name)).Nodup

/-- What a user query is checked for before it is run (`Rule.names`,
`Rule.userBound`): every descendant well formed, connected
(`isConnectedEach`) and with a path condition on every match at any depth
(`isRootedDeep`), as written. A user query is run as written
(`Proof.confirms`), never cut into feeds, so nothing is asked of feeds. -/
def Specification.isRunnable (s : Specification) : Bool :=
  isWellFormedDeep s && isConnectedEach s && isRootedDeep s

/-- What binding a reader's specification checks (RR-1, `Proof.bound`):
every descendant well formed, and every match at any depth with a path
condition (`isRootedDeep`), as written; placed onto its givens
(`Specification.placeGivens`, the form its feeds are cut from), every
descendant connected (`isConnectedEach`); every feed of its feed form served
(`servedPair`, jinaga-spec#165 T15b, T18b): joined, or a grant product, so
that no feed it would request is a product no rule establishes
(`Rule.feeds`); its givens named once (`Specification.givensNamedOnce`),
which the rule side (`Policy.shares_bound`) assumes; and, of its feed form,
each grant written before what it grants (`isGrantsBefore`) and none as a
positive condition on its host (`isGrantsOutside`), the two writings cut G
refuses (jinaga-spec#165 T18b). The placed form is then well
formed and rooted at every depth too (`wellFormed_placeGivens_descendants`,
`rooted_placeGivens_descendants`), so it is not checked again. -/
def Specification.isBindable (s : Specification) : Bool :=
  isWellFormedDeep s && isConnectedEach s.placeGivens && isRootedDeep s &&
    (grantPairs (withDistinctLabels s.feedForm)).all servedPair && s.givensNamedOnce &&
    (withDistinctLabels s.feedForm).isGrantsBefore && (withDistinctLabels s.feedForm).isGrantsOutside

/-- Every given is bound, the specification and each of its child
specifications are well formed and give every match at any depth a path
condition (`isRootedDeep`), its feed form's source, the specification placed
onto its givens (`Specification.placeGivens`, the form the feeds are cut
from, jinaga-spec#165 T15), has every descendant connected (`isConnectedEach`), every feed
is joined, and no two givens share a name (RR-1, `Specification.isBindable`). The written form's
well-formedness is what `Proof.confirms` and `placeGivens_reads` need; the
placed form's, what the feeds need, follows from it
(`wellFormed_placeGivens_descendants`, `rooted_placeGivens_descendants`,
jinaga-spec#165 T15a). A proof that leaves a given unbound says nothing
about which facts its reader can reach. The replicator's check
(`Proof.confirms`) is `Proof.yields` only on well-formed descendants
(`confirms_eq_yields`).
A disconnected proof is refused as every endpoint that takes a specification
refuses one (jinaga/jinaga-server#250, jinaga/jinaga.js#436): its results are
a product, and a replicator's query builders never receive one. No theorem
needs connectedness; refusing more proofs keeps SEC-1 to SEC-6.
A match with no path condition is refused as jinaga.js's parser refuses one
(`matchStructureError`), so no client sends it; T3 (`reads_relevant`) and the
fact read's T6 (`readFacts_local`) need it: a feed that walks only to
predecessors reaches nothing the reader is not shown only if every match is
rooted (jinaga-spec#101).
`Proof.bound_iff` proves this decides `Proof.Bound`.

`Specification` has no conditions on its givens, so no theorem covers a proof
that has them. A port whose specification type can carry them (jinaga.js's
does) refuses such a proof here too: `bound` in
`ports/typescript/content-store.ts`. -/
def Proof.bound (p : Proof) : Bool := p.givens.length == p.spec.given.length && p.spec.isBindable

/-- A user query run with facts for its givens: every given bound and the
specification runnable (`Specification.isRunnable`). What `Rule.names` asks
before it runs one. -/
def Proof.runnable (p : Proof) : Bool := p.givens.length == p.spec.given.length && p.spec.isRunnable

/-! ## What a proof yields

A specification's results, at any depth of child specifications, are the
results of its descendants (`Specification.descendants`): a child
specification's results under some solution of its parent are the results of
the descendant whose matches go on from the parent's. -/

/-- The proof yields `key`: running its specification with its givens on
`g`, some result names it, at any depth of child specifications (CR-1). What
a rule's user query must yield of the reader. -/
def Proof.yields (p : Proof) (g : Graph) (key : FactId) : Bool :=
  p.spec.descendants.any fun d => (d.read g (d.bindGivens p.givens)).any fun r => r.contains (some key)

/-! ## Confirming that a proof yields a fact

`Proof.yields` reads every result. The replicator need not: it knows
which fact it wants. For each projected label it binds that label to the fact
and asks whether a solution exists (RR-4). A label that is a given is bound
already, so the given must be the fact. A label that is an unknown is pinned
to the fact with the inverse's reserved `pinLabel` (`Candidates.lean`), and
the pinned matches are reordered to start at the pin (`reorderOrSelf`,
`Reorder.lean`), so the read walks from the fact to the givens instead of from
the givens to every result. `confirms_eq_yields` (`Proofs/Content.lean`)
proves the check is `Proof.yields` on every proof whose descendants are well
formed. The replicator runs it on each rule's user query, for the user
(`Rule.names`), and on each rule's specification, for the content key
(`Rule.returns`). -/

/-- `ms`, with the match whose unknown is `l` pinned to the new fact: it gains
the condition `l = __f`, and keeps its own conditions. -/
def pinUnknown (l : Name) (ms : List Match) : List Match :=
  ms.map fun m => if m.unknown.name == l then .mk m.unknown (pinCondition :: m.conditions) else m

/-- `d`, with the unknown `u` pinned to the new fact, given as `pinLabel`, and
projected: its solutions are those of `d` that bind `u` to the new fact. -/
def Specification.pinResult (d : Specification) (u : Label) : Specification :=
  { given := d.given ++ [{ name := pinLabel, type := u.type }], matchList := pinUnknown u.name d.matchList,
    projection := .fact u.name }

/-- Some solution of `d`'s matches from `env` binds the label `l` to `key`.
If `l` is one of the matches' unknowns, pin it to `key` and look for a
solution, reading from the pin. Otherwise the matches do not bind `l`, so it
is as `env` binds it (a given), and any solution will do. -/
def Specification.bindsResult (d : Specification) (g : Graph) (env : Env) (key : FactId) (l : Name) : Bool :=
  match d.matchList.find? (·.unknown.name == l) with
  | some m => !((reorderOrSelf (d.pinResult m.unknown)).evaluate g (env.bind pinLabel key)).isEmpty
  | none => env l == some key && !(evalMatches g env d.matchList).isEmpty

/-- The check of `Proof.yields` (`confirms_eq_yields`): some descendant of
the proof's specification, with every given held, has a projected label that
some solution binds to `key`. -/
def Proof.confirms (p : Proof) (g : Graph) (key : FactId) : Bool :=
  p.spec.descendants.any fun d =>
    let env := d.bindGivens p.givens
    d.given.all (g.has env) && d.projection.labels.any (d.bindsResult g env key)

/-! ## The distribution rules -/

/-- The rule's user query, run with the facts `a` gives the share
specification's givens, by name; none if the rule has no user query, or `a`
leaves one of them unbound. -/
def Rule.userProof (R : Rule) (a : Env) : Option Proof :=
  R.user.bind fun q => (R.share.given.mapM fun l => a l.name).map fun givens => { spec := q, givens }

/-- The rule, with its share specification's givens given the facts of `a`,
names the reader `u` on `g`: it shares with everyone, or `u` is a user its
user query yields. A rule with a user query never names an anonymous reader
(`none`), and whether a rule names one reads no store (`Rule.names_none`).
The replicator checks the user query with `Proof.confirms` on a runnable
user query (`Proof.runnable`; it is `Proof.yields` there,
`confirms_eq_yields`); one that is not runnable counts for nothing. -/
def Rule.names (R : Rule) (g : Graph) (u : Option User) (a : Env) : Bool :=
  R.user.isNone || (R.userProof a).any fun q => q.runnable && u.any (q.confirms g)

/-- **The rule's share specification can be cut** (jinaga-spec#165 T15):
every descendant is well formed and every match at any depth has a path
condition, the loader's first two checks (`Rule.check`). Placed onto its
givens it is then too (`Rule.Cuttable.placed`), so that each of its feeds
reads only what its feeds deliver (`dependentFeeds_local`). A rule that fails
it has no feeds (`Rule.cut`). -/
def Rule.isCuttable (R : Rule) : Bool := isWellFormedDeep R.share && isRootedDeep R.share

/-- **Every feed of the rule** (jinaga-spec#165 T15): its share specification's
feed form (`Specification.feedForm`: placed onto its givens, renamed apart,
collapsed), cut G (`Specification.feeds`, T18b), products included. What
Tupled(u, G) reads (`Policy.Tupled`): a joined feed's filters read the
facts of the excluding feeds that back them, joined or not. None when the
share cannot be cut (`Rule.isCuttable`). -/
def Rule.cut (R : Rule) : List Specification := if R.isCuttable then R.share.feedForm.feeds else []

/-- **The rule's feeds**: the feeds of its cut (`Rule.cut`) that are served
(`Specification.servedFeeds`): joined, or a grant product (jinaga-spec#165
T18b). The filter is per feed: a product the rule's specification cuts
costs that feed only, not the rule's other feeds (vector
`dependent-unestablished-writing`). No writing is enumerated: the rule
establishes the served feeds of every read with its share's feed form
(`Rule.shares_read`). In another order it need not: where two matches each
join a given the other does not, the one written first is the grant, and
the two writings cut other feeds (`docs/tiers.md`, T18b); the dependent
cut's rule shares every reordering (`Rule.sharesBy_read_reorders`). -/
def Rule.feeds (R : Rule) : List Specification := if R.isCuttable then R.share.feedForm.servedFeeds else []

/-- The rule's **established feeds** (jinaga-spec#134): one feed of each
class of its feeds (`Rule.feeds`), two being one class when they use the
same givens and are equivalent with each given paired with itself
(`establish`, `Specification.SameFeed`). Each is a canonical, joined feed of
the rule, and every canonical feed of the rule is one of them
(`Rule.established_spec`). The same for the life of a policy: an
implementation computes them once, when it loads the policy. -/
def Rule.established (R : Rule) : List Specification := establish R.feeds

/-- Of the established feeds `es`, those the pre-checks leave for the
requested feed `f` (`Rule.candidates`). -/
def candidatesIn (es : List Specification) (f : Specification) : List Specification :=
  es.filter fun e => f.countsAgree e && decide (f.request.size ≤ e.form.size) && f.histogramsAgree e

/-- Some of the established feeds `es` is one with `f`: the shape test
(`Rule.shares`), over any list of established feeds. -/
def sharesIn (es : List Specification) (f : Specification) : Bool :=
  (candidatesIn es f).any fun e => !(f.requestCorrespondences e).isEmpty

/-- The established feeds the pre-checks leave for the requested feed `f`: the
counts check (`Specification.countsAgree`), then the size check, the request
(`Specification.request`, collapsed) no larger than the feed, then the
histogram check (`Specification.histogramsAgree`). The only ones a
correspondence is computed to, none of them refusing one
(`Rule.correspondences_candidates`). None when `f` has more facts than every
established feed (`Rule.candidates_larger`). What a request costs is bounded
by the established feeds alone (`Rule.request_cost`). -/
def Rule.candidates (R : Rule) (f : Specification) : List Specification := candidatesIn R.established f

/-- The ways the rule `R` may cover the feed `f`: for each established feed
`f'` the pre-checks leave (`Rule.candidates`) and each correspondence of
`f` to `f'`, found by labelling the request
(`Specification.requestCorrespondences`: those of
`Specification.correspondences`, `Canonical.lean`), every one,
the facts it gives `f'`'s givens, which are the share specification's givens
of the same names. Only the assignments some correspondence fixes are tried,
never every one that matches by type (jinaga/jinaga.js#477). They are those
of every feed of the rule (`Rule.mem_assignments`). -/
def Rule.assignments (R : Rule) (f : Proof) : List Env :=
  (R.candidates f.spec).flatMap fun f' =>
    (f.spec.requestCorrespondences f').map fun γ => assignment γ (f.spec.bindGivens f.givens)

/-- The rule `R` covers the feed `f` for `u` on `g`: some feed of the
rule is one with `f` (`Specification.correspondences`: the same canonical
form, tuple included), and the rule names `u` under the assignment that
correspondence fixes (`Rule.covers_iff`). -/
def Rule.covers (R : Rule) (u : Option User) (f : Proof) (g : Graph) : Bool :=
  (R.assignments f).any (R.names g u)

/-- Some established feed of the rule is one with `f`: the shape test,
which reads no graph. -/
def Rule.shares (R : Rule) (f : Specification) : Bool := sharesIn R.established f

/-- The proof has a feed, and every feed is one with some rule's feed:
the shape test, which reads no graph. A read that fails it is refused on
every store (`denied_final`, `readFacts_final`). -/
def Policy.shares (P : Policy) (p : Proof) : Bool :=
  !p.feeds.isEmpty && p.feeds.all fun f => P.rules.any (·.shares f.spec)

/-- The distribution rules let `u` run the proof on `g`: it has a feed, and
some rule covers each one; different feeds may be covered by different rules.
A specification with no feeds is refused. -/
def Policy.distributes (P : Policy) (u : Option User) (p : Proof) (g : Graph) : Bool :=
  !p.feeds.isEmpty && p.feeds.all fun f => P.rules.any (·.covers u f g)

/-! ## Content: the rules' own specifications (jinaga-spec#88) -/

/-- What the content read runs of a rule's descendant `d`: its matches, run
with only the givens they use (so that no other given need be bound), and
projecting every unknown, whatever `d` projects. -/
def Specification.keySpec (d : Specification) : Specification :=
  { given := d.usedGiven, matchList := d.matchList,
    projection := .composite (d.matchList.map fun m => .fact m.unknown.name m.unknown.name) }

/-- `d.keySpec`, run with the facts `a` gives its givens, by name; none if
`a` leaves one unbound. -/
def Specification.keyProof (d : Specification) (a : Env) : Option Proof :=
  (d.usedGiven.mapM fun l => a l.name).map fun givens => { spec := d.keySpec, givens }

/-- The check on a rule's descendant `d` before the content read runs it:
its key specification is well formed, so `Proof.confirms` reads it as
`Proof.yields` (`confirms_eq_yields`), and it names no reserved label
(`rule-declares-reserved-label`). Not that it is connected: whether its
feeds are joined depends on the order its matches are written in, which the
canonical form a rule is matched by forgets, and the read evaluates `d`, it
does not serve it as feeds (`returns_indistinguishable`, jinaga-spec#94).
This check is invariant under writing the matches in any order the scope
allows, the conditions in any order, and the unknowns under any legal names.
Every descendant of a rule the loader accepts (`Rule.check`, jinaga-spec#101)
passes it (`Rule.check_keyRunnable`, `Proofs/PolicyCheck.lean`); the read
still checks it, since it runs on any policy. -/
def Specification.isKeyRunnable (d : Specification) : Bool := isWellFormedDeep d.keySpec

/-! ## Validating a policy at load (jinaga-spec#101)

A replicator loads its policy once, and refuses one with a rule the theorems
do not cover, naming the rule and why (`Policy.check`), rather than serve
under it: a rule refused at each read would be silent to its author. The
checks are in the order a loader runs them, cheapest first. No check
refuses a rule for its size (jinaga-spec#113, #134): the policy's complexity
is its author's choice, paid once at load, and it bounds what a request costs
(`Rule.request_cost`). Each decides
a proposition (`Rule.check_eq_none`, `Proofs/PolicyCheck.lean`); T6 on the
content read (`admits_local`, `read_local`) is stated for a policy that
passes (`Policy.isValid`), and every other theorem holds for every policy.
The handlers do not ask it: they run on any policy, so the content read
still checks each rule's descendant (`Specification.isKeyRunnable`) and user
query (`Proof.runnable`) as it runs them. -/

/-- The rule's user query, if it has one, is runnable whatever facts its
givens are given (`Proof.runnable` of every `Rule.userProof`,
`Rule.userProof_runnable`): it takes as many givens as the share
specification, and passes `Specification.isRunnable`. Nothing is asked of its
feeds: a user query is run, never cut into feeds. -/
def Rule.userBound (R : Rule) : Bool :=
  R.user.all fun q => q.given.length == R.share.given.length && q.isRunnable

/-- Why the loader refuses a rule. -/
inductive RuleRefusal where
  /-- Some descendant of the share specification is not well formed
  (`isWellFormedDeep`): a label out of scope, declared again where another
  declaration of it is in scope, or reserved (`rule-declares-reserved-label`). -/
  | notWellFormed
  /-- Some match, at any depth, has no path condition (`isRootedDeep`), which
  jinaga.js's parser refuses. -/
  | notRooted
  /-- The user query is not one `Proof.runnable` passes with the share
  specification's givens: it takes another number of givens, or some
  descendant of it is not well formed, not connected, or has a match with no
  path condition (`Rule.userBound`). `Rule.names` counts such a query for
  nothing, so the rule would name nobody; jinaga.js refuses it when it loads
  the rule (`rule-user-query-without-a-path`). -/
  | userNotBound
  /-- A grant is written after what it grants, at some level of the share's
  form (`Specification.isGrantsBefore`, jinaga-spec#165 T18b): cut G holds a
  host's grants in the walk's own states, and the walk has not reached it.
  For the developer: *write a grant before what it grants*. -/
  | grantAfter
  /-- A grant is written as a positive condition on its host
  (`Specification.isGrantsOutside`, `withhold-revoked-grant-on-the-match`):
  its feeds and its host's would guard each other, and a replica would not
  converge. For the developer: *write a grant as a match of its own*. -/
  | grantInside
deriving DecidableEq, Repr

/-- The loader's check of a rule: the first refusal, in the order a loader
runs them, or none. -/
def Rule.check (R : Rule) : Option RuleRefusal :=
  if !isWellFormedDeep R.share then some .notWellFormed
  else if !isRootedDeep R.share then some .notRooted
  else if !R.userBound then some .userNotBound
  else if !(withDistinctLabels R.share.feedForm).isGrantsBefore then some .grantAfter
  else if !(withDistinctLabels R.share.feedForm).isGrantsOutside then some .grantInside
  else none

/-- The loader's check of a policy: the first rule it refuses, by its index
in `rules`, and why; none if it loads. -/
def Policy.check (P : Policy) : Option (Nat × RuleRefusal) :=
  P.rules.zipIdx.findSome? fun (R, i) => R.check.map (i, ·)

/-- The policy loads: no rule is refused (`Policy.check_eq_none`). -/
def Policy.isValid (P : Policy) : Bool := P.rules.all (·.check.isNone)

/-- The ways the rule's share specification matches the proof: for each
descendant `d` of the proof's specification, each descendant `d'` of the share
specification, and each correspondence of `d` to `d'`
(`Specification.correspondences`: the same canonical form, conditions and
tuple included), `d'` and the facts that correspondence gives its givens.
A descendant of the share specification has its givens, so the rule's user
query reads the same assignment. -/
def Rule.contentMatches (R : Rule) (p : Proof) : List (Specification × Env) :=
  p.spec.descendants.flatMap fun d => R.share.descendants.flatMap fun d' =>
    (d.correspondences d').map fun γ => (d', assignment γ (d.bindGivens p.givens))

/-- The rule returns `key` to `u` through the proof on `g`: some way it matches
the proof names `u`, and, under that assignment, the rule's descendant has a
solution that binds one of its unknowns to `key` (`Proof.confirms` on
`Specification.keyProof`, once `Specification.isKeyRunnable` passes). The
rule's descendant is not asked to be connected (`isConnectedDeep`), as the
reader's proof is (`Proof.bound`): see `Specification.isKeyRunnable`. -/
def Rule.returns (R : Rule) (g : Graph) (u : Option User) (key : FactId) (p : Proof) : Bool :=
  (R.contentMatches p).any fun (d, a) =>
    R.names g u a && (d.isKeyRunnable && (d.keyProof a).any (·.confirms g key))

/-- The rules let `u` read the content of `key` with the proof on `g`: some
rule returns it. -/
def Policy.admits (P : Policy) (g : Graph) (u : Option User) (key : FactId) (p : Proof) : Bool :=
  P.rules.any (·.returns g u key p)

/-- Some way some rule matches the proof names `u` on `g`. -/
def Policy.names (P : Policy) (g : Graph) (u : Option User) (p : Proof) : Bool :=
  P.rules.any fun R => (R.contentMatches p).any fun (_, a) => R.names g u a

/-- Some rule's share specification matches the proof: the shape test, which
reads no graph. A read that fails it is refused on every store
(`denied_final`). -/
def Policy.matches (P : Policy) (p : Proof) : Bool :=
  P.rules.any fun R => !(R.contentMatches p).isEmpty

/-- Some rule with a user query matches the proof: whether a token could
change the decision (jinaga-spec#118). It reads no graph and no reader. When
it fails, the rules admit an anonymous reader exactly when they admit any
user (`admits_token_useless`), so a refusal is final for every reader. -/
def Policy.matchesNamed (P : Policy) (p : Proof) : Bool :=
  P.rules.any fun R => R.user.isSome && !(R.contentMatches p).isEmpty

/-- **Reactive** (RR-6): the reader is a user, some rule's share
specification matches the proof, but no way it does names `u` on `g` now. This is jinaga-server's distinction
between `reactive` and `denied` (`POST /feeds`): the state is read from the
givens through the rules' user queries (`Proof.confirms`), and the shape is
`Policy.matches`, which reads no graph.

A proof no rule matches is never admitted, on any store, so it is denied at
once (`denied_final`, `Proofs/ContentHold.lean`). Only the naming half holds a
read: a reader some rule names whose key no such rule returns is refused at
once (RR-5), as by `read`. An anonymous reader is never Reactive: which
rules name it reads no store (`Rule.names_none`), so no save changes which
rules name it, and a read is refused at once, with 401 if some rule with a
user query matches it (`Policy.matchesNamed`, jinaga-spec#118). A later save may still admit it, as it may any reader
whom a matching rule names, by binding the key. -/
def Policy.reactive (P : Policy) (u : Option User) (p : Proof) (g : Graph) : Bool :=
  u.isSome && P.matches p && !P.names g u p

/-- The replicator's state: the fact store, and the objects by content key. -/
structure Replicator where
  store : Graph
  objects : List (FactId × Bytes)

def Replicator.empty : Replicator := { store := [], objects := [] }

/-- An endpoint's answer. -/
inductive Response where
  /-- 200, with the object. -/
  | ok (o : Bytes)
  /-- 201: stored. -/
  | stored
  /-- 200: the same key was already stored (RW-8). -/
  | alreadyStored
  /-- 400: the proof is not bound (RR-1, `Proof.bound`). -/
  | badRequest
  /-- 401, with the challenge `WWW-Authenticate: Bearer`: no token, for a
  write (RW-1), or for an anonymous read no rule admits (jinaga-spec#118). -/
  | unauthenticated
  /-- 403 (RW-4, RR-5). -/
  | forbidden
  /-- 404 `not_uploaded`: authorized, but no object is stored (RR-7). -/
  | notUploaded
  /-- The content fact is not in the store, and the request did not carry it
  (RW-2). -/
  | factMissing
  /-- 422: not a content-bearing type (RW-3), or the bytes do not match the
  content hash (RW-5). -/
  | unprocessable
  /-- 413: the object breaks the declared constraints (RW-6). -/
  | tooLarge
  /-- 409, with Retry-After: a held read still Reactive at its deadline (RR-6). -/
  | undecided
deriving DecidableEq, Repr

/-- `PUT /content/{key}`: store `o` under `key`. The user is the one behind the
token, if it is valid. The writer must be authorized to create the fact
(RW-4), and the bytes must hash to the fact's content hash (RW-5), before
anything is stored. A repeat upload leaves the stored object in place (RW-8).

The writer is checked as soon as the fact is found, so a writer who may not
create it learns only that it is in the store (which naming its key implies
they know), not whether its type is content-bearing or an object is stored.
Only the fact being missing (RW-2) is answered first: there is no fact to
authorize.

The constraints (RW-6) are checked before the hash (RW-5): an oversized stream
is aborted with 413 before all of it has arrived, so before its hash is known.
Bytes that are both too large and mismatched get 413. -/
def Replicator.write (P : Policy) (r : Replicator) (user : Option User) (key : FactId) (o : Bytes) :
    Replicator × Response :=
  match user with
  | none => (r, .unauthenticated)
  | some u =>
    match r.store.factOf key with
    | none => (r, .factMissing)
    | some f =>
      if !P.mayCreate u r.store f then (r, .forbidden)
      else match P.contentHash f with
      | none => (r, .unprocessable)
      | some h =>
        if !P.fits f o then (r, .tooLarge)
        else if P.hash o != h then (r, .unprocessable)
        else match r.objects.lookup key with
          | some _ => (r, .alreadyStored)
          | none => ({ r with objects := (key, o) :: r.objects }, .stored)

/-- A read the rules refuse: 401 to an anonymous reader when a token could
help (`tokenHelps`: some rule with a user query matches the proof), and
otherwise 403, to a user and to an anonymous reader alike (jinaga-spec#118). -/
def Response.refused (u : Option User) (tokenHelps : Bool) : Response :=
  if u.isNone && tokenHelps then .unauthenticated else .forbidden

/-- `POST /content/{key}/read`: the object under `key`, if some rule's share
specification matches the proof, names the reader, and binds the content fact
to an unknown on the current store (RR-3, RR-4, `Policy.admits`).
Otherwise refused, whether or not an object is stored (RR-5): with 403 to
every reader if no rule's share specification matches the proof
(`Policy.matches`, which reads no store, so no reader is admitted on any
store, `denied_final`); otherwise 403 to a user, and to an anonymous reader
(`none`, jinaga-spec#118) 401 if some rule with a user query matches the
proof (`Policy.matchesNamed`), since a token may then help, and 403 if none
does, since a token changes no decision (`admits_token_useless`). Both tests
read no store. The object is looked up by its content key alone (ST-1). The
bytes are not hashed again: `write` verified them. -/
def Replicator.read (P : Policy) (r : Replicator) (u : Option User) (key : FactId) (p : Proof) :
    Response :=
  if !p.bound then .badRequest
  else if !P.matches p then .forbidden
  else if !P.admits r.store u key p then .refused u (P.matchesNamed p)
  else match r.objects.lookup key with
    | none => .notUploaded
    | some o => .ok o

/-- The batch `B` is new to `g`: no fact of `g` has the id of a fact of `B`,
or names one as a predecessor (`Fresh`, `Proofs/Fresh.lean`; `isFresh_iff`).
A save does not check it: the batch it stores is fresh on every store a
history builds (`Replicator.save_fresh`). -/
def isFresh (g : Graph) (B : List Fact) : Bool :=
  B.all fun b => g.all fun x => x.id != b.id && x.predecessors.all (·.2 != b.id)

/-- Every predecessor a fact of `B` names is a fact of `g` or of `B`. So
`isClosed [] g` says the store `g` holds every predecessor of each fact it
holds (`isClosed_iff`). -/
def isClosed (g : Graph) (B : List Fact) : Bool :=
  B.all fun b => b.predecessors.all fun p => (g ++ B).any (·.id == p.2)

deriving instance DecidableEq for Fact

/-- The facts of the batch `B` a save onto `g` stores: each fact `g` does not
hold, once, in the order of `B`. jinaga.js's `MemoryStore.save` skips a fact
it holds or has seen earlier in the batch, and stores the rest. -/
def Graph.newIn (g : Graph) (B : List Fact) : List Fact := (B.filter (!g.contains ·)).eraseDups

/-- No fact of `g` or `B` other than a fact of `B` has its id
(`isIdsUnique_iff`). A fact's id stands for its hash, so two different facts
with one id are a collision. -/
def isIdsUnique (g : Graph) (B : List Fact) : Bool :=
  B.all fun b => (g ++ B).all fun x => x.id != b.id || x == b

/-- A save stores the facts `D` new to `g` only if each predecessor they name
is stored or among them, and none collides with a stored fact or another of
them: so the store holds each fact once, under its own id
(`Replicator.run_nodup`). -/
def Graph.accepts (g : Graph) (D : List Fact) : Bool := isClosed g D && isIdsUnique g D

/-- What changes the replicator's state: a batch of facts saved through the
normal path, or an upload. A read changes nothing. A save stores the facts of
the batch the store does not hold, each once (`Graph.newIn`), if they name no
predecessor outside the store and themselves and no two different facts share
an id; otherwise it stores nothing. So the store holds every predecessor of
each fact it holds (`Replicator.run_closed`), each fact once
(`Replicator.run_nodup`), and what a save adds is fresh
(`Replicator.save_fresh`). The fact store's own authorization is not
modelled, so the theorems hold against every store. -/
inductive Event where
  | save (B : List Fact)
  | write (user : Option User) (key : FactId) (o : Bytes)

def Replicator.step (P : Policy) (r : Replicator) : Event → Replicator
  | .save B => let D := r.store.newIn B; if r.store.accepts D then { r with store := r.store ++ D } else r
  | .write u key o => (r.write P u key o).1

/-- The state after a history of events, from an empty replicator. -/
def Replicator.run (P : Policy) (evs : List Event) : Replicator :=
  evs.foldl (Replicator.step P) .empty

end JinagaSpec
