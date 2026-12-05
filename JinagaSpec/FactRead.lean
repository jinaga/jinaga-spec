import JinagaSpec.Content

/-!
# Reading facts (`POST /read`, jinaga-spec#83)

A reader posts a specification and its givens, and gets the specification's
results: the facts its projection names, at every depth of child
specification, a field or a hash standing for the fact it is read from
(`Component.labels`). The content read (`Replicator.read`) is the same
endpoint narrowed to one fact; this is the endpoint that returns them all.

## The rule (jinaga-spec#83, restated 2026-12-03)

The read is admitted only when

1. **the proof is consistent with the distribution rules**, exactly as for
   content (`Policy.distributes`, `Content.lean`): at least one feed, and
   every feed has the canonical form of some rule's feed
   (`Specification.correspondences`), whose user query yields the reader
   under the assignment of givens that correspondence fixes (or the rule has
   none); different feeds may use different rules; and
2. **every label the projection names, at every depth, names an output or an
   ancestor of one** (`Specification.projectsOutputs`): it is not an input
   (`Specification.isInput`, `Canonical.lean`: not a given, and not equated
   with one by the matches), or a path condition
   `m->roles = l` of a projected label `m` that is not an input,
   in the same descendant, reaches it from `m`'s fact.

Then every fact the read returns is bound in a result to a label that
is not an input, or is an ancestor (a predecessor,
transitively) of such a fact (`readFacts_authorized`,
`Proofs/FactRead.lean`). A client holds a fact only with its predecessors (a
fact's hash includes theirs, and `/load` returns them for that reason), so the
ancestors reveal nothing the outputs do not.

The second clause is structural: it reads the specification, not the store,
so a refusal it causes reveals nothing about what the store holds, and is
final. It is a sufficient condition, not the requirement itself: it refuses
a label reached from an output only through an unprojected label, or only
from another descendant's output, though such a label also names an
ancestor of an output. Admitting those would mean reading the store to
decide, and a refusal would then reveal whether the result is empty.

A read whose proof has no feeds is refused, whatever the rules: there is no
vacuous success (`readFacts_feedless`). A read refused because it has no
feeds, a feed no rule shares (`Policy.shares`), or a
projection `projectsOutputs` refuses, is refused on every store
(`readFacts_final`). Every other answer depends on the store
only through `Policy.distributes`, that is through the rules' user queries,
and the results it returns (`readFacts_bound`).

A banned reader of `(u: User) { d: Doc [d->owner = u, !E { x: Ban [...] }] } => d`
is admitted and reads no rows (200, empty), since the result applies the
negation by definition: the vector `fact-read/ban-and-unban`.

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-- One of `m`'s own path conditions is `m->roles = l`: it walks nothing from
`l`, so on every solution `l`'s fact is `m`'s, or a predecessor of it,
transitively. -/
def Specification.reaches (d : Specification) (m l : Name) : Bool :=
  d.matchList.any fun mt => mt.unknown.name == m && mt.conditions.any fun
    | .path pc => pc.labelRight == l && pc.rolesRight.isEmpty
    | .existential .. => false

/-- Every label the specification projects, as a fact, a field or a hash, at
every depth of child specification, is not an input, or is reached
(`Specification.reaches`) from a projected label of the same descendant that
is not one. -/
def Specification.projectsOutputs (s : Specification) : Bool :=
  s.descendants.all fun d => d.projection.labels.all fun l =>
    !d.isInput l || d.projection.labels.any fun m => !d.isInput m && d.reaches m l

/-- The fact read's answer. -/
inductive ReadResponse where
  /-- 200, with the specification's results. -/
  | results (rs : List Result)
  /-- 400: the proof is not bound (`Proof.bound`). -/
  | badRequest
  /-- 401, with the challenge `WWW-Authenticate: Bearer`: refused, to an
  anonymous reader (jinaga-spec#118). -/
  | unauthenticated
  /-- 403: refused, to a user. -/
  | forbidden

/-- A fact read refused: 401 to an anonymous reader, 403 to a user. -/
def ReadResponse.refused (u : Option User) : ReadResponse :=
  if u.isNone then .unauthenticated else .forbidden

/-- `POST /read`: the proof's results, if the distribution rules let the
reader, a user or anonymous (jinaga-spec#118), run it (`Policy.distributes`)
and every label it projects names an output or an ancestor of one
(`Specification.projectsOutputs`). A proof that is not bound is refused with
400, as by `Replicator.read`. A proof that fails a check that reads no store
and no reader, `projectsOutputs` or the shape of its feeds
(`Policy.shares`), is refused with 403 to every reader: no store and no
token admits it (`readFacts_final`). Otherwise a reader the rules do not let
run it is refused, 403 to a user and 401 to an anonymous reader. The results
are read as a replica reads them (`Specification.readsOf`): none until every
given is held. -/
def Replicator.readFacts (P : Policy) (r : Replicator) (u : Option User) (p : Proof) : ReadResponse :=
  if !p.bound then .badRequest
  else if !(P.shares p && p.spec.projectsOutputs) then .forbidden
  else if !P.distributes u p r.store then .refused u
  else .results (p.spec.readsOf r.store (p.spec.bindGivens p.givens))

end JinagaSpec
