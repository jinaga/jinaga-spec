import JinagaSpec.CanonKey

/-!
# A feed's identity (jinaga-spec#115, #129)

A replicator gives each feed a client subscribes to an identity, which the
client sends back to read it (`GET /feeds/{hash}`), and by which a replicator
keys and coalesces the feeds it serves. More than one party computes it: the
replicator that hands it out, another replicator the client later reads from,
and jinaga.js's in-process distribution. So it must be computed alike by every
implementation, byte for byte (`docs/compliance.md`, "The isomorphism
standard"), and it must relate exactly the feeds that distribution treats as
one: two feeds of one canonical form (`Canonical.lean`) with the same start
facts under a correspondence of their givens.

So the identity is taken of the feed's canonical form (`Specification.form`),
not of its normal form (`NormalForm.lean`): the form merges an alias written
by hand (`e = d` after a path), as distribution does, where the normal form
keeps it; and the form lets givens correspond, where the normal form keeps
them by position.

A feed (`Feed`) is a list of matches and its givens, each with the fact it
starts from (`FactRef`, the fact's type and hash, as the wire names it). Only
the givens its matches use count (`Feed.used`), as only they are in its form
(`Specification.usedGiven`). Its identity is a hash of its **key**
(`Feed.key`), a list of numbers: the canonical key (`Form.canon`,
`Label.lean`) of the feed's form **with its used givens as nodes** too
(`Feed.form`, `Form.withNodes`), inside no outer labels, **each given coloured
by its start fact** (`Feed.colour`). The search colours every node by its type
and that colour (`nodeKey`), so it tells givens apart by type and start fact
as refinement tells any nodes apart, and orders the givens and the form's own
nodes in one canonical labelling: no ordering of the givens is tried outside
it. The key is the canonical key and never the order itself, since which of
several leaves of one key the search ends on depends on how it explores. Two
givens a symmetry of the form exchanges, of one type and start fact, are one
orbit to the search, so a symmetric feed has the same identity under every
assignment its symmetries allow, whichever was picked; givens of one type and
one start fact that no symmetry exchanges are told apart by the form alone.

The canonical order numbers the givens (`Feed.canonGivens`): for two feeds of
one key, pairing their givens as their canonical orders number them is one
correspondence (`Feed.canonGivens_correspond`), which a reader of both feeds
can recover from the two numberings. jinaga-spec#134 needs every
correspondence, which this does not give.

**The identity** is the key written as a JSON array of decimal numbers with no
spaces, `[1,1,103,...]` (the serialization: `Feed.text`, `keyText`); its UTF-8
bytes hashed with SHA-512; the digest in URL-safe base64 (RFC 4648 §5: `-` and
`_` for `+` and `/`) without `=` padding. In jinaga.js's primitives that is
`urlSafe(computeStringHash(text))` (`src/util/encoding.ts`, and `urlSafe` of
`src/specification/feed-cache.ts`). It is **not** `computeObjectHash(key)`:
jinaga.js's `canonicalize` writes a top-level array as an object,
`{"0":...,"1":...}`, with its keys sorted as strings. The Lean model has no
concrete hash: `lake exe vectors` computes it with the reference SHA-512 of `JinagaSpec/Sha512.lean`, and the port with
Node's. A feed that cannot be put in canonical form
(`Specification.canonical`), or one of whose givens has no start fact, has no
identity (`Feed.of`).

**What is proved** (`Proofs/FeedIdentity.lean`, from what the canonical key
decides of a form whose nodes are coloured, `canon_sound`,
`Form.key_complete`): two canonical feeds have one key exactly when they are
one form with the same start facts under a correspondence of their givens
(`Feed.key_eq_iff`), with no hypothesis beyond the feeds' Bool checks; the
pairing of their givens in canonical order is such a correspondence
(`Feed.canonGivens_correspond`); and the text
determines the key (`keyText_inj`), so the same holds of the bytes hashed
(`Feed.text_eq_iff`). The hash is taken to be collision resistant; that is not
stated.

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-- A fact as the wire names it: its type and its hash. -/
structure FactRef where
  type : Name
  hash : String
deriving Repr, DecidableEq

/-- A feed with its start: each given with the fact it starts from, and the
matches. A feed has no projection (`asFeed`). -/
structure Feed where
  given : List (Label × FactRef)
  matchList : List Match

/-- The feed as a specification with no projection. -/
def Feed.spec (f : Feed) : Specification :=
  { given := f.given.map (·.1), matchList := f.matchList, projection := .composite [] }

/-- The feed of the specification `s` (its matches; its projection dropped)
starting from `start`, the fact of each given by name: none if a given has no
fact, or the specification cannot be put in canonical form. -/
def Feed.of (s : Specification) (start : List (Name × FactRef)) : Option Feed :=
  match s.given.mapM fun l => (start.lookup l.name).map ((l, ·)) with
  | some g => if ({ given := g, matchList := s.matchList } : Feed).spec.canonical then
      some { given := g, matchList := s.matchList } else none
  | none => none

/-- The givens the matches use, with their start facts. -/
def Feed.used (f : Feed) : List (Label × FactRef) :=
  f.given.filter fun e => (freeInMatches [] f.matchList).contains e.1.name

/-! ## The key -/

def refKey (r : FactRef) : List Nat := nameKey r.type ++ nameKey r.hash

/-- A given with its start fact as the key reads it: its type and start fact. -/
def typeAndStart (e : Label × FactRef) : Name × FactRef := (e.1.type, e.2)

/-- The form with the labels `gs` as nodes too, ahead of its own. -/
def Form.withNodes (gs : List Label) : Form → Form
  | .mk e ns ts es cs => .mk e (gs ++ ns) ts es cs

/-- **The feed's form with its used givens as nodes**, so that the search
orders them with the form's own nodes, inside no outer labels. -/
def Feed.form (f : Feed) : Form := f.spec.form.withNodes (f.used.map (·.1))

/-- The used given named `x`, with its start fact, if there is one. -/
def Feed.start (f : Feed) (x : Name) : Option (Label × FactRef) := f.used.find? (·.1.name == x)

/-- **The colour of a node**: a used given's start fact; no colour for any
other node. The search colours a node by its type and this (`nodeKey`), so a
given by its type and start fact. -/
def Feed.colour (f : Feed) (x : Name) : List Nat := ((f.start x).map (refKey ·.2)).getD []

/-- **The key of a feed**: the canonical key of its form with its givens as
nodes, each coloured by its start fact. -/
def Feed.key (f : Feed) : List Nat := (f.form.canon [] f.colour).2

/-- The used givens in the order the canonical labelling numbers them. Two
feeds of one key correspond by pairing these place by place
(`Feed.canonGivens_correspond`). -/
def Feed.canonGivens (f : Feed) : List (Label × FactRef) := (f.form.canon [] f.colour).1.filterMap f.start

/-- A key as a JSON array of decimal numbers, with no spaces: `[1,1,103]`. -/
def keyText (k : List Nat) : String := "[" ++ ",".intercalate (k.map toString) ++ "]"

/-- **The text the identity hashes**: the key, as a JSON array. -/
def Feed.text (f : Feed) : String := keyText f.key

/-! ## One form under a correspondence

What the key decides. Relations for the proofs (`Feed.key_eq_iff`); nothing
computes them. -/

/-- `f` and `g` are one form with the same start facts under a correspondence
of their used givens: orders `p` and `q` of them, of the same types and start
facts place by place, under whose pairing their forms are one. -/
def Feed.Corresponds (f g : Feed) : Prop :=
  ∃ p q : List (Label × FactRef), p.Perm f.used ∧ q.Perm g.used ∧ p.map typeAndStart = q.map typeAndStart ∧
    Form.EquivUnder ((p.map (·.1.name)).zip (q.map (·.1.name))) f.spec.form g.spec.form

end JinagaSpec
