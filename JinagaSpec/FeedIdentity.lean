import JinagaSpec.CanonKey

/-!
# A feed's identity (jinaga-spec#115)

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
(`Feed.key`), a list of numbers:

1. **Order the givens.** For an ordering `o` of the used givens with their
   start facts (`orderings`), write each given's type and start fact, in that
   order (`entryKey`).
2. **Key the form with its givens in that order**: the key of the canonical
   order of the form's nodes inside the givens in the order `o`
   (`Form.canon`, `Label.lean`), the canonical key and never the order itself,
   since which of several leaves of one key the search ends on depends on how
   it explores (`Feed.keyIn`).
3. **Take the least key** over the orderings. The givens' types and start
   facts come first, so only orderings that list them in the order of their
   keys need be tried (`Feed.candidates`, `sortedBy`); among those, which
   differ only on givens of one type with one start fact, the least key of
   the form. They are built directly (`sortedOrderings`): the givens of the
   least key in each order, followed by each such ordering of the rest, so
   the cost is the product of the factorials of the sizes of the groups of
   givens with one type and one start fact, not the factorial of their
   number. Two orderings of givens a symmetry of the form exchanges give
   the same key, so a symmetric feed has the same identity under every
   assignment its symmetries allow, whichever was picked.

**The identity** is the key written as a JSON array of decimal numbers with no
spaces, `[1,1,103,...]` (the serialization: `Feed.text`, `keyText`); its UTF-8
bytes hashed with SHA-512; the digest in URL-safe base64 (RFC 4648 §5: `-` and
`_` for `+` and `/`) without `=` padding. In jinaga.js's primitives that is
`urlSafe(computeStringHash(text))` (`src/util/encoding.ts`, and `urlSafe` of
`src/specification/feed-cache.ts`). It is **not** `computeObjectHash(key)`:
jinaga.js's `canonicalize` writes a top-level array as an object,
`{"0":...,"1":...}`, with its keys sorted as strings. The Lean model has no concrete hash: `lake exe vectors` computes it
with the reference SHA-512 of `JinagaSpec/Sha512.lean`, and the port with
Node's. A feed that cannot be put in canonical form
(`Specification.canonical`), or one of whose givens has no start fact, has no
identity (`Feed.of`).

**What is proved** (`Proofs/FeedIdentity.lean`): given the two halves of the
canonical key's iff (`CanonKeySound`, `CanonKeyComplete`, `CanonKey.lean`:
two canonical specifications' forms, their givens in two orders, have one key
exactly when they are one form under the correspondence of givens those orders
pair; jinaga-spec#114 is to prove them), two canonical
feeds have one key exactly when they are one form with the same start facts
under a correspondence of their givens (`Feed.key_eq_iff`); and the text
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

/-- A given's type and start fact. -/
def entryKey (e : Name × FactRef) : List Nat := nameKey e.1 ++ refKey e.2

/-- A given with its start fact as its key reads it: its type and start fact. -/
def typeAndStart (e : Label × FactRef) : Name × FactRef := (e.1.type, e.2)

/-- Every order of the items: each item first, followed by each order of the
rest. -/
def orderings {α : Type} [DecidableEq α] : List α → List (List α)
  | [] => [[]]
  | x :: xs => (x :: xs).attach.flatMap fun ⟨y, _⟩ => (orderings ((x :: xs).erase y)).map (y :: ·)
termination_by l => l.length
decreasing_by
  rw [List.length_erase_of_mem ‹_›]
  simp

/-- The items come in the order of their keys. -/
def sortedBy {α : Type} (key : α → List Nat) : List α → Bool
  | a :: b :: rest => decide (key a ≤ key b) && sortedBy key (b :: rest)
  | _ => true

theorem minByKey_mem {α : Type} (key : α → List Nat) : ∀ (x : α) (l : List α), minByKey key x l ∈ x :: l
  | x, [] => .head _
  | x, y :: ys => by
    rw [minByKey]
    rcases List.mem_cons.1 (minByKey_mem key (if key x ≤ key y then x else y) ys) with h | h
    · rw [h]; split <;> simp
    · exact .tail _ (.tail _ h)

/-- Leaving out the items of the least key leaves fewer. -/
theorem length_rest_lt {α : Type} (key : α → List Nat) (x : α) (xs : List α) :
    ((x :: xs).filter (key · != key (minByKey key x xs))).length < (x :: xs).length :=
  List.length_filter_lt_length_iff_exists.2 ⟨minByKey key x xs, minByKey_mem key x xs, by simp⟩

/-- The orderings of `l` that list it in the order of `key`, built directly:
the items of the least key, in each order, followed by each such ordering of
the rest. -/
def sortedOrderings {α : Type} [DecidableEq α] (key : α → List Nat) : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let k := key (minByKey key x xs)
    ((orderings ((x :: xs).filter (key · == k))).flatMap fun o =>
      (sortedOrderings key ((x :: xs).filter (key · != k))).map (o ++ ·))
termination_by l => l.length
decreasing_by exact length_rest_lt key x xs

/-- The orderings of the used givens the key is the least over: those that
list them in the order of their types and start facts. -/
def Feed.candidates (f : Feed) : List (List (Label × FactRef)) :=
  sortedOrderings (fun e => entryKey (typeAndStart e)) f.used

/-- The key of the feed with its used givens in the order `o`: their types and
start facts, then the canonical key of the form inside them. -/
def Feed.keyIn (f : Feed) (o : List (Label × FactRef)) : List Nat :=
  listKey entryKey (o.map typeAndStart) ++ (f.spec.form.canon (o.map (·.1.name))).2

/-- The least of the keys; the first, if several. -/
def leastKey : List (List Nat) → List Nat
  | [] => []
  | k :: ks => minByKey id k ks

/-- **The key of a feed**: the least over the orderings of its used givens. -/
def Feed.key (f : Feed) : List Nat := leastKey (f.candidates.map f.keyIn)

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
