import JinagaSpec.NormalForm

/-!
# A feed's identity (jinaga-spec#115)

A replicator gives each feed a client subscribes to an identity, which the
client sends back to read it (`GET /feeds/{hash}`), and by which a replicator
keys and coalesces the feeds it serves. More than one party computes it: the
replicator that hands it out, another replicator the client later reads from,
and jinaga.js's in-process distribution. So it must be a function of what the
feed reads, the same for every way of writing it, and computed alike by every
implementation, byte for byte (`docs/compliance.md`, "The isomorphism
standard").

A feed (`Feed`) is a list of matches and its givens, each with the fact it
starts from (`FactRef`, the fact's type and hash, as the wire names it). Its
identity is a hash of its **key** (`Feed.key`), a list of numbers:

1. **Name the givens by an ordering.** For an ordering `o` of the givens with
   their start facts (`orderings`), the `i`th given is named `g` followed by
   `i` (`givenName`), and every other label `x` is named `u` followed by `x`
   (`givenNaming`), so that no label takes a given's name. The givens are put
   in that order.
2. **Take the normal form** of the feed so named (`Specification.normalize`,
   `NormalForm.lean`, jinaga-spec#114): its unknowns named canonically, its
   matches and conditions sorted. Its key (`specKey`) is followed by the start
   facts in the order `o` (`refKey`): the start facts are indexed by the
   givens' places in the normal form (`Feed.keyIn`).
3. **Take the least key** over the orderings that list the givens by type
   (`Feed.candidates`, `sortedBy`): the key of the form comes first, so the
   orderings that give the least normal form are kept, and of those, the one
   whose start facts come least. Two orderings give the same normal form when
   an automorphism of the feed takes one to the other: a symmetric feed's
   givens may be assigned in each way its symmetries allow, and the least key
   is the same for every one of them, so the identity does not depend on which
   was picked.

Only orderings by type are tried: an ordering that is not sorted by type
gives a normal form whose givens' types come in a later order, so it never
gives the least key, and the identity reads what it would have read over
every ordering (checked on the vectors, not proved; the theorems are stated
for the identity as defined). The cost is a normal form for each ordering of
the givens of each type: one, for givens of different types.

**The identity** (`Feed.text`, then the hash) is the key written as a JSON
array of decimal numbers with no spaces, `[1,1,103,...]` (`Feed.text`); its
UTF-8 bytes hashed with SHA-512; the digest in the URL-safe base64 alphabet
(RFC 4648 §5: `-` and `_` for `+` and `/`) without `=` padding. That is
`computeFeedHash`'s digest and encoding (`urlSafe(computeObjectHash(...))`,
jinaga.js `src/specification/feed-cache.ts`), applied to the key: the JSON
canonical form of an array of numbers is the array as written. The Lean model
has no concrete hash: `Vectors.lean` computes it with the reference SHA-512 of
`JinagaSpec/Sha512.lean`, and the port with Node's.

**What is proved** (`Proofs/FeedIdentity.lean`): two feeds have one key
exactly when both are writings of one feed (`Feed.key_eq_iff`): every label,
givens included, renamed by a function injective on the feed's labels, then
the givens (with their start facts), the matches of every level and the
conditions of every match in any order (`Feed.Rewrites`). So a renamed or
reordered feed has the feed's identity (`Feed.key_rewrites`), and feeds of
different normal forms, or of one normal form with other start facts, have
different identities. The text determines the key (`keyText_inj`), so `Feed.text_eq_iff` is
`Feed.key_eq_iff` for the bytes that are hashed. The hash
is taken to be collision resistant; that is not stated.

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

/-- The feed of the specification `s` (its matches; its projection dropped)
starting from `start`, the fact of each given by name; none if a given has
no fact. -/
def Feed.of (s : Specification) (start : List (Name × FactRef)) : Option Feed :=
  (s.given.mapM fun l => (start.lookup l.name).map ((l, ·))).map fun g => { given := g, matchList := s.matchList }

/-- The feed as a specification with no projection. -/
def Feed.spec (f : Feed) : Specification :=
  { given := f.given.map (·.1), matchList := f.matchList, projection := .composite [] }

/-- The feed with each label `x`, givens included, named `ρ x`. -/
def Feed.rename (ρ : Name → Name) (f : Feed) : Feed :=
  { given := f.given.map fun e => ({ e.1 with name := ρ e.1.name }, e.2), matchList := relabelMatches ρ f.matchList }

/-! ## The key -/

def refKey (r : FactRef) : List Nat := nameKey r.type ++ nameKey r.hash

/-- The name of the `i`th given in an ordering. -/
def givenName (i : Nat) : Name := "g" ++ toString i

/-- The name of `x` once the givens are named in the order `o`: the `i`th
given `givenName i`, any other label `u` followed by its name. -/
def givenNaming (o : List Name) (x : Name) : Name :=
  match indexIn x o with
  | some i => givenName i
  | none => "u" ++ x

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

/-- The orderings of the givens the key is the least over: those that list
them by type. -/
def Feed.candidates (f : Feed) : List (List (Label × FactRef)) :=
  (orderings f.given).filter (sortedBy (nameKey ·.1.type))

/-- The feed with its givens in the order `o`, named by it. -/
def Feed.under (f : Feed) (o : List (Label × FactRef)) : Feed :=
  ({ f with given := o } : Feed).rename (givenNaming (o.map (·.1.name)))

/-- The key of the feed with its givens in the order `o`: the key of its normal
form, then its start facts in that order. -/
def Feed.keyIn (f : Feed) (o : List (Label × FactRef)) : List Nat :=
  specKey (f.under o).spec.normalize ++ listKey refKey (o.map (·.2))

/-- The least of the keys; the first, if several. -/
def leastKey : List (List Nat) → List Nat
  | [] => []
  | k :: ks => minByKey id k ks

/-- **The key of a feed**: the least over the orderings of its givens by type. -/
def Feed.key (f : Feed) : List Nat := leastKey (f.candidates.map f.keyIn)

/-- A key as a JSON array of decimal numbers, with no spaces: `[1,1,103]`. -/
def keyText (k : List Nat) : String := "[" ++ ",".intercalate (k.map toString) ++ "]"

/-- **The text the identity hashes**: the key, as a JSON array. -/
def Feed.text (f : Feed) : String := keyText f.key

/-! ## Writings of a feed

What the key forgets: which names the labels have, givens included, and the
order of the givens, of the matches of every level and of the conditions of
every match. Relations for the proofs (`Feed.key_eq_iff`); nothing computes
them. -/

/-- Every label of the feed: its matches' and its givens'. -/
def Feed.domain (f : Feed) : List Name := f.spec.labelsIn ++ f.given.map (·.1.name)

/-- `g` is `f` with its givens, the matches of every level and the conditions of
every match in any order; each given keeps its start fact. -/
def Feed.Reorders (f g : Feed) : Prop :=
  f.given.Perm g.given ∧ ∃ l, ReordersMatches f.matchList l ∧ l.Perm g.matchList

/-- `g` is `f` written again: its labels, givens included, renamed by a
function that names no two of them alike, then reordered. -/
def Feed.Rewrites (f g : Feed) : Prop :=
  ∃ ρ : Name → Name, (∀ x ∈ f.domain, ∀ y ∈ f.domain, ρ x = ρ y → x = y) ∧ (f.rename ρ).Reorders g

end JinagaSpec
