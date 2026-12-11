import JinagaSpec.ContentCache

/-!
# The reactive hold (RR-6, SEC-6)

A read whose result is Reactive (`Policy.reactive`: the rules do not admit the
reader now, but the proof has a feed, and every feed has a rule that could) is
not refused. It is held
for up to `n` ticks, and re-evaluated as facts are saved. It is answered with
the object, or 404 `not_uploaded`, once the rules admit it; with 403 once it
is no longer Reactive; and with 409 at its `n`-th tick if it is still Reactive
then, or at once if `n` is 0. A read that is not Reactive is answered at once,
as `Replicator.read` answers it.

A client that holds the content fact received it through a feed the rules
admitted, so on one replicator a valid client's read is Reactive only after a
revocation, or while its own granting save is in flight. Both are holds that
may end either way, which is why the hold exists; a replicator that does not
want to wait asks for 0 ticks.

Whether a read is held (`Policy.holds`) reads only the fact store, so how and
when a read ends does not depend on which objects are stored (SEC-5,
`held_noninterference`). The object is looked up when the read is answered,
so one uploaded while the read is held is served.

A save wakes only the held reads whose decision it may change: those whose
entry `Policy.invalidates` names, the cache's own test (`ContentCache.lean`).
By `admits_stable`, a save it does not name changes neither the decision nor
whether the read is Reactive, so this is the same as re-evaluating every held
read on every save (`wake_on_invalidates`), and lets a replicator reuse the
cache's inverse index for the hold.

`Proofs/ContentHold.lean` proves SEC-1 at the moment of every answer
(`held_authorized`), SEC-6 (`held_live`), that no read is refused while
Reactive (`held_not_forbidden`), SEC-5 for the hold (`held_noninterference`),
that a held read times out (`held_expires`), and `wake_on_invalidates`.

Written in the same portable subset as `Split.lean`.
-/
namespace JinagaSpec

/-- A read that asked to be held: the `id`-th request, by `user`, of `key` with
`proof`, answered 409 at the tick numbered `deadline` if it is still held. -/
structure Held where
  id : Nat
  user : Option User
  key : FactId
  proof : Proof
  deadline : Nat

/-- The read is held on the store `g`: with a bound proof, and Reactive (so
by a user: an anonymous reader is never Reactive). Reads only the fact
store. -/
def Policy.holds (P : Policy) (g : Graph) (user : Option User) (p : Proof) : Bool :=
  p.bound && P.reactive user p g

/-- Saving the fresh batch `B` onto `g` may change the held read's decision:
`Policy.invalidates` names its entry. -/
def Policy.wakes (P : Policy) (g : Graph) (B : List Fact) (h : Held) : Bool :=
  P.invalidates g B { user := h.user, proof := h.proof, key := h.key, admitted := false }

/-- The read endpoint with the hold: the replicator, the reads held, the ticks
passed and the requests handled. -/
structure Holding where
  replicator : Replicator
  held : List Held
  now : Nat
  count : Nat

def Holding.empty : Holding := { replicator := .empty, held := [], now := 0, count := 0 }

/-- Re-evaluate the held reads that `woken` selects, on `r`: each one no longer
held is answered as `read` answers it on `r`, objects looked up now. -/
def Holding.wake (P : Policy) (r : Replicator) (woken : Held → Bool) (held : List Held) :
    List Held × List (Held × Response) :=
  let (answered, kept) := held.partition fun h => woken h && !P.holds r.store h.user h.proof
  (kept, answered.map fun h => (h, r.read P h.user h.key h.proof))

/-- A request, and the answers it gives to reads that asked to be held: at
once, to a `hold` not held, and 409 to one held for no ticks; to the held
reads an accepted save wakes; and 409 to those whose deadline a tick reaches. -/
def Holding.step (P : Policy) (h : Holding) (q : Request) : Holding × List (Held × Response) :=
  let h' := { h with count := h.count + 1 }
  match q with
  | .event (.save B) =>
    let r := h.replicator.step P (.save B)
    let D := h.replicator.store.newIn B
    let (held, answers) := if h.replicator.store.accepts D then
      Holding.wake P r (P.wakes h.replicator.store D) h.held else (h.held, [])
    ({ h' with replicator := r, held }, answers)
  | .event e => ({ h' with replicator := h.replicator.step P e }, [])
  | .read .. => (h', [])
  | .hold user key p ticks =>
    let read : Held := { id := h.count, user, key, proof := p, deadline := h.now + ticks }
    if !P.holds h.replicator.store user p then (h', [(read, h.replicator.read P user key p)])
    else if ticks == 0 then (h', [(read, .undecided)])
    else ({ h' with held := h.held ++ [read] }, [])
  | .tick =>
    let (expired, held) := h.held.partition (·.deadline ≤ h.now + 1)
    ({ h' with held, now := h.now + 1 }, expired.map (·, .undecided))

/-- The state after a history of requests, from an empty replicator. -/
def Holding.run (P : Policy) (hs : List Request) : Holding :=
  hs.foldl (fun h q => (h.step P q).1) .empty

/-- The answers each request gives, in order, from `h`. -/
def Holding.answersFrom (P : Policy) : Holding → List Request → List (List (Held × Response))
  | _, [] => []
  | h, q :: hs => (h.step P q).2 :: answersFrom P (h.step P q).1 hs

end JinagaSpec
