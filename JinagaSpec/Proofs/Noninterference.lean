import JinagaSpec.Proofs.ContentCache
import JinagaSpec.Proofs.ContentHold

/-!
# Noninterference, in part (jinaga-spec#88, T6)

T6 says every response to `u` is a function of `u`'s own requests, which
rules name `u`, Relevant(u, G), and the objects of Returned(u, G). What is
proved:

* `read_objects_returned`: the content read's answer reads the objects only
  at a key the rules return to the reader. Two replicators with the same fact
  store, whose objects agree at the key wherever the rules return it to the
  reader, answer every read alike. So an object outside Returned(u, G),
  stored or not, changes no answer to `u`: not the status, not a 403 against
  a 404. `read_noninterference` (SEC-5) is the case of a reader no rule
  admits, and `read_isolated` (SEC-4) of objects under other keys.
* `cached_read_events`: through the cache, the answer depends on the saves
  and uploads alone, not on which reads came before it, by `u` or by anyone
  else. One user's decision does not reach another through the cache.
* `held_noninterference` (`Proofs/ContentHold.lean`): which held reads are
  answered, and when, does not depend on the objects.
* `denied_final` and `readFacts_final`: a refusal that reads only the
  specification is a refusal on every store.

What is not proved, and why:

* **The decision as a function of Relevant(u, G).** The content decision and
  the fact read's distribution check read the store through the rules' user
  queries and the rules' own specifications (`Policy.admits`,
  `Policy.distributes`). A user query reads facts that need not be in
  Relevant(u, G): the memberships of other users, say. T6 lists "which rules
  name `u`" among the inputs, so those reads are allowed, but stating the
  rest needs the decision factored into the naming and a part that reads only
  Relevant(u, G), and a proof that the key specification of a rule that names
  `u` reads only facts of that rule's feeds. That is the feed decomposition
  (`feeds_cover`) read for the key specification, and is open work
  (`docs/status.md`).
* **The feed endpoint and `/load`.** T1 and T2 (`Proofs/Serve.lean`) bound
  what they serve; that a page's contents depend on nothing else is not
  stated.
-/
namespace JinagaSpec

/-- **T6, content objects.** The content read's answer to `u` reads the
objects only at a key the rules return to `u`: two replicators with the same
fact store, whose objects agree at the key wherever the rules return it to
the reader, give the same answer. -/
theorem read_objects_returned {P : Policy} {r r' : Replicator} (hs : r.store = r'.store)
    (ho : ∀ u, user = some u → P.Returned r.store u key → r.objects.lookup key = r'.objects.lookup key) :
    r.read P user key p = r'.read P user key p := by
  cases user with
  | none => rfl
  | some u =>
    cases hb : p.bound
    · simp [Replicator.read, hb]
    · rw [Replicator.read_bound hb, Replicator.read_bound hb, ← hs]
      cases ha : P.admits r.store u key p
      · rfl
      · obtain ⟨R, hR, hr⟩ := List.any_eq_true.1 ha
        rw [ho u rfl ⟨R, hR, Rule.returns_sound hr⟩]

/-- **T6, the cache.** The cached replicator's answer depends on the saves and
uploads of the history alone, not on the reads before it, whoever made them. -/
theorem cached_read_events {P : Policy} {hs hs' : List Request}
    (he : hs.filterMap Request.event? = hs'.filterMap Request.event?) (user : Option User) (key : FactId) (p : Proof) :
    ((Cached.run P hs).read P user key p).2 = ((Cached.run P hs').read P user key p).2 := by
  rw [cached_read, cached_read, he]

end JinagaSpec
