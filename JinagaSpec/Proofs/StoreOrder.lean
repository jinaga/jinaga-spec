import JinagaSpec.Proofs.Noninterference
import JinagaSpec.Proofs.Maintain

/-!
# The store's order (jinaga-spec#101)

A replicator's store lists its facts in the order they arrived, and T6
(`Proofs/Noninterference.lean`) is stated for stores written `H ++ B`. These
theorems say the order plays no part: on two stores that hold the same facts,
an id naming at most one of them (content addressing gives that), every
endpoint gives the same answer, up to the order of what it lists:

* `Replicator.read_perm`: the content read, exactly;
* `Replicator.readFacts_perm`: the fact read, up to the order of rows
  (`ReadResponse.Same`);
* `Replicator.feed_perm`: the feed endpoint, as a set of tuples
  (`FeedResponse.Same`);
* `Replicator.load_perm`: `/load`, up to the order of the facts.

So T6's answers on `H ++ B` are those on any store that is a permutation of
it. Each endpoint reads the store only through which facts it holds and the
fact an id names (`Graph.Same`); `evaluate_perm` (`Proofs/Maintain.lean`) is
the same argument for `Specification.evaluate`.
-/
namespace JinagaSpec

/-- Two stores hold the same facts and find the same fact by id. -/
structure Graph.Same (g g' : Graph) : Prop where
  mem : ∀ x, x ∈ g ↔ x ∈ g'
  factOf : g.factOf = g'.factOf

theorem Graph.Same.of_perm {g g' : Graph} (h : g.Perm g') (hu : g.IdsUnique) : g.Same g' :=
  ⟨fun _ => h.mem_iff, factOf_congr (fun _ => h.mem_iff) hu⟩

theorem isEmpty_congr {α : Type} {l l' : List α} (h : ∀ x, x ∈ l ↔ x ∈ l') : l.isEmpty = l'.isEmpty := by
  rw [Bool.eq_iff_iff]; simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, h]

variable {g g' : Graph} (hs : g.Same g')
include hs

theorem Graph.Same.evalMatches (env : Env) (ms : List Match) (σ : Env) :
    σ ∈ evalMatches g env ms ↔ σ ∈ evalMatches g' env ms :=
  evalMatches_congr hs.mem hs.factOf ms env σ

theorem Graph.Same.has : g.has = g'.has := by
  funext env l; simp only [Graph.has, hs.factOf]

theorem Graph.Same.bindsResult (d : Specification) : d.bindsResult g = d.bindsResult g' := by
  funext env key l
  unfold Specification.bindsResult
  split
  · exact congrArg (! ·) (isEmpty_congr fun r => by simp only [Specification.evaluate, List.mem_map, hs.evalMatches])
  · exact congrArg (_ && ! ·) (isEmpty_congr (hs.evalMatches _ _))

theorem Graph.Same.confirms (p : Proof) (key : FactId) : p.confirms g key = p.confirms g' key := by
  simp only [Proof.confirms, hs.has, hs.bindsResult]

theorem Graph.Same.names (R : Rule) : R.names g = R.names g' := by
  funext u a; simp only [Rule.names, hs.confirms]

theorem Graph.Same.admits (P : Policy) : P.admits g = P.admits g' := by
  funext u key p; simp only [Policy.admits, Rule.returns, hs.names, hs.confirms]

theorem Graph.Same.covers (R : Rule) (u : User) (f : Proof) : R.covers u f g = R.covers u f g' := by
  simp only [Rule.covers, hs.names]

theorem Graph.Same.distributes (P : Policy) (u : User) (p : Proof) : P.distributes u p g = P.distributes u p g' := by
  simp only [Policy.distributes, hs.covers]

theorem Graph.Same.tuples (f : Specification) (env : Env) (t : List FactId) : t ∈ f.tuples g env ↔ t ∈ f.tuples g' env := by
  simp only [Specification.tuples, List.mem_map, hs.evalMatches]

omit hs in
theorem Graph.Same.readsAt (hs : g.Same g') : ∀ (p : Projection) (σ : Env) (r : Result), p.ReadsAt g σ r ↔ p.ReadsAt g' σ r
  | p, σ, .mk row cs => by
    rw [Projection.ReadsAt, Projection.ReadsAt]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x => forall_congr' fun hx => ?_
    have ih := fun τ r => Graph.Same.readsAt hs x.1.1.2 τ r
    simp only [hs.evalMatches, ih]
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children x.1.2

theorem Graph.Same.reads (s : Specification) (env : Env) (r : Result) : s.Reads g env r ↔ s.Reads g' env r := by
  simp only [Specification.Reads, Projection.Reads, hs.has, hs.evalMatches, hs.readsAt]

theorem Graph.Same.readsOf (s : Specification) (env : Env) (r : Result) :
    (∃ r' ∈ s.readsOf g env, r.SetEq r') ↔ ∃ r' ∈ s.readsOf g' env, r.SetEq r' := by
  rw [← reads_iff_readsOf, ← reads_iff_readsOf, hs.reads]

omit hs

/-! ## The endpoints -/

variable {P : Policy} {r r' : Replicator} (hp : r.store.Perm r'.store) (hu : r.store.IdsUnique)
include hp hu

/-- **The content read does not read the store's order.** -/
theorem Replicator.read_perm (ho : r.objects = r'.objects) (user : Option User) (key : FactId) (p : Proof) :
    r.read P user key p = r'.read P user key p := by
  simp only [Replicator.read, (Graph.Same.of_perm hp hu).admits, ho]

/-- **The fact read does not read the store's order**, up to the order of rows. -/
theorem Replicator.readFacts_perm (user : Option User) (p : Proof) :
    (r.readFacts P user p).Same (r'.readFacts P user p) := by
  have hs := Graph.Same.of_perm hp hu
  cases user with
  | none => rfl
  | some u =>
    simp only [Replicator.readFacts, hs.distributes]
    split
    · rfl
    · split
      · rfl
      · exact hs.readsOf _ _

/-- **The feed endpoint does not read the store's order**, as a set of tuples. -/
theorem Replicator.feed_perm (user : Option User) (f : Proof) : (r.feed P user f).Same (r'.feed P user f) := by
  have hs := Graph.Same.of_perm hp hu
  cases user with
  | none => rfl
  | some u =>
    simp only [Replicator.feed, hs.covers]
    split
    · exact hs.tuples _ _
    · rfl

/-- **`/load` does not read the store's order**, up to the order of the facts. -/
theorem Replicator.load_perm (served : Served) (u : User) (ids : List FactId) :
    (r.load served u ids).Perm (r'.load served u ids) := by
  have ha : r.store.ancestorsOf = r'.store.ancestorsOf := by
    have : r.store.preds = r'.store.preds := by funext y; simp only [Graph.preds, (Graph.Same.of_perm hp hu).factOf]
    funext ys; simp only [Graph.ancestorsOf, this, hp.length_eq]
  simp only [Replicator.load, ha]
  exact hp.filter _

end JinagaSpec
