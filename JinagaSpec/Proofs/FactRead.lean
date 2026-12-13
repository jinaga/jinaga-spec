import JinagaSpec.FactRead
import JinagaSpec.Proofs.Content
import JinagaSpec.Proofs.Flat
import JinagaSpec.Proofs.Reorder

/-!
# What a fact read returns (jinaga-spec#83)

* `readFacts_authorized`: a read returns results only to a reader (a user,
  or anonymous, jinaga-spec#118) whose proof is consistent with the distribution rules
  (`Policy.Consistent`, shared with the content read's SEC-1), and every fact
  any of its results names, at any depth, as a fact, a field or a hash, is
  bound to a projected label that is not an input
  (`Proof.Includes`), or is an ancestor of such a fact on the store
  (`Graph.Ancestor`) (`Policy.FactReadAuthorized`).
* `readFacts_feedless`: a bound proof with no feeds is refused 403.
* `readFacts_final`: a bound proof with no feeds, with a feed no rule
  shares, or whose projection `projectsOutputs` refuses, is refused 403 on
  every store and to every reader, anonymous included (jinaga-spec#118).
* `readFacts_unauthenticated`, `readFacts_forbidden`: exactly when a read is
  answered 401 and when 403.
* `readFacts_bound`: on a bound proof, the answer depends on the store only
  through `Policy.distributes` and the results.

The step from the structural check to the store is `projectsOutputs_sound`:
a path condition `m->roles = l` holds on every solution
(`evalMatches_path`), and a walk reaches only the fact it starts from or its
ancestors (`Graph.walk_ancestor`).
-/
namespace JinagaSpec

/-- `a` is an ancestor of `x` on `g`: a predecessor of it, transitively. -/
inductive Graph.Ancestor (g : Graph) : FactId → FactId → Prop
  | pred {a x : FactId} {f : Fact} {role : Name} : g.factOf x = some f → (role, a) ∈ f.predecessors → Ancestor g a x
  | trans {a y x : FactId} : Ancestor g a y → Ancestor g y x → Ancestor g a x

/-- A walk reaches the fact it starts from, or an ancestor of it. -/
theorem Graph.walk_ancestor {g : Graph} : ∀ {roles : List Role} {u x : FactId},
    x ∈ g.walk u roles → x = u ∨ g.Ancestor x u
  | [], _, _, h => .inl (by simpa [Graph.walk] using h)
  | role :: roles, u, x, h => by
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 h
    have hp : g.Ancestor p u := by
      unfold Graph.step at hp
      split at hp
      · cases hp
      · obtain ⟨⟨r, _⟩, hr, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hp).1
        exact .pred ‹_› (List.mem_filter.1 hr).1
    exact .inr ((walk_ancestor hx).elim (· ▸ hp) (.trans · hp))

/-- Every path condition of a solution's matches holds on the solution, when
the matches are scoped and well named: a later match never binds a label an
earlier one's condition reads. -/
theorem evalMatches_path {g : Graph} : ∀ {S : List Name} {ms : List Match} {env σ : Env},
    ScopedMatches S ms → WellNamedMatches S ms → σ ∈ evalMatches g env ms →
    ∀ mt ∈ ms, ∀ pc, Condition.path pc ∈ mt.conditions → pc.holds g σ mt.unknown.name = true
  | _, [], _, _, _, _, _, _, hm, _, _ => by simp at hm
  | S, .mk u cs :: rest, _, _, ⟨hsc, hsr⟩, ⟨_, _, _, hwr⟩, hσ, mt, hm, pc, hpc => by
    obtain ⟨f, -, -, hc, hr⟩ := mem_evalMatches_cons.1 hσ
    rcases List.mem_cons.1 hm with rfl | hm
    · have hu := evalMatches_frame hr _ fun h => wellNamed_names_notin hwr _ h List.mem_cons_self
      have hl := evalMatches_frame hr _ fun h =>
        wellNamed_names_notin hwr _ h (List.mem_cons_of_mem _ (scopedConditions_mem hsc hpc))
      simpa [holds, PathCondition.holds, hu, hl] using (allHold_iff cs).1 hc _ hpc
    · exact evalMatches_path hsr hwr hr mt hm pc hpc

/-- The proof includes `key` on `g`: some result of a descendant of the
specification, its givens held, binds to `key` a projected label that is not
an input, neither a given nor equated with one by the matches. -/
def Proof.Includes (p : Proof) (g : Graph) (key : FactId) : Prop :=
  ∃ d ∈ p.spec.descendants, d.given.all (g.has (d.bindGivens p.givens)) = true ∧
    ∃ l ∈ d.projection.labels, d.isInput l = false ∧
      ∃ σ ∈ evalMatches g (d.bindGivens p.givens) d.matchList, σ l = some key

/-- **The structural check is sound.** If every projected label names an
output or is reached from one (`projectsOutputs`), every fact the proof
yields is included, or an ancestor of an included fact. -/
theorem projectsOutputs_sound {p : Proof} (hwf : ∀ d ∈ p.spec.descendants, WellFormed d)
    (ho : p.spec.projectsOutputs = true) (hy : p.yields g x = true) :
    p.Includes g x ∨ ∃ y, p.Includes g y ∧ g.Ancestor x y := by
  obtain ⟨d, hd, hg, l, hl, σ, hσ, hx⟩ := (p.yields_iff_exists g x).1 hy
  have hin : ∀ m ∈ d.projection.labels, d.isInput m = false → ∀ y, σ m = some y → p.Includes g y :=
    fun m hm hi y hy => ⟨d, hd, hg, m, hm, hi, σ, hσ, hy⟩
  cases hi : d.isInput l
  · exact .inl (hin l hl hi x hx)
  · simp only [Specification.projectsOutputs, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true, Bool.and_eq_true] at ho
    obtain ⟨m, hm, hmi, hr⟩ := (ho d hd l hl).resolve_left (by simp [hi])
    simp only [Specification.reaches, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨mt, hmt, rfl, c, hc, hpc⟩ := hr
    cases c with
    | existential => simp at hpc
    | path pc =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hpc
      have h := evalMatches_path (hwf d hd).inScope (hwf d hd).wellNamed hσ mt hmt pc hc
      simp only [PathCondition.holds, hpc.1, hpc.2, hx] at h
      cases hm' : σ mt.unknown.name with
      | none => simp [hm'] at h
      | some y =>
        have hw : x ∈ g.walk y pc.rolesLeft := by simpa [hm', Graph.walk] using h
        exact (Graph.walk_ancestor hw).elim (fun h => .inl (hin _ hm hmi _ (h ▸ hm')))
          fun h => .inr ⟨y, hin _ hm hmi y hm', h⟩

/-- What a fact read by the reader `u` with `p`, answered with `rs`, says on
`g`: the proof is consistent with the rules for `u` (`Policy.Consistent`, as
for content; for an anonymous reader, through rules with no user query
alone); and every fact a result names, at any depth, is included
(`Proof.Includes`: bound to a projected label that is not an input), or is an
ancestor of an included fact. -/
def Policy.FactReadAuthorized (P : Policy) (g : Graph) (u : Option User) (p : Proof) (rs : List Result) : Prop :=
  P.Consistent g u p ∧
    ∀ r ∈ rs, ∀ x, r.Names x → p.Includes g x ∨ ∃ y, p.Includes g y ∧ g.Ancestor x y

/-- On a bound proof, the read is decided by the checks that read no store
(`Policy.shares`, `projectsOutputs`), then by `Policy.distributes`, and an
admitted read returns the specification's results. So the answer depends on
the store only through the rules' user queries and the results. -/
theorem readFacts_bound {P : Policy} {r : Replicator} (hb : p.bound = true) :
    r.readFacts P u p = if !(P.shares p && p.spec.projectsOutputs) then .forbidden
      else if !P.distributes u p r.store then .refused u
      else .results (p.spec.readsOf r.store (p.spec.bindGivens p.givens)) := by
  simp [Replicator.readFacts, hb]

/-- **The refusals (jinaga-spec#118).** A fact read is answered 401, with
the challenge `WWW-Authenticate: Bearer`, exactly when the reader is
anonymous, the proof bound and passing the checks that read no store, and
the rules do not let the reader run it. -/
theorem readFacts_unauthenticated {P : Policy} {r : Replicator} :
    r.readFacts P u p = .unauthenticated ↔ u = none ∧ p.bound = true ∧
      (P.shares p && p.spec.projectsOutputs) = true ∧ P.distributes u p r.store = false := by
  unfold Replicator.readFacts
  cases p.bound; · simp
  cases P.shares p && p.spec.projectsOutputs; · simp
  cases P.distributes u p r.store <;> cases u <;> simp [ReadResponse.refused]

/-- A fact read is answered 403 exactly when the proof is bound and either
fails a check that reads no store, whoever reads it, or the reader is a user
the rules do not let run it. -/
theorem readFacts_forbidden {P : Policy} {r : Replicator} :
    r.readFacts P u p = .forbidden ↔ p.bound = true ∧
      ((P.shares p && p.spec.projectsOutputs) = false ∨ u.isSome = true ∧ P.distributes u p r.store = false) := by
  unfold Replicator.readFacts
  cases p.bound; · simp
  cases P.shares p && p.spec.projectsOutputs; · simp
  cases P.distributes u p r.store <;> cases u <;> simp [ReadResponse.refused]

/-- **Soundness** (jinaga-spec#83). A fact read returns results only as
`Policy.FactReadAuthorized` says. -/
theorem readFacts_authorized {P : Policy} {r : Replicator} (h : r.readFacts P u p = .results rs) :
    P.FactReadAuthorized r.store u p rs := by
  cases hb : p.bound
  · simp [Replicator.readFacts, hb] at h
  rw [readFacts_bound hb] at h
  split at h; · cases h
  split at h; · cases u <;> cases h
  cases h
  rename_i ho hd
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at ho hd
  exact ⟨distributes_consistent hd, fun res hr x hn => projectsOutputs_sound (p.bound_iff.1 hb).1.2.1 ho.2
    ((yields_iff_reads p r.store x).2 ⟨res, reads_of_mem_readsOf hr, hn⟩)⟩

/-- **No feeds, no read.** A bound proof with no feeds is refused with 403,
whoever reads it and whatever the rules. -/
theorem readFacts_feedless {P : Policy} {r : Replicator} (hf : p.spec.feedForm.feeds = []) (hb : p.bound = true) :
    r.readFacts P u p = .forbidden := by
  simp [readFacts_bound hb, Policy.shares, Proof.feeds, hf]

/-- **Noninterference.** A bound proof with no feeds, or with a feed no rule
shares (`Policy.shares`), or whose projection `projectsOutputs` refuses, is
refused with 403 on every store and to every reader: the refusal is final,
reveals nothing about the store, and no token would lift it. -/
theorem readFacts_final {P : Policy} (hb : p.bound = true)
    (hs : P.shares p = false ∨ p.spec.projectsOutputs = false) (r : Replicator) :
    r.readFacts P u p = .forbidden := by
  rcases hs with hs | hs <;> simp [readFacts_bound hb, hs]

end JinagaSpec
