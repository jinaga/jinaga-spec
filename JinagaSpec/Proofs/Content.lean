import JinagaSpec.Content
import JinagaSpec.Proofs.Basic
import JinagaSpec.Proofs.Children
import JinagaSpec.Proofs.Exact
import JinagaSpec.Proofs.WellFormedCheck
import JinagaSpec.Proofs.Connected

/-!
# The content store's security invariants

SEC-1 to SEC-5 of the content-storage requirements, for every policy
(`Content.lean`). Each is stated for the replicator's state after any history
of saves and uploads (`Replicator.run`), where it needs one; SEC-1, SEC-4 and
SEC-5 hold of `read` on every state.

* `read_authorized` (SEC-1): a read returns an object only to an authenticated
  user, for a proof with at least one feed, each of which has the skeleton of
  some rule's feed with an assignment under which that rule shares with
  everyone or its user query yields the user, and whose results bind the
  content fact to a projected label whose skeleton fact is not an input
  (`Policy.ReadAuthorized`: `Policy.Consistent` and `Proof.Includes`, which
  the fact read's `Policy.FactReadAuthorized` shares).
* `stored_authorized` (SEC-3): every stored object was uploaded, those bytes
  exactly, for its key, by a user the authorization rules let create the
  content fact at the moment the upload was accepted, and the bytes matched
  the fact's content hash then.
* `read_integrity` (SEC-2): a read returns only bytes whose hash is the content
  fact's content hash.
* `read_isolated` (SEC-4): a read keyed by `F` depends on the object stored
  under `F` alone, so never on bytes stored under another key, whatever their
  content hash.
* `read_noninterference` and `write_noninterference` (SEC-5): to a reader the
  rules do not admit, or a writer they refuse, the answer does not depend on
  which objects are stored.

`yields_iff_reads` says what `Proof.yields`, which a user query must give of
the reader, means: some result a replica
reads (`Specification.Reads`, child specifications included) names the fact
at some depth (`Result.Names`), which is what RR-4 and CR-1 ask. The step on
the way is `yields_iff`: a solution of the matches, then of a child
specification's matches from it, and so on down, names the fact
(`Projection.Names`), which `Projection.names_iff_reads` proves is the same.

The rule of jinaga-spec#82: `read_feedless` says a proof with no feeds is
refused; `Rule.covers_sound` what covering a feed means, a rule feed of an
equal skeleton, an assignment, and the user query yielding the user (or no
user query); and `Proof.yieldsWhere_iff` what `Proof.includes` reads, a
solution binding a selected projected label to the key, at any depth.

`read` does not compute `Proof.includes`: it runs `Proof.confirmsIncludes`,
which binds the content fact to each projected label whose skeleton fact is
not an input and looks for a solution, starting at the fact (RR-4), and
`Proof.confirms` on each user query for the user. Both are
`Proof.confirmsWhere`, which `confirmsWhere_eq_yieldsWhere` proves agrees with
`Proof.yieldsWhere` on every proof whose descendants are well formed
(`confirmsIncludes_eq_includes`, `confirms_eq_yields`), and
`Proof.bound_iff` that `Proof.bound`, which `read` checks first, decides
exactly that, the given count and connectivity (`Proof.Bound`). So SEC-1 and
`read_admitted`, stated against `Proof.includes`, say that the check is right.
`read_badRequest` is RR-1: a read is 400 exactly when the proof is not bound.

SEC-1 to SEC-5 only say when the replicator may serve or store. The success
path is `read_admitted` and `write_accepted`: an admitted reader is served, or
told nothing is stored, and an authorized, matching upload is stored.
`write_tooLarge` (RW-6): an authorized upload to a content-bearing fact that
breaks the constraints is 413 whatever its hash, so a replicator may abort an
oversized stream before the hash is known.

`CheckContent.lean` tests each statement as written against mutants of the
handlers, one per way of breaking it.
-/
namespace JinagaSpec

theorem Replicator.write_store (P : Policy) (r : Replicator) (u : Option User) (k : FactId) (o : Bytes) :
    (r.write P u k o).1.store = r.store := by
  unfold write; repeat' split
  all_goals rfl

/-- The fact store only grows. -/
theorem Replicator.store_grows (P : Policy) (evs : List Event) (r : Replicator) :
    ∃ g, (evs.foldl (step P) r).store = r.store ++ g := by
  induction evs generalizing r with
  | nil => exact ⟨[], by simp⟩
  | cons e evs ih =>
    obtain ⟨g, hg⟩ := ih (r.step P e)
    simp only [List.foldl, hg]
    cases e with
    | save B => by_cases h : r.store.accepts B <;> simp [step, h] <;> exact ⟨_, rfl⟩
    | write u k o => exact ⟨g, by simp [step, write_store]⟩

/-- An object in the state after an event was there before, or that event is
the accepted upload of exactly those bytes for that key. -/
theorem Replicator.mem_step {P : Policy} {r : Replicator} {e : Event}
    (h : (k, o) ∈ (r.step P e).objects) :
    (k, o) ∈ r.objects ∨ ∃ u f, e = .write (some u) k o ∧ r.store.factOf k = some f ∧
      P.mayCreate u r.store f = true ∧ P.contentHash f = some (P.hash o) := by
  cases e with
  | save B => simp only [step] at h; split at h <;> exact .inl h
  | write user key o' =>
    rcases user with _ | u
    · exact .inl h
    simp only [step, write] at h
    repeat' split at h <;> try exact .inl h
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .inr ⟨u, _, rfl, by assumption, by simp_all, by simp_all⟩
    · exact .inl h

/-- An object stored after a history of events, from any state, was there
already, or was accepted at some point in the history. -/
theorem Replicator.mem_foldl {P : Policy} {r : Replicator} {evs : List Event}
    (h : (k, o) ∈ (evs.foldl (step P) r).objects) :
    (k, o) ∈ r.objects ∨ ∃ pre post u f, evs = pre ++ .write (some u) k o :: post ∧
      (pre.foldl (step P) r).store.factOf k = some f ∧
      P.mayCreate u (pre.foldl (step P) r).store f = true ∧ P.contentHash f = some (P.hash o) := by
  induction evs generalizing r with
  | nil => exact .inl h
  | cons e evs ih =>
    rcases ih h with h | ⟨pre, post, u, f, rfl, hw⟩
    · rcases mem_step h with h | ⟨u, f, rfl, hw⟩
      · exact .inl h
      · exact .inr ⟨[], evs, u, f, rfl, hw⟩
    · exact .inr ⟨e :: pre, post, u, f, rfl, hw⟩

/-- SEC-3. -/
theorem stored_authorized {P : Policy} {evs : List Event} (h : (k, o) ∈ (Replicator.run P evs).objects) :
    ∃ pre post u f, evs = pre ++ .write (some u) k o :: post ∧
      (Replicator.run P pre).store.factOf k = some f ∧
      P.mayCreate u (Replicator.run P pre).store f = true ∧ P.contentHash f = some (P.hash o) := by
  simpa [Replicator.run, Replicator.empty] using Replicator.mem_foldl h

/-! ## Confirming a proof by binding the result (RR-4) -/

/-- Pinning `l`'s match keeps exactly the solutions that bind `l` to the
pinned fact, when `l` is bound once and the pin is not an unknown. -/
theorem evalMatches_pinUnknown {G : Graph} {l : Name} {key : FactId} :
    ∀ {ms : List Match} {env σ : Env}, env pinLabel = some key → pinLabel ∉ names ms → l ∈ names ms →
      (names ms).Nodup →
      (σ ∈ evalMatches G env (pinUnknown l ms) ↔ σ ∈ evalMatches G env ms ∧ σ l = some key)
  | [], _, _, _, _, hl, _ => by simp [names] at hl
  | .mk u cs :: rest, env, σ, hk, hp, hl, hnd => by
    simp only [names, List.map_cons, List.mem_cons, List.nodup_cons, not_or, Match.unknown_mk] at hp hl hnd
    have hk' : ∀ x, (env.bind u.name x) pinLabel = some key := fun x => by
      simp only [Env.bind, hp.1, ↓reduceIte, hk]
    simp only [pinUnknown, List.map_cons, Match.unknown_mk, Match.conditions_mk]
    by_cases hu : u.name = l
    · subst hu
      have hrest : rest.map (fun m => if m.unknown.name == u.name then
          Match.mk m.unknown (pinCondition :: m.conditions) else m) = rest :=
        (List.map_congr_left fun m hm => by
          simp [show m.unknown.name ≠ u.name from fun h => hnd.1 (h ▸ List.mem_map_of_mem hm)]).trans
          (List.map_id _)
      simp only [beq_self_eq_true, ite_true, hrest, mem_evalMatches_cons, allHold, Bool.and_eq_true]
      have hpin : ∀ x, holds G (env.bind u.name x) u.name pinCondition = decide (x = key) := fun x => by
        simp only [holds, PathCondition.holds, pinCondition, hk' x]; simp [Env.bind, Graph.walk]
      simp only [hpin, decide_eq_true_eq]
      constructor
      · rintro ⟨x, hx, ht, ⟨rfl, hc⟩, hr⟩
        exact ⟨⟨x, hx, ht, hc, hr⟩, by rw [evalMatches_frame hr _ hnd.1]; simp [Env.bind]⟩
      · rintro ⟨⟨x, hx, ht, hc, hr⟩, hσ⟩
        rw [evalMatches_frame hr _ hnd.1] at hσ
        exact ⟨x, hx, ht, ⟨by simpa [Env.bind] using hσ, hc⟩, hr⟩
    · have hl' : l ∈ names rest := hl.resolve_left (Ne.symm hu)
      simp only [show (u.name == l) = false from by simpa using hu, Bool.false_eq_true, ite_false,
        mem_evalMatches_cons]
      constructor
      · rintro ⟨x, hx, ht, hc, hr⟩
        obtain ⟨hr, hσ⟩ := (evalMatches_pinUnknown (hk' x.id) hp.2 hl' hnd.2).1 hr
        exact ⟨⟨x, hx, ht, hc, hr⟩, hσ⟩
      · rintro ⟨⟨x, hx, ht, hc, hr⟩, hσ⟩
        exact ⟨x, hx, ht, hc, (evalMatches_pinUnknown (hk' x.id) hp.2 hl' hnd.2).2 ⟨hr, hσ⟩⟩

theorem not_isEmpty_iff {α : Type} {xs : List α} : (!xs.isEmpty) = true ↔ ∃ x, x ∈ xs := by
  cases xs <;> simp

/-- `bindsResult` finds a solution that binds the label to the fact. -/
theorem Specification.bindsResult_iff {d : Specification} (hwf : WellFormed d) (g : Graph) (env : Env)
    (key : FactId) (l : Name) :
    d.bindsResult g env key l = true ↔ ∃ σ ∈ evalMatches g env d.matchList, σ l = some key := by
  unfold Specification.bindsResult
  split
  · rename_i m hm
    obtain rfl : m.unknown.name = l := by simpa using List.find?_some hm
    have hl : m.unknown.name ∈ names d.matchList := List.mem_map_of_mem (List.mem_of_find?_eq_some hm)
    have hp : m.unknown.name ≠ pinLabel := hwf.not_pin (.inr hl)
    have hpin σ' := evalMatches_pinUnknown (G := g) (σ := σ') (env := env.bind pinLabel key) (key := key)
      (by simp [Env.bind]) (fun h => hwf.not_pin (.inr h) rfl) hl hwf.wellNamed.nodup
    rw [not_isEmpty_iff]
    simp only [reorderOrSelf_correct]
    simp only [Specification.evaluate, Specification.pinResult, List.mem_map]
    constructor
    · rintro ⟨_, σ', hσ', -⟩
      obtain ⟨hσ', hk⟩ := (hpin σ').1 hσ'
      obtain ⟨σ, hσ, hag⟩ := evalMatches_agreeOff _ (AgreeOff.pin env key) hwf.pin_unused hσ'
      exact ⟨σ, hσ, hag _ hp ▸ hk⟩
    · rintro ⟨σ, hσ, hk⟩
      obtain ⟨σ', hσ', hag⟩ := evalMatches_agreeOff _ (AgreeOff.pin env key).symm hwf.pin_unused hσ
      exact ⟨_, σ', (hpin σ').2 ⟨hσ', hag _ hp ▸ hk⟩, rfl⟩
  · rename_i hm
    have hl : l ∉ d.matchList.map (·.unknown.name) := fun h => by
      obtain ⟨m, hm', rfl⟩ := List.mem_map.1 h
      exact List.find?_eq_none.1 hm m hm' (by simp)
    rw [Bool.and_eq_true, not_isEmpty_iff, beq_iff_eq]
    exact ⟨fun ⟨hk, σ, hσ⟩ => ⟨σ, hσ, evalMatches_frame hσ l hl ▸ hk⟩,
      fun ⟨σ, hσ, hk⟩ => ⟨evalMatches_frame hσ l hl ▸ hk, σ, hσ⟩⟩

theorem any_zip_map (ls : List Name) (σ : Env) (f : Name → Bool) (v : Option FactId) :
    (ls.zip (ls.map σ)).any (fun x => f x.1 && x.2 == v) = ls.any fun l => f l && σ l == v := by
  induction ls <;> simp_all

/-- What `Proof.yieldsWhere` says: some descendant, with its givens held, has a
projected label that `sel` selects and some solution binds to `key`. -/
theorem Proof.yieldsWhere_iff (p : Proof) (g : Graph) (key : FactId) (sel : Specification → Name → Bool) :
    p.yieldsWhere g key sel = true ↔ ∃ d ∈ p.spec.descendants, d.given.all (g.has (d.bindGivens p.givens)) = true ∧
      ∃ l ∈ d.projection.labels, sel d l = true ∧
        ∃ σ ∈ evalMatches g (d.bindGivens p.givens) d.matchList, σ l = some key := by
  rw [Proof.yieldsWhere, List.any_eq_true]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  simp only [Specification.read, Specification.evaluate]
  split
  · simp only [List.any_map, Function.comp_def, any_zip_map]
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, true_and, *]
    exact ⟨fun ⟨σ, hσ, l, hl, hs, hk⟩ => ⟨l, hl, hs, σ, hσ, hk⟩, fun ⟨l, hl, hs, σ, hσ, hk⟩ => ⟨σ, hσ, l, hl, hs, hk⟩⟩
  · simp [*]

/-- **`confirmsWhere_eq_yieldsWhere`.** The replicator's check is
`Proof.yieldsWhere`, for every proof whose specification's descendants are
well formed, which `Proof.bound` checks. -/
theorem confirmsWhere_eq_yieldsWhere {p : Proof} (hwf : ∀ d ∈ p.spec.descendants, WellFormed d) (g : Graph)
    (key : FactId) (sel : Specification → Name → Bool) : p.confirmsWhere g key sel = p.yieldsWhere g key sel := by
  rw [Bool.eq_iff_iff, p.yieldsWhere_iff]
  simp only [Proof.confirmsWhere, List.any_eq_true, Bool.and_eq_true, List.mem_filter]
  refine exists_congr fun d => and_congr_right fun hd => and_congr_right fun _ => ?_
  simp only [Specification.bindsResult_iff (hwf d hd), and_assoc]

/-- **`confirms_eq_yields`.** The check of a user query is `Proof.yields`. -/
theorem confirms_eq_yields {p : Proof} (hwf : ∀ d ∈ p.spec.descendants, WellFormed d) (g : Graph)
    (key : FactId) : p.confirms g key = p.yields g key := confirmsWhere_eq_yieldsWhere hwf g key _

/-- **`confirmsIncludes_eq_includes`.** The check of the content key is
`Proof.includes`. -/
theorem confirmsIncludes_eq_includes {p : Proof} (hwf : ∀ d ∈ p.spec.descendants, WellFormed d) (g : Graph)
    (key : FactId) : p.confirmsIncludes g key = p.includes g key := confirmsWhere_eq_yieldsWhere hwf g key _

/-! ## The proof is checked at RR-1 -/

/-- What `Proof.bound` checks (RR-1): a fact for every given, every
descendant of the specification well formed, which
`confirmsWhere_eq_yieldsWhere` assumes, and the specification connected. -/
def Proof.Bound (p : Proof) : Prop :=
  p.givens.length = p.spec.given.length ∧ (∀ d ∈ p.spec.descendants, WellFormed d) ∧ ConnectedDescendants p.spec

/-- **`Proof.bound_iff`.** `Proof.bound` decides `Proof.Bound`. -/
theorem Proof.bound_iff (p : Proof) : p.bound = true ↔ p.Bound := by
  simp [Proof.bound, Proof.Bound, isWellFormedDeep_iff, isConnectedDeep_iff, Bool.and_assoc]

/-- With a bound proof, `read` asks what `Policy.admits` asks: its check is
`Proof.includes` (`confirmsIncludes_eq_includes`). -/
theorem Replicator.read_bound {P : Policy} {r : Replicator} (hb : p.bound = true) :
    r.read P (some u) key p = if !P.admits r.store u key p then .forbidden else
      match r.objects.lookup key with
      | none => .notUploaded
      | some o => .ok o := by
  simp only [read, hb, Policy.admits, confirmsIncludes_eq_includes (p.bound_iff.1 hb).2.1]; rfl

/-- **RR-1.** An authenticated read is refused with 400 exactly when the proof
is not bound: a given without a fact, a descendant that is not well formed,
or a specification that is not connected. -/
theorem read_badRequest {P : Policy} {r : Replicator} :
    r.read P (some u) key p = .badRequest ↔ ¬ p.Bound := by
  rw [← p.bound_iff]
  cases hb : p.bound
  · simp [Replicator.read, hb]
  · rw [Replicator.read_bound hb]; split <;> (try split) <;> simp

/-- A read that returns an object returns the one stored under its key, to a
user the rules admit. -/
theorem Replicator.read_ok {P : Policy} {r : Replicator} (h : r.read P user key p = .ok o) :
    ∃ u, user = some u ∧ P.admits r.store u key p = true ∧ r.objects.lookup key = some o := by
  cases user with
  | none => simp [read] at h
  | some u =>
    cases hb : p.bound
    · simp [read, hb] at h
    · rw [read_bound hb] at h
      split at h
      · cases h
      · split at h <;> simp_all

/-- What a rule that covers a feed says: some feed of its share specification
has the feed's skeleton, and with the assignment of the feed's facts to that
feed's givens that the equal skeletons fix (`assignmentOf`), the rule shares
with everyone, or its user query yields `u`. -/
theorem Rule.covers_sound {R : Rule} (h : R.covers u f g = true) :
    ∃ f' ∈ R.share.feeds, skeletonsEqual (skeletonOf f') (skeletonOf f.spec) = true ∧
      ∃ a, assignmentOf f.givens (skeletonOf f') (skeletonOf f.spec) = some a ∧
        (R.user.isNone = true ∨ ∃ q, R.userProof f' a = some q ∧ q.yields g u = true) := by
  simp only [Rule.covers, Rule.matchesOf, List.any_eq_true, List.mem_filterMap] at h
  obtain ⟨_, ⟨f', hf', hm⟩, hc⟩ := h
  split at hm
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hm
    refine ⟨_, hf', ‹_›, a, ha, ?_⟩
    simp only [Bool.or_eq_true, Option.any_eq_true, Bool.and_eq_true] at hc
    exact hc.imp_right fun ⟨q, hq, hb, hc⟩ => ⟨q, hq, confirms_eq_yields ((q.bound_iff.1 hb).2.1) g u ▸ hc⟩
  · cases hm

/-- A rule covers only a feed whose skeleton it shares. -/
theorem Rule.covers_shares {R : Rule} (h : R.covers u f g = true) : R.shares f.spec = true :=
  let ⟨f', hf', he, _⟩ := Rule.covers_sound h
  List.any_eq_true.2 ⟨f', hf', he⟩

/-- A rule covers only a proof whose shape it shares: the distribution
rules admit no proof that fails `Policy.shares`, on any store. -/
theorem distributes_shares {P : Policy} (h : P.distributes u p g = true) : P.shares p = true := by
  simp only [Policy.distributes, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  simp only [Policy.shares, h.1, Bool.true_and, List.all_eq_true, List.any_eq_true]
  exact fun f hf => let ⟨R, hR, hc⟩ := h.2 f hf; ⟨R, hR, Rule.covers_shares hc⟩

/-- What SEC-1 says of the rules, for a reader `u` of `p` on `g`: the proof's
specification has a feed; and for every feed of it, some rule has a feed of
the same skeleton and, with each of that feed's givens given the fact of the
feed's given at the same skeleton fact (`assignmentOf`), shares with everyone
or has a user query that yields `u`. The
content read (`Policy.ReadAuthorized`) and the fact read
(`Policy.FactReadAuthorized`, `Proofs/FactRead.lean`) both ask it. -/
def Policy.Consistent (P : Policy) (g : Graph) (u : User) (p : Proof) : Prop :=
  p.spec.feeds ≠ [] ∧
    ∀ f ∈ p.spec.feeds, ∃ R ∈ P.rules, ∃ f' ∈ R.share.feeds, skeletonsEqual (skeletonOf f') (skeletonOf f) = true ∧
      ∃ a, assignmentOf (p.feedGivens f) (skeletonOf f') (skeletonOf f) = some a ∧
        (R.user.isNone = true ∨ ∃ q, R.userProof f' a = some q ∧ q.yields g u = true)

/-- What `Policy.distributes` says: `Policy.Consistent`. -/
theorem distributes_consistent {P : Policy} (h : P.distributes u p g = true) : P.Consistent g u p := by
  simp only [Policy.distributes, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.any_eq_true, Proof.feeds, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ne_eq, List.map_eq_nil_iff] at h
  exact ⟨h.1, fun f hf => let ⟨R, hR, hc⟩ := h.2 f hf; ⟨R, hR, Rule.covers_sound hc⟩⟩

/-- The proof includes `key` on `g`: some result of a descendant of the
specification, its givens held, binds to `key` a projected label whose
skeleton fact is not an input, neither a given nor an alias of one by its
first path condition. `Proof.includes` decides it (`includes_iff`). -/
def Proof.Includes (p : Proof) (g : Graph) (key : FactId) : Prop :=
  ∃ d ∈ p.spec.descendants, d.given.all (g.has (d.bindGivens p.givens)) = true ∧
    ∃ l ∈ d.projection.labels, d.isInput l = false ∧
      ∃ σ ∈ evalMatches g (d.bindGivens p.givens) d.matchList, σ l = some key

theorem includes_iff {p : Proof} : p.includes g key = true ↔ p.Includes g key := by
  simp [Proof.includes, Proof.Includes, Proof.yieldsWhere_iff]

/-- What SEC-1 says of a read by `user` of `key` with `p`, on `g`: `user` is
an authenticated `u`, the proof is consistent with the rules for `u`, and it
includes `key`. -/
def Policy.ReadAuthorized (P : Policy) (g : Graph) (user : Option User) (key : FactId) (p : Proof) : Prop :=
  ∃ u, user = some u ∧ P.Consistent g u p ∧ p.Includes g key

/-- **SEC-1** (jinaga-spec#82). A read returns an object only as
`Policy.ReadAuthorized` says. -/
theorem read_authorized {P : Policy} {r : Replicator} (h : r.read P user key p = .ok o) :
    P.ReadAuthorized r.store user key p := by
  obtain ⟨u, rfl, h, _⟩ := Replicator.read_ok h
  simp only [Policy.admits, Bool.and_eq_true] at h
  exact ⟨u, rfl, distributes_consistent h.1, includes_iff.1 h.2⟩

/-- **No feeds, no read.** A bound proof whose specification has no feeds is
refused with 403, whoever reads it: there is no vacuous success. -/
theorem read_feedless {P : Policy} {r : Replicator} (hf : p.spec.feeds = [])
    (hb : p.bound = true) : r.read P (some u) key p = .forbidden := by
  simp [Replicator.read_bound hb, Policy.admits, Policy.distributes, Proof.feeds, hf]

/-- SEC-2. -/
theorem read_integrity {P : Policy} {evs : List Event}
    (h : (Replicator.run P evs).read P user key p = .ok o) :
    ∃ f, (Replicator.run P evs).store.factOf key = some f ∧ P.contentHash f = some (P.hash o) := by
  obtain ⟨_, _, _, hl⟩ := Replicator.read_ok h
  have hmem : (key, o) ∈ (Replicator.run P evs).objects := by
    obtain ⟨_, _, he, _⟩ := List.lookup_eq_some_iff.1 hl; rw [he]; simp
  obtain ⟨pre, post, _, f, rfl, hf, _, hh⟩ := stored_authorized hmem
  obtain ⟨g, hg⟩ := Replicator.store_grows P (.write _ key o :: post) (Replicator.run P pre)
  simp only [Replicator.run, List.foldl_append] at hg ⊢
  exact ⟨f, hg ▸ Graph.factOf_append hf g, hh⟩

/-- SEC-4. -/
theorem read_isolated {P : Policy} {r r' : Replicator} (hs : r.store = r'.store)
    (ho : r.objects.lookup key = r'.objects.lookup key) :
    r.read P user key p = r'.read P user key p := by
  simp only [Replicator.read, hs, ho]

/-- SEC-5. -/
theorem read_noninterference {P : Policy} {r : Replicator}
    (hu : ∀ u, user = some u → P.admits r.store u key p = false) (objects : List (FactId × Bytes)) :
    r.read P user key p = { r with objects }.read P user key p := by
  cases user with
  | none => rfl
  | some u =>
    cases hb : p.bound
    · simp [Replicator.read, hb]
    · simp [Replicator.read_bound hb, hu u rfl]

/-- SEC-5, for uploads: to a writer the authorization rules refuse, the
answer does not depend on which objects are stored. -/
theorem write_noninterference {P : Policy} {r : Replicator}
    (hu : ∀ u f, user = some u → r.store.factOf key = some f → P.mayCreate u r.store f = false)
    (objects : List (FactId × Bytes)) :
    (r.write P user key o).2 = ({ r with objects }.write P user key o).2 := by
  cases user with
  | none => rfl
  | some u =>
    cases hf : r.store.factOf key with
    | none => simp [Replicator.write, hf]
    | some f => simp [Replicator.write, hf, hu u f rfl hf]

/-- An admitted reader with a bound proof gets the object stored under the
key, or 404 `not_uploaded` if there is none (RR-7). With SEC-1, this fixes
every answer `read` gives an authenticated user. -/
theorem read_admitted {P : Policy} {r : Replicator} (hb : p.bound = true)
    (ha : P.admits r.store u key p = true) :
    r.read P (some u) key p = match r.objects.lookup key with
      | none => .notUploaded
      | some o => .ok o := by
  simp only [Replicator.read_bound hb, ha]; cases r.objects.lookup key <;> rfl

/-- An authorized writer's upload of matching bytes within the constraints is
stored, unless the key already holds an object (RW-8). -/
theorem write_accepted {P : Policy} {r : Replicator} (hf : r.store.factOf key = some f)
    (hm : P.mayCreate u r.store f = true) (hh : P.contentHash f = some (P.hash o))
    (hfit : P.fits f o = true) :
    r.write P (some u) key o = match r.objects.lookup key with
      | some _ => (r, .alreadyStored)
      | none => ({ r with objects := (key, o) :: r.objects }, .stored) := by
  simp [Replicator.write, hf, hm, hh, hfit]; cases r.objects.lookup key <;> rfl

/-- RW-6: an authorized writer's upload to a content-bearing fact that breaks
the constraints is refused with 413, whether or not the bytes match the content
hash. The constraints are checked before the hash, because an oversized stream
is aborted before its last byte arrives, and so before its hash is known. -/
theorem write_tooLarge {P : Policy} {r : Replicator} (hf : r.store.factOf key = some f)
    (hm : P.mayCreate u r.store f = true) (hh : P.contentHash f = some h)
    (hfit : P.fits f o = false) :
    r.write P (some u) key o = (r, .tooLarge) := by
  simp [Replicator.write, hf, hm, hh, hfit]

/-- Running the matches `ms` from `env`, the projection `p` names `key`: some
solution projects it, or names it through a child specification, read from
that solution: the nested reading of a specification's results, at every
depth. -/
def Projection.Names (g : Graph) (key : FactId) : Projection → List Match → Env → Prop
  | p, ms, env => ∃ σ ∈ evalMatches g env ms,
      some key ∈ p.labels.map σ ∨ ∃ c, ∃ _ : c ∈ p.children, c.2.Names g key c.1 σ
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- The nested reading is the flat one: some path to a child specification, at
any depth, has a solution of the matches on the way that projects `key`. -/
theorem Projection.names_iff_paths (g : Graph) (key : FactId) (p : Projection) (ms : List Match) (env : Env) :
    p.Names g key ms env ↔ ∃ x ∈ p.paths, ∃ σ ∈ evalMatches g env (ms ++ x.1), some key ∈ x.2.labels.map σ := by
  rw [Projection.Names]
  constructor
  · rintro ⟨σ, hσ, h | ⟨c, hc, hn⟩⟩
    · exact ⟨([], p), mem_paths.2 (.inl rfl), σ, by simpa using hσ, h⟩
    · obtain ⟨y, hy, τ, hτ, hk⟩ := (names_iff_paths g key c.2 c.1 σ).1 hn
      exact ⟨(c.1 ++ y.1, y.2), mem_paths.2 (.inr ⟨c, hc, y, hy, rfl⟩), τ, mem_evalMatches_append.2 ⟨σ, hσ, hτ⟩, hk⟩
  · rintro ⟨x, hx, τ, hτ, hk⟩
    rcases mem_paths.1 hx with rfl | ⟨c, hc, y, hy, rfl⟩
    · exact ⟨τ, by simpa using hτ, .inl hk⟩
    · obtain ⟨σ, hσ, hτ⟩ := mem_evalMatches_append.1 hτ
      exact ⟨σ, hσ, .inr ⟨c, hc, (names_iff_paths g key c.2 c.1 σ).2 ⟨y, hy, τ, hτ, hk⟩⟩⟩
termination_by sizeOf p
decreasing_by all_goals exact Projection.sizeOf_children hc

/-- A proof yields a fact exactly when the replica holds its givens and its
specification names the fact at some depth (RR-4, CR-1). -/
theorem yields_iff (p : Proof) (g : Graph) (key : FactId) :
    p.yields g key = true ↔ p.spec.given.all (g.has (p.spec.bindGivens p.givens)) = true ∧
      p.spec.projection.Names g key p.spec.matchList (p.spec.bindGivens p.givens) := by
  rw [Proof.yields, Proof.yieldsWhere_iff, Projection.names_iff_paths]
  simp only [Specification.descendants, List.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hg, l, hl, -, σ, hσ, hk⟩
    exact ⟨hg, x, hx, σ, hσ, l, hl, hk⟩
  · rintro ⟨hg, x, hx, σ, hσ, l, hl, hk⟩
    exact ⟨_, ⟨x, hx, rfl⟩, hg, l, hl, trivial, σ, hσ, hk⟩

/-! ## Yields, against the nested reading `Reads` -/

/-- The result names `key` at some depth: its row holds it, or a result of one
of its child specifications names it. -/
def Result.Names (key : FactId) : Result → Prop
  | .mk row cs => some key ∈ row ∨ ∃ rs, ∃ _ : rs ∈ cs, ∃ r, ∃ _ : r ∈ rs, r.Names key
termination_by r => sizeOf r
decreasing_by
  have h1 := List.sizeOf_lt_of_mem ‹rs ∈ cs›
  have h2 := List.sizeOf_lt_of_mem ‹r ∈ rs›
  simp only [Result.mk.sizeOf_spec]; omega

/-- A solution that names `key` reads a result naming it. -/
theorem Projection.names_resultsAt (g : Graph) (key : FactId) : ∀ (p : Projection) (σ : Env),
    (some key ∈ p.labels.map σ ∨ ∃ c, ∃ _ : c ∈ p.children, c.2.Names g key c.1 σ) →
      (p.resultsAt g σ).Names key
  | p, σ, h => by
    rw [Projection.resultsAt, Result.Names]
    rcases h with h | ⟨c, hc, hn⟩
    · exact .inl h
    · rw [Projection.Names] at hn
      obtain ⟨τ, hτ, hn⟩ := hn
      exact .inr ⟨_, List.mem_map_of_mem (List.mem_attach _ ⟨c, hc⟩), _, List.mem_map_of_mem hτ,
        names_resultsAt g key c.2 τ hn⟩
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

/-- A result read from a solution names `key` only if the solution does. -/
theorem Projection.names_of_readsAt (g : Graph) (key : FactId) : ∀ (p : Projection) (σ : Env) (r : Result),
    p.ReadsAt g σ r → r.Names key →
      some key ∈ p.labels.map σ ∨ ∃ c, ∃ _ : c ∈ p.children, c.2.Names g key c.1 σ
  | p, σ, .mk row cs, hr, hn => by
    rw [readsAt_index] at hr; obtain ⟨rfl, hlen, hch⟩ := hr
    rw [Result.Names] at hn
    rcases hn with h | ⟨rs, hrs, r, hr, hn⟩
    · exact .inl h
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrs
      have hi' : i < p.children.length := hlen ▸ hi
      obtain ⟨τ, hτ, hra⟩ := (hch i hi' hi).1 r hr
      exact .inr ⟨_, List.getElem_mem hi', by
        rw [Projection.Names]; exact ⟨τ, hτ, names_of_readsAt g key _ τ r hra hn⟩⟩
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children (List.getElem_mem hi')

/-- The nested reading of `Names` is `Reads`: some result read names `key`. -/
theorem Projection.names_iff_reads (g : Graph) (key : FactId) (p : Projection) (ms : List Match) (env : Env) :
    p.Names g key ms env ↔ ∃ r, p.Reads g ms env r ∧ r.Names key := by
  rw [Projection.Names]
  exact ⟨fun ⟨σ, hσ, h⟩ => ⟨_, ⟨σ, hσ, readsAt_resultsAt g p σ⟩, names_resultsAt g key p σ h⟩,
    fun ⟨r, ⟨σ, hσ, hr⟩, hn⟩ => ⟨σ, hσ, names_of_readsAt g key p σ r hr hn⟩⟩

/-- **A proof yields a fact exactly when some result a replica reads names it**,
at any depth of child specifications (RR-4, CR-1). -/
theorem yields_iff_reads (p : Proof) (g : Graph) (key : FactId) :
    p.yields g key = true ↔ ∃ r, p.spec.Reads g (p.spec.bindGivens p.givens) r ∧ r.Names key := by
  rw [yields_iff, Projection.names_iff_reads]
  exact ⟨fun ⟨hg, r, hr, hn⟩ => ⟨r, ⟨hg, hr⟩, hn⟩, fun ⟨r, ⟨hg, hr⟩, hn⟩ => ⟨hg, r, hr, hn⟩⟩


end JinagaSpec
