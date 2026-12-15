import JinagaSpec.Content
import JinagaSpec.Proofs.GrantCheck
import JinagaSpec.Proofs.Basic
import JinagaSpec.Proofs.Children
import JinagaSpec.Proofs.Exact
import JinagaSpec.Proofs.WellFormedCheck
import JinagaSpec.Proofs.Correspond
import JinagaSpec.Proofs.Connected
import JinagaSpec.Proofs.Canonical
import JinagaSpec.Proofs.Established
import JinagaSpec.Proofs.Locality

/-!
# The content store's security invariants

SEC-1 to SEC-5 of the content-storage requirements, for every policy
(`Content.lean`). Each is stated for the replicator's state after any history
of saves and uploads (`Replicator.run`), where it needs one; SEC-1, SEC-4 and
SEC-5 hold of `read` on every state.

* `read_returned` (T4 of jinaga-spec#88, SEC-1): a read returns an object only
  to a reader (a user, or anonymous, jinaga-spec#118) to whom the rules return the key on the store
  (`Policy.Returned`): some descendant of some rule's share specification has
  a solution, every condition applied, that binds one of its unknowns to the
  key, from givens under which the rule names the user. Not an ancestor of
  such a fact, nor a given, nor a fact bound only inside a condition.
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

`Policy.Returned` quantifies over every assignment of a rule's givens; `read`
tries only those a correspondence of a descendant of the proof to a descendant
of the rule's share specification fixes (`Rule.Assigns`). `admits_iff`
(jinaga-spec#94) says exactly what it decides: some rule, under one of those
assignments, names the reader (`Rule.names_iff`: it has no user query, or its
user query is bound and yields the reader) and binds the key
(`Specification.Binds`: a solution of the rule descendant's matches binds an
unknown to the key, the store holds the givens it uses, and its
`Specification.isKeyRunnable` passes). That is
`Policy.Returned` with the assignment held to those, and three conditions
`Policy.Returned` does not ask: the user query is bound, the givens are held,
and `Specification.isKeyRunnable`. T4 is the half of it
that forgets which assignment and those three (`admits_returned`), and
`Proofs/Projections.lean` proves the decision independent of the proof's
projections (T5).

`returns_indistinguishable` says the decision reads a rule's specification
only as the canonical comparison does: a rule whose share specification's
descendants no specification's correspondences tell apart from another's
(`Specification.Indistinguishable`), with the same givens and user query,
returns the same keys. Its matches may be written in any order the scope
allows, its conditions in any order, and its unknowns under any legal names
(jinaga-spec#94).

The check of a returned key is `Proof.confirms` on the rule descendant's
`Specification.keyProof`: `keyProof_iff` (`keyProof_sound`,
`keyProof_complete`) proves it decides `Specification.Binds`. The rule's user
query is checked the same way (`Rule.names_iff`, through
`confirms_eq_yields`).

`yields_iff_reads` says what `Proof.yields`, which a user query must give of
the reader, means: some result a replica reads (`Specification.Reads`, child
specifications included) names the fact at some depth (`Result.Names`), which
is what RR-4 and CR-1 ask. The step on the way is `yields_iff`: a solution of
the matches, then of a child specification's matches from it, and so on down,
names the fact (`Projection.Names`), which `Projection.names_iff_reads` proves
is the same.

The fact read (`Proofs/FactRead.lean`) is still decided feed by feed:
`Rule.covers_sound` says what covering a feed means, a rule feed of the same
canonical form, tuple included, the assignment it fixes, and the user query
yielding the user (or no user query), and `distributes_consistent` that
`Policy.distributes` decides `Policy.Consistent`.

`Proof.bound_iff` proves that `Proof.bound`, which `read` checks first,
decides the given count, well-formed descendants and connectivity
(`Proof.Bound`). `read_badRequest` is RR-1: a read is 400 exactly when the
proof is not bound.

SEC-1 to SEC-5 only say when the replicator may serve or store. The success
path is `read_admitted` and `write_accepted`: an admitted reader is served, or
told nothing is stored, and an authorized, matching upload is stored.
`write_tooLarge` (RW-6): an authorized upload to a content-bearing fact that
breaks the constraints is 413 whatever its hash, so a replicator may abort an
oversized stream before the hash is known.

Each statement has mutants of the handlers, one per way of breaking it
(`ContentMutants.lean`), each caught by a content vector (`lake exe vectors`).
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
    | save B => by_cases h : r.store.accepts (r.store.newIn B) <;> simp [step, h] <;> exact ⟨_, rfl⟩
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

/-- What `Proof.yields` says: some descendant, with its givens held, has a
projected label that some solution binds to `key`. -/
theorem Proof.yields_iff_exists (p : Proof) (g : Graph) (key : FactId) :
    p.yields g key = true ↔ ∃ d ∈ p.spec.descendants, d.given.all (g.has (d.bindGivens p.givens)) = true ∧
      ∃ l ∈ d.projection.labels, ∃ σ ∈ evalMatches g (d.bindGivens p.givens) d.matchList, σ l = some key := by
  rw [Proof.yields, List.any_eq_true]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  simp only [Specification.read, Specification.evaluate]
  split
  · simp only [List.any_map, List.any_eq_true, Function.comp_def, List.contains_iff_mem, List.mem_map, true_and, *]
    exact ⟨fun ⟨σ, hσ, l, hl, hk⟩ => ⟨l, hl, σ, hσ, hk⟩, fun ⟨l, hl, σ, hσ, hk⟩ => ⟨σ, hσ, l, hl, hk⟩⟩
  · simp [*]

/-- **`confirms_eq_yields`.** The replicator's check is `Proof.yields`, for
every proof whose specification's descendants are well formed, which
`Proof.bound` checks. -/
theorem confirms_eq_yields {p : Proof} (hwf : ∀ d ∈ p.spec.descendants, WellFormed d) (g : Graph)
    (key : FactId) : p.confirms g key = p.yields g key := by
  rw [Bool.eq_iff_iff, p.yields_iff_exists]
  simp only [Proof.confirms, List.any_eq_true, Bool.and_eq_true]
  refine exists_congr fun d => and_congr_right fun hd => and_congr_right fun _ => ?_
  simp only [Specification.bindsResult_iff (hwf d hd)]

/-! ## The proof is checked at RR-1 -/

/-- What the feed endpoint asks of a feed (`Specification.isFeedBindable`),
and `Proof.bound` of a read and each of its feeds (RR-1): every
descendant of the specification well formed, which `confirms_eq_yields`
and `placeGivens_reads` assume, and every match of every descendant with a
path condition; the specification placed onto its givens, the form its
feeds are cut from (`Specification.feedForm`), connected; every feed of
the feed form joined, a feed that carries a grant included, and the
givens named once, which `Policy.shares_read` assumes; and no grant written
after what it grants or inside a condition on it (`GrantsBefore`,
`GrantsOutside`, jinaga-spec#165 T18b). The placed form is
then well formed and rooted at every depth (`wellFormed_placeGivens_descendants`,
`rooted_placeGivens_descendants`), which T3 (`reads_relevant`) assumes. -/
def Specification.FeedBindable (s : Specification) : Prop :=
  (∀ d ∈ s.descendants, WellFormed d) ∧ ConnectedEach s.placeGivens ∧ (∀ d ∈ s.descendants, RootedMatches d.matchList) ∧
    (∀ f ∈ s.feedForm.feeds, isJoined f = true) ∧ (s.given.map (·.name)).Nodup ∧
    (withDistinctLabels s.feedForm).GrantsBefore ∧ (withDistinctLabels s.feedForm).GrantsOutside

theorem Specification.isFeedBindable_iff (s : Specification) : s.isFeedBindable = true ↔ s.FeedBindable := by
  simp [Specification.isFeedBindable, Specification.FeedBindable, Specification.givensNamedOnce,
    isWellFormedDeep_iff, isConnectedEach_iff, isRootedDeep_iff, isGrantsBefore_iff, isGrantsOutside_iff,
    Bool.and_assoc]

/-- What the feed endpoint checks (`Proof.feedBound`): a fact for every
given, and the feed `Specification.FeedBindable`. -/
def Proof.FeedBound (p : Proof) : Prop := p.givens.length = p.spec.given.length ∧ p.spec.FeedBindable

/-- What `Proof.bound` checks: `Proof.FeedBound`, and every feed of the feed
form `Specification.FeedBindable`, so that the feed endpoint accepts each
(`Replicator.feed_of_bound`). -/
def Proof.Bound (p : Proof) : Prop := p.FeedBound ∧ ∀ f ∈ p.spec.feedForm.feeds, f.FeedBindable

/-- **`Proof.feedBound_iff`.** `Proof.feedBound` decides `Proof.FeedBound`. -/
theorem Proof.feedBound_iff (p : Proof) : p.feedBound = true ↔ p.FeedBound := by
  simp [Proof.feedBound, Proof.FeedBound, Specification.isFeedBindable_iff]

/-- **`Proof.bound_iff`.** `Proof.bound` decides `Proof.Bound`. -/
theorem Proof.bound_iff (p : Proof) : p.bound = true ↔ p.Bound := by
  simp [Proof.bound, Proof.Bound, Proof.FeedBound, Specification.isBindable, Specification.isFeedBindable_iff,
    and_assoc]

/-- A runnable proof's descendants are well formed. -/
theorem Proof.runnable_wellFormed {p : Proof} (h : p.runnable = true) : ∀ d ∈ p.spec.descendants, WellFormed d := by
  simp only [Proof.runnable, Specification.isRunnable, Bool.and_eq_true] at h
  exact (isWellFormedDeep_iff _).1 h.2.1.1

/-- With a bound proof, `read` asks `Policy.matches`, then `Policy.admits`. -/
theorem Replicator.read_bound {P : Policy} {r : Replicator} (hb : p.bound = true) :
    r.read P u key p = if !P.matches p then .forbidden else if !P.admits r.store u key p then .refused u (P.matchesNamed p) else
      match r.objects.lookup key with
      | none => .notUploaded
      | some o => .ok o := by
  simp only [read, hb]; rfl

/-- **RR-1.** A read, by a user or an anonymous reader, is refused with 400
exactly when the proof is not bound: a given without a fact, a descendant
that is not well formed, a specification that is not connected, or a match
with no path condition. -/
theorem read_badRequest {P : Policy} {r : Replicator} :
    r.read P u key p = .badRequest ↔ ¬ p.Bound := by
  rw [← p.bound_iff]
  unfold Replicator.read
  cases p.bound; · simp
  cases P.matches p; · simp
  cases P.admits r.store u key p <;> cases r.objects.lookup key <;> cases u <;> cases P.matchesNamed p <;>
    simp [Response.refused]

/-- A read that returns an object returns the one stored under its key, to a
reader the rules admit. -/
theorem Replicator.read_ok {P : Policy} {r : Replicator} (h : r.read P u key p = .ok o) :
    P.admits r.store u key p = true ∧ r.objects.lookup key = some o := by
  cases hb : p.bound
  · simp [read, hb] at h
  · rw [read_bound hb] at h
    split at h; · cases h
    split at h
    · simp only [Response.refused] at h; split at h <;> cases h
    · split at h <;> simp_all

/-- **The refusals (jinaga-spec#118).** A read is answered 401, with the
challenge `WWW-Authenticate: Bearer`, exactly when the reader is anonymous,
the proof bound, some rule's share specification matches it, some rule with a
user query does (so a token may help), and no rule admits it. -/
theorem read_unauthenticated {P : Policy} {r : Replicator} :
    r.read P u key p = .unauthenticated ↔ u = none ∧ p.bound = true ∧ P.matches p = true ∧
      P.matchesNamed p = true ∧ P.admits r.store u key p = false := by
  unfold Replicator.read
  cases p.bound; · simp
  cases P.matches p; · simp
  cases P.admits r.store u key p <;> cases r.objects.lookup key <;> cases u <;> cases P.matchesNamed p <;>
    simp [Response.refused]

/-- A read is answered 403 exactly when the proof is bound and either no
rule's share specification matches it, whoever reads, or no rule admits the
reader and either it is a user or no rule with a user query matches the
proof, so that no token would help. -/
theorem read_forbidden {P : Policy} {r : Replicator} :
    r.read P u key p = .forbidden ↔ p.bound = true ∧ (P.matches p = false ∨
      P.admits r.store u key p = false ∧ (u.isSome = true ∨ P.matchesNamed p = false)) := by
  unfold Replicator.read
  cases p.bound; · simp
  cases P.matches p; · simp
  cases P.admits r.store u key p <;> cases r.objects.lookup key <;> cases u <;> cases P.matchesNamed p <;>
    simp [Response.refused]

theorem any_congr_mem {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.any_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]

/-- **A token changes nothing where no rule with a user query matches**
(jinaga-spec#118). Then every rule that matches the proof names every reader,
so the rules admit a user exactly when they admit an anonymous reader, on
every store: the 403 such an anonymous read is refused with is final. -/
theorem admits_token_useless {P : Policy} (h : P.matchesNamed p = false) (g : Graph) (u : User)
    (key : FactId) : P.admits g (some u) key p = P.admits g none key p := by
  refine any_congr_mem fun R hR => ?_
  have := List.any_eq_false.1 h R hR
  unfold Rule.returns
  cases hu : R.user <;> simp_all [Rule.names]

/-- The rule, with its share specification's givens given the facts of `a`,
shares with everyone, or `u` is a user its user query yields. -/
def Rule.Names (R : Rule) (g : Graph) (u : Option User) (a : Env) : Prop :=
  R.user.isNone = true ∨ ∃ q, R.userProof a = some q ∧ u.any (q.yields g) = true

/-- **What `Rule.names` decides.** The rule shares with everyone, or `u` is a
user and the rule's user query, run with the facts of `a`, is bound and
yields `u`. -/
theorem Rule.names_iff {R : Rule} : R.names g u a = true ↔
    R.user.isNone = true ∨ ∃ q, R.userProof a = some q ∧ q.runnable = true ∧ u.any (q.yields g) = true := by
  simp only [Rule.names, Bool.or_eq_true, Option.any_eq_true, Bool.and_eq_true]
  exact or_congr_right (exists_congr fun q => and_congr_right fun _ => and_congr_right fun hb => by
    rw [funext (confirms_eq_yields (Proof.runnable_wellFormed hb) g)])

/-- **An anonymous reader is named by the rules with no user query, and only
those** (jinaga-spec#118), on every store: a rule with a user query never
names it. -/
theorem Rule.names_none {R : Rule} : R.names g none a = R.user.isNone := by
  simp [Rule.names]

/-- What `Rule.Names` says of an anonymous reader. -/
theorem Rule.Names_none {R : Rule} : R.Names g none a ↔ R.user = none := by
  simp [Rule.Names]

/-- What `Rule.names` checks, as `Policy.Returned` reads it. -/
theorem Rule.names_sound {R : Rule} (h : R.names g u a = true) : R.Names g u a :=
  (Rule.names_iff.1 h).imp_right fun ⟨q, hq, _, hy⟩ => ⟨q, hq, hy⟩

/-- What a rule that covers a feed says: some feed of the rule
(`Rule.feeds`) corresponds to the feed, and under the assignment that
correspondence fixes the rule names `u` (`Rule.covers_iff`). -/
theorem Rule.covers_sound {R : Rule} (h : R.covers u f g = true) :
    ∃ f' ∈ R.feeds, ∃ γ ∈ f.spec.correspondences f',
      R.Names g u (assignment γ (f.spec.bindGivens f.givens)) :=
  let ⟨f', hf', γ, hγ, hn⟩ := Rule.covers_iff.1 h
  ⟨f', hf', γ, hγ, Rule.names_sound hn⟩

/-- A rule covers only a feed it shares. -/
theorem Rule.covers_shares {R : Rule} (h : R.covers u f g = true) : R.shares f.spec = true :=
  let ⟨f', hf', γ, hγ, _⟩ := Rule.covers_iff.1 h
  Rule.shares_iff.2 ⟨f', hf', by
    simp only [Specification.equivalent, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff]
    exact List.ne_nil_of_mem hγ⟩

/-- A rule covers only a proof whose shape it shares: the distribution
rules admit no proof that fails `Policy.shares`, on any store. -/
theorem distributes_shares {P : Policy} (h : P.distributes u p g = true) : P.shares p = true := by
  simp only [Policy.distributes, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  simp only [Policy.shares, h.1, Bool.true_and, List.all_eq_true, List.any_eq_true]
  exact fun f hf => let ⟨R, hR, hc⟩ := h.2 f hf; ⟨R, hR, Rule.covers_shares hc⟩

/-- What SEC-1 says of the rules, for a reader `u` of `p` on `g`: the proof's
specification has a feed; and every feed of it corresponds to a feed
of some rule (`Rule.feeds`), and under the assignment that correspondence fixes the
rule names `u`. The fact read (`Policy.FactReadAuthorized`,
`Proofs/FactRead.lean`) asks it. -/
def Policy.Consistent (P : Policy) (g : Graph) (u : Option User) (p : Proof) : Prop :=
  p.spec.feedForm.feeds ≠ [] ∧
    ∀ f ∈ p.spec.feedForm.feeds, ∃ R ∈ P.rules, ∃ f' ∈ R.feeds, ∃ γ ∈ f.correspondences f',
      R.Names g u (assignment γ (f.bindGivens (p.feedGivens f)))

/-- What `Policy.distributes` says: `Policy.Consistent`. -/
theorem distributes_consistent {P : Policy} (h : P.distributes u p g = true) : P.Consistent g u p := by
  simp only [Policy.distributes, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.any_eq_true, Proof.feeds, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ne_eq, List.map_eq_nil_iff] at h
  exact ⟨h.1, fun f hf => let ⟨R, hR, hc⟩ := h.2 f hf; ⟨R, hR, Rule.covers_sound hc⟩⟩

/-! ## What the content read returns (T4) -/

/-- The facts the rules return to `u` on `g` (jinaga-spec#88): each fact that a
solution of a descendant of some rule's share specification binds to one of
its unknowns, every condition applied, from givens under which the rule names
`u`. Not an ancestor of such a fact, nor a given, nor a fact bound only inside
a condition. -/
def Policy.Returned (P : Policy) (g : Graph) (u : Option User) (key : FactId) : Prop :=
  ∃ R ∈ P.rules, ∃ d ∈ R.share.descendants, ∃ a, R.Names g u a ∧
    ∃ σ ∈ evalMatches g a d.matchList, ∃ m ∈ d.matchList, σ m.unknown.name = some key

/-- A name is given one of the facts it is zipped with. -/
theorem mem_of_lookup_zip {ns : List Name} {xs : List FactId} {n : Name} {id : FactId}
    (h : (ns.zip xs).lookup n = some id) : id ∈ xs :=
  let ⟨_, _, h, _⟩ := List.lookup_eq_some_iff.mp h
  (List.of_mem_zip (h ▸ by simp : (n, id) ∈ ns.zip xs)).2

/-- The facts a list of givens drawn from `v` gives their names. -/
theorem lookup_zip_mapM {v : Name → Option FactId} : ∀ {ls : List Label} {xs : List FactId},
    ls.mapM (fun l => v l.name) = some xs → ∀ {n : Name}, n ∈ ls.map (·.name) →
      ((ls.map (·.name)).zip xs).lookup n = v n
  | [], _, _, _, hn => by simp at hn
  | l :: ls, xs, h, n, hn => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, ys, hys, rfl⟩ := h
    by_cases hnl : n = l.name
    · simp [hnl, hx]
    · simp only [List.map_cons, List.zip_cons_cons, List.lookup, show (n == l.name) = false by simpa using hnl]
      exact lookup_zip_mapM hys ((List.mem_cons.mp hn).resolve_left hnl)

/-- What the content read asks of a rule's descendant `d` under the
assignment `a` (`keyProof_iff`): a solution of `d`'s matches, from the givens
of `a`, binds one of its unknowns to `key`; the store holds the givens `d`
uses; and `d.isKeyRunnable`, which reads no store. The last does not
follow from `d` having the canonical form of a descendant of a bound proof: a
reserved label is not in the form (`rule-declares-reserved-label`). Whether
`d`'s feeds are joined in the order its matches are written is not asked
(`returns_indistinguishable`, `rule-feed-not-joined`). -/
def Specification.Binds (d : Specification) (g : Graph) (a : Env) (key : FactId) : Prop :=
  d.isKeyRunnable = true ∧ (∀ l ∈ d.usedGiven, g.has a l = true) ∧
    ∃ σ ∈ evalMatches g a d.matchList, ∃ m ∈ d.matchList, σ m.unknown.name = some key

/-- What `Specification.keyProof` confirms, once `Specification.isKeyRunnable` passes. -/
theorem keyProof_sound {d : Specification} (hc : d.canonical = true) {a : Env} {q : Proof}
    (hw : d.isKeyRunnable = true) (hq : d.keyProof a = some q) (hk : q.confirms g key = true) :
    d.Binds g a key := by
  simp only [Specification.keyProof, Option.map_eq_some_iff] at hq
  obtain ⟨givens, hgs, rfl⟩ := hq
  rw [confirms_eq_yields ((isWellFormedDeep_iff d.keySpec).1 hw), Proof.yields_iff_exists] at hk
  obtain ⟨_, hd', hheld, l, hl, σ, hσ, hkey⟩ := hk
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd'
  obtain rfl := (mem_paths.1 hx).resolve_right fun ⟨c, hc, _⟩ => by
    simp [Specification.keySpec, Projection.children, List.filterMap_map, Function.comp_def] at hc
  simp only [Specification.keySpec, Projection.labels, List.flatMap_map, Component.labels, List.mem_flatMap,
    List.mem_singleton, List.append_nil] at hl hσ
  obtain ⟨m, hm, rfl⟩ := hl
  have hag : Agree (d.usedGiven.map (·.name)) (d.keySpec.bindGivens givens) a := fun n hn => lookup_zip_mapM hgs hn
  obtain ⟨σ2, hσ2, hag2⟩ := evalMatches_agree g _ _ _ _ (canonical_spec hc).2.2 hag σ hσ
  refine ⟨hw, fun l hl => ?_, σ2, hσ2, m, hm, (hag2 _ (List.mem_append_right _ (List.mem_map_of_mem hm))) ▸ hkey⟩
  rw [Graph.has, ← hag l.name (List.mem_map_of_mem hl)]
  exact List.all_eq_true.1 hheld l hl

/-- Givens drawn from `f` that are all there. -/
theorem mapM_isSome {α β : Type} {f : α → Option β} : ∀ {L : List α}, (∀ x ∈ L, (f x).isSome) →
    ∃ ys, L.mapM f = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: L, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x List.mem_cons_self)
    obtain ⟨ys, hys⟩ := mapM_isSome fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

/-- Givens drawn from `f`, one for each item. -/
theorem length_of_mapM {α β : Type} {f : α → Option β} : ∀ {L : List α} {ys : List β}, L.mapM f = some ys →
    ys.length = L.length
  | [], _, h => by cases h; rfl
  | x :: L, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, ys, hys, rfl⟩ := h
    simp [length_of_mapM hys]

/-- **The converse of `keyProof_sound`.** The key proof confirms every key
`d` binds under `a`. -/
theorem keyProof_complete {d : Specification} (hc : d.canonical = true) {a : Env} (h : d.Binds g a key) :
    (d.keyProof a).any (·.confirms g key) = true := by
  obtain ⟨hw, hheld, σ, hσ, m, hm, hk⟩ := h
  obtain ⟨gs, hgs⟩ := mapM_isSome (f := fun l : Label => a l.name) fun l hl => by
    have := hheld l hl
    simp only [Graph.has] at this
    split at this <;> simp_all
  have hag : Agree (d.usedGiven.map (·.name)) a (d.keySpec.bindGivens gs) :=
    fun n hn => (lookup_zip_mapM hgs hn).symm
  obtain ⟨σ2, hσ2, hag2⟩ := evalMatches_agree g _ _ _ _ (canonical_spec hc).2.2 hag σ hσ
  simp only [Specification.keyProof, hgs, Option.map_some, Option.any_some,
    confirms_eq_yields (p := { spec := d.keySpec, givens := gs }) ((isWellFormedDeep_iff _).1 hw),
    Proof.yields_iff_exists]
  refine ⟨_, List.mem_map.2 ⟨_, (mem_paths.2 (.inl rfl)), rfl⟩, ?_, m.unknown.name, ?_, σ2, ?_, ?_⟩
  · refine List.all_eq_true.2 fun l hl => ?_
    change g.has (d.keySpec.bindGivens gs) l = true
    rw [Graph.has, ← hag l.name (List.mem_map_of_mem hl)]
    exact hheld l hl
  · exact List.mem_flatMap.2 ⟨.fact _ _, List.mem_map_of_mem hm, List.mem_singleton_self _⟩
  · simpa [Specification.keySpec] using hσ2
  · rw [← hag2 _ (List.mem_append_right _ (List.mem_map_of_mem hm)), hk]

/-- **What the check of a rule's descendant decides.** -/
theorem keyProof_iff {d : Specification} (hc : d.canonical = true) {a : Env} :
    d.isKeyRunnable = true ∧ (d.keyProof a).any (·.confirms g key) = true ↔ d.Binds g a key := by
  refine ⟨fun ⟨hw, h⟩ => ?_, fun h => ⟨h.1, keyProof_complete hc h⟩⟩
  obtain ⟨q, hq, hk⟩ := (Option.any_eq_true _ _).1 h
  exact keyProof_sound hc hw hq hk

/-- **The assignments the content read tries** (jinaga-spec#94). For a
descendant `d'` of the rule's share specification, the assignments of its
givens that some correspondence of a descendant of the proof's specification
to `d'` fixes: each given of `d'` takes the fact the proof gives the given it
corresponds to. A symmetric form has several; an assignment that only matches
by type is not one (jinaga/jinaga.js#477). `Rule.mem_contentMatches` says
these are the assignments `Rule.contentMatches` lists. Not `Rule.assignments`
(`Content.lean`), which lists the same for one feed of a proof against the
rule's feeds, for the fact read (`Rule.covers_sound`). -/
def Rule.Assigns (R : Rule) (p : Proof) (d' : Specification) (a : Env) : Prop :=
  d' ∈ R.share.descendants ∧
    ∃ d ∈ p.spec.descendants, ∃ γ ∈ d.correspondences d', a = assignment γ (d.bindGivens p.givens)

theorem Rule.mem_contentMatches {R : Rule} {p : Proof} {d' : Specification} {a : Env} :
    (d', a) ∈ R.contentMatches p ↔ R.Assigns p d' a := by
  simp only [Rule.contentMatches, List.mem_flatMap, List.mem_map, Prod.mk.injEq, Rule.Assigns]
  exact ⟨fun ⟨d, hd, e, he, γ, hγ, h1, h2⟩ => h1 ▸ ⟨he, d, hd, γ, hγ, h2.symm⟩,
    fun ⟨he, d, hd, γ, hγ, h⟩ => ⟨d, hd, d', he, γ, hγ, rfl, h.symm⟩⟩

/-- **What the content read decides** (jinaga-spec#94). The rules admit `u`
to the content of `key` with the proof exactly when, for some rule, some
descendant `d'` of its share specification and some assignment a
correspondence of the proof to `d'` fixes (`Rule.Assigns`), the rule names
`u` (`Rule.names_iff`) and `d'` binds an unknown to `key`
(`Specification.Binds`). So the read is `Policy.Returned` with the
assignments held to those the proof's shape fixes, no other assignment is
tried, and each of those is; and with three conditions `Policy.Returned`
(through `Rule.Names`) does not ask: the rule's user query is bound
(`Rule.names_iff`), the store holds the givens `d'` uses, and `d'` passes
`Specification.isKeyRunnable` (`Specification.Binds`). -/
theorem admits_iff {P : Policy} : P.admits g u key p = true ↔
    ∃ R ∈ P.rules, ∃ d' a, R.Assigns p d' a ∧ R.names g u a = true ∧ d'.Binds g a key := by
  simp only [Policy.admits, Rule.returns, List.any_eq_true, Prod.exists, Rule.mem_contentMatches, Bool.and_eq_true]
  exact exists_congr fun R => and_congr_right fun _ => exists_congr fun d' => exists_congr fun a =>
    and_congr_right fun ⟨_, _, _, _, hγ, _⟩ => and_congr_right fun _ =>
      keyProof_iff (canonical_of_correspondences hγ).2

/-- An admitted key is one the rules return to the reader. -/
theorem admits_returned {P : Policy} (h : P.admits g u key p = true) : P.Returned g u key :=
  let ⟨R, hR, d', a, hA, hn, _, _, hσ⟩ := admits_iff.1 h
  ⟨R, hR, d', hA.1, a, Rule.names_sound hn, hσ⟩

/-- A rule that returns `key` matches the proof and names `u`. -/
theorem admits_names {P : Policy} (h : P.admits g u key p = true) : P.names g u p = true ∧ P.matches p = true := by
  obtain ⟨R, hR, hr⟩ := List.any_eq_true.1 h
  obtain ⟨x, hx, hr⟩ := List.any_eq_true.1 hr
  simp only [Bool.and_eq_true] at hr
  exact ⟨List.any_eq_true.2 ⟨R, hR, List.any_eq_true.2 ⟨x, hx, hr.1⟩⟩,
    List.any_eq_true.2 ⟨R, hR, by simpa using List.ne_nil_of_mem hx⟩⟩

/-! ## A rule is read as its canonical form (jinaga-spec#94) -/

/-- No specification's correspondences tell `d` from `d'`: the content read,
which compares a rule's descendant with a proof's only through
`Specification.correspondences`, matches the same proofs to each, under the
same assignments. Two writings of one specification are so when their
matches are permuted consistently with scope, their conditions permuted, or
their unknowns renamed: the canonical form forgets all three. -/
def Specification.Indistinguishable (d d' : Specification) : Prop :=
  ∀ e : Specification, e.correspondences d = e.correspondences d'

/-- A bijection of labels pairs each with one of the other list of its type. -/
theorem mem_bijections_typed : ∀ {xs ys : List Label} {lam : List (Name × Name)}, lam ∈ bijections xs ys →
    ∀ q ∈ lam, ∃ x ∈ xs, ∃ y ∈ ys, q = (x.name, y.name) ∧ x.type = y.type
  | [], [], lam, h => by simp [bijections] at h; simp [h]
  | [], _ :: _, _, h => by simp [bijections] at h
  | x :: xs, ys, lam, h => by
    simp only [bijections, List.mem_flatMap, List.mem_map, List.mem_eraseDups, List.mem_filter, beq_iff_eq] at h
    obtain ⟨y, ⟨hy, ht⟩, lam', hlam', rfl⟩ := h
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨x, List.mem_cons_self, y, hy, rfl, ht.symm⟩
    · obtain ⟨x', hx', y', hy', rfl, ht'⟩ := mem_bijections_typed hlam' q hq
      exact ⟨x', List.mem_cons_of_mem _ hx', y', List.mem_of_mem_erase hy', rfl, ht'⟩

/-- A descendant to which one that binds the key corresponds under the
identity of its givens binds it too, if it passes
`Specification.isKeyRunnable`: it uses only givens the first uses, and its
solutions bind the facts the first's bind to its unknowns
(`correspondences_sound`). -/
theorem Specification.Binds.of_refl {d d' : Specification} (hc : d.canonical = true)
    (hι : d.usedGiven.map (fun l => (l.name, l.name)) ∈ d.correspondences d') (hw : d'.isKeyRunnable = true)
    (h : d.Binds g a key) : d'.Binds g a key := by
  obtain ⟨-, hheld, σ, hσ, m, hm, hk⟩ := h
  have hc' := (canonical_of_correspondences hι).2
  have hb : d.usedGiven.map (fun l => (l.name, l.name)) ∈ bijections d.usedGiven d'.usedGiven := by
    simp only [Specification.correspondences, hc, hc', Bool.and_self, ite_true] at hι
    exact (List.mem_filter.1 hι).1
  -- Every given `d'` uses is one `d` uses.
  have hsub : ∀ l ∈ d'.usedGiven, l ∈ d.usedGiven := fun l hl => by
    obtain ⟨q, hq, hql⟩ := List.mem_map.1 ((mem_bijections hb).2.mem_iff.2 (List.mem_map_of_mem hl))
    obtain ⟨x0, -, rfl⟩ := List.mem_map.1 hq
    obtain ⟨x, hx, y, hy, he, ht⟩ := mem_bijections_typed hb _ hq
    simp only [Prod.mk.injEq] at he hql
    have hyl : y = l := inj_of_nodup_map (canonical_spec hc').1 hy hl (he.2.symm.trans hql)
    have hxy : x = y := by cases x; cases y; exact Label.mk.injEq .. ▸ ⟨he.1.symm.trans he.2, ht⟩
    exact hyl ▸ hxy ▸ hx
  have hag : Agree (d'.usedGiven.map (·.name)) (assignment (d.usedGiven.map fun l => (l.name, l.name)) a) a :=
    fun n hn => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hn
      exact assignment_refl (canonical_spec hc).1 a (List.mem_map_of_mem (hsub l hl))
  obtain ⟨σ', hσ', hy, -⟩ := correspondences_sound hι hσ
  obtain ⟨y, hyn, hy⟩ := hy _ (List.mem_map_of_mem hm)
  obtain ⟨σ'', hσ'', hag'⟩ := evalMatches_agree g _ _ _ _ (canonical_spec hc').2.2 hag σ' hσ'
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hyn
  exact ⟨hw, fun l hl => hheld l (hsub l hl), σ'', hσ'', m', hm',
    (hag' _ (List.mem_append_right _ (List.mem_map_of_mem hm'))).symm.trans (hy.symm.trans hk)⟩

/-- A descendant indistinguishable from one that binds the key binds it too,
if it passes `Specification.isKeyRunnable`: the first corresponds to itself
under the identity of its givens, and so to it. -/
theorem Specification.Binds.of_indistinguishable {d d' : Specification} (hc : d.canonical = true)
    (hI : d.Indistinguishable d') (hw : d'.isKeyRunnable = true) (h : d.Binds g a key) :
    d'.Binds g a key :=
  h.of_refl hc (hI d ▸ correspondences_refl hc) hw

/-- **A rule is read as its canonical form** (jinaga-spec#94). A rule `R'`
with the same givens and user query as `R`, each of whose descendants that
passes `Specification.isKeyRunnable` has an indistinguishable descendant in
`R'` that passes it too, returns every key `R` returns. Applied both ways, the two
return the same keys: writing a rule's matches in another order the scope
allows, its conditions in another order, or its unknowns under other legal
names, does not change what it admits. Not true of the decision that asked
the key specification to be connected (`isConnectedDeep`), whose feeds are
cut in written order: `rule-feed-not-joined`'s rule, written document first,
returned nothing, and written author first, the comment. -/
theorem returns_indistinguishable {R R' : Rule} (hu : R.user = R'.user) (hg : R.share.given = R'.share.given)
    (h : ∀ d ∈ R.share.descendants, d.isKeyRunnable = true →
      ∃ d' ∈ R'.share.descendants, d'.isKeyRunnable = true ∧ d.Indistinguishable d')
    (hr : R.returns g u key p = true) : R'.returns g u key p = true := by
  have hn : R.names = R'.names := by funext g u a; simp only [Rule.names, Rule.userProof, hu, hg]
  simp only [Rule.returns, List.any_eq_true, Prod.exists, Rule.mem_contentMatches, Bool.and_eq_true] at hr ⊢
  obtain ⟨d, a, ⟨hd, e, he, γ, hγ, rfl⟩, hna, hk⟩ := hr
  have hc := (canonical_of_correspondences hγ).2
  have hb := (keyProof_iff hc).1 hk
  obtain ⟨d', hd', hw, hI⟩ := h d hd hb.1
  have hγ' : γ ∈ e.correspondences d' := hI e ▸ hγ
  exact ⟨d', _, ⟨hd', e, he, γ, hγ', rfl⟩, hn ▸ hna,
    (keyProof_iff (canonical_of_correspondences hγ').2).2 (hb.of_indistinguishable hc hI hw)⟩

/-- **T4, content soundness** (jinaga-spec#88, SEC-1). A read returns an
object only to a reader to whom the rules return the key on the store at the
time of the read (`Policy.Returned`), and only the object stored under that
key. An anonymous reader is returned only keys of rules with no user query
(`Rule.Names_none`, jinaga-spec#118). -/
theorem read_returned {P : Policy} {r : Replicator} (h : r.read P u key p = .ok o) :
    P.Returned r.store u key ∧ r.objects.lookup key = some o :=
  (Replicator.read_ok h).imp_left admits_returned

/-- SEC-2. -/
theorem read_integrity {P : Policy} {evs : List Event}
    (h : (Replicator.run P evs).read P user key p = .ok o) :
    ∃ f, (Replicator.run P evs).store.factOf key = some f ∧ P.contentHash f = some (P.hash o) := by
  obtain ⟨_, hl⟩ := Replicator.read_ok h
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
    (hu : P.admits r.store u key p = false) (objects : List (FactId × Bytes)) :
    r.read P u key p = { r with objects }.read P u key p := by
  simp [Replicator.read, hu]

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
every answer `read` gives. -/
theorem read_admitted {P : Policy} {r : Replicator} (hb : p.bound = true)
    (ha : P.admits r.store u key p = true) :
    r.read P u key p = match r.objects.lookup key with
      | none => .notUploaded
      | some o => .ok o := by
  simp only [Replicator.read_bound hb, ha, (admits_names ha).2]; cases r.objects.lookup key <;> rfl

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
  rw [Proof.yields_iff_exists, Projection.names_iff_paths]
  simp only [Specification.descendants, List.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hg, l, hl, σ, hσ, hk⟩
    exact ⟨hg, x, hx, σ, hσ, l, hl, hk⟩
  · rintro ⟨hg, x, hx, σ, hσ, l, hl, hk⟩
    exact ⟨_, ⟨x, hx, rfl⟩, hg, l, hl, σ, hσ, hk⟩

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
