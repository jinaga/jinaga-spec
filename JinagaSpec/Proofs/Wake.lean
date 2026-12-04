import JinagaSpec.Wake
import JinagaSpec.Proofs.Noninterference

/-!
# What wakes a feed's stream (jinaga-spec#102)

* `tuples_stable`: a fresh batch that `Proof.tuplesMayChange` does not flag
  leaves the feed's tuples as they were, as a set. A tuple is a row of
  `Specification.tupleSpec`, and with no given arriving the candidates cover
  every row `evaluate` gains or loses (`candidates_evaluate`).
* `covers_stable`: a fresh batch that flags no user query the feed endpoint
  runs for the feed leaves whether each rule covers it as it was: which
  assignments there are reads no store, and under each, whether the rule
  names the reader is `Rule.names_stable`, the cache's lemma.
* **Liveness**, `feed_wakes`: if a page of the feed after the batch would
  differ from the page before (not `FeedResponse.Same`, T6's comparison:
  the tuples as a set, or the status), the batch wakes the stream. Whether the difference is in the
  tuples, in which rules name the reader (a membership saved, removed, or
  restored), or both.
* **Safety**, `stream_served`: every answer a stream sends is the feed
  endpoint's on the store at that moment, so `stream_relevant`: every fact a
  stream's page names is tupled then (T1, `feed_relevant`).
* `stream_current`: after any history, each open stream's last answer is the
  page the feed endpoint gives now. Liveness and safety together, with no
  hypothesis: a save the store accepts is fresh (`Replicator.save_fresh`).
-/
namespace JinagaSpec

variable {g : Graph} {B : List Fact}

theorem FeedResponse.Same.refl : ∀ a : FeedResponse, a.Same a
  | .page _ => fun _ => .rfl
  | .unauthenticated | .forbidden => rfl

theorem FeedResponse.Same.symm {a b : FeedResponse} (h : a.Same b) : b.Same a := by
  cases a <;> cases b <;> simp_all [FeedResponse.Same]

theorem FeedResponse.Same.trans {a b c : FeedResponse} (h1 : a.Same b) (h2 : b.Same c) : a.Same c := by
  cases a <;> cases b <;> cases c <;> simp_all [FeedResponse.Same]

/-- A page's tuples are the rows of `tupleSpec`, each with its facts in order. -/
theorem tuples_tupleSpec (s : Specification) (g : Graph) (env : Env) :
    s.tuples g env = (s.tupleSpec.evaluate g env).map (·.filterMap id) := by
  simp [Specification.tuples, Specification.evaluate, Specification.tupleSpec, Projection.labels,
    List.flatMap_map, Component.labels, List.filterMap_map, Function.comp_def, ← List.map_eq_flatMap]

/-- **The tuples stand** when `tuplesMayChange` does not flag the batch. -/
theorem tuples_stable {f : Proof} (hf : Fresh g B) (h : f.tuplesMayChange g B = false) (t : List FactId) :
    t ∈ f.spec.tuples (g ++ B) (f.spec.bindGivens f.givens) ↔ t ∈ f.spec.tuples g (f.spec.bindGivens f.givens) := by
  simp only [Proof.tuplesMayChange, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff,
    List.any_eq_false, Bool.not_eq_true] at h
  obtain ⟨⟨hwf, hgiv⟩, hc⟩ := h
  have hcov := candidates_evaluate _ ((isWellFormed_iff _).1 hwf) hf (f.spec.bindGivens f.givens)
    fun b hb => by simpa using hgiv b hb
  have hrow : ∀ r, r ∈ f.spec.tupleSpec.evaluate g _ ↔ r ∈ f.spec.tupleSpec.evaluate (g ++ B) _ := fun r =>
    (hcov r).resolve_right (by simp [hc])
  simp only [tuples_tupleSpec, List.mem_map]
  exact exists_congr fun a => and_congr_left' (hrow a).symm

/-- **Whether a rule covers the feed stands** when no user query the feed
endpoint runs for it is flagged for `u`. -/
theorem covers_stable {P : Policy} {R : Rule} (hR : R ∈ P.rules) {u : User} {f : Proof} (hf : Fresh g B)
    (h : (P.feedUserProofs f).any (·.mayChange g B u) = false) : R.covers u f (g ++ B) = R.covers u f g :=
  any_congr_mem fun _ ha => Rule.names_stable hf h fun _ hq =>
    List.mem_flatMap.2 ⟨R, hR, List.mem_filterMap.2 ⟨_, ha, hq⟩⟩

/-- **Liveness.** If a page of `f` to `u` on the store with a fresh batch
would differ from the page before it, the batch wakes `u`'s stream of `f`. -/
theorem feed_wakes {P : Policy} {r r' : Replicator} {u : User} {f : Proof} (hf : Fresh r.store B)
    (hs : r'.store = r.store ++ B) (hd : ¬ (r'.feed P (some u) f).Same (r.feed P (some u) f)) :
    P.wakesFeed r.store B u f = true := by
  refine Classical.byContradiction fun hw => hd ?_
  simp only [Bool.not_eq_true, Policy.wakesFeed, Bool.or_eq_false_iff] at hw
  simp only [Replicator.feed, hs, any_congr_mem fun R hR => covers_stable hR hf hw.2]
  split
  · exact tuples_stable hf hw.1
  · trivial

/-- **Safety.** Every answer a request sends to a stream is the feed
endpoint's answer to its reader, on the store after the request. -/
theorem stream_served {P : Policy} {s : Streams} {q : StreamRequest} {x : Subscription} {resp : FeedResponse}
    (ha : (x, resp) ∈ (s.step P q).2) : resp = (s.step P q).1.replicator.feed P (some x.user) x.feed := by
  match q with
  | .event (.save B) =>
    by_cases hB : s.replicator.store.accepts B
    · simp only [Streams.step, hB, ite_true, List.mem_map, List.mem_filter, Prod.mk.injEq] at ha ⊢
      obtain ⟨y, -, rfl, rfl⟩ := ha
      rfl
    · simp [Streams.step, hB] at ha
  | .event (.write ..) => simp [Streams.step] at ha
  | .subscribe u f =>
    simp only [Streams.step, List.mem_singleton, Prod.mk.injEq] at ha ⊢
    obtain ⟨rfl, rfl⟩ := ha
    rfl

/-- **T1 for streams.** Every fact a page a stream sends names is tupled for
its reader, on the store after the request. -/
theorem stream_relevant {P : Policy} {s : Streams} {q : StreamRequest} {x : Subscription}
    {ts : List (List FactId)} (ha : (x, .page ts) ∈ (s.step P q).2) :
    ∀ t ∈ ts, ∀ y ∈ t, P.Tupled (s.step P q).1.replicator.store x.user y :=
  feed_relevant (stream_served ha).symm

/-- Each open stream's last answer is the page the feed endpoint gives now. -/
def Streams.Valid (P : Policy) (s : Streams) : Prop :=
  ∀ x ∈ s.subs, x.last.Same (s.replicator.feed P (some x.user) x.feed)

/-- The feed endpoint's answer reads only the store. -/
theorem Replicator.feed_store {P : Policy} {r r' : Replicator} (hs : r'.store = r.store) (user : Option User)
    (f : Proof) : r'.feed P user f = r.feed P user f := by
  simp only [Replicator.feed, hs]

theorem Streams.step_valid {P : Policy} {s : Streams} (hv : s.Valid P) (q : StreamRequest) :
    (s.step P q).1.Valid P := by
  match q with
  | .event (.save B) =>
    by_cases hB : s.replicator.store.accepts B
    · simp only [Streams.step, hB, ite_true, Streams.Valid, List.mem_map]
      rintro _ ⟨x, hx, rfl⟩
      split
      · exact .refl _
      · rename_i hw
        rw [Replicator.step_accepts hB] at *
        refine (hv x hx).trans (FeedResponse.Same.symm ?_)
        exact Classical.byContradiction fun hd =>
          hw (feed_wakes (fresh_of_accepts hB) rfl hd)
    · simp only [Streams.step, hB, Bool.false_eq_true, ite_false]
      intro x hx
      rw [Replicator.feed_store (by rw [Replicator.step_refuses (Bool.eq_false_iff.2 hB)])]
      exact hv x hx
  | .event (.write u k o) =>
    intro x hx
    simp only [Streams.step, Replicator.step] at hx ⊢
    rw [Replicator.feed_store (Replicator.write_store ..)]
    exact hv x hx
  | .subscribe u f =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hv x hx
    · obtain ⟨⟩ | ⟨_, ⟨⟩⟩ := hx
      exact .refl _

/-- **Every open stream is current**, after any history: its last answer is
the page the feed endpoint gives its reader now. -/
theorem stream_current (P : Policy) (hs : List StreamRequest) : (Streams.run P hs).Valid P := by
  unfold Streams.run
  suffices ∀ s : Streams, s.Valid P → (hs.foldl (fun s q => (s.step P q).1) s).Valid P from this _ nofun
  induction hs with
  | nil => exact fun _ h => h
  | cons q hs ih => exact fun s hv => ih _ (Streams.step_valid hv q)

end JinagaSpec
