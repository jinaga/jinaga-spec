import JinagaSpec.Wake
import JinagaSpec.Proofs.Noninterference

/-!
# What wakes a feed's stream (jinaga-spec#102)

* `isWellFormed_tupleSpec`: a bound feed's `tupleSpec` is well formed, the
  hypothesis of the inverses' theorems. A feed that is not bound is answered
  400 on every store, and never wakes.
* `tuples_stable`: a fresh batch that `Proof.tuplesMayChange` does not flag
  leaves a bound feed's tuples as they were, as a set. A tuple is a row of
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
  hypothesis: on the closed store every history builds (`Streams.run_closed`),
  what a save adds is fresh (`fresh_of_accepts`).
-/
namespace JinagaSpec

variable {g : Graph} {B : List Fact}

theorem FeedResponse.Same.symm {a b : FeedResponse} (h : a.Same b) : b.Same a := by
  cases a <;> cases b <;> simp_all [FeedResponse.Same]

theorem FeedResponse.Same.trans {a b c : FeedResponse} (h1 : a.Same b) (h2 : b.Same c) : a.Same c := by
  cases a <;> cases b <;> cases c <;> simp_all [FeedResponse.Same]

/-- A page's tuples are the rows of `tupleSpec`, each with its facts in order. -/
theorem tuples_tupleSpec (s : Specification) (g : Graph) (env : Env) :
    s.tuples g env = (s.tupleSpec.evaluate g env).map (·.filterMap id) := by
  simp [Specification.tuples, Specification.evaluate, Specification.tupleSpec, Projection.labels,
    List.flatMap_map, Component.labels, List.filterMap_map, Function.comp_def, ← List.map_eq_flatMap]

/-- A bound feed's `tupleSpec` is well formed: it has the feed's givens and
matches, which its first descendant checks, and projects only its unknowns. -/
theorem isWellFormed_tupleSpec {f : Proof} (hb : f.feedBound = true) : isWellFormed f.spec.tupleSpec = true := by
  have hd : { f.spec with matchList := f.spec.matchList ++ [] } ∈ f.spec.descendants :=
    List.mem_map.2 ⟨([], f.spec.projection), by rw [Projection.paths]; exact List.mem_cons_self, rfl⟩
  have := List.all_eq_true.1 (by simp_all [Proof.feedBound, Specification.isFeedBindable] : isWellFormedDeep f.spec = true) _ hd
  simp only [isWellFormed, Bool.and_eq_true, List.append_nil] at this ⊢
  exact ⟨this.1, by simpa [Specification.tupleSpec, Projection.labels, Component.labels] using
    fun x hx => Or.inr ⟨x, hx, rfl⟩⟩

/-- **The tuples stand** when `tuplesMayChange` does not flag the batch. -/
theorem tuples_stable {f : Proof} (hb : f.feedBound = true) (hf : Fresh g B) (h : f.tuplesMayChange g B = false) (t : List FactId) :
    t ∈ f.spec.tuples (g ++ B) (f.spec.bindGivens f.givens) ↔ t ∈ f.spec.tuples g (f.spec.bindGivens f.givens) := by
  simp only [Proof.tuplesMayChange, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff,
    List.any_eq_false, Bool.not_eq_true] at h
  obtain ⟨hgiv, hc⟩ := h
  have hcov := candidates_evaluate _ ((isWellFormed_iff _).1 (isWellFormed_tupleSpec hb)) hf (f.spec.bindGivens f.givens)
    fun b hb => by simpa using hgiv b hb
  simp only [tuples_tupleSpec, List.mem_map]
  exact exists_congr fun a => and_congr_left' ((hcov a).resolve_right (by simp [hc])).symm

/-- **Whether a rule covers the feed stands** when no user query the feed
endpoint runs for it is flagged for `u`. -/
theorem covers_stable {P : Policy} {R : Rule} (hR : R ∈ P.rules) {u : Option User} {f : Proof} (hf : Fresh g B)
    (h : (P.feedUserProofs f).any (fun q => u.any (q.mayChange g B)) = false) : R.covers u f (g ++ B) = R.covers u f g :=
  any_congr_mem fun _ ha => Rule.names_stable hf h fun _ hq =>
    List.mem_flatMap.2 ⟨R, hR, List.mem_filterMap.2 ⟨_, ha, hq⟩⟩

/-- **Liveness.** If a page of `f` to `u` on the store with a fresh batch
would differ from the page before it, the batch wakes `u`'s stream of `f`. -/
theorem feed_wakes {P : Policy} {r r' : Replicator} {u : Option User} {f : Proof} (hf : Fresh r.store B)
    (hs : r'.store = r.store ++ B) (hd : ¬ (r'.feed P u f).Same (r.feed P u f)) :
    P.wakesFeed r.store B u f = true := by
  refine Classical.byContradiction fun hw => hd ?_
  cases hb : f.feedBound
  · simp [Replicator.feed, hb, FeedResponse.Same]
  simp only [Bool.not_eq_true, Policy.wakesFeed, hb, Bool.true_and, Bool.or_eq_false_iff] at hw
  simp only [Replicator.feed, hb, Bool.not_true, Bool.false_eq_true, ite_false, hs,
    any_congr_mem fun R hR => covers_stable hR hf hw.2]
  split; · exact .refl _
  split
  · exact tuples_stable hb hf hw.1
  · exact .refl _

/-- **Safety.** Every answer a request sends to a stream is the feed
endpoint's answer to its reader, on the store after the request. -/
theorem stream_served {P : Policy} {s : Streams} {q : StreamRequest} {x : Subscription} {resp : FeedResponse}
    (ha : (x, resp) ∈ (s.step P q).2) : resp = (s.step P q).1.replicator.feed P x.user x.feed := by
  match q with
  | .event (.save B) =>
    by_cases hB : s.replicator.store.accepts (s.replicator.store.newIn B)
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

/-- **A woken stream is sent its page**: a fresh batch after which the page of
`x`'s feed differs from the page before sends `x` the new page. -/
theorem stream_sends {P : Policy} {s : Streams} {B : List Fact} {x : Subscription} (hx : x ∈ s.subs)
    (hc : Closed s.replicator.store) (hB : s.replicator.store.accepts (s.replicator.store.newIn B) = true)
    (hd : ¬ ((s.step P (.event (.save B))).1.replicator.feed P x.user x.feed).Same
      (s.replicator.feed P x.user x.feed)) :
    (x, (s.step P (.event (.save B))).1.replicator.feed P x.user x.feed) ∈
      (s.step P (.event (.save B))).2 := by
  have hw := feed_wakes (fresh_of_accepts hc hB) (by simp [Streams.step, hB, Replicator.step]) hd
  simp only [Streams.step, hB, ite_true, List.mem_map, List.mem_filter]
  exact ⟨x, ⟨hx, hw⟩, rfl⟩

/-- Each open stream's last answer is `Same` as the page the feed endpoint gives now. -/
def Streams.Valid (P : Policy) (s : Streams) : Prop :=
  ∀ x ∈ s.subs, x.last.Same (s.replicator.feed P x.user x.feed)

/-- Every request keeps the store closed. -/
theorem Streams.step_closed {P : Policy} {s : Streams} (hc : Closed s.replicator.store) (q : StreamRequest) :
    Closed (s.step P q).1.replicator.store := by
  match q with
  | .event (.save B) => simp only [Streams.step]; split <;> exact Replicator.step_closed P hc _
  | .event (.write ..) => exact Replicator.step_closed P hc _
  | .subscribe .. => exact hc

/-- The store is closed after any history, so `stream_sends` holds of every
state a history builds. -/
theorem Streams.run_closed (P : Policy) (hs : List StreamRequest) : Closed (Streams.run P hs).replicator.store :=
  foldl_inv (P := fun s : Streams => Closed s.replicator.store) (fun _ q hc => Streams.step_closed hc q) hs .empty nofun

/-- **After any history, a woken stream is sent its page**: `stream_sends`
on every state a history builds, whose store is closed. -/
theorem stream_sends_run {P : Policy} {hs : List StreamRequest} {B : List Fact} {x : Subscription}
    (hx : x ∈ (Streams.run P hs).subs)
    (hB : (Streams.run P hs).replicator.store.accepts ((Streams.run P hs).replicator.store.newIn B) = true)
    (hd : ¬ (((Streams.run P hs).step P (.event (.save B))).1.replicator.feed P x.user x.feed).Same
      ((Streams.run P hs).replicator.feed P x.user x.feed)) :
    (x, ((Streams.run P hs).step P (.event (.save B))).1.replicator.feed P x.user x.feed) ∈
      ((Streams.run P hs).step P (.event (.save B))).2 :=
  stream_sends hx (Streams.run_closed P hs) hB hd

theorem Streams.step_valid {P : Policy} {s : Streams} (hv : s.Valid P) (hc : Closed s.replicator.store)
    (q : StreamRequest) : (s.step P q).1.Valid P := by
  match q with
  | .event (.save B) =>
    by_cases hB : s.replicator.store.accepts (s.replicator.store.newIn B)
    · simp only [Streams.step, hB, ite_true, Streams.Valid, List.mem_map]
      rintro _ ⟨x, hx, rfl⟩
      split
      · exact .refl _
      · rename_i hw
        rw [Replicator.step_accepts hB] at *
        refine (hv x hx).trans (FeedResponse.Same.symm ?_)
        exact Classical.byContradiction fun hd =>
          hw (feed_wakes (fresh_of_accepts hc hB) rfl hd)
    · simpa [Streams.step, Streams.Valid, hB, Replicator.step_refuses (Bool.eq_false_iff.2 hB)] using hv
  | .event (.write u k o) =>
    simpa [Streams.step, Streams.Valid, Replicator.step, Replicator.feed, Replicator.write_store] using hv
  | .subscribe u f =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hv x hx
    · obtain ⟨⟩ | ⟨_, ⟨⟩⟩ := hx
      exact .refl _

/-- **Every open stream is current**, after any history: its last answer is
`Same` as the page the feed endpoint gives its reader now. -/
theorem stream_current (P : Policy) (hs : List StreamRequest) : (Streams.run P hs).Valid P :=
  (foldl_inv (P := fun s : Streams => s.Valid P ∧ Closed s.replicator.store)
    (fun _ q hv => ⟨Streams.step_valid hv.1 hv.2 q, Streams.step_closed hv.2 q⟩) hs .empty
    ⟨(fun _ h => nomatch h), nofun⟩).1

end JinagaSpec
