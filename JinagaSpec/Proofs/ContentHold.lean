import JinagaSpec.ContentHold
import JinagaSpec.Proofs.ContentCache

/-!
# The reactive hold keeps SEC-1 and SEC-5, and gives SEC-6

* `denied_final`: a read that no rule names the reader for and that is not
  Reactive is admitted to that reader on no store, so refusing it at once
  (403, or 401 to an anonymous reader) is final. An anonymous reader is never
  Reactive (jinaga-spec#118). `denied_final_user`: when the reader is a user,
  the read is admitted to no reader, on no store: no rule matches it.
* `held_authorized` (SEC-1 at the moment of the answer): an answer with an
  object is to a user the rules admit on the store when it is given
  (`Policy.admits`, which `read_returned` spells out).
* `held_not_forbidden`: no read is answered 403 while it is Reactive.
* `held_live` (SEC-6): a held read that an accepted save admits is answered
  in that step with the object, looked up then, or 404 `not_uploaded`, and is
  held no longer, so it is never answered 403 or 409.
* `held_expires`: the tick a held read's deadline names answers it 409, and
  a hold for no ticks is never held.
* `held_noninterference` (SEC-5): which reads are answered, at which request,
  and every answer but the object an admitted reader gets, do not depend on
  which objects are stored.
* `wake_on_invalidates`: waking only the held reads that `Policy.invalidates`
  names is waking every held read on every save.

`held_live` and `wake_on_invalidates` hold after any history
(`Holding.run_valid`: every held read is Reactive on the current store); the
others hold of every state.
-/
namespace JinagaSpec

/-- **Denied is final.** A read that no rule names the reader for and that is
not Reactive is admitted to that reader on no store: a user's matches no
rule's specification, and no rule with no user query matches an anonymous
reader's, which is never Reactive, since whether a rule names it reads no
store (`Rule.names_none`). -/
theorem denied_final {P : Policy} (hr : P.reactive u p g = false) (hn : P.names g u p = false)
    (g' : Graph) (key : FactId) : P.admits g' u key p = false :=
  Bool.eq_false_iff.2 fun h => by
    obtain ⟨hn', hm⟩ := admits_names h
    cases u
    · simp only [Policy.names, Rule.names_none] at hn hn'
      exact absurd hn' (by simp [hn])
    · simp [Policy.reactive, hn, hm] at hr

/-- **Denied to a user is denied to all.** A user's read that no rule names
the user for and that is not Reactive matches no rule, so it is admitted to no
reader, a user or anonymous, on any store. -/
theorem denied_final_user {P : Policy} (hu : u.isSome = true) (hr : P.reactive u p g = false)
    (hn : P.names g u p = false) (v : Option User) (g' : Graph) (key : FactId) : P.admits g' v key p = false :=
  Bool.eq_false_iff.2 fun h => by simp [Policy.reactive, hu, hn, (admits_names h).2] at hr

/-- A held read that a save does not wake stays held, or stays not held. -/
theorem holds_stable {P : Policy} {g : Graph} {B : List Fact} {x : Held} (hf : Fresh g B)
    (hw : P.wakes g B x = false) : P.holds (g ++ B) x.user x.proof = P.holds g x.user x.proof := by
  simp only [Policy.wakes, Policy.invalidates, Bool.or_eq_false_iff] at hw
  simp only [Policy.holds, Policy.reactive, names_stable hf hw.2]

theorem Replicator.step_accepts {P : Policy} {r : Replicator} (hB : r.store.accepts (r.store.newIn B) = true) :
    r.step P (.save B) = { r with store := r.store ++ r.store.newIn B } := by
  simp [Replicator.step, hB]

theorem Replicator.step_refuses {P : Policy} {r : Replicator} (hB : r.store.accepts (r.store.newIn B) = false) :
    r.step P (.save B) = r := by
  simp [Replicator.step, hB]

theorem List.partition_congr {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.partition p = l.partition q := by
  simp only [List.partition_eq_filter_filter, List.filter_congr h,
    List.filter_congr fun x hx => congrArg (!·) (h x hx), Function.comp_def]

/-- Every answer is 409, or `read`'s answer on the replicator after the
request, to a read not held there. -/
theorem Holding.answer_read {P : Policy} {h : Holding} {q : Request} (ha : (x, resp) ∈ (h.step P q).2) :
    resp = .undecided ∨ resp = (h.step P q).1.replicator.read P x.user x.key x.proof ∧
      P.holds (h.step P q).1.replicator.store x.user x.proof = false := by
  match q with
  | .event (.save B) =>
    simp only [Holding.step] at ha ⊢
    split at ha
    · simp only [Holding.wake, List.partition_eq_filter_filter, List.mem_map, List.mem_filter,
        Bool.and_eq_true, Bool.not_eq_true', Prod.mk.injEq] at ha
      obtain ⟨_, ⟨_, _, hh⟩, rfl, rfl⟩ := ha
      exact .inr ⟨rfl, hh⟩
    · cases ha
  | .event (.write ..) | .read .. => cases ha
  | .hold u k p n =>
    by_cases hh : P.holds h.replicator.store u p
    · by_cases hn : n = 0 <;> simp [Holding.step, hh, hn] at ha
      exact .inl ha.2
    · simp only [Holding.step, hh, Bool.not_false, ite_true, List.mem_singleton, Prod.mk.injEq] at ha ⊢
      obtain ⟨rfl, rfl⟩ := ha
      exact .inr ⟨rfl, Bool.eq_false_iff.2 hh⟩
  | .tick =>
    simp only [Holding.step, List.partition_eq_filter_filter, List.mem_map, Prod.mk.injEq] at ha
    obtain ⟨_, _, _, rfl⟩ := ha
    exact .inl rfl

/-- **SEC-1 at the moment of the answer.** A read answered with an object,
held or not, is by a reader to whom the rules return the content fact on the
store when it is answered (`Policy.admits`; `read_returned` spells it out),
and the object is the one stored under its key then. -/
theorem held_authorized {P : Policy} {h : Holding} {q : Request} (ha : (x, .ok o) ∈ (h.step P q).2) :
    P.admits (h.step P q).1.replicator.store x.user x.key x.proof = true ∧
      (h.step P q).1.replicator.objects.lookup x.key = some o := by
  rcases Holding.answer_read ha with h | ⟨h, _⟩
  · cases h
  · exact Replicator.read_ok h.symm

/-- **No read is refused while Reactive.** A read answered 403, held or not, is
not Reactive on the store when it is answered. -/
theorem held_not_forbidden {P : Policy} {h : Holding} {q : Request} (ha : (x, .forbidden) ∈ (h.step P q).2) :
    P.reactive x.user x.proof (h.step P q).1.replicator.store = false := by
  rcases Holding.answer_read ha with h | ⟨h, hh⟩
  · cases h
  · cases hb : x.proof.bound
    · simp [Replicator.read, hb] at h
    · simpa [Policy.holds, hb] using hh

/-- **The tick its deadline names answers a held read 409**, and it is held no
longer; a hold for no ticks is never held, so is answered at once. -/
theorem held_expires {P : Policy} {h : Holding} (hx : x ∈ h.held) (hd : x.deadline ≤ h.now + 1) :
    (x, .undecided) ∈ (h.step P .tick).2 ∧ x ∉ (h.step P .tick).1.held ∧
      (h.step P (.hold u k p 0)).1.held = h.held := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Holding.step, List.partition_eq_filter_filter, hx, hd]
  · simp [Holding.step, List.partition_eq_filter_filter, hd]
  · by_cases hh : P.holds h.replicator.store u p <;> simp [Holding.step, hh]

/-! ## After any history, every held read is Reactive -/

/-- Every held read is held on the current store: its proof is bound and it is
Reactive. -/
def Holding.Valid (P : Policy) (h : Holding) : Prop :=
  ∀ x ∈ h.held, P.holds h.replicator.store x.user x.proof = true

/-- Every request keeps the store closed. -/
theorem Holding.step_closed {P : Policy} {h : Holding} (hc : Closed h.replicator.store) (q : Request) :
    Closed (h.step P q).1.replicator.store := by
  match q with
  | .event e => cases e <;> simp only [Holding.step] <;> exact Replicator.step_closed P hc _
  | .read .. => exact hc
  | .hold .. => simp only [Holding.step]; split <;> (try split) <;> exact hc
  | .tick => exact hc

theorem Holding.run_closed (P : Policy) (hs : List Request) : Closed (Holding.run P hs).replicator.store :=
  foldl_inv (P := fun h : Holding => Closed h.replicator.store) (fun _ q hc => Holding.step_closed hc q) hs _ nofun

theorem Holding.step_valid {P : Policy} {h : Holding} (hv : h.Valid P) (hc : Closed h.replicator.store) (q : Request) :
    (h.step P q).1.Valid P := by
  intro x hx
  match q with
  | .event (.save B) =>
    simp only [Holding.step] at hx ⊢
    split at hx
    · rename_i hB
      rw [Replicator.step_accepts hB] at hx ⊢
      simp only [Holding.wake, List.partition_eq_filter_filter, List.mem_filter, Function.comp_apply,
        Bool.not_eq_true', Bool.and_eq_false_imp, Bool.not_eq_false'] at hx
      cases hw : P.wakes h.replicator.store (h.replicator.store.newIn B) x
      · rw [holds_stable (fresh_of_accepts hc hB) hw]; exact hv x hx.1
      · exact hx.2 hw
    · rw [Replicator.step_refuses (Bool.eq_false_iff.2 ‹_›)]; exact hv x hx
  | .event (.write u k o) =>
    simp only [Holding.step, Replicator.step, Replicator.write_store] at hx ⊢; exact hv x hx
  | .read .. => exact hv x hx
  | .hold u k p n =>
    by_cases hh : P.holds h.replicator.store u p
    · by_cases hn : n = 0 <;> simp [Holding.step, hh, hn] at hx ⊢
      · exact hv x hx
      · rcases hx with hx | rfl
        · exact hv x hx
        · exact hh
    · simp [Holding.step, hh] at hx ⊢; exact hv x hx
  | .tick =>
    simp only [Holding.step, List.partition_eq_filter_filter, List.mem_filter] at hx
    exact hv x hx.1

theorem Holding.run_valid (P : Policy) (hs : List Request) : (Holding.run P hs).Valid P :=
  (foldl_inv (P := fun h : Holding => h.Valid P ∧ Closed h.replicator.store)
    (fun h q hv => ⟨h.step_valid hv.1 hv.2 q, Holding.step_closed hv.2 q⟩) hs Holding.empty ⟨(fun _ h => nomatch h), nofun⟩).1

/-- **Waking on invalidation is re-evaluating every held read.** On a state
whose held reads are Reactive, an accepted save that wakes only the held reads
`Policy.invalidates` names leaves held, and answers, exactly the reads that
re-evaluating every held read would. -/
theorem Holding.wake_valid {P : Policy} {h : Holding} (hv : h.Valid P) (hc : Closed h.replicator.store)
    (hB : h.replicator.store.accepts (h.replicator.store.newIn B) = true) :
    Holding.wake P (h.replicator.step P (.save B)) (P.wakes h.replicator.store (h.replicator.store.newIn B)) h.held =
      Holding.wake P (h.replicator.step P (.save B)) (fun _ => true) h.held := by
  have : ∀ x ∈ h.held, (P.wakes h.replicator.store (h.replicator.store.newIn B) x &&
      !P.holds (h.replicator.step P (.save B)).store x.user x.proof) =
      (true && !P.holds (h.replicator.step P (.save B)).store x.user x.proof) := fun x hx => by
    rw [Replicator.step_accepts hB]
    cases hw : P.wakes h.replicator.store (h.replicator.store.newIn B) x
    · simp [holds_stable (fresh_of_accepts hc hB) hw, hv x hx]
    · rfl
  simp only [Holding.wake, List.partition_congr this]

theorem wake_on_invalidates (P : Policy) (hs : List Request)
    (hB : (Holding.run P hs).replicator.store.accepts ((Holding.run P hs).replicator.store.newIn B) = true) :
    Holding.wake P ((Holding.run P hs).replicator.step P (.save B))
      (P.wakes (Holding.run P hs).replicator.store ((Holding.run P hs).replicator.store.newIn B)) (Holding.run P hs).held =
    Holding.wake P ((Holding.run P hs).replicator.step P (.save B)) (fun _ => true) (Holding.run P hs).held :=
  Holding.wake_valid (Holding.run_valid P hs) (Holding.run_closed P hs) hB

/-- A held read that an accepted save admits is woken, answered as `read`
answers an admitted reader, and held no longer. -/
theorem Holding.live {P : Policy} {h : Holding} (hv : h.Valid P) (hc : Closed h.replicator.store) (hx : x ∈ h.held)
    (hB : h.replicator.store.accepts (h.replicator.store.newIn B) = true)
    (ha : P.admits (h.replicator.store ++ h.replicator.store.newIn B) x.user x.key x.proof = true) :
    (x, match h.replicator.objects.lookup x.key with
      | none => .notUploaded
      | some o => .ok o) ∈ (h.step P (.event (.save B))).2 ∧ x ∉ (h.step P (.event (.save B))).1.held := by
  have hh := hv x hx
  simp only [Policy.holds, Policy.reactive, Bool.and_eq_true, Bool.not_eq_true'] at hh
  obtain ⟨hb, -, hd⟩ := hh
  have hw : P.wakes h.replicator.store (h.replicator.store.newIn B) x = true := by
    cases hw : P.wakes h.replicator.store (h.replicator.store.newIn B) x
    · have := admits_stable (e := { user := x.user, proof := x.proof, key := x.key, admitted := false })
        (fresh_of_accepts hc hB) hw
      rw [this] at ha
      simp [(admits_names ha).1] at hd
    · rfl
  have hn : P.holds (h.replicator.store ++ h.replicator.store.newIn B) x.user x.proof = false := by
    simp [Policy.holds, Policy.reactive, (admits_names ha).1]
  simp only [Holding.step, hB, ite_true, Replicator.step_accepts hB, Holding.wake,
    List.partition_eq_filter_filter, List.mem_map, List.mem_filter, Function.comp_apply, hw, hn]
  refine ⟨⟨x, ⟨hx, by simp [hw, hn]⟩, ?_⟩, by simp⟩
  rw [read_admitted (r := { store := _, objects := _ }) hb ha]; rfl

/-- **SEC-6.** After any history, a held read of a user whom an accepted save
admits is answered in that step with the object stored under its key then, or
404 `not_uploaded` if there is none, and is held no longer: it is never
answered 403 or 409. -/
theorem held_live {P : Policy} {hs : List Request} (hx : x ∈ (Holding.run P hs).held)
    (hB : (Holding.run P hs).replicator.store.accepts ((Holding.run P hs).replicator.store.newIn B) = true)
    (ha : P.admits ((Holding.run P hs).replicator.store ++ (Holding.run P hs).replicator.store.newIn B)
      x.user x.key x.proof = true) :
    (x, match (Holding.run P hs).replicator.objects.lookup x.key with
      | none => .notUploaded
      | some o => .ok o) ∈ ((Holding.run P hs).step P (.event (.save B))).2 ∧
    x ∉ ((Holding.run P hs).step P (.event (.save B))).1.held :=
  Holding.live (Holding.run_valid P hs) (Holding.run_closed P hs) hx hB ha

/-! ## SEC-5 -/

/-- What an answer tells a reader the rules do not admit: all of it. Only an
admitted reader is answered with the object or 404 `not_uploaded`
(`read_admitted`), and this forgets which. -/
def Response.outcome : Response → Option Response
  | .ok _ | .notUploaded => none
  | r => some r

/-- Each answer, with the object forgotten. -/
def outcomes (a : List (Held × Response)) : List (Held × Option Response) :=
  a.map fun (x, r) => (x, r.outcome)

theorem read_outcome {P : Policy} {r r' : Replicator} (hs : r.store = r'.store) :
    (r.read P user key p).outcome = (r'.read P user key p).outcome := by
  simp only [Replicator.read, hs]
  split; rfl; split; rfl; split; rfl
  cases r.objects.lookup key <;> cases r'.objects.lookup key <;> rfl

theorem Holding.wake_same {P : Policy} {r r' : Replicator} (hs : r.store = r'.store) (w : Held → Bool)
    (l : List Held) : (wake P r w l).1 = (wake P r' w l).1 ∧ outcomes (wake P r w l).2 = outcomes (wake P r' w l).2 := by
  simp only [wake, List.partition_eq_filter_filter, hs, outcomes, List.map_map, true_and]
  exact List.map_congr_left fun x _ => by simp [read_outcome hs]

/-- Two states that differ at most in which objects are stored. -/
def Holding.Same (h h' : Holding) : Prop :=
  h.replicator.store = h'.replicator.store ∧ h.held = h'.held ∧ h.now = h'.now ∧ h.count = h'.count

theorem Holding.step_same {P : Policy} {h h' : Holding} (hs : h.Same h') (q : Request) :
    (h.step P q).1.Same (h'.step P q).1 ∧ outcomes (h.step P q).2 = outcomes (h'.step P q).2 := by
  obtain ⟨⟨g, o⟩, held, now, count⟩ := h
  obtain ⟨⟨_, o'⟩, _, _, _⟩ := h'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
  match q with
  | .event (.save B) =>
    by_cases hB : g.accepts (g.newIn B)
    · obtain ⟨h1, h2⟩ := wake_same (r := { store := g ++ g.newIn B, objects := o })
        (r' := { store := g ++ g.newIn B, objects := o' }) rfl (P.wakes g (g.newIn B)) held
      simp only [Holding.step, hB, ite_true, Replicator.step_accepts (r := { store := g, objects := _ }) hB]
      exact ⟨⟨rfl, h1, rfl, rfl⟩, h2⟩
    · simp only [Holding.step, hB, Bool.false_eq_true, ite_false,
        Replicator.step_refuses (r := { store := g, objects := _ }) (Bool.eq_false_iff.2 hB)]
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, trivial⟩
  | .event (.write u k b) =>
    simp only [Holding.step, Replicator.step]
    exact ⟨⟨by rw [Replicator.write_store, Replicator.write_store], rfl, rfl, rfl⟩, trivial⟩
  | .read .. => exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  | .hold u k p n =>
    by_cases hp : P.holds g u p
    · by_cases hn : n = 0 <;> simp only [Holding.step, hp, hn, Bool.not_true, Bool.false_eq_true, ite_false,
        beq_self_eq_true, ite_true, beq_iff_eq]
      all_goals exact ⟨⟨rfl, rfl, rfl, rfl⟩, trivial⟩
    · simp only [Holding.step, hp, Bool.not_false, ite_true, outcomes, List.map_cons, List.map_nil,
        read_outcome (r := { store := g, objects := o }) (r' := { store := g, objects := o' }) rfl]
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, trivial⟩
  | .tick => exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

theorem Holding.answersFrom_same {P : Policy} {h h' : Holding} (hs : h.Same h') (rs : List Request) :
    (answersFrom P h rs).map outcomes = (answersFrom P h' rs).map outcomes := by
  induction rs generalizing h h' with
  | nil => rfl
  | cons q rs ih =>
    obtain ⟨h1, h2⟩ := step_same (P := P) hs q
    simp only [answersFrom, List.map_cons, h2, ih h1]

/-- **SEC-5 for the hold.** From any state, which reads are answered, at
which request, and every answer but the object (or its absence) that only an
admitted reader gets, do not depend on which objects are stored. So to a
reader the rules never admit, every answer, and the moment of each, is the
same whatever is stored. -/
theorem held_noninterference (P : Policy) (h : Holding) (objects : List (FactId × Bytes)) (rs : List Request) :
    (Holding.answersFrom P h rs).map outcomes =
      (Holding.answersFrom P { h with replicator := { h.replicator with objects } } rs).map outcomes :=
  Holding.answersFrom_same (h := h) (h' := { h with replicator := { h.replicator with objects } }) ⟨rfl, rfl, rfl, rfl⟩ rs

end JinagaSpec
