import JinagaSpec.ContentHold
import JinagaSpec.Proofs.ContentCache

/-!
# The reactive hold keeps SEC-1 and SEC-5, and gives SEC-6

* `denied_final`: a read that is neither admitted nor Reactive is never
  admitted, on any store, so refusing it at once (403) is final.
* `held_authorized` (SEC-1 at the moment of the answer): an answer with an
  object is to a user the rules admit on the store when it is given, whose
  proof includes the fact there.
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

/-- **Denied is final.** A read that the rules do not admit and that is not
Reactive has no feed, or a feed whose skeleton no rule shares, so the rules
admit it on no store. -/
theorem denied_final {P : Policy} (hr : P.reactive u p g = false) (hd : P.distributes u p g = false)
    (g' : Graph) : P.distributes u p g' = false := by
  simp only [Policy.reactive, hd, Bool.not_false, Bool.true_and, Bool.and_eq_false_iff, List.all_eq_false,
    Bool.not_eq_false', List.isEmpty_iff] at hr
  rcases hr with hr | ⟨f, hf, he⟩
  · simp [Policy.distributes, hr]
  · refine Bool.eq_false_iff.2 fun h => he ?_
    simp only [Policy.distributes, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨R, hR, hc⟩ := List.any_eq_true.1 (h.2 f hf)
    exact List.any_eq_true.2 ⟨R, hR, Rule.covers_shares hc⟩

/-- A held read that a save does not wake stays held, or stays not held. -/
theorem holds_stable {P : Policy} {g : Graph} {B : List Fact} {x : Held} (hf : Fresh g B)
    (hw : P.wakes g B x = false) : P.holds (g ++ B) x.user x.proof = P.holds g x.user x.proof := by
  cases hu : x.user with
  | none => rfl
  | some u =>
    simp only [Policy.wakes, hu, Option.any_some, Policy.invalidates, Bool.or_eq_false_iff] at hw
    simp only [Policy.holds, Policy.reactive, distributes_stable hf hw.2]

theorem Replicator.step_accepts {P : Policy} {r : Replicator} (hB : r.store.accepts B = true) :
    r.step P (.save B) = { r with store := r.store ++ B } := by
  simp [Replicator.step, hB]

theorem Replicator.step_refuses {P : Policy} {r : Replicator} (hB : r.store.accepts B = false) :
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
held or not, is by an authenticated user whom the distribution rules let run
the proof on the store when it is answered, whose proof includes the content
fact there (`Policy.admits`; `read_authorized` spells it out), and the
object is the one stored under its key then. -/
theorem held_authorized {P : Policy} {h : Holding} {q : Request} (ha : (x, .ok o) ∈ (h.step P q).2) :
    ∃ u, x.user = some u ∧ P.admits (h.step P q).1.replicator.store u x.key x.proof = true ∧
      (h.step P q).1.replicator.objects.lookup x.key = some o := by
  rcases Holding.answer_read ha with h | ⟨h, _⟩
  · cases h
  · exact Replicator.read_ok h.symm

/-- **No read is refused while Reactive.** A read answered 403, held or not, is
not Reactive on the store when it is answered. -/
theorem held_not_forbidden {P : Policy} {h : Holding} {q : Request} (ha : (x, .forbidden) ∈ (h.step P q).2)
    (hu : x.user = some u) : P.reactive u x.proof (h.step P q).1.replicator.store = false := by
  rcases Holding.answer_read ha with h | ⟨h, hh⟩
  · cases h
  · rw [hu] at h hh
    cases hb : x.proof.bound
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

theorem Holding.step_valid {P : Policy} {h : Holding} (hv : h.Valid P) (q : Request) : (h.step P q).1.Valid P := by
  intro x hx
  match q with
  | .event (.save B) =>
    simp only [Holding.step] at hx ⊢
    split at hx
    · rename_i hB
      rw [Replicator.step_accepts hB] at hx ⊢
      simp only [Holding.wake, List.partition_eq_filter_filter, List.mem_filter, Function.comp_apply,
        Bool.not_eq_true', Bool.and_eq_false_imp, Bool.not_eq_false'] at hx
      cases hw : P.wakes h.replicator.store B x
      · rw [holds_stable (fresh_of_accepts hB) hw]; exact hv x hx.1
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

theorem Holding.run_valid (P : Policy) (hs : List Request) : (Holding.run P hs).Valid P := by
  unfold Holding.run
  suffices ∀ h : Holding, h.Valid P → (hs.foldl (fun h q => (h.step P q).1) h).Valid P from this _ nofun
  induction hs with
  | nil => exact fun _ h => h
  | cons q hs ih => exact fun h hv => ih _ (h.step_valid hv q)

/-- **Waking on invalidation is re-evaluating every held read.** On a state
whose held reads are Reactive, an accepted save that wakes only the held reads
`Policy.invalidates` names leaves held, and answers, exactly the reads that
re-evaluating every held read would. -/
theorem Holding.wake_valid {P : Policy} {h : Holding} (hv : h.Valid P) (hB : h.replicator.store.accepts B = true) :
    Holding.wake P (h.replicator.step P (.save B)) (P.wakes h.replicator.store B) h.held =
      Holding.wake P (h.replicator.step P (.save B)) (fun _ => true) h.held := by
  have : ∀ x ∈ h.held, (P.wakes h.replicator.store B x &&
      !P.holds (h.replicator.step P (.save B)).store x.user x.proof) =
      (true && !P.holds (h.replicator.step P (.save B)).store x.user x.proof) := fun x hx => by
    rw [Replicator.step_accepts hB]
    cases hw : P.wakes h.replicator.store B x
    · simp [holds_stable (fresh_of_accepts hB) hw, hv x hx]
    · rfl
  simp only [Holding.wake, List.partition_congr this]

theorem wake_on_invalidates (P : Policy) (hs : List Request) (hB : (Holding.run P hs).replicator.store.accepts B = true) :
    Holding.wake P ((Holding.run P hs).replicator.step P (.save B)) (P.wakes (Holding.run P hs).replicator.store B)
      (Holding.run P hs).held =
    Holding.wake P ((Holding.run P hs).replicator.step P (.save B)) (fun _ => true) (Holding.run P hs).held :=
  Holding.wake_valid (Holding.run_valid P hs) hB

/-- A held read that an accepted save admits is woken, answered as `read`
answers an admitted reader, and held no longer. -/
theorem Holding.live {P : Policy} {h : Holding} (hv : h.Valid P) (hx : x ∈ h.held) (hu : x.user = some u)
    (hB : h.replicator.store.accepts B = true) (ha : P.admits (h.replicator.store ++ B) u x.key x.proof = true) :
    (x, match h.replicator.objects.lookup x.key with
      | none => .notUploaded
      | some o => .ok o) ∈ (h.step P (.event (.save B))).2 ∧ x ∉ (h.step P (.event (.save B))).1.held := by
  have hh := hv x hx
  simp only [hu, Policy.holds, Policy.reactive, Bool.and_eq_true, Bool.not_eq_true'] at hh
  obtain ⟨hb, hd, _⟩ := hh
  have hw : P.wakes h.replicator.store B x = true := by
    cases hw : P.wakes h.replicator.store B x
    · have := admits_stable (e := { user := u, proof := x.proof, key := x.key, admitted := false }) hb
        (fresh_of_accepts hB) (by simpa [Policy.wakes, hu] using hw)
      rw [this] at ha
      simp [Policy.admits, hd] at ha
    · rfl
  have hn : P.holds (h.replicator.store ++ B) x.user x.proof = false := by
    simp only [Policy.admits, Bool.and_eq_true] at ha
    simp [Policy.holds, hu, Policy.reactive, ha.1]
  simp only [Holding.step, hB, ite_true, Replicator.step_accepts hB, Holding.wake,
    List.partition_eq_filter_filter, List.mem_map, List.mem_filter, Function.comp_apply, hw, hn]
  refine ⟨⟨x, ⟨hx, by simp [hw, hn]⟩, ?_⟩, by simp⟩
  rw [hu, read_admitted (r := { store := _, objects := _ }) hb ha]; rfl

/-- **SEC-6.** After any history, a held read of a user whom an accepted save
admits is answered in that step with the object stored under its key then, or
404 `not_uploaded` if there is none, and is held no longer: it is never
answered 403 or 409. -/
theorem held_live {P : Policy} {hs : List Request} (hx : x ∈ (Holding.run P hs).held) (hu : x.user = some u)
    (hB : (Holding.run P hs).replicator.store.accepts B = true)
    (ha : P.admits ((Holding.run P hs).replicator.store ++ B) u x.key x.proof = true) :
    (x, match (Holding.run P hs).replicator.objects.lookup x.key with
      | none => .notUploaded
      | some o => .ok o) ∈ ((Holding.run P hs).step P (.event (.save B))).2 ∧
    x ∉ ((Holding.run P hs).step P (.event (.save B))).1.held :=
  Holding.live (Holding.run_valid P hs) hx hu hB ha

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
  cases user with
  | none => rfl
  | some u =>
    simp only [Replicator.read, hs]
    split; rfl; split; rfl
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
    by_cases hB : g.accepts B
    · obtain ⟨h1, h2⟩ := wake_same (r := { store := g ++ B, objects := o }) (r' := { store := g ++ B, objects := o' })
        rfl (P.wakes g B) held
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
