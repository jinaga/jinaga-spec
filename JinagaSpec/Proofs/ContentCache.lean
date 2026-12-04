import JinagaSpec.ContentCache
import JinagaSpec.Proofs.Content
import JinagaSpec.Proofs.Stream
import JinagaSpec.Proofs.WellFormedCheck

/-!
# The cache never changes an answer (NF-2, SEC-7)

* `isFresh_iff`: the freshness check `Replicator.step` runs before storing a
  batch decides `Fresh`, the hypothesis of `candidates_complete`.
* `Replicator.save_fresh`: a save stores the whole batch, and only if it is
  fresh, or nothing.
* `Replicator.run_closed`: the store holds every predecessor of each fact it
  holds, so a batch with the facts it already stores dropped is fresh
  (`Closed.fresh_new`).
* `yieldsWhere_stable`: for a proof whose descendants are well formed, a fresh
  batch that `Proof.mayChange` does not flag leaves `Proof.yieldsWhere` as it
  was, whichever labels it selects. This is `candidates_complete` read for one
  fact: whether a proof yields `k` depends only on which rows naming `k` it
  reads, and every such row that the batch adds or removes is a candidate.
  `admits_stable` reads it for the reader's proof (`Proof.includes`), and
  `distributes_stable` for each user query that may cover one of its feeds
  (`Proof.yields`).
* `admits_stable`: so does the whole decision, for an entry the save does not
  invalidate.
* `cache_valid`: after any history, every cached decision is the one the
  current store gives, for a bound proof.
* `cached_read`: so the cached replicator answers every read exactly as the
  uncached one does, on the state the same events produce.
* `cached_read_authorized` (SEC-7, pointwise): every read answered with an
  object, from the cache or not, satisfies SEC-1 at that moment.

SEC-7 as written ("once the proof stops yielding the fact, or the user loses
distribution rights, no later read returns the object") is false of Jinaga:
a revocation is a negative existential condition, and a later fact can undo it
(a restore), so a proof can stop and then start yielding again. What holds, and
what the cache must not break, is SEC-1 at the moment of each read.

No theorem here has a hypothesis on the history: `Replicator.step` stores only
a fresh batch (`Replicator.save_fresh`).
-/
namespace JinagaSpec

theorem isFresh_iff (g : Graph) (B : List Fact) : isFresh g B = true ↔ Fresh g B := by
  simp only [isFresh, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨fun h => ⟨fun x hx b hb => (h b hb x hx).1, fun x hx p hp b hb => (h b hb x hx).2 p hp⟩,
    fun h b hb x hx => ⟨h.idNew x hx b hb, fun p hp => h.unreferenced x hx p hp b hb⟩⟩

theorem fresh_of_accepts (hB : Graph.accepts g B = true) : Fresh g B :=
  (isFresh_iff _ _).1 (by simp_all [Graph.accepts])

/-- **A save stores the whole batch, and only if it is fresh, or nothing.** -/
theorem Replicator.save_fresh (P : Policy) (r : Replicator) (B : List Fact) :
    (r.step P (.save B)).store = r.store ∨ (r.step P (.save B)).store = r.store ++ B ∧ Fresh r.store B := by
  unfold step Graph.accepts
  by_cases h : (isFresh r.store B && isClosed r.store B) = true
  · simp only [Bool.and_eq_true] at h
    simp [h, (isFresh_iff _ _).1 h.1]
  · simp [h]

/-- The graph holds every predecessor of each fact it holds. -/
def Closed (g : Graph) : Prop := ∀ x ∈ g, ∀ p ∈ x.predecessors, ∃ y ∈ g, y.id = p.2

theorem isClosed_iff (g : Graph) : isClosed [] g = true ↔ Closed g := by
  simp [isClosed, Closed]

/-- **The store is closed under predecessors**, after any history. -/
theorem Replicator.run_closed (P : Policy) (evs : List Event) : Closed (Replicator.run P evs).store := by
  unfold Replicator.run
  suffices ∀ r : Replicator, Closed r.store → Closed (evs.foldl (step P) r).store from this _ nofun
  induction evs with
  | nil => exact fun _ h => h
  | cons e evs ih =>
    refine fun r hr => ih _ ?_
    cases e with
    | write u k o => show Closed (r.write P u k o).1.store; rw [write_store]; exact hr
    | save B =>
      by_cases h : r.store.accepts B
      · simp only [step, h, ite_true]
        simp only [Graph.accepts, Bool.and_eq_true, isClosed, List.all_eq_true, List.any_eq_true,
          beq_iff_eq] at h
        have hc := h.2
        intro x hx p hp
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨y, hy, e⟩ := hr x hx p hp; exact ⟨y, List.mem_append_left _ hy, e⟩
        · exact hc x hx p hp
      · simpa [step, h] using hr

/-- On a closed store, a batch with the facts the store already holds dropped
is fresh: what a real replicator saves. -/
theorem Closed.fresh_new {g : Graph} (hc : Closed g) (B : List Fact) :
    Fresh g (B.filter fun b => !g.any (·.id == b.id)) := by
  refine ⟨fun x hx b hb he => ?_, fun x hx p hp b hb he => ?_⟩
  · simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hb
    exact hb.2 x hx he
  · simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hb
    obtain ⟨y, hy, e⟩ := hc x hx p hp
    exact hb.2 y hy (e.trans he)

theorem Proof.eq_of_beq {p q : Proof} (h : p.beq q = true) : p = q := by
  obtain ⟨⟨g, ms, pr⟩, gs⟩ := p
  obtain ⟨⟨g', ms', pr'⟩, gs'⟩ := q
  simp only [Proof.beq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1.1, Match.eq_of_beqList h.1.1.2, Projection.eq_of_beq h.1.2, h.2]

theorem any_congr_mem {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.any_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]

theorem all_congr_mem {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.all_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]

/-- **A fresh batch that `mayChange` does not flag leaves `yieldsWhere` as it
was**, whichever labels it selects: whether a proof yields `k` depends only on
which rows naming `k` it reads, and every such row that the batch adds or
removes is a candidate. -/
theorem yieldsWhere_stable {p : Proof} {g : Graph} {B : List Fact} {k : FactId}
    (hwf : ∀ d ∈ p.spec.descendants, WellFormed d) (hf : Fresh g B) (h : p.mayChange g B k = false)
    (sel : Specification → Name → Bool) : p.yieldsWhere (g ++ B) k sel = p.yieldsWhere g k sel := by
  simp only [Proof.mayChange, List.any_eq_false, Bool.not_eq_true] at h
  refine any_congr_mem fun d hd => ?_
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  have hc := candidates_complete d (hwf d hd) hf (d.bindGivens p.givens)
  have hk : ∀ r, ((d.projection.labels.zip r).any fun x => sel d x.1 && x.2 == some k) = true →
      (r ∈ d.read g _ ↔ r ∈ d.read (g ++ B) _) := fun r hr => by
    obtain ⟨x, hx, hs⟩ := List.any_eq_true.1 hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    exact (hc r).resolve_right fun hm =>
      Bool.eq_false_iff.1 (h d hd r hm) (List.elem_iff.2 (hs.2 ▸ (List.of_mem_zip hx).2))
  exact ⟨fun ⟨r, hr, hk'⟩ => ⟨r, (hk r hk').2 hr, hk'⟩, fun ⟨r, hr, hk'⟩ => ⟨r, (hk r hk').1 hr, hk'⟩⟩

/-- **Distribution rights no user query's `mayChange` flags stand.** Which
rule feeds correspond to which feed reads no store. -/
theorem distributes_stable {P : Policy} {g : Graph} {B : List Fact} {u : User} {p : Proof} (hf : Fresh g B)
    (h : (P.userProofs p).any (·.mayChange g B u) = false) :
    P.distributes u p (g ++ B) = P.distributes u p g := by
  simp only [List.any_eq_false, Bool.not_eq_true] at h
  simp only [Policy.distributes, Rule.covers]
  congr 1
  refine all_congr_mem fun f hf' => any_congr_mem fun R hR => any_congr_mem fun a hm => ?_
  simp only [Rule.names]
  congr 1
  cases hq : R.userProof a with
  | none => rfl
  | some q =>
    cases hb : q.bound
    · simp [hb]
    · have hwf := (q.bound_iff.1 hb).2.1
      have hm' : q ∈ P.userProofs p :=
        List.mem_flatMap.2 ⟨f, hf', List.mem_flatMap.2 ⟨R, hR, List.mem_filterMap.2 ⟨a, hm, hq⟩⟩⟩
      simp [hb, confirms_eq_yields hwf, Proof.yields, yieldsWhere_stable hwf hf (h q hm')]

/-- **A decision the save does not invalidate stands.** -/
theorem admits_stable {P : Policy} {g : Graph} {B : List Fact} {e : Entry} (hb : e.proof.bound = true)
    (hf : Fresh g B) (h : P.invalidates g B e = false) :
    P.admits (g ++ B) e.user e.key e.proof = P.admits g e.user e.key e.proof := by
  simp only [Policy.invalidates, Bool.or_eq_false_iff] at h
  simp only [Policy.admits, Proof.includes, yieldsWhere_stable (e.proof.bound_iff.1 hb).2.1 hf h.1,
    distributes_stable hf h.2]

/-- Every cached decision is the one the store gives now, for a bound proof. -/
def Cached.Valid (P : Policy) (c : Cached) : Prop :=
  ∀ e ∈ c.cache, e.proof.bound = true ∧ e.admitted = P.admits c.replicator.store e.user e.key e.proof

/-- On a valid cache, a read answers as `Replicator.read` does, keeps the
cache valid, and changes neither store nor objects. -/
theorem Cached.read_valid {P : Policy} {c : Cached} (hv : c.Valid P) (user : Option User) (key : FactId)
    (p : Proof) :
    (c.read P user key p).2 = c.replicator.read P user key p ∧ (c.read P user key p).1.Valid P ∧
      (c.read P user key p).1.replicator = c.replicator := by
  cases user with
  | none => exact ⟨rfl, hv, rfl⟩
  | some u =>
    cases hb : p.bound
    · simp [read, Replicator.read, hb, hv]
    rw [Replicator.read_bound hb]
    cases he : c.cache.find? fun e => e.user == u && e.key == key && e.proof.beq p <;>
      simp only [Cached.read, Cached.admits, hb, he, Bool.not_true, Bool.false_eq_true, ite_false]
    case some e =>
      have hm := List.find?_some he
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨rfl, rfl⟩, hp⟩ := hm
      rw [← Proof.eq_of_beq hp, ← (hv e (List.mem_of_find?_eq_some he)).2]
      exact ⟨rfl, hv, trivial⟩
    case none =>
      rw [confirmsIncludes_eq_includes (p.bound_iff.1 hb).2.1]
      refine ⟨rfl, fun e he => ?_, trivial⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨hb, rfl⟩
      · exact hv e he

/-- Every request keeps the cache valid, and moves the replicator as its event
does. -/
theorem Cached.step_valid {P : Policy} {c : Cached} (hv : c.Valid P) (q : Request) :
    (c.step P q).Valid P ∧ (c.step P q).replicator = match q.event? with
      | some e => c.replicator.step P e
      | none => c.replicator := by
  match q with
  | .read u key p => exact (read_valid hv u key p).2
  | .hold .. | .tick => exact ⟨hv, rfl⟩
  | .event (.write u key o) =>
    refine ⟨fun e he => ?_, rfl⟩
    simpa [Cached.step, Replicator.step, Replicator.write_store] using hv e he
  | .event (.save B) =>
    refine ⟨fun e he => ?_, rfl⟩
    rw [Cached.step] at he ⊢
    by_cases hB : c.replicator.store.accepts B
    · simp only [hB, ite_true, List.mem_filter, Bool.not_eq_true'] at he
      simpa [Replicator.step, hB, admits_stable (hv e he.1).1 (fresh_of_accepts hB) he.2] using hv e he.1
    · simp only [hB, Bool.false_eq_true, ite_false] at he
      simpa [Replicator.step, hB] using hv e he

theorem Cached.run_valid (P : Policy) (hs : List Request) :
    (Cached.run P hs).Valid P ∧ (Cached.run P hs).replicator = Replicator.run P (hs.filterMap Request.event?) := by
  unfold Cached.run Replicator.run
  suffices ∀ (c : Cached), c.Valid P → (hs.foldl (Cached.step P) c).Valid P ∧
      (hs.foldl (Cached.step P) c).replicator = (hs.filterMap Request.event?).foldl (Replicator.step P) c.replicator from
    this .empty fun _ h => nomatch h
  induction hs with
  | nil => exact fun c hv => ⟨hv, rfl⟩
  | cons q hs ih =>
    intro c hv
    obtain ⟨hv', hr⟩ := step_valid hv q
    refine (ih _ hv').imp_right fun h => h.trans ?_
    cases q <;> simp_all [Request.event?, List.filterMap_cons]

/-- **The cache is valid.** After any history of saves, uploads and reads,
every cached decision is the one the current store gives, for a bound proof. -/
theorem cache_valid (P : Policy) (hs : List Request) : (Cached.run P hs).Valid P :=
  (Cached.run_valid P hs).1

/-- **The cache never changes an answer (NF-2).** After any history, a read
from the cached replicator answers exactly as `Replicator.read` does on the
state the same saves and uploads produce. -/
theorem cached_read (P : Policy) (hs : List Request) (user : Option User) (key : FactId) (p : Proof) :
    ((Cached.run P hs).read P user key p).2 = (Replicator.run P (hs.filterMap Request.event?)).read P user key p := by
  rw [(Cached.read_valid (cache_valid P hs) user key p).1, (Cached.run_valid P hs).2]

/-- **SEC-7, pointwise.** A read answered with an object, whether its decision
came from the cache or not, is authorized on the store at that moment as
SEC-1 says (`read_authorized`). -/
theorem cached_read_authorized {P : Policy} {hs : List Request}
    (h : ((Cached.run P hs).read P user key p).2 = .ok o) :
    P.ReadAuthorized (Cached.run P hs).replicator.store user key p := by
  rw [(Cached.read_valid (cache_valid P hs) user key p).1] at h
  exact read_authorized h

end JinagaSpec
