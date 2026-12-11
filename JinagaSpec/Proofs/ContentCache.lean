import JinagaSpec.ContentCache
import JinagaSpec.Proofs.Content
import JinagaSpec.Proofs.Stream
import JinagaSpec.Proofs.WellFormedCheck
import JinagaSpec.Proofs.PlaceGivens

/-!
# The cache never changes an answer (NF-2, SEC-7)

* `isFresh_iff`: `isFresh` decides `Fresh`, the hypothesis of
  `candidates_complete`.
* `Graph.accepts_newIn`, `Replicator.run_save`: a save stores the facts of the
  batch the store does not hold, each once (`Graph.newIn`), exactly when the
  batch as sent names only predecessors stored or in it and gives no id to two
  different facts; otherwise nothing (jinaga-spec#165, decision 4).
* `Replicator.save_fresh`, `fresh_of_accepts`: on a closed store, what a save
  adds is fresh. So a save needs no freshness check of its own.
* `Replicator.run_closed`, `Replicator.run_nodup`, `Replicator.run_idsUnique`:
  after any history the store holds every predecessor of each fact it holds,
  and each fact once, under its own id.
* `yields_stable`: for a proof whose descendants are well formed, a fresh
  batch that `Proof.mayChange` does not flag leaves `Proof.yields` as it was.
  This is `candidates_complete` read for one fact: whether a proof yields `k`
  depends only on which rows naming `k` it reads, and every such row that the
  batch adds or removes is a candidate. `admits_stable` reads it for each
  rule's key proof (`Specification.keyProof`) and each user query
  (`Rule.names_stable`), and `names_stable` for the user queries alone, which
  decide whether a read is Reactive.
* `admits_stable`: so does the whole decision, for an entry the save does not
  invalidate.
* `cache_valid`: after any history, every cached decision is the one the
  current store gives.
* `cached_read`: so the cached replicator answers every read exactly as the
  uncached one does, on the state the same events produce.
* `cached_read_returned` (SEC-7, pointwise): every read answered with an
  object, from the cache or not, satisfies T4 at that moment.

SEC-7 as written ("once the proof stops yielding the fact, or the user loses
distribution rights, no later read returns the object") is false of Jinaga:
a revocation is a negative existential condition, and a later fact can undo it
(a restore), so a proof can stop and then start yielding again. What holds, and
what the cache must not break, is T4 at the moment of each read.

No theorem here has a hypothesis on the history: on the closed store every
history builds (`Replicator.run_closed`), a save adds only a fresh batch
(`Replicator.save_fresh`).
-/
namespace JinagaSpec

theorem isFresh_iff (g : Graph) (B : List Fact) : isFresh g B = true ↔ Fresh g B := by
  simp only [isFresh, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨fun h => ⟨fun x hx b hb => (h b hb x hx).1, fun x hx p hp b hb => (h b hb x hx).2 p hp⟩,
    fun h b hb x hx => ⟨h.idNew x hx b hb, fun p hp => h.unreferenced x hx p hp b hb⟩⟩

theorem mem_newIn {g : Graph} {B : List Fact} {b : Fact} : b ∈ g.newIn B ↔ b ∈ B ∧ b ∉ g := by
  simp [Graph.newIn, List.mem_eraseDups]

theorem isIdsUnique_iff (g : Graph) (B : List Fact) :
    isIdsUnique g B = true ↔ ∀ b ∈ B, ∀ x ∈ g ++ B, x.id = b.id → x = b := by
  simp only [isIdsUnique, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  exact forall₂_congr fun _ _ => forall₂_congr fun _ _ =>
    ⟨fun h he => h.resolve_left (· he), fun h => if he : _ then .inr (h he) else .inl he⟩

/-- The ids check on the empty store decides `Graph.IdsUnique`, the
hypothesis of `Graph.accepts_newIn`. -/
theorem isIdsUnique_nil (g : Graph) : isIdsUnique [] g = true ↔ g.IdsUnique := by
  rw [isIdsUnique_iff, List.nil_append]
  exact ⟨fun h a ha b hb e => (h a ha b hb e.symm).symm, fun h b hb x hx e => h x hx b hb e⟩

/-- The graph holds every predecessor of each fact it holds. -/
def Closed (g : Graph) : Prop := ∀ x ∈ g, ∀ p ∈ x.predecessors, ∃ y ∈ g, y.id = p.2

theorem isClosed_iff (g : Graph) : isClosed [] g = true ↔ Closed g := by
  simp [isClosed, Closed]

/-- No fact of `g` has the id of a fact a save onto `g` stores. -/
theorem idNew_of_accepts {g : Graph} {B : List Fact} (hB : g.accepts (g.newIn B) = true) : ∀ x ∈ g, ∀ b ∈ g.newIn B, x.id ≠ b.id :=
  fun x hx b hb he => (mem_newIn.1 hb).2 <|
    ((isIdsUnique_iff _ _).1 (by simp_all [Graph.accepts]) b hb x (List.mem_append_left _ hx) he) ▸ hx

/-- **What a save stores on a closed store is fresh**: a fact of the store with
the id of a stored fact of the batch would be that fact, and the batch holds
none the store does; a stored fact names only stored facts. -/
theorem fresh_of_accepts {g : Graph} {B : List Fact} (hc : Closed g) (hB : g.accepts (g.newIn B) = true) : Fresh g (g.newIn B) :=
  ⟨idNew_of_accepts hB, fun x hx p hp b hb he =>
    let ⟨y, hy, e⟩ := hc x hx p hp; idNew_of_accepts hB y hy b hb (e.trans he)⟩

/-- A fact of the batch the store does not hold is new. -/
theorem mem_newIn_of {g : Graph} {B : List Fact} {b : Fact} (hb : b ∈ B) : b ∈ g ∨ b ∈ g.newIn B :=
  (Classical.em (b ∈ g)).imp_right fun h => mem_newIn.2 ⟨hb, h⟩

/-- **A save stores the batch's new facts exactly when the batch, as sent,
names only stored predecessors or its own, and gives no id to two different
facts** (maintainer decision 4, jinaga-spec#165): dropping the facts the
store holds and the repeats neither hides a collision nor refuses a batch for
naming a fact twice. On a closed store that holds each fact once, as every
store a history builds is (`Replicator.run_closed`, `Replicator.run_idsUnique`). -/
theorem Graph.accepts_newIn {g : Graph} {B : List Fact} (hc : Closed g) (hs : g.IdsUnique) :
    g.accepts (g.newIn B) = (isClosed g B && isIdsUnique g B) := by
  have hm : ∀ {y : Fact}, y ∈ g ++ g.newIn B ↔ y ∈ g ++ B := fun {y} => by
    simp only [List.mem_append, mem_newIn]
    exact ⟨fun h => h.imp_right (·.1), fun h => h.elim .inl fun hy => (mem_newIn_of hy).imp_right mem_newIn.1⟩
  simp only [Graph.accepts]
  congr 1
  · rw [Bool.eq_iff_iff]
    simp only [isClosed, List.all_eq_true, List.any_eq_true, beq_iff_eq]
    refine ⟨fun h b hb p hp => ?_, fun h b hb p hp => ?_⟩
    · rcases mem_newIn_of (g := g) hb with hb | hb
      · obtain ⟨y, hy, e⟩ := hc b hb p hp; exact ⟨y, List.mem_append_left _ hy, e⟩
      · obtain ⟨y, hy, e⟩ := h b hb p hp; exact ⟨y, hm.1 hy, e⟩
    · obtain ⟨y, hy, e⟩ := h b (mem_newIn.1 hb).1 p hp; exact ⟨y, hm.2 hy, e⟩
  · rw [Bool.eq_iff_iff, isIdsUnique_iff, isIdsUnique_iff]
    refine ⟨fun h b hb x hx e => ?_, fun h b hb x hx e => h b (mem_newIn.1 hb).1 x (hm.1 hx) e⟩
    rcases mem_newIn_of (g := g) hb with hb | hb
    · rcases List.mem_append.1 hx with hx | hx
      · exact hs x hx b hb e
      · rcases mem_newIn_of (g := g) hx with hx | hx
        · exact hs x hx b hb e
        · exact (h x hx b (List.mem_append_left _ hb) e.symm).symm
    · exact h b hb x (hm.2 hx) e

/-- **A save stores the facts of the batch the store does not hold, each once,
and only if they are fresh, or nothing.** The store is closed after any
history (`Replicator.run_closed`). -/
theorem Replicator.save_fresh (P : Policy) {r : Replicator} (hc : Closed r.store) (B : List Fact) :
    (r.step P (.save B)).store = r.store ∨
      (r.step P (.save B)).store = r.store ++ r.store.newIn B ∧ Fresh r.store (r.store.newIn B) := by
  by_cases h : r.store.accepts (r.store.newIn B)
  · exact .inr ⟨by simp [step, h], fresh_of_accepts hc h⟩
  · exact .inl (by simp [step, h])

theorem Replicator.step_closed (P : Policy) {r : Replicator} (hr : Closed r.store) (e : Event) :
    Closed (r.step P e).store := by
  cases e with
  | write u k o => show Closed (r.write P u k o).1.store; rw [write_store]; exact hr
  | save B =>
    by_cases h : r.store.accepts (r.store.newIn B)
    · simp only [step, h, ite_true]
      simp only [Graph.accepts, Bool.and_eq_true, isClosed, List.all_eq_true, List.any_eq_true,
        beq_iff_eq] at h
      intro x hx p hp
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, e⟩ := hr x hx p hp; exact ⟨y, List.mem_append_left _ hy, e⟩
      · exact h.1 x hx p hp
    · simpa [step, h] using hr

/-- **The store is closed under predecessors**, after any history. -/
theorem Replicator.run_closed (P : Policy) (evs : List Event) : Closed (Replicator.run P evs).store :=
  foldl_inv (P := fun r : Replicator => Closed r.store) (fun _ e hr => step_closed P hr e) evs _ nofun

/-- Two members of a list with the same image under a map whose images are
distinct are equal. -/
theorem List.eq_of_nodup_map {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | _ :: _, h, _, _, ha, hb, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd he.symm (h.1 _ hb')
    · exact absurd he (h.1 _ ha')
    · exact eq_of_nodup_map h.2 ha' hb' he

/-- **No two facts of the store share an id**, after any history: the store
holds each fact once. This is the hypothesis of the list forms of
`placeGivens_read` and `placeGivens_readsOf` (`Replicator.placeGivens_read`). -/
theorem Replicator.run_nodup (P : Policy) (evs : List Event) : ((Replicator.run P evs).store.map (·.id)).Nodup := by
  refine foldl_inv (P := fun r : Replicator => (r.store.map (·.id)).Nodup) (fun r e hr => ?_) evs Replicator.empty .nil
  cases e with
  | write u k o => show ((r.write P u k o).1.store.map (·.id)).Nodup; rw [write_store]; exact hr
  | save B =>
    by_cases h : r.store.accepts (r.store.newIn B)
    · simp only [step, h, ite_true, List.map_append, List.nodup_append, List.mem_map]
      have hu := (isIdsUnique_iff _ _).1 (Bool.and_eq_true _ _ ▸ h).2
      refine ⟨hr, nodup_map_of_inj (List.nodup_eraseDups' _) fun a ha b hb e =>
        (hu b hb a (List.mem_append_right _ ha) e), ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨b, hb, rfl⟩
      exact idNew_of_accepts h x hx b hb
    · simpa [step, h] using hr

/-- **The store's ids are unique**, after any history: what the store-order
theorems assume (`Replicator.read_perm`, `Proofs/StoreOrder.lean`). -/
theorem Replicator.run_idsUnique (P : Policy) (evs : List Event) : (Replicator.run P evs).store.IdsUnique :=
  fun _ ha _ hb => List.eq_of_nodup_map (Replicator.run_nodup P evs) ha hb

/-- **After any history, a save stores the facts of the batch the store does
not hold, each once, exactly when the batch as sent names only predecessors
stored or in it and gives no id to two different facts; otherwise nothing.** -/
theorem Replicator.run_save (P : Policy) (evs : List Event) (B : List Fact) :
    ((run P evs).step P (.save B)).store = if isClosed (run P evs).store B && isIdsUnique (run P evs).store B
      then (run P evs).store ++ (run P evs).store.newIn B else (run P evs).store := by
  rw [← Graph.accepts_newIn (run_closed P evs) (run_idsUnique P evs)]
  simp only [step]; split <;> rfl

theorem Proof.eq_of_beq {p q : Proof} (h : p.beq q = true) : p = q := by
  obtain ⟨⟨g, ms, pr⟩, gs⟩ := p
  obtain ⟨⟨g', ms', pr'⟩, gs'⟩ := q
  simp only [Proof.beq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1.1, Match.eq_of_beqList h.1.1.2, Projection.eq_of_beq h.1.2, h.2]

/-- **A fresh batch that `mayChange` does not flag leaves `yields` as it
was**: whether a proof yields `k` depends only on which rows naming `k` it
reads, and every such row that the batch adds or removes is a candidate. -/
theorem yields_stable {p : Proof} {g : Graph} {B : List Fact} {k : FactId}
    (hwf : ∀ d ∈ p.spec.descendants, WellFormed d) (hf : Fresh g B) (h : p.mayChange g B k = false) :
    p.yields (g ++ B) k = p.yields g k := by
  simp only [Proof.mayChange, List.any_eq_false, Bool.not_eq_true] at h
  refine any_congr_mem fun d hd => ?_
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  have hc := candidates_complete d (hwf d hd) hf (d.bindGivens p.givens)
  have hk : ∀ r, r.contains (some k) = true → (r ∈ d.read g _ ↔ r ∈ d.read (g ++ B) _) := fun r hr =>
    (hc r).resolve_right fun hm => Bool.eq_false_iff.1 (h d hd r hm) hr
  exact ⟨fun ⟨r, hr, hk'⟩ => ⟨r, (hk r hk').2 hr, hk'⟩, fun ⟨r, hr, hk'⟩ => ⟨r, (hk r hk').1 hr, hk'⟩⟩

/-- A proof's check, behind a test `w` that passes only well-formed proofs
(`Proof.bound`, or `Specification.isKeyRunnable`), stands when `mayChange`
does not flag it. -/
theorem confirms_stable {q : Proof} {g : Graph} {B : List Fact} {k : FactId} {w : Bool}
    (hw : w = true → ∀ d ∈ q.spec.descendants, WellFormed d) (hf : Fresh g B)
    (h : q.mayChange g B k = false) : (w && q.confirms (g ++ B) k) = (w && q.confirms g k) := by
  cases w
  · rfl
  · simp only [Bool.true_and, confirms_eq_yields (hw rfl), yields_stable (hw rfl) hf h]

/-- Under the assignment `a`, the rule names `u` after the save as before, when
no user query in `qs` is flagged for `u` and `qs` holds the rule's user query
under `a`. An anonymous reader flags none, and needs none flagged
(`Rule.names_none`). -/
theorem Rule.names_stable {R : Rule} {g : Graph} {B : List Fact} {u : Option User} {a : Env} {qs : List Proof}
    (hf : Fresh g B) (h : qs.any (fun q => u.any (q.mayChange g B)) = false)
    (hq : ∀ q, R.userProof a = some q → q ∈ qs) :
    R.names (g ++ B) u a = R.names g u a := by
  cases u with
  | none => simp [Rule.names]
  | some u =>
    simp only [Rule.names, Option.any_some] at h ⊢
    congr 1
    cases hq' : R.userProof a with
    | none => rfl
    | some q =>
      exact confirms_stable (fun hb => (q.bound_iff.1 hb).2.1) hf
        (List.any_eq_false.1 h q (hq q hq') |> Bool.eq_false_iff.2)

/-- Whether some way a rule matches the proof names `u` stands, when no user
query is flagged. -/
theorem names_stable {P : Policy} {g : Graph} {B : List Fact} {u : Option User} {p : Proof} (hf : Fresh g B)
    (h : (P.userProofs p).any (fun q => u.any (q.mayChange g B)) = false) :
    P.names (g ++ B) u p = P.names g u p :=
  any_congr_mem fun R hR => any_congr_mem fun x hx => Rule.names_stable hf h fun _ hq =>
    List.mem_flatMap.2 ⟨R, hR, List.mem_filterMap.2 ⟨x, hx, hq⟩⟩

/-- **A decision the save does not invalidate stands.** -/
theorem admits_stable {P : Policy} {g : Graph} {B : List Fact} {e : Entry} (hf : Fresh g B)
    (h : P.invalidates g B e = false) :
    P.admits (g ++ B) e.user e.key e.proof = P.admits g e.user e.key e.proof := by
  simp only [Policy.invalidates, Bool.or_eq_false_iff] at h
  refine any_congr_mem fun R hR => any_congr_mem fun ⟨d, a⟩ hx => ?_
  dsimp only
  rw [Rule.names_stable hf h.2 fun _ hq => List.mem_flatMap.2 ⟨R, hR, List.mem_filterMap.2 ⟨_, hx, hq⟩⟩]
  congr 1
  cases hq : d.keyProof a with
  | none => rfl
  | some q =>
    have hs : q.spec = d.keySpec := by
      simp only [Specification.keyProof, Option.map_eq_some_iff] at hq
      obtain ⟨_, _, rfl⟩ := hq; rfl
    exact confirms_stable (fun hw => hs ▸ (isWellFormedDeep_iff _).1 hw) hf (Bool.eq_false_iff.2 (List.any_eq_false.1 h.1 q
      (List.mem_flatMap.2 ⟨R, hR, List.mem_filterMap.2 ⟨_, hx, hq⟩⟩)))

/-- Every cached decision is the one the store gives now. -/
def Cached.Valid (P : Policy) (c : Cached) : Prop :=
  ∀ e ∈ c.cache, e.admitted = P.admits c.replicator.store e.user e.key e.proof

/-- On a valid cache, a read answers as `Replicator.read` does, keeps the
cache valid, and changes neither store nor objects. -/
theorem Cached.read_valid {P : Policy} {c : Cached} (hv : c.Valid P) (u : Option User) (key : FactId)
    (p : Proof) :
    (c.read P u key p).2 = c.replicator.read P u key p ∧ (c.read P u key p).1.Valid P ∧
      (c.read P u key p).1.replicator = c.replicator := by
  cases hb : p.bound
  · simp [read, Replicator.read, hb, hv]
  rw [Replicator.read_bound hb]
  cases hm : P.matches p
  · simp [Cached.read, hb, hm, hv]
  cases he : c.cache.find? fun e => e.user == u && e.key == key && e.proof.beq p <;>
    simp only [Cached.read, Cached.admits, hb, hm, he, Bool.not_true, Bool.false_eq_true, ite_false]
  case some e =>
    have hm := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨rfl, rfl⟩, hp⟩ := hm
    rw [← Proof.eq_of_beq hp, ← hv e (List.mem_of_find?_eq_some he)]
    exact ⟨rfl, hv, trivial⟩
  case none =>
    refine ⟨rfl, fun e he => ?_, trivial⟩
    rcases List.mem_cons.1 he with rfl | he
    · rfl
    · exact hv e he

/-- Every request keeps the cache valid, and moves the replicator as its event
does. -/
theorem Cached.step_valid {P : Policy} {c : Cached} (hv : c.Valid P) (hc : Closed c.replicator.store) (q : Request) :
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
    by_cases hB : c.replicator.store.accepts (c.replicator.store.newIn B)
    · simp only [hB, ite_true, List.mem_filter, Bool.not_eq_true'] at he
      simpa [Replicator.step, hB, admits_stable (fresh_of_accepts hc hB) he.2] using hv e he.1
    · simp only [hB, Bool.false_eq_true, ite_false] at he
      simpa [Replicator.step, hB] using hv e he

theorem Cached.run_valid (P : Policy) (hs : List Request) :
    (Cached.run P hs).Valid P ∧ (Cached.run P hs).replicator = Replicator.run P (hs.filterMap Request.event?) := by
  unfold Cached.run Replicator.run
  suffices ∀ (c : Cached), c.Valid P → Closed c.replicator.store → (hs.foldl (Cached.step P) c).Valid P ∧
      (hs.foldl (Cached.step P) c).replicator = (hs.filterMap Request.event?).foldl (Replicator.step P) c.replicator from
    this .empty (fun _ h => nomatch h) nofun
  induction hs with
  | nil => exact fun c hv _ => ⟨hv, rfl⟩
  | cons q hs ih =>
    intro c hv hc
    obtain ⟨hv', hr⟩ := step_valid hv hc q
    have hc' : Closed (c.step P q).replicator.store := by
      rw [hr]; split
      · exact Replicator.step_closed P hc _
      · exact hc
    refine (ih _ hv' hc').imp_right fun h => h.trans ?_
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
came from the cache or not, is to a reader the rules return the key to on the
store at that moment, as T4 says (`read_returned`). -/
theorem cached_read_returned {P : Policy} {hs : List Request}
    (h : ((Cached.run P hs).read P u key p).2 = .ok o) : P.Returned (Cached.run P hs).replicator.store u key := by
  rw [(Cached.read_valid (cache_valid P hs) u key p).1] at h
  exact (read_returned h).1

/-! ## Placement on a replica's store (jinaga-spec#165 T14) -/

/-- **On a replica's store, the placed read is the read as written**, the
same rows in the same order and as often, after any history: the store holds
each fact once (`Replicator.run_nodup`). -/
theorem Replicator.placeGivens_read {s : Specification} (hwf : WellFormed s) (P : Policy) (evs : List Event)
    (env : Env) : s.placeGivens.read (Replicator.run P evs).store env = s.read (Replicator.run P evs).store env :=
  JinagaSpec.placeGivens_read hwf (Replicator.run_nodup P evs) env

/-- The same for results with child specifications, when every descendant is
well formed. -/
theorem Replicator.placeGivens_readsOf {s : Specification} (h : ∀ d ∈ s.descendants, WellFormed d) (P : Policy)
    (evs : List Event) (env : Env) :
    s.placeGivens.readsOf (Replicator.run P evs).store env = s.readsOf (Replicator.run P evs).store env :=
  JinagaSpec.placeGivens_readsOf h (Replicator.run_nodup P evs) env

end JinagaSpec
