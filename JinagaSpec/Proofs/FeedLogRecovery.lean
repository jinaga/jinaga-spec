import JinagaSpec.FeedLogRecovery
import JinagaSpec.Proofs.FeedLog

/-!
# Crash recovery for the feed log is exact

Theorems about `State.step` (`FeedLogRecovery.lean`), over every interleaving
of saves, results coming back in any order, log work, failed calls, crashes at
any point, recoveries and re-initializations.
-/
namespace JinagaSpec.FeedLog.Recovery

open JinagaSpec.FeedLog (Db Reader setAt)

/-! ## Numbers, horizons and selections -/

theorem top_le_iff {xs : List Nat} {n : Nat} : top xs ≤ n ↔ ∀ x ∈ xs, x ≤ n := by
  induction xs with
  | nil => simp [top]
  | cons y ys ih =>
    show max y (top ys) ≤ n ↔ _
    rw [Nat.max_le, ih]; simp

theorem le_top {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ top xs :=
  top_le_iff.mp (Nat.le_refl _) x h

theorem top_mem {xs : List Nat} (h : xs ≠ []) : top xs ∈ xs := by
  induction xs with
  | nil => exact absurd rfl h
  | cons y ys ih =>
    show max y (top ys) ∈ y :: ys
    by_cases hy : ys = []
    · subst hy; simp [top]
    · rcases Nat.le_total y (top ys) with hl | hl
      · rw [Nat.max_eq_right hl]; exact List.mem_cons_of_mem _ (ih hy)
      · rw [Nat.max_eq_left hl]; exact List.mem_cons_self ..

theorem within_iff {G : List Nat} {h : Nat} {xs : List Nat} :
    within G h xs = true ↔ ∀ x ∈ xs, x ∈ G ∧ x ≤ h := by
  simp [within]

theorem excluded_iff {G : List Nat} {h : Nat} {t : Tuple} :
    t.excluded G h = true ↔ ∃ w ∈ t.witnesses, within G h w = true := by
  simp [Tuple.excluded]

theorem within_mono {G G' : List Nat} {h h' : Nat} {xs : List Nat} (hG : ∀ x ∈ G, x ∈ G') (hh : h ≤ h')
    (hw : within G h xs = true) : within G' h' xs = true :=
  within_iff.mpr fun x hx => let ⟨a, b⟩ := within_iff.mp hw x hx; ⟨hG x a, Nat.le_trans b hh⟩

theorem excluded_mono {G G' : List Nat} {h h' : Nat} {t : Tuple} (hG : ∀ x ∈ G, x ∈ G') (hh : h ≤ h')
    (he : t.excluded G h = true) : t.excluded G' h' = true :=
  let ⟨w, hw, hi⟩ := excluded_iff.mp he; excluded_iff.mpr ⟨w, hw, within_mono hG hh hi⟩

/-- Below a fact not yet committed, committing it changes nothing. -/
theorem within_save {G : List Nat} {h i : Nat} (hi : h < i) (xs : List Nat) :
    within (G ++ [i]) h xs = within G h xs := by
  simp only [within, List.contains_append, List.contains_cons, List.contains_nil, Bool.or_false]
  congr; funext x
  by_cases hx : x ≤ h
  · have : (x == i) = false := by simp; omega
    simp [this]
  · simp [hx]

/-- Facts at or below a horizon of `G` are those of `G`, at the largest. -/
theorem within_top {G : List Nat} {xs : List Nat} : within G (top G) xs = true ↔ ∀ x ∈ xs, x ∈ G :=
  within_iff.trans ⟨fun h x hx => (h x hx).1, fun h x hx => ⟨h x hx, le_top (h x hx)⟩⟩

theorem within_lower {G : List Nat} {h h' : Nat} {xs : List Nat} (hw : within G h xs = true) (hl : top xs ≤ h') :
    within G h' xs = true :=
  within_iff.mpr fun x hx => ⟨(within_iff.mp hw x hx).1, Nat.le_trans (le_top hx) hl⟩

theorem mem_select {f : Feed} {p : Tuple → Bool} {i : Nat} :
    i ∈ f.select p ↔ ∃ t, f[i]? = some t ∧ p t = true := by
  simp only [Feed.select, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hl, hp⟩
    rw [List.getElem?_eq_getElem hl] at hp ⊢
    exact ⟨_, rfl, by simpa using hp⟩
  · rintro ⟨t, ht, hp⟩
    exact ⟨(List.getElem?_eq_some_iff.mp ht).1, by simp [ht, hp]⟩

theorem removes_save {f : Feed} {G : List Nat} {g r i : Nat} (hr : r < i) :
    f.removes (G ++ [i]) g r = f.removes G g r := by
  simp only [Feed.removes, within_save hr]

/-! ## The log -/

theorem mem_push_tup {d : Db} {t u : Nat} :
    t ∈ (d.push u).rows.map (·.tup) ↔ t ∈ d.rows.map (·.tup) ∨ t = u := by
  unfold Db.push; split
  · rename_i h
    simp only [List.any_eq_true, beq_iff_eq] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨.inl, fun h => h.elim id fun e => e ▸ List.mem_map_of_mem hy⟩
  · simp [or_comm]

theorem mem_append_tup {d : Db} {ts : List Nat} {t : Nat} :
    t ∈ (d.append ts).rows.map (·.tup) ↔ t ∈ d.rows.map (·.tup) ∨ t ∈ ts := by
  induction ts generalizing d with
  | nil => simp [Db.append]
  | cons u us ih =>
    show t ∈ ((d.push u).append us).rows.map (·.tup) ↔ _
    rw [ih, mem_push_tup]; simp only [List.mem_cons, or_assoc]

theorem append_removed (d : Db) (ts : List Nat) : (d.append ts).removed = d.removed :=
  FeedLog.append_induct (fun d' => d'.removed = d.removed)
    (fun d' t h => by unfold Db.push; split <;> exact h) rfl ts

theorem removeAll_rows (d : Db) (ts : List Nat) : (d.removeAll ts).rows = d.rows ∧ (d.removeAll ts).mark = d.mark := by
  induction ts generalizing d with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih => exact ih _

theorem mem_removeAll {d : Db} {ts : List Nat} {t : Nat} :
    t ∈ (d.removeAll ts).removed ↔ t ∈ d.removed ∨ t ∈ ts := by
  induction ts generalizing d with
  | nil => simp [Db.removeAll]
  | cons u us ih =>
    show t ∈ (Db.removeAll { d with removed := u :: d.removed } us).removed ↔ _
    rw [ih]; simp only [List.mem_cons, or_assoc, or_left_comm]

/-! ## Memory -/

theorem phaseOf_mem {p : Proc} {i : Nat} {ph : Phase} (h : p.phaseOf i = some ph) : (i, ph) ∈ p.work := by
  simp only [Proc.phaseOf, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have := List.find?_some he
  simp only [beq_iff_eq] at this
  exact this ▸ List.mem_of_find?_eq_some he

theorem mem_setPhase {p : Proc} {i : Nat} {ph : Phase} {e : Nat × Phase} (h : e ∈ (p.setPhase i ph).work) :
    (e = (i, ph) ∧ ∃ ph', (i, ph') ∈ p.work) ∨ e ∈ p.work := by
  simp only [Proc.setPhase, List.mem_map] at h
  obtain ⟨e', he', rfl⟩ := h
  split
  · rename_i hi; exact .inl ⟨rfl, e'.2, hi ▸ he'⟩
  · exact .inr he'

theorem setPhase_keys (p : Proc) (i : Nat) (ph : Phase) :
    (p.setPhase i ph).work.map (·.1) = p.work.map (·.1) := by
  simp only [Proc.setPhase, List.map_map]
  congr 1; funext e; simp only [Function.comp]; split <;> simp_all

theorem setPhase_outstanding (p : Proc) (i : Nat) (ph : Phase) :
    (p.setPhase i ph).outstanding = p.outstanding := rfl

theorem keys_filter {work : List (Nat × Phase)} {i j : Nat} (hj : j ∈ work.map (·.1)) (hne : j ≠ i) :
    j ∈ (work.filter (·.1 != i)).map (·.1) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
  exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simpa using hne⟩, rfl⟩

theorem not_saved {saved : List (Nat × Nat)} {k : Nat} (hn : saved.any (·.1 == k) = false) (j : Nat) :
    (k, j) ∉ saved := fun hj => by simp [List.any_eq_false] at hn; exact hn _ _ hj rfl

theorem le_foldr_min {xs : List Nat} {b k : Nat} : b ≤ xs.foldr min k ↔ b ≤ k ∧ ∀ y ∈ xs, b ≤ y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr, Nat.le_min, ih, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩

/-- What lies at or below `bound`: at or below `known`, every floor and every
pending fact less one. -/
theorem le_bound {p : Proc} {b : Nat} :
    b ≤ p.bound ↔ b ≤ p.known ∧ (∀ k φ, (k, φ) ∈ p.outstanding → b ≤ φ) ∧
      ∀ i ph, (i, ph) ∈ p.work → b ≤ i - 1 := by
  simp only [Proc.bound, le_foldr_min, List.mem_append, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k φ h => h2 φ (.inl ⟨k, φ, h, rfl⟩), fun i ph h => h2 _ (.inr ⟨i, ph, h, rfl⟩)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun y hy => ?_⟩
    rcases hy with ⟨k, φ, h, rfl⟩ | ⟨i, ph, h, rfl⟩
    · exact h2 k φ h
    · exact h3 i ph h

theorem bound_le (p : Proc) :
    p.bound ≤ p.known ∧ (∀ k φ, (k, φ) ∈ p.outstanding → p.bound ≤ φ) ∧
      ∀ i ph, (i, ph) ∈ p.work → p.bound ≤ i - 1 :=
  le_bound.mp (Nat.le_refl _)

/-! ## The invariant -/

theorem any_key {β : Type} {l : List (Nat × β)} {k : Nat} : l.any (·.1 == k) = true ↔ ∃ v, (k, v) ∈ l := by
  simp only [List.any_eq_true, beq_iff_eq, Prod.exists]
  exact ⟨fun ⟨a, v, h, e⟩ => e ▸ ⟨v, h⟩, fun ⟨v, h⟩ => ⟨k, v, h, rfl⟩⟩

theorem mem_filter_key {β : Type} {l : List (Nat × β)} {k j : Nat} {v : β} :
    (j, v) ∈ l.filter (·.1 != k) ↔ (j, v) ∈ l ∧ j ≠ k := by
  simp [List.mem_filter]

theorem find_key {β : Type} {l : List (Nat × β)} {k k₀ : Nat} {v : β} (h : l.find? (·.1 == k) = some (k₀, v)) :
    (k, v) ∈ l := by
  have := List.find?_some h; simp only [beq_iff_eq] at this
  exact this ▸ List.mem_of_find?_eq_some h

/-- What a pending fact's phase promises: its horizon covers the fact and is
committed; a phase of the current generation read at or after the backfill,
and its removal, once made, is in the log; a phase of an older one is of a
fact the backfill covers. -/
def PhaseOK (f : Feed) (s : State) (i : Nat) : Phase → Prop
  | .fresh => True
  | .noted g => g ≤ s.gen ∧ (g ≠ s.gen → i ∈ s.done.map (·.1))
  | .queried h g => i ≤ h ∧ h ≤ top s.facts ∧ g ≤ s.gen ∧ (g = s.gen → s.start ≤ h) ∧
      (g ≠ s.gen → i ∈ s.done.map (·.1))
  | .removed h g => i ≤ h ∧ h ≤ top s.facts ∧ g ≤ s.gen ∧
      (g = s.gen → s.start ≤ h ∧ ∀ t ∈ f.removes s.facts i h, t ∈ s.db.removed) ∧
      (g ≠ s.gen → i ∈ s.done.map (·.1))

/-- What a fact's committed log work promises: its removal read a committed
horizon at or above it, and, unless the backfill covers it, what it removed
is in the log. -/
def DoneOK (f : Feed) (s : State) (g r : Nat) : Prop :=
  g ∈ s.facts ∧ g ≤ r ∧ r ≤ top s.facts ∧ (s.start < r → ∀ t ∈ f.removes s.facts g r, t ∈ s.db.removed)

structure RInv (f : Feed) (s : State) : Prop where
  ids : ∀ i ∈ s.facts, 0 < i
  start_le : s.start ≤ top s.facts
  high_le : s.high ≤ top s.facts
  /-- A tuple holding a position was in the results at a horizon of this
  generation. -/
  pos : ∀ t ∈ s.db.rows.map (·.tup), ∃ a x, s.start ≤ a ∧ a ≤ top s.facts ∧ f[t]? = some x ∧ x.holds s.facts a = true
  /-- A removed tuple is excluded. -/
  rem : ∀ t ∈ s.db.removed, ∃ x, f[t]? = some x ∧ x.excluded s.facts (top s.facts) = true
  /-- A tuple whose last fact's work is done holds a position, or is excluded. -/
  cover : ∀ t x, f[t]? = some x → (top x.facts ≤ s.start ∨ top x.facts ∈ s.done.map (·.1)) →
    within s.facts (top s.facts) x.facts = true →
      t ∈ s.db.rows.map (·.tup) ∨ x.excluded s.facts (top s.facts) = true
  done : ∀ g r, (g, r) ∈ s.done → DoneOK f s g r
  work : ∀ i ph, (i, ph) ∈ s.proc.work → i ∈ s.facts ∧ PhaseOK f s i ph
  /-- `m`'s meaning. -/
  high : ∀ i ∈ s.facts, i ≤ s.high → i ∈ s.done.map (·.1)
  /-- The live process knows of every committed fact whose work is not done. -/
  pending : s.up = true → ∀ i ∈ s.facts,
    i ∈ s.done.map (·.1) ∨ i ∈ s.proc.work.map (·.1) ∨ ∃ k φ, (k, φ) ∈ s.proc.outstanding ∧ (k, i) ∈ s.saved
  known : s.proc.known ≤ top s.facts
  /-- The live process knows every committed fact, or awaits its save. -/
  knows : s.up = true → ∀ i ∈ s.facts, i ≤ s.proc.known ∨ ∃ k φ, (k, φ) ∈ s.proc.outstanding ∧ (k, i) ∈ s.saved
  floor : ∀ k φ, (k, φ) ∈ s.proc.outstanding → φ ≤ s.proc.known
  saved : ∀ k i, (k, i) ∈ s.saved → i ∈ s.facts ∧ ∀ φ, (k, φ) ∈ s.proc.outstanding → φ < i
  saved_key : ∀ k i j, (k, i) ∈ s.saved → (k, j) ∈ s.saved → i = j
  /-- A committed save whose result is in flight is awaited. -/
  saved_out : ∀ k i, (k, i) ∈ s.saved → ∃ φ, (k, φ) ∈ s.proc.outstanding
  idle : s.up = false → s.proc.outstanding = []
  epoch_pos : 0 < s.epoch
  proc_epoch : s.up = true → s.proc.epoch = s.epoch
  flight_le : ∀ k e, (k, e) ∈ s.flight → e ≤ s.epoch
  /-- An insert the fence admits is one the live process awaits; none is,
  once a starting process has fenced. -/
  admit : ∀ k, (k, s.epoch) ∈ s.flight →
    (s.up = true → ∃ φ, (k, φ) ∈ s.proc.outstanding) ∧ (s.up = false → s.proc.epoch ≠ s.epoch)
  flight_saved : ∀ k e i, (k, e) ∈ s.flight → (k, i) ∉ s.saved

/-- `s'` keeps what the phases and the done facts of `s` read. -/
structure Ext (f : Feed) (s s' : State) : Prop where
  gen : s'.gen = s.gen
  start : s'.start = s.start
  facts : ∀ i ∈ s.facts, i ∈ s'.facts
  top_le : top s.facts ≤ top s'.facts
  removes : ∀ i h, h ≤ top s.facts → f.removes s'.facts i h = f.removes s.facts i h
  removed : ∀ t ∈ s.db.removed, t ∈ s'.db.removed
  done : ∀ i ∈ s.done.map (·.1), i ∈ s'.done.map (·.1)

theorem PhaseOK.ext {f : Feed} {s s' : State} (he : Ext f s s') {i : Nat} :
    ∀ {ph}, PhaseOK f s i ph → PhaseOK f s' i ph
  | .fresh, _ => trivial
  | .noted g, ⟨c, e⟩ => ⟨he.gen ▸ c, fun hg => he.done _ (e (he.gen ▸ hg))⟩
  | .queried h g, ⟨a, b, c, d, e⟩ =>
    ⟨a, Nat.le_trans b he.top_le, he.gen ▸ c, fun hg => he.start ▸ d (he.gen ▸ hg), fun hg => he.done _ (e (he.gen ▸ hg))⟩
  | .removed h g, ⟨a, b, c, d, e⟩ => by
    refine ⟨a, Nat.le_trans b he.top_le, he.gen ▸ c, fun hg => ?_, fun hg => he.done _ (e (he.gen ▸ hg))⟩
    obtain ⟨d1, d2⟩ := d (he.gen ▸ hg)
    exact ⟨he.start ▸ d1, fun t ht => he.removed t (d2 t (he.removes i h b ▸ ht))⟩

theorem DoneOK.ext {f : Feed} {s s' : State} (he : Ext f s s') {g r : Nat} (h : DoneOK f s g r) : DoneOK f s' g r :=
  ⟨he.facts _ h.1, h.2.1, Nat.le_trans h.2.2.1 he.top_le, fun hs t ht =>
    he.removed t (h.2.2.2 (he.start ▸ hs) t (he.removes g r h.2.2.1 ▸ ht))⟩

theorem init_inv (f : Feed) : RInv f (init f) where
  ids := nofun
  start_le := Nat.zero_le _
  high_le := Nat.zero_le _
  pos t ht := by
    obtain ⟨x, hx, hh⟩ := mem_select.mp ((mem_append_tup.mp ht).resolve_left nofun)
    exact ⟨0, x, Nat.le_refl _, Nat.le_refl _, hx, hh⟩
  rem t ht := by
    have : (init f).db.removed = [] := append_removed _ _
    simp [this] at ht
  cover t x hx _ hw := by
    change within [] (top []) x.facts = true at hw
    change t ∈ (backfill f []).rows.map (·.tup) ∨ x.excluded [] (top []) = true
    cases hex : x.excluded [] (top []) with
    | true => exact .inr rfl
    | false =>
      exact .inl (mem_append_tup.mpr (.inr (mem_select.mpr ⟨x, hx, by simp [Tuple.holds, hw, hex]⟩)))
  done := nofun
  work := nofun
  high := nofun
  pending _ := nofun
  known := Nat.le_refl _
  knows _ := nofun
  floor := nofun
  saved := nofun
  saved_key := nofun
  saved_out := nofun
  idle := nofun
  epoch_pos := Nat.one_pos
  proc_epoch _ := rfl
  flight_le := nofun
  admit := nofun
  flight_saved := nofun

/-! ## Every step keeps the invariant -/

theorem top_snoc {G : List Nat} {i : Nat} (h : top G < i) : top (G ++ [i]) = i :=
  Nat.le_antisymm (top_le_iff.mpr fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (le_top hx) h)
    · exact Nat.le_of_eq (List.mem_singleton.mp hx)) (le_top (List.mem_append_right _ (List.mem_singleton_self i)))

theorem holds_save {G : List Nat} {a i : Nat} (hi : a < i) (x : Tuple) : x.holds (G ++ [i]) a = x.holds G a := by
  have : within (G ++ [i]) a = within G a := funext (within_save hi)
  simp only [Tuple.holds, Tuple.excluded, this]

/-- A save commits fact `i`: awaited by the live process, or of a process
that is down, the fence not yet passed. -/
theorem inv_save {f : Feed} {s : State} (h : RInv f s) {k i : Nat} (hk : (k, s.epoch) ∈ s.flight)
    (hi : top s.facts < i) :
    RInv f { s with facts := s.facts ++ [i], flight := s.flight.filter (·.1 != k),
                    saved := if s.proc.outstanding.any (·.1 == k) then s.saved ++ [(k, i)] else s.saved } := by
  have htop := top_snoc hi
  have hle : top s.facts ≤ top (s.facts ++ [i]) := by rw [htop]; exact Nat.le_of_lt hi
  have hsub : ∀ j ∈ s.facts, j ∈ s.facts ++ [i] := fun j hj => List.mem_append_left _ hj
  generalize hsv : (if s.proc.outstanding.any (·.1 == k) then s.saved ++ [(k, i)] else s.saved) = sv
  have hmem : ∀ k' j, (k', j) ∈ sv ↔ (k', j) ∈ s.saved ∨ (k' = k ∧ j = i ∧ ∃ φ, (k, φ) ∈ s.proc.outstanding) := by
    intro k' j; rw [← hsv]; split
    · rename_i ho; simp [any_key.mp ho]
    · rename_i ho; simp only [Bool.not_eq_true] at ho
      simp only [iff_self_or]; rintro ⟨-, -, φ, hφ⟩; simp [any_key.mpr ⟨φ, hφ⟩] at ho
  have hnk : ∀ j, (k, j) ∉ s.saved := fun j => h.flight_saved k _ j hk
  have hup : s.up = true → (k, i) ∈ sv := fun hu => (hmem k i).mpr (.inr ⟨rfl, rfl, (h.admit k hk).1 hu⟩)
  have he : Ext f s { s with facts := s.facts ++ [i], flight := s.flight.filter (·.1 != k), saved := sv } :=
    ⟨rfl, rfl, hsub, hle, fun _ _ hh => removes_save (Nat.lt_of_le_of_lt hh hi), fun _ h => h, fun _ h => h⟩
  refine { h with
    ids := fun j hj => ?_, start_le := Nat.le_trans h.start_le hle, high_le := Nat.le_trans h.high_le hle,
    pos := fun t ht => ?_, rem := fun t ht => ?_, cover := fun t x hx hd hw => ?_,
    done := fun g r hd => (h.done g r hd).ext he,
    work := fun j ph hj => ⟨hsub _ (h.work j ph hj).1, (h.work j ph hj).2.ext he⟩,
    high := fun j hj hl => ?_, pending := fun hu j hj => ?_, known := Nat.le_trans h.known hle,
    knows := fun hu j hj => ?_, saved := fun k' j hj => ?_, saved_key := fun k' a b ha hb => ?_,
    saved_out := fun k' j hj => ?_,
    flight_le := fun k' e he' => h.flight_le k' e (List.mem_filter.mp he').1,
    admit := fun k' he' => h.admit k' (List.mem_filter.mp he').1,
    flight_saved := fun k' e j he' hj => ?_ }
  · rcases List.mem_append.mp hj with hj | hj
    · exact h.ids j hj
    · cases List.mem_singleton.mp hj; omega
  · obtain ⟨a, x, h1, h2, h3, h4⟩ := h.pos t ht
    exact ⟨a, x, h1, Nat.le_trans h2 hle, h3, (holds_save (by omega) x).trans h4⟩
  · obtain ⟨x, hx, hex⟩ := h.rem t ht
    exact ⟨x, hx, excluded_mono hsub hle hex⟩
  · have hxt : top x.facts ≤ top s.facts := by
      rcases hd with hd | hd
      · exact Nat.le_trans hd h.start_le
      · obtain ⟨e, hg, he'⟩ := List.mem_map.mp hd
        rw [← he']; exact le_top (h.done e.1 e.2 hg).1
    have hw' : within s.facts (top s.facts) x.facts = true := by
      rw [← within_save hi]; exact within_lower hw hxt
    exact (h.cover t x hx hd hw').imp id (excluded_mono hsub hle)
  · rcases List.mem_append.mp hj with hj | hj
    · exact h.high j hj hl
    · cases List.mem_singleton.mp hj; have := Nat.le_trans hl h.high_le; omega
  · rcases List.mem_append.mp hj with hj | hj
    · exact (h.pending hu j hj).imp id (Or.imp id fun ⟨k', φ', ha, hb⟩ => ⟨k', φ', ha, (hmem _ _).mpr (.inl hb)⟩)
    · cases List.mem_singleton.mp hj
      obtain ⟨φ, hφ⟩ := (h.admit k hk).1 hu
      exact .inr (.inr ⟨k, φ, hφ, hup hu⟩)
  · rcases List.mem_append.mp hj with hj | hj
    · exact (h.knows hu j hj).imp id fun ⟨k', φ', ha, hb⟩ => ⟨k', φ', ha, (hmem _ _).mpr (.inl hb)⟩
    · cases List.mem_singleton.mp hj
      obtain ⟨φ, hφ⟩ := (h.admit k hk).1 hu
      exact .inr ⟨k, φ, hφ, hup hu⟩
  · rcases (hmem k' j).mp hj with hj | ⟨rfl, rfl, -⟩
    · exact ⟨hsub _ (h.saved k' j hj).1, (h.saved k' j hj).2⟩
    · exact ⟨List.mem_append_right _ (List.mem_singleton_self _), fun φ' h' => by
        have := h.floor _ _ h'; have := h.known; omega⟩
  · rcases (hmem k' a).mp ha with ha' | ⟨e, ea, -⟩ <;> rcases (hmem k' b).mp hb with hb' | ⟨e', eb, -⟩
    · exact h.saved_key k' a b ha' hb'
    · exact absurd ha' (e' ▸ hnk a)
    · exact absurd hb' (e ▸ hnk b)
    · exact ea.trans eb.symm
  · rcases (hmem k' j).mp hj with hj | ⟨rfl, -, hφ⟩
    · exact h.saved_out k' j hj
    · exact hφ
  · obtain ⟨he', hne⟩ := mem_filter_key.mp he'
    rcases (hmem k' j).mp hj with hj | ⟨e', -⟩
    · exact h.flight_saved k' e j he' hj
    · exact hne e'

theorem inv_issue {f : Feed} {s : State} (h : RInv f s) {k : Nat} (hu : s.up = true)
    (hn : s.saved.any (·.1 == k) = false) :
    RInv f { s with proc := { s.proc with outstanding := s.proc.outstanding ++ [(k, s.proc.known)] },
                    flight := s.flight ++ [(k, s.proc.epoch)] } := by
  have hnk : ∀ j, (k, j) ∉ s.saved := fun j hj => by simp [any_key.mpr ⟨j, hj⟩] at hn
  have hout : ∀ k' φ, (k', φ) ∈ s.proc.outstanding → (k', φ) ∈ s.proc.outstanding ++ [(k, s.proc.known)] :=
    fun _ _ => List.mem_append_left _
  refine { h with
    pending := fun hu j hj => (h.pending hu j hj).imp id (Or.imp id fun ⟨k', φ, ha, hb⟩ => ⟨k', φ, hout _ _ ha, hb⟩),
    knows := fun hu j hj => (h.knows hu j hj).imp id fun ⟨k', φ, ha, hb⟩ => ⟨k', φ, hout _ _ ha, hb⟩,
    floor := fun k' φ hk => ?_, saved := fun k' j hj => ?_,
    saved_out := fun k' j hj => let ⟨φ, hφ⟩ := h.saved_out k' j hj; ⟨φ, hout _ _ hφ⟩,
    idle := fun hd => absurd (hu.symm.trans hd) Bool.noConfusion,
    flight_le := fun k' e he => ?_, admit := fun k' he => ⟨fun _ => ?_, fun hd => absurd (hu.symm.trans hd) Bool.noConfusion⟩,
    flight_saved := fun k' e j he => ?_ }
  · rcases List.mem_append.mp hk with hk | hk
    · exact h.floor k' φ hk
    · cases List.mem_singleton.mp hk; exact Nat.le_refl _
  · refine ⟨(h.saved k' j hj).1, fun φ hk => ?_⟩
    rcases List.mem_append.mp hk with hk | hk
    · exact (h.saved k' j hj).2 φ hk
    · cases List.mem_singleton.mp hk; exact absurd hj (hnk j)
  · rcases List.mem_append.mp he with he | he
    · exact h.flight_le k' e he
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp he); exact Nat.le_of_eq (h.proc_epoch hu)
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨φ, hφ⟩ := (h.admit k' he).1 hu; exact ⟨φ, hout _ _ hφ⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (List.mem_singleton.mp he)
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩
  · rcases List.mem_append.mp he with he | he
    · exact h.flight_saved k' e j he
    · cases List.mem_singleton.mp he; exact hnk j

/-- Fewer inserts in flight keep the invariant. -/
theorem RInv.flight_sub {f : Feed} {s : State} (h : RInv f s) {fl : List (Nat × Nat)} (hf : ∀ x ∈ fl, x ∈ s.flight) :
    RInv f { s with flight := fl } :=
  { h with
    flight_le := fun k e he => h.flight_le k e (hf _ he), admit := fun k he => h.admit k (hf _ he),
    flight_saved := fun k e i he => h.flight_saved k e i (hf _ he) }

/-- Learning a save's outcome keeps the invariant, once the save can no
longer commit. -/
theorem inv_learn {f : Feed} {s : State} (h : RInv f s) {k : Nat} (hk : ∀ e, (k, e) ∉ s.flight) :
    RInv f (s.learn k) := by
  have hout : ∀ k' φ, k' ≠ k → (k', φ) ∈ s.proc.outstanding → (k', φ) ∈ s.proc.outstanding.filter (·.1 != k) :=
    fun _ _ hne hφ => mem_filter_key.mpr ⟨hφ, hne⟩
  have hadmit : ∀ k', (k', s.epoch) ∈ s.flight → s.up = true → ∃ φ, (k', φ) ∈ s.proc.outstanding.filter (·.1 != k) :=
    fun k' he hu => let ⟨φ, hφ⟩ := (h.admit k' he).1 hu; ⟨φ, hout _ _ (fun e => hk _ (e ▸ he)) hφ⟩
  have hidle : s.up = false → s.proc.outstanding.filter (·.1 != k) = [] := fun hd => by simp [h.idle hd]
  simp only [State.learn]
  split
  · rename_i k₀ i hf
    have hki := find_key hf
    refine { h with
      work := fun j ph hj => ?_, pending := fun hu j hj => ?_, known := Nat.max_le.mpr ⟨h.known, le_top (h.saved k i hki).1⟩,
      floor := fun k' φ hk' => Nat.le_trans (h.floor k' φ (List.mem_filter.mp hk').1) (Nat.le_max_left _ _),
      saved := fun k' j hj => ⟨(h.saved k' j (List.mem_filter.mp hj).1).1,
        fun φ hφ => (h.saved k' j (List.mem_filter.mp hj).1).2 φ (List.mem_filter.mp hφ).1⟩,
      saved_key := fun k' a b ha hb => h.saved_key k' a b (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1,
      saved_out := fun k' j hj => ?_, idle := hidle, admit := fun k' he => ⟨hadmit k' he, (h.admit k' he).2⟩,
      flight_saved := fun k' e j he hj => h.flight_saved k' e j he (List.mem_filter.mp hj).1,
      knows := fun hu j hj => ?_ }
    · rcases List.mem_append.mp hj with hj | hj
      · exact h.work j ph hj
      · cases List.mem_singleton.mp hj; exact ⟨(h.saved k i hki).1, trivial⟩
    · rcases h.pending hu j hj with a | a | ⟨k', φ, ha, hb⟩
      · exact .inl a
      · exact .inr (.inl (by simp only [List.map_append, List.mem_append]; exact .inl a))
      · by_cases hkk : k' = k
        · subst hkk
          cases h.saved_key k' i j hki hb
          exact .inr (.inl (by simp))
        · exact .inr (.inr ⟨k', φ, hout _ _ hkk ha, mem_filter_key.mpr ⟨hb, hkk⟩⟩)
    · rcases h.knows hu j hj with a | ⟨k', φ, ha, hb⟩
      · exact .inl (Nat.le_trans a (Nat.le_max_left _ _))
      · by_cases hkk : k' = k
        · subst hkk; cases h.saved_key k' i j hki hb; exact .inl (Nat.le_max_right _ _)
        · exact .inr ⟨k', φ, hout _ _ hkk ha, mem_filter_key.mpr ⟨hb, hkk⟩⟩
    · obtain ⟨hj, hne⟩ := mem_filter_key.mp hj
      obtain ⟨φ, hφ⟩ := h.saved_out k' j hj
      exact ⟨φ, hout _ _ hne hφ⟩
  · rename_i hf
    have hnk : ∀ k' j, (k', j) ∈ s.saved → k' ≠ k := fun k' j hj e => by
      subst e; simp only [List.find?_eq_none, beq_iff_eq] at hf; exact hf _ hj rfl
    refine { h with
      pending := fun hu j hj => (h.pending hu j hj).imp id (Or.imp id fun ⟨k', φ, ha, hb⟩ =>
        ⟨k', φ, hout _ _ (hnk _ _ hb) ha, hb⟩),
      floor := fun k' φ hk' => h.floor k' φ (List.mem_filter.mp hk').1,
      saved := fun k' j hj => ⟨(h.saved k' j hj).1, fun φ hφ => (h.saved k' j hj).2 φ (List.mem_filter.mp hφ).1⟩,
      saved_out := fun k' j hj => let ⟨φ, hφ⟩ := h.saved_out k' j hj; ⟨φ, hout _ _ (hnk _ _ hj) hφ⟩,
      idle := hidle, admit := fun k' he => ⟨hadmit k' he, (h.admit k' he).2⟩,
      knows := fun hu j hj => (h.knows hu j hj).imp id fun ⟨k', φ, ha, hb⟩ => ⟨k', φ, hout _ _ (hnk _ _ hb) ha, hb⟩ }

theorem inv_ret {f : Feed} {s : State} (h : RInv f s) (k : Nat) : RInv f (s.step f (.ret k)) := by
  simp only [State.step]
  split
  · rename_i hs
    obtain ⟨i, hi⟩ := any_key.mp hs
    exact inv_learn h fun e he => h.flight_saved k e i he hi
  · exact h

theorem inv_lost {f : Feed} {s : State} (h : RInv f s) (k : Nat) : RInv f (s.step f (.lost k)) := by
  simp only [State.step]
  split
  · exact inv_learn (h.flight_sub fun _ hx => (List.mem_filter.mp hx).1) fun e he => (mem_filter_key.mp he).2 rfl
  · exact h

theorem inv_generation {f : Feed} {s : State} (h : RInv f s) (i : Nat) : RInv f (s.step f (.generation i)) := by
  simp only [State.step]
  split
  · refine { h with work := fun j ph hj => ?_, pending := fun hu j hj => ?_ }
    · rcases mem_setPhase hj with ⟨he, ph', hi⟩ | hj
      · cases he; exact ⟨(h.work i ph' hi).1, Nat.le_refl _, fun hg => absurd rfl hg⟩
      · exact h.work j ph hj
    · simpa only [setPhase_keys, setPhase_outstanding] using h.pending hu j hj
  · exact h

theorem inv_query {f : Feed} {s : State} (h : RInv f s) (i : Nat) : RInv f (s.step f (.query i)) := by
  simp only [State.step]
  split
  · rename_i g hp
    obtain ⟨hi, c, e⟩ := h.work i _ (phaseOf_mem hp)
    refine { h with work := fun j ph hj => ?_, pending := fun hu j hj => ?_ }
    · rcases mem_setPhase hj with ⟨he, -⟩ | hj
      · cases he; exact ⟨hi, le_top hi, Nat.le_refl _, c, fun _ => h.start_le, e⟩
      · exact h.work j ph hj
    · simpa only [setPhase_keys, setPhase_outstanding] using h.pending hu j hj
  · exact h

theorem inv_fail {f : Feed} {s : State} (h : RInv f s) (i : Nat) : RInv f (s.step f (.fail i)) := by
  simp only [State.step]
  refine { h with work := fun j ph hj => ?_, pending := fun hu j hj => ?_ }
  · rcases mem_setPhase hj with ⟨he, ph', hi⟩ | hj
    · cases he; exact ⟨(h.work i ph' hi).1, trivial⟩
    · exact h.work j ph hj
  · simpa only [setPhase_keys, setPhase_outstanding] using h.pending hu j hj

theorem inv_remove {f : Feed} {s : State} (h : RInv f s) (i : Nat) : RInv f (s.step f (.remove i)) := by
  simp only [State.step]
  split
  · rename_i hh g hp
    obtain ⟨hi, a, b, c, d, e⟩ := h.work i _ (phaseOf_mem hp)
    -- The removal, if the generation still holds, marks what it removes.
    obtain ⟨db, hdb⟩ : ∃ db, db = if g = s.gen then s.db.removeAll (f.removes s.facts i hh) else s.db := ⟨_, rfl⟩
    rw [← hdb]
    have hrows : db.rows = s.db.rows := by
      rw [hdb]; split
      · exact (removeAll_rows _ _).1
      · rfl
    have hrem : ∀ t, t ∈ db.removed ↔ t ∈ s.db.removed ∨ (g = s.gen ∧ t ∈ f.removes s.facts i hh) := by
      intro t; rw [hdb]; split
      · rename_i hg; simp [mem_removeAll, hg]
      · rename_i hg; simp [hg]
    have he : Ext f s { s with proc := s.proc.setPhase i (.removed hh g), db := db } :=
      ⟨rfl, rfl, fun _ h => h, Nat.le_refl _, fun _ _ _ => rfl, fun t ht => (hrem t).mpr (.inl ht), fun _ h => h⟩
    refine { h with
      pos := fun t ht => h.pos t (by simpa [hrows] using ht),
      rem := fun t ht => ?_,
      cover := fun t x hx hd hw => by simpa [hrows] using h.cover t x hx hd hw,
      done := fun g' r hd => (h.done g' r hd).ext he,
      work := fun j ph hj => ?_,
      pending := fun hu j hj => ?_ }
    · rcases (hrem t).mp ht with ht | ⟨-, ht⟩
      · exact h.rem t ht
      · obtain ⟨x, hx, -, w, hw', -, hww⟩ := by simpa using mem_select.mp ht
        exact ⟨x, hx, excluded_mono (fun _ h => h) b (excluded_iff.mpr ⟨w, hw', hww⟩)⟩
    · rcases mem_setPhase hj with ⟨he', -⟩ | hj
      · cases he'
        exact ⟨hi, a, b, c, fun hg => ⟨d hg, fun t ht => (hrem t).mpr (.inr ⟨hg, ht⟩)⟩, e⟩
      · exact ⟨(h.work j ph hj).1, (h.work j ph hj).2.ext he⟩
    · simpa only [setPhase_keys, setPhase_outstanding] using h.pending hu j hj
  · exact h

theorem inv_append {f : Feed} {s : State} (h : RInv f s) (i : Nat) : RInv f (s.step f (.append i)) := by
  simp only [State.step]
  split
  · rename_i hh g hp
    obtain ⟨hi, a, b, c, d, e⟩ := h.work i _ (phaseOf_mem hp)
    have hwork : ∀ j ph, (j, ph) ∈ s.proc.work.filter (·.1 != i) → (j, ph) ∈ s.proc.work ∧ j ≠ i :=
      fun j ph hj => by simpa using List.mem_filter.mp hj
    split
    · rename_i hg
      obtain ⟨d1, d2⟩ := d hg
      have hrows : ∀ t, t ∈ (s.db.append (f.adds s.facts i hh)).rows.map (·.tup) ↔
          t ∈ s.db.rows.map (·.tup) ∨ t ∈ f.adds s.facts i hh := fun _ => mem_append_tup
      have hdone : ∀ j, j ∈ (s.done ++ [(i, hh)]).map (·.1) ↔ j ∈ s.done.map (·.1) ∨ j = i := by simp
      have he : Ext f s { s with
          proc := { s.proc with work := s.proc.work.filter (·.1 != i) },
          db := s.db.append (f.adds s.facts i hh)
          done := s.done ++ [(i, hh)] } :=
        ⟨rfl, rfl, fun _ h => h, Nat.le_refl _, fun _ _ _ => rfl,
          fun t ht => (by simpa [append_removed] using ht), fun j hj => (hdone j).mpr (.inl hj)⟩
      refine { h with
        pos := fun t ht => ?_,
        rem := fun t ht => h.rem t (by simpa [append_removed] using ht),
        cover := fun t x hx hd hw => ?_,
        done := fun g' r hd => ?_,
        work := fun j ph hj => ⟨(h.work j ph (hwork j ph hj).1).1, (h.work j ph (hwork j ph hj).1).2.ext he⟩,
        high := fun j hj hl => he.done j (h.high j hj hl),
        pending := fun hu j hj => ?_ }
      · rcases (hrows t).mp ht with ht | ht
        · exact h.pos t ht
        · obtain ⟨x, hx, hp'⟩ := mem_select.mp ht
          exact ⟨hh, x, d1, b, hx, by simp only [Bool.and_eq_true] at hp'; exact hp'.2⟩
      · by_cases hd' : top x.facts ≤ s.start ∨ top x.facts ∈ s.done.map (·.1)
        · exact (h.cover t x hx hd' hw).imp (fun ht => (hrows t).mpr (.inl ht)) id
        · have hti : top x.facts = i := by
            rcases hd with hd | hd
            · exact absurd (.inl hd) hd'
            · exact ((hdone _).mp hd).resolve_left (fun h' => hd' (.inr h'))
          have hne : x.facts ≠ [] := fun hn => hd' (.inl (by simp [hn, top]))
          have hwh : within s.facts hh x.facts = true := within_lower hw (hti ▸ a)
          cases hex : x.excluded s.facts hh with
          | true => exact .inr (excluded_mono (fun _ h => h) b hex)
          | false =>
            refine .inl ((hrows t).mpr (.inr (mem_select.mpr ⟨x, hx, ?_⟩)))
            simp [Tuple.holds, hwh, hex, ← hti, top_mem hne]
      · rcases List.mem_append.mp hd with hd | hd
        · exact (h.done g' r hd).ext he
        · cases List.mem_singleton.mp hd
          exact ⟨hi, a, b, fun _ t ht => by simpa [append_removed] using d2 t ht⟩
      · rcases h.pending hu j hj with h' | h' | h'
        · exact .inl ((hdone j).mpr (.inl h'))
        · by_cases hj' : j = i
          · exact .inl ((hdone j).mpr (.inr hj'))
          · exact .inr (.inl (keys_filter h' hj'))
        · exact .inr (.inr h')
    · rename_i hg
      refine { h with
        work := fun j ph hj => h.work j ph (hwork j ph hj).1,
        pending := fun hu j hj => ?_ }
      rcases h.pending hu j hj with h' | h' | h'
      · exact .inl h'
      · by_cases hj' : j = i
        · exact .inl (hj' ▸ e hg)
        · exact .inr (.inl (keys_filter h' hj'))
      · exact .inr (.inr h')
  · exact h

/-- `m` may be raised to anything at or below `bound`: below every fact the
live process knows pending, below every outstanding save's ids, and no
further than the facts it knows. -/
theorem inv_raise {f : Feed} {s : State} (h : RInv f s) (hu : s.up = true) {b : Nat} (hb : b ≤ s.proc.bound) :
    RInv f { s with high := max s.high b } := by
  obtain ⟨b1, b2, b3⟩ := le_bound.mp hb
  refine { h with high_le := Nat.max_le.mpr ⟨h.high_le, Nat.le_trans b1 h.known⟩, high := fun j hj hl => ?_ }
  by_cases hl' : j ≤ s.high
  · exact h.high j hj hl'
  · replace hl : j ≤ b := by simp only at hl; omega
    rcases h.pending hu j hj with h' | h' | ⟨k, φ, ha, hb⟩
    · exact h'
    · obtain ⟨⟨_, ph⟩, he, rfl⟩ := List.mem_map.mp h'
      have := b3 _ ph he; have := h.ids _ hj; omega
    · have := b2 k φ ha; have := (h.saved k j hb).2 φ ha; omega

theorem inv_advance {f : Feed} {s : State} (h : RInv f s) : RInv f (s.step f .advance) := by
  simp only [State.step]
  split
  · exact inv_raise h ‹_› (Nat.le_refl _)
  · exact h

theorem inv_crash {f : Feed} {s : State} (h : RInv f s) : RInv f (s.step f .crash) :=
  { h with
    work := nofun, pending := nofun, known := Nat.zero_le _, knows := nofun, floor := nofun, saved := nofun,
    saved_key := nofun, saved_out := nofun, idle := fun _ => rfl, proc_epoch := nofun,
    admit := fun _ _ => ⟨nofun, fun _ e => Nat.ne_of_lt h.epoch_pos e⟩, flight_saved := fun _ _ _ _ => nofun }

theorem inv_fence {f : Feed} {s : State} (h : RInv f s) : RInv f (s.step f .fence) := by
  simp only [State.step]
  split
  · exact h
  · rename_i hu
    refine { h with
      epoch_pos := Nat.succ_pos _, proc_epoch := fun hu' => absurd hu' hu,
      flight_le := fun k e he => Nat.le_succ_of_le (h.flight_le k e he),
      admit := fun k he => absurd (h.flight_le k _ he) (Nat.not_succ_le_self _) }

/-- A recovery, once its fence is passed: no insert of an earlier process can
commit after it reads `known`. -/
theorem inv_recover {f : Feed} {s : State} (h : RInv f s) : RInv f (s.step f .recover) := by
  simp only [State.step]
  split
  · rename_i hg
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hg
    obtain ⟨hd, he⟩ := hg
    have hsv : ∀ k j, (k, j) ∉ s.saved := fun k j hj => by
      obtain ⟨φ, hφ⟩ := h.saved_out k j hj; rw [h.idle hd] at hφ; cases hφ
    refine { h with
      work := fun j ph hj => ?_,
      pending := fun _ j hj => ?_,
      known := Nat.le_refl _,
      knows := fun _ j hj => .inl (le_top hj),
      floor := nofun,
      saved := fun k j hj => absurd hj (hsv k j),
      saved_out := fun k j hj => absurd hj (hsv k j),
      idle := nofun, proc_epoch := fun _ => rfl,
      admit := fun k hk => absurd he ((h.admit k hk).2 hd) }
    · obtain ⟨j', hj', he⟩ := List.mem_map.mp hj
      cases he; exact ⟨(List.mem_filter.mp hj').1, trivial⟩
    · by_cases hl : j ≤ s.high
      · exact .inl (h.high j hj hl)
      · exact .inr (.inl (by simp; exact ⟨hj, by omega⟩))
  · exact h

theorem inv_reinit {f : Feed} {s : State} (h : RInv f s) : RInv f (s.reinit f) := by
  have hdone : ∀ j ∈ s.facts, j ∈ (s.facts.map (·, top s.facts)).map (·.1) := fun j hj => by simpa using hj
  unfold State.reinit
  refine { h with
    start_le := Nat.le_refl _,
    pos := fun t ht => ?_,
    rem := fun t ht => by simp [backfill, append_removed] at ht,
    cover := fun t x hx _ hw => ?_,
    done := fun g r hd => ?_,
    work := fun j ph hw => ⟨(h.work j ph hw).1, ?_⟩,
    high := fun j hj _ => hdone j hj,
    pending := fun _ j hj => .inl (hdone j hj) }
  · obtain ⟨x, hx, hp⟩ := mem_select.mp ((mem_append_tup.mp ht).resolve_left nofun)
    exact ⟨top s.facts, x, Nat.le_refl _, Nat.le_refl _, hx, hp⟩
  · cases hex : x.excluded s.facts (top s.facts) with
    | true => exact .inr rfl
    | false => exact .inl (mem_append_tup.mpr (.inr (mem_select.mpr ⟨x, hx, by simp [Tuple.holds, hw, hex]⟩)))
  · obtain ⟨g', hg', he⟩ := List.mem_map.mp hd
    cases he; exact ⟨hg', le_top hg', Nat.le_refl _, fun h' => absurd h' (Nat.lt_irrefl _)⟩
  · have hj := (h.work j ph hw).1
    have hp := (h.work j ph hw).2
    have hg : ∀ g, g ≤ s.gen → g ≤ s.gen + 1 ∧ (g = s.gen + 1 → False) := fun g c => ⟨Nat.le_succ_of_le c, by omega⟩
    match ph, hp with
    | .fresh, _ => trivial
    | .noted _, ⟨c, _⟩ => exact ⟨(hg _ c).1, fun _ => hdone j hj⟩
    | .queried _ _, ⟨a, b, c, _, _⟩ => exact ⟨a, b, (hg _ c).1, fun e => ((hg _ c).2 e).elim, fun _ => hdone j hj⟩
    | .removed _ _, ⟨a, b, c, _, _⟩ => exact ⟨a, b, (hg _ c).1, fun e => ((hg _ c).2 e).elim, fun _ => hdone j hj⟩

/-- Deployment: with every log evicted and initialized again, `m` may be set
to the largest committed fact id, whatever it was. -/
theorem inv_deploy {f : Feed} {s : State} (h : RInv f s) : RInv f { s.reinit f with high := top s.facts } :=
  { inv_reinit h with high_le := Nat.le_refl _, high := fun j hj _ => by simpa [State.reinit] using hj }

theorem RInv.step {f : Feed} {s : State} (h : RInv f s) (e : Event) : RInv f (s.step f e) := by
  cases e with
  | issue k =>
    simp only [State.step]; split
    · rename_i hg; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg; exact inv_issue h hg.1.1.1 hg.1.2
    · exact h
  | save k i =>
    simp only [State.step]; split
    · rename_i hg; simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hg
      exact inv_save h hg.1 hg.2
    · exact h
  | ret k => exact inv_ret h k
  | lost k => exact inv_lost h k
  | generation i => exact inv_generation h i
  | query i => exact inv_query h i
  | remove i => exact inv_remove h i
  | append i => exact inv_append h i
  | fail i => exact inv_fail h i
  | advance => exact inv_advance h
  | crash => exact inv_crash h
  | fence => exact inv_fence h
  | recover => exact inv_recover h
  | reinit => exact inv_reinit h
  | deploy => exact inv_deploy h
  | snap r => exact { h with }
  | read r l => exact { h with }

theorem RInv.run {f : Feed} {s : State} (h : RInv f s) (es : List Event) : RInv f (s.run f es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (h.step e)

theorem reach_rinv {f : Feed} {s : State} (h : Reach f s) : RInv f s := by
  obtain ⟨es, rfl⟩ := h
  exact (init_inv f).run es

/-! ## The theorems -/

/-- `m`'s meaning, in every reachable state: every committed fact at or below
`m` has had its log work committed (for the instance's current generation,
by the backfill or by its own calls). -/
theorem high_safe {f : Feed} {s : State} (h : Reach f s) : ∀ i ∈ s.facts, i ≤ s.high → i ∈ s.done.map (·.1) :=
  (reach_rinv h).high

/-- The live process knows of every committed fact whose log work is not
committed: pending, or in a save whose result has not come back. -/
theorem pending_cover {f : Feed} {s : State} (h : Reach f s) (hu : s.up = true) : ∀ i ∈ s.facts,
    i ∈ s.done.map (·.1) ∨ i ∈ s.proc.work.map (·.1) ∨ ∃ k φ, (k, φ) ∈ s.proc.outstanding ∧ (k, i) ∈ s.saved :=
  (reach_rinv h).pending hu

/-- (a) Once the live process has no save outstanding and no work pending,
after any interleaving of saves, crashes, recoveries and re-initializations,
a reader may be served exactly the feed's results over the committed facts:
what a fresh backfill would hold. -/
theorem quiet_exact {f : Feed} {s : State} (hr : Reach f s) (hq : s.Quiet) (t : Nat) :
    s.db.content t ↔ t ∈ f.results s.facts := by
  have h := reach_rinv hr
  obtain ⟨hu, ho, hw⟩ := hq
  have hall : ∀ i ∈ s.facts, i ∈ s.done.map (·.1) := fun i hi => by
    rcases h.pending hu i hi with a | a | ⟨k, φ, ha, -⟩
    · exact a
    · rw [hw] at a; cases a
    · rw [ho] at ha; cases ha
  constructor
  · rintro ⟨hp, hn⟩
    obtain ⟨a, x, ha, hat, hx, hh⟩ := h.pos t hp
    simp only [Tuple.holds, Bool.and_eq_true, Bool.not_eq_true'] at hh
    refine mem_select.mpr ⟨x, hx, ?_⟩
    simp only [Tuple.holds, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨within_mono (fun _ h => h) hat hh.1, ?_⟩
    cases hex : x.excluded s.facts (top s.facts) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨w, hw', hww⟩ := excluded_iff.mp hex
      -- The witness's last fact `g` is done; its removal read horizon `r`.
      have hlast : top w ≤ a ∨ ∃ r, (top w, r) ∈ s.done ∧ within s.facts r w = true ∧ a < r := by
        by_cases hne : w = []
        · exact .inl (by simp [hne, top])
        · obtain ⟨⟨g, r⟩, hgr, hg⟩ := List.mem_map.mp (hall _ (within_top.mp hww _ (top_mem hne)))
          cases hg
          by_cases har : r ≤ a
          · exact .inl (Nat.le_trans (h.done _ r hgr).2.1 har)
          · exact .inr ⟨r, hgr, within_lower hww (h.done _ r hgr).2.1, by omega⟩
      rcases hlast with hl | ⟨r, hgr, hwr, har⟩
      · have : x.excluded s.facts a = true := excluded_iff.mpr ⟨w, hw', within_lower hww hl⟩
        rw [this] at hh; exact Bool.noConfusion hh.2
      · refine hn ((h.done _ r hgr).2.2.2 (by omega) t (mem_select.mpr ⟨x, hx, ?_⟩))
        have hne : w ≠ [] := fun e => by
          subst e; have := h.ids _ (h.done _ r hgr).1; simp [top] at this
        simp only [Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem]
        exact ⟨within_mono (fun _ h => h) (by omega) hh.1, w, hw', top_mem hne, hwr⟩
  · intro ht
    obtain ⟨x, hx, hh⟩ := mem_select.mp ht
    simp only [Tuple.holds, Bool.and_eq_true, Bool.not_eq_true'] at hh
    have hd : top x.facts ≤ s.start ∨ top x.facts ∈ s.done.map (·.1) := by
      by_cases hne : x.facts = []
      · exact .inl (by simp [hne, top])
      · exact .inr (hall _ (within_top.mp hh.1 _ (top_mem hne)))
    refine ⟨(h.cover t x hx hd hh.1).resolve_right (by simp [hh.2]), fun hn => ?_⟩
    obtain ⟨x', hx', hex⟩ := h.rem t hn
    rw [hx] at hx'; cases hx'; simp [hh.2] at hex

/-- Once the live process is quiet, `advance` moves `m` to the largest
committed fact id, so the next recovery reruns nothing that came before. -/
theorem quiet_advance {f : Feed} {s : State} (hr : Reach f s) (hq : s.Quiet) :
    (s.step f .advance).high = top s.facts := by
  have h := reach_rinv hr
  obtain ⟨hu, ho, hw⟩ := hq
  have hb : s.proc.bound = s.proc.known := by simp [Proc.bound, ho, hw]
  have hk : top s.facts ≤ s.proc.known := top_le_iff.mpr fun i hi => by
    rcases h.knows hu i hi with a | ⟨k, φ, ha, -⟩
    · exact a
    · rw [ho] at ha; cases ha
  simp only [State.step, hu, ↓reduceIte, hb]
  have := h.high_le; have := h.known; omega

/-! ## Advancing `m` with a bound computed earlier -/

theorem learn_bound {f : Feed} {s : State} (h : RInv f s) (k : Nat) : s.proc.bound ≤ (s.learn k).proc.bound := by
  obtain ⟨b1, b2, b3⟩ := bound_le s.proc
  have hout : ∀ k' φ, (k', φ) ∈ s.proc.outstanding.filter (·.1 != k) → s.proc.bound ≤ φ :=
    fun k' φ h' => b2 k' φ (List.mem_filter.mp h').1
  unfold State.learn; split
  · rename_i k₀ i hf
    obtain ⟨φ, hφ⟩ := h.saved_out k i (find_key hf)
    have := (h.saved k i (find_key hf)).2 φ hφ; have := b2 k φ hφ
    refine le_bound.mpr ⟨Nat.le_trans b1 (Nat.le_max_left _ _), hout, fun j ph hj => ?_⟩
    rcases List.mem_append.mp hj with hj | hj
    · exact b3 j ph hj
    · cases List.mem_singleton.mp hj; omega
  · exact le_bound.mpr ⟨b1, hout, b3⟩

theorem setPhase_bound (p : Proc) (i : Nat) (ph : Phase) : p.bound ≤ (p.setPhase i ph).bound := by
  obtain ⟨b1, b2, b3⟩ := bound_le p
  refine le_bound.mpr ⟨b1, b2, fun j ph' hj => ?_⟩
  rcases mem_setPhase hj with ⟨he, ph'', hi⟩ | hj
  · cases he; exact b3 i ph'' hi
  · exact b3 j ph' hj

/-- `bound` never falls, but in a crash or a recovery. -/
theorem bound_mono {f : Feed} {s : State} (h : RInv f s) {e : Event} (he : e.restarts = false) :
    s.proc.bound ≤ (s.step f e).proc.bound := by
  obtain ⟨b1, b2, b3⟩ := bound_le s.proc
  cases e with
  | crash | recover => cases he
  | issue k =>
    simp only [State.step]; split
    · refine le_bound.mpr ⟨b1, fun k' φ h' => ?_, b3⟩
      rcases List.mem_append.mp h' with h' | h'
      · exact b2 k' φ h'
      · cases List.mem_singleton.mp h'; exact b1
    · exact Nat.le_refl _
  | ret k =>
    simp only [State.step]; split
    · exact learn_bound h k
    · exact Nat.le_refl _
  | lost k =>
    simp only [State.step]; split
    · exact learn_bound (h.flight_sub fun _ hx => (List.mem_filter.mp hx).1) k
    · exact Nat.le_refl _
  | generation i | query i | remove i =>
    simp only [State.step]; split <;> first | exact setPhase_bound .. | exact Nat.le_refl _
  | fail i => exact setPhase_bound ..
  | append i =>
    simp only [State.step]; split
    · split <;> exact le_bound.mpr ⟨b1, b2, fun j ph hj => b3 j ph (List.mem_filter.mp hj).1⟩
    · exact Nat.le_refl _
  | save k i | advance | fence => simp only [State.step]; split <;> exact Nat.le_refl _
  | reinit | deploy | snap _ | read _ _ => exact Nat.le_refl _

theorem learn_up (s : State) (k : Nat) : (s.learn k).up = s.up := by
  unfold State.learn; split <;> rfl

theorem run_bound {f : Feed} {s : State} (h : RInv f s) (es : List Event) (hn : ∀ e ∈ es, e.restarts = false) :
    s.proc.bound ≤ (s.run f es).proc.bound ∧ (s.up = true → (s.run f es).up = true) := by
  induction es generalizing s with
  | nil => exact ⟨Nat.le_refl _, id⟩
  | cons e es ih =>
    have he := hn e (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := ih (h.step e) fun e' h' => hn e' (List.mem_cons_of_mem _ h')
    refine ⟨Nat.le_trans (bound_mono h he) h1, fun hu => h2 ?_⟩
    cases e <;> simp only [Event.restarts] at he <;> simp only [State.step] <;> repeat' split
    all_goals simp_all [learn_up, State.reinit]

/-- `m` may be advanced to a `bound` computed earlier, written after any
steps but a crash or a recovery: an advance inside an append call, computed
before the call is sent, with its facts counted done. -/
theorem early_advance {f : Feed} {s : State} (hr : Reach f s) (hu : s.up = true) (es : List Event)
    (hn : ∀ e ∈ es, e.restarts = false) :
    RInv f { s.run f es with high := max (s.run f es).high s.proc.bound } :=
  let h := reach_rinv hr
  let ⟨h1, h2⟩ := run_bound h es hn
  inv_raise (h.run es) (h2 hu) h1

/-- The epoch fence: while the process is live, an insert that can still
commit is one it issued and awaits. No save of a dead process commits once a
recovery has read `known`. -/
theorem admitted_awaited {f : Feed} {s : State} (hr : Reach f s) (hu : s.up = true) :
    ∀ k, (k, s.epoch) ∈ s.flight → ∃ φ, (k, φ) ∈ s.proc.outstanding :=
  fun k hk => ((reach_rinv hr).admit k hk).1 hu

/-! ## The log, as the merged model sees it -/

/-- The merged model's events a step is, on the log and its readers. -/
def sim (f : Feed) (s : State) : Event → List FeedLog.Event
  | .remove i =>
    match s.proc.phaseOf i with
    | some (.queried h g) => if g = s.gen then (f.removes s.facts i h).map .remove else []
    | _ => []
  | .append i =>
    match s.proc.phaseOf i with
    | some (.removed h g) => if g = s.gen then [.begin 0 (f.adds s.facts i h), .commit 0] else []
    | _ => []
  | .snap r => [.snap r]
  | .read r l => [.read r l]
  | _ => []

theorem run_removes (db : Db) (rs : Nat → Reader) (ts : List Nat) :
    ({ db, readers := rs } : FeedLog.State).run (ts.map .remove) = { db := db.removeAll ts, readers := rs } := by
  induction ts generalizing db with
  | nil => rfl
  | cons t ts ih => exact ih _

theorem learn_log (s : State) (k : Nat) : (s.learn k).log = s.log := by
  unfold State.learn; split <;> rfl

/-- Every step but a re-initialization is a run of the merged model's
events on the log; a re-initialization is the merged model's backfill from
the empty log. -/
theorem step_log (f : Feed) (s : State) (e : Event) :
    (e.isReinit = false → (s.step f e).log = s.log.run (sim f s e)) ∧
      (e.isReinit = true → (s.step f e).log = ({} : FeedLog.State).run [.begin 0 (f.results s.facts), .commit 0]) := by
  cases e with
  | reinit | deploy => exact ⟨nofun, fun _ => rfl⟩
  | remove i =>
    refine ⟨fun _ => ?_, nofun⟩
    simp only [State.step, sim]
    cases s.proc.phaseOf i with
    | some ph =>
      cases ph with
      | queried h g =>
        dsimp only; split
        · exact (run_removes _ _ _).symm
        · rfl
      | _ => rfl
    | none => rfl
  | append i =>
    refine ⟨fun _ => ?_, nofun⟩
    simp only [State.step, sim]
    cases s.proc.phaseOf i with
    | some ph =>
      cases ph with
      | removed h g => dsimp only; split <;> rfl
      | _ => rfl
    | none => rfl
  | ret k | lost k => exact ⟨fun _ => by simp only [State.step]; split <;> first | exact learn_log _ _ | rfl, nofun⟩
  | issue _ | save _ _ | generation _ | query _ | advance | fence | recover =>
    exact ⟨fun _ => by simp only [State.step]; split <;> rfl, nofun⟩
  | _ => exact ⟨fun _ => rfl, nofun⟩

/-- (b) Every reachable log, with its readers, is one the merged model
reaches from the empty log, crashes, recoveries and re-initializations
included. So every theorem of `Proofs/FeedLog.lean` about reachable states
holds of it. -/
theorem reach_log {f : Feed} {s : State} (h : Reach f s) : FeedLog.Reach s.log := by
  obtain ⟨es, rfl⟩ := h
  suffices ∀ s : State, FeedLog.Reach s.log → FeedLog.Reach (s.run f es).log from this _ ⟨[.begin 0 (f.results []), .commit 0], rfl⟩
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih =>
    intro s ⟨fes, hs⟩
    refine ih _ ?_
    cases he : e.isReinit
    · exact ⟨fes ++ sim f s e, by rw [(step_log f s e).1 he, hs]; exact (List.foldl_append ..).symm⟩
    · exact ⟨_, (step_log f s e).2 he⟩

/-- Positions are unique, tuples hold one position each, every row is at or
below `W`, and every reader has been served every row at or below its
bookmark, in every reachable state. -/
theorem recovery_inv {f : Feed} {s : State} (h : Reach f s) : FeedLog.Inv s.log :=
  FeedLog.reach_inv (reach_log h)

/-- Positions are `1 … W` with no gap, in every reachable state. -/
theorem recovery_dense {f : Feed} {s : State} (h : Reach f s) : s.db.rows.map (·.pos) = List.range' 1 s.db.mark :=
  FeedLog.reach_dense (reach_log h)

theorem sim_reads (f : Feed) (s : State) (e : Event) (r : Nat) :
    ((sim f s e).filter (FeedLog.Reads r)).length = if Reads r e then 1 else 0 := by
  cases e with
  | remove i =>
    simp only [sim, Reads]
    cases s.proc.phaseOf i with
    | some ph => cases ph with
      | queried h g =>
        dsimp only; split
        · simp only [List.filter_map, List.length_map]
          rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp [Function.comp, FeedLog.Reads])]; rfl
        · rfl
      | _ => rfl
    | none => rfl
  | append i =>
    simp only [sim, Reads]
    cases s.proc.phaseOf i with
    | some ph => cases ph with
      | removed h g => dsimp only; split <;> rfl
      | _ => rfl
    | none => rfl
  | snap q => rfl
  | read q l => simp only [sim, Reads, List.filter, FeedLog.Reads]; split <;> simp_all
  | _ => rfl

/-- A run with no re-initialization is a run of the merged model on the log,
with as many reads of each reader. -/
theorem run_log (f : Feed) (s : State) (es : List Event) (hn : ∀ e ∈ es, e.isReinit = false) (r : Nat) :
    ∃ fes, (s.run f es).log = s.log.run fes ∧ (fes.filter (FeedLog.Reads r)).length = (es.filter (Reads r)).length := by
  induction es generalizing s with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨fes, h1, h2⟩ := ih (s.step f e) (fun e' he' => hn e' (List.mem_cons_of_mem _ he'))
    refine ⟨sim f s e ++ fes, ?_, ?_⟩
    · rw [(step_log f s e).1 (hn e (List.mem_cons_self ..))] at h1; exact h1.trans (List.foldl_append ..).symm
    · rw [List.filter_append, List.length_append, h2, sim_reads, List.filter_cons]
      split <;> simp_all; omega

/-- Recovery appends above `W`: in a run with no re-initialization, no row
appears at or below a watermark already reached, so a replayed tuple, at
whatever position and in whatever fact-id order, is behind no reader's
bookmark. -/
theorem replay_above (f : Feed) (s : State) (es : List Event) (hn : ∀ e ∈ es, e.isReinit = false) :
    ∀ y ∈ (s.run f es).db.rows, y.pos ≤ s.db.mark → y ∈ s.db.rows := by
  obtain ⟨fes, h1, -⟩ := run_log f s es hn 0
  have := FeedLog.no_late_publication s.log fes
  rw [← h1] at this; exact this

/-- (c) No gap for any reader, whatever crashes came before: once the live
process is quiet, every tuple of the feed's results holds a row, and a reader
that keeps reading, from any bookmark it holds, is served it, unless it is
removed meanwhile. A crash does not touch the log or the readers, and a
re-initialization starts its readers over, so the runs here have none. -/
theorem recovered_delivered {f : Feed} {s : State} (hr : Reach f s) (hq : s.Quiet) {t : Nat}
    (ht : t ∈ f.results s.facts) : ∃ x ∈ s.db.rows, x.tup = t ∧ ∀ r,
      (∀ v, (s.readers r).snap = some v → x ∈ v.rows ∧ x.pos ≤ v.mark) →
      ∀ es, (∀ e ∈ es, e.isReinit = false) → x.pos - (s.readers r).bookmark ≤ (es.filter (Reads r)).length →
        x ∈ ((s.run f es).readers r).got ∨ t ∈ (s.run f es).db.removed := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((quiet_exact hr hq t).mpr ht).1
  refine ⟨x, hx, rfl, fun r hv es hn hk => ?_⟩
  obtain ⟨fes, h1, h2⟩ := run_log f s es hn r
  have := FeedLog.delivered (recovery_inv hr) hx r hv fes (h2 ▸ hk)
  rw [← h1] at this; exact this

/-! ## Order independence -/

/-- What a log serves after a list of calls: what it held or any append
carries, unless it was removed or any removal carries it. -/
theorem content_calls (d : Db) (cs : List Call) (t : Nat) :
    (cs.foldl Db.call d).content t ↔
      (t ∈ d.rows.map (·.tup) ∨ ∃ ts, Call.append ts ∈ cs ∧ t ∈ ts) ∧
        ¬(t ∈ d.removed ∨ ∃ ts, Call.remove ts ∈ cs ∧ t ∈ ts) := by
  induction cs generalizing d with
  | nil => simp [FeedLog.Db.content]
  | cons c cs ih =>
    rw [List.foldl_cons, ih]
    cases c with
    | append ts => simp [FeedLog.Db.call, mem_append_tup, append_removed, or_assoc]
    | remove ts => simp [FeedLog.Db.call, (removeAll_rows d ts).1, mem_removeAll, or_assoc]

/-- (d) The calls a recovery replays, removals and appends of the same tuple
among them (a queue item and its completion), serve the same tuples in any
order. -/
theorem content_perm {cs cs' : List Call} (h : cs.Perm cs') (d : Db) (t : Nat) :
    (cs.foldl Db.call d).content t ↔ (cs'.foldl Db.call d).content t := by
  simp only [content_calls, h.mem_iff]

end JinagaSpec.FeedLog.Recovery
