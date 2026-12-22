import JinagaSpec.FeedLog

/-!
# The merged feed-log append is safe (jinaga-spec#158)

Theorems about `State.step` and `State158.step` (`FeedLog.lean`), over every
interleaving of writers, removals and readers, organized as #158's comment
asks. The merged protocol's theorems hold of every state satisfying `Inv`:
every state it reaches from the empty log (`reach_inv`), and every state of a
rolling upgrade once `N = W + 1` (`merged_switch`).

*Safety.* `reach_dense`: from the empty log, the positions are `1 … W` in
commit order, so allocation is unique and monotonic and a rollback leaves no
gap. `run_mark_mono`: `W` never decreases. `no_late_publication`: once `W`
has reached a position, no row ever appears at or below it. `caught`: every
row at or below a reader's bookmark has been served to it, unless removed.
`got_sorted` and `tup_nodup`: no row is served twice, and no tuple holds two
rows. `page_not_removed` and `remove_stable`: a removal is recorded whatever
the order, changes no position, and a page never serves a tuple removed in
its snapshot.

*Liveness.* `committed_visible`: a row is at or below `W` as soon as it
commits; nothing pending holds it back. `delivered`: a reader that keeps
reading receives every committed row, unless removed, whatever the
interleaving.

*The rolling upgrade.* `inv158_reach`: #158's three transactions and the
merged writer, interleaved on one instance, keep positions and tuples unique,
publish nothing below `W` late (`step158_grows`), and serve every reader
every row at or below its bookmark, in order. `idle_iff`: `N = W + 1` exactly
when nothing is reserved. `merged_switch`: from such a state, everything
above holds.

*Concurrency.* `merged_refines`: every interleaving of the merged protocol
leaves the readers exactly as some interleaving of #158's three transactions
does. `ordered_no_cycle`: transactions that lock in one order never wait for
one another in a cycle.
-/
namespace JinagaSpec.FeedLog

/-! ## The committed log -/

/-- The positions of the log are `1 … W`, in commit order, with no gap. -/
def Dense (d : Db) : Prop := d.rows.map (·.pos) = List.range' 1 d.mark

/-- No two rows share a position, or a tuple. -/
def Wf (d : Db) : Prop := (d.rows.map (·.pos)).Nodup ∧ (d.rows.map (·.tup)).Nodup

/-- Every row is at or below `W`. -/
def Bounded (d : Db) : Prop := ∀ y ∈ d.rows, y.pos ≤ d.mark

/-- `d'` extends `d`: it keeps `d`'s rows and adds none at or below `d`'s
watermark, it removes at least as much, and its watermark is no lower. -/
def Grows (d d' : Db) : Prop :=
  d.rows ⊆ d'.rows ∧ (∀ y ∈ d'.rows, y.pos ≤ d.mark → y ∈ d.rows) ∧ d.removed ⊆ d'.removed ∧ d.mark ≤ d'.mark

theorem Grows.refl (d : Db) : Grows d d := ⟨List.Subset.refl _, fun _ h _ => h, List.Subset.refl _, Nat.le_refl _⟩

theorem Grows.trans {d₁ d₂ d₃ : Db} (h₁ : Grows d₁ d₂) (h₂ : Grows d₂ d₃) : Grows d₁ d₃ :=
  ⟨List.Subset.trans h₁.1 h₂.1, fun y hy hle => h₁.2.1 y (h₂.2.1 y hy (Nat.le_trans hle h₁.2.2.2)) hle,
    List.Subset.trans h₁.2.2.1 h₂.2.2.1, Nat.le_trans h₁.2.2.2 h₂.2.2.2⟩

theorem Grows.remove (d : Db) (t : Nat) : Grows d { d with removed := t :: d.removed } :=
  ⟨List.Subset.refl _, fun _ h _ => h, List.subset_cons_self _ _, Nat.le_refl _⟩

theorem push_dense {d : Db} (h : Dense d) (t : Nat) : Dense (d.push t) := by
  unfold Db.push; split
  · exact h
  · unfold Dense at h ⊢
    rw [List.map_append, h, List.range'_concat]
    simp; omega

theorem push_wf {d : Db} (h : Wf d ∧ Bounded d) (t : Nat) : Wf (d.push t) ∧ Bounded (d.push t) := by
  unfold Db.push; split
  · exact h
  · rename_i hn
    obtain ⟨⟨hp, ht⟩, hb⟩ := h
    simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at hn
    refine ⟨⟨?_, ?_⟩, fun y hy => ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, hp, true_and]
      simpa using fun y hy => Nat.ne_of_lt (Nat.lt_succ_of_le (hb y hy))
    · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, ht, true_and]
      simpa using hn
    · rcases List.mem_append.mp hy with h | h
      · exact Nat.le_succ_of_le (hb y h)
      · simp [List.mem_singleton.mp h]

theorem push_grows (d : Db) (t : Nat) : Grows d (d.push t) := by
  unfold Db.push; split
  · exact Grows.refl d
  · refine ⟨List.subset_append_left _ _, fun y hy hle => ?_, List.Subset.refl _, Nat.le_succ _⟩
    rcases List.mem_append.mp hy with h | h
    · exact h
    · cases List.mem_singleton.mp h; exact absurd hle (Nat.not_succ_le_self _)

/-- What every step of an append keeps, the append keeps. -/
theorem append_induct (P : Db → Prop) (hp : ∀ d t, P d → P (d.push t)) {d : Db} (h : P d) (ts : List Nat) :
    P (d.append ts) := by
  induction ts generalizing d with
  | nil => exact h
  | cons t ts ih => exact ih (hp d t h)

theorem append_grows (d : Db) (ts : List Nat) : Grows d (d.append ts) :=
  append_induct (Grows d) (fun _ t h => h.trans (push_grows _ t)) (Grows.refl d) ts

theorem append_wf {d : Db} (h : Wf d ∧ Bounded d) (ts : List Nat) : Wf (d.append ts) ∧ Bounded (d.append ts) :=
  append_induct (fun d => Wf d ∧ Bounded d) (fun _ t h => push_wf h t) h ts

/-! ## A page -/

theorem mem_visible {v : Db} {b : Nat} {y : Row} :
    y ∈ v.visible b ↔ y ∈ v.rows ∧ b < y.pos ∧ y.pos ≤ v.mark ∧ y.tup ∉ v.removed := by
  simp [Db.visible, and_assoc]

theorem visible_sorted {v : Db} (hv : Wf v) (b : Nat) : (v.visible b).Pairwise (fun a b => a.pos < b.pos) := by
  have hle : (v.visible b).Pairwise (fun a b => a.pos ≤ b.pos) :=
    (List.pairwise_mergeSort (fun _ _ _ h₁ h₂ => by simp at *; omega) (fun _ _ => by simp; omega) _).imp
      (by simp)
  have hne : (v.visible b).Pairwise (fun a b => a.pos ≠ b.pos) :=
    List.pairwise_map.mp <| (List.mergeSort_perm _ _).map _ |>.nodup_iff.mpr (hv.1.sublist (List.filter_sublist.map _))
  exact (hle.and hne).imp fun h => Nat.lt_of_le_of_ne h.1 h.2

/-- What a page is, read from `v` after bookmark `b ≤ W`. -/
structure PageSpec (v : Db) (b limit : Nat) (p : List Row) (b' : Nat) : Prop where
  mono : b ≤ b'
  le : b' ≤ v.mark
  mem : ∀ y ∈ p, y ∈ v.rows ∧ b < y.pos ∧ y.pos ≤ b' ∧ y.tup ∉ v.removed
  sorted : p.Pairwise (fun a b => a.pos < b.pos)
  /-- Nothing between the two bookmarks is left out, unless removed. -/
  full : ∀ y ∈ v.rows, b < y.pos → y.pos ≤ b' → y ∈ p ∨ y.tup ∈ v.removed
  /-- A read of at least one row moves the bookmark, or exhausts the log. -/
  progress : 0 < limit → b < b' ∨ b' = v.mark

theorem page_spec {v : Db} (hv : Wf v) {b : Nat} (hb : b ≤ v.mark) (limit : Nat) :
    PageSpec v b limit (v.page b limit).1 (v.page b limit).2 := by
  have hs := visible_sorted hv b
  dsimp only [Db.page]
  split
  · rename_i hlt
    have hsub := List.take_sublist limit (v.visible b)
    cases hl : (List.take limit (v.visible b)).getLast? with
    | none =>
      have h0 : limit = 0 := by
        rcases List.take_eq_nil_iff.mp (List.getLast?_eq_none_iff.mp hl) with h | h
        · exact h
        · simp [h] at hlt
      simp only [Option.map_none, Option.getD_none, h0, List.take_zero]
      exact ⟨Nat.le_refl _, hb, by simp, List.Pairwise.nil, fun _ _ h h' => absurd h' (by omega),
        fun h => absurd h (by omega)⟩
    | some x =>
      simp only [Option.map_some, Option.getD_some]
      have hx := mem_visible.mp (hsub.subset (List.mem_of_getLast? hl))
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
      have hps := hs.sublist hsub
      have hle : ∀ y ∈ List.take limit (v.visible b), y.pos ≤ x.pos := by
        intro y hy
        rw [hys] at hy hps
        rcases List.mem_append.mp hy with h | h
        · exact Nat.le_of_lt ((List.pairwise_append.mp hps).2.2 y h x (List.mem_singleton_self x))
        · exact Nat.le_of_eq (congrArg Row.pos (List.mem_singleton.mp h))
      refine ⟨by omega, hx.2.2.1, fun y hy => ?_, hps, fun y hy h1 h2 => ?_, fun _ => .inl hx.2.1⟩
      · have := mem_visible.mp (hsub.subset hy)
        exact ⟨this.1, this.2.1, hle y hy, this.2.2.2⟩
      · by_cases hr : y.tup ∈ v.removed
        · exact .inr hr
        · have hyv : y ∈ v.visible b := mem_visible.mpr ⟨hy, h1, by omega, hr⟩
          rw [← List.take_append_drop limit (v.visible b)] at hyv hs
          rcases List.mem_append.mp hyv with h | h
          · exact .inl h
          · have := (List.pairwise_append.mp hs).2.2 x (List.mem_of_getLast? hl) y h
            omega
  · refine ⟨hb, Nat.le_refl _, fun y hy => ?_, hs, fun y hy h1 h2 => ?_, fun _ => .inr rfl⟩
    · have := mem_visible.mp hy; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
    · by_cases hr : y.tup ∈ v.removed
      · exact .inr hr
      · exact .inl (mem_visible.mpr ⟨hy, h1, h2, hr⟩)

/-- A page never serves a tuple removed in the snapshot it reads. -/
theorem page_not_removed (v : Db) (b limit : Nat) : ∀ y ∈ (v.page b limit).1, y.tup ∉ v.removed := by
  intro y hy
  dsimp only [Db.page] at hy
  split at hy
  · exact (mem_visible.mp ((List.take_sublist _ _).subset hy)).2.2.2
  · exact (mem_visible.mp hy).2.2.2

/-! ## Readers -/

/-- What holds of a reader against the committed log `d`. -/
structure ReaderInv (d : Db) (rd : Reader) : Prop where
  le : rd.bookmark ≤ d.mark
  snap : ∀ v, rd.snap = some v → Wf v ∧ Grows v d ∧ rd.bookmark ≤ v.mark
  /-- Every row at or below the bookmark has been served, unless removed. -/
  caught : ∀ y ∈ d.rows, y.pos ≤ rd.bookmark → y ∈ rd.got ∨ y.tup ∈ d.removed
  got : ∀ y ∈ rd.got, y ∈ d.rows ∧ y.pos ≤ rd.bookmark
  sorted : rd.got.Pairwise (fun a b => a.pos < b.pos)

theorem ReaderInv.init : ReaderInv {} {} :=
  ⟨Nat.le_refl _, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), List.Pairwise.nil⟩

theorem ReaderInv.grow {d d' : Db} {rd : Reader} (hg : Grows d d') (h : ReaderInv d rd) : ReaderInv d' rd where
  le := Nat.le_trans h.le hg.2.2.2
  snap v hv := let ⟨a, b, c⟩ := h.snap v hv; ⟨a, b.trans hg, c⟩
  caught y hy hle := (h.caught y (hg.2.1 y hy (Nat.le_trans hle h.le)) hle).imp id (hg.2.2.1 ·)
  got y hy := let ⟨a, b⟩ := h.got y hy; ⟨hg.1 a, b⟩
  sorted := h.sorted

/-- What a read reads: the reader's snapshot, or the log as committed. -/
theorem ReaderInv.view {d : Db} {rd : Reader} (hd : Wf d) (h : ReaderInv d rd) :
    Wf (rd.snap.getD d) ∧ Grows (rd.snap.getD d) d ∧ rd.bookmark ≤ (rd.snap.getD d).mark := by
  cases hs : rd.snap with
  | none => exact ⟨hd, Grows.refl d, h.le⟩
  | some v => exact h.snap v hs

theorem ReaderInv.read {d : Db} {rd : Reader} (hd : Wf d) (h : ReaderInv d rd) (limit : Nat) :
    ReaderInv d (rd.read d limit) := by
  obtain ⟨hv, ⟨hsub, hfz, hr, hm⟩, hb⟩ := h.view hd
  have q := page_spec hv hb limit
  refine ⟨Nat.le_trans q.le hm, (fun _ h => nomatch h), fun y hy hle => ?_, fun y hy => ?_, ?_⟩
  · simp only [Reader.read, Reader.page, List.mem_append]
    by_cases hb' : y.pos ≤ rd.bookmark
    · exact (h.caught y hy hb').imp .inl id
    · exact ((q.full y (hfz y hy (Nat.le_trans hle q.le)) (by omega) hle).imp .inr (hr ·))
  · simp only [Reader.read, Reader.page, List.mem_append] at hy ⊢
    rcases hy with hy | hy
    · exact ⟨(h.got y hy).1, Nat.le_trans (h.got y hy).2 q.mono⟩
    · exact ⟨hsub (q.mem y hy).1, (q.mem y hy).2.2.1⟩
  · simp only [Reader.read, Reader.page]
    exact List.pairwise_append.mpr ⟨h.sorted, q.sorted, fun a ha c hc =>
      Nat.lt_of_le_of_lt (h.got a ha).2 (q.mem c hc).2.1⟩

/-- A snapshot and a read keep every reader's invariant: the reader's own,
and the others' untouched. -/
theorem readers_snap {d : Db} {rs : Nat → Reader} (hd : Wf d) (h : ∀ q, ReaderInv d (rs q)) (r : Nat) :
    ∀ q, ReaderInv d (setReader rs r { rs r with snap := some d } q) := by
  intro q; unfold setReader; split
  · exact { h r with snap := fun v hv => by cases hv; exact ⟨hd, Grows.refl _, (h r).le⟩ }
  · exact h q

theorem readers_read {d : Db} {rs : Nat → Reader} (hd : Wf d) (h : ∀ q, ReaderInv d (rs q)) (r limit : Nat) :
    ∀ q, ReaderInv d (setReader rs r ((rs r).read d limit) q) := by
  intro q; unfold setReader; split
  · exact (h r).read hd limit
  · exact h q

/-! ## The invariant of the merged protocol -/

structure Inv (s : State) : Prop where
  wf : Wf s.db
  bounded : Bounded s.db
  reader : ∀ r, ReaderInv s.db (s.readers r)

/-- A writer's step leaves the readers alone and appends to the committed log
(nothing, unless it commits holding the lock). -/
theorem step_shape (s : State) (e : Event) :
    ((s.step e).readers = s.readers ∧ ∃ ts, (s.step e).db = s.db.append ts) ∨
      (∃ t, e = .remove t) ∨ (∃ r, e = .snap r) ∨ ∃ r l, e = .read r l := by
  cases e with
  | begin w ts => left; simp only [State.step]; split <;> exact ⟨rfl, [], rfl⟩
  | commit w =>
    left; simp only [State.step]
    split
    · split
      · exact ⟨rfl, _, rfl⟩
      · exact ⟨rfl, [], rfl⟩
    · exact ⟨rfl, [], rfl⟩
  | abort w => left; simp only [State.step]; split <;> exact ⟨rfl, [], rfl⟩
  | remove t => exact .inr (.inl ⟨t, rfl⟩)
  | snap r => exact .inr (.inr (.inl ⟨r, rfl⟩))
  | read r l => exact .inr (.inr (.inr ⟨r, l, rfl⟩))

theorem step_grows (s : State) (e : Event) : Grows s.db (s.step e).db := by
  rcases step_shape s e with ⟨-, ts, hd⟩ | ⟨t, rfl⟩ | ⟨r, rfl⟩ | ⟨r, l, rfl⟩
  · exact hd ▸ append_grows _ _
  · exact Grows.remove _ t
  · exact Grows.refl _
  · exact Grows.refl _

theorem Inv.step {s : State} (h : Inv s) (e : Event) : Inv (s.step e) := by
  rcases step_shape s e with ⟨hr, ts, hd⟩ | ⟨t, rfl⟩ | ⟨r, rfl⟩ | ⟨r, l, rfl⟩
  · have := append_wf ⟨h.wf, h.bounded⟩ ts
    exact ⟨hd ▸ this.1, hd ▸ this.2, fun r => hr ▸ (h.reader r).grow (step_grows s e)⟩
  · exact ⟨h.wf, h.bounded, fun r => (h.reader r).grow (Grows.remove _ t)⟩
  · exact ⟨h.wf, h.bounded, readers_snap h.wf h.reader r⟩
  · exact ⟨h.wf, h.bounded, readers_read h.wf h.reader r l⟩

theorem Inv.run {s : State} (h : Inv s) (es : List Event) : Inv (s.run es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (h.step e)

theorem reach_inv {s : State} (h : Reach s) : Inv s := by
  obtain ⟨es, rfl⟩ := h
  exact Inv.run (s := {}) ⟨⟨List.nodup_nil, List.nodup_nil⟩, (fun _ h => nomatch h), fun _ => ReaderInv.init⟩ es

/-! ## Safety -/

/-- From the empty log, positions are allocated `1, 2, …` in commit order:
unique, increasing, and with no gap, rollbacks included. `W` is the last of
them. -/
theorem reach_dense {s : State} (h : Reach s) : s.db.rows.map (·.pos) = List.range' 1 s.db.mark := by
  obtain ⟨es, rfl⟩ := h
  suffices ∀ s : State, Dense s.db → Dense (s.run es).db from this {} rfl
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih =>
    refine fun s h => ih _ ?_
    rcases step_shape s e with ⟨-, ts, hd⟩ | ⟨t, rfl⟩ | ⟨r, rfl⟩ | ⟨r, l, rfl⟩
    · exact hd ▸ append_induct Dense (fun _ t h => push_dense h t) h ts
    all_goals exact h

/-- No tuple holds two positions (the unique key). -/
theorem tup_nodup {s : State} (h : Inv s) : (s.db.rows.map (·.tup)).Nodup :=
  h.wf.2

theorem run_grows (s : State) (es : List Event) : Grows s.db (s.run es).db := by
  induction es generalizing s with
  | nil => exact Grows.refl _
  | cons e es ih => exact (step_grows s e).trans (ih (s.step e))

/-- The watermark never decreases. -/
theorem run_mark_mono (s : State) (es : List Event) : s.db.mark ≤ (s.run es).db.mark :=
  (run_grows s es).2.2.2

/-- Once `W` has reached a position, no row ever appears at or below it. -/
theorem no_late_publication (s : State) (es : List Event) :
    ∀ y ∈ (s.run es).db.rows, y.pos ≤ s.db.mark → y ∈ s.db.rows :=
  (run_grows s es).2.1

/-- Every row at or below a reader's bookmark has been served to it, unless
it was removed. -/
theorem caught {s : State} (h : Inv s) (r : Nat) :
    ∀ y ∈ s.db.rows, y.pos ≤ (s.readers r).bookmark → y ∈ (s.readers r).got ∨ y.tup ∈ s.db.removed :=
  (h.reader r).caught

/-- A reader is served rows in increasing position, so none twice. -/
theorem got_sorted {s : State} (h : Inv s) (r : Nat) :
    (s.readers r).got.Pairwise (fun a b => a.pos < b.pos) :=
  (h.reader r).sorted

/-- A removal, in whatever order it comes with the append, is recorded; it
moves no position and no watermark, and touches no reader. -/
theorem remove_stable (s : State) (t : Nat) :
    let s' := s.step (.remove t)
    t ∈ s'.db.removed ∧ s'.db.rows = s.db.rows ∧ s'.db.mark = s.db.mark ∧ s'.readers = s.readers :=
  ⟨List.mem_cons_self .., rfl, rfl, rfl⟩

/-- A rollback leaves the committed log as it was. -/
theorem abort_restores (s : State) (w : Nat) : (s.step (.abort w)).db = s.db := by
  simp only [State.step]; split <;> rfl

/-! ## Liveness -/

/-- A row is at or below `W` as soon as it commits. -/
theorem committed_visible {s : State} (h : Inv s) {y : Row} (hy : y ∈ s.db.rows) : y.pos ≤ s.db.mark :=
  h.bounded y hy

/-- A read of reader `r` with a page of at least one row. -/
def Reads (r : Nat) : Event → Bool
  | .read q limit => q == r && 0 < limit
  | _ => false

/-- The fundamental theorem of #158: a reader that keeps reading receives
every committed row, unless it is removed, whatever the interleaving. Its
bookmark moves on every read until it passes the row, so `x.pos` reads
suffice. The reader's snapshot, if it holds one, must hold the row at or
below its watermark. -/
theorem delivered {s : State} (h : Inv s) {x : Row} (hx : x ∈ s.db.rows) (r : Nat)
    (hv : ∀ v, (s.readers r).snap = some v → x ∈ v.rows ∧ x.pos ≤ v.mark) (es : List Event)
    (hk : x.pos - (s.readers r).bookmark ≤ (es.filter (Reads r)).length) :
    x ∈ ((s.run es).readers r).got ∨ x.tup ∈ (s.run es).db.removed := by
  induction es generalizing s with
  | nil => exact caught h r x hx (by simp at hk; omega)
  | cons e es ih =>
    -- What the step does to reader `r`: its bookmark does not move back, and a
    -- read of a row or more moves it past the row or one position on.
    have key : (s.readers r).bookmark ≤ ((s.step e).readers r).bookmark ∧
        (Reads r e → x.pos ≤ ((s.step e).readers r).bookmark ∨
          (s.readers r).bookmark < ((s.step e).readers r).bookmark) ∧
        (∀ v, ((s.step e).readers r).snap = some v → x ∈ v.rows ∧ x.pos ≤ v.mark) := by
      cases e with
      | snap q =>
        simp only [State.step, setReader, Reads]
        split
        · subst q; exact ⟨Nat.le_refl _, nofun, fun v hv' => by cases hv'; exact ⟨hx, h.bounded x hx⟩⟩
        · exact ⟨Nat.le_refl _, nofun, hv⟩
      | read q limit =>
        simp only [State.step, setReader]
        by_cases hq : r = q
        · subst q
          simp only [↓reduceIte, Reads, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
          obtain ⟨hvd, -, hb⟩ := (h.reader r).view h.wf
          have hxv : x.pos ≤ ((s.readers r).snap.getD s.db).mark := by
            cases hs : (s.readers r).snap with
            | none => exact h.bounded x hx
            | some v => exact (hv v hs).2
          have q := page_spec hvd hb limit
          refine ⟨q.mono, fun hl => ?_, (fun _ h => nomatch h)⟩
          rcases q.progress hl with h | h
          · exact .inr h
          · exact .inl (by simp only [Reader.read, Reader.page]; rw [h]; exact hxv)
        · simp only [hq, ↓reduceIte, Reads]
          exact ⟨Nat.le_refl _, fun hl => absurd (by simpa using hl : q = r ∧ _).1.symm hq, hv⟩
      | _ =>
        rcases step_shape s _ with ⟨hr, -⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩
        · rw [hr]; exact ⟨Nat.le_refl _, nofun, hv⟩
        all_goals first | exact ⟨Nat.le_refl _, nofun, hv⟩ | cases he
    refine ih (h.step e) ((step_grows s e).1 hx) key.2.2 ?_
    have hk' := hk
    rw [List.filter_cons] at hk'
    show _ ≤ _
    by_cases he : Reads r e = true
    · simp only [he, ↓reduceIte, List.length_cons] at hk'
      rcases key.2.1 he with h | h <;> omega
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hk'
      have := key.1
      omega

/-! ## The rolling upgrade -/

/-- #158's invariant: rows lie below `N` and only a committed reservation
holds rows above `W`; reservations lie above `W`, below `N`, and apart. -/
structure Inv158 (s : State158) : Prop where
  wf : Wf s.db.log
  reader : ∀ r, ReaderInv s.db.log (s.readers r)
  below : ∀ y ∈ s.db.log.rows, y.pos < s.db.next
  pending : ∀ r ∈ s.db.pending, s.db.log.mark < r.first ∧ r.first ≤ r.last ∧ r.last < s.db.next
  apart : ∀ a ∈ s.db.pending, ∀ b ∈ s.db.pending, a.first ≠ b.first → a.last < b.first ∨ b.last < a.first
  empty : ∀ r ∈ s.db.pending, r.committed = false → ∀ y ∈ s.db.log.rows, y.pos < r.first ∨ r.last < y.pos
  idle : s.db.pending = [] → s.db.next = s.db.log.mark + 1

theorem Inv158.mark_lt {s : State158} (h : Inv158 s) : s.db.log.mark < s.db.next := by
  cases hp : s.db.pending with
  | nil => have := h.idle hp; omega
  | cons r _ => have := h.pending r (hp ▸ List.mem_cons_self ..); omega

/-- `N = W + 1` exactly when nothing is reserved: the check the merged writer
makes under the lock reads one row. -/
theorem idle_iff {s : State158} (h : Inv158 s) : s.db.next = s.db.log.mark + 1 ↔ s.db.pending = [] := by
  refine ⟨fun hn => ?_, h.idle⟩
  cases hp : s.db.pending with
  | nil => rfl
  | cons r _ => have := h.pending r (hp ▸ List.mem_cons_self ..); omega

theorem placeRows_mem {rows : List Row} {p : Nat} {ts : List Nat} {y : Row} (h : y ∈ placeRows rows p ts) :
    y ∈ rows ∨ p ≤ y.pos ∧ y.pos < p + ts.length := by
  induction ts generalizing rows p with
  | nil => exact .inl h
  | cons t ts ih =>
    rcases ih h with h | h
    · split at h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · simp [List.mem_singleton.mp h]
    · exact .inr (by simp; omega)

theorem subset_placeRows (rows : List Row) (p : Nat) (ts : List Nat) : rows ⊆ placeRows rows p ts := by
  induction ts generalizing rows p with
  | nil => exact List.Subset.refl _
  | cons t ts ih =>
    refine List.Subset.trans ?_ (ih _ _)
    split
    · exact List.Subset.refl _
    · exact List.subset_append_left _ _

theorem placeRows_wf {rows : List Row} {p : Nat} {ts : List Nat}
    (h : (rows.map (·.pos)).Nodup ∧ (rows.map (·.tup)).Nodup) (ho : ∀ y ∈ rows, y.pos < p ∨ p + ts.length ≤ y.pos) :
    ((placeRows rows p ts).map (·.pos)).Nodup ∧ ((placeRows rows p ts).map (·.tup)).Nodup := by
  induction ts generalizing rows p with
  | nil => exact h
  | cons t ts ih =>
    refine ih ?_ fun y hy => ?_
    · split
      · exact h
      · rename_i hn
        simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at hn
        refine ⟨?_, ?_⟩
        · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, h.1, true_and]
          simpa using fun y hy => by have := ho y hy; simp at this; omega
        · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, h.2, true_and]
          simpa using hn
    · split at hy
      · have := ho y hy; simp at this; omega
      · rcases List.mem_append.mp hy with hy | hy
        · have := ho y hy; simp at this; omega
        · simp [List.mem_singleton.mp hy]

/-- Resolving a reservation, completed or aborted, keeps the invariant and
grows the log. -/
theorem Inv158.resolve {s : State158} (h : Inv158 s) (f : Nat) :
    Inv158 { s with db := s.db.resolve f } ∧ Grows s.db.log (s.db.resolve f).log := by
  have hlt : ∀ r ∈ s.db.pending.filter (·.first != f), watermark s.db.next (s.db.pending.filter (·.first != f)) < r.first := by
    intro r hr
    have := h.pending r (List.mem_filter.mp hr).1
    unfold watermark; split
    · rename_i m hm
      have := (List.min?_eq_some_iff.mp hm).2 r.first (List.mem_map_of_mem hr)
      omega
    · rename_i hm
      rw [List.min?_eq_none_iff, List.map_eq_nil_iff] at hm
      simp [hm] at hr
  have hm := h.mark_lt
  have hg : Grows s.db.log (s.db.resolve f).log :=
    ⟨List.Subset.refl _, fun _ h _ => h, List.Subset.refl _, Nat.le_max_left _ _⟩
  refine ⟨⟨h.wf, fun r => (h.reader r).grow hg, h.below, fun r hr => ?_, fun a ha b hb => ?_, fun r hr => ?_, fun hp => ?_⟩, hg⟩
  · have := h.pending r (List.mem_filter.mp hr).1
    have := hlt r hr
    simp only [Db158.resolve]; omega
  · exact h.apart a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
  · exact h.empty r (List.mem_filter.mp hr).1
  · simp only [Db158.resolve] at hp ⊢
    simp only [hp, watermark, List.map_nil, List.min?_nil]
    omega

theorem Inv158.step {s : State158} (h : Inv158 s) (e : Event158) :
    Inv158 (s.step e) ∧ Grows s.db.log (s.step e).db.log := by
  have hm := h.mark_lt
  cases e with
  | reserve c =>
    simp only [State158.step]
    split
    · exact ⟨h, Grows.refl _⟩
    refine ⟨⟨h.wf, h.reader, fun y hy => ?_, fun r hr => ?_, fun a ha b hb => ?_, fun r hr => ?_, by simp⟩, Grows.refl _⟩
    · have := h.below y hy; simp; omega
    · rcases List.mem_append.mp hr with hr | hr
      · have := h.pending r hr; simp; omega
      · simp [List.mem_singleton.mp hr]; omega
    · simp only [List.mem_append, List.mem_singleton] at ha hb
      rcases ha with ha | rfl <;> rcases hb with hb | rfl
      · exact h.apart a ha b hb
      · have := h.pending a ha; simp; omega
      · have := h.pending b hb; simp; omega
      · simp
    · rcases List.mem_append.mp hr with hr | hr
      · exact h.empty r hr
      · cases List.mem_singleton.mp hr
        exact fun _ y hy => .inl (h.below y hy)
  | insert f ts =>
    simp only [State158.step]
    split
    · rename_i hany
      obtain ⟨r₀, hr₀, hc⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨rfl, hc⟩, hl⟩ := hc
      have hp₀ := h.pending r₀ hr₀
      have he₀ := h.empty r₀ hr₀ hc
      -- A reservation of the new list is one of the old, with the same range,
      -- and uncommitted only if it was and is not `r₀`.
      have hmap : ∀ r ∈ s.db.pending.map (fun r => if r.first == r₀.first then { r with committed := true } else r),
          ∃ r' ∈ s.db.pending, r.first = r'.first ∧ r.last = r'.last ∧
            (r.committed = false → r'.committed = false ∧ r'.first ≠ r₀.first) := by
        intro r hr
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        refine ⟨r', hr', ?_⟩
        split <;> simp_all
      have hg : Grows s.db.log { s.db.log with rows := placeRows s.db.log.rows r₀.first ts } :=
        ⟨subset_placeRows _ _ _, fun y hy hle => (placeRows_mem hy).resolve_right (by omega),
          List.Subset.refl _, Nat.le_refl _⟩
      refine ⟨⟨placeRows_wf h.wf (fun y hy => by have := he₀ y hy; omega), fun r => (h.reader r).grow hg,
        fun y hy => ?_, fun r hr => ?_, fun a ha b hb => ?_, fun r hr hc y hy => ?_, fun hp => ?_⟩, hg⟩
      · rcases placeRows_mem hy with hy | hy
        · exact h.below y hy
        · show y.pos < s.db.next; omega
      · obtain ⟨r', hr', h₁, h₂, -⟩ := hmap r hr
        rw [h₁, h₂]; exact h.pending r' hr'
      · obtain ⟨a', ha', h₁, h₂, -⟩ := hmap a ha
        obtain ⟨b', hb', h₃, h₄, -⟩ := hmap b hb
        rw [h₁, h₂, h₃, h₄]; exact h.apart a' ha' b' hb'
      · obtain ⟨r', hr', h₁, h₂, h₃⟩ := hmap r hr
        obtain ⟨hc', hne⟩ := h₃ hc
        rw [h₁, h₂]
        rcases placeRows_mem hy with hy | hy
        · exact h.empty r' hr' hc' y hy
        · have := h.apart r' hr' r₀ hr₀ hne; omega
      · cases List.map_eq_nil_iff.mp hp ▸ hr₀
    · exact ⟨h, Grows.refl _⟩
  | complete f => simp only [State158.step]; split; exact h.resolve f; exact ⟨h, Grows.refl _⟩
  | abort f => simp only [State158.step]; split; exact h.resolve f; exact ⟨h, Grows.refl _⟩
  | append ts =>
    simp only [State158.step]
    split
    · rename_i hn
      have hp := (idle_iff h).mp hn
      have hb : Bounded s.db.log := fun y hy => by have := h.below y hy; omega
      have := append_wf ⟨h.wf, hb⟩ ts
      have hg := append_grows s.db.log ts
      refine ⟨⟨this.1, fun r => (h.reader r).grow hg, fun y hy => Nat.lt_succ_of_le (this.2 y hy), ?_, ?_, ?_,
        fun _ => rfl⟩, hg⟩ <;> simp [hp]
    · exact ⟨h, Grows.refl _⟩
  | remove t =>
    have hg := Grows.remove s.db.log t
    exact ⟨⟨h.wf, fun r => (h.reader r).grow hg, h.below, h.pending, h.apart, h.empty, h.idle⟩, hg⟩
  | snap r => exact ⟨⟨h.wf, readers_snap h.wf h.reader r, h.below, h.pending, h.apart, h.empty, h.idle⟩, Grows.refl _⟩
  | read r l => exact ⟨⟨h.wf, readers_read h.wf h.reader r l, h.below, h.pending, h.apart, h.empty, h.idle⟩, Grows.refl _⟩

/-- Every interleaving of #158's three transactions and the merged writer on
one instance keeps #158's invariant: positions and tuples unique, and every
row at or below a reader's bookmark served to it in order, unless removed. -/
theorem inv158_reach (es : List Event158) : Inv158 (({} : State158).run es) := by
  suffices ∀ s : State158, Inv158 s → Inv158 (s.run es) from
    this {} ⟨⟨List.nodup_nil, List.nodup_nil⟩, fun _ => ReaderInv.init, (fun _ h => nomatch h),
      (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ => rfl⟩
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun s h => ih _ (h.step e).1

/-- No late publication under #158 and the merged writer: a step adds no row
at or below `W`. -/
theorem step158_grows {s : State158} (h : Inv158 s) (e : Event158) : Grows s.db.log (s.step e).db.log :=
  (h.step e).2

/-- The switch: a state of the rolling upgrade with `N = W + 1` is one every
theorem of the merged protocol holds from. -/
theorem merged_switch {s : State158} (h : Inv158 s) (hn : s.db.next = s.db.log.mark + 1) : Inv s.merged :=
  ⟨h.wf, fun y hy => by have := h.below y hy; simp only [State158.merged]; omega, h.reader⟩

/-! ## Refinement of #158 -/

/-- The #158 state a merged state is: nothing pending, `N = W + 1`, and the
same log and readers. -/
def Sim (m : State) (o : State158) : Prop :=
  o.db = { next := m.db.mark + 1, pending := [], log := m.db } ∧ o.readers = m.readers

theorem State158.run_append (o : State158) (es es' : List Event158) : o.run (es ++ es') = (o.run es).run es' :=
  List.foldl_append

/-- One tuple of a merged append is #158's reserve, insert and complete, back
to back. -/
theorem push_refines {o : State158} {d : Db} (ho : o.db = { next := d.mark + 1, pending := [], log := d })
    (t : Nat) : ∃ es, (o.run es).db = { next := (d.push t).mark + 1, pending := [], log := d.push t } ∧
      (o.run es).readers = o.readers := by
  obtain ⟨db, readers⟩ := o
  cases ho
  by_cases hdup : ∃ x ∈ d.rows, x.tup = t
  · exact ⟨[], by simp [State158.run, Db.push, hdup], rfl⟩
  · refine ⟨[.reserve 1, .insert (d.mark + 1) [t], .complete (d.mark + 1)], ?_, ?_⟩ <;>
      simp [State158.run, State158.step, Db.push, hdup, Db158.resolve, watermark, placeRows]

theorem append_refines {o : State158} {d : Db} (ho : o.db = { next := d.mark + 1, pending := [], log := d })
    (ts : List Nat) : ∃ es, (o.run es).db = { next := (d.append ts).mark + 1, pending := [], log := d.append ts } ∧
      (o.run es).readers = o.readers := by
  induction ts generalizing o d with
  | nil => exact ⟨[], ho, rfl⟩
  | cons t ts ih =>
    obtain ⟨es₁, h₁, r₁⟩ := push_refines ho t
    obtain ⟨es₂, h₂, r₂⟩ := ih h₁
    exact ⟨es₁ ++ es₂, by rw [State158.run_append]; exact h₂, by rw [State158.run_append, r₂, r₁]⟩

theorem step_refines {m : State} {o : State158} (h : Sim m o) (e : Event) :
    ∃ es, Sim (m.step e) (o.run es) := by
  obtain ⟨hd, hr⟩ := h
  rcases step_shape m e with ⟨hr', ts, hd'⟩ | ⟨t, rfl⟩ | ⟨r, rfl⟩ | ⟨r, l, rfl⟩
  · obtain ⟨es, h₁, h₂⟩ := append_refines hd ts
    exact ⟨es, hd' ▸ h₁, by rw [hr', h₂, hr]⟩
  · exact ⟨[.remove t], by simp [State158.run, State158.step, State.step, hd], hr⟩
  · exact ⟨[.snap r], hd, by simp [State158.run, State158.step, State.step, hd, hr]⟩
  · exact ⟨[.read r l], hd, by simp [State158.run, State158.step, State.step, hd, hr]⟩

/-- Every interleaving of the merged protocol leaves its readers, every page
they were served and every bookmark they hold, exactly as some interleaving of
#158's three transactions does, with nothing pending and `N = W + 1`. One
way: #158 has interleavings the merged protocol does not. -/
theorem merged_refines (es : List Event) : ∃ es', Sim (({} : State).run es) (({} : State158).run es') := by
  suffices ∀ (m : State) (o : State158), Sim m o → ∃ es', Sim (m.run es) (o.run es') from
    this {} {} ⟨rfl, rfl⟩
  induction es with
  | nil => exact fun _ o h => ⟨[], h⟩
  | cons e es ih =>
    intro m o h
    obtain ⟨es₁, h₁⟩ := step_refines h e
    obtain ⟨es₂, h₂⟩ := ih _ _ h₁
    exact ⟨es₁ ++ es₂, by rw [State158.run_append]; exact h₂⟩

/-! ## Lock order -/

/-- Transactions that take their locks in one order never wait for one
another in a cycle: around a cycle, the lock each waits for would come before
itself. -/
theorem ordered_no_cycle (c : List Locks) (hne : c ≠ []) (hord : ∀ t ∈ c, t.Ordered)
    (hwait : ∀ i (h : i + 1 < c.length), c[i].WaitsFor c[i + 1])
    (hclose : (c.getLast hne).WaitsFor (c.head hne)) : False := by
  have hlt : ∀ {t u : Locks}, u ∈ c → t.WaitsFor u → t.waits < u.waits := fun hu hw => hord _ hu _ hw
  have hpos : 0 < c.length := List.length_pos_iff.mpr hne
  have up : ∀ i (h : i < c.length), c[0].waits ≤ c[i].waits := by
    intro i h
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih (by omega)) (hlt (List.getElem_mem _) (hwait i h)))
  have h₁ := up (c.length - 1) (by omega)
  have h₂ := hlt (List.head_mem hne) hclose
  rw [List.getLast_eq_getElem, List.head_eq_getElem] at h₂
  omega

end JinagaSpec.FeedLog
