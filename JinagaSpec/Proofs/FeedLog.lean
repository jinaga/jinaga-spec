import JinagaSpec.FeedLog

/-!
# The merged feed-log append is safe (jinaga-spec#158)

Theorems about `State.step` (`FeedLog.lean`), over every interleaving of
writers, removals and readers, organized as #158's comment asks.

*Safety.* `reach_dense`: the positions of the log are `1 … W` in commit order,
so allocation is unique and monotonic and a rollback leaves no gap.
`run_mark_mono`: `W` never decreases. `no_late_publication`: once `W` has
reached a position, no row ever appears at or below it. `reach_caught`: every
row at or below a reader's bookmark has been served to it, unless removed.
`reach_got_sorted` and `reach_tup_nodup`: no row is served twice, and no tuple
holds two rows. `page_not_removed` and `remove_stable`: a removal is recorded
whatever the order, changes no position, and a page never serves a tuple
removed in its snapshot.

*Liveness.* `committed_visible`: a row is at or below `W` as soon as it
commits; nothing pending holds it back. `delivered`: a reader that keeps
reading receives every committed row, unless removed, whatever the
interleaving.

*Concurrency.* `merged_refines`: every interleaving of the merged protocol
leaves the readers exactly as some interleaving of #158's three transactions
does. `ordered_no_cycle`: transactions that lock in one order never wait for
one another in a cycle.
-/
namespace JinagaSpec.FeedLog

/-! ## The committed log -/

/-- The positions of the log are `1 … W`, in commit order, with no gap. -/
def Dense (d : Db) : Prop := d.rows.map (·.pos) = List.range' 1 d.mark

/-- `d'` extends `d`: its rows begin with `d`'s, and it removes at least as much. -/
def Grows (d d' : Db) : Prop := d.rows <+: d'.rows ∧ d.removed ⊆ d'.removed

theorem Grows.refl (d : Db) : Grows d d := ⟨List.prefix_refl _, List.Subset.refl _⟩

theorem Grows.trans {d₁ d₂ d₃ : Db} (h₁ : Grows d₁ d₂) (h₂ : Grows d₂ d₃) : Grows d₁ d₃ :=
  ⟨h₁.1.trans h₂.1, List.Subset.trans h₁.2 h₂.2⟩

theorem Dense.length {d : Db} (h : Dense d) : d.rows.length = d.mark := by
  simpa using congrArg List.length h

theorem Dense.pos {d : Db} (h : Dense d) {y : Row} (hy : y ∈ d.rows) : 1 ≤ y.pos ∧ y.pos ≤ d.mark := by
  have : y.pos ∈ List.range' 1 d.mark := h ▸ List.mem_map_of_mem hy
  rw [List.mem_range'_1] at this; omega

theorem Dense.sorted {d : Db} (h : Dense d) : d.rows.Pairwise (fun a b => a.pos < b.pos) :=
  List.pairwise_map.mp (h ▸ List.pairwise_lt_range' 1)

theorem Dense.mark_le {v d : Db} (hv : Dense v) (hd : Dense d) (hp : v.rows <+: d.rows) : v.mark ≤ d.mark :=
  hv.length ▸ hd.length ▸ hp.length_le

/-- A row of a log that extends a dense `v`, at or below `v`'s watermark, is
one of `v`'s rows. -/
theorem Dense.frozen {v d : Db} (hv : Dense v) (hd : Dense d) (hp : v.rows <+: d.rows)
    {y : Row} (hy : y ∈ d.rows) (hle : y.pos ≤ v.mark) : y ∈ v.rows := by
  obtain ⟨t, ht⟩ := hp
  have hm : d.mark = v.mark + t.length := by rw [← hd.length, ← hv.length, ← ht, List.length_append]
  have e : t.map (·.pos) = List.range' (1 + 1 * v.mark) t.length :=
    List.append_cancel_left (as := List.range' 1 v.mark) <| by
      rw [List.range'_append, ← hm, ← hd, ← hv, ← ht, List.map_append]
  rcases List.mem_append.mp (ht ▸ hy) with h | h
  · exact h
  · have := e ▸ List.mem_map_of_mem (f := Row.pos) h
    rw [List.mem_range'_1] at this; omega

theorem push_dense {d : Db} (h : Dense d) (t : Nat) : Dense (d.push t) := by
  unfold Db.push; split
  · exact h
  · unfold Dense at h ⊢
    rw [List.map_append, h, List.range'_concat]
    simp; omega

theorem push_nodup {d : Db} (h : (d.rows.map (·.tup)).Nodup) (t : Nat) : ((d.push t).rows.map (·.tup)).Nodup := by
  unfold Db.push; split
  · exact h
  · rename_i hn
    simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at hn
    simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, h, true_and]
    simpa using hn

theorem push_grows (d : Db) (t : Nat) : Grows d (d.push t) := by
  unfold Db.push; split
  · exact Grows.refl d
  · exact ⟨List.prefix_append _ _, List.Subset.refl _⟩

theorem push_mark (d : Db) (t : Nat) : d.mark ≤ (d.push t).mark := by
  unfold Db.push; split <;> simp

/-- What every step of an append keeps, the append keeps. -/
theorem append_induct (P : Db → Prop) (hp : ∀ d t, P d → P (d.push t)) {d : Db} (h : P d) (ts : List Nat) :
    P (d.append ts) := by
  induction ts generalizing d with
  | nil => exact h
  | cons t ts ih => exact ih (hp d t h)

theorem append_grows (d : Db) (ts : List Nat) : Grows d (d.append ts) :=
  append_induct (Grows d) (fun _ t h => h.trans (push_grows _ t)) (Grows.refl d) ts

/-! ## A page -/

theorem mem_visible {v : Db} {b : Nat} {y : Row} :
    y ∈ v.visible b ↔ y ∈ v.rows ∧ b < y.pos ∧ y.pos ≤ v.mark ∧ y.tup ∉ v.removed := by
  simp [Db.visible, and_assoc]

/-- What a page is, read from a dense log `v` after bookmark `b ≤ W`. -/
structure PageSpec (v : Db) (b limit : Nat) (p : List Row) (b' : Nat) : Prop where
  mono : b ≤ b'
  le : b' ≤ v.mark
  mem : ∀ y ∈ p, y ∈ v.rows ∧ b < y.pos ∧ y.pos ≤ b' ∧ y.tup ∉ v.removed
  sorted : p.Pairwise (fun a b => a.pos < b.pos)
  /-- Nothing between the two bookmarks is left out, unless removed. -/
  full : ∀ y ∈ v.rows, b < y.pos → y.pos ≤ b' → y ∈ p ∨ y.tup ∈ v.removed
  /-- A read of at least one row moves the bookmark, or exhausts the log. -/
  progress : 0 < limit → b < b' ∨ b' = v.mark

theorem page_spec {v : Db} (hv : Dense v) {b : Nat} (hb : b ≤ v.mark) (limit : Nat) :
    PageSpec v b limit (v.page b limit).1 (v.page b limit).2 := by
  have hs : (v.visible b).Pairwise (fun a b => a.pos < b.pos) := hv.sorted.filter _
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
  snap : ∀ v, rd.snap = some v → Dense v ∧ Grows v d ∧ rd.bookmark ≤ v.mark
  /-- Every row at or below the bookmark has been served, unless removed. -/
  caught : ∀ y ∈ d.rows, y.pos ≤ rd.bookmark → y ∈ rd.got ∨ y.tup ∈ d.removed
  got : ∀ y ∈ rd.got, y ∈ d.rows ∧ y.pos ≤ rd.bookmark
  sorted : rd.got.Pairwise (fun a b => a.pos < b.pos)

theorem ReaderInv.grow {d d' : Db} {rd : Reader} (hd : Dense d) (hd' : Dense d') (hg : Grows d d')
    (h : ReaderInv d rd) : ReaderInv d' rd where
  le := Nat.le_trans h.le (hd.mark_le hd' hg.1)
  snap v hv := let ⟨a, b, c⟩ := h.snap v hv; ⟨a, b.trans hg, c⟩
  caught y hy hle := (h.caught y (hd.frozen hd' hg.1 hy (Nat.le_trans hle h.le)) hle).imp id (hg.2 ·)
  got y hy := let ⟨a, b⟩ := h.got y hy; ⟨hg.1.subset a, b⟩
  sorted := h.sorted

theorem ReaderInv.read {d : Db} {rd : Reader} (hd : Dense d) (h : ReaderInv d rd) (limit : Nat) :
    ReaderInv d (rd.read d limit) := by
  obtain ⟨hv, ⟨hp, hr⟩, hb⟩ : Dense (rd.snap.getD d) ∧ Grows (rd.snap.getD d) d ∧ rd.bookmark ≤ (rd.snap.getD d).mark := by
    cases hs : rd.snap with
    | none => exact ⟨hd, Grows.refl d, h.le⟩
    | some v => exact h.snap v hs
  have q := page_spec hv hb limit
  refine ⟨Nat.le_trans q.le (hv.mark_le hd hp), (fun _ h => nomatch h), fun y hy hle => ?_, fun y hy => ?_, ?_⟩
  · simp only [Reader.read, Reader.page, List.mem_append]
    by_cases hb' : y.pos ≤ rd.bookmark
    · exact (h.caught y hy hb').imp .inl id
    · exact ((q.full y (hv.frozen hd hp hy (Nat.le_trans hle q.le)) (by omega) hle).imp .inr (hr ·))
  · simp only [Reader.read, Reader.page, List.mem_append] at hy ⊢
    rcases hy with hy | hy
    · exact ⟨(h.got y hy).1, Nat.le_trans (h.got y hy).2 q.mono⟩
    · exact ⟨hp.subset (q.mem y hy).1, (q.mem y hy).2.2.1⟩
  · simp only [Reader.read, Reader.page]
    exact List.pairwise_append.mpr ⟨h.sorted, q.sorted, fun a ha c hc =>
      Nat.lt_of_le_of_lt (h.got a ha).2 (q.mem c hc).2.1⟩

/-! ## The invariant -/

structure Inv (s : State) : Prop where
  dense : Dense s.db
  nodup : (s.db.rows.map (·.tup)).Nodup
  reader : ∀ r, ReaderInv s.db (s.readers r)

theorem readers_setReader (s : State) (r q : Nat) (rd : Reader) :
    (s.setReader r rd).readers q = if q = r then rd else s.readers q := rfl

theorem Inv.step {s : State} (h : Inv s) (e : Event) : Inv (s.step e) := by
  cases e with
  | begin w ts => simp only [State.step]; split <;> exact ⟨h.dense, h.nodup, h.reader⟩
  | commit w =>
    simp only [State.step]
    split
    · split
      · rename_i ts _ _
        have hd := append_induct Dense (fun _ t h => push_dense h t) h.dense ts
        exact ⟨hd, append_induct (fun d => (d.rows.map (·.tup)).Nodup) (fun _ t h => push_nodup h t) h.nodup ts,
          fun r => (h.reader r).grow h.dense hd (append_grows _ _)⟩
      · exact h
    · exact h
  | abort w => simp only [State.step]; split <;> exact ⟨h.dense, h.nodup, h.reader⟩
  | remove t =>
    exact ⟨h.dense, h.nodup, fun r => (h.reader r).grow h.dense h.dense
      ⟨List.prefix_refl _, List.subset_cons_self _ _⟩⟩
  | snap r =>
    refine ⟨h.dense, h.nodup, fun q => ?_⟩
    simp only [State.step, readers_setReader]
    split
    · subst q
      have hr := h.reader r
      exact { hr with snap := fun v hv => by cases hv; exact ⟨h.dense, Grows.refl _, hr.le⟩ }
    · exact h.reader q
  | read r limit =>
    refine ⟨h.dense, h.nodup, fun q => ?_⟩
    simp only [State.step, readers_setReader]
    split
    · subst q; exact (h.reader r).read h.dense limit
    · exact h.reader q

theorem Inv.run {s : State} (h : Inv s) (es : List Event) : Inv (s.run es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (h.step e)

theorem reach_inv {s : State} (h : Reach s) : Inv s := by
  obtain ⟨es, rfl⟩ := h
  exact Inv.run (s := {}) ⟨rfl, List.nodup_nil, fun _ => ⟨Nat.le_refl _, (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun _ h => nomatch h), List.Pairwise.nil⟩⟩ es

theorem Reach.run {s : State} (h : Reach s) (es : List Event) : Reach (s.run es) := by
  obtain ⟨es₀, rfl⟩ := h
  exact ⟨es₀ ++ es, by simp [State.run, List.foldl_append]⟩

/-! ## Safety -/

/-- Positions are allocated `1, 2, …` in commit order: unique, increasing,
and with no gap, rollbacks included. `W` is the last of them. -/
theorem reach_dense {s : State} (h : Reach s) : s.db.rows.map (·.pos) = List.range' 1 s.db.mark :=
  (reach_inv h).dense

/-- No tuple holds two positions (the unique key). -/
theorem reach_tup_nodup {s : State} (h : Reach s) : (s.db.rows.map (·.tup)).Nodup :=
  (reach_inv h).nodup

theorem step_grows (s : State) (e : Event) : Grows s.db (s.step e).db ∧ s.db.mark ≤ (s.step e).db.mark := by
  cases e with
  | commit w =>
    simp only [State.step]
    split
    · split
      · exact ⟨append_grows _ _, append_induct (s.db.mark ≤ ·.mark) (fun _ t h => Nat.le_trans h (push_mark _ t)) (Nat.le_refl _) _⟩
      · exact ⟨Grows.refl _, Nat.le_refl _⟩
    · exact ⟨Grows.refl _, Nat.le_refl _⟩
  | begin w ts => simp only [State.step]; split <;> exact ⟨Grows.refl _, Nat.le_refl _⟩
  | abort w => simp only [State.step]; split <;> exact ⟨Grows.refl _, Nat.le_refl _⟩
  | remove t => exact ⟨⟨List.prefix_refl _, List.subset_cons_self _ _⟩, Nat.le_refl _⟩
  | snap r => exact ⟨Grows.refl _, Nat.le_refl _⟩
  | read r limit => exact ⟨Grows.refl _, Nat.le_refl _⟩

theorem run_grows (s : State) (es : List Event) : Grows s.db (s.run es).db ∧ s.db.mark ≤ (s.run es).db.mark := by
  induction es generalizing s with
  | nil => exact ⟨Grows.refl _, Nat.le_refl _⟩
  | cons e es ih =>
    have h₁ := step_grows s e
    have h₂ := ih (s.step e)
    exact ⟨h₁.1.trans h₂.1, Nat.le_trans h₁.2 h₂.2⟩

/-- The watermark never decreases. -/
theorem run_mark_mono (s : State) (es : List Event) : s.db.mark ≤ (s.run es).db.mark :=
  (run_grows s es).2

/-- Once `W` has reached a position, no row ever appears at or below it. -/
theorem no_late_publication {s : State} (h : Reach s) (es : List Event) :
    ∀ y ∈ (s.run es).db.rows, y.pos ≤ s.db.mark → y ∈ s.db.rows :=
  fun _ hy hle => (reach_inv h).dense.frozen (reach_inv (h.run es)).dense (run_grows s es).1.1 hy hle

/-- Every row at or below a reader's bookmark has been served to it, unless
it was removed. -/
theorem reach_caught {s : State} (h : Reach s) (r : Nat) :
    ∀ y ∈ s.db.rows, y.pos ≤ (s.readers r).bookmark → y ∈ (s.readers r).got ∨ y.tup ∈ s.db.removed :=
  ((reach_inv h).reader r).caught

/-- A reader is served rows in increasing position, so none twice. -/
theorem reach_got_sorted {s : State} (h : Reach s) (r : Nat) :
    (s.readers r).got.Pairwise (fun a b => a.pos < b.pos) :=
  ((reach_inv h).reader r).sorted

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
theorem committed_visible {s : State} (h : Reach s) {y : Row} (hy : y ∈ s.db.rows) : y.pos ≤ s.db.mark :=
  ((reach_inv h).dense.pos hy).2

/-- A read of reader `r` with a page of at least one row. -/
def Reads (r : Nat) : Event → Bool
  | .read q limit => q == r && 0 < limit
  | _ => false

/-- The fundamental theorem of #158: a reader that keeps reading receives
every committed row, unless it is removed, whatever the interleaving. Its
bookmark moves on every read until it passes the row, so `x.pos` reads
suffice. The reader's snapshot, if it holds one, must be taken after the row
committed. -/
theorem delivered {s : State} (h : Reach s) {x : Row} (hx : x ∈ s.db.rows) (r : Nat)
    (hv : ∀ v, (s.readers r).snap = some v → x ∈ v.rows) (es : List Event)
    (hk : x.pos - (s.readers r).bookmark ≤ (es.filter (Reads r)).length) :
    x ∈ ((s.run es).readers r).got ∨ x.tup ∈ (s.run es).db.removed := by
  induction es generalizing s with
  | nil => exact reach_caught h r x hx (by simp at hk; omega)
  | cons e es ih =>
    have hi := reach_inv h
    have hd := hi.dense
    -- What the step does to reader `r`: its bookmark does not move back, and a
    -- read of a row or more moves it past the row or one position on.
    have key : (s.readers r).bookmark ≤ ((s.step e).readers r).bookmark ∧
        (Reads r e → x.pos ≤ ((s.step e).readers r).bookmark ∨
          (s.readers r).bookmark < ((s.step e).readers r).bookmark) ∧
        (∀ v, ((s.step e).readers r).snap = some v → x ∈ v.rows) := by
      cases e with
      | snap q =>
        simp only [State.step, readers_setReader, Reads]
        split
        · subst q; exact ⟨Nat.le_refl _, nofun, fun v hv' => by cases hv'; exact hx⟩
        · exact ⟨Nat.le_refl _, nofun, hv⟩
      | read q limit =>
        simp only [State.step, readers_setReader]
        by_cases hq : r = q
        · subst q
          simp only [↓reduceIte, Reads, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
          have hr := hi.reader r
          obtain ⟨hvd, ⟨hp, _⟩, hb, hxv⟩ : Dense ((s.readers r).snap.getD s.db) ∧
              Grows ((s.readers r).snap.getD s.db) s.db ∧
              (s.readers r).bookmark ≤ ((s.readers r).snap.getD s.db).mark ∧
              x ∈ ((s.readers r).snap.getD s.db).rows := by
            cases hs : (s.readers r).snap with
            | none => exact ⟨hd, Grows.refl _, hr.le, hx⟩
            | some v => exact ⟨(hr.snap v hs).1, (hr.snap v hs).2.1, (hr.snap v hs).2.2, hv v hs⟩
          have q := page_spec hvd hb limit
          refine ⟨q.mono, fun hl => ?_, (fun _ h => nomatch h)⟩
          rcases q.progress hl with h | h
          · exact .inr h
          · exact .inl (by simp only [Reader.read, Reader.page]; rw [h]; exact (hvd.pos hxv).2)
        · simp only [hq, ↓reduceIte, Reads]
          exact ⟨Nat.le_refl _, fun hl => absurd (by simpa using hl : q = r ∧ _).1.symm hq, hv⟩
      | begin w ts => simp only [State.step]; split <;> exact ⟨Nat.le_refl _, nofun, hv⟩
      | commit w => simp only [State.step]; split <;> (try split) <;> exact ⟨Nat.le_refl _, nofun, hv⟩
      | abort w => simp only [State.step]; split <;> exact ⟨Nat.le_refl _, nofun, hv⟩
      | remove t => exact ⟨Nat.le_refl _, nofun, hv⟩
    refine ih (h.run [e]) ((step_grows s e).1.1.subset hx) key.2.2 ?_
    have hk' := hk
    rw [List.filter_cons] at hk'
    show _ ≤ _
    by_cases he : Reads r e = true
    · simp only [he, ↓reduceIte, List.length_cons] at hk'
      rcases key.2.1 he with h | h <;> omega
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hk'
      have := key.1
      omega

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
      simp [State158.run, State158.step, Db.push, hdup, Db158.resolve, watermark]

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
  cases e with
  | begin w ts => exact ⟨[], by simp only [State.step]; split <;> exact ⟨hd, hr⟩⟩
  | abort w => exact ⟨[], by simp only [State.step]; split <;> exact ⟨hd, hr⟩⟩
  | commit w =>
    simp only [State.step]
    split
    · split
      · rename_i ts _ _
        obtain ⟨es, h₁, h₂⟩ := append_refines hd ts
        exact ⟨es, h₁, h₂.trans hr⟩
      · exact ⟨[], hd, hr⟩
    · exact ⟨[], hd, hr⟩
  | remove t =>
    refine ⟨[.remove t], ?_, hr⟩
    simp [State158.run, State158.step, State.step, hd]
  | snap r =>
    refine ⟨[.snap r], ?_, ?_⟩
    · exact hd
    · simp [State158.run, State158.step, State158.setReader, State.step, State.setReader, hd, hr]
  | read r limit =>
    refine ⟨[.read r limit], ?_, ?_⟩
    · exact hd
    · simp [State158.run, State158.step, State158.setReader, State.step, State.setReader, hd, hr]

/-- Every interleaving of the merged protocol leaves its readers, every page
they were served and every bookmark they hold, exactly as some interleaving of
#158's three transactions does, with nothing pending and `N = W + 1`. So what
holds of every reader of #158 holds of every reader of the merged protocol. -/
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
