import JinagaSpec.Proofs.FeedLog
import JinagaSpec.FeedLogCache

/-!
# The watermark cache is safe and live

Theorems about `CState.step` (`FeedLogCache.lean`), over every interleaving
of appends and evictions in several processes, removals, readers, cache
answers, database reads, invalidations, notification delays and listener
failures.

*Safety.* `stutters`: the log and its readers, after any interleaving with
the cache, are exactly what they are after the same interleaving without the
cache, with the reads the cache answered left out. A read the cache answers
changes nothing (`cached_read`), so the cache can delay a tuple, never skip
or repeat one, and every theorem of the log without the cache holds of the
log with it. Safety needs none of the invalidation protocol.

*Liveness.* The protocol bounds the delay. `done_fresh`: once a process's
save returns, its cache answers no bookmark below the mark its commits left,
whatever happens next. `deliver_fresh`: once a notification reaches a
process's listener, its cache answers no bookmark below the mark the
notifying commit left. `stale_in_flight`: the cache answers a bookmark
below the current mark only while a notification of the current mark is on
its way to the process. A read the cache does not answer reads the database.

*The entry.* `refill_mono`: within a generation, the entry's watermark never
falls. `offer_refused`: a read that began before an invalidation changes
nothing when it returns. `answers_le`: the cache answers only a bookmark of
its entry's generation at or past its entry.
-/
namespace JinagaSpec.FeedLog

theorem Bookmark.le_refl (a : Bookmark) : a ≤ a := .inr ⟨rfl, Nat.le_refl _⟩

theorem Bookmark.le_trans {a b c : Bookmark} : a ≤ b → b ≤ c → a ≤ c := by
  show (_ ∨ _) → (_ ∨ _) → (_ ∨ _); omega

/-- The committed mark never falls. -/
theorem Base.step_mark (b : Base) (e : CEvent) : b.inst.mark ≤ (b.step e).inst.mark := by
  cases e <;> simp only [Base.step, Base.readAt] <;> (try split) <;> (try split) <;>
    first
    | exact Bookmark.le_refl _
    | exact .inl (Nat.lt_succ_self _)
    | exact .inr ⟨rfl, (append_grows _ _).2.2.2⟩

/-! ## Safety -/

/-- A read the cache answers changes nothing. -/
theorem cached_read {s : CState} {p r limit : Nat} (h : (s.procs p).answers (s.base.readers r).bookmark) :
    s.step (.read p r limit) = s := by
  simp only [CState.step, h, ↓reduceIte]

/-- Every step changes the log and its readers as the log without the cache
does, or, a read the cache answers, not at all. -/
theorem step_base (s : CState) (e : CEvent) :
    (s.step e).base = s.base.step e ∨ ∃ p r limit, e = .read p r limit ∧ (s.step e).base = s.base := by
  cases e with
  | deliver p =>
    left; simp only [CState.step]; split <;> rfl
  | offer r =>
    left; simp only [CState.step]; split <;> rfl
  | read p r limit =>
    simp only [CState.step]; split
    · exact .inr ⟨p, r, limit, rfl, rfl⟩
    · exact .inl rfl
  | _ => exact .inl rfl

/-- The fundamental theorem of the cache: whatever the interleaving, the
log and every reader end exactly as they do without the cache, the reads
the cache answered left out. -/
theorem stutters (s : CState) (es : List CEvent) :
    ∃ es', Skips es es' ∧ (s.run es).base = s.base.run es' := by
  induction es generalizing s with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons e es ih =>
    obtain ⟨es', hs, he⟩ := ih (s.step e)
    rcases step_base s e with hb | ⟨p, r, limit, rfl, hb⟩
    · exact ⟨e :: es', .keep e hs, by rw [CState.run, List.foldl_cons, ← CState.run, he, hb]; rfl⟩
    · exact ⟨es', .skip p r limit hs, by rw [CState.run, List.foldl_cons, ← CState.run, he, hb]⟩

/-! ## The entry -/

/-- The cache answers only a bookmark of its entry's generation, at or past
the entry. -/
theorem answers_le {c : Proc} {b : Bookmark} (h : c.answers b) :
    ∃ e, c.entry = some e ∧ e.gen = b.gen ∧ e.pos ≤ b.pos := by
  simp only [Proc.answers, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h.2

theorem offer_shape (c : Proc) (t : Nat) (m : Bookmark) :
    (c.offer t m).live = c.live ∧ (c.offer t m).seq = c.seq ∧ (c.offer t m).queue = c.queue ∧
      (c.offer t m).floor = c.floor ∧
      ∀ e, (c.offer t m).entry = some e → c.entry = some e ∨ (e = m ∧ c.live = true ∧ t = c.seq) := by
  unfold Proc.offer
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨rfl, rfl, rfl, rfl, fun e he => ?_⟩
    simp only [Option.some.injEq] at he
    split at he
    · split at he
      · exact .inl (by subst he; assumption)
      · exact .inr ⟨he.symm, h⟩
    · exact .inr ⟨he.symm, h⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun e he => .inl he⟩

/-- A read that began before an invalidation (its token is not the process's
count) changes nothing when it offers what it read. -/
theorem offer_refused {c : Proc} {t : Nat} (ht : t ≠ c.seq) (m : Bookmark) : c.offer t m = c := by
  simp [Proc.offer, ht]

/-- What a step does to one process: it keeps its entry and floor (a
commit's notification changes only its queue), or drops its entry and keeps
its floor or moves it to the committed mark (an invalidation), or takes an
offer. -/
theorem proc_step (s : CState) (e : CEvent) (p : Nat) :
    let c := s.procs p; let c' := (s.step e).procs p
    (c'.entry = c.entry ∧ c'.floor = c.floor) ∨ (c'.entry = none ∧ (c'.floor = c.floor ∨ c'.floor = s.cur)) ∨
      ∃ t m, c' = c.offer t m := by
  have set : ∀ q (c : Proc), (c.entry = none ∧ (c.floor = (s.procs q).floor ∨ c.floor = s.cur)) →
      let c' := setAt s.procs q c p
      (c'.entry = (s.procs p).entry ∧ c'.floor = (s.procs p).floor) ∨
        (c'.entry = none ∧ (c'.floor = (s.procs p).floor ∨ c'.floor = s.cur)) := by
    intro q c hc; unfold setAt; split
    · subst q; exact .inr hc
    · exact .inl ⟨rfl, rfl⟩
  have offer : ∀ q t m, let c' := setAt s.procs q ((s.procs q).offer t m) p
      (c'.entry = (s.procs p).entry ∧ c'.floor = (s.procs p).floor) ∨ ∃ t m, c' = (s.procs p).offer t m := by
    intro q t m; unfold setAt; split
    · subst q; exact .inr ⟨t, m, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  cases e with
  | commit _ | evict _ =>
    left; simp only [CState.step, CState.commits]; split
    · exact ⟨rfl, rfl⟩
    · dsimp only; split <;> exact ⟨rfl, rfl⟩
  | done q => exact (set q _ ⟨rfl, .inr rfl⟩).imp_right .inl
  | listen q | deaf q => refine (set q _ ⟨?_, .inl ?_⟩).imp_right .inl <;> rfl
  | deliver q =>
    simp only [CState.step]; split
    · exact .inl ⟨rfl, rfl⟩
    · exact (set q _ ⟨rfl, .inr rfl⟩).imp_right .inl
  | offer r =>
    simp only [CState.step]; split
    · exact (offer _ _ _).imp_right .inr
    · exact .inl ⟨rfl, rfl⟩
  | read q r limit =>
    simp only [CState.step]; split
    · exact .inl ⟨rfl, rfl⟩
    · exact (offer _ _ _).imp_right .inr
  | _ => exact .inl ⟨rfl, rfl⟩

/-- Within a generation, the entry's watermark never falls: an offer of a
lower one keeps the entry, and every other step keeps it or drops it. -/
theorem refill_mono (s : CState) (e : CEvent) {p : Nat} {a a' : Bookmark}
    (ha : (s.procs p).entry = some a) (ha' : ((s.step e).procs p).entry = some a') (hg : a.gen = a'.gen) :
    a.pos ≤ a'.pos := by
  rcases proc_step s e p with ⟨h, -⟩ | ⟨h, -⟩ | ⟨t, m, h⟩
  · rw [h, ha] at ha'; cases ha'; exact Nat.le_refl _
  · rw [h] at ha'; cases ha'
  · -- The offer keeps `a`, or takes `m`, which is lower only in another generation.
    rw [h] at ha'
    unfold Proc.offer at ha'
    split at ha'
    · simp only [ha, Option.some.injEq] at ha'
      split at ha'
      · exact ha' ▸ Nat.le_refl _
      · rename_i hn
        subst ha'
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_le] at hn
        exact Nat.le_of_lt (hn hg)
    · rw [ha] at ha'; cases ha'; exact Nat.le_refl _

/-! ## Liveness -/

/-- What every reached state satisfies: each process's floor, its latest
invalidation's mark, is committed, and so is every notification on its way;
an entry is at or past the floor, and is the current mark unless the current
mark's notification is on its way; and a read whose token is still the
process's count read at or past the floor, the current mark unless its
notification is on its way. -/
structure CInv (s : CState) : Prop where
  floor : ∀ p, (s.procs p).floor ≤ s.cur
  queue : ∀ p, ∀ n ∈ (s.procs p).queue, n ≤ s.cur
  entry : ∀ p e, (s.procs p).entry = some e → (s.procs p).live = true ∧ (s.procs p).floor ≤ e ∧
    (e = s.cur ∨ (s.procs p).queue.getLast? = some s.cur)
  token : ∀ r q, s.pending r = some q → q.seq ≤ (s.procs q.proc).seq
  read : ∀ r q m, s.pending r = some q → q.read = some m → q.seq = (s.procs q.proc).seq →
    (s.procs q.proc).floor ≤ m ∧
      ((s.procs q.proc).live = true → m = s.cur ∨ (s.procs q.proc).queue.getLast? = some s.cur)

theorem CInv.init : CInv {} where
  floor _ := Bookmark.le_refl _
  queue _ _ h := by cases h
  entry _ _ h := by cases h
  token _ _ h := by cases h
  read _ _ _ h := by cases h

/-- A step of the log that leaves the committed mark keeps the invariant. -/
theorem CInv.base {s : CState} (h : CInv s) {b : Base} (hb : b.inst.mark = s.cur) : CInv { s with base := b } := by
  have hc : ({ s with base := b } : CState).cur = s.cur := hb
  refine ⟨?_, ?_, ?_, h.token, ?_⟩ <;> rw [hc]
  · exact h.floor
  · exact h.queue
  · exact h.entry
  · exact h.read

/-- A step that changes one process, leaves the committed mark, and closes
reads, keeps the invariant if the process keeps its part of it. -/
theorem CInv.set {s : CState} (h : CInv s) {b : Base} {pending : Nat → Option Pending} {p : Nat} {c : Proc}
    (hb : b.inst.mark = s.cur) (hpend : ∀ r q, pending r = some q → s.pending r = some q)
    (floor : c.floor ≤ s.cur) (queue : ∀ n ∈ c.queue, n ≤ s.cur)
    (entry : ∀ e, c.entry = some e → c.live = true ∧ c.floor ≤ e ∧ (e = s.cur ∨ c.queue.getLast? = some s.cur))
    (seq : (s.procs p).seq ≤ c.seq)
    (read : ∀ r q m, s.pending r = some q → q.proc = p → q.read = some m → q.seq = c.seq →
      c.floor ≤ m ∧ (c.live = true → m = s.cur ∨ c.queue.getLast? = some s.cur)) :
    CInv { base := b, procs := setAt s.procs p c, pending := pending } := by
  have hc : ({ base := b, procs := setAt s.procs p c, pending := pending } : CState).cur = s.cur := hb
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun r q hq => ?_, fun r q m hq => ?_⟩ <;> (try rw [hc]) <;>
    dsimp only <;> unfold setAt
  · split
    · exact floor
    · exact h.floor q
  · split
    · exact queue
    · exact h.queue q
  · split
    · exact entry
    · exact h.entry q
  · have := h.token r q (hpend r q hq)
    split
    · rename_i hp; rw [hp] at this; exact Nat.le_trans this seq
    · exact this
  · split
    · exact read r q m (hpend r q hq) (by assumption)
    · exact h.read r q m (hpend r q hq)

/-- A commit keeps the invariant: the mark it leaves is sent to every
listening process. -/
theorem CInv.commits {s : CState} (h : CInv s) (e : CEvent) : CInv (s.commits e) := by
  simp only [CState.commits]
  split
  · rename_i he; exact h.base (by rw [he]; rfl)
  · have hm : s.cur ≤ (s.base.step e).inst.mark := Base.step_mark s.base e
    -- Each process keeps everything but its queue, which a listening one
    -- extends with the commit's mark.
    generalize hN : (s.base.step e).inst.mark = N at hm
    have shape : ∀ p, ∃ c : Proc, c.live = (s.procs p).live ∧ c.seq = (s.procs p).seq ∧
        c.entry = (s.procs p).entry ∧ c.floor = (s.procs p).floor ∧
        (c.queue = (s.procs p).queue ++ [N] ∨ (s.procs p).live = false ∧ c.queue = (s.procs p).queue) ∧
        (if (s.procs p).live = true then { s.procs p with queue := (s.procs p).queue ++ [N] } else s.procs p) = c := by
      intro p
      by_cases hl : (s.procs p).live = true
      · exact ⟨{ s.procs p with queue := (s.procs p).queue ++ [N] }, rfl, rfl, rfl, rfl, .inl rfl,
          by simp only [hl, ↓reduceIte]⟩
      · exact ⟨s.procs p, rfl, rfl, rfl, rfl, .inr ⟨by simpa using hl, rfl⟩, by simp only [hl]; rfl⟩
    have hc : ∀ x : CState, x.base = s.base.step e → x.cur = N := fun x hx => by rw [← hN, CState.cur, hx]
    refine ⟨fun p => ?_, fun p n hn => ?_, fun p e he => ?_, fun r q hq => ?_, fun r q m hq hm' hs => ?_⟩ <;>
      (try rw [hc _ rfl]) <;> dsimp only at *
    · obtain ⟨c, -, -, -, hf, -, hc⟩ := shape p
      rw [hc, hf]; exact Bookmark.le_trans (h.floor p) hm
    · obtain ⟨c, -, -, -, -, hq, hc⟩ := shape p
      rw [hc] at hn
      rcases hq with hq | ⟨-, hq⟩ <;> rw [hq] at hn
      · rcases List.mem_append.mp hn with hn | hn
        · exact Bookmark.le_trans (h.queue p n hn) hm
        · rw [List.mem_singleton.mp hn]; exact Bookmark.le_refl _
      · exact Bookmark.le_trans (h.queue p n hn) hm
    · obtain ⟨c, hl, -, hen, hf, hq, hc⟩ := shape p
      rw [hc] at he ⊢; rw [hen] at he
      have := h.entry p e he
      rw [hl, hf]
      rcases hq with hq | ⟨hl', -⟩
      · exact ⟨this.1, this.2.1, .inr (by simp [hq])⟩
      · rw [this.1] at hl'; cases hl'
    · obtain ⟨c, -, hs, -, -, -, hc⟩ := shape q.proc
      rw [hc, hs]; exact h.token r q hq
    · obtain ⟨c, hl, hs', -, hf, hq', hc⟩ := shape q.proc
      rw [hc] at hs ⊢; rw [hs'] at hs
      have := h.read r q m hq hm' hs
      rw [hl, hf]
      rcases hq' with hq' | ⟨hl', -⟩
      · exact ⟨this.1, fun _ => .inr (by simp [hq'])⟩
      · exact ⟨this.1, fun h => by rw [hl'] at h; cases h⟩

/-- An offer keeps the invariant if the read offering is fresh: at or past
the floor, and the current mark unless its notification is on its way. -/
theorem CInv.offer {s : CState} (h : CInv s) {b : Base} {pending : Nat → Option Pending} {p t : Nat}
    {m : Bookmark} (hb : b.inst.mark = s.cur) (hpend : ∀ r q, pending r = some q → s.pending r = some q)
    (hm : (s.procs p).live = true → t = (s.procs p).seq →
      (s.procs p).floor ≤ m ∧ (m = s.cur ∨ (s.procs p).queue.getLast? = some s.cur)) :
    CInv { base := b, procs := setAt s.procs p ((s.procs p).offer t m), pending := pending } := by
  obtain ⟨hl, hs, hq, hf, he⟩ := offer_shape (s.procs p) t m
  refine h.set hb hpend (hf ▸ h.floor p) (hq ▸ h.queue p) (fun e he' => ?_) (Nat.le_of_eq hs.symm)
    (fun r q m' hr hp hm' hs' => ?_) <;> rw [hl, hf, hq]
  · rcases he e he' with he' | ⟨rfl, hl', ht⟩
    · exact h.entry p e he'
    · exact ⟨hl', hm hl' ht⟩
  · rw [hs] at hs'; exact hp ▸ h.read r q m' hr hm' (hp ▸ hs')

theorem CInv.step {s : CState} (h : CInv s) (e : CEvent) : CInv (s.step e) := by
  -- An invalidation of `p`: its count moves past every open token's.
  have inval : ∀ p (c : Proc), (s.procs p).seq + 1 = c.seq → c.entry = none → c.floor ≤ s.cur →
      (∀ n ∈ c.queue, n ≤ s.cur) → CInv { s with procs := setAt s.procs p c } := by
    intro p c hs he hf hq
    refine h.set rfl (fun _ _ h => h) hf hq (by simp [he]) (by omega) fun r q m hr hp _ hq' => ?_
    have := h.token r q hr
    rw [hp] at this
    omega
  cases e with
  | begin q ts =>
    refine h.base ?_; simp only [Base.step]; split <;> rfl
  | abort q =>
    refine h.base ?_; simp only [Base.step]; split <;> rfl
  | remove t => exact h.base rfl
  | commit _ | evict _ => exact h.commits _
  | done p => exact inval p _ rfl rfl (Bookmark.le_refl _) (h.queue p)
  | deliver p =>
    simp only [CState.step]
    split
    · exact h
    · rename_i n q hq
      exact inval p _ rfl rfl (Bookmark.le_refl _) fun m hm => h.queue p m (hq ▸ List.mem_cons_of_mem n hm)
  | listen p | deaf p => exact inval p _ rfl rfl (h.floor p) fun _ h => nomatch h
  | token p r =>
    refine ⟨h.floor, h.queue, h.entry, fun r' q hq => ?_, fun r' q m hq hm => ?_⟩ <;>
      simp only [CState.step, setAt] at hq <;> split at hq
    · cases hq; exact Nat.le_refl _
    · exact h.token r' q hq
    · cases hq; cases hm
    · exact h.read r' q m hq hm
  | stmt r limit =>
    have hc : (s.step (.stmt r limit)).cur = s.cur := rfl
    refine ⟨?_, ?_, ?_, fun r' q hq => ?_, fun r' q m hq hm => ?_⟩ <;> (try rw [hc])
    · exact h.floor
    · exact h.queue
    · exact h.entry
    all_goals simp only [CState.step, setAt] at hq; split at hq
    · cases hx : s.pending r with
      | none => rw [hx] at hq; cases hq
      | some x => rw [hx] at hq; cases hq; exact h.token r x hx
    · exact h.token r' q hq
    · cases hx : s.pending r with
      | none => rw [hx] at hq; cases hq
      | some x =>
        rw [hx] at hq; cases hq; cases hm
        exact fun _ => ⟨h.floor x.proc, fun _ => .inl rfl⟩
    · exact h.read r' q m hq hm
  | offer r =>
    simp only [CState.step]
    split
    · rename_i p t m hr
      refine h.offer rfl (fun r' q hq => ?_) fun hl ht => ?_
      · simp only [setAt] at hq; split at hq
        · cases hq
        · exact hq
      · have := h.read r _ m hr rfl ht
        exact ⟨this.1, this.2 hl⟩
    · exact h
  | read p r limit =>
    simp only [CState.step]
    split
    · exact h
    · exact h.offer rfl (fun _ _ h => h) fun _ _ => ⟨h.floor p, .inl rfl⟩

theorem CInv.run {s : CState} (h : CInv s) (es : List CEvent) : CInv (s.run es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (h.step e)

theorem creach_inv {s : CState} (h : CReach s) : CInv s := by
  obtain ⟨es, rfl⟩ := h
  exact CInv.init.run es

/-- A process's floor never falls. -/
theorem floor_mono {s : CState} (h : CInv s) (e : CEvent) (p : Nat) :
    (s.procs p).floor ≤ ((s.step e).procs p).floor := by
  rcases proc_step s e p with ⟨-, h'⟩ | ⟨-, h' | h'⟩ | ⟨t, m, h'⟩ <;> rw [h']
  · exact Bookmark.le_refl _
  · exact Bookmark.le_refl _
  · exact h.floor p
  · rw [(offer_shape _ t m).2.2.2.1]; exact Bookmark.le_refl _

theorem floor_mono_run {s : CState} (h : CInv s) (es : List CEvent) (p : Nat) :
    (s.procs p).floor ≤ ((s.run es).procs p).floor := by
  induction es generalizing s with
  | nil => exact Bookmark.le_refl _
  | cons e es ih => exact Bookmark.le_trans (floor_mono h e p) (ih (h.step e))

/-- The cache answers only bookmarks at or past its floor. -/
theorem answers_floor {s : CState} (h : CInv s) {p : Nat} {b : Bookmark} (hb : (s.procs p).answers b) :
    (s.procs p).floor ≤ b := by
  obtain ⟨e, he, hg, hp⟩ := answers_le hb
  exact Bookmark.le_trans (h.entry p e he).2.1 (.inr ⟨hg, hp⟩)

/-- Once process `p`'s save returns, its cache answers no bookmark below the
mark its commits left, whatever happens next: a reader that has not passed
every position they published reads the database. -/
theorem done_fresh {s : CState} (h : CReach s) (p : Nat) (es : List CEvent) {b : Bookmark}
    (hb : (((s.step (.done p)).run es).procs p).answers b) : s.cur ≤ b := by
  have h' := (creach_inv h).step (.done p)
  have hf : ((s.step (.done p)).procs p).floor = s.cur := by simp [CState.step, setAt, Proc.invalidate]
  exact Bookmark.le_trans (hf ▸ floor_mono_run h' es p) (answers_floor (h'.run es) hb)

/-- Once a notification reaches process `p`'s listener, its cache answers no
bookmark below the mark the notifying commit left, whatever happens next. -/
theorem deliver_fresh {s : CState} (h : CReach s) {p : Nat} {n : Bookmark} {q : List Bookmark}
    (hq : (s.procs p).queue = n :: q) (es : List CEvent) {b : Bookmark}
    (hb : (((s.step (.deliver p)).run es).procs p).answers b) : n ≤ b := by
  have hi := creach_inv h
  have h' := hi.step (.deliver p)
  have hf : ((s.step (.deliver p)).procs p).floor = s.cur := by simp [CState.step, hq, setAt, Proc.invalidate]
  exact Bookmark.le_trans (hi.queue p n (hq ▸ List.mem_cons_self ..))
    (Bookmark.le_trans (hf ▸ floor_mono_run h' es p) (answers_floor (h'.run es) hb))

/-- The cache answers a bookmark below the current mark only while a
notification of the current mark is on its way to the process. A
notification lost, as while the listener is down, would leave it stale with
none on its way. -/
theorem stale_in_flight {s : CState} (h : CReach s) {p : Nat} {b : Bookmark} (hb : (s.procs p).answers b) :
    s.cur ≤ b ∨ (s.procs p).queue.getLast? = some s.cur := by
  obtain ⟨e, he, hg, hp⟩ := answers_le hb
  rcases ((creach_inv h).entry p e he).2.2 with rfl | hl
  · exact .inl (.inr ⟨hg, hp⟩)
  · exact .inr hl

end JinagaSpec.FeedLog
