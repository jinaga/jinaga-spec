import JinagaSpec.Proofs.DependentUnit
import JinagaSpec.Proofs.Flat

/-!
# A root's purge conditions guarding its other conditions (jinaga-spec#165 T19)

`guardTrips` rewrites a unit's conditions so that each purge condition's
state is held by the other conditions on its match. This file proves what
the cut proofs need of it: it keeps each condition's level
(`guardTrips_snd`), it changes nothing without purge conditions
(`guardTrips_nil`), and it keeps the closure of the labels each condition
holds (`guard_closed`), which the page proof reads.
-/

namespace JinagaSpec

theorem guardTrips_snd (pg : List Name) (T : List Trip) : (guardTrips pg T).map (·.2) = T.map (·.2) := by
  rw [guardTrips, List.map_map]
  exact List.map_congr_left fun t _ => by dsimp only [Function.comp_def]; split <;> rfl

theorem guardTrips_nil (T : List Trip) : guardTrips [] T = T := by
  have ht : purgeTagsOf [] T = [] := by simp [purgeTagsOf, isPurgeLevel]
  have he : ∀ pr, guardExpand [] pr = pr := fun pr => by simp [guardExpand, guardHeld]
  rw [guardTrips, ht]
  conv => rhs; rw [← List.map_id T]
  exact List.map_congr_left fun t _ => by simp [isPurgeLevel, he, guardHeld]

theorem zip_trips (ms : List Match) : (holdersOf ms).zip (negativesOf ms) = unitTrips ms := by
  rw [holdersOf_eq, negativesOf_eq, List.zip_map']; simp

theorem negativesOf_guard (pg : List Name) (ms : List Match) :
    negativesOf ms = (guardTrips pg (unitTrips ms)).map (·.2) := by
  rw [guardTrips_snd, negativesOf_eq]

/-! ## The labels of a unit's conditions are told apart -/

/-- Of a list whose images are disjoint, two elements whose images meet are equal. -/
theorem eq_of_nodup_flatMap' {α β : Type} {f : α → List β} :
    ∀ {L : List α}, (L.flatMap f).Nodup → ∀ {a b : α} {x : β}, a ∈ L → b ∈ L → x ∈ f a → x ∈ f b → a = b
  | [], _, _, _, _, ha, _, _, _ => nomatch ha
  | c :: L, h, a, b, x, ha, hb, hxa, hxb => by
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.1 ha with e | ha' <;> rcases List.mem_cons.1 hb with e' | hb'
    · rw [e, e']
    · exact absurd rfl (h.2.2 _ (e ▸ hxa) _ (List.mem_flatMap.2 ⟨b, hb', hxb⟩))
    · exact absurd rfl (h.2.2 _ (e' ▸ hxb) _ (List.mem_flatMap.2 ⟨a, ha', hxa⟩))
    · exact eq_of_nodup_flatMap' h.2.1 ha' hb' hxa hxb

theorem nodup_of_flatMap {α β : Type} {f : α → List β} :
    ∀ {L : List α}, (L.flatMap f).Nodup → ∀ {a : α}, a ∈ L → (f a).Nodup
  | [], _, _, ha => nomatch ha
  | c :: L, h, a, ha => by
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact nodup_of_flatMap h.2.1 ha

/-- A match's label, then the labels of its negative conditions. -/
def unitScope (x : Match) : List Name := x.unknown.name :: x.negatives.flatMap declaredMatches

theorem scope_perm : ∀ F : List Match, (F.flatMap unitScope).Perm (names F ++ negativeLabels F)
  | [] => .refl _
  | x :: F => by
    have e : negativeLabels (x :: F) = x.negatives.flatMap declaredMatches ++ negativeLabels F := by
      simp [negativeLabels, List.flatMap_append]
    rw [List.flatMap_cons, e, names, List.map_cons, ← names]
    exact .cons _ (((scope_perm F).append_left _).trans (List.perm_append_comm_assoc _ _ _))

theorem scope_nodup {ms : List Match} (hnd : (declaredMatches ms).Nodup) : ((flatten ms).flatMap unitScope).Nodup :=
  (scope_perm _).nodup_iff.2 (nodup_of_count_le (flatten_declared ms) hnd)

theorem pairs_fst (ms : List Match) : (pairsM [] ms).map (·.1) = flatten ms := by
  obtain ⟨hl, hz⟩ := zip_priorMatches [] [] ms
  have h := congrArg (List.map Prod.fst) hz
  rw [List.map_fst_zip (by rw [hl]; exact Nat.le_refl _), List.map_map] at h
  exact h.symm

theorem mem_unitTrips {ms : List Match} {t : Trip} :
    t ∈ unitTrips ms ↔ ∃ p ∈ pairsM [] ms, ∃ ns ∈ p.1.negatives, t = ((p.1.unknown.name, p.2), ns) := by
  simp [unitTrips, eq_comm]

/-- Two conditions of a unit whose match's label or level's labels meet are
on the same match. -/
theorem trips_eq {ms : List Match} (hnd : (declaredMatches ms).Nodup) {t q : Trip}
    (ht : t ∈ unitTrips ms) (hq : q ∈ unitTrips ms) {x : Name}
    (hxt : x = t.1.1 ∨ x ∈ declaredMatches t.2) (hxq : x = q.1.1 ∨ x ∈ declaredMatches q.2) : t.1 = q.1 := by
  have hn : ((pairsM [] ms).flatMap fun p => unitScope p.1).Nodup := by
    rw [← List.flatMap_map, pairs_fst]; exact scope_nodup hnd
  obtain ⟨p, hp, ns, hns, rfl⟩ := mem_unitTrips.1 ht
  obtain ⟨p', hp', ns', hns', rfl⟩ := mem_unitTrips.1 hq
  have hin : ∀ {p : Match × List Name} {ns}, ns ∈ p.1.negatives → (x = p.1.unknown.name ∨ x ∈ declaredMatches ns) →
      x ∈ unitScope p.1 := fun hns h => by
    rcases h with rfl | h
    · exact .head _
    · exact .tail _ (List.mem_flatMap.2 ⟨_, hns, h⟩)
  rw [eq_of_nodup_flatMap' (f := fun p => unitScope p.1) hn hp hp' (hin hns hxt) (hin hns' hxq)]

/-- No condition of a unit declares the label of a match a condition is on. -/
theorem trips_apart {ms : List Match} (hnd : (declaredMatches ms).Nodup) {t q : Trip}
    (ht : t ∈ unitTrips ms) (hq : q ∈ unitTrips ms) : t.1.1 ∉ declaredMatches q.2 := fun h => by
  have e := trips_eq hnd ht hq (.inl rfl) (.inr h)
  obtain ⟨p, hp, ns, hns, rfl⟩ := mem_unitTrips.1 hq
  have hs := nodup_of_flatMap (scope_nodup hnd) (pairs_fst ms ▸ List.mem_map_of_mem hp : p.1 ∈ flatten ms)
  rw [unitScope, List.nodup_cons] at hs
  exact hs.1 (List.mem_flatMap.2 ⟨ns, hns, by simpa [e] using h⟩)

/-! ## The guard keeps the closure of what each condition holds -/

theorem purgeTag_mem {pg : List Name} {ns : List Match} (h : isPurgeLevel pg ns = true) :
    purgeTag ns ∈ declaredMatches ns := by
  cases ns with
  | nil => simp [isPurgeLevel] at h
  | cons n ns => cases n; simp [purgeTag, declaredMatches]

section
variable {pg : List Name} {T : List Trip}

theorem mem_purgeTagsOf {x c : Name} :
    (x, c) ∈ purgeTagsOf pg T ↔ ∃ r ∈ T, isPurgeLevel pg r.2 = true ∧ r.1.1 = x ∧ purgeTag r.2 = c := by
  simp only [purgeTagsOf, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    split at h
    · cases h; exact ⟨r, hr, by assumption, rfl, rfl⟩
    · cases h
  · rintro ⟨r, hr, hp, rfl, rfl⟩; exact ⟨r, hr, by simp [hp]⟩

theorem mem_guardHeld {tags : List (Name × Name)} {y c : Name} : c ∈ guardHeld tags y ↔ (y, c) ∈ tags := by
  simp only [guardHeld, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, c'⟩, h, e⟩
    split at e
    · cases e; rename_i hx; rw [← beq_iff_eq.1 hx]; exact h
    · cases e
  · intro h; exact ⟨(y, c), h, by simp⟩

theorem mem_guardExpand {tags : List (Name × Name)} {pr : List Name} {z : Name} :
    z ∈ guardExpand tags pr ↔ ∃ y ∈ pr, (∀ c ∈ tags, c.2 ≠ y) ∧ (z = y ∨ (y, z) ∈ tags) := by
  simp only [guardExpand, List.mem_flatMap, List.mem_filter, List.mem_cons, mem_guardHeld, Bool.not_eq_true',
    List.any_eq_false, beq_iff_eq]
  constructor
  · rintro ⟨y, ⟨hy, hn⟩, h⟩; exact ⟨y, hy, hn, h⟩
  · rintro ⟨y, hy, hn, h⟩; exact ⟨y, ⟨hy, hn⟩, h⟩

theorem guardExpand_mono {tags : List (Name × Name)} {pr pr' : List Name} (h : ∀ y ∈ pr, y ∈ pr') :
    ∀ z ∈ guardExpand tags pr, z ∈ guardExpand tags pr' := fun z hz => by
  obtain ⟨y, hy, hn, e⟩ := mem_guardExpand.1 hz
  exact mem_guardExpand.2 ⟨y, h y hy, hn, e⟩

/-- **The guard keeps the closure of what each condition holds**, given
`T`'s closure, conditions whose labels meet on one match, and no condition
declaring the label of a match one is on. -/
theorem guard_closed
    (hC : ∀ t ∈ T, ∀ q ∈ T, q.1.1 ∈ t.1.2 → ∀ y ∈ q.1.2, y ∈ t.1.2)
    (hE : ∀ t ∈ T, ∀ q ∈ T, ∀ x, (x = t.1.1 ∨ x ∈ declaredMatches t.2) → (x = q.1.1 ∨ x ∈ declaredMatches q.2) → t.1 = q.1)
    (hA : ∀ t ∈ T, ∀ q ∈ T, t.1.1 ∉ declaredMatches q.2) :
    ∀ t ∈ guardTrips pg T, ∀ q ∈ guardTrips pg T, q.1.1 ∈ t.1.2 → ∀ y ∈ q.1.2, y ∈ t.1.2 := by
  -- a tag is not the label of a match a condition is on
  have hK3 : ∀ r ∈ T, ∀ c ∈ purgeTagsOf pg T, c.2 ≠ r.1.1 := fun r hr c hc e => by
    obtain ⟨r', hr', hp, -, hc⟩ := mem_purgeTagsOf.1 (show (c.1, c.2) ∈ _ from hc)
    exact hA r hr r' hr' (e ▸ hc ▸ purgeTag_mem hp)
  -- a tag names one purge condition's match
  have hK4 : ∀ q ∈ T, isPurgeLevel pg q.2 = true → ∀ {y}, (y, purgeTag q.2) ∈ purgeTagsOf pg T → q.1.1 = y := by
    intro q hq hp y hy
    obtain ⟨r, hr, hrp, rfl, hc⟩ := mem_purgeTagsOf.1 hy
    exact (congrArg (·.1) (hE r hr q hq _ (.inr (hc ▸ purgeTag_mem hrp)) (.inr (purgeTag_mem hp)))).symm
  have hT : ∀ q ∈ T, isPurgeLevel pg q.2 = true → (q.1.1, purgeTag q.2) ∈ purgeTagsOf pg T :=
    fun q hq hp => mem_purgeTagsOf.2 ⟨q, hq, hp, rfl, rfl⟩
  -- each condition of the guard holds what the guard expands from its own
  have hB : ∀ t ∈ T, ∀ z ∈ guardExpand (purgeTagsOf pg T) t.1.2,
      z ∈ (if isPurgeLevel pg t.2 then ((purgeTag t.2, guardExpand (purgeTagsOf pg T) t.1.2), t.2)
        else ((t.1.1, guardExpand (purgeTagsOf pg T) t.1.2 ++ guardHeld (purgeTagsOf pg T) t.1.1), t.2)).1.2 :=
    fun t _ z hz => by split <;> simp [hz]
  intro t' ht' q' hq' hin
  simp only [guardTrips, List.mem_map] at ht' hq'
  obtain ⟨t, ht, rfl⟩ := ht'
  obtain ⟨q, hq, rfl⟩ := hq'
  -- what `t` holds of a match `y` it depends on
  have hdep : ∀ y ∈ t.1.2, (∀ c ∈ purgeTagsOf pg T, c.2 ≠ y) → ∀ r ∈ T, r.1.1 = y →
      ∀ z ∈ guardExpand (purgeTagsOf pg T) r.1.2, z ∈ guardExpand (purgeTagsOf pg T) t.1.2 := fun y hy _ r hr e =>
    guardExpand_mono (hC t ht r hr (e ▸ hy))
  by_cases hqp : isPurgeLevel pg q.2 = true
  · simp only [hqp, ↓reduceIte] at hin ⊢
    intro z hz
    refine hB t ht z ?_
    -- the tag is held through `q`'s match
    have hm : q.1.1 ∈ t.1.2 ∨ q.1 = t.1 := by
      by_cases htp : isPurgeLevel pg t.2 = true
      · simp only [htp, ↓reduceIte] at hin
        obtain ⟨y, hy, hn, e | e⟩ := mem_guardExpand.1 hin
        · exact absurd e (hn _ (hT q hq hqp))
        · exact .inl (hK4 q hq hqp e ▸ hy)
      · simp only [htp, Bool.false_eq_true, ↓reduceIte, List.mem_append, mem_guardHeld] at hin
        rcases hin with hin | hin
        · obtain ⟨y, hy, hn, e | e⟩ := mem_guardExpand.1 hin
          · exact absurd e (hn _ (hT q hq hqp))
          · exact .inl (hK4 q hq hqp e ▸ hy)
        · exact .inr (hE q hq t ht _ (.inl rfl) (.inl (hK4 q hq hqp hin)))
    rcases hm with hm | hm
    · exact guardExpand_mono (hC t ht q hq hm) z hz
    · exact hm ▸ hz
  · simp only [hqp, Bool.false_eq_true, ↓reduceIte, List.mem_append, mem_guardHeld] at hin ⊢
    -- `q`'s match is not a tag, so `t` depends on it
    have hy : q.1.1 ∈ t.1.2 ∧ ∀ c ∈ purgeTagsOf pg T, c.2 ≠ q.1.1 := by
      have hnt := hK3 q hq
      have hx : q.1.1 ∈ guardExpand (purgeTagsOf pg T) t.1.2 := by
        split at hin
        · exact hin
        · rcases List.mem_append.1 hin with h | h
          · exact h
          · exact absurd rfl (hnt _ (mem_guardHeld.1 h))
      obtain ⟨y, hy, hn, e | e⟩ := mem_guardExpand.1 hx
      · exact ⟨e ▸ hy, e ▸ hn⟩
      · exact absurd rfl (hnt _ e)
    intro z hz
    refine hB t ht z ?_
    rcases hz with hz | hz
    · exact hdep _ hy.1 hy.2 q hq rfl z hz
    · exact mem_guardExpand.2 ⟨q.1.1, hy.1, hy.2, .inr hz⟩
end

/-- **Closure, of a unit's guarded conditions.** -/
theorem guarded_closed (pg : List Name) {m : Match} (hnd : (declaredMatches [m]).Nodup)
    (hC : ∀ t ∈ unitTrips [m], ∀ q ∈ unitTrips [m], q.1.1 ∈ t.1.2 → ∀ y ∈ q.1.2, y ∈ t.1.2) :
    ∀ t ∈ guardTrips pg (unitTrips [m]), ∀ q ∈ guardTrips pg (unitTrips [m]), q.1.1 ∈ t.1.2 → ∀ y ∈ q.1.2, y ∈ t.1.2 :=
  guard_closed hC (fun _ ht _ hq _ => trips_eq hnd ht hq) (fun _ ht _ hq => trips_apart hnd ht hq)

end JinagaSpec
