import JinagaSpec.Membership
import JinagaSpec.Proofs.Writings

/-!
# Membership in a rule's feeds, decided without listing them (jinaga-spec#116, S4)

`Rule.correspondencesOf` finds the correspondences of a requested feed to the
feeds of the connected writings of a rule's normal form (`Membership.lean`).
For a normal form in the fragment (`Specification.isSearchFragment`) it
searches, embedding the feed's form into the rule's matches and checking the
one writing each embedding plans; for any other it lists the writings. The
proof runs through these files:

* here: a plan writes one of `writingsOf n`, when what it writes is well
  formed (`writeSpec_mem`), and a bijection of the top-level facts under which
  the forms are one makes `γ` a correspondence
  (`correspondences_of_correspondsUnder`);
* `SearchForms`, `SearchFeeds`, `SearchWritings`: the forms, the feeds and
  the writings of a level whose conditions are flat;
* `SearchPlans`: what a plan with a cut writes (`writeLevel_cut`,
  `writeConditions_cut`);
* `SearchEmbed`: the embedding reaches every bijection whose edges are the
  rule's (`embedNodes_complete`);
* `SearchSound`: what the search finds, it finds in the definition
  (`flatSearch_found`);
* `SearchFragment`: what the fragment check means (`isSearchFragment_iff`),
  the feeds of a writing of the fragment (`mem_feeds_of_writing`), and a feed
  that covers one that corresponds corresponds (`correspondsUnder_of_covers`);
* `SearchComplete`: the search is complete in the fragment
  (`flatSearch_complete`, with the feed that stops at a negative condition
  in `flatSearch_stop`), so it decides what the definition does
  (`flatCorresponds_iff`) and the dispatch is the definition
  (`Rule.correspondencesOf_eq`, `Rule.mem_correspondencesOf`), so coverage
  and sharing by it are the definition's (`Rule.searchCovers_iff`,
  `Rule.searchShares_iff`); T1 for it (`searchCovers_tupled`); and it reads only the normal form
  (`Policy.searchDistributes_rewrite`).

The completeness proof reads the canonical form's definition (`Form.equiv`,
`bijections`, `levelForm`) in these places: `correspondences_of_correspondsUnder`,
`isBijection_iff`, `levelTarget_eq_id`, `levelRep_eq`, `levelRep_id`,
`levelForm_noEq`, `levelForm_outer`, `levelForm_flat_outer`, `equiv_parts`,
`Form.equiv_of_parts`, `sameUnder_congr_right`, `bijections_perm`,
`equiv_of_cover`, `correspondsUnder_of_covers` and `FlatCovers`, and the search's own
definitions `Specification.correspondsUnder` and `flatKeep`. S2
(jinaga-spec#114), which decides correspondences by canonical keys, keeps
`Form.equiv` as the definition of one form, and the proof reaches
`Specification.correspondences` through `mem_correspondences_search` alone. How often the search needs the
definition in the fragment (`flatSearch` says `unknown` when the writing it
plans is not one its check covers) is measured, not bounded
(`check-feeds membership-coverage`).
-/
namespace JinagaSpec

/-- Taking, of each list, an item `f` makes of the item related to it, is one
of the `choices`. -/
theorem mem_choices {α β γ : Type} {f : α → γ} {L : β → List γ} :
    ∀ {as bs}, Pointwise (fun a b => f a ∈ L b) as bs → as.map f ∈ choices (bs.map L)
  | _, _, .nil => by simp [choices]
  | _, _, .cons h t => by
    simp only [List.map_cons, choices, List.mem_flatMap, List.mem_map]
    exact ⟨_, h, _, mem_choices t, rfl⟩

/-! ## Orders -/

theorem filter_mem_splits {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p, xs.filter (!p ·)) ∈ splits xs
  | [] => by simp [splits]
  | x :: xs => by
    simp only [splits, List.mem_flatMap, List.filter_cons]
    refine ⟨_, filter_mem_splits p xs, ?_⟩
    cases p x <;> simp

theorem erase_mem_picks : ∀ {l : List Nat} {x : Nat}, x ∈ l → (x, l.erase x) ∈ picks l
  | y :: ys, x, h => by
    simp only [picks, List.mem_cons, Prod.mk.injEq, List.mem_map]
    by_cases hxy : y = x
    · subst hxy; exact .inl ⟨rfl, by simp⟩
    · refine .inr ⟨(x, ys.erase x), erase_mem_picks (by simpa [Ne.symm hxy] using h), ?_⟩
      simp [hxy]

/-- **A plan's order is one `cutOrders` lists.** -/
theorem planOrder_mem {needs : Nat → Nat → Bool} {cuts : Nat → Bool} {n : Nat} {cut : Option Nat}
    {before : Nat → Bool} {o : List Nat} (h : planOrder needs cuts n cut before = some o) :
    o ∈ cutOrders needs cuts n := by
  have hfirst : firstOrder needs (List.range n).length (List.range n) = some o → o ∈ cutOrders needs cuts n := by
    intro h; rw [List.length_range] at h; unfold cutOrders; split <;> simp [h, List.mem_eraseDups]
  unfold planOrder at h
  split at h
  · rename_i c
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
      have hany : (List.range n).any cuts = true := List.any_eq_true.2 ⟨c, List.mem_range.2 hc.1, hc.2⟩
      unfold cutOrders
      simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_eraseDups, List.mem_append,
        List.mem_flatMap, List.mem_filterMap]
      refine .inr ⟨_, filter_mem_splits (fun i => i != c && before i) _, (c, _), erase_mem_picks ?_, ?_⟩
      · simp [List.mem_filter, hc.1]
      · simp only [Option.getD_some] at ha hb
        simp [hc.2, ha, hb, -Bool.not_and]
    · exact hfirst h
  · exact hfirst h

/-! ## A plan writes a writing -/

theorem matchWritings_eq : ∀ ms : List Match,
    matchWritings ms = ms.map fun m => (m, (conditionWritings m.conditions).map (.mk m.unknown ·))
  | [] => by simp [matchWritings]
  | .mk u cs :: rest => by rw [matchWritings, matchWritings_eq rest]; rfl

mutual
  theorem writeLevel_mem {p : Plan} {ms ws : List Match} (h : writeLevel p ms = some ws) :
      ws ∈ levelWritings ms := by
    rw [writeLevel] at h
    obtain ⟨vs, hvs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
    have hr := writeMatches_mem hvs
    rw [levelWritings, List.mem_flatMap]
    simp only [matchWritings_eq, List.length_map, List.getElem?_map, Option.any_map, Option.map_map]
    refine ⟨o, planOrder_mem ho, ?_⟩
    have := mem_choices (f := id) (hr.filterMap_getElem? o)
    simpa [List.map_filterMap, Function.comp_def] using this
  termination_by (sizeOf ms, 1)

  theorem writeMatches_mem {p : Plan} : ∀ {ms ws : List Match}, writeMatches p ms = some ws →
      Pointwise (fun w (m : Match) => w ∈ (conditionWritings m.conditions).map (.mk m.unknown ·)) ws ms
    | [], ws, h => by simp [writeMatches] at h; subst h; exact .nil
    | .mk u cs :: rest, ws, h => by
      rw [writeMatches] at h
      obtain ⟨cs', hcs, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ws', hws, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .cons (List.mem_map_of_mem (writeConditions_mem hcs)) (writeMatches_mem hws)
  termination_by ms => (sizeOf ms, 0)

  theorem writeConditions_mem {p : Plan} {owner : Name} {cs cs' : List Condition}
      (h : writeConditions p owner cs = some cs') : cs' ∈ conditionWritings cs := by
    rw [writeConditions] at h
    obtain ⟨ws, hws, h⟩ := Option.bind_eq_some_iff.1 h
    rw [List.partition_eq_filter_filter] at h
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
    have hr := writeExistentials_mem hws
    have hT := hr.filter (p := fun w => w.1.isPlain) (q := fun e => e.1.isPlain) fun _ _ h => by rw [h.1]
    have hF := hr.filter (p := not ∘ fun w : Condition × Condition => w.1.isPlain)
      (q := not ∘ fun e : Condition × List Condition => e.1.isPlain) fun _ _ h => by simp [h.1]
    rw [conditionWritings, List.partition_eq_filter_filter, List.mem_flatMap]
    refine ⟨o, hF.length_eq ▸ planOrder_mem ho, List.mem_map.2 ⟨_, ?_, rfl⟩⟩
    exact mem_choices (f := Prod.snd) (L := Prod.snd)
      ((hT.append (hF.filterMap_getElem? o)).mono fun _ _ h => h.2)
  termination_by (sizeOf cs, 1)

  theorem writeExistentials_mem {p : Plan} : ∀ {cs : List Condition} {ws : List (Condition × Condition)},
      writeExistentials p cs = some ws → Pointwise (fun w e => w.1 = e.1 ∧ w.2 ∈ e.2) ws (existentialWritings cs)
    | [], ws, h => by simp [writeExistentials] at h; subst h; simp [existentialWritings]; exact .nil
    | .path _ :: cs, ws, h => by
      rw [writeExistentials] at h; rw [existentialWritings]; exact writeExistentials_mem h
    | .existential e ms :: cs, ws, h => by
      rw [writeExistentials] at h
      obtain ⟨ms', hms, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ws', hws, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [existentialWritings]
      exact .cons ⟨rfl, List.mem_map_of_mem (writeLevel_mem hms)⟩ (writeExistentials_mem hws)
  termination_by cs => (sizeOf cs, 0)
end

mutual
  theorem writeProjection_mem {p : Plan} : ∀ {q q' : Projection}, writeProjection p q = some q' → q' ∈ projectionWritings q
    | .fact _, _, h => by simp [writeProjection] at h; simp [projectionWritings, h]
    | .composite cs, _, h => by
      simp only [writeProjection, Option.map_eq_some_iff] at h
      obtain ⟨cs', hcs, rfl⟩ := h
      exact List.mem_map_of_mem (writeComponents_mem hcs)

  theorem writeComponents_mem {p : Plan} : ∀ {cs cs' : List Component}, writeComponents p cs = some cs' →
      cs' ∈ componentWritings cs
    | [], _, h => by simp [writeComponents] at h; simp [componentWritings, ← h]
    | .specification n ms q :: cs, _, h => by
      simp only [writeComponents, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨ms', hms, q', hq, cs', hcs, rfl⟩ := h
      simp only [componentWritings, List.mem_flatMap, List.mem_map]
      exact ⟨ms', writeLevel_mem hms, q', writeProjection_mem hq, cs', writeComponents_mem hcs, rfl⟩
    | .fact .. :: cs, _, h | .field .. :: cs, _, h | .hash .. :: cs, _, h => by
      simp only [writeComponents, Option.map_eq_some_iff] at h
      obtain ⟨cs', hcs, rfl⟩ := h
      simp only [componentWritings]
      exact List.mem_map_of_mem (writeComponents_mem hcs)
end

/-- **A plan writes one of the writings**, when what it writes is well formed. -/
theorem writeSpec_mem {p : Plan} {n W : Specification} (h : writeSpec p n = some W) (hw : isWellFormedDeep W = true) :
    W ∈ writingsOf n := by
  simp only [writeSpec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨ms, hms, q, hq, rfl⟩ := h
  simp only [writingsOf, List.mem_filter, List.mem_flatMap, List.mem_map]
  exact ⟨⟨ms, writeLevel_mem hms, q, writeProjection_mem hq, rfl⟩, hw⟩

/-! ## Checking a correspondence -/

/-- `isBijection` decides membership in `bijections` without listing them. -/
theorem isBijection_iff {xs ys : List Label} {lam : List (Name × Name)} :
    isBijection xs ys lam = true ↔ lam ∈ bijections xs ys :=
  ⟨sound, complete⟩
where
  sound : ∀ {xs ys : List Label} {lam : List (Name × Name)}, isBijection xs ys lam = true → lam ∈ bijections xs ys
    | [], ys, [], h => by
      simp only [isBijection, List.isEmpty_iff] at h; subst h; simp [bijections]
    | x :: xs, ys, (a, b) :: lam, h => by
      simp only [isBijection, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at h
      obtain ⟨rfl, y, hy, hb⟩ := h
      have hmem := List.find?_some hy
      simp only [beq_iff_eq] at hmem
      simp only [bijections, List.mem_flatMap, List.mem_map]
      exact ⟨y, List.mem_of_find?_eq_some hy, lam, sound hb, by rw [hmem]⟩
    | [], _, _ :: _, h | _ :: _, _, [], h => by simp [isBijection] at h
  complete : ∀ {xs ys : List Label} {lam : List (Name × Name)}, lam ∈ bijections xs ys → isBijection xs ys lam = true
    | [], [], lam, h => by simp [bijections] at h; subst h; rfl
    | [], _ :: _, _, h => by simp [bijections] at h
    | x :: xs, ys, lam, h => by
      simp only [bijections, List.mem_flatMap, List.mem_map] at h
      obtain ⟨y, hy, lam', hlam', rfl⟩ := h
      simp only [isBijection, beq_self_eq_true, Bool.true_and, Option.any_eq_true]
      refine ⟨y, ?_, complete hlam'⟩
      obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, hy, by simp⟩ :
        ((ys.filter (·.type == x.type)).eraseDups.find? (·.name == y.name)).isSome)
      have h1 := List.find?_some hy'
      have h2 := (List.mem_filter.1 (List.mem_eraseDups.1 (List.mem_of_find?_eq_some hy'))).2
      have hyt := (List.mem_filter.1 (List.mem_eraseDups.1 hy)).2
      have : y' = y := by
        obtain ⟨n, t⟩ := y; obtain ⟨n', t'⟩ := y'; simp_all
      subst this; exact hy'

/-- **A bijection of the top-level facts under which the forms are one makes
`γ` a correspondence.** One of the places the search's proof reads the
canonical form's definition (see the module header). -/
theorem correspondences_of_correspondsUnder {s t : Specification} {γ lam : List (Name × Name)}
    (h : s.correspondsUnder t γ lam = true) : γ ∈ s.correspondences t := by
  simp only [Specification.correspondsUnder, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hs, ht⟩, hγ⟩, hlam⟩, hf⟩, he⟩ := h
  exact mem_correspondences_search.2 ⟨hs, ht, isBijection_iff.1 hγ, lam, isBijection_iff.1 hlam, hf, he⟩

end JinagaSpec
