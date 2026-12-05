import JinagaSpec.Membership
import JinagaSpec.Proofs.Writings

/-!
# The search for a rule's feed is sound (jinaga-spec#116, S4)

`Specification.correspondsSomewhere` decides whether some feed of a connected
writing of a rule's normal form corresponds to a requested feed, without
listing the writings (`Membership.lean`). What it finds, it finds in the
definitions:

* `writeSpec_mem`: a plan writes one of `writingsOf n`, when what it writes is
  well formed: each level's order is one `cutOrders` lists (`planOrder_mem`),
  and each match's conditions one `conditionWritings` lists;
* `correspondences_of_correspondsUnder`: a bijection of the top-level facts
  under which the forms are one makes `γ` a correspondence. This is the only
  lemma that reads the canonical form's definition (`Form.equiv`,
  `bijections`): S2 (jinaga-spec#114) replaces it, and must keep this
  characterization of `Specification.correspondences`;
* `correspondsSomewhere_sound`, `Rule.correspondencesOf_sound`: a
  correspondence the search finds is one of a feed of a connected writing
  (`Rule.writingFeeds`);
* `Rule.searchCovers_sound`, `Rule.searchShares_sound`, and T1 for it,
  `searchCovers_tupled`: a feed the search covers is tupled.

It reads only the normal form, so it is the same for every writing of a rule
(`Rule.correspondencesOf_normalize`, `Rule.searchCovers_normalize`). That it
is complete is checked, not proved (`check-feeds claims`).
-/
namespace JinagaSpec

/-! ## Two lists, item by item -/

/-- `R` relates the two lists item by item. -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {a b as bs} : R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

theorem Forall2.getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Forall2 R as bs → ∀ i : Nat,
      (as[i]? = none ∧ bs[i]? = none) ∨ ∃ a b, as[i]? = some a ∧ bs[i]? = some b ∧ R a b
  | _, _, .nil, _ => .inl ⟨rfl, rfl⟩
  | _, _, .cons h _, 0 => .inr ⟨_, _, rfl, rfl, h⟩
  | _, _, .cons _ t, i + 1 => by simpa using t.getElem? i

theorem Forall2.filterMap_getElem? {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Forall2 R as bs) : ∀ o : List Nat, Forall2 R (o.filterMap (as[·]?)) (o.filterMap (bs[·]?))
  | [] => .nil
  | i :: o => by
    rcases h.getElem? i with ⟨ha, hb⟩ | ⟨a, b, ha, hb, hr⟩
    · simpa [List.filterMap_cons, ha, hb] using h.filterMap_getElem? o
    · simpa [List.filterMap_cons, ha, hb] using Forall2.cons hr (h.filterMap_getElem? o)

theorem Forall2.filter {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, R a b → p a = q b) : ∀ {as bs}, Forall2 R as bs → Forall2 R (as.filter p) (bs.filter q)
  | _, _, .nil => .nil
  | _, _, .cons (a := a) (b := b) h t => by
    simp only [List.filter_cons, hpq a b h]
    split
    · exact .cons h (Forall2.filter hpq t)
    · exact Forall2.filter hpq t

theorem Forall2.append {α β : Type} {R : α → β → Prop} :
    ∀ {as bs cs ds}, Forall2 R as bs → Forall2 R cs ds → Forall2 R (as ++ cs) (bs ++ ds)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h t, h' => .cons h (t.append h')

theorem Forall2.imp {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {as bs}, Forall2 R as bs → Forall2 S as bs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (hRS _ _ h) (t.imp hRS)

theorem Forall2.length_eq {α β : Type} {R : α → β → Prop} : ∀ {as bs}, Forall2 R as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [t.length_eq]

/-- Taking, of each list, an item `f` makes of the item related to it, is one
of the `choices`. -/
theorem mem_choices {α β γ : Type} {f : α → γ} {L : β → List γ} :
    ∀ {as bs}, Forall2 (fun a b => f a ∈ L b) as bs → as.map f ∈ choices (bs.map L)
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
      Forall2 (fun w (m : Match) => w ∈ (conditionWritings m.conditions).map (.mk m.unknown ·)) ws ms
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
      (Forall2.imp (fun _ _ h => h.2) (hT.append (hF.filterMap_getElem? o)))
  termination_by (sizeOf cs, 1)

  theorem writeExistentials_mem {p : Plan} : ∀ {cs : List Condition} {ws : List (Condition × Condition)},
      writeExistentials p cs = some ws → Forall2 (fun w e => w.1 = e.1 ∧ w.2 ∈ e.2) ws (existentialWritings cs)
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

theorem isBijection_mem : ∀ {xs ys : List Label} {lam : List (Name × Name)},
    isBijection xs ys lam = true → lam ∈ bijections xs ys
  | [], ys, [], h => by
    simp only [isBijection, List.isEmpty_iff] at h; subst h; simp [bijections]
  | x :: xs, ys, (a, b) :: lam, h => by
    simp only [isBijection, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at h
    obtain ⟨rfl, y, hy, hb⟩ := h
    have hmem := List.find?_some hy
    have hname := List.mem_of_find?_eq_some hy
    simp only [beq_iff_eq] at hmem
    simp only [bijections, List.mem_flatMap, List.mem_map]
    exact ⟨y, hname, lam, isBijection_mem hb, by rw [hmem]⟩
  | [], _, _ :: _, h | _ :: _, _, [], h => by simp [isBijection] at h

/-- **A bijection of the top-level facts under which the forms are one makes
`γ` a correspondence.** The search's only appeal to the canonical form's
definition; S2 (jinaga-spec#114) must keep it. -/
theorem correspondences_of_correspondsUnder {s t : Specification} {γ lam : List (Name × Name)}
    (h : s.correspondsUnder t γ lam = true) : γ ∈ s.correspondences t := by
  simp only [Specification.correspondsUnder, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hs, ht⟩, hγ⟩, hlam⟩, hf⟩, he⟩ := h
  simp only [Specification.correspondences, hs, ht, Bool.and_self, ↓reduceIte, List.mem_filter, List.any_eq_true,
    Bool.and_eq_true]
  exact ⟨isBijection_mem hγ, lam, isBijection_mem hlam, hf, he⟩

/-! ## What the search finds is in the definitions -/

/-- A witness that checks names a writing that connects every feed, one of
whose feeds corresponds to the requested one. -/
theorem Witness.check_sound {n f : Specification} {γ : List (Name × Name)} {w : Witness}
    (h : w.check n f γ = true) : ∃ f' ∈ writingFeedsOf n, γ ∈ f.correspondences f' := by
  unfold Witness.check at h
  split at h
  · simp at h
  · rename_i W hW
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hw, hfd⟩, h⟩ := h
    obtain ⟨f', hf', hc⟩ := (Option.any_eq_true _ _).1 h
    exact ⟨f', List.mem_flatMap.2 ⟨W, List.mem_filter.2 ⟨writeSpec_mem hW hw, hfd⟩, List.mem_of_getElem? hf'⟩,
      correspondences_of_correspondsUnder hc⟩

/-- **The search is sound**: when it says some feed of a connected writing
of `n` corresponds to `f` under `γ`, one does. -/
theorem correspondsSomewhere_sound {n f : Specification} {γ : List (Name × Name)}
    (h : n.correspondsSomewhere f γ = true) : ∃ f' ∈ writingFeedsOf n, γ ∈ f.correspondences f' := by
  unfold Specification.correspondsSomewhere at h
  split at h
  · obtain ⟨w, -, hc⟩ := (Option.any_eq_true _ _).1 h
    exact Witness.check_sound hc
  · obtain ⟨f', hf', hγ⟩ := List.any_eq_true.1 h
    exact ⟨f', hf', List.elem_iff.1 hγ⟩

/-! ## For a rule -/

variable {R R' : Rule} {u : User} {g : Graph}

/-- **A correspondence the search finds for a rule is one of a feed of a
connected writing of it.** -/
theorem Rule.correspondencesOf_sound {f : Specification} {γ : List (Name × Name)} (h : γ ∈ R.correspondencesOf f) :
    ∃ f' ∈ R.writingFeeds, γ ∈ f.correspondences f' :=
  correspondsSomewhere_sound (List.mem_filter.1 h).2

theorem Rule.searchCovers_sound {f : Proof} (h : R.searchCovers u f g = true) :
    ∃ f' ∈ R.writingFeeds, ∃ γ ∈ f.spec.correspondences f', R.Names g u (assignment γ (f.spec.bindGivens f.givens)) := by
  simp only [Rule.searchCovers, Rule.searchAssignments, List.any_map, List.any_eq_true, Function.comp_def] at h
  obtain ⟨γ, hγ, hn⟩ := h
  obtain ⟨f', hf', hc⟩ := Rule.correspondencesOf_sound hγ
  exact ⟨f', hf', γ, hc, Rule.names_sound hn⟩

theorem Rule.searchShares_sound {f : Specification} (h : R.searchShares f = true) :
    ∃ f' ∈ R.writingFeeds, f.equivalent f' = true := by
  simp only [Rule.searchShares, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff] at h
  obtain ⟨γ, hγ⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨f', hf', hc⟩ := Rule.correspondencesOf_sound hγ
  exact ⟨f', hf', by simpa [Specification.equivalent] using List.ne_nil_of_mem hc⟩

/-- **T1 for the search: a feed it covers has its facts tupled.** -/
theorem searchCovers_tupled {P : Policy} (hR : R ∈ P.rules) {f : Proof} (hc : R.searchCovers u f g = true)
    {t : List FactId} (ht : t ∈ f.spec.tuples g (f.spec.bindGivens f.givens)) {x : FactId} (hx : x ∈ t) :
    P.Tupled g u x := by
  obtain ⟨f', hf', γ, hγ, hn⟩ := Rule.searchCovers_sound hc
  obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp ht
  obtain ⟨z, hz, hzx⟩ := List.mem_filterMap.mp hx
  obtain ⟨σ', hσ', hag, -⟩ := correspondences_sound hγ hσ
  obtain ⟨y, hy, hyz⟩ := hag z hz
  exact ⟨R, hR, _, hn, f', hf', _, List.mem_map_of_mem hσ', List.mem_filterMap.mpr ⟨y, hy, hyz ▸ hzx⟩⟩

/-- The search reads only the rule's normal form, so it is the same for
every writing of the rule. -/
theorem Rule.correspondencesOf_normalize (hs : R.share.normalize = R'.share.normalize) :
    R.correspondencesOf = R'.correspondencesOf := by
  funext f; simp only [Rule.correspondencesOf, hs]

theorem Rule.searchCovers_normalize (hs : R.share.normalize = R'.share.normalize) (hu : R.user = R'.user) :
    R.searchCovers = R'.searchCovers := by
  funext u f g
  simp only [Rule.searchCovers, Rule.searchAssignments, Rule.correspondencesOf_normalize hs, Rule.names_normalize hs hu]

/-- **The search's decision is the same in every writing of the rules**
(`Policy.distributes_rewrite`, for the search). -/
theorem Policy.searchDistributes_rewrite {P : Policy} {f : Rule → Rule}
    (hf : ∀ R ∈ P.rules, (f R).share.normalize = R.share.normalize ∧ (f R).user = R.user) (u : User) (p : Proof)
    (g : Graph) : ({ P with rules := P.rules.map f } : Policy).searchDistributes u p g = P.searchDistributes u p g := by
  simp only [Policy.searchDistributes, List.any_map, Function.comp_def]
  exact congrArg (!p.feeds.isEmpty && ·) (all_congr_mem fun q _ => any_congr_mem fun R hR => by
    rw [Rule.searchCovers_normalize (hf R hR).1 (hf R hR).2])

end JinagaSpec
