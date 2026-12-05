import JinagaSpec.Proofs.Membership

/-!
# SearchForms (jinaga-spec#116, S4)

The form of a level with no equality: each label stands for itself, so its
nodes, edges and conditions are those of its matches (`levelForm_noEq`). See
`Proofs/Membership.lean` for the whole proof.
-/
namespace JinagaSpec

/-! ## Forms of levels with no equality -/

/-- With no equality, the level merges nothing: each label stands for itself. -/
theorem levelTarget_eq_id {outer : List Label} {ms : List Match} (h : equalities ms = []) : levelTarget outer ms = id := by
  funext x
  simp only [levelTarget, mergeTarget, h, closure, List.length_nil, Nat.zero_add, List.range_one, List.foldl_cons,
    List.foldl_nil, linked, List.filterMap_nil, List.append_nil, id]
  split
  · rfl
  · rename_i l hl
    have hl := List.mem_filter.1 (List.mem_of_mem_head? hl)
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hl
    split
    · cases ho : (outer.filter fun o => [x].contains o.name).head? with
      | none => simpa using hl.2
      | some o =>
        have ho := List.mem_filter.1 (List.mem_of_mem_head? ho)
        simpa using ho.2
    · rfl

theorem levelRep_eq {rep : Name → Name} {outer : List Label} {ms : List Match} (h : equalities ms = []) :
    levelRep rep outer ms = fun z => if isLocalIn ms z then z else rep z := by
  funext z; simp only [levelRep, levelTarget_eq_id h, id]; split <;> simp [*]

theorem levelRep_id {outer : List Label} {ms : List Match} (h : equalities ms = []) : levelRep id outer ms = id := by
  rw [levelRep_eq h]; funext z; split <;> rfl

/-- A level of path conditions alone, with no equality, has the same form
inside any labels. -/
theorem levelForm_outer {e : Bool} {rep : Name → Name} {outer outer' : List Label} {ms : List Match}
    (h : equalities ms = []) (hp : ∀ m ∈ ms, ∀ c ∈ m.conditions, c.isPath = true) :
    levelForm e rep outer ms = levelForm e rep outer' ms := by
  have hc : ∀ (r : Name → Name) (o : List Label), condForms r o ms = [] := fun r o =>
    List.eq_nil_iff_forall_not_mem.2 fun F hF => by
      obtain ⟨m, hm, _, _, hx, -⟩ := mem_condForms.1 hF
      simpa [Condition.isPath] using hp m hm _ hx
  rw [levelForm, levelForm, hc, hc]
  simp only [levelFacts, levelEdges, levelRep_eq h, levelTarget_eq_id h]

/-- The form of a level with no equality: its unknowns, no typed fact, its
path conditions, and the forms of its existential conditions. -/
theorem levelForm_noEq {e : Bool} {outer : List Label} {ms : List Match} (h : equalities ms = [])
    (hr : ∀ m ∈ ms, ∀ pc, Condition.path pc ∈ m.conditions → pc.hasRoles = true) :
    (∀ l, l ∈ (levelForm e id outer ms).nodes ↔ ∃ m ∈ ms, l = m.unknown) ∧
    (levelForm e id outer ms).typed = [] ∧
    (∀ x, x ∈ (levelForm e id outer ms).edges ↔ ∃ m ∈ ms, ∃ pc, Condition.path pc ∈ m.conditions ∧
      x = (m.unknown.name, pc)) ∧
    (∀ F, F ∈ (levelForm e id outer ms).conds ↔ ∃ m ∈ ms, ∃ e' ns, Condition.existential e' ns ∈ m.conditions ∧
      F = levelForm e' id (outer ++ ms.map (·.unknown)) ns) := by
  have hloc : ∀ m ∈ ms, isLocalIn ms m.unknown.name = true := fun m hm =>
    List.any_eq_true.2 ⟨m, hm, beq_self_eq_true _⟩
  rw [levelForm]
  simp only [Form.nodes, Form.typed, Form.edges, Form.conds, levelRep_id h]
  refine ⟨fun l => ?_, List.eq_nil_iff_forall_not_mem.2 fun l hl => ?_, fun x => ?_, fun F => ?_⟩
  · rw [mem_levelFacts]
    simp only [levelRep_id h, levelTarget_eq_id h, id]
    exact ⟨fun ⟨m, hm, _, hl⟩ => ⟨m, hm, hl⟩, fun ⟨m, hm, hl⟩ => ⟨m, hm, hloc m hm, hl⟩⟩
  · obtain ⟨m, hm, hb, -⟩ := mem_levelFacts.1 hl
    simp [levelTarget_eq_id h, hloc m hm] at hb
  · rw [mem_levelEdges]
    simp only [levelRep_id h, id]
    constructor
    · rintro ⟨-, m, hm, pc, hpc, rfl⟩; exact ⟨m, hm, pc, hpc, rfl⟩
    · rintro ⟨m, hm, pc, hpc, rfl⟩
      refine ⟨?_, m, hm, pc, hpc, rfl⟩
      have := hr m hm pc hpc
      simp only [PathCondition.hasRoles, Bool.not_eq_eq_eq_not, Bool.not_true] at this
      simp [Edge.trivial, this]
  · rw [mem_condForms]

/-! ## Equivalence, item by item -/

theorem sameUnder_congr {α β : Type} {r : α → β → Bool} {xs : List α} {ys ys' : List β}
    (h : sameUnder r xs ys = true) (hy : ∀ y, y ∈ ys ↔ y ∈ ys') : sameUnder r xs ys' = true := by
  simp only [sameUnder, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h ⊢
  exact ⟨fun x hx => let ⟨y, hy', hr⟩ := h.1 x hx; ⟨y, (hy y).1 hy', hr⟩,
    fun y hy' => h.2 y ((hy y).2 hy')⟩

/-- **A form equivalent to one is equivalent to any with the same nodes,
typed facts and edges, its conditions and others the first form accounts
for.** Equivalence reads each component as a set. -/
theorem Form.equiv_congr {π : List (Name × Name)} {F : Form} {e : Bool} {ns ts ns' ts' : List Label}
    {es es' : List Edge} {cs cs' : List Form} (h : F.equiv π (.mk e ns ts es cs) = true)
    (hn : ∀ x, x ∈ ns ↔ x ∈ ns') (ht : ∀ x, x ∈ ts ↔ x ∈ ts') (he : ∀ x, x ∈ es ↔ x ∈ es')
    (hc : ∀ c ∈ cs, c ∈ cs') (hc' : ∀ c ∈ cs', c ∈ cs ∨ F.conds.any (fun d =>
      (bijections d.nodes c.nodes).any fun lam => fresh lam π && d.equiv (lam ++ π) c) = true) :
    F.equiv π (.mk e ns' ts' es' cs') = true := by
  obtain ⟨e0, ns0, ts0, es0, cs0⟩ := F
  rw [Form.equiv_mk] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, sameUnder_congr h2 hn, sameUnder_congr h3 ht, sameUnder_congr h4 he, ?_⟩
  simp only [sameUnder, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h5 ⊢
  refine ⟨fun d hd => let ⟨c, hc0, hr⟩ := h5.1 d hd; ⟨c, hc c hc0, hr⟩, fun c hc0 => ?_⟩
  rcases hc' c hc0 with hc0 | hc0
  · exact h5.2 c hc0
  · simpa [Form.conds] using hc0

/-! ## Bijections -/

theorem bijections_perm : ∀ {xs ys ys' : List Label} {lam : List (Name × Name)}, lam ∈ bijections xs ys →
    ys.Perm ys' → lam ∈ bijections xs ys'
  | [], [], ys', lam, h, hp => by rw [hp.symm.eq_nil]; exact h
  | [], _ :: _, _, _, h, _ => by simp [bijections] at h
  | x :: xs, ys, ys', lam, h, hp => by
    simp only [bijections, List.mem_flatMap, List.mem_map, List.mem_eraseDups, List.mem_filter] at h ⊢
    obtain ⟨y, ⟨hy, ht⟩, lam', hlam', rfl⟩ := h
    exact ⟨y, ⟨hp.subset hy, ht⟩, lam', bijections_perm hlam' (hp.erase y), rfl⟩

theorem isBijection_of_mem : ∀ {xs ys : List Label} {lam : List (Name × Name)},
    lam ∈ bijections xs ys → isBijection xs ys lam = true
  | [], [], lam, h => by simp [bijections] at h; subst h; rfl
  | [], _ :: _, _, h => by simp [bijections] at h
  | x :: xs, ys, lam, h => by
    simp only [bijections, List.mem_flatMap, List.mem_map] at h
    obtain ⟨y, hy, lam', hlam', rfl⟩ := h
    have hyt := (List.mem_filter.1 (List.mem_eraseDups.1 hy)).2
    simp only [isBijection, beq_self_eq_true, Bool.true_and, Option.any_eq_true]
    refine ⟨y, ?_, isBijection_of_mem hlam'⟩
    have hex : ((ys.filter (·.type == x.type)).eraseDups.find? (·.name == y.name)).isSome :=
      List.find?_isSome.2 ⟨y, hy, by simp⟩
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 hex
    have h1 := List.find?_some hy'
    have h2 := (List.mem_filter.1 (List.mem_eraseDups.1 (List.mem_of_find?_eq_some hy'))).2
    have : y' = y := by
      obtain ⟨n, t⟩ := y; obtain ⟨n', t'⟩ := y'; simp_all
    subst this; exact hy'

theorem mem_injections : ∀ {xs ys ys' : List Label} {lam : List (Name × Name)}, lam ∈ bijections xs ys' →
    ys'.Sublist ys → lam ∈ injections xs ys
  | [], _, [], lam, h, _ => by simp [bijections] at h; simp [injections, h]
  | [], _, _ :: _, _, h, _ => by simp [bijections] at h
  | x :: xs, ys, ys', lam, h, hs => by
    simp only [bijections, injections, List.mem_flatMap, List.mem_map, List.mem_eraseDups, List.mem_filter] at h ⊢
    obtain ⟨y, ⟨hy, ht⟩, lam', hlam', rfl⟩ := h
    exact ⟨y, ⟨hs.subset hy, ht⟩, lam', mem_injections hlam' (hs.erase y), rfl⟩

end JinagaSpec
