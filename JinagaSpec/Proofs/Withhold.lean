import JinagaSpec.Proofs.DependentDefer
import JinagaSpec.Proofs.DependentRule
import JinagaSpec.Proofs.FactRead
import JinagaSpec.Proofs.Serve
import JinagaSpec.Withhold

namespace JinagaSpec

/-! ## A part of a graph -/

theorem factOf_filter (g : Graph) (keep : FactId → Bool) (id : FactId) :
    (g.part keep).factOf id = if keep id then g.factOf id else none := by
  induction g with
  | nil => simp [Graph.factOf, Graph.part]
  | cons f g ih =>
    simp only [Graph.factOf, Graph.part] at ih ⊢
    by_cases he : f.id = id
    · subst he; by_cases hk : keep f.id <;> simp_all
    · by_cases hk : keep f.id <;> simp_all

theorem walk_filter_sub {g : Graph} {keep : FactId → Bool} :
    ∀ {roles : List Role} {u x : FactId}, x ∈ (g.part keep).walk u roles → x ∈ g.walk u roles
  | [], _, _, h => h
  | role :: roles, u, x, h => by
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 h
    refine List.mem_flatMap.2 ⟨p, ?_, walk_filter_sub hx⟩
    unfold Graph.step at hp ⊢
    rw [factOf_filter] at hp
    by_cases hk : keep u = true
    · simp only [hk, ↓reduceIte] at hp
      cases hf : g.factOf u with
      | none => simp [hf] at hp
      | some f =>
        simp only [hf] at hp ⊢
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hp
        refine List.mem_filter.2 ⟨h1, ?_⟩
        rw [factOf_filter] at h2
        split at h2 <;> simp_all
    · simp [hk] at hp

theorem walk_filter_eq {g : Graph} {keep : FactId → Bool} :
    ∀ {roles : List Role} {u : FactId}, (∀ a, (a = u ∨ g.Ancestor a u) → keep a = true) →
      (g.part keep).walk u roles = g.walk u roles
  | [], _, _ => rfl
  | role :: roles, u, hk => by
    have hstep : (g.part keep).step role u = g.step role u := by
      unfold Graph.step
      rw [factOf_filter]; simp only [hk u (.inl rfl), ↓reduceIte]
      split
      · rfl
      · rename_i f hf
        refine List.filter_congr fun p hp => ?_
        obtain ⟨⟨r, _⟩, hr, rfl⟩ := List.mem_map.1 hp
        rw [factOf_filter]; simp only [hk _ (.inr (.pred hf (List.mem_filter.1 hr).1)), ↓reduceIte]
    simp only [Graph.walk, hstep, List.flatMap]
    refine congrArg List.flatten (List.map_congr_left fun p hp => walk_filter_eq fun a ha => hk a (.inr ?_))
    have hpu : g.Ancestor p u := by
      unfold Graph.step at hp
      split at hp
      · cases hp
      · obtain ⟨⟨r, _⟩, hr, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hp).1
        exact .pred ‹_› (List.mem_filter.1 hr).1
    exact ha.elim (· ▸ hpu) (.trans · hpu)

/-- `id` and each of its ancestors are kept. -/
def KeptBy (g : Graph) (keep : FactId → Bool) (id : FactId) : Prop := ∀ a, (a = id ∨ g.Ancestor a id) → keep a = true

theorem pathHolds_mono {g : Graph} {keep : FactId → Bool} {env : Env} {u : Name} {pc : PathCondition}
    (h : pc.holds (g.part keep) env u = true) : pc.holds g env u = true := by
  unfold PathCondition.holds at h ⊢
  split at h
  · obtain ⟨a, ha, hb⟩ := List.any_eq_true.1 h
    exact List.any_eq_true.2 ⟨a, walk_filter_sub ha,
      List.contains_iff_mem.2 (walk_filter_sub (List.contains_iff_mem.1 hb))⟩
  · cases h

theorem pathHolds_part {g : Graph} {keep : FactId → Bool} {env : Env} {u : Name} {pc : PathCondition}
    (hu : ∀ id, env u = some id → KeptBy g keep id) (hr : ∀ id, env pc.labelRight = some id → KeptBy g keep id) :
    pc.holds (g.part keep) env u = pc.holds g env u := by
  unfold PathCondition.holds
  split
  · rename_i a b ha hb
    rw [walk_filter_eq (hu a ha), walk_filter_eq (hr b hb)]
  · rfl

theorem scoped_labelRight {inner outer : List Name} {pc : PathCondition} :
    ∀ {cs : List Condition}, ScopedConditions inner outer cs → .path pc ∈ cs → pc.labelRight ∈ outer
  | _ :: _, h, .head _ => h.1
  | _ :: _, h, .tail _ hc => scoped_labelRight h.2 hc

/-- **A part has fewer solutions** of a list of matches with only path
conditions. -/
theorem eval_part_sub {g : Graph} {keep : FactId → Bool} :
    ∀ {c : List Match} {e σ : Env}, PathsOnly c → σ ∈ evalMatches (g.part keep) e c → σ ∈ evalMatches g e c
  | [], _, _, _, h => h
  | .mk u cs :: rest, e, σ, hp, h => by
    obtain ⟨f, hf, ht, hh, hr⟩ := mem_evalMatches_cons.1 h
    refine mem_evalMatches_cons.2 ⟨f, (List.mem_filter.1 hf).1, ht, ?_,
      eval_part_sub (fun m hm => hp m (.tail _ hm)) hr⟩
    rw [allHold_iff] at hh ⊢
    intro c hc
    have := hh c hc
    cases c with
    | path pc => exact pathHolds_mono this
    | existential => simpa [Condition.isPath] using hp _ (.head _) _ hc

theorem eval_part_nil {g : Graph} {keep : FactId → Bool} {e : Env} {L : List Match} (hL : PathsOnly L)
    (h : evalMatches g e L = []) : evalMatches (g.part keep) e L = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun _ hw => by simpa [h] using eval_part_sub hL hw

/-- **A solution all of whose facts a part keeps, with their ancestors, is a
solution on the part**, of a feed's matches: path conditions, and filters
over path conditions. -/
theorem eval_part {g : Graph} {keep : FactId → Bool} :
    ∀ {c : List Match} {S : List Name} {e σ : Env}, FeedShape c → ScopedMatches S c → (names c).Nodup →
      (∀ x ∈ names c, x ∉ S) → σ ∈ evalMatches g e c →
      (∀ x ∈ S ++ names c, ∀ id, σ x = some id → KeptBy g keep id) → σ ∈ evalMatches (g.part keep) e c
  | [], _, _, _, _, _, _, _, h, _ => h
  | .mk u cs :: rest, S, e, σ, hp, ⟨hcs, hsc⟩, hnd, hS, h, hk => by
    obtain ⟨f, hf, ht, hh, hr⟩ := mem_evalMatches_cons.1 h
    simp only [names, List.map_cons, Match.unknown_mk, List.nodup_cons] at hnd hS hk
    have hσu : σ u.name = some f.id := by
      rw [evalMatches_frame hr _ hnd.1]; simp [Env.bind]
    have hfr : ∀ y ∈ S, σ y = e.bind u.name f.id y := fun y hy =>
      evalMatches_frame hr _ fun hy' => hS y (.tail _ hy') hy
    refine mem_evalMatches_cons.2 ⟨f, List.mem_filter.2 ⟨hf, hk u.name (by simp) _ hσu f.id (.inl rfl)⟩, ht, ?_,
      eval_part (fun m hm => hp m (.tail _ hm)) hsc hnd.2 (fun x hx hx' => ?_) hr fun x hx => hk x (by
        simp only [names, List.mem_append, List.mem_cons] at hx ⊢; grind)⟩
    · rw [allHold_iff] at hh ⊢
      intro c hc
      cases c with
      | existential b L =>
        obtain ⟨L', e', hL⟩ := (hp _ (.head _) _ hc).resolve_left (by simp [Condition.isPath])
        cases e'
        have := hh _ hc
        simp only [holds, beq_iff_eq, Bool.false_eq, Bool.not_eq_false', List.isEmpty_iff] at this ⊢
        exact eval_part_nil hL this
      | path pc =>
        have hlr := scoped_labelRight hcs hc
        simp only [holds]
        rw [pathHolds_part (fun id hid => hk u.name (by simp) id (hσu ▸ (by simpa [Env.bind] using hid)))
          (fun id hid => hk pc.labelRight (by simp [hlr]) id (by rw [hfr _ hlr]; exact hid))]
        exact hh _ hc
    · rcases List.mem_cons.1 hx' with rfl | hx'
      · exact hnd.1 hx
      · exact hS x (.tail _ hx) hx'

/-! ## Withholding, from contexts that back each feed

The generic argument, for any list of contexts `ctxs` and any part of `g`
that keeps, with their ancestors, the givens and every fact a context binds
where its guards pass. A feed whose labels and filters are each backed by a
context whose guards the feed passes (`Backed`) delivers the same facts from
the part as from `g`, when each guard of a context has a witness context with
fewer guards (`Closed`). -/

/-- A context of a read: its matches have only path conditions, are scoped,
bind each label once and no given; its guards are scoped in it. -/
structure CtxOK (G0 : List Name) (p : List Match × List (List Match)) : Prop where
  paths : PathsOnly p.1
  inScope : ScopedMatches G0 p.1
  nodup : (names p.1).Nodup
  fresh : ∀ x ∈ names p.1, x ∉ G0
  guards : ∀ ns ∈ p.2, ScopedMatches (G0 ++ names p.1) ns

/-- **Each guard of a context has a witness context**: the context's own
matches, some of them, then the guard's level, with fewer guards, each of the
context's, and as a context without the level too. -/
def WitnessClosed (ctxs : List (List Match × List (List Match))) : Prop :=
  ∀ p ∈ ctxs, ∀ ns ∈ p.2, ∃ c gs, (c, gs) ∈ ctxs ∧ (∃ gs' ⊆ gs, (c ++ level ns, gs') ∈ ctxs) ∧ (∀ m ∈ c, m ∈ p.1) ∧
    (∀ n ∈ gs, n ∈ p.2) ∧ gs.length < p.2.length

/-- The feed `F` passes the negative condition `ns` at each tuple at which
its matches hold. -/
def Guards (F ns : List Match) : Prop := ∀ G τ, Sat G τ F → Passes G τ ns

/-- **The contexts back a feed**: each label it binds, a context binds, whose
matches' paths the feed has and whose guards it passes; and each filter of it
is a context's level, after a context whose matches' paths the feed has and
whose guards it passes. -/
structure Backed (ctxs : List (List Match × List (List Match))) (F : List Match) : Prop where
  labels : ∀ x ∈ names F, ∃ p ∈ ctxs, x ∈ names p.1 ∧ (∀ m ∈ p.1, m ∈ F.map Match.paths) ∧ ∀ ns ∈ p.2, Guards F ns
  filters : ∀ L, Condition.existential false L ∈ ncs F → ∃ c gs, (c, gs) ∈ ctxs ∧ (∃ gs' ⊆ gs, (c ++ L, gs') ∈ ctxs) ∧
    (∀ m ∈ c, m ∈ F.map Match.paths) ∧ ∀ ns ∈ gs, Guards F ns

theorem Sat.of_paths {G : Graph} {τ : Env} {F c : List Match} (hs : Sat G τ F) (h : ∀ m ∈ c, m ∈ F.map Match.paths) :
    Sat G τ c := fun m hm => by
  obtain ⟨⟨u, cs⟩, hm', rfl⟩ := List.mem_map.1 (h m hm)
  exact ⟨(hs _ hm').1, fun c hc => (hs _ hm').2 c (List.mem_filter.1 hc).1⟩

theorem Sat.part_sub {g : Graph} {keep : FactId → Bool} {τ : Env} {c : List Match} (hp : PathsOnly c)
    (hs : Sat (g.part keep) τ c) : Sat g τ c := fun m hm =>
  have ⟨⟨f, hf, h⟩, hc⟩ := hs m hm
  ⟨⟨f, (List.mem_filter.1 hf).1, h⟩, fun c hc' => by
    have := hc c hc'
    cases c with
    | path pc => exact pathHolds_mono this
    | existential => simpa [Condition.isPath] using hp m hm _ hc'⟩

theorem agree_of_eval {g : Graph} {env τ : Env} {S : List Name} {c : List Match} (h : τ ∈ evalMatches g env c)
    (hfr : ∀ x ∈ names c, x ∉ S) : Agree S env τ := fun x hx =>
  (evalMatches_frame h x fun hx' => hfr x hx' hx).symm

theorem names_scopeAfter {S : List Name} {c : List Match} {x : Name} : x ∈ scopeAfter S c ↔ x ∈ S ++ names c := by
  rw [scopeAfter_eq]; simp [or_comm]

section
variable {g : Graph} {keep : FactId → Bool} {env : Env} {G0 : List Name} {ctxs : List (List Match × List (List Match))}
  (hok : ∀ p ∈ ctxs, CtxOK G0 p)
  (hk : ∀ p ∈ ctxs, ∀ ρ ∈ evalMatches g env p.1, (∀ ns ∈ p.2, Passes g ρ ns) →
    ∀ x ∈ names p.1, ∀ id, ρ x = some id → KeptBy g keep id)
  (hg : ∀ x ∈ G0, ∀ id, env x = some id → KeptBy g keep id)
include hok hk hg

/-- **A witness of a context's level, at a tuple at which the context's guards
pass, is a witness on the part.** -/
theorem witness_part {c L : List Match} {gs gs' : List (List Match)} (h1 : (c, gs) ∈ ctxs) (hsub : gs' ⊆ gs)
    (h2 : (c ++ L, gs') ∈ ctxs)
    {σ : Env} (hag : Agree G0 env σ) (hs : Sat g σ c) (hp : ∀ ns ∈ gs, Passes g σ ns) {w : Env}
    (hw : w ∈ evalMatches g σ L) : ∃ w', w' ∈ evalMatches (g.part keep) σ L := by
  have ok1 := hok _ h1; have ok2 := hok _ h2
  obtain ⟨ρ, hρ, aρ⟩ := eval_of_sat ok1.inScope hs hag
  have hL := (scopedMatches_append.1 ok2.inScope).2
  have hagS : Agree (scopeAfter G0 c) σ ρ := fun x hx => aρ x (names_scopeAfter.1 hx)
  obtain ⟨w', hw', aw⟩ := evalMatches_agree g L _ σ ρ hL hagS w hw
  have hnd := ok2.nodup; have hfr := ok2.fresh
  rw [names_append] at hnd hfr
  have hLfree : ∀ x ∈ G0 ++ names c, x ∉ names L := fun x hx hxL => by
    rcases List.mem_append.1 hx with hx | hx
    · exact hfr x (List.mem_append_right _ hxL) hx
    · exact (List.nodup_append.1 hnd).2.2 x hx x hxL rfl
  have hfw : ∀ x ∈ G0 ++ names c, w' x = ρ x := fun x hx => evalMatches_frame hw' x (hLfree x hx)
  have hw2 : w' ∈ evalMatches g env (c ++ L) := mem_evalMatches_append.2 ⟨ρ, hρ, hw'⟩
  have hpw : ∀ ns ∈ gs', Passes g w' ns := fun ns hns =>
    passes_agree (fun x hx => (aρ x hx).trans (hfw x hx).symm) (ok1.guards ns (hsub hns)) (hp ns (hsub hns))
  have hkw := hk _ h2 w' hw2 hpw
  have hag2 : Agree G0 env w' := agree_of_eval hw2 ok2.fresh
  have hw3 := eval_part (keep := keep) ok2.paths.shape ok2.inScope ok2.nodup ok2.fresh hw2 fun x hx id hid => by
    rcases List.mem_append.1 hx with hx | hx
    · exact hg x hx id (by rw [hag2 x hx]; exact hid)
    · exact hkw x hx id hid
  obtain ⟨ρ3, hρ3, hw3⟩ := mem_evalMatches_append.1 hw3
  obtain ⟨w'', hw'', -⟩ := evalMatches_agree _ L _ ρ3 σ hL (fun x hx => by
    have hx' := names_scopeAfter.1 hx
    rw [← evalMatches_frame hw3 x (hLfree x hx'), hfw x hx', aρ x hx']) w' hw3
  exact ⟨w'', hw''⟩

/-- **Each guard of a context that passes on the part passes on `g`**, by
induction on the number of guards: a witness on `g` that nothing cancels on
the part lies in a witness context whose guards pass, so the part keeps it. -/
theorem guards_part (hcl : WitnessClosed ctxs) : ∀ n, ∀ p ∈ ctxs, p.2.length < n → ∀ ρ ∈ evalMatches g env p.1,
    (∀ ns ∈ p.2, Passes (g.part keep) ρ ns) → ∀ ns ∈ p.2, Passes g ρ ns
  | 0, _, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, p, hp, hlt, ρ, hρ, hpass, ns, hns => by
    rcases hpass ns hns with hnone | ⟨x, hx, ns', hns', y, hy⟩
    · cases hw : evalMatches g ρ (level ns) with
      | nil => exact .inl hw
      | cons w ws =>
        exfalso
        obtain ⟨c, gs, h1, ⟨gs', hsub, h2⟩, hc, hgs, hl⟩ := hcl p hp ns hns
        have ok := hok _ hp; have ok1 := hok _ h1
        have hag := agree_of_eval hρ ok.fresh
        have hs : Sat g ρ c := (sat_of_eval ok.inScope ok.nodup ok.fresh hρ).of_paths fun m hm => by
          have := (ok.paths m (hc m hm))
          exact List.mem_map.2 ⟨m, hc m hm, by
            obtain ⟨u, cs⟩ := m
            simp only [Match.paths, Match.mk.injEq, true_and]
            exact List.filter_eq_self.2 fun c hc => this c hc⟩
        obtain ⟨ρc, hρc, aρ⟩ := eval_of_sat ok1.inScope hs hag
        have hpc := guards_part hcl n _ h1 (by simp only at hl ⊢; omega) ρc hρc fun n' hn' =>
          passes_agree aρ (ok1.guards n' hn') (hpass n' (hgs n' hn'))
        obtain ⟨w', hw'⟩ := witness_part hok hk hg h1 hsub h2 hag hs
          (fun n' hn' => passes_agree aρ.symm (ok1.guards n' hn') (hpc n' hn')) (w := w) (by rw [hw]; exact .head _)
        simp [hnone] at hw'
    · exact .inr ⟨x, eval_part_sub (pathsOnly_paths _) hx, ns', hns', y, eval_part_sub (pathsOnly_paths _) hy⟩

/-- **A backed feed has the same tuples on the part as on `g`.** -/
theorem feed_part (hcl : WitnessClosed ctxs) {F : List Match} (hb : Backed ctxs F) (hsc : ScopedMatches G0 F)
    (hnd : (names F).Nodup) (hfr : ∀ x ∈ names F, x ∉ G0) (hsh : FeedShape F) (τ : Env) :
    τ ∈ evalMatches (g.part keep) env F ↔ τ ∈ evalMatches g env F := by
  have hpass : ∀ {c gs}, (c, gs) ∈ ctxs → (∀ ns ∈ gs, Guards F ns) → ∀ {G : Graph}, Sat G τ F →
      Agree G0 env τ → ∀ {ρ}, ρ ∈ evalMatches g env c → Agree (G0 ++ names c) τ ρ → ∀ ns ∈ gs, Passes G ρ ns :=
    fun h1 hG _ hs _ _ _ aρ ns hns => passes_agree aρ ((hok _ h1).guards ns hns) (hG ns hns _ _ hs)
  constructor
  · intro hτ
    have hag := agree_of_eval hτ hfr
    have hs' := sat_of_eval hsc hnd hfr hτ
    have hS := (evalMatches_iff F G0 env τ hsc hnd hfr).1 hτ
    refine (evalMatches_iff F G0 env τ hsc hnd hfr).2 ⟨hS.frame, fun m hm => ?_, fun m hm => ?_⟩
    · obtain ⟨f, hf, h⟩ := hS.typed m hm; exact ⟨f, (List.mem_filter.1 hf).1, h⟩
    rw [allHold_iff]
    intro c hc
    have hc' := (allHold_iff _).1 (hS.hold m hm) c hc
    rcases hsh m hm c hc with hp | ⟨L, rfl, hL⟩
    · cases c with
      | path pc => exact pathHolds_mono hc'
      | existential => simp [Condition.isPath] at hp
    simp only [holds, beq_iff_eq, Bool.false_eq, Bool.not_eq_false', List.isEmpty_iff] at hc' ⊢
    refine List.eq_nil_iff_forall_not_mem.2 fun w hw => ?_
    obtain ⟨c, gs, h1, ⟨gs', hsub, h2⟩, hcF, hG⟩ := hb.filters L (List.mem_flatMap.2 ⟨m, hm, List.mem_filter.2 ⟨hc, rfl⟩⟩)
    have ok1 := hok _ h1
    have hs : Sat g τ c := (hs'.of_paths hcF).part_sub ok1.paths
    obtain ⟨ρ, hρ, aρ⟩ := eval_of_sat ok1.inScope hs hag
    have hpg := guards_part hok hk hg hcl _ _ h1 (Nat.lt_succ_self _) ρ hρ (hpass h1 hG hs' hag hρ aρ)
    obtain ⟨w', hw'⟩ := witness_part hok hk hg h1 hsub h2 hag hs
      (fun ns hns => passes_agree aρ.symm (ok1.guards ns hns) (hpg ns hns)) hw
    simp [hc'] at hw'
  · intro hτ
    have hag := agree_of_eval hτ hfr
    have hs := sat_of_eval hsc hnd hfr hτ
    refine eval_part hsh hsc hnd hfr hτ fun x hx id hid => ?_
    rcases List.mem_append.1 hx with hx | hx
    · exact hg x hx id (by rw [hag x hx]; exact hid)
    obtain ⟨p, hp, hxp, hpF, hG⟩ := hb.labels x hx
    have ok := hok _ hp
    obtain ⟨ρ, hρ, aρ⟩ := eval_of_sat ok.inScope (hs.of_paths hpF) hag
    exact hk _ hp ρ hρ (hpass hp hG hs hag hρ aρ) x hxp id (by rw [← aρ x (List.mem_append_right _ hxp)]; exact hid)

end

/-! ## The contexts of a read -/

theorem passes_iff {g : Graph} {σ : Env} {ns : List Match} : passes g σ ns = true ↔ Passes g σ ns := by
  simp only [passes, Passes, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.ne_nil_iff_exists_cons]
  constructor <;> rintro (h | ⟨x, hx, n, hn, h⟩)
  · exact .inl h
  · obtain ⟨y, _, e⟩ := h; exact .inr ⟨x, hx, n, hn, y, e ▸ .head _⟩
  · exact .inl h
  · obtain ⟨y, hy⟩ := h; exact .inr ⟨x, hx, n, hn, List.ne_nil_iff_exists_cons.1 (List.ne_nil_of_mem hy)⟩

/-- **Contexts that back each feed withhold the details of every excluded
entity**: if each context of `s` is hygienic and has, for each guard, a
witness context with fewer guards, then each feed whose labels and filters
the contexts back (`Backed`), scoped, binding each label once and no given,
delivers from any part of a graph that keeps what `s` reaches what it
delivers from the graph. -/
theorem withholds_of_backed {s : Specification} {Fs : List Specification}
    (hok : ∀ p ∈ s.contexts, CtxOK (s.given.map (·.name)) p) (hcl : WitnessClosed s.contexts)
    (hF : ∀ f ∈ Fs, Backed s.contexts f.matchList ∧ ScopedMatches (s.given.map (·.name)) f.matchList ∧
      (names f.matchList).Nodup ∧ (∀ x ∈ names f.matchList, x ∉ s.given.map (·.name)) ∧ FeedShape f.matchList) :
    Withholds s Fs := by
  intro g env keep hkeep f hf φ
  have hkept : ∀ id ∈ s.reachedBound g env, KeptBy g keep id := fun id hid a ha =>
    hkeep a (ha.elim (· ▸ self_mem_ancestorsOf hid) fun ha => ancestorsOf_complete ha (self_mem_ancestorsOf hid))
  have hk : ∀ p ∈ s.contexts, ∀ ρ ∈ evalMatches g env p.1, (∀ ns ∈ p.2, Passes g ρ ns) →
      ∀ x ∈ names p.1, ∀ id, ρ x = some id → KeptBy g keep id := fun p hp ρ hρ hps x hx id hid =>
    hkept id (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, List.mem_flatMap.2 ⟨ρ,
      List.mem_filter.2 ⟨hρ, List.all_eq_true.2 fun ns hns => passes_iff.2 (hps ns hns)⟩,
      List.mem_filterMap.2 ⟨x, hx, hid⟩⟩⟩))
  have hg : ∀ x ∈ s.given.map (·.name), ∀ id, env x = some id → KeptBy g keep id := fun x hx id hid => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    exact hkept id (List.mem_append_left _ (List.mem_filterMap.2 ⟨l, hl, hid⟩))
  obtain ⟨hb, hsc, hnd, hfr, hsh⟩ := hF f hf
  simp only [deliver, Specification.tuples, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_flatten,
    List.mem_map, feed_part hok hk hg hcl hb hsc hnd hfr hsh]

/-! ## The check -/

/-- `==` on matches is equality. -/
theorem Match.eq_of_beq' {a b : Match} (h : (a == b) = true) : a = b := by
  have := Match.eq_of_beqList (a := [a]) (b := [b]) h; simpa using this

theorem mem_of_any_beqList {n : List Match} {l : List (List Match)} (h : ∃ n' ∈ l, Match.beqList n n' = true) :
    n ∈ l := by
  obtain ⟨n', hn', e⟩ := h; exact Match.eq_of_beqList e ▸ hn'

theorem mem_paths_of_any {F : List Match} {m : Match} (h : ∃ m' ∈ F, (m'.paths == m) = true) : m ∈ F.map Match.paths := by
  obtain ⟨m', hm', e⟩ := h; exact List.mem_map.2 ⟨m', hm', Match.eq_of_beq' e⟩

/-- The labels the path conditions of `ms` name on their right. -/
def rightsOf (ms : List Match) : List Name :=
  ms.flatMap fun m => m.conditions.flatMap fun
    | .path pc => [pc.labelRight]
    | .existential .. => []

/-- Every list of matches with only path conditions is scoped in a list that
holds each label a path condition names on its right. -/
theorem scoped_of_rights : ∀ {L : List Match} {S : List Name}, PathsOnly L →
    (∀ m ∈ L, ∀ pc, Condition.path pc ∈ m.conditions → pc.labelRight ∈ S) → ScopedMatches S L
  | [], _, _, _ => trivial
  | .mk u cs :: rest, S, hp, h => by
    refine ⟨?_, scoped_of_rights (fun m hm => hp m (.tail _ hm)) fun m hm pc hpc => .tail _ (h m (.tail _ hm) pc hpc)⟩
    have : ∀ cs' : List Condition, (∀ c ∈ cs', c ∈ cs) → ScopedConditions (u.name :: S) S cs' := by
      intro cs' hcs'
      induction cs' with
      | nil => trivial
      | cons c cs' ih =>
        refine ⟨?_, ih fun c hc => hcs' c (.tail _ hc)⟩
        cases c with
        | path pc => exact h _ (.head _) pc (hcs' _ (.head _))
        | existential => simpa [Condition.isPath] using hp _ (.head _) _ (hcs' _ (.head _))
    exact this cs fun _ h => h

/-- A feed that holds a state of a negative condition passes it. -/
theorem guards_of_guardedBy {F ns : List Match} (h : guardedBy F ns = true) : Guards F ns := by
  intro G τ hs
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain ⟨m, hm, h⟩ := List.any_eq_true.1 h
    obtain ⟨c, hc, e⟩ := List.any_eq_true.1 h
    cases Condition.eq_of_beq' e
    exact .inl (by simpa [holds] using (hs m hm).2 _ hc)
  · obtain ⟨ns', hns', h⟩ := List.any_eq_true.1 h
    have hp : PathsOnly (level ns ++ level ns') := by
      rw [level, level, ← List.map_append]; exact pathsOnly_paths _
    obtain ⟨ρ, hρ, -⟩ := eval_of_sat (S := rightsOf (level ns ++ level ns'))
      (scoped_of_rights hp fun m hm pc hpc => List.mem_flatMap.2 ⟨m, hm, List.mem_flatMap.2 ⟨_, hpc, by simp⟩⟩)
      (hs.of_paths fun m hm => mem_paths_of_any (List.any_eq_true.1 (List.all_eq_true.1 h m hm))) (e := τ)
      fun _ _ => rfl
    obtain ⟨x, hx, hy⟩ := mem_evalMatches_append.1 hρ
    exact .inr ⟨x, hx, ns', hns', ρ, hy⟩

theorem backed_of_backedBy {ctxs : List (List Match × List (List Match))} {F : List Match}
    (h : backedBy ctxs F = true) : Backed ctxs F := by
  simp only [backedBy, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hl, hf⟩ := h
  refine ⟨fun x hx => ?_, fun L hL => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    obtain ⟨p, hp, ⟨⟨y, hy, e⟩, hc⟩, hg⟩ := hl m hm
    exact ⟨p, hp, List.mem_map.2 ⟨y, hy, beq_iff_eq.1 e⟩, fun m hm => mem_paths_of_any (hc m hm),
      fun ns hns => guards_of_guardedBy (hg ns hns)⟩
  · obtain ⟨m, hm, hc⟩ := List.mem_flatMap.1 hL
    have := hf m hm _ (List.mem_filter.1 hc).1
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at this
    obtain ⟨p, hp, ⟨hc, hg⟩, q, hq, e, hsub⟩ := this
    refine ⟨p.1, p.2, hp, ⟨q.2, fun n hn => mem_of_any_beqList (hsub n hn), Match.eq_of_beqList e ▸ hq⟩,
      fun m hm => mem_paths_of_any (hc m hm), fun ns hns => guards_of_guardedBy (hg ns hns)⟩

theorem witnessClosed_iff {ctxs : List (List Match × List (List Match))} (h : witnessClosed ctxs = true) :
    WitnessClosed ctxs := by
  intro p hp ns hns
  simp only [witnessClosed, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨q, hq, ⟨⟨hl, hc⟩, hg⟩, r, hr, e, hsub⟩ := h p hp ns hns
  exact ⟨q.1, q.2, hq, ⟨r.2, fun n hn => mem_of_any_beqList (hsub n hn), Match.eq_of_beqList e ▸ hr⟩,
    fun m hm => by obtain ⟨m', hm', e⟩ := hc m hm; exact Match.eq_of_beq' e ▸ hm',
    fun n hn => mem_of_any_beqList (hg n hn), hl⟩

theorem ctxOK_of_contextOK {G0 : List Name} {p : List Match × List (List Match)} (h : contextOK G0 p = true) :
    CtxOK G0 p := by
  simp only [contextOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, hs⟩, hnd⟩, hfr⟩, hg⟩ := h
  exact ⟨fun m hm c hc => hp m hm c hc, isScopedMatches_spec _ _ hs, hnd,
    fun x hx => by obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx; simpa using hfr m hm,
    fun ns hns => isScopedMatches_spec _ _ (hg ns hns)⟩

theorem feedOK_sound {G0 : List Name} {F : List Match} (h : feedOK G0 F = true) :
    FeedShape F ∧ ScopedMatches G0 F ∧ (names F).Nodup ∧ ∀ x ∈ names F, x ∉ G0 := by
  simp only [feedOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hsh, hs⟩, hnd⟩, hfr⟩ := h
  refine ⟨fun m hm c hc => ?_, isScopedMatches_spec _ _ hs, hnd,
    fun x hx => by obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx; simpa using hfr m hm⟩
  have := hsh m hm c hc
  cases c with
  | path => exact .inl rfl
  | existential b L =>
    cases b with
    | true => simp at this
    | false => exact .inr ⟨L, rfl, fun m hm c hc => List.all_eq_true.1 (List.all_eq_true.1 this m hm) c hc⟩

/-- **The check is sound: feeds that pass `withholdChecks` withhold the details
of every excluded entity of the read, on every graph.** -/
theorem withholds_of_checks {s : Specification} {Fs : List Specification} (h : withholdChecks s Fs = true) :
    Withholds s Fs := by
  simp only [withholdChecks, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hok, hcl⟩, hF⟩ := h
  refine withholds_of_backed (fun p hp => ctxOK_of_contextOK (hok p hp)) (witnessClosed_iff hcl) fun f hf => ?_
  obtain ⟨hb, ho⟩ := hF f hf
  obtain ⟨hsh, hsc, hnd, hfr⟩ := feedOK_sound ho
  exact ⟨backed_of_backedBy hb, hsc, hnd, hfr, hsh⟩

theorem Withholds.sub {s : Specification} {Fs Fs' : List Specification} (h : Withholds s Fs) (hs : ∀ f ∈ Fs', f ∈ Fs) :
    Withholds s Fs' := fun g env keep hk f hf => h g env keep hk f (hs f hf)

/-- **A rule's feeds withhold the details of every entity its share excludes**,
cut by `dep`, when the feeds of its share's renamed feed form so cut pass the
check: a rule's feeds are some of those. -/
theorem Rule.feedsBy_withholds {dep : Cutting} {R : Rule}
    (h : withholdChecks (withDistinctLabels R.share.feedForm) (buildFeedsBy dep (withDistinctLabels R.share.feedForm)) = true) :
    Withholds (withDistinctLabels R.share.feedForm) (R.feedsBy dep) :=
  (withholds_of_checks h).sub fun f hf => by
    unfold Rule.feedsBy at hf
    split at hf
    · exact (List.mem_filter.1 hf).1
    · simp at hf

end JinagaSpec
