import JinagaSpec.Feeds
import JinagaSpec.Proofs.Fresh
import JinagaSpec.Proofs.Reorder

/-!
# Feeds

* `levelFeeds_written`, `negFeeds_written`: cut as written, the walk reads
  neither the level's context, nor the matches before the unit, nor the cut.
* `buildFeedsBy_feedShape`: a feed, whichever `Cutting`, has path conditions, and
  negative conditions over matches with only path conditions.
* `feed_antitone`: so a tuple that is new to a feed binds a new fact, which is
  what paging by bookmark needs (`Proofs/Cursor.lean`).
-/
namespace JinagaSpec

theorem flatten_append : ∀ (a b : List Match), flatten (a ++ b) = flatten a ++ flatten b
  | [], _ => by simp [flatten, flattenMatches]
  | .mk u cs :: a, b => by
    simp only [flatten, List.cons_append, flattenMatches_cons, List.append_assoc]
    rw [show flattenMatches (fun _ => true) (a ++ b) = flatten (a ++ b) from rfl, flatten_append a b]

theorem level_append (a b : List Match) : level (a ++ b) = level a ++ level b := by
  simp [level, flatten_append]

theorem negativesOf_append (a b : List Match) : negativesOf (a ++ b) = negativesOf a ++ negativesOf b := by
  simp [negativesOf, flatten_append]

/-- A map of lists of matches that sends `++` to `++` (`level`, `negativesOf`,
`flatten`) keeps a sublist a sublist. -/
theorem sublist_of_append_hom {β : Type} {f : List Match → List β} (hf : ∀ a b, f (a ++ b) = f a ++ f b)
    {a b : List Match} (h : a.Sublist b) : (f a).Sublist (f b) := by
  induction h with
  | slnil => exact .refl _
  | @cons l1 l2 x _ ih => rw [show x :: l2 = [x] ++ l2 from rfl, hf]; exact ih.trans (List.sublist_append_right _ _)
  | @cons_cons l1 l2 x _ ih =>
    rw [show x :: l1 = [x] ++ l1 from rfl, show x :: l2 = [x] ++ l2 from rfl, hf, hf]; exact ih.append_left _

/-- One step of the walk of a unit's negative conditions, any cut. -/
theorem negFeeds_cons (dep : Cutting) (k : List Match → List (List Match)) (c : Cut) (Q ns : List Match)
    (rest : List (List Match)) :
    negFeeds dep k c Q (ns :: rest) =
      (cutAt dep c Q ns ++ level ns) :: (negFeeds dep k (c.next ns none) (addLast (.existential false (level ns)) Q) rest ++
        (negativesOf ns).attach.flatMap fun ⟨ns', _⟩ =>
          levelFeeds dep (fun Q' => negFeeds dep k (c.next ns (some (Q'.drop Q.length))) Q' rest)
            (cutAt dep c Q ns ++ level ns) (Q ++ level ns) [] ns') := by
  rw [negFeeds]

/-- Cut as written, an excluding feed is the feed so far, then the condition's
level. -/
theorem negFeeds_false (k : List Match → List (List Match)) (c : Cut) (Q ns : List Match)
    (rest : List (List Match)) :
    negFeeds .written k c Q (ns :: rest) =
      (Q ++ level ns) :: (negFeeds .written k (c.next ns none) (addLast (.existential false (level ns)) Q) rest ++
        (negativesOf ns).attach.flatMap fun ⟨ns', _⟩ =>
          levelFeeds .written (fun Q' => negFeeds .written k (c.next ns (some (Q'.drop Q.length))) Q' rest)
            (Q ++ level ns) (Q ++ level ns) [] ns') :=
  negFeeds_cons .written k c Q ns rest

theorem levelFeeds_append (dep : Cutting) (k : List Match → List (List Match)) (X : List Match) :
    ∀ (P before a b : List Match), levelFeeds dep k X P before (a ++ b) =
      levelFeeds dep (fun Q => levelFeeds dep k X Q (before ++ a) b) X P before a
  | P, before, [], b => by simp [levelFeeds]
  | P, before, m :: a, b => by
    rw [List.cons_append, levelFeeds, levelFeeds]
    congr 1
    funext Q
    rw [levelFeeds_append dep k X Q (before ++ [m]) a b]
    simp

mutual
  /-- Cut as written, a walk reads neither the level's context, nor the
  matches before it, nor the cut. -/
  theorem levelFeeds_written :
      ∀ (k : List Match → List (List Match)) (X X' P before before' ms : List Match),
        levelFeeds .written k X P before ms = levelFeeds .written k X' P before' ms
    | k, X, X', P, before, before', [] => by simp [levelFeeds]
    | k, X, X', P, before, before', m :: rest => by
      rw [levelFeeds, levelFeeds, negFeeds_written _ _ (Cut.unit Cutting.written.purges X' P (Cutting.written.hostsOf before') m m)]
      exact congrArg (negFeeds .written · _ _ _) (funext fun Q => levelFeeds_written k X X' Q _ _ rest)
  termination_by _ _ _ _ _ _ ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  theorem negFeeds_written :
      ∀ (k : List Match → List (List Match)) (c c' : Cut) (Q : List Match) (negs : List (List Match)),
        negFeeds .written k c Q negs = negFeeds .written k c' Q negs
    | k, c, c', Q, [] => by simp [negFeeds]
    | k, c, c', Q, ns :: rest => by
      rw [negFeeds_false, negFeeds_false, negFeeds_written k _ (c'.next ns none)]
      refine congrArg (_ :: ·) (congrArg (_ ++ ·) (congrArg (List.flatMap · _) (funext fun ⟨ns', _⟩ => ?_)))
      exact congrArg (levelFeeds .written · _ _ _ ns') (funext fun Q' => negFeeds_written k _ _ Q' rest)
  termination_by _ _ _ _ negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

/-- Cut as written, a walk of a level as one with no context and nothing before it. -/
theorem levelFeeds_written_nil (k : List Match → List (List Match)) (X P before ms : List Match) :
    levelFeeds .written k X P before ms = levelFeeds .written k [] P [] ms :=
  levelFeeds_written k X [] P before [] ms

/-- Every condition of the matches is a path condition. -/
def PathsOnly (ms : List Match) : Prop := ∀ m ∈ ms, ∀ c ∈ m.conditions, c.isPath = true

theorem pathsOnly_paths (ms : List Match) : PathsOnly (ms.map Match.paths) := by
  intro m hm c hc
  obtain ⟨⟨u, cs⟩, -, rfl⟩ := List.mem_map.mp hm
  exact (List.mem_filter.mp hc).2

/-- Every condition is a path condition, or a negative condition over matches
with only path conditions: the one level of negative condition that paging by
bookmark allows. -/
def FeedConditions (cs : List Condition) : Prop :=
  ∀ c ∈ cs, c.isPath = true ∨ ∃ ns, c = .existential false ns ∧ PathsOnly ns

def FeedShape (ms : List Match) : Prop := ∀ m ∈ ms, FeedConditions m.conditions

theorem FeedShape.append {a b : List Match} (ha : FeedShape a) (hb : FeedShape b) : FeedShape (a ++ b) :=
  fun m hm => (List.mem_append.mp hm).elim (ha m) (hb m)

theorem PathsOnly.shape {a : List Match} (h : PathsOnly a) : FeedShape a :=
  fun m hm c hc => Or.inl (h m hm c hc)

theorem addLast_shape {ns : List Match} (hns : PathsOnly ns) :
    ∀ {ms : List Match}, FeedShape ms → FeedShape (addLast (.existential false ns) ms)
  | [], _ => by simp [addLast, FeedShape]
  | [.mk u cs], h => by
    intro m hm c hc
    simp [addLast, Match.addCondition] at hm; subst hm
    rcases List.mem_append.mp hc with hc | hc
    · exact h _ (List.mem_singleton_self _) c hc
    · simp at hc; subst hc; exact Or.inr ⟨ns, rfl, hns⟩
  | m :: m' :: ms, h => by
    rw [show addLast (.existential false ns) (m :: m' :: ms) = m :: addLast (.existential false ns) (m' :: ms) from rfl]
    exact FeedShape.append (a := [m]) (fun x hx => h x (by simp_all))
      (addLast_shape hns fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Each match of the cut's base, and of what each restored condition added,
has one level of negative condition, over matches with only path
conditions. -/
def Cut.Shaped (c : Cut) : Prop := (∀ s ∈ c.states, ∀ ms, s.2.2 = some ms → FeedShape ms) ∧
  ∀ seed, FeedShape (c.baseOf seed)

theorem foldl_state_shape : ∀ (sts : List (Name × List Match × Option (List Match))) {L : List Match},
    FeedShape L → (∀ s ∈ sts, ∀ ms, s.2.2 = some ms → FeedShape ms) → FeedShape (sts.foldl Cut.state L)
  | [], _, hL, _ => hL
  | (x, ns, st) :: sts, L, hL, h => foldl_state_shape sts
    (by
      cases st with
      | none => exact addLast_shape (pathsOnly_paths _) hL
      | some ms => exact hL.append (h _ List.mem_cons_self ms rfl))
    fun s hs => h s (List.mem_cons_of_mem _ hs)

theorem Cut.Shaped.feedAt {c : Cut} (h : c.Shaped) (seed : Match) : FeedShape (c.feedAt seed) :=
  foldl_state_shape _ (h.2 seed) fun s hs => h.1 s (List.mem_filter.mp hs).1

theorem Cut.Shaped.cutAt {c : Cut} (h : c.Shaped) {Q : List Match} (hQ : FeedShape Q) (dep : Cutting) (N : List Match) :
    FeedShape (cutAt dep c Q N) := by
  cases dep
  · exact hQ
  all_goals exact h.feedAt _

theorem Cut.Shaped.next {c : Cut} (h : c.Shaped) (ns : List Match) {st : Option (List Match)}
    (hst : ∀ ms, st = some ms → FeedShape ms) : (c.next ns st).Shaped :=
  ⟨fun s hs ms he => by
    rcases List.mem_append.mp hs with hs | hs
    · exact h.1 s hs ms he
    · simp at hs; subst hs; exact hst ms he, h.2⟩

theorem FeedShape.drop {Q : List Match} (h : FeedShape Q) (n : Nat) : FeedShape (Q.drop n) :=
  fun m hm => h m (List.mem_of_mem_drop hm)

mutual
  theorem levelFeeds_shape (dep : Cutting) (k : List Match → List (List Match))
      (hk : ∀ Q, FeedShape Q → ∀ F ∈ k Q, FeedShape F) :
      ∀ (X P before ms : List Match), FeedShape X → FeedShape P → ∀ F ∈ levelFeeds dep k X P before ms, FeedShape F
    | X, P, before, [], _, hP, F, hF => by rw [levelFeeds] at hF; exact hk P hP F hF
    | X, P, before, m :: rest, hX, hP, F, hF => by
      rw [levelFeeds] at hF
      exact negFeeds_shape dep _ (fun Q hQ F hF => levelFeeds_shape dep k hk X Q _ rest hX hQ F hF) _ _ _
        ⟨by simp [Cut.unit], fun _ => (hX.append fun x hx => hP x (List.mem_filter.mp hx).1).append (pathsOnly_paths _).shape⟩
        (hP.append (pathsOnly_paths _).shape) F hF
  termination_by _ _ _ ms => (sizeOf ms, 0)
  decreasing_by level_decreasing

  theorem negFeeds_shape (dep : Cutting) (k : List Match → List (List Match))
      (hk : ∀ Q, FeedShape Q → ∀ F ∈ k Q, FeedShape F) :
      ∀ (c : Cut) (Q : List Match) (negs : List (List Match)), c.Shaped → FeedShape Q →
        ∀ F ∈ negFeeds dep k c Q negs, FeedShape F
    | c, Q, [], _, hQ, F, hF => by rw [negFeeds] at hF; exact hk Q hQ F hF
    | c, Q, ns :: rest, hc, hQ, F, hF => by
      rw [negFeeds] at hF
      have hE : FeedShape (cutAt dep c Q ns ++ level ns) := FeedShape.append (hc.cutAt hQ dep ns) (pathsOnly_paths _).shape
      rcases List.mem_cons.mp hF with rfl | hF
      · exact hE
      rcases List.mem_append.mp hF with hF | hF
      · exact negFeeds_shape dep k hk _ _ rest (hc.next ns (by simp)) (addLast_shape (pathsOnly_paths _) hQ) F hF
      · obtain ⟨⟨ns', hns'⟩, -, hF⟩ := List.mem_flatMap.mp hF
        exact levelFeeds_shape dep _ (fun Q' hQ' F hF => negFeeds_shape dep k hk _ Q' rest
          (hc.next ns fun ms he => by cases he; exact hQ'.drop _) hQ' F hF) _ _ [] ns' hE
          (hQ.append (pathsOnly_paths _).shape) F hF
  termination_by _ _ negs => (maxSize negs, negs.length)
  decreasing_by neg_decreasing
end

/-- The feeds of a specification whose projection holds no child
specification, whichever `Cutting`. -/
def flatFeeds (dep : Cutting) (s : Specification) : List Specification :=
  feedsOf s (levelFeeds dep (fun P => [P]) [] [] [] s.matchList)

/-- Every flat feed has one level of negative condition, over matches with only
path conditions. -/
theorem flatFeeds_feedShape (dep : Cutting) (s : Specification) : ∀ f ∈ flatFeeds dep s, FeedShape f.matchList := by
  intro f hf
  obtain ⟨hf, -⟩ := List.mem_filter.mp hf
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hf
  exact levelFeeds_shape dep _ (fun Q hQ F hF => by simp at hF; exact hF ▸ hQ) [] [] [] s.matchList
    (by simp [FeedShape]) (by simp [FeedShape]) F hF

theorem projectionFeeds_shape (dep : Cutting) :
    ∀ (p : Projection) (P : List Match), FeedShape P → ∀ F ∈ projectionFeeds dep p P, FeedShape F
  | p, P, hP, F, hF => by
    rw [projectionFeeds] at hF
    simp only [List.mem_cons, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hF
    rcases hF with rfl | ⟨c, hc, hF⟩
    · exact hP
    · exact levelFeeds_shape dep _ (projectionFeeds_shape dep c.2) P P [] c.1 hP hP F hF
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children ‹_›

/-- **Append-only.** Every feed, whichever `Cutting`, has one level of negative
condition, over matches with only path conditions. -/
theorem buildFeedsBy_feedShape (dep : Cutting) (s : Specification) : ∀ f ∈ buildFeedsBy dep s, FeedShape f.matchList := by
  intro f hf
  obtain ⟨hf, -⟩ := List.mem_filter.mp hf
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hf
  exact levelFeeds_shape dep _ (projectionFeeds_shape dep _) [] [] [] s.matchList
    (by simp [FeedShape]) (by simp [FeedShape]) F hF

/-! ## A new tuple binds a new fact -/

variable {g : Graph} {B : List Fact}

/-- Every label the environment binds names a fact outside the batch. -/
def Settled (B : List Fact) (env : Env) : Prop := ∀ n id, env n = some id → Outside B id

theorem Settled.bind {env : Env} (h : Settled B env) {n : Name} {id : FactId} (hid : Outside B id) :
    Settled B (env.bind n id) := by
  intro x i hx
  by_cases hxn : x = n
  · simp [Env.bind, hxn] at hx; exact hx ▸ hid
  · exact h x i (by simpa [Env.bind, hxn] using hx)

theorem allHold_paths_fresh (hf : Fresh g B) {env : Env} (henv : Settled B env) {u : Name} :
    ∀ {cs : List Condition}, (∀ c ∈ cs, c.isPath = true) → allHold (g ++ B) env u cs = allHold g env u cs
  | [], _ => rfl
  | .path pc :: cs, h => by
    simp only [allHold, holds, pathHolds_fresh hf pc (henv u) (henv pc.labelRight),
      allHold_paths_fresh hf henv fun c hc => h c (List.mem_cons_of_mem _ hc)]
  | .existential .. :: _, h => by simp [Condition.isPath] at h

/-- Matches with only path conditions keep every solution when a fresh batch
arrives. -/
theorem evalMatches_paths_mono (hf : Fresh g B) :
    ∀ {ms : List Match} {env σ : Env}, PathsOnly ms → Settled B env →
      σ ∈ evalMatches g env ms → σ ∈ evalMatches (g ++ B) env ms
  | [], _, _, _, _, h => h
  | .mk u cs :: rest, env, σ, hp, henv, h => by
    obtain ⟨f, hfg, ht, hc, hr⟩ := mem_evalMatches_cons.mp h
    have henv' := henv.bind (n := u.name) fun b hb => hf.idNew f hfg b hb
    refine mem_evalMatches_cons.mpr ⟨f, List.mem_append_left _ hfg, ht, ?_, ?_⟩
    · rw [allHold_paths_fresh hf henv' (cs := cs) fun c hc => hp _ (List.mem_cons_self ..) c hc]; exact hc
    · exact evalMatches_paths_mono hf (fun m hm => hp m (List.mem_cons_of_mem _ hm)) henv' hr

/-- A feed's conditions, true after a fresh batch arrives at an environment that
binds no fact of the batch, were true before: a path condition reads the same,
and a negative condition over path conditions only loses solutions going back. -/
theorem allHold_feed (hf : Fresh g B) {env : Env} (henv : Settled B env) {u : Name} :
    ∀ {cs : List Condition}, FeedConditions cs → allHold (g ++ B) env u cs = true → allHold g env u cs = true
  | [], _, _ => rfl
  | c :: cs, hs, h => by
    simp only [allHold, Bool.and_eq_true] at h ⊢
    refine ⟨?_, allHold_feed hf henv (fun c hc => hs c (List.mem_cons_of_mem _ hc)) h.2⟩
    rcases hs c (List.mem_cons_self ..) with hc | ⟨ns, rfl, hns⟩
    · have := allHold_paths_fresh hf henv (u := u) (cs := [c]) (by simpa using hc)
      simp only [allHold, Bool.and_true] at this
      exact this ▸ h.1
    · have h1 := h.1
      simp only [holds] at h1 ⊢
      cases h2 : evalMatches g env ns with
      | nil => rfl
      | cons σ _ =>
        have := evalMatches_paths_mono hf hns henv (h2 ▸ List.mem_cons_self ..)
        cases h3 : evalMatches (g ++ B) env ns with
        | nil => rw [h3] at this; simp at this
        | cons => rw [h3] at h1; simp at h1

/-- A solution after a fresh batch arrives, of a feed's matches, that binds no
fact of the batch, was a solution before. -/
theorem evalMatches_paths_antitone (hf : Fresh g B) :
    ∀ {ms : List Match} {env e : Env}, FeedShape ms → (names ms).Nodup → Settled B env →
      e ∈ evalMatches (g ++ B) env ms → Settled B e → e ∈ evalMatches g env ms
  | [], _, _, _, _, _, h, _ => h
  | .mk u cs :: rest, env, e, hp, hnd, henv, h, he => by
    obtain ⟨f, hfg, ht, hc, hr⟩ := mem_evalMatches_cons.mp h
    have hnd' : u.name ∉ names rest ∧ (names rest).Nodup := by simpa [names] using hnd
    have hout : Outside B f.id := he _ _ (by rw [evalMatches_frame hr u.name hnd'.1]; simp [Env.bind])
    have henv' := henv.bind (n := u.name) hout
    have hfg' : f ∈ g := (List.mem_append.mp hfg).resolve_right fun hb => hout f hb rfl
    exact mem_evalMatches_cons.mpr ⟨f, hfg', ht, allHold_feed hf henv' (hp _ (List.mem_cons_self ..)) hc,
      evalMatches_paths_antitone hf (fun m hm => hp m (List.mem_cons_of_mem _ hm)) hnd'.2 henv' hr he⟩

/-- A tuple a feed finds after a fresh batch arrives, none of whose facts is in
the batch, is a tuple the feed found before. This is what lets a replicator
page a feed by a bookmark: a tuple that is new to a feed binds a new fact. -/
theorem feed_antitone (hf : Fresh g B) {f : Specification} (hp : FeedShape f.matchList)
    (hnd : (names f.matchList).Nodup) {env : Env} (henv : Settled B env) {t : List FactId}
    (ht : t ∈ f.tuples (g ++ B) env) (hout : ∀ id ∈ t, Outside B id) : t ∈ f.tuples g env := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  refine List.mem_map.mpr ⟨e, evalMatches_paths_antitone hf hp hnd henv he ?_, rfl⟩
  intro n id hn
  by_cases hm : n ∈ names f.matchList
  · exact hout id (List.mem_filterMap.mpr ⟨n, hm, hn⟩)
  · exact henv n id (by rw [← evalMatches_frame he n hm]; exact hn)

theorem mem_deliver {Fs : List Specification} {G : Graph} {env : Env} {id : FactId} :
    id ∈ deliver Fs G env ↔ ∃ f ∈ Fs, ∃ t ∈ f.tuples G env, id ∈ t := by
  simp [deliver, List.mem_flatMap, List.mem_flatten]

/-- A tuple binds one fact for each match. -/
theorem length_tuple {f : Specification} {G : Graph} {env : Env} {t : List FactId} (h : t ∈ f.tuples G env) :
    t.length ≤ f.matchList.length := by
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

end JinagaSpec
