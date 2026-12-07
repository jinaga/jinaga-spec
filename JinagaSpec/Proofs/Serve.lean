import JinagaSpec.Serve
import JinagaSpec.Proofs.Correspond
import JinagaSpec.Proofs.FactRead
import JinagaSpec.Proofs.DistinctLabels
import JinagaSpec.Proofs.Locality
import JinagaSpec.Proofs.Repeated

/-!
# What a replica receives (jinaga-spec#88, T1, T2, T3, T7)

For a reader `u` (a user, or `none` for an anonymous reader, jinaga-spec#118)
and a store `g`, a fact is *tupled* (`Policy.Tupled`) when it is in a tuple of
a feed of some rule (`Rule.writingFeeds`: the feeds of each writing of its
share specification that connects every feed), run with givens `a` under which
the rule names `u` (`Rule.Names`: it has no user query, or `u` is a user its
user query, run with `a`, yields). For an anonymous reader, that is the rules
with no user query (`Policy.tupled_none`). It is *relevant*
(`Policy.Relevant`) when it is tupled or an ancestor of a tupled fact. This
is what `u` may receive.

* **T1** `feed_relevant`: every fact a page of a feed gives `u` on `g` is
  tupled, on the store at the time of the page. The step is
  `covers_tupled`: a feed that corresponds to a rule feed
  (`correspondences_sound`) has a tuple of the rule feed holding each fact
  of each of its tuples.
* **T2** `load_served`: every fact `/load` gives `u` was named by a page
  served to `u`, or is an ancestor of one; `serve_served` that a session
  records a page's facts, and only those, against the user it served.
  `ancestorsOf_complete` is the converse for the walk: it reaches every
  ancestor, which T6 for `/load` uses (`load_local`).
* **T3** `reads_relevant`: an admitted read of a bound proof returns what its
  specification reads on any part of the store that holds every relevant
  fact, its givens and every ancestor of them: the rest of the store, fresh
  to that part, changes nothing (`feeds_cover_renamed`). So per-feed
  permission is enough for facts.
* **T7** `feed_own`: a rule's own feed, requested bound (`Proof.bound`: a
  feed that is not is answered 400) with the facts of givens under which
  the rule names `u`, is served to `u`, if the feed is canonical
  (`Specification.canonical`) and uses every given the user query reads.
  Through `correspondences_refl`, which holds of every canonical
  specification.
-/
namespace JinagaSpec

variable {g : Graph}

/-- `x` is in a tuple of a feed of a writing of a rule's share specification
that connects every feed (`Rule.writingFeeds`), run with givens under which
the rule names `u`. Every such feed, not only the one of each class
`Rule.established` keeps: their tuples hold the same facts, but no theorem
says so, and T6 (`binds_local`) reads the feeds of one writing. -/
def Policy.Tupled (P : Policy) (g : Graph) (u : Option User) (x : FactId) : Prop :=
  ∃ R ∈ P.rules, ∃ a, R.Names g u a ∧ ∃ f' ∈ R.writingFeeds, ∃ t ∈ f'.tuples g a, x ∈ t

/-- Relevant(u, g) (jinaga-spec#88): tupled, or an ancestor of a tupled fact. -/
def Policy.Relevant (P : Policy) (g : Graph) (u : Option User) (x : FactId) : Prop :=
  P.Tupled g u x ∨ ∃ y, P.Tupled g u y ∧ g.Ancestor x y

/-- **What is tupled for an anonymous reader** (jinaga-spec#118): the facts in
the tuples of the feeds of rules with no user query, and nothing else. With
T1 (`feed_relevant`, `readFacts_authorized`, `read_returned`) at `none`, an
anonymous reader receives only facts those rules tuple, and with T6
(`Policy.Hidden` at `none`) what it receives does not depend on facts no such
rule tuples. -/
theorem Policy.tupled_none {P : Policy} {x : FactId} :
    P.Tupled g none x ↔ ∃ R ∈ P.rules, R.user = none ∧ ∃ a, ∃ f' ∈ R.writingFeeds, ∃ t ∈ f'.tuples g a, x ∈ t := by
  simp only [Policy.Tupled, Rule.Names_none]
  exact exists_congr fun R => and_congr_right fun _ =>
    ⟨fun ⟨a, h, hf⟩ => ⟨h, a, hf⟩, fun ⟨h, a, hf⟩ => ⟨a, h, hf⟩⟩

/-- A feed that corresponds to a writing feed of a rule, under an assignment
by which the rule names `u`, has its facts tupled. -/
theorem tupled_of_corresponds {P : Policy} {R : Rule} (hR : R ∈ P.rules) {u : Option User} {f : Proof}
    {f' : Specification} (hf' : f' ∈ R.writingFeeds) {γ : List (Name × Name)} (hγ : γ ∈ f.spec.correspondences f')
    (hn : R.Names g u (assignment γ (f.spec.bindGivens f.givens)))
    {t : List FactId} (ht : t ∈ f.spec.tuples g (f.spec.bindGivens f.givens)) {x : FactId} (hx : x ∈ t) :
    P.Tupled g u x := by
  obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp ht
  obtain ⟨z, hz, hzx⟩ := List.mem_filterMap.mp hx
  obtain ⟨σ', hσ', hag, -⟩ := correspondences_sound hγ hσ
  obtain ⟨y, hy, hyz⟩ := hag z hz
  exact ⟨R, hR, _, hn, f', hf', _, List.mem_map_of_mem hσ', List.mem_filterMap.mpr ⟨y, hy, hyz ▸ hzx⟩⟩

/-- **A covered feed's facts are tupled.** -/
theorem covers_tupled {P : Policy} {R : Rule} (hR : R ∈ P.rules) {u : Option User} {f : Proof} (hc : R.covers u f g = true)
    {t : List FactId} (ht : t ∈ f.spec.tuples g (f.spec.bindGivens f.givens)) {x : FactId} (hx : x ∈ t) :
    P.Tupled g u x :=
  let ⟨_, hf', _, hγ, hn⟩ := Rule.covers_sound hc
  tupled_of_corresponds hR hf' hγ hn ht hx

/-- **T1, feed soundness.** Every fact a page of a feed gives `u` is tupled,
on the store at the time of the page. -/
theorem feed_relevant {P : Policy} {r : Replicator} {u : Option User} {f : Proof} {ts : List (List FactId)}
    (h : r.feed P u f = .page ts) : ∀ t ∈ ts, ∀ x ∈ t, P.Tupled r.store u x := by
  simp only [Replicator.feed] at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i hc
    cases h
    obtain ⟨R, hR, hc⟩ := List.any_eq_true.mp hc
    exact fun t ht x hx => covers_tupled hR hc ht hx
  · cases u <;> cases h

/-- **The refusals (jinaga-spec#118).** A feed request is answered 401, with
the challenge `WWW-Authenticate: Bearer`, exactly when the reader is
anonymous, the feed bound, some rule has a feed one with it, and no rule
covers it. -/
theorem feed_unauthenticated {P : Policy} {r : Replicator} {u : Option User} {f : Proof} :
    r.feed P u f = .unauthenticated ↔ u = none ∧ f.bound = true ∧ P.rules.any (·.shares f.spec) = true ∧
      P.rules.any (·.covers u f r.store) = false := by
  unfold Replicator.feed
  cases f.bound; · simp
  cases P.rules.any (·.shares f.spec); · simp
  cases P.rules.any (·.covers u f r.store) <;> cases u <;> simp [FeedResponse.refused]

/-- A feed request is answered 403 exactly when the feed is bound and either
no rule has a feed one with it, whoever reads it, or the reader is a user no
rule covers it for. -/
theorem feed_forbidden {P : Policy} {r : Replicator} {u : Option User} {f : Proof} :
    r.feed P u f = .forbidden ↔ f.bound = true ∧ (P.rules.any (·.shares f.spec) = false ∨
      u.isSome = true ∧ P.rules.any (·.covers u f r.store) = false) := by
  unfold Replicator.feed
  cases f.bound; · simp
  cases P.rules.any (·.shares f.spec); · simp
  cases P.rules.any (·.covers u f r.store) <;> cases u <;> simp [FeedResponse.refused]

/-- What `Graph.ancestorsOf` returns: the facts named, and their ancestors. -/
theorem mem_ancestorsOf {ys : List FactId} {x : FactId} (h : x ∈ g.ancestorsOf ys) :
    ∃ y ∈ ys, x = y ∨ g.Ancestor x y := by
  refine foldl_inv (P := fun xs => ∀ z ∈ xs, ∃ y ∈ ys, z = y ∨ g.Ancestor z y) (fun xs _ hxs z hz => ?_) _ _
    (fun z hz => ⟨z, hz, .inl rfl⟩) x h
  rcases List.mem_append.mp hz with hz | hz
  · exact hxs z hz
  · obtain ⟨w, hw, hz⟩ := List.mem_flatMap.mp hz
    cases hf : g.factOf w with
    | none => simp [Graph.preds, hf] at hz
    | some f =>
      simp only [Graph.preds, hf, Option.map_some, Option.getD_some, List.mem_map] at hz
      obtain ⟨⟨role, _⟩, hp, rfl⟩ := hz
      have ha : g.Ancestor _ w := .pred hf hp
      obtain ⟨y, hy, hwy⟩ := hxs w hw
      exact ⟨y, hy, .inr (hwy.elim (· ▸ ha) (.trans ha))⟩

/-- `ys` after `n` rounds of adding predecessors: `Graph.ancestorsOf` is `g.length + 1` rounds. -/
def Graph.rounds (g : Graph) (ys : List FactId) (n : Nat) : List FactId :=
  (List.range n).foldl (fun xs _ => xs ++ xs.flatMap g.preds) ys

theorem rounds_succ (ys : List FactId) (n : Nat) :
    g.rounds ys (n + 1) = g.rounds ys n ++ (g.rounds ys n).flatMap g.preds := by
  simp [Graph.rounds, List.range_succ]

/-- A fact new at a round ends a chain of that many facts of the graph, each
new at its own round. -/
theorem rounds_new {ys : List FactId} : ∀ (n : Nat) {y : FactId}, y ∈ g.rounds ys (n + 1) → y ∉ g.rounds ys n →
    ∃ l : List FactId, l.Nodup ∧ l.length = n + 1 ∧ ∀ z ∈ l, (g.factOf z).isSome ∧ z ∈ g.rounds ys n
  | n, y, hy, hny => by
    rw [rounds_succ] at hy
    obtain ⟨y', hy', hp⟩ := List.mem_flatMap.mp ((List.mem_append.mp hy).resolve_left hny)
    have hfact : (g.factOf y').isSome := by
      cases h : g.factOf y' with
      | none => simp [Graph.preds, h] at hp
      | some f => rfl
    cases n with
    | zero => exact ⟨[y'], by simp, rfl, by simpa using ⟨hfact, hy'⟩⟩
    | succ n =>
      have hny' : y' ∉ g.rounds ys n := fun h =>
        hny (by rw [rounds_succ]; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨y', h, hp⟩))
      obtain ⟨l, hnd, hlen, hl⟩ := rounds_new n hy' hny'
      refine ⟨y' :: l, List.nodup_cons.mpr ⟨fun h => hny' (hl y' h).2, hnd⟩, by simp [hlen], fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hfact, hy'⟩
      · exact ⟨(hl z hz).1, by rw [rounds_succ]; exact List.mem_append_left _ (hl z hz).2⟩

/-- **`/load` reaches every ancestor.** One round for each fact of the graph
is enough: a fact new at the last round would end a chain of more facts than
the graph holds. -/
theorem ancestorsOf_complete {ys : List FactId} {x y : FactId} (h : g.Ancestor x y) :
    y ∈ g.ancestorsOf ys → x ∈ g.ancestorsOf ys := by
  induction h with
  | @pred a x f role hf hp =>
    intro hy
    have hsat : x ∈ g.rounds ys g.length := Classical.byContradiction fun hny => by
      obtain ⟨l, hnd, hlen, hl⟩ := rounds_new g.length hy hny
      have := hnd.length_le_of_subset (l₂ := g.map (·.id)) fun z hz => by
        obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (hl z hz).1
        have := List.find?_some hf
        exact List.mem_map.mpr ⟨f, List.mem_of_find?_eq_some hf, by simpa using this⟩
      simp at this; omega
    exact (rounds_succ ys g.length ▸ List.mem_append_right _
      (List.mem_flatMap.mpr ⟨x, hsat, by simpa [Graph.preds, hf] using ⟨role, hp⟩⟩) : a ∈ g.rounds ys (g.length + 1))
  | trans _ _ ih1 ih2 => exact fun hy => ih1 (ih2 hy)

/-- `/load` reaches the facts it starts from. -/
theorem self_mem_ancestorsOf {ys : List FactId} {y : FactId} (h : y ∈ ys) : y ∈ g.ancestorsOf ys := by
  have : ∀ n, y ∈ g.rounds ys n := fun n => by
    induction n with
    | zero => simpa [Graph.rounds] using h
    | succ n ih => rw [rounds_succ]; exact List.mem_append_left _ ih
  exact this _

/-- **T2, load closure.** Every fact `/load` gives `u` was asked for, and was
named by a page served to `u` or is an ancestor of one. -/
theorem load_served {r : Replicator} {served : Served} {u : Option User} {ids : List FactId} {x : Fact}
    (h : x ∈ r.load served u ids) :
    x.id ∈ ids ∧ ∃ y, (u, y) ∈ served ∧ (x.id = y ∨ r.store.Ancestor x.id y) := by
  simp only [Replicator.load, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨y, hy, hxy⟩ := mem_ancestorsOf h.2.2
  obtain ⟨⟨u', y'⟩, hs, rfl⟩ := List.mem_map.mp hy
  have := (List.mem_filter.mp hs).2
  simp only [beq_iff_eq] at this
  subst this
  exact ⟨h.2.1, y', (List.mem_filter.mp hs).1, hxy⟩

/-- A session records the facts of the pages it serves, against the user it
serves them to, and nothing else; each was tupled for that user when served. -/
theorem serve_served {P : Policy} {s : Session} {u : Option User} {f : Proof} :
    ∀ p ∈ (s.serve P u f).1.served, p ∈ s.served ∨ (p.1 = u ∧ P.Tupled s.replicator.store u p.2) := by
  intro p hp
  simp only [Session.serve] at hp
  split at hp
  · rename_i ts h
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      obtain ⟨t, ht, hx⟩ := List.mem_flatten.mp hx
      exact .inr ⟨rfl, feed_relevant h t ht x hx⟩
    · exact .inl hp
  · exact .inl hp

/-! ## T3: a read adds nothing -/

theorem lookup_zip_isSome : ∀ {ns : List Name} {xs : List FactId} {n : Name}, n ∈ ns → ns.length = xs.length →
    ((ns.zip xs).lookup n).isSome
  | m :: ns, x :: xs, n, hn, hl => by
    simp only [List.zip_cons_cons]
    by_cases h : n = m
    · simp [List.lookup, h]
    · simp only [List.lookup, show (n == m) = false by simpa using h]
      exact lookup_zip_isSome ((List.mem_cons.mp hn).resolve_left h) (by simpa using hl)

theorem lookup_zip_filterMap {v : Name → Option FactId} : ∀ {ls : List Label}, (∀ l ∈ ls, (v l.name).isSome) →
    ∀ {n : Name}, n ∈ ls.map (·.name) → ((ls.map (·.name)).zip (ls.filterMap (v ·.name))).lookup n = v n
  | l :: ls, hall, n, hn => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hall l List.mem_cons_self)
    simp only [List.map_cons, List.filterMap_cons, hx, List.zip_cons_cons]
    by_cases h : n = l.name
    · simp [List.lookup, h, hx]
    · simp only [List.lookup, show (n == l.name) = false by simpa using h]
      exact lookup_zip_filterMap (fun l hl => hall l (List.mem_cons_of_mem _ hl))
        ((List.mem_cons.mp hn).resolve_left h)

theorem filterMap_congr_mem {α β : Type} {f h : α → Option β} : ∀ {L : List α}, (∀ x ∈ L, f x = h x) →
    L.filterMap f = L.filterMap h
  | [], _ => rfl
  | x :: L, hfh => by
    simp only [List.filterMap_cons, hfh x List.mem_cons_self, filterMap_congr_mem fun y hy => hfh y (List.mem_cons_of_mem _ hy)]

/-- A feed's givens are some of its specification's. -/
theorem feeds_given {s f : Specification} (hf : f ∈ s.feeds) : ∀ l ∈ f.given, l ∈ s.given := by
  simp only [Specification.feeds, buildFeeds, buildFeedsBy, feedsOf, List.mem_filter, List.mem_map] at hf
  obtain ⟨⟨F, -, rfl⟩, -⟩ := hf
  intro l hl
  exact (List.mem_filter.mp hl).1

/-- A feed of a bound proof, run with the facts the proof gives its givens,
reads what it reads with the proof's own givens. -/
theorem tuples_feedProof {p : Proof} (hb : p.bound = true) {f : Specification} (hf : f ∈ p.spec.collapsed.feeds)
    (hc : f.canonical = true) {t : List FactId} (ht : t ∈ f.tuples g (p.spec.bindGivens p.givens)) :
    t ∈ f.tuples g (f.bindGivens (p.feedGivens f)) := by
  obtain ⟨-, -, hsc⟩ := canonical_spec hc
  have hall : ∀ l ∈ f.given, (p.spec.bindGivens p.givens l.name).isSome := fun l hl =>
    lookup_zip_isSome (List.mem_map_of_mem (feeds_given hf l hl)) (by simpa using ((p.bound_iff.mp hb).1).symm)
  have hag : Agree (f.usedGiven.map (·.name)) (p.spec.bindGivens p.givens) (f.bindGivens (p.feedGivens f)) :=
    fun n hn => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hn
      exact (lookup_zip_filterMap hall (List.mem_map_of_mem (List.mem_filter.mp hl).1)).symm
  obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp ht
  obtain ⟨σ2, hσ2, hag2⟩ := evalMatches_agree g _ _ _ _ hsc hag σ hσ
  refine List.mem_map.mpr ⟨σ2, hσ2, filterMap_congr_mem fun z hz => (hag2 z (List.mem_append_right _ hz)).symm⟩

/-- **T3, a read adds nothing.** A bound proof the rules let `u` run on the
store `H ++ B` reads on `H` what it reads on the whole store, when `H` holds
its givens, every fact tupled for `u`, and `B` is fresh to `H`: per-feed
permission is enough for facts. With `H` the relevant facts and the givens'
ancestors, in the store's order, the read is a function of them alone. -/
theorem reads_relevant {P : Policy} {p : Proof} {u : Option User} {H B : Graph} (hb : p.bound = true)
    (hd : P.distributes u p (H ++ B) = true) (hf : Fresh H B)
    (henv : Settled B (p.spec.bindGivens p.givens))
    (hgiv : ∀ l ∈ p.spec.given, H.has (p.spec.bindGivens p.givens) l = true)
    (hrel : ∀ x, P.Tupled (H ++ B) u x → Outside B x) :
    ∀ r, p.spec.Reads H (p.spec.bindGivens p.givens) r ↔ p.spec.Reads (H ++ B) (p.spec.bindGivens p.givens) r := by
  intro r
  rw [← Specification.collapsed_reads (p.bound_iff.mp hb).2.1, ← Specification.collapsed_reads (p.bound_iff.mp hb).2.1]
  refine feeds_cover_renamed (Specification.collapsed_wellFormed (p.bound_iff.mp hb).2.1)
    (Specification.collapsed_rooted (p.bound_iff.mp hb).2.2.2) hf henv hgiv (fun id hid => hrel id ?_) r
  obtain ⟨f, hf', hid⟩ := List.mem_flatMap.mp hid
  obtain ⟨t, ht, hid⟩ := List.mem_flatten.mp hid
  simp only [Policy.distributes, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Proof.feeds, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hd
  obtain ⟨R, hR, hc⟩ := hd.2 f hf'
  obtain ⟨_, _, γ, hγ, _⟩ := Rule.covers_sound hc
  exact covers_tupled hR hc (tuples_feedProof hb hf' (canonical_of_correspondences hγ).1 ht) hid

/-! ## T7: a rule's own feeds -/

theorem mapM_congr_mem {α β : Type} {f h : α → Option β} : ∀ {L : List α}, (∀ x ∈ L, f x = h x) → L.mapM f = L.mapM h
  | [], _ => rfl
  | x :: L, hfh => by
    simp only [List.mapM_cons, hfh x List.mem_cons_self, mapM_congr_mem fun y hy => hfh y (List.mem_cons_of_mem _ hy)]

/-- Whether a rule names `u` reads only the facts its share specification's
givens take. -/
theorem Rule.names_congr {R : Rule} {a b : Env} (h : ∀ l ∈ R.share.given, a l.name = b l.name) :
    R.names g u a = R.names g u b := by
  simp only [Rule.names, Rule.userProof, mapM_congr_mem h]

/-- **T7, own feeds.** A feed of any connected writing of a rule
(`Rule.writingFeeds`), requested, bound, with facts of its givens under
which the rule names `u`, is served to `u`, when the feed is canonical and
uses every given of the share specification, or the rule has no user query.
The rule covers it through the established feed of its class
(`Rule.covers_iff`, jinaga-spec#134). -/
theorem feed_own {P : Policy} {r : Replicator} {R : Rule} (hR : R ∈ P.rules) {f' : Specification}
    (hf : f' ∈ R.writingFeeds) (hc : f'.canonical = true) {u : Option User} {a : Env} (hn : R.names r.store u a = true)
    (huse : R.user = none ∨ ∀ l ∈ R.share.given, l.name ∈ f'.usedGiven.map (·.name))
    {givens : List FactId} (hb : ({ spec := f', givens } : Proof).bound = true)
    (hgiv : ∀ l ∈ f'.usedGiven, f'.bindGivens givens l.name = a l.name) :
    r.feed P u { spec := f', givens } = .page (f'.tuples r.store (f'.bindGivens givens)) := by
  have hγ := correspondences_refl hc
  have hnd := (canonical_spec hc).1
  have hcov : R.covers u { spec := f', givens } r.store = true := by
    refine Rule.covers_iff.2 ⟨f', hf, _, hγ, ?_⟩
    rcases huse with hu | hu
    · simp [Rule.names, hu]
    · rw [Rule.names_congr fun l hl => ?_]
      · exact hn
      obtain ⟨l', hl', he⟩ := List.mem_map.mp (hu l hl)
      rw [← he, assignment_refl hnd _ (List.mem_map_of_mem hl')]
      exact hgiv l' hl'
  have : (P.rules.any fun R => R.covers u { spec := f', givens } r.store) = true := List.any_eq_true.mpr ⟨R, hR, hcov⟩
  have hs : (P.rules.any fun R => R.shares ({ spec := f', givens } : Proof).spec) = true :=
    List.any_eq_true.mpr ⟨R, hR, Rule.covers_shares hcov⟩
  simp only [Replicator.feed, this, hb, hs]; rfl

/-- **T7, for content, in every equivalent writing.** A proof with a
descendant that has the canonical form of a descendant `d'` of a rule's share
specification, under a correspondence whose assignment names `u`, reads the
content of every fact a solution of `d'` from that assignment binds to an
unknown, when the store holds the givens `d'` uses and `d'` passes
`Specification.isKeyRunnable`. -/
theorem content_equivalent {P : Policy} {R : Rule} (hR : R ∈ P.rules) {p : Proof} {d d' : Specification}
    (hd : d ∈ p.spec.descendants) (hd' : d' ∈ R.share.descendants) {γ : List (Name × Name)}
    (hγ : γ ∈ d.correspondences d') {u : Option User} (hn : R.names g u (assignment γ (d.bindGivens p.givens)) = true)
    (hkb : d'.isKeyRunnable = true)
    (hheld : ∀ l ∈ d'.usedGiven, g.has (assignment γ (d.bindGivens p.givens)) l = true) {σ : Env}
    (hσ : σ ∈ evalMatches g (assignment γ (d.bindGivens p.givens)) d'.matchList) {m : Match}
    (hm : m ∈ d'.matchList) (hk : σ m.unknown.name = some key) : P.admits g u key p = true :=
  admits_iff.2 ⟨R, hR, d', _, ⟨hd', d, hd, γ, hγ, rfl⟩, hn, hkb, hheld, σ, hσ, m, hm, hk⟩

/-- **T7, for content.** A rule's own share specification, requested with
givens the store holds, under which the rule names `u`, reads the content of
every fact a solution of one of its descendants binds to an unknown, when the
descendant is canonical and passes `Specification.isKeyRunnable`, and it
uses every given of the share specification or the rule has no user query. -/
theorem content_own {P : Policy} {R : Rule} (hR : R ∈ P.rules) {p : Proof} (hs : p.spec = R.share)
    {d : Specification} (hd : d ∈ R.share.descendants) (hc : d.canonical = true)
    (hkb : d.isKeyRunnable = true)
    {u : Option User} (hn : R.names g u (p.spec.bindGivens p.givens) = true)
    (huse : R.user = none ∨ ∀ l ∈ R.share.given, l.name ∈ d.usedGiven.map (·.name))
    (hheld : ∀ l ∈ d.usedGiven, g.has (p.spec.bindGivens p.givens) l = true) {σ : Env}
    (hσ : σ ∈ evalMatches g (p.spec.bindGivens p.givens) d.matchList) {m : Match}
    (hm : m ∈ d.matchList) (hk : σ m.unknown.name = some key) : P.admits g u key p = true := by
  have hnd := (canonical_spec hc).1
  have hdg : d.given = p.spec.given := by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hd; exact hs.symm ▸ rfl
  have hag : Agree (d.usedGiven.map (·.name)) (p.spec.bindGivens p.givens)
      (assignment (d.usedGiven.map fun l => (l.name, l.name)) (d.bindGivens p.givens)) := fun n hn' => by
    rw [assignment_refl hnd _ hn', Specification.bindGivens, Specification.bindGivens, hdg]
  obtain ⟨σ2, hσ2, hag2⟩ := evalMatches_agree g _ _ _ _ (canonical_spec hc).2.2 hag σ hσ
  refine content_equivalent hR (hs ▸ hd) hd (correspondences_refl hc) ?_ hkb (fun l hl => ?_) hσ2 hm
    ((hag2 _ (List.mem_append_right _ (List.mem_map_of_mem hm))).symm.trans hk)
  · rcases huse with hu | hu
    · simp [Rule.names, hu]
    · rw [Rule.names_congr fun l hl => ?_]
      · exact hn
      obtain ⟨l', hl', he⟩ := List.mem_map.mp (hu l hl)
      rw [← he]
      exact (hag l'.name (List.mem_map_of_mem hl')).symm
  · rw [Graph.has, ← hag l.name (List.mem_map_of_mem hl)]
    exact hheld l hl

end JinagaSpec
