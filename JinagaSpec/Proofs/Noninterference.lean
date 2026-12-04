import JinagaSpec.Proofs.ContentCache
import JinagaSpec.Proofs.ContentHold
import JinagaSpec.Proofs.Serve
import JinagaSpec.Proofs.Page

/-!
# Noninterference (jinaga-spec#88, T6; jinaga-spec#92)

T6 says every response to `u` is a function of `u`'s own requests, which
rules name `u`, Relevant(u, G), and the objects of Returned(u, G).

## The objects and the cache

* `read_objects_returned`: the content read's answer reads the objects only
  at a key the rules return to the reader. `read_noninterference` (SEC-5) is
  the case of a reader no rule admits, `read_isolated` (SEC-4) of objects
  under other keys.
* `cached_read_events`: through the cache, the answer depends on the saves
  and uploads alone, not on which reads came before it.
* `held_noninterference` (`Proofs/ContentHold.lean`): which held reads are
  answered, and when, does not depend on the objects.
* `denied_final` and `readFacts_final`: a refusal that reads only the
  specification is a refusal on every store.

## The fact store

The store is split as `H ++ B`, and `Policy.Sees P u H B` says `H` is a part
`u`'s answers may read: `B` is fresh to it, each rule names `u` on `H` as on
the whole store (T6's "which rules name `u`", a hypothesis because a user
query reads facts that need not be relevant: other users' memberships, say),
and `H` holds every fact tupled for `u`. Each theorem says an answer on
`H ++ B` is the answer on `H`, for requests whose givens `B` does not hold:
`B`, which holds everything outside Relevant(u, G) and the request's own
givens' ancestors, changes nothing, a refusal included.

* `covers_local`, `distributes_local`: the feed decision, in every writing,
  and the fact read's decision.
* `reads_local`: the results of a fact read the rules allow (T3).
* `admits_local`, `read_local`: the content decision and the content read's
  whole answer, when each descendant of each rule's share specification is
  well formed, declares each label once and gives every match a path
  condition. `check-content` checks `admits_local` on the part of the store
  whose types the rules name.
* `page_local`: a page of a rule's own feed, by `feeds_local`
  (`Proofs/Page.lean`): a filter that failed only on the whole store would
  have a witness in a tuple of the rule's excluding feed.
* `page_antitone`: a feed a rule covers, in any writing, gains no tuple from
  `B`.
* `load_local`: `/load`, given that the pages served to `u` named only facts
  of `H` (T1).

## Not proved

**That `B` removes no tuple from a page of another writing of a rule's
feed.** `Rule.covers` admits a feed that corresponds to a feed of the rule
(`Specification.correspondences`), not only the rule's own. For such a feed
`page_antitone` gives one direction. The other needs each witness of a
negative condition of the requested feed to be a tuple of the rule's
excluding feed, which is a converse of `correspondences_sound` that keeps
the tuple, and `Proofs/Canonical.lean` proves only the direction from the
request to the rule. No counterexample is known; `check-feeds` checks the
statement for a specification's own feeds only. It is open work
(`docs/status.md`).
-/
namespace JinagaSpec

/-- **T6, content objects.** The content read's answer to `u` reads the
objects only at a key the rules return to `u`: two replicators with the same
fact store, whose objects agree at the key wherever the rules return it to
the reader, give the same answer. -/
theorem read_objects_returned {P : Policy} {r r' : Replicator} (hs : r.store = r'.store)
    (ho : ∀ u, user = some u → P.Returned r.store u key → r.objects.lookup key = r'.objects.lookup key) :
    r.read P user key p = r'.read P user key p := by
  cases user with
  | none => rfl
  | some u =>
    cases hb : p.bound
    · simp [Replicator.read, hb]
    · rw [Replicator.read_bound hb, Replicator.read_bound hb, ← hs]
      cases ha : P.admits r.store u key p
      · rfl
      · rw [ho u rfl (admits_returned ha)]

/-- **T6, the cache.** The cached replicator's answer depends on the saves and
uploads of the history alone, not on the reads before it, whoever made them. -/
theorem cached_read_events {P : Policy} {hs hs' : List Request}
    (he : hs.filterMap Request.event? = hs'.filterMap Request.event?) (user : Option User) (key : FactId) (p : Proof) :
    ((Cached.run P hs).read P user key p).2 = ((Cached.run P hs').read P user key p).2 := by
  rw [cached_read, cached_read, he]

/-! ## T6: the store, through the naming and the relevant facts -/

variable {H B : Graph} {u : User}

/-- **What `u`'s answers may read of the store `H ++ B`.** `H` is a part of
the store that `B` is fresh to (a store holds each fact with its
predecessors), on which each rule names `u` as on the whole store, under
every assignment of facts `H` holds, and which holds every fact tupled for
`u` on the whole store. With `H` the relevant facts and a request's givens,
with their ancestors, the theorems below say the answer is a function of
those and of which rules name `u`. -/
structure Policy.Sees (P : Policy) (u : User) (H B : Graph) : Prop where
  fresh : Fresh H B
  names : ∀ R ∈ P.rules, ∀ a, Settled B a → R.names (H ++ B) u a = R.names H u a
  tupled : ∀ x, P.Tupled (H ++ B) u x → Outside B x

theorem mem_of_lookup_zip : ∀ {ns : List Name} {xs : List FactId} {n : Name} {id : FactId},
    (ns.zip xs).lookup n = some id → id ∈ xs
  | m :: ns, x :: xs, n, id, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup_zip h)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

/-- Givens `B` holds none of are settled, under any correspondence. -/
theorem settled_assignment {s : Specification} {gs : List FactId} (h : ∀ x ∈ gs, Outside B x)
    (γ : List (Name × Name)) : Settled B (assignment γ (s.bindGivens gs)) := fun n id hn => by
  simp only [assignment] at hn
  split at hn
  · exact h id (mem_of_lookup_zip hn)
  · cases hn

/-- **T6, the feed decision.** Whether a rule covers a feed for `u` reads the
store only through which rules name `u`. -/
theorem covers_local {P : Policy} (hs : P.Sees u H B) {R : Rule} (hR : R ∈ P.rules) {f : Proof}
    (hg : ∀ x ∈ f.givens, Outside B x) : R.covers u f (H ++ B) = R.covers u f H := by
  refine Bool.eq_iff_iff.mpr ?_
  simp only [Rule.covers, Rule.assignments, List.any_eq_true, List.mem_flatMap, List.mem_map]
  exact exists_congr fun a => and_congr_right fun ⟨f', _, γ, _, ha⟩ => by
    rw [← ha, hs.names R hR _ (settled_assignment hg γ)]

/-- A feed of a proof takes its givens from the proof's. -/
theorem feedGivens_settled {p : Proof} (hg : ∀ x ∈ p.givens, Outside B x) (f : Specification) :
    ∀ x ∈ (p.feedProof f).givens, Outside B x := fun x hx => by
  obtain ⟨l, -, hl⟩ := List.mem_filterMap.mp hx
  exact hg x (mem_of_lookup_zip hl)

/-- **T6, the fact read's decision.** -/
theorem distributes_local {P : Policy} (hs : P.Sees u H B) {p : Proof} (hg : ∀ x ∈ p.givens, Outside B x) :
    P.distributes u p (H ++ B) = P.distributes u p H := by
  simp only [Policy.distributes, Proof.feeds, List.all_map, Function.comp_def]
  congr 1
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.all_eq_true, List.any_eq_true]
  exact forall_congr' fun f => imp_congr_right fun _ => exists_congr fun R => and_congr_right fun hR => by
    rw [covers_local hs hR (feedGivens_settled hg f)]

/-- **T6, the fact read's results.** A read the rules let `u` run reads on
`H` what it reads on the whole store (T3, `reads_relevant`), whether or not
the store holds its givens. -/
theorem reads_local {P : Policy} (hs : P.Sees u H B) {p : Proof} (hb : p.bound = true)
    (hg : ∀ x ∈ p.givens, Outside B x) (hr : ∀ d ∈ p.spec.descendants, RootedMatches d.matchList)
    (hd : P.distributes u p (H ++ B) = true) :
    ∀ r, p.spec.Reads H (p.spec.bindGivens p.givens) r ↔ p.spec.Reads (H ++ B) (p.spec.bindGivens p.givens) r := by
  have henv : Settled B (p.spec.bindGivens p.givens) := fun n id hn => hg id (mem_of_lookup_zip hn)
  by_cases hgiv : ∀ l ∈ p.spec.given, H.has (p.spec.bindGivens p.givens) l = true
  · exact reads_relevant hb hd hs.fresh hr henv hgiv hs.tupled
  · intro r
    simp only [Specification.Reads, List.all_eq_true, has_settled henv, hgiv, false_and]

/-- **T6, the content decision.** Whether the rules let `u` read the content
of `key` reads the store only through which rules name `u` and the facts
tupled for `u`, when each descendant of each rule's share specification is
well formed, declares each label once and gives every match a path condition. -/
theorem admits_local {P : Policy} (hs : P.Sees u H B)
    (hreg : ∀ R ∈ P.rules, ∀ d ∈ R.share.descendants, WellFormed d ∧ DistinctLabels d ∧ RootedMatches d.matchList)
    {p : Proof} (hg : ∀ x ∈ p.givens, Outside B x) (key : FactId) :
    P.admits (H ++ B) u key p = P.admits H u key p := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [admits_iff, admits_iff]
  refine exists_congr fun R => and_congr_right fun hR => exists_congr fun d' => exists_congr fun a =>
    and_congr_right fun ⟨hd', d, _, γ, _, ha⟩ => ?_
  subst ha
  have henv := settled_assignment (s := d) hg γ
  rw [hs.names R hR _ henv]
  refine and_congr_right fun hn => ?_
  simp only [Specification.Binds, has_settled henv]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  obtain ⟨hwf, hdl, hrt⟩ := hreg R hR d' hd'
  have hfeeds : R.share.feeds = buildFeeds R.share := congrArg buildFeeds
    (withDistinctLabels_eq_self_of_wellFormed (fun d hd => (hreg R hR d hd).1) fun d hd => (hreg R hR d hd).2.1)
  have hcov := flatFeeds_cover hwf hdl hrt hs.fresh henv fun f hf id hid => by
    obtain ⟨t, ht, hid⟩ := List.mem_flatten.mp hid
    exact hs.tupled id ⟨R, hR, _, Rule.names_sound (by rw [hs.names R hR _ henv]; exact hn), f,
      hfeeds ▸ mem_buildFeeds.mpr ⟨d', hd', hf⟩, t, ht, hid⟩
  exact exists_congr fun σ => and_congr_left fun _ => (hcov σ).symm

/-- **T6, the content read.** The answer to `u` on the whole store, with the
objects, is the answer on `H`. With `read_objects_returned`, it reads the
objects only where the rules return the key to `u`. -/
theorem read_local {P : Policy} (hs : P.Sees u H B)
    (hreg : ∀ R ∈ P.rules, ∀ d ∈ R.share.descendants, WellFormed d ∧ DistinctLabels d ∧ RootedMatches d.matchList)
    {p : Proof} (hg : ∀ x ∈ p.givens, Outside B x) (key : FactId) (objects : List (FactId × Bytes)) :
    ({ store := H ++ B, objects } : Replicator).read P (some u) key p =
      ({ store := H, objects } : Replicator).read P (some u) key p := by
  simp only [Replicator.read, admits_local hs hreg hg key]

/-- **T6, a feed's page.** A page of a rule's own feed, run with givens under
which the rule names `u`, holds on the whole store the tuples it holds on
`H`: a filter that failed only on the whole store would have a witness in a
tuple of the rule's excluding feed (`feeds_local`). -/
theorem page_local {P : Policy} (hs : P.Sees u H B) {R : Rule} (hR : R ∈ P.rules)
    (hwf : ∀ d ∈ R.share.descendants, WellFormed d) (hr : ∀ d ∈ R.share.descendants, RootedMatches d.matchList)
    {f : Specification} (hf : f ∈ R.share.feeds) {a : Env} (ha : Settled B a) (hn : R.names (H ++ B) u a = true) :
    ∀ t, t ∈ f.tuples (H ++ B) a ↔ t ∈ f.tuples H a := by
  have h := feeds_local hwf hr hs.fresh ha (fun id hid => by
    obtain ⟨f1, hf1, hid⟩ := List.mem_flatMap.mp hid
    obtain ⟨t, ht, hid⟩ := List.mem_flatten.mp hid
    exact hs.tupled id ⟨R, hR, a, Rule.names_sound hn, f1, hf1, t, ht, hid⟩) f hf
  intro t
  simp only [Specification.tuples, List.mem_map]
  exact exists_congr fun σ => and_congr_left fun _ => (h σ).symm

/-- **T6, a covered feed's page, one direction.** A feed a rule covers for
`u`, in any writing, has no tuple on the whole store that it lacks on `H`:
each of its tuples names facts of a tuple of the rule's feed
(`correspondences_sound`), which `H` holds. The other direction, that no
fact outside `H` removes a tuple, is `page_local` for the rule's own feed
and is not proved for another writing of it. -/
theorem page_antitone {P : Policy} (hs : P.Sees u H B) {R : Rule} (hR : R ∈ P.rules) {f : Proof}
    (hp : FeedShape f.spec.matchList) (hnd : (names f.spec.matchList).Nodup)
    (hg : ∀ x ∈ f.givens, Outside B x) (hc : R.covers u f (H ++ B) = true) {t : List FactId}
    (ht : t ∈ f.spec.tuples (H ++ B) (f.spec.bindGivens f.givens)) :
    t ∈ f.spec.tuples H (f.spec.bindGivens f.givens) := by
  simp only [Rule.covers, Rule.assignments, List.any_eq_true, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨a, ⟨f', hf', γ, hγ, rfl⟩, hn⟩ := hc
  have henv : Settled B (f.spec.bindGivens f.givens) := fun n id hn => hg id (mem_of_lookup_zip hn)
  refine feed_antitone hs.fresh hp hnd henv ht fun id hid => ?_
  obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp ht
  obtain ⟨n, hn', hid⟩ := List.mem_filterMap.mp hid
  obtain ⟨σ', hσ', hx⟩ := correspondences_sound hγ hσ
  obtain ⟨y, hy, hxy⟩ := hx n hn'
  exact hs.tupled id ⟨R, hR, _, Rule.names_sound hn, f', hf', _, List.mem_map_of_mem hσ',
    List.mem_filterMap.mpr ⟨y, hy, hxy ▸ hid⟩⟩

/-- An ancestor, on the whole store, of a fact `B` does not hold is a fact
`B` does not hold, and its ancestor on `H`. -/
theorem ancestor_of_append (hf : Fresh H B) {x y : FactId} (h : (H ++ B).Ancestor x y) :
    Outside B y → Outside B x ∧ H.Ancestor x y := by
  induction h with
  | @pred a x f role hfx hp =>
    intro hx
    rw [factOf_append_outside hx] at hfx
    exact ⟨fun b hb => hf.unreferenced f (Graph.mem_of_factOf_eq_some hfx) (role, a) hp b hb, .pred hfx hp⟩
  | trans _ _ ih1 ih2 => exact fun hx => let ⟨hy, h2⟩ := ih2 hx; let ⟨ha, h1⟩ := ih1 hy; ⟨ha, .trans h1 h2⟩

theorem ancestor_append {x y : FactId} (h : H.Ancestor x y) : (H ++ B).Ancestor x y := by
  induction h with
  | pred hfx hp => exact .pred (Graph.factOf_append hfx B) hp
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- What `/load` reaches from facts `B` does not hold is what it reaches on `H`. -/
theorem ancestorsOf_local (hf : Fresh H B) {ys : List FactId} (hys : ∀ y ∈ ys, Outside B y) (x : FactId) :
    x ∈ (H ++ B).ancestorsOf ys ↔ x ∈ H.ancestorsOf ys := by
  constructor <;> intro h <;> obtain ⟨y, hy, rfl | hxy⟩ := mem_ancestorsOf h
  · exact self_mem_ancestorsOf hy
  · exact ancestorsOf_complete (ancestor_of_append hf hxy (hys y hy)).2 (self_mem_ancestorsOf hy)
  · exact self_mem_ancestorsOf hy
  · exact ancestorsOf_complete (ancestor_append hxy) (self_mem_ancestorsOf hy)

/-- **T6, `/load`.** When the pages served to `u` named only facts `B` does
not hold, as they did if `H` holds every fact tupled for `u` (T1), `/load`
gives `u` from the whole store what it gives from `H`. -/
theorem load_local (hf : Fresh H B) {served : Served} (hs : ∀ p ∈ served, p.1 = u → Outside B p.2)
    (ids : List FactId) (objects objects' : List (FactId × Bytes)) :
    ({ store := H ++ B, objects } : Replicator).load served u ids =
      ({ store := H, objects := objects' } : Replicator).load served u ids := by
  have hys : ∀ y ∈ (served.filter (·.1 == u)).map (·.2), Outside B y := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact hs p (List.mem_filter.mp hp).1 (by simpa using (List.mem_filter.mp hp).2)
  simp only [Replicator.load]
  generalize (served.filter (·.1 == u)).map (·.2) = ys at hys
  have hB : (B.filter fun x => ids.contains x.id && ((H ++ B).ancestorsOf ys).contains x.id) = [] :=
    List.filter_eq_nil_iff.mpr fun b hb => by
      simp only [Bool.and_eq_true, List.contains_iff_mem, not_and]
      intro _ hmem
      obtain ⟨y, hy, rfl | hxy⟩ := mem_ancestorsOf hmem
      · exact hys _ hy b hb rfl
      · exact (ancestor_of_append hf hxy (hys y hy)).1 b hb rfl
  rw [List.filter_append, hB, List.append_nil]
  exact List.filter_congr fun x _ => by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, List.contains_iff_mem, ancestorsOf_local hf hys]

end JinagaSpec
