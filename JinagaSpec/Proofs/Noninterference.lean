import JinagaSpec.Proofs.ContentCache
import JinagaSpec.Proofs.ContentHold
import JinagaSpec.Proofs.ReadsRelevant
import JinagaSpec.Proofs.Page
import JinagaSpec.Proofs.PolicyCheck
import JinagaSpec.Proofs.FeedFormTracks
import JinagaSpec.Proofs.DependentPage

/-!
# Noninterference (jinaga-spec#88, T6; jinaga-spec#92)

T6 says every response to `u` is a function of `u`'s own requests, which
rules name `u`, Relevant(u, G), and the objects of Returned(u, G). The
reader `u` is a user or anonymous (`none`, jinaga-spec#118); every theorem
below holds of both.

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

T6 on the fact store is a claim about two stores. The rules' user queries
read facts that need not be relevant to `u` (other users' memberships, say),
so the part of a store that `u` may see does not decide by itself which
rules name `u`: on `[groupA, plan]`, which holds every fact tupled for Alice
and the givens, no rule names her, since her membership is not tupled. The
theorems therefore compare the stores `H ++ B` and `H ++ B'`:

* `H` is shared. `B` and `B'` are *hidden* from `u` (`Policy.Hidden`): each
  is fresh to `H`, and holds no fact tupled for `u` on its store. With `H`
  the facts tupled for `u` and a request's givens, each with its ancestors,
  `B` is the rest of the store.
* The request's givens are facts neither `B` nor `B'` holds.
* The rules name `u` alike on the two stores (T6's "which rules name `u`"),
  under the assignments of givens that the request's correspondences fix.

Then the answer to `u` is the same on both, a refusal included:

* `covers_congr`, `distributes_congr`, `reactive_congr`: whether a rule
  covers a feed, whether the rules let `u` run a fact read, and whether a
  content read is held, read the store only through the naming. These need
  no `H`.
* `admits_local`, `read_local`: the content decision and the content read's
  answer, when every rule's share specification has well-formed descendants
  and can be placed (`Rule.Placeable`), as of a policy the loader accepts
  (`Policy.placeable_of_isValid`, jinaga-spec#101): each descendant of the
  rule is tracked by a descendant of the form its feeds are cut from
  (`Specification.feedForm_tracks`), which binds on `H` what it binds on the
  store (jinaga-spec#165 T15).
* `readFacts_local`: the fact read's answer, up to the order of rows; from
  `reads_local`, which says a read the rules allow reads on `H` what it
  reads on `H ++ B` (T3). A bound proof gives every match a path condition
  (`Proof.bound`, jinaga-spec#101), which T3 needs.
* `feed_local`: the feed endpoint's answer, as a set of tuples, for every
  feed, with nothing asked of the rules: a rule has a feed only when its
  placed form is well formed and gives every match a path condition
  (`Rule.cut`); from `page_local`, which says a page of a feed a rule covers,
  through any correspondence, has on `H` the tuples it has on `H ++ B`. A
  covered feed's solutions are those of the rule's feed it corresponds to,
  on every graph (`correspondences_sound`), and the rule's feeds read only
  what they deliver (`dependentFeeds_local`, `Proofs/DependentPage.lean`).
* `load_local`: `/load` gives `u` from `H ++ B` what it gives from `H`, when
  the pages recorded as served to `u` name no fact of `B`;
  `load_local_of_tupled`, when every fact recorded as served to `u` is
  tupled for `u` now: the session's duty, which serving keeps
  (`serve_tupled`) and `Session.refresh` gives after any save
  (`refresh_tupled`). These are safety facts about one step each: no history
  that interleaves saves, serves and refreshes is proved to keep the duty,
  and `refresh_tupled` holds of a record emptied of everything.

The stores are written `H ++ B`; a replicator's store is in arrival order,
and `Proofs/StoreOrder.lean` proves every endpoint answers alike on a
permutation of it (`Replicator.read_perm`, `readFacts_perm`, `feed_perm`,
`load_perm`).

## The anonymous reader

At `u = none` the theorems say more: which rules name an anonymous reader
reads no store (`Rule.names_none`: exactly those with no user query), so the
hypothesis that the rules name `u` alike on the two stores holds of every
pair, and `Policy.Hidden none H B` asks only that `B` hold no fact the feeds
of a rule with no user query tuple (`Policy.tupled_none`). So what an
anonymous reader receives, from the feed endpoint (`feed_local`), the fact
read (`readFacts_local`) and the content read (`read_local`), does not depend
on facts in no such rule's tuples.

## Not proved

* **Anything about two stores on which the rules name `u` differently.**
  Which rules name `u` is an input of T6, not a function of `H`: a user
  query may read any fact of the store.
-/
namespace JinagaSpec

/-- **T6, content objects.** The content read's answer to `u` reads the
objects only at a key the rules return to `u`: two replicators with the same
fact store, whose objects agree at the key wherever the rules return it to
the reader, give the same answer. -/
theorem read_objects_returned {P : Policy} {r r' : Replicator} (hs : r.store = r'.store)
    (ho : P.Returned r.store user key → r.objects.lookup key = r'.objects.lookup key) :
    r.read P user key p = r'.read P user key p := by
  cases hb : p.bound
  · simp [Replicator.read, hb]
  · rw [Replicator.read_bound hb, Replicator.read_bound hb, ← hs]
    cases ha : P.admits r.store user key p
    · rfl
    · rw [ho (admits_returned ha)]

/-- **T6, the cache.** The cached replicator's answer depends on the saves and
uploads of the history alone, not on the reads before it, whoever made them. -/
theorem cached_read_events {P : Policy} {hs hs' : List Request}
    (he : hs.filterMap Request.event? = hs'.filterMap Request.event?) (user : Option User) (key : FactId) (p : Proof) :
    ((Cached.run P hs).read P user key p).2 = ((Cached.run P hs').read P user key p).2 := by
  rw [cached_read, cached_read, he]

/-! ## T6: the store, through the naming and the facts tupled for `u` -/

variable {P : Policy} {H B B' : Graph} {u : Option User}

/-- **`B` is the part of the store `H ++ B` that `u` is not shown.** It is
fresh to `H` (a store holds each fact with its predecessors, so `H` is closed
under them), and holds no fact tupled for `u` on the store. With `H` the
facts tupled for `u` and a request's givens, each with its ancestors, `B` is
the rest of the store. Nothing is asked of the rules' user queries: they may
read `B`. -/
structure Policy.Hidden (P : Policy) (u : Option User) (H B : Graph) : Prop where
  fresh : Fresh H B
  tupled : ∀ x, P.Tupled (H ++ B) u x → Outside B x

/-- Givens `B` holds none of are settled. -/
theorem settled_bindGivens {s : Specification} {gs : List FactId} (h : ∀ x ∈ gs, Outside B x) :
    Settled B (s.bindGivens gs) := fun _ id hn => h id (mem_of_lookup_zip hn)

theorem Settled.assignment {env : Env} (h : Settled B env) (γ : List (Name × Name)) :
    Settled B (assignment γ env) := fun n id hn => by
  simp only [JinagaSpec.assignment] at hn
  split at hn
  · exact h _ id hn
  · cases hn

/-! ### The decisions that read only the naming -/

/-- **T6, the feed decision.** Whether a rule covers a feed for `u` reads the
store only through whether the rule names `u`, under the assignments the
feed's correspondences fix. -/
theorem covers_congr {G G' : Graph} {R : Rule} {f : Proof}
    (hn : ∀ a ∈ R.assignments f, R.names G u a = R.names G' u a) : R.covers u f G = R.covers u f G' :=
  any_congr_mem hn

/-- **T6, the fact read's decision.** -/
theorem distributes_congr {G G' : Graph} {p : Proof}
    (hn : ∀ R ∈ P.rules, ∀ f ∈ p.feeds, ∀ a ∈ R.assignments f, R.names G u a = R.names G' u a) :
    P.distributes u p G = P.distributes u p G' :=
  congrArg (!p.feeds.isEmpty && ·) (all_congr_mem fun f hf => any_congr_mem fun R hR => covers_congr (hn R hR f hf))

/-- **T6, the hold.** Whether a content read is held (`Policy.reactive`)
reads the store only through whether the rules name `u`, under the
assignments the proof's correspondences fix. -/
theorem reactive_congr {G G' : Graph} {p : Proof}
    (hn : ∀ R ∈ P.rules, ∀ d' a, R.Assigns p d' a → R.names G u a = R.names G' u a) :
    P.reactive u p G = P.reactive u p G' :=
  congrArg (u.isSome && P.matches p && !·) (any_congr_mem fun R hR => any_congr_mem fun (d', a) h =>
    hn R hR d' a (Rule.mem_contentMatches.mp h))

/-! ### The content read -/

/-- Whether a descendant of a rule binds an unknown to `key`, under an
assignment for which the rule names `u`, reads only `H`: a descendant of the
form the rule is cut from tracks it (`Specification.feedForm_tracks`), and
has on `H` the solutions it has on the store, since `B` holds no fact the
rule's feeds tuple (`dependentFeeds_descendants`). The rule's share
specification is to have well-formed descendants and be placeable
(`Rule.Placeable`), as the loader asks (`Policy.placeable_of_isValid`). -/
theorem binds_local (hB : P.Hidden u H B) {R : Rule} (hR : R ∈ P.rules)
    (hwf : ∀ d ∈ R.share.descendants, WellFormed d) (hp : R.Placeable)
    {d : Specification} (hd : d ∈ R.share.descendants) {a : Env} (ha : Settled B a)
    (hn : R.names (H ++ B) u a = true) (key : FactId) : d.Binds (H ++ B) a key ↔ d.Binds H a key := by
  obtain ⟨dW, hdW, ht⟩ := R.share.feedForm_tracks hwf hp.1 hd
  have hcut := Rule.cut_of_placeable (Rule.isPlaceable_iff.2 hp)
  have he := dependentFeeds_descendants (withDistinctLabels_descendants_wellFormed (Specification.collapsed_wellFormed hp.1))
    (withDistinctLabels_distinct _) (withDistinctLabels_rooted (Specification.collapsed_rooted hp.2)) hB.fresh ha
    (fun id hid => by
      obtain ⟨f, hf, hid⟩ := List.mem_flatMap.mp hid
      obtain ⟨t, ht, hid⟩ := List.mem_flatten.mp hid
      exact hB.tupled id ⟨R, hR, _, Rule.names_sound hn, f, hcut ▸ hf, t, ht, hid⟩) dW hdW
  simp only [Specification.Binds, has_settled ha]
  refine and_congr_right fun _ => and_congr_right fun hg => ?_
  have hg' : ∀ l ∈ d.usedGiven, (H ++ B).has a l = true := fun l hl => by rw [has_settled ha]; exact hg l hl
  exact ⟨ht.binds hg' hg fun σ => (he σ).symm, ht.binds hg hg' he⟩

/-- **T6, the content decision.** Two stores that share `H`, on which the
rest is hidden from `u`, and on which the rules name `u` alike under the
assignments the proof's correspondences fix, decide alike whether `u` reads
the content of `key`: a refusal reads nothing else of the store. Each rule's
share specification is to have well-formed descendants and be placeable
(`Rule.Placeable`, decided by `Rule.isPlaceable`; the loader asks both,
`Policy.placeable_of_isValid`). -/
theorem admits_local (hB : P.Hidden u H B) (hB' : P.Hidden u H B') (hcon : ∀ R ∈ P.rules, (∀ d ∈ R.share.descendants, WellFormed d) ∧ R.Placeable)
    {p : Proof} (hg : ∀ x ∈ p.givens, Outside B x) (hg' : ∀ x ∈ p.givens, Outside B' x)
    (hn : ∀ R ∈ P.rules, ∀ d' a, R.Assigns p d' a → R.names (H ++ B) u a = R.names (H ++ B') u a) (key : FactId) :
    P.admits (H ++ B) u key p = P.admits (H ++ B') u key p := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [admits_iff, admits_iff]
  refine exists_congr fun R => and_congr_right fun hR => exists_congr fun d' => exists_congr fun a =>
    and_congr_right fun hA => ?_
  have hna := hn R hR d' a hA
  obtain ⟨hd', d, -, γ, -, rfl⟩ := hA
  rw [hna]
  exact and_congr_right fun hn' =>
    (binds_local hB hR (hcon R hR).1 (hcon R hR).2 hd' ((settled_bindGivens hg).assignment γ) (hna.trans hn') key).trans
      (binds_local hB' hR (hcon R hR).1 (hcon R hR).2 hd' ((settled_bindGivens hg').assignment γ) hn' key).symm

/-- **T6, the content read.** On two such stores the answer to `u` is the
same. With `read_objects_returned`, it reads the objects only where the rules
return the key to `u`. -/
theorem read_local (hB : P.Hidden u H B) (hB' : P.Hidden u H B') (hcon : ∀ R ∈ P.rules, (∀ d ∈ R.share.descendants, WellFormed d) ∧ R.Placeable)
    {p : Proof} (hg : ∀ x ∈ p.givens, Outside B x) (hg' : ∀ x ∈ p.givens, Outside B' x)
    (hn : ∀ R ∈ P.rules, ∀ d' a, R.Assigns p d' a → R.names (H ++ B) u a = R.names (H ++ B') u a) (key : FactId)
    (objects : List (FactId × Bytes)) :
    ({ store := H ++ B, objects } : Replicator).read P u key p =
      ({ store := H ++ B', objects } : Replicator).read P u key p := by
  simp only [Replicator.read, admits_local hB hB' hcon hg hg' hn key]

/-! ### The fact read -/

/-- **T6, the fact read's results.** A read the rules let `u` run reads on
`H` what it reads on the whole store (T3, `reads_relevant`), whether or not
the store holds its givens. -/
theorem reads_local (hB : P.Hidden u H B) {p : Proof} (hb : p.bound = true)
    (hg : ∀ x ∈ p.givens, Outside B x) (hd : P.distributes u p (H ++ B) = true) :
    ∀ r, p.spec.Reads H (p.spec.bindGivens p.givens) r ↔ p.spec.Reads (H ++ B) (p.spec.bindGivens p.givens) r := by
  have henv := settled_bindGivens (s := p.spec) hg
  by_cases hgiv : ∀ l ∈ p.spec.given, H.has (p.spec.bindGivens p.givens) l = true
  · exact reads_relevant hb hd hB.fresh henv hgiv hB.tupled
  · intro r
    simp only [Specification.Reads, List.all_eq_true, has_settled henv, hgiv, false_and]

/-- The same answer to a fact read: equal, or results that are the same up
to the order of each one's rows (`Specification.Reads`). -/
def ReadResponse.Same : ReadResponse → ReadResponse → Prop
  | .results rs, .results rs' => ∀ r : Result, (∃ r' ∈ rs, r.SetEq r') ↔ ∃ r' ∈ rs', r.SetEq r'
  | a, b => a = b

theorem ReadResponse.Same.refl : ∀ a : ReadResponse, a.Same a
  | .results _ => fun _ => .rfl
  | .badRequest | .unauthenticated | .forbidden => rfl

/-- **T6, the fact read.** Two stores that share `H`, on which the rest is
hidden from `u`, and on which the rules name `u` alike under the assignments
the correspondences of the proof's feeds fix, give `u` the same answer. A
proof that gives some match no path condition is not bound (`Proof.bound`),
and both answer 400. -/
theorem readFacts_local (hB : P.Hidden u H B) (hB' : P.Hidden u H B') {p : Proof}
    (hg : ∀ x ∈ p.givens, Outside B x) (hg' : ∀ x ∈ p.givens, Outside B' x)
    (hn : ∀ R ∈ P.rules, ∀ f ∈ p.feeds, ∀ a ∈ R.assignments f, R.names (H ++ B) u a = R.names (H ++ B') u a)
    (objects objects' : List (FactId × Bytes)) :
    (({ store := H ++ B, objects } : Replicator).readFacts P u p).Same
      (({ store := H ++ B', objects := objects' } : Replicator).readFacts P u p) := by
  cases hb : p.bound
  · simp [Replicator.readFacts, hb, ReadResponse.Same]
  · rw [readFacts_bound hb, readFacts_bound hb, ← distributes_congr hn]
    split; · exact .refl _
    cases hd : P.distributes u p (H ++ B)
    · simp only [Bool.not_false, ite_true]; exact .refl _
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ReadResponse.Same]
      exact fun r => reads_iff_readsOf.symm.trans <| (reads_local hB hb hg hd r).symm.trans <|
        (reads_local hB' hb hg' (distributes_congr hn ▸ hd) r).trans reads_iff_readsOf

/-! ### A feed's page -/

/-- **T6, a feed's page.** A page of a feed a rule covers for `u`, through
any correspondence, holds on the whole store the tuples it holds on `H`. The
feed's solutions on a graph are those of the rule's feed it corresponds to
(`correspondences_sound`), and the rule's feeds have on `H` the solutions
they have on the store (`dependentFeeds_local`): a filter that failed only on
the store would have a witness in a tuple of a feed of the rule's cut. A rule
has a feed only when its placed form is well formed and gives every match a
path condition (`Rule.isPlaceable`), so nothing is asked of the rule. -/
theorem page_local (hB : P.Hidden u H B) {R : Rule} (hR : R ∈ P.rules) {f : Proof} (hg : ∀ x ∈ f.givens, Outside B x) (hc : R.covers u f (H ++ B) = true) :
    ∀ t, t ∈ f.spec.tuples (H ++ B) (f.spec.bindGivens f.givens) ↔ t ∈ f.spec.tuples H (f.spec.bindGivens f.givens) := by
  obtain ⟨f', hf', γ, hγ, hn⟩ := Rule.covers_sound hc
  have hpl := Rule.isPlaceable_of_mem_cut (Rule.mem_cut hf')
  obtain ⟨hpw, hpr⟩ := Rule.isPlaceable_iff.1 hpl
  have hcut := Rule.cut_of_placeable hpl
  have h := dependentFeeds_local (Specification.collapsed_wellFormed hpw) (Specification.collapsed_rooted hpr) hB.fresh
    ((settled_bindGivens hg).assignment γ) (fun id hid => by
      obtain ⟨f1, hf1, hid⟩ := List.mem_flatMap.mp hid
      obtain ⟨t, ht, hid⟩ := List.mem_flatten.mp hid
      exact hB.tupled id ⟨R, hR, _, hn, f1, hcut ▸ hf1, t, ht, hid⟩) f' (by have := Rule.mem_cut hf'; rwa [hcut] at this)
  have : ∀ σ, σ ∈ evalMatches (H ++ B) (f.spec.bindGivens f.givens) f.spec.matchList ↔
      σ ∈ evalMatches H (f.spec.bindGivens f.givens) f.spec.matchList := fun σ =>
    ⟨fun hσ => let ⟨σ', hσ', _, hk⟩ := correspondences_sound hγ hσ; hk H ((h σ').mpr hσ'),
      fun hσ => let ⟨σ', hσ', _, hk⟩ := correspondences_sound hγ hσ; hk (H ++ B) ((h σ').mp hσ')⟩
  intro t
  simp only [Specification.tuples, List.mem_map, this]

/-- The same answer to a feed request: equal, or pages of the same tuples. -/
def FeedResponse.Same : FeedResponse → FeedResponse → Prop
  | .page ts, .page ts' => ∀ t, t ∈ ts ↔ t ∈ ts'
  | a, b => a = b

theorem FeedResponse.Same.refl : ∀ a : FeedResponse, a.Same a
  | .page _ => fun _ => .rfl
  | .badRequest | .unauthenticated | .forbidden => rfl

/-- **T6, the feed endpoint.** Two stores that share `H`, on which the rest
is hidden from `u`, and on which the rules name `u` alike under the
assignments the feed's correspondences fix, give `u` the same answer to a
feed request: refused alike on both (400, 401 or 403), or pages of the same tuples. Nothing is asked
of the rules: a rule has a feed only when its placed form is well formed and
gives every match a path condition (`Rule.cut`). -/
theorem feed_local (hB : P.Hidden u H B) (hB' : P.Hidden u H B') {f : Proof} (hg : ∀ x ∈ f.givens, Outside B x) (hg' : ∀ x ∈ f.givens, Outside B' x)
    (hn : ∀ R ∈ P.rules, ∀ a ∈ R.assignments f, R.names (H ++ B) u a = R.names (H ++ B') u a)
    (objects objects' : List (FactId × Bytes)) :
    (({ store := H ++ B, objects } : Replicator).feed P u f).Same
      (({ store := H ++ B', objects := objects' } : Replicator).feed P u f) := by
  cases hb : f.bound; · simp [Replicator.feed, hb, FeedResponse.Same]
  simp only [Replicator.feed, hb, ← any_congr_mem fun R hR => covers_congr (hn R hR)]
  cases P.rules.any (·.shares f.spec); · exact .refl _
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  cases hc : P.rules.any (·.covers u f (H ++ B))
  · exact .refl _
  · obtain ⟨R, hR, hc⟩ := List.any_eq_true.mp hc
    simp only [ite_true, FeedResponse.Same]
    exact fun t => (page_local hB hR hg hc t).trans (page_local hB' hR hg' (covers_congr (hn R hR) ▸ hc) t).symm

/-! ### `/load` -/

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

/-- **T6, `/load`.** When the pages recorded as served to `u` name only
facts `B` does not hold, `/load` gives `u` from the whole store what it gives
from `H`. -/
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

/-- **T6, `/load`, under the session's duty.** When every fact recorded as
served to `u` is tupled for `u` on the store now (kept by `serve_tupled`,
given by `Session.refresh`, `refresh_tupled`), `/load` gives `u` from the
whole store what it gives from `H`. T1 (`feed_relevant`) gives the duty at
the time of each page; a later fact can remove a tuple. -/
theorem load_local_of_tupled (hB : P.Hidden u H B) {served : Served}
    (hc : ∀ p ∈ served, p.1 = u → P.Tupled (H ++ B) u p.2) (ids : List FactId) (objects objects' : List (FactId × Bytes)) :
    ({ store := H ++ B, objects } : Replicator).load served u ids =
      ({ store := H, objects := objects' } : Replicator).load served u ids :=
  load_local hB.fresh (fun p hp hu => hB.tupled _ (hc p hp hu)) ids objects objects'

/-- **Serving keeps the duty.** A session whose record names only facts
tupled for their user now records, serving a page, only facts tupled for its
user (T1, `serve_served`). -/
theorem serve_tupled {s : Session} (hc : ∀ p ∈ s.served, P.Tupled s.replicator.store p.1 p.2) (f : Proof) :
    ∀ p ∈ (s.serve P u f).1.served, P.Tupled (s.serve P u f).1.replicator.store p.1 p.2 := by
  have hr : (s.serve P u f).1.replicator = s.replicator := by
    simp only [Session.serve]; split <;> rfl
  intro p hp
  rw [hr]
  exact (serve_served p hp).elim (hc p) fun ⟨h, ht⟩ => h ▸ ht

/-- **Refreshing keeps the duty.** After `Session.refresh`, every fact the
session records is tupled for its user on the current store, whatever the
record held before and whichever pages it asks for again (T1,
`feed_relevant`). -/
theorem refresh_tupled {s : Session} {pages : List (Option User × Proof)} :
    ∀ p ∈ (s.refresh P pages).served, P.Tupled s.replicator.store p.1 p.2 := by
  rintro ⟨v, x⟩ hp
  simp only [Session.refresh, List.mem_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨-, ⟨w, f⟩, -, rfl, hpage⟩ := hp
  split at hpage
  · rename_i ts h
    obtain ⟨t, ht, hx⟩ := List.any_eq_true.mp hpage
    exact feed_relevant h t ht x (List.contains_iff_mem.mp hx)
  · cases hpage

end JinagaSpec
