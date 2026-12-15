import JinagaSpec.Proofs.Withhold
import JinagaSpec.Proofs.Monotone
import JinagaSpec.Proofs.DependentPage
import JinagaSpec.GrantFeeds

/-!
# Cut G (jinaga-spec#165 T18b)

What is proved of cut G (`grantFeeds`), production's cut since T18b
(`Specification.feeds`): the general cut theorems, stated for every cut but
the written one, name it here; and the check that a read's feeds withhold
what it does not permit (`withholdPChecks`) is sound.
-/
namespace JinagaSpec

/-! ## The cut theorems, of cut G

Each holds of every cut but the written one; a host's grants are held as
`Cutting.hostOf` names them, and the matches before it as `Cutting.hostsOf`
does. -/

/-- **Cut G covers the read**, at every depth (`cutFeeds_cover`). -/
theorem grantFeeds_cover {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    (hf : Fresh g B) {env : Env} (henv : Settled B env)
    (hgiv : ∀ l ∈ s.given, g.has env l = true) (hdel : ∀ id ∈ deliver (grantFeeds s) (g ++ B) env, Outside B id) :
    ∀ r, s.Reads g env r ↔ s.Reads (g ++ B) env r :=
  cutFeeds_cover (dep := .grant s.grantCtx) nofun hwf hd hr hf henv hgiv hdel

/-- **Cut G has monotone cover**: convergence (`cutFeeds_monotone`). -/
theorem grantFeeds_monotone {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList) :
    MonotoneCover s (grantFeeds s) :=
  cutFeeds_monotone (dep := .grant s.grantCtx) nofun hwf hd hr

/-- **Each feed of cut G reads on the replica what it reads on the replicator's
graph**: the page (`cutFeeds_local_distinct`). -/
theorem grantFeeds_local {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) (hr : ∀ d ∈ s.descendants, RootedMatches d.matchList)
    (hf : Fresh g B) (henv : Settled B env) (hdel : ∀ id ∈ deliver (grantFeeds s) (g ++ B) env, Outside B id) :
    ∀ f ∈ grantFeeds s, ∀ σ, σ ∈ evalMatches g env f.matchList ↔ σ ∈ evalMatches (g ++ B) env f.matchList :=
  cutFeeds_local_distinct (dep := .grant s.grantCtx) nofun hwf hd hr hf henv hdel

/-- **Cut G's feeds are canonical** (`cutFeeds_canonical`). -/
theorem grantFeeds_canonical {s : Specification} (hs : s.Apart) : ∀ f ∈ grantFeeds s, f.canonical = true :=
  cutFeeds_canonical (dep := .grant s.grantCtx) nofun hs

/-- **Each feed of cut G binds each label once** (`cutFeeds_nodup`). -/
theorem grantFeeds_nodup {s : Specification} (hwf : ∀ d ∈ s.descendants, WellFormed d)
    (hd : ∀ d ∈ s.descendants, DistinctLabels d) : ∀ f ∈ grantFeeds s, (names f.matchList).Nodup :=
  cutFeeds_nodup (dep := .grant s.grantCtx) nofun hwf hd

/-- **Cut G defers**: a feed that names a match after a hosted condition
passes the condition (`cutFeeds_defer_hosted`). -/
theorem grantFeeds_defer_hosted {s : Specification}
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d)
    (hh : ∀ d ∈ s.descendants, Hosted d.matchList) (G : Graph) {env : Env}
    (henv : ∀ x, x ∉ s.given.map (·.name) → env x = none) :
    ∀ f ∈ grantFeeds s, ∃ d ∈ s.descendants, (∀ y ∈ names f.matchList, y ∈ declaredMatches d.matchList) ∧
      ∀ a m b, d.matchList = a ++ m :: b → (∃ y ∈ names (flatten b), y ∈ names f.matchList) →
        ∀ τ ∈ evalMatches G env f.matchList, ∀ ns ∈ negativesOf [m], Passes G τ ns :=
  cutFeeds_defer_hosted (dep := .grant s.grantCtx) nofun hwf hd hh G henv

/-- **No feed of a tier, cut G, is a product** (`tierBy_cut_linked`). -/
theorem tierBy_grant_linked {several forks : Bool} {s : Specification} (hc : s.TierBy several forks)
    (hwf : ∀ d ∈ s.descendants, WellFormed d) (hd : ∀ d ∈ s.descendants, DistinctLabels d) :
    ∀ f ∈ grantFeeds s, Linked (level f.matchList) :=
  tierBy_cut_linked (dep := .grant s.grantCtx) nofun hc hwf hd

/-- **The rule that shares a read establishes its feeds, cut G** (`Rule.sharesBy_read`). -/
theorem Rule.grantShares_read {k : GrantCtx} {R : Rule} {s : Specification} (hp : R.isCuttable = true)
    (hR : R.share.feedForm = s.feedForm) {f : Specification} (hf : f ∈ buildFeedsBy (.grant k) (withDistinctLabels s.feedForm))
    (hj : isJoined f = true) (hc : f.canonical = true) : sharesIn (establish (R.feedsBy (.grant k))) f = true :=
  Rule.sharesBy_read hp hR hf hj hc

/-! ## What a read permits

`withholdPChecks` is sound (`withholdsP_of_checks`): P follows from the check,
not from a proof about the cut. What a read permits binds, with each host,
the matches it needs, its grants wherever they are written, and,
transitively, what each of those needs and its grants (`GrantCtx.hostNeeds`,
which reads no cut): *a grant travels with what it grants*, applied down the
chain. The proof holds for any list of candidate witness contexts: it
generalizes `closedPart` away and uses only the check's own conjuncts
(`contextOK`, `witnessClosed`, `backedBy`); the check takes the plain
contexts of what the read permits (`Specification.permittedContextsBy`,
T18c). Cut G, production since T18b, passes the check on every bound read
screened (`CheckFeeds.lean`, `docs/tiers.md`, T18c): checked, not proved. -/

theorem mem_permitted_of_rep {t : Specification} {g : Graph} {env : Env} {pg : List Name} {p : List Match × List (List Match)}
    (hp : p ∈ t.permittedReps pg) {ρ : Env} (hρ : ρ ∈ evalMatches g env p.1) (hps : ∀ ns ∈ p.2, Passes g ρ ns)
    {x : Name} (hx : x ∈ names p.1) {id : FactId} (hid : ρ x = some id) : id ∈ t.permitted g env pg := by
  obtain ⟨⟨pre, w, gs⟩, hc, rfl⟩ := List.mem_map.1 hp
  refine self_mem_ancestorsOf (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hc, List.mem_flatMap.2 ⟨ρ,
    List.mem_filter.2 ⟨hρ, List.all_eq_true.2 fun ns hns => passes_iff.2 (hps ns hns)⟩,
    List.mem_filterMap.2 ⟨x, by simpa [names] using hx, hid⟩⟩⟩))

/-- **The check is sound: feeds that pass `withholdPChecks t` withhold what
the form `t` does not permit, on every graph.** -/
theorem withholdsP_of_checks {t : Specification} {Fs : List Specification} {pg : List Name}
    (h : withholdPChecks t Fs pg = true) : WithholdsP t Fs pg := by
  simp only [withholdPChecks] at h
  generalize closedPart _ _ _ = ctxs at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hokr, hok⟩, hcl⟩, hF⟩ := h
  have hokr' := fun p hp => ctxOK_of_contextOK (hokr p hp)
  have hok' := fun p hp => ctxOK_of_contextOK (hok p hp)
  have hfeed : ∀ f ∈ Fs, Backed (t.permittedReps pg) ctxs f.matchList ∧ _ := fun f hf =>
    have ⟨hb, ho⟩ := hF f hf; ⟨backed_of_backedBy hb, feedOK_sound ho⟩
  intro g env
  refine ⟨fun φ hφ => ?_, fun keep hkp f hf φ => ?_⟩
  · obtain ⟨f, hf, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨tu, htu, hφ⟩ := List.mem_flatten.1 hφ
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 htu
    obtain ⟨x, hx, hid⟩ := List.mem_filterMap.1 hφ
    obtain ⟨hb, hsh, hsc, hnd, hfr⟩ := hfeed f hf
    have hx : x ∈ names f.matchList := by simpa [names] using hx
    have hs := sat_of_eval hsc hnd hfr hτ
    obtain ⟨p, hp, hxp, hpF, hG⟩ := hb.labels x hx
    have ok := hokr' _ hp
    obtain ⟨ρ, hρ, aρ⟩ := eval_of_sat ok.inScope (hs.of_paths hpF) (agree_of_eval hτ hfr)
    exact mem_permitted_of_rep hp hρ (fun ns hns => passes_agree aρ (ok.guards ns hns) (hG ns hns _ _ hs)) hxp
      (by rw [← aρ x (List.mem_append_right _ hxp)]; exact hid)
  · have hkept : ∀ id ∈ t.permitted g env pg, KeptBy g keep id := fun id hid a ha =>
      hkp a (ha.elim (· ▸ hid) fun ha => ancestorsOf_complete ha hid)
    obtain ⟨hb, hsh, hsc, hnd, hfr⟩ := hfeed f hf
    simp only [deliver, Specification.tuples, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_flatten,
      List.mem_map, feed_part hok' hokr' (fun p hp ρ hρ hps x hx id hid => hkept id (mem_permitted_of_rep hp hρ hps hx hid))
        (fun x hx id hid => by
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
          exact hkept id (self_mem_ancestorsOf (List.mem_append_left _ (List.mem_filterMap.2 ⟨l, hl, hid⟩))))
        (witnessClosed_iff hcl) hb hsc hnd hfr hsh]

end JinagaSpec
