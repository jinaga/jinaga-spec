import JinagaSpec.Proofs.Serve
import JinagaSpec.Proofs.ContentHold

/-!
# Projection independence (jinaga-spec#88, T5)

Fact, field and hash projections only decide what the application sees. So
changing them, in the proof or in a rule's share specification, changes no
decision: `Specification.erase` drops them at every depth and keeps the child
specifications, and two specifications that differ only in them have the same
erasure.

* `feeds_erase`: a specification's feeds are its erasure's. So whether a rule
  covers a feed and the fact read's distribution check
  (`distributes_erase`), and the feed endpoint's answer (`feed_erase`), do
  not depend on them.
* `admits_erase`, `admits_rules_erase`: neither does the content decision,
  which reads each descendant only through its givens and matches
  (`Specification.key`, `descendants_erase`).
* `reactive_erase`, `reactive_rules_erase`: nor whether a read is held.
* `read_erase`: two bound proofs whose specifications have the same erasure,
  run with the same givens, get the same answer from the content read.

What T5 does not cover:

* A rule's user query projects the user, so its projection is not one of
  these: changing it changes who is named.
* `Proof.bound` (RR-1) reads the projection, as every endpoint that takes a
  specification does: a projection that names a label out of scope is a 400.
  `read_erase` assumes both proofs bound, and `feed_erase` that both feeds
  are bound or neither is.
* The fact read (`FactRead.lean`) keeps `Specification.projectsOutputs`, a
  structural test on the projection that decides what the read may return
  (jinaga-spec#88 keeps it as the sufficient test for T3). Its decision
  depends on the proof's projection by design: projecting a given is refused
  where projecting an unknown is not. So T5 holds of the fact read's
  distribution check (`Policy.distributes`), not of its whole decision.
-/
namespace JinagaSpec

theorem children_eraseList : ∀ cs : List Component,
    (Projection.composite (Component.eraseList cs)).children =
      (Projection.composite cs).children.map fun c => (c.1, c.2.erase)
  | [] => rfl
  | .specification n ms p :: cs => by
    simp only [Component.eraseList, Projection.children, List.filterMap_cons, List.map_cons]
    have := children_eraseList cs; simp only [Projection.children] at this; rw [this]
  | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
    simp only [Component.eraseList, Projection.children, List.filterMap_cons]
    have := children_eraseList cs; simp only [Projection.children] at this; rw [this]

theorem Projection.children_erase (p : Projection) : p.erase.children = p.children.map fun c => (c.1, c.2.erase) := by
  cases p with
  | fact => rfl
  | composite cs => rw [Projection.erase]; exact children_eraseList cs

theorem flatMap_attach_val {α β : Type} {l : List α} (F : α → List β) : l.attach.flatMap (fun a => F a.1) = l.flatMap F := by
  conv => rhs; rw [← List.attach_map_subtype_val l]
  rw [List.flatMap_map]

theorem Projection.paths_erase : ∀ p : Projection, p.erase.paths.map (·.1) = p.paths.map (·.1)
  | p => by
    rw [Projection.paths, Projection.paths]
    simp only [List.map_cons, List.map_flatMap, List.map_map]
    congr 1
    let G : List Match × Projection → List (List Match) := fun c => c.2.paths.map fun x => c.1 ++ x.1
    refine (flatMap_attach_val G).trans (Eq.trans ?_ (flatMap_attach_val G).symm)
    rw [Projection.children_erase, List.flatMap_map]
    refine flatMap_congr fun c hc => ?_
    have := Projection.paths_erase c.2
    simp only [G]
    have h := congrArg (List.map (c.1 ++ ·)) this
    simpa only [List.map_map, Function.comp_def] using h
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

mutual
  theorem renameProjection_erase (ρ : Name → Name) (d : List Name) : ∀ (t : List Name) (p : Projection),
      renameProjection ρ d t p.erase = ((renameProjection ρ d t p).1, (renameProjection ρ d t p).2.erase)
    | t, .fact l => by simp [Projection.erase, renameProjection, renameComponents]
    | t, .composite cs => by
      simp only [Projection.erase, renameProjection, renameComponents_erase ρ d t cs]
  theorem renameComponents_erase (ρ : Name → Name) (d : List Name) : ∀ (t : List Name) (cs : List Component),
      renameComponents ρ d t (Component.eraseList cs) =
        ((renameComponents ρ d t cs).1, Component.eraseList (renameComponents ρ d t cs).2)
    | t, [] => by simp [Component.eraseList, renameComponents]
    | t, .specification n ms p :: cs => by
      simp only [Component.eraseList, renameComponents, renameComponent, renameProjection_erase, renameComponents_erase]
    | t, .fact .. :: cs | t, .field .. :: cs | t, .hash .. :: cs => by
      simp only [Component.eraseList, renameComponents, renameComponent, renameComponents_erase]
end

theorem Projection.projectionFeeds_erase : ∀ (p : Projection) (P : List Match), projectionFeeds p.erase P = projectionFeeds p P
  | p, P => by
    rw [projectionFeeds, projectionFeeds]
    congr 1
    let G : List Match × Projection → List (List Match) := fun c => levelFeeds (projectionFeeds c.2) P c.1
    refine (flatMap_attach_val (fun c : List Match × Projection => levelFeeds (projectionFeeds c.2) P c.1)).trans
      (Eq.trans ?_ (flatMap_attach_val G).symm)
    rw [Projection.children_erase, List.flatMap_map]
    refine flatMap_congr fun c hc => ?_
    exact congrArg (levelFeeds · P c.1) (funext (Projection.projectionFeeds_erase c.2))
termination_by p => sizeOf p
decreasing_by exact Projection.sizeOf_children hc

theorem Specification.descendants_erase (s : Specification) :
    s.erase.descendants.map (fun d => (d.given, d.matchList)) = s.descendants.map fun d => (d.given, d.matchList) := by
  have h := congrArg (List.map fun m => (s.given, s.matchList ++ m)) s.projection.paths_erase
  simpa only [Specification.descendants, Specification.erase, List.map_map, Function.comp_def] using h

theorem Specification.labelsOf_erase (s : Specification) : s.erase.labelsOf = s.labelsOf := by
  have h := congrArg (List.flatMap fun x : List Label × List Match => declaredMatches x.2) s.descendants_erase
  simp only [List.flatMap_map] at h
  simp only [Specification.labelsOf, h]
  rfl

theorem withDistinctLabels_erase (s : Specification) : withDistinctLabels s.erase = (withDistinctLabels s).erase := by
  simp only [withDistinctLabels, Specification.labelsOf_erase]
  simp only [Specification.erase, renameProjection_erase]

mutual
  theorem collapseProjection_erase (L : List Label) :
      ∀ p : Projection, collapseProjection L p.erase = (collapseProjection L p).erase
    | .fact _ => rfl
    | .composite cs => by simp only [Projection.erase, collapseProjection, collapseComponents_erase L cs]
  theorem collapseComponents_erase (L : List Label) :
      ∀ cs : List Component, collapseComponents L (Component.eraseList cs) = Component.eraseList (collapseComponents L cs)
    | [] => rfl
    | .specification n ms p :: cs => by
      simp only [Component.eraseList, collapseComponents, collapseProjection_erase, collapseComponents_erase L cs]
    | .fact .. :: cs | .field .. :: cs | .hash .. :: cs => by
      simp only [Component.eraseList, collapseComponents, collapseComponents_erase L cs]
end

theorem Specification.collapse_erase (s : Specification) : s.erase.collapse = s.collapse.erase := by
  simp only [Specification.collapse, Specification.erase, collapseProjection_erase]

theorem Specification.collapsed_erase (s : Specification) : s.erase.collapsed = s.collapsed.erase := by
  rw [Specification.collapsed, Specification.collapsed, withDistinctLabels_erase, Specification.collapse_erase]

theorem Specification.feeds_erase (s : Specification) : s.erase.feeds = s.feeds := by
  rw [Specification.feeds, Specification.feeds, withDistinctLabels_erase, buildFeeds, buildFeeds]
  simp only [Specification.erase]
  rw [funext (Projection.projectionFeeds_erase (withDistinctLabels s).projection)]
  rfl


/-! ## The content decision reads a descendant through its givens and matches -/

/-- What the content decision reads of a descendant: its givens and matches. -/
def Specification.key (d : Specification) : List Label × List Match := (d.given, d.matchList)

/-- Lists that agree under `k` agree under functions that agree wherever `k`
does. -/
theorem map_key {α κ β : Type} {k : α → κ} {F G : α → β} (hF : ∀ a b, k a = k b → F a = G b) :
    ∀ {L1 L2 : List α}, L1.map k = L2.map k → L1.map F = L2.map G
  | [], [], _ => rfl
  | a :: L1, b :: L2, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨hF a b h.1, map_key hF h.2⟩

theorem Specification.descendants_key (s : Specification) :
    s.erase.descendants.map Specification.key = s.descendants.map Specification.key :=
  s.descendants_erase

/-- The correspondences of two specifications read only their keys. -/
theorem correspondences_key {s s' t t' : Specification} (hs : s.key = s'.key) (ht : t.key = t'.key) :
    s.correspondences t = s'.correspondences t' := by
  obtain ⟨_, _, _⟩ := s; obtain ⟨_, _, _⟩ := s'; obtain ⟨_, _, _⟩ := t; obtain ⟨_, _, _⟩ := t'
  simp only [Specification.key, Prod.mk.injEq] at hs ht
  obtain ⟨rfl, rfl⟩ := hs; obtain ⟨rfl, rfl⟩ := ht
  rfl

theorem keyProof_key {d d' : Specification} (h : d.key = d'.key) (a : Env) : d.keyProof a = d'.keyProof a := by
  obtain ⟨_, _, _⟩ := d; obtain ⟨_, _, _⟩ := d'
  simp only [Specification.key, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- The ways a rule matches a proof, each read through its rule descendant's
key, depend on the two specifications only through their descendants' keys. -/
theorem contentMatches_key {R R' : Rule} {p p' : Proof} (hg : p.givens = p'.givens)
    (hp : p.spec.descendants.map Specification.key = p'.spec.descendants.map Specification.key)
    (hR : R.share.descendants.map Specification.key = R'.share.descendants.map Specification.key) :
    (R.contentMatches p).map (fun x => (x.1.key, x.2)) = (R'.contentMatches p').map (fun x => (x.1.key, x.2)) := by
  simp only [Rule.contentMatches, List.map_flatMap, List.map_map, ← hg]
  simp only [List.flatMap_def]
  refine congrArg List.flatten (map_key (fun d d' hd => ?_) hp)
  refine congrArg List.flatten (map_key (fun e e' he => ?_) hR)
  simp only [correspondences_key hd he, Function.comp_def, he]
  obtain ⟨_, _, _⟩ := d; obtain ⟨_, _, _⟩ := d'
  simp only [Specification.key, Prod.mk.injEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  rfl


/-- A descendant with the key `k`, projecting nothing. -/
def Specification.ofKey (k : List Label × List Match) : Specification :=
  { given := k.1, matchList := k.2, projection := .composite [] }

theorem any_contentMatches_key {R R' : Rule} {p p' : Proof}
    (h : (R.contentMatches p).map (fun x => (x.1.key, x.2)) = (R'.contentMatches p').map (fun x => (x.1.key, x.2)))
    (F : (List Label × List Match) × Env → Bool) :
    (R.contentMatches p).any (fun x => F (x.1.key, x.2)) = (R'.contentMatches p').any (fun x => F (x.1.key, x.2)) := by
  simpa [List.any_map, Function.comp_def] using congrArg (List.any · F) h

/-- Two rules with the same givens and user query, and descendants of the same
keys, decide the same for proofs whose descendants have the same keys. -/
theorem decisions_key {R R' : Rule} (hu : R.user = R'.user) (hgv : R.share.given = R'.share.given)
    {p p' : Proof} (hg : p.givens = p'.givens)
    (hp : p.spec.descendants.map Specification.key = p'.spec.descendants.map Specification.key)
    (hR : R.share.descendants.map Specification.key = R'.share.descendants.map Specification.key) :
    R.returns g u key p = R'.returns g u key p' ∧
      ((R.contentMatches p).any fun x => R.names g u x.2) = ((R'.contentMatches p').any fun x => R'.names g u x.2) ∧
      (R.contentMatches p).isEmpty = (R'.contentMatches p').isEmpty := by
  have h := contentMatches_key hg hp hR
  have hn : R.names = R'.names := by funext g u a; simp only [Rule.names, Rule.userProof, hu, hgv]
  have hk : ∀ x : Specification × Env, x.1.keyProof x.2 = (Specification.ofKey x.1.key).keyProof x.2 :=
    fun x => keyProof_key rfl x.2
  refine ⟨?_, ?_, ?_⟩
  · simp only [Rule.returns, hk, ← hn]
    exact any_contentMatches_key h fun x =>
      R.names g u x.2 && ((Specification.ofKey x.1).isKeyRunnable && ((Specification.ofKey x.1).keyProof x.2).any _)
  · rw [← hn]; exact any_contentMatches_key h fun x => R.names g u x.2
  · simpa using congrArg List.isEmpty h

/-- The rule with its share specification's fact, field and hash projections
dropped. Its user query is kept: it projects the user. -/
def Rule.erase (R : Rule) : Rule := { R with share := R.share.erase }

/-- A rule's writing feeds are its erasure's: its writings drop the fact,
field and hash projections already. -/
theorem Rule.writingFeeds_erase (R : Rule) : R.erase.writingFeeds = R.writingFeeds := by
  simp only [Rule.writingFeeds, Rule.connectedWritings, Specification.writings, Specification.normalize, Rule.erase,
    Specification.collapse_erase]
  simp only [Specification.erase, Projection.erase_erase]

/-- A rule's established feeds are its erasure's. -/
theorem Rule.established_erase (R : Rule) : R.erase.established = R.established := by
  simp only [Rule.established, Rule.writingFeeds_erase]

/-- `decisions_key` for a proof and its erasure. -/
theorem decisions_proof_erase (R : Rule) (p : Proof) (g : Graph) (u : Option User) (key : FactId) :
    R.returns g u key { p with spec := p.spec.erase } = R.returns g u key p ∧
      ((R.contentMatches { p with spec := p.spec.erase }).any fun x => R.names g u x.2) = ((R.contentMatches p).any fun x => R.names g u x.2) ∧
      (R.contentMatches { p with spec := p.spec.erase }).isEmpty = (R.contentMatches p).isEmpty :=
  decisions_key rfl rfl rfl p.spec.descendants_key rfl

/-- `decisions_key` for a rule and its erasure. -/
theorem decisions_rule_erase (R : Rule) (p : Proof) (g : Graph) (u : Option User) (key : FactId) :
    R.erase.returns g u key p = R.returns g u key p ∧
      ((R.erase.contentMatches p).any fun x => R.erase.names g u x.2) = ((R.contentMatches p).any fun x => R.names g u x.2) ∧
      (R.erase.contentMatches p).isEmpty = (R.contentMatches p).isEmpty :=
  decisions_key (R := R.erase) (R' := R) rfl rfl rfl rfl R.share.descendants_key

/-- **T5, content.** Changing the proof's fact, field and hash projections
changes no content decision. -/
theorem admits_erase {P : Policy} (g : Graph) (u : Option User) (key : FactId) (p : Proof) :
    P.admits g u key { p with spec := p.spec.erase } = P.admits g u key p :=
  any_congr_mem fun R _ => (decisions_proof_erase R p g u key).1

/-- Nor whether some rule's share specification matches the proof. -/
theorem matches_erase {P : Policy} (p : Proof) :
    P.matches { p with spec := p.spec.erase } = P.matches p :=
  any_congr_mem fun R _ => by rw [(decisions_proof_erase R p [] none 0).2.2]

/-- Nor whether some rule with a user query does. -/
theorem matchesNamed_erase {P : Policy} (p : Proof) :
    P.matchesNamed { p with spec := p.spec.erase } = P.matchesNamed p :=
  any_congr_mem fun R _ => by rw [(decisions_proof_erase R p [] none 0).2.2]

/-- **T5, content, for the rules.** Nor does changing the fact, field and hash
projections of the rules' share specifications. -/
theorem admits_rules_erase {P : Policy} (g : Graph) (u : Option User) (key : FactId) (p : Proof) :
    ({ P with rules := P.rules.map Rule.erase } : Policy).admits g u key p = P.admits g u key p := by
  simp only [Policy.admits, List.any_map, Function.comp_def]
  exact any_congr_mem fun R _ => (decisions_rule_erase R p g u key).1

/-- **T5, the hold.** Whether a read is Reactive does not depend on the
proof's fact, field and hash projections, or the rules'. -/
theorem reactive_erase {P : Policy} (u : Option User) (p : Proof) (g : Graph) :
    P.reactive u { p with spec := p.spec.erase } g = P.reactive u p g ∧
      ({ P with rules := P.rules.map Rule.erase } : Policy).reactive u p g = P.reactive u p g := by
  simp only [Policy.reactive, Policy.matches, Policy.names, List.any_map, Function.comp_def]
  constructor
  · rw [any_congr_mem fun R _ => congrArg (!·) (decisions_proof_erase R p g u 0).2.2,
      any_congr_mem fun R _ => (decisions_proof_erase R p g u 0).2.1]
  · rw [any_congr_mem fun R _ => congrArg (!·) (decisions_rule_erase R p g u 0).2.2,
      any_congr_mem fun R _ => (decisions_rule_erase R p g u 0).2.1]

/-- **T5, feeds.** Whether a rule covers a feed, and so the fact read's
distribution check, does not depend on the fact, field and hash projections of
the proof or of the rules' share specifications. -/
theorem distributes_erase {P : Policy} (u : Option User) (p : Proof) (g : Graph) :
    P.distributes u { p with spec := p.spec.erase } g = P.distributes u p g ∧
      ({ P with rules := P.rules.map Rule.erase } : Policy).distributes u p g = P.distributes u p g := by
  refine ⟨?_, ?_⟩
  · have hf : ({ p with spec := p.spec.erase } : Proof).feeds = p.feeds := by
      simp only [Proof.feeds, Specification.collapsed_erase, Specification.feeds_erase]; rfl
    simp only [Policy.distributes, hf]
  · simp only [Policy.distributes, List.any_map, Function.comp_def, Rule.covers, Rule.assignments, Rule.candidates,
      Rule.established_erase]
    rfl

/-- **T5, the feed endpoint.** A feed request whose specification differs
only in fact, field and hash projections gets the same answer, when both
are bound or neither is (`Proof.bound` reads the projection: 400 for one
that names a label out of scope). -/
theorem feed_erase {P : Policy} (r : Replicator) (user : Option User) (f : Proof)
    (hb : ({ f with spec := f.spec.erase } : Proof).bound = f.bound) :
    r.feed P user { f with spec := f.spec.erase } = r.feed P user f := by
  simp only [Replicator.feed, Rule.covers, Rule.assignments, hb]; rfl

/-- **T5, the content read.** Two bound proofs whose specifications differ
only in fact, field and hash projections, run with the same givens, get the
same answer. -/
theorem read_erase {P : Policy} {r : Replicator} {p p' : Proof} (hb : p.bound = true) (hb' : p'.bound = true)
    (he : p.spec.erase = p'.spec.erase) (hg : p.givens = p'.givens) (user : Option User) (key : FactId) :
    r.read P user key p = r.read P user key p' := by
  have : P.admits r.store user key p = P.admits r.store user key p' := by
    rw [← admits_erase, ← admits_erase (p := p'), he, hg]
  have hm : P.matches p = P.matches p' := by rw [← matches_erase, ← matches_erase (p := p'), he, hg]
  have hn : P.matchesNamed p = P.matchesNamed p' := by
    rw [← matchesNamed_erase, ← matchesNamed_erase (p := p'), he, hg]
  simp only [Replicator.read_bound hb, Replicator.read_bound hb', this, hm, hn]

end JinagaSpec
