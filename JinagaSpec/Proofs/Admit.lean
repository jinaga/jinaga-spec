import JinagaSpec.Admit
import JinagaSpec.Proofs.Walk
import JinagaSpec.Proofs.Established
import JinagaSpec.Proofs.Content

/-!
# Admitting a read lazily: the same answer, and what it checks

`Proof.walkFeeds_eq` and `all_take_checked`: checking a read's feeds in the
order the walk yields them, up to the first refused, decides what
`Policy.shares` and `Policy.distributes` decide. `Policy.shared_count`: a
read's shared feeds, no two of them `SameReadFeed`, are at most a sum over
the policy's established feeds, polynomial in the read's givens, of degree
at most an established feed's used givens. So are those checked before a
read is decided, each of them shared (`checked_shared`,
`Policy.checked_count`). These count distinct feeds. How many feeds a
permitted read checks, repeats included, is not bounded here: the walk can
yield one identity superpolynomially many times (jinaga-spec#151).
-/
namespace JinagaSpec

/-- **The walk yields a read's feeds** (`walkFeeds_eq`). -/
theorem Proof.walkFeeds_eq (p : Proof) : p.walkFeeds = p.feeds := by
  rw [Proof.walkFeeds, Proof.feeds, Specification.feeds, JinagaSpec.walkFeeds, JinagaSpec.walkFeeds_eq]

/-- **Checking up to the first refused feed decides** whether every feed
passes: `Policy.shares` and `Policy.distributes`, checked lazily, answer as
checked in full. -/
theorem all_take_checked {α : Type} (ok : α → Bool) : ∀ fs : List α, (fs.take (checkedUntil ok fs)).all ok = fs.all ok
  | [] => rfl
  | f :: fs => by
    rw [checkedUntil]
    cases h : ok f <;> simp [h, all_take_checked ok fs]

/-- **Lazy admission shares what the policy shares**: a read's feeds, checked
in the order the walk yields them up to the first no rule shares. -/
theorem Policy.shares_lazily (P : Policy) (p : Proof) :
    P.shares p = (!p.walkFeeds.isEmpty &&
      (p.walkFeeds.take (checkedUntil (fun f => P.rules.any (·.shares f.spec)) p.walkFeeds)).all
        fun f => P.rules.any (·.shares f.spec)) := by
  rw [all_take_checked, Proof.walkFeeds_eq, Policy.shares]

/-- **Lazy admission distributes what the policy distributes**, as
`Policy.shares_lazily`. -/
theorem Policy.distributes_lazily (P : Policy) (u : Option User) (p : Proof) (g : Graph) :
    P.distributes u p g = (!p.walkFeeds.isEmpty &&
      (p.walkFeeds.take (checkedUntil (fun f => P.rules.any (·.covers u f g)) p.walkFeeds)).all
        fun f => P.rules.any (·.covers u f g)) := by
  rw [all_take_checked, Proof.walkFeeds_eq, Policy.distributes]

/-- **Every feed checked before the last passes.** -/
theorem checked_shared {α : Type} (ok : α → Bool) : ∀ fs : List α, (fs.take (checkedUntil ok fs - 1)).all ok = true
  | [] => rfl
  | f :: fs => by
    rw [checkedUntil]
    cases hf : ok f
    · rfl
    · have ih := checked_shared ok fs
      simp only [↓reduceIte, Nat.add_sub_cancel]
      cases hc : checkedUntil ok fs with
      | zero => rfl
      | succ c => rw [hc] at ih; simp_all

/-! ## Counting a read's distinct shared feeds -/

/-- Every list of length `n` of elements of `vs`. -/
def tuples {α : Type} (vs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => vs.flatMap fun v => (tuples vs n).map (v :: ·)

theorem sum_map_const {α : Type} (c : Nat) : ∀ l : List α, (l.map fun _ => c).sum = l.length * c
  | [] => by simp
  | _ :: l => by simp [sum_map_const c l, Nat.succ_mul, Nat.add_comm]

theorem tuples_length {α : Type} (vs : List α) : ∀ n, (tuples vs n).length = vs.length ^ n
  | 0 => rfl
  | n + 1 => by
    rw [tuples, List.length_flatMap, Nat.pow_succ, Nat.mul_comm]
    simp [tuples_length vs n, sum_map_const]

theorem mem_tuples {α : Type} {vs : List α} : ∀ {l : List α}, (∀ x ∈ l, x ∈ vs) → l ∈ tuples vs l.length
  | [], _ => List.mem_singleton_self _
  | x :: l, h => List.mem_flatMap.2 ⟨x, h x (.head _), List.mem_map.2 ⟨l, mem_tuples fun y hy => h y (.tail _ hy), rfl⟩⟩

/-- **Counting by labels**: a list no two of whose elements are related is
no longer than a list of labels, when each element has a label in it and
two elements of one label are related. -/
theorem length_le_of_labels {α β : Type} [DecidableEq β] {r : α → α → Prop} {P : α → β → Prop}
    (hP : ∀ x y l, P x l → P y l → r x y) :
    ∀ {xs : List α} {L : List β}, xs.Pairwise (fun x y => ¬r x y) → (∀ x ∈ xs, ∃ l ∈ L, P x l) → xs.length ≤ L.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, L, hpw, hl => by
    obtain ⟨l, hlL, hxl⟩ := hl x (.head _)
    have := length_le_of_labels hP (List.pairwise_cons.1 hpw).2 (L := L.erase l) fun y hy => by
      obtain ⟨l', hl', hyl'⟩ := hl y (.tail _ hy)
      refine ⟨l', (List.mem_erase_of_ne fun h => ?_).2 hl', hyl'⟩
      exact (List.pairwise_cons.1 hpw).1 y hy (hP x y l hxl (h ▸ hyl'))
    rw [List.length_erase_of_mem hlL] at this
    have := List.length_pos_of_mem hlL
    simp only [List.length_cons]; omega

/-- The facts a read binds lie among its givens'. -/
theorem bindGivens_mem (s : Specification) (facts : List FactId) (n : Name) :
    s.bindGivens facts n ∈ none :: facts.map some := by
  cases h : s.bindGivens facts n with
  | none => exact .head _
  | some id => exact .tail _ (List.mem_map_of_mem (mem_of_lookup_zip h))

/-- **A sufficient condition for two feeds of a read to be one feed**,
finer than one identity (`Feed.key`): their used givens, taken in the order
declared, have the same types and are bound by the read (`env`) to the same
facts, and the feeds have one canonical key inside them; for canonical
feeds, one form under the pairing of the givens in that order
(`canonKey_iff`). One identity allows any pairing of the givens that keeps
their types and start facts; this fixes the declared order. For canonical
feeds it implies one identity, by `canonKey_iff` and `Feed.key_eq_iff` (an
argument, not a theorem here). So a list of feeds of distinct identities is
pairwise not `SameReadFeed`, and `Policy.shared_count` bounds it. -/
def SameReadFeed (env : Env) (f f' : Specification) : Prop :=
  f.usedGiven.map (·.type) = f'.usedGiven.map (·.type) ∧
    f.usedGiven.map (env ·.name) = f'.usedGiven.map (env ·.name) ∧
    (f.form.canon (f.usedGiven.map (·.name))).2 = (f'.form.canon (f'.usedGiven.map (·.name))).2

/-- **A read's distinct shared feeds are polynomial in its givens, of a
degree the policy bounds** (jinaga-spec#144): of feeds of a read `p` that
some rule of `P` shares, no two of them `SameReadFeed`, there are at most
`Σ (k · (m + 1))^k` over the policy's established feeds, `k` an established
feed's used givens and `m` the read's givens. Each such feed corresponds to
an established feed `e`, and is determined by `e`, the order of `e`'s givens
it pairs with its own, and the facts the read binds to them. The bound does
not depend on how many conditions the read has. It counts distinct feeds,
not the feeds the walk yields: those can repeat one identity
superpolynomially many times, so it does not bound what admitting a
permitted read checks (jinaga-spec#151). -/
theorem Policy.shared_count (P : Policy) (p : Proof) {fs : List Specification}
    (hs : ∀ f ∈ fs, P.rules.any (·.shares f) = true)
    (hd : fs.Pairwise fun f f' => ¬SameReadFeed (p.spec.bindGivens p.givens) f f') :
    fs.length ≤ (P.rules.map fun R => (R.established.map fun e =>
      (e.usedGiven.length * (p.givens.length + 1)) ^ e.usedGiven.length).sum).sum := by
  let env := p.spec.bindGivens p.givens
  let facts (f : Specification) := f.usedGiven.map (env ·.name)
  let key (f : Specification) (o : List Label) := (f.form.canon (o.map (·.name))).2
  let Vs : List (Option FactId) := none :: p.givens.map some
  let pairs (e : Specification) : List (Label × Option FactId) := e.usedGiven.flatMap fun y => Vs.map (y, ·)
  let L := P.rules.flatMap fun R => R.established.flatMap fun e =>
    (tuples (pairs e) e.usedGiven.length).map fun Z => (key e (Z.map (·.1)), Z)
  have hL : L.length = (P.rules.map fun R => (R.established.map fun e =>
      (e.usedGiven.length * (p.givens.length + 1)) ^ e.usedGiven.length).sum).sum := by
    simp only [L, List.length_flatMap, List.length_map, tuples_length, pairs, Vs, List.length_cons, sum_map_const]
  rw [← hL]
  refine length_le_of_labels (r := SameReadFeed env)
    (P := fun f (l : List Nat × List (Label × Option FactId)) =>
      ∃ o : List Label, o.map (·.type) = f.usedGiven.map (·.type) ∧ l = (key f f.usedGiven, o.zip (facts f)))
    ?_ hd fun f hf => ?_
  · rintro x y ⟨κ, Z⟩ ⟨o, ho, hx⟩ ⟨o', ho', hy⟩
    obtain ⟨hκ, hZ⟩ := Prod.mk.inj (hx.symm.trans hy)
    have hlo : o.length = (facts x).length := by simpa [facts] using congrArg List.length ho
    have hlo' : o'.length = (facts y).length := by simpa [facts] using congrArg List.length ho'
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((List.unzip_zip hlo).symm.trans (hZ ▸ List.unzip_zip hlo'))
    exact ⟨ho.symm.trans (h1 ▸ ho'), h2, hκ⟩
  · obtain ⟨R, hR, hRs⟩ := List.any_eq_true.1 (hs f hf)
    obtain ⟨e, he, hγ⟩ := List.any_eq_true.1 hRs
    obtain ⟨γ, hγ⟩ := List.exists_mem_of_ne_nil _ (by simpa [requestCorrespondences_eq, List.isEmpty_iff] using hγ)
    rw [Specification.correspondences] at hγ
    split at hγ
    · obtain ⟨hb, hk⟩ := List.mem_filter.1 hγ
      obtain ⟨o, hp, hty, rfl⟩ := bijections_zip hb
      have hl : (f.usedGiven.map (·.name)).length = (o.map (·.name)).length := by
        simpa using congrArg List.length hty.symm
      rw [List.map_fst_zip (Nat.le_of_eq hl), List.map_snd_zip (Nat.le_of_eq hl.symm)] at hk
      refine ⟨(key f f.usedGiven, o.zip (facts f)), List.mem_flatMap.2 ⟨R, hR, List.mem_flatMap.2
        ⟨e, (List.mem_filter.1 he).1, List.mem_map.2 ⟨o.zip (facts f), ?_, ?_⟩⟩⟩, o, hty, rfl⟩
      · have hlen : (o.zip (facts f)).length = e.usedGiven.length := by
          simp only [List.length_map] at hl; simp [facts, ← hp.length_eq, hl]
        rw [← hlen]
        refine mem_tuples fun ⟨y, v⟩ hyv => ?_
        obtain ⟨hy, hv⟩ := List.of_mem_zip hyv
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
        exact List.mem_flatMap.2 ⟨y, hp.mem_iff.1 hy, List.mem_map.2 ⟨_, bindGivens_mem _ _ _, rfl⟩⟩
      · have hlen : o.length = (facts f).length := by simpa [facts] using hl.symm
        rw [List.map_fst_zip (Nat.le_of_eq hlen)]
        exact congrArg (·, _) (beq_iff_eq.1 hk).symm
    · simp at hγ

/-- **The distinct feeds lazy admission checks are within
`Policy.shared_count`**: the feeds of a read checked before it is decided
are each shared, so no more of them are distinct (no two `SameReadFeed`)
than `Policy.shared_count` allows. Their number with repeats is not bounded
here (jinaga-spec#151). -/
theorem Policy.checked_count (P : Policy) (p : Proof) {fs : List Specification}
    (hfs : ∀ f ∈ fs, ∃ q ∈ p.walkFeeds.take (checkedUntil (fun q => P.rules.any (·.shares q.spec)) p.walkFeeds - 1),
      q.spec = f)
    (hd : fs.Pairwise fun f f' => ¬SameReadFeed (p.spec.bindGivens p.givens) f f') :
    fs.length ≤ (P.rules.map fun R => (R.established.map fun e =>
      (e.usedGiven.length * (p.givens.length + 1)) ^ e.usedGiven.length).sum).sum :=
  P.shared_count p (fun f hf => by
    obtain ⟨q, hq, rfl⟩ := hfs f hf
    exact List.all_eq_true.1 (checked_shared _ _) q hq) hd

end JinagaSpec
