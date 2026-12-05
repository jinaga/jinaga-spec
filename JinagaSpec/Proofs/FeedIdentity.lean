import JinagaSpec.FeedIdentity
import JinagaSpec.Proofs.NormalForm

/-!
# One key, one feed (jinaga-spec#115)

`Feed.key_eq_iff`: two feeds have one key exactly when both are writings of
one feed (`Feed.Rewrites`). Its parts:

* **A writing has the feed's key** (`Feed.key_rewrites`). A renaming `ρ`
  carries each ordering of the givens to an ordering of the renamed feed's,
  with the same start facts, and every ordering of those comes so
  (`exists_perm_map`). Named by corresponding orderings, the two feeds are
  one specification written again (`Feed.keyIn_rewrites`): the renaming that
  takes the first's names to the second's (`χ`) is legal, since naming by an
  ordering names no two labels alike (`givenNaming_inj`) and keeps each
  given's place (`indexIn_map`). So their normal forms are equal
  (`Specification.normalize_rewrites`), the two lists of keys have the same
  members, and the same least (`leastKey_congr`).
* **One key, one feed.** The key is the key of some ordering
  (`leastKey_mem`), and the key is prefix free (`specKey_prefixFree`), so two
  equal keys give equal normal forms and equal start facts. The normal form,
  its givens paired with the start facts, is a writing of the feed
  (`Feed.rewrites_under`, from `Specification.rewrites_normalize`).
-/
namespace JinagaSpec

/-! ## Orderings and the least key -/

theorem mem_orderings {α : Type} [DecidableEq α] : ∀ {l p : List α}, p ∈ orderings l ↔ p.Perm l
  | [], p => by simp [orderings]
  | x :: xs, p => by
    rw [orderings]
    simp only [List.mem_flatMap, List.mem_attach, true_and, List.mem_map, Subtype.exists]
    constructor
    · rintro ⟨y, hy, q, hq, rfl⟩
      exact ((mem_orderings.1 hq).cons y).trans (List.perm_cons_erase hy).symm
    · intro h
      match p, h with
      | [], h => exact absurd h.length_eq (by simp)
      | y :: q, h =>
        have hy : y ∈ x :: xs := h.subset (.head _)
        exact ⟨y, hy, q, mem_orderings.2 (h.trans (List.perm_cons_erase hy)).cons_inv, rfl⟩
termination_by l => l.length
decreasing_by all_goals (rw [List.length_erase_of_mem ‹_›]; simp)

/-- A reordering of a list's image is the image of a reordering. -/
theorem exists_perm_map {α β : Type} [DecidableEq α] {φ : α → β} :
    ∀ {q : List β} {l : List α}, q.Perm (l.map φ) → ∃ p : List α, p.Perm l ∧ p.map φ = q
  | [], l, h => ⟨[], by simpa using h.symm, rfl⟩
  | y :: q, l, h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (h.subset (.head _))
    have h' : q.Perm ((l.erase x).map φ) := (h.trans (by simpa using (List.perm_cons_erase hx).map φ)).cons_inv
    obtain ⟨p, hp, rfl⟩ := exists_perm_map h'
    exact ⟨x :: p, (hp.cons x).trans (List.perm_cons_erase hx).symm, rfl⟩

theorem sortedBy_map {α β : Type} (key : β → List Nat) (φ : α → β) :
    ∀ l : List α, sortedBy key (l.map φ) = sortedBy (fun a => key (φ a)) l
  | [] | [_] => rfl
  | _ :: b :: r => by simp only [List.map_cons, sortedBy, ← sortedBy_map key φ (b :: r)]

theorem sortedBy_of_pairwise {α : Type} {key : α → List Nat} :
    ∀ {l : List α}, l.Pairwise (fun a b => decide (key a ≤ key b) = true) → sortedBy key l = true
  | [], _ | [_], _ => rfl
  | _ :: b :: r, h => by
    simp only [sortedBy, Bool.and_eq_true]
    exact ⟨List.rel_of_pairwise_cons h (.head _), sortedBy_of_pairwise h.of_cons⟩

/-- Some ordering lists the givens by type: sorting them by type. -/
theorem Feed.candidates_ne_nil (f : Feed) : f.candidates ≠ [] := by
  let le (a b : Label × FactRef) : Bool := decide (nameKey a.1.type ≤ nameKey b.1.type)
  have hs := List.pairwise_mergeSort (le := le)
    (fun _ _ _ h1 h2 => decide_eq_true (List.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by rcases List.le_total (nameKey a.1.type) (nameKey b.1.type) with h | h <;> simp [le, h]) f.given
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨mem_orderings.2 (List.mergeSort_perm _ _), sortedBy_of_pairwise hs⟩)

theorem leastKey_mem : ∀ {L : List (List Nat)}, L ≠ [] → leastKey L ∈ L
  | k :: ks, _ => (minByKey_spec id k ks).1

/-- Two lists of keys with the same members have the same least. -/
theorem leastKey_congr {L L' : List (List Nat)} (h : ∀ k, k ∈ L ↔ k ∈ L') : leastKey L = leastKey L' :=
  match L, L', h with
  | [], [], _ => rfl
  | [], k :: _, h | k :: _, [], h => by simpa using h k
  | k :: ks, k' :: ks', h => by
    obtain ⟨m, hm⟩ := minByKey_spec id k ks
    obtain ⟨m', hm'⟩ := minByKey_spec id k' ks'
    exact List.le_antisymm (hm _ ((h _).2 m')) (hm' _ ((h _).1 m))

/-! ## Naming by an ordering -/

theorem givenName_ne (i : Nat) (x : Name) : givenName i ≠ "u" ++ x := fun h => by
  simpa [givenName] using congrArg (fun s : String => s.toList.head?) h

/-- Naming by an ordering names no two labels alike. -/
theorem givenNaming_inj {o : List Name} {a b : Name} (h : givenNaming o a = givenNaming o b) : a = b := by
  unfold givenNaming at h
  cases ha : indexIn a o <;> cases hb : indexIn b o <;> simp only [ha, hb] at h
  · exact (String.append_right_inj _).1 h
  · exact absurd h.symm (givenName_ne _ _)
  · exact absurd h (givenName_ne _ _)
  · have := getElem?_indexIn ha
    rw [Nat.repr_injective ((String.append_right_inj _).1 h), getElem?_indexIn hb] at this
    exact (Option.some.inj this).symm

theorem refKey_prefixFree : PrefixFree refKey :=
  append_prefixFree nameKey_prefixFree nameKey_prefixFree fun a b h1 h2 => by cases a; cases b; cases h1; cases h2; rfl

/-- The labels of the feed named by `ρ`. -/
theorem Feed.labelsIn_rename (ρ : Name → Name) (f : Feed) : (f.rename ρ).spec.labelsIn = f.spec.labelsIn.map ρ :=
  Specification.labelsIn_relabel ρ f.spec

/-! ## A writing has the feed's key -/

/-- Each ordering of `f`'s givens, renamed, gives the key of the renamed and
reordered feed `g`. -/
theorem Feed.keyIn_rewrites {f g : Feed} {ρ : Name → Name}
    (hinj : ∀ x ∈ f.domain, ∀ y ∈ f.domain, ρ x = ρ y → x = y) (hr : (f.rename ρ).Reorders g)
    {p : List (Label × FactRef)} (hp : p.Perm f.given) :
    f.keyIn p = g.keyIn (p.map fun e => ({ e.1 with name := ρ e.1.name }, e.2)) := by
  let D := f.domain
  let o := p.map (·.1.name)
  have ho : ∀ y ∈ o, y ∈ D := fun y hy => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact List.mem_append_right _ (List.mem_map_of_mem (hp.subset he))
  have hidx : ∀ x ∈ D, indexIn (ρ x) (o.map ρ) = indexIn x o := fun x hx => indexIn_map hinj hx ho
  -- Naming by `o` and then `χ` is renaming by `ρ` and then naming by `ρ`'s image of `o`.
  let χ (n : Name) : Name := if h : ∃ x ∈ D, givenNaming o x = n then givenNaming (o.map ρ) (ρ h.choose) else n
  have hχ : ∀ x ∈ D, χ (givenNaming o x) = givenNaming (o.map ρ) (ρ x) := fun x hx => by
    have h : ∃ y ∈ D, givenNaming o y = givenNaming o x := ⟨x, hx, rfl⟩
    simp only [χ, h, ↓reduceDIte, givenNaming_inj h.choose_spec.2]
  have hgiven : ∀ y ∈ o, givenNaming (o.map ρ) (ρ y) = givenNaming o y := fun y hy => by
    obtain ⟨i, hi⟩ := mem_iff_indexIn.1 hy
    simp only [givenNaming, hidx y (ho y hy), hi]
  have ho' : p.map (fun e => ρ e.1.name) = o.map ρ := by simp only [o, List.map_map, Function.comp_def]
  let s := (f.under p).spec
  have hlabels : ∀ n ∈ s.labelsIn ++ s.given.map (·.name), ∃ x ∈ D, givenNaming o x = n := fun n hn => by
    rcases List.mem_append.1 hn with hn | hn
    · rw [show s.labelsIn = _ from Feed.labelsIn_rename _ _] at hn
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
      exact ⟨x, List.mem_append_left _ hx, rfl⟩
    · simp only [s, Feed.under, Feed.rename, Feed.spec, List.map_map, List.mem_map, Function.comp_def] at hn
      obtain ⟨e, he, rfl⟩ := hn
      exact ⟨_, ho _ (List.mem_map_of_mem he), rfl⟩
  have hw : s.Rewrites (g.under (p.map fun e => ({ e.1 with name := ρ e.1.name }, e.2))).spec := by
    refine ⟨χ, ⟨fun l hl => ?_, fun a ha b hb h => ?_⟩, ⟨?_, ?_, ⟨⟩⟩⟩
    · simp only [s, Feed.under, Feed.rename, Feed.spec, List.map_map, List.mem_map, Function.comp_def] at hl
      obtain ⟨e, he, rfl⟩ := hl
      have hy := List.mem_map_of_mem (f := (·.1.name)) he
      exact (hχ _ (ho _ hy)).trans (hgiven _ hy)
    · obtain ⟨x, hx, rfl⟩ := hlabels a ha
      obtain ⟨y, hy, rfl⟩ := hlabels b hb
      rw [hχ x hx, hχ y hy] at h
      rw [hinj x hx y hy (givenNaming_inj h)]
    · simp only [s, Feed.under, Feed.rename, Feed.spec, Specification.relabel, List.map_map, Function.comp_def, ho']
      exact List.map_congr_left fun e he => by
        rw [hgiven _ (List.mem_map_of_mem (f := (·.1.name)) he)]
    · obtain ⟨l, hl, hlp⟩ := hr.2
      have hm : relabelMatches χ (relabelMatches (givenNaming o) f.matchList) =
          relabelMatches (givenNaming (o.map ρ)) (relabelMatches ρ f.matchList) := by
        rw [relabelMatches_relabel f.matchList fun x hx => hχ x (List.mem_append_left _ (List.mem_append_left _ hx)),
          relabelMatches_relabel _ fun _ _ => rfl]
      simp only [s, Feed.under, Feed.rename, Feed.spec, Specification.relabel, List.map_map, Function.comp_def, ho']
      rw [hm]
      exact ⟨_, relabelMatches_reorders _ _ _ hl, relabelMatches_perm _ hlp⟩
  rw [Feed.keyIn, Feed.keyIn, Specification.normalize_rewrites hw]
  simp only [List.map_map, Function.comp_def]

/-- **A feed written again has the feed's key**: its labels, givens included,
renamed by a function that names no two alike, and its givens, the matches
of every level and the conditions of every match in any order. -/
theorem Feed.key_rewrites {f g : Feed} (h : f.Rewrites g) : f.key = g.key := by
  obtain ⟨ρ, hinj, hr⟩ := h
  refine leastKey_congr fun k => ?_
  simp only [List.mem_map, Feed.candidates, List.mem_filter, mem_orderings]
  constructor
  · rintro ⟨p, ⟨hp, hs⟩, rfl⟩
    exact ⟨_, ⟨(hp.map _).trans hr.1, by rw [sortedBy_map]; exact hs⟩, (Feed.keyIn_rewrites hinj hr hp).symm⟩
  · rintro ⟨q, ⟨hq, hs⟩, rfl⟩
    obtain ⟨p, hp, rfl⟩ := exists_perm_map (hq.trans hr.1.symm)
    exact ⟨p, ⟨hp, by rwa [sortedBy_map] at hs⟩, (Feed.keyIn_rewrites hinj hr hp)⟩

/-! ## One key, one feed -/

/-- The normal form of the feed named by an ordering of its givens, each given
paired with its start fact, is a writing of the feed. -/
theorem Feed.rewrites_under {f : Feed} {p : List (Label × FactRef)} (hp : p.Perm f.given) :
    f.Rewrites ⟨(f.under p).spec.normalize.given.zip (p.map Prod.snd), (f.under p).spec.normalize.matchList⟩ := by
  let o := p.map (·.1.name)
  let s := (f.under p).spec
  obtain ⟨ψ, hψ, hr⟩ : s.Rewrites s.normalize := s.rewrites_normalize
  let name (e : Label × FactRef) : Label := { e.1 with name := givenNaming o e.1.name }
  have hgiven : s.given = p.map name := by simp [s, o, name, Feed.under, Feed.rename, Feed.spec]
  have hlabels : s.labelsIn = f.spec.labelsIn.map (givenNaming o) := Feed.labelsIn_rename _ _
  have hfix : ∀ e ∈ f.given, ψ (givenNaming o e.1.name) = givenNaming o e.1.name := fun e he =>
    hψ.1 _ (hgiven ▸ List.mem_map_of_mem (hp.symm.subset he))
  have hdom : ∀ x ∈ f.domain, givenNaming o x ∈ s.labelsIn ++ s.given.map (·.name) := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (hlabels ▸ List.mem_map_of_mem hx)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact List.mem_append_right _ (hgiven ▸ List.mem_map.2 ⟨name e, List.mem_map_of_mem (hp.symm.subset he), rfl⟩)
  refine ⟨fun x => ψ (givenNaming o x), fun x hx y hy h => givenNaming_inj (hψ.2 _ (hdom x hx) _ (hdom y hy) h), ?_, ?_⟩
  · change (f.given.map _).Perm (s.normalize.given.zip (p.map Prod.snd))
    have hzip : ∀ l : List (Label × FactRef), (l.map name).zip (l.map Prod.snd) = l.map fun e => (name e, e.2) := by
      intro l; induction l <;> simp_all
    rw [Specification.normalize_given, hgiven, hzip,
      List.map_congr_left (g := fun e => (name e, e.2)) fun e he => by simp only [name, hfix e he]]
    exact hp.symm.map _
  · obtain ⟨l, hl, hlp⟩ := hr.2.1
    refine ⟨l, ?_, hlp⟩
    rw [Feed.rename, ← relabelMatches_relabel (f := givenNaming o) _ fun _ _ => rfl]
    exact hl

/-- **One key, one feed**: two feeds have one key exactly when both are
writings of one feed (`Feed.Rewrites`): their labels renamed, givens
included, their givens, matches and conditions reordered, and each given's
start fact kept. -/
theorem Feed.key_eq_iff {f g : Feed} : f.key = g.key ↔ ∃ n, f.Rewrites n ∧ g.Rewrites n := by
  refine ⟨fun h => ?_, fun ⟨n, hf, hg⟩ => (Feed.key_rewrites hf).trans (Feed.key_rewrites hg).symm⟩
  obtain ⟨p, hp, hpk⟩ := List.mem_map.1 (leastKey_mem fun h => f.candidates_ne_nil (List.map_eq_nil_iff.1 h))
  obtain ⟨q, hq, hqk⟩ := List.mem_map.1 (leastKey_mem fun h => g.candidates_ne_nil (List.map_eq_nil_iff.1 h))
  obtain ⟨hn, hs⟩ := specKey_prefixFree _ _ _ _ (hpk.trans (h.trans hqk.symm))
  obtain ⟨hs, -⟩ := listKey_prefixFree refKey_prefixFree _ _ [] [] (by simpa using hs)
  refine ⟨_, Feed.rewrites_under (mem_orderings.1 (List.mem_filter.1 hp).1), ?_⟩
  rw [hn, hs]
  exact Feed.rewrites_under (mem_orderings.1 (List.mem_filter.1 hq).1)

/-! ## The text -/

theorem comma_not_mem_toDigits (n : Nat) : ',' ∉ Nat.toDigits 10 n := fun h => by
  simpa using Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

/-- Two lists with no comma, each followed by nothing or by a comma and more,
agree only if both parts do. -/
theorem append_comma : ∀ {a b r r' : List Char}, ',' ∉ a → ',' ∉ b →
    (∀ c ∈ r.head?, c = ',') → (∀ c ∈ r'.head?, c = ',') → a ++ r = b ++ r' → a = b ∧ r = r'
  | [], [], _, _, _, _, _, _, h => ⟨rfl, h⟩
  | [], c :: _, _, _, _, hb, hr, _, h => by
    simp only [List.nil_append, List.cons_append] at h
    subst h
    obtain rfl := hr c rfl
    exact absurd List.mem_cons_self hb
  | c :: _, [], _, _, ha, _, _, hr', h => by
    simp only [List.nil_append, List.cons_append] at h
    subst h
    obtain rfl := hr' c rfl
    exact absurd List.mem_cons_self ha
  | c :: a, c' :: b, _, _, ha, hb, hr, hr', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := append_comma (fun h => ha (.tail _ h)) (fun h => hb (.tail _ h)) hr hr' h
    exact ⟨rfl, rfl⟩

theorem intercalate_digits_inj : ∀ {a b : List Nat},
    [','].intercalate (a.map (Nat.toDigits 10)) = [','].intercalate (b.map (Nat.toDigits 10)) → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by
    cases ‹List Nat› <;> simp [List.intercalate_cons_of_ne_nil, Nat.toDigits_ne_nil] at h
  | x :: xs, y :: ys, h => by
    -- The digits of the first number, then nothing or a comma and the rest.
    have split : ∀ (z : Nat) (zs : List Nat), [','].intercalate ((z :: zs).map (Nat.toDigits 10)) =
        Nat.toDigits 10 z ++ (if zs = [] then [] else ',' :: [','].intercalate (zs.map (Nat.toDigits 10))) := by
      intro z zs; cases zs <;> simp
    have hhead : ∀ zs : List Nat,
        ∀ c ∈ (if zs = [] then [] else ',' :: [','].intercalate (zs.map (Nat.toDigits 10))).head?, c = ',' := by
      intro zs c hc
      split at hc <;> simp at hc
      exact hc.symm
    rw [split, split] at h
    obtain ⟨hd, ht⟩ := append_comma (comma_not_mem_toDigits _) (comma_not_mem_toDigits _) (hhead _) (hhead _) h
    have hxy : x = y := Nat.repr_injective (String.ext (by simpa [Nat.toList_repr] using hd))
    subst hxy
    have : xs = ys :=
      match xs, ys, ht with
      | [], [], _ => rfl
      | [], _ :: _, ht | _ :: _, [], ht => by simp at ht
      | _ :: _, _ :: _, ht => intercalate_digits_inj (by simpa using ht)
    rw [this]

/-- **The text determines the key.** -/
theorem keyText_inj {a b : List Nat} (h : keyText a = keyText b) : a = b := by
  have h := congrArg String.toList h
  simp only [keyText, String.toList_append, String.toList_intercalate, List.map_map, Function.comp_def,
    Nat.toString_eq_ofList_toDigits, String.toList_ofList] at h
  exact intercalate_digits_inj (by simpa using h)

/-- **One text, one feed**: the bytes the identity hashes are the same for two
feeds exactly when both are writings of one feed. -/
theorem Feed.text_eq_iff {f g : Feed} : f.text = g.text ↔ ∃ n, f.Rewrites n ∧ g.Rewrites n :=
  ⟨fun h => Feed.key_eq_iff.1 (keyText_inj h), fun h => congrArg keyText (Feed.key_eq_iff.2 h)⟩

end JinagaSpec
