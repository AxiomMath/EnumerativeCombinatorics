/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.RowInsertion
public import EnumerativeCombinatorics.YoungTableau.InversionPoset

/-!
# Standardization commutes with RSK (Lemma 7.11.6)

Let `b` be a word and `s = stdWord b` its standardization. The letter `s_p` is `s_q`-smaller
exactly when `(b_p, p)` is lexicographically smaller than `(b_q, q)`, so `s` is injective and the
relabelling `f : s_p ↦ b_p` is weakly increasing on the letters of `s`.

Row insertion of a letter `x` into a tableau `T` commutes with an entrywise map `f` as soon as
every comparison made agrees, i.e. `x < a ↔ f x < f a` for the entries `a` met. For the
standardized tableaux built by RSK this holds because of the following invariant: every row is
weakly increasing, and whenever `u` lies in a higher row than `a` and `f a = f u`, then `a ≤ u`
(equal letters of `b` form a horizontal strip, standardized from left to right). Since the new
letter `s_t` is the largest standardized letter of its class inserted so far, the invariant
survives each insertion. The recording tableaux add the same cells, so `Q` is `Q̃` relabelled by
`k ↦ i_k`.

## Main results

* `rskList_eq_relabel`: the list-level statement of
  Lemma 7.11.6, for every list of pairs.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Lemma 7.11.6, pp. 321-322.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

/-! ### The standardization of a word -/

section stdWord

variable (b : List ℕ)

/-- The letters `< v` together with the letters `= v` are the letters `≤ v`. -/
theorem countP_lt_add_count (v : ℕ) : b.countP (· < v) + b.count v = b.countP (· ≤ v) := by
  induction b with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.count_cons]
    split_ifs <;> simp_all <;> omega

/-- Standardization preserves length. -/
theorem length_stdWord : (stdWord b).length = b.length := by
  simp [stdWord]

/-- The `p`-th standardized letter: the letters smaller than `b_p`, plus the earlier copies of
`b_p`. -/
theorem getElem_stdWord (p : ℕ) (hp : p < (stdWord b).length) :
    (stdWord b)[p] = b.countP (· < b[p]'(by simpa [length_stdWord] using hp)) +
      (b.take p).count (b[p]'(by simpa [length_stdWord] using hp)) := by
  simp [stdWord]

/-- The occurrences of `b_p` before position `p` are fewer than all its occurrences. -/
theorem count_take_lt_count (p : ℕ) (hp : p < b.length) :
    (b.take p).count b[p] < b.count b[p] := by
  have h := congrArg (List.count b[p]) (List.take_append_drop p b)
  rw [List.count_append] at h
  have : 0 < (b.drop p).count b[p] := List.count_pos_iff.mpr (by
    rw [List.mem_iff_getElem]
    exact ⟨0, by simp; omega, by simp⟩)
  omega

/-- A strictly smaller letter of `b` gets a strictly smaller standardized letter. -/
theorem stdWord_lt_of_lt {p q : ℕ} (hp : p < b.length) (hq : q < b.length) (h : b[p] < b[q]) :
    (stdWord b)[p]'(by simpa [length_stdWord]) < (stdWord b)[q]'(by simpa [length_stdWord]) := by
  rw [getElem_stdWord, getElem_stdWord]
  have h1 := count_take_lt_count b p hp
  have h2 := countP_lt_add_count b b[p]
  have h3 : b.countP (· ≤ b[p]) ≤ b.countP (· < b[q]) :=
    List.countP_mono_left fun x _ hx => by simp at hx ⊢; omega
  omega

/-- Equal letters of `b` are standardized from left to right. -/
theorem stdWord_lt_of_eq {p q : ℕ} (hp : p < b.length) (hq : q < b.length) (h : b[p] = b[q])
    (hpq : p < q) :
    (stdWord b)[p]'(by simpa [length_stdWord]) < (stdWord b)[q]'(by simpa [length_stdWord]) := by
  rw [getElem_stdWord, getElem_stdWord, ← h]
  have h1 : (b.take (p + 1)).count b[p] = (b.take p).count b[p] + 1 := by
    rw [List.take_add_one, List.count_append, List.getElem?_eq_getElem hp]
    simp
  have h2 := (List.take_sublist_take_left (l := b) (show p + 1 ≤ q by omega)).count_le b[p]
  omega

/-- The standardized letters are distinct. -/
theorem nodup_stdWord : (stdWord b).Nodup := by
  rw [List.nodup_iff_injective_get]
  rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
  simp only [List.get_eq_getElem] at hpq
  rw [length_stdWord] at hp hq
  ext
  by_contra hne
  rcases lt_trichotomy b[p] b[q] with h | h | h
  · exact (stdWord_lt_of_lt b hp hq h).ne hpq
  · rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact (stdWord_lt_of_eq b hp hq h h').ne hpq
    · exact (stdWord_lt_of_eq b hq hp h.symm h').ne' hpq
  · exact (stdWord_lt_of_lt b hq hp h).ne' hpq

/-- The relabelling `s_p ↦ b_p` read off the standardization `s = stdWord b`. -/
def unstd (v : ℕ) : ℕ := b.getD ((stdWord b).idxOf v) 0

/-- The relabelling sends the `p`-th letter of the standardization to the `p`-th letter of `b`. -/
theorem unstd_getElem (p : ℕ) (hp : p < (stdWord b).length) :
    unstd b (stdWord b)[p] = b[p]'(by simpa [length_stdWord] using hp) := by
  rw [unstd, (nodup_stdWord b).idxOf_getElem, List.getD_eq_getElem]

/-- The relabelling is weakly increasing on the letters of the standardization. -/
theorem unstd_mono {x y : ℕ} (hx : x ∈ stdWord b) (hy : y ∈ stdWord b) (hxy : x ≤ y) :
    unstd b x ≤ unstd b y := by
  obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hy
  rw [unstd_getElem, unstd_getElem]
  by_contra! h
  exact absurd hxy (not_le.mpr (stdWord_lt_of_lt b (by simpa [length_stdWord] using hq)
    (by simpa [length_stdWord] using hp) h))

/-- A letter among the first `t` standardized letters with the same label as the `t`-th one is
at most the `t`-th one. -/
theorem le_getElem_stdWord_of_unstd_eq {t a : ℕ} (ht : t < (stdWord b).length)
    (ha : a ∈ (stdWord b).take t) (hfa : unstd b a = unstd b (stdWord b)[t]) :
    a ≤ (stdWord b)[t] := by
  obtain ⟨p, hp, rfl⟩ := List.mem_take_iff_getElem.mp ha
  have hpt : p < t := lt_of_lt_of_le hp (min_le_left _ _)
  have hbt : t < b.length := by simpa [length_stdWord] using ht
  have hbb := (unstd_getElem b p (by omega)).symm.trans (hfa.trans (unstd_getElem b t ht))
  exact (stdWord_lt_of_eq b (by omega) hbt hbb hpt).le

end stdWord

/-! ### Row bumping -/

section rowBump

/-- The bumped entry comes from the row. -/
theorem mem_of_rowBumpBy_snd {lt : ℕ → ℕ → Bool} {R : List ℕ} {x y : ℕ}
    (h : (rowBumpBy lt R x).2 = some y) : y ∈ R := by
  induction R with
  | nil => simp [rowBumpBy] at h
  | cons a r ih =>
    by_cases hxa : lt x a
    · simp_all [rowBumpBy]
    · simp only [rowBumpBy, hxa, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem a (ih h)

/-- The new row consists of the inserted letter and entries of the old row. -/
theorem mem_of_mem_rowBumpBy_fst {lt : ℕ → ℕ → Bool} {R : List ℕ} {x u : ℕ}
    (h : u ∈ (rowBumpBy lt R x).1) : u = x ∨ u ∈ R := by
  induction R with
  | nil => simpa [rowBumpBy] using h
  | cons a r ih =>
    by_cases hxa : lt x a
    · simp only [rowBumpBy, hxa, ↓reduceIte, List.mem_cons] at h
      rcases h with h | h <;> simp [h]
    · simp only [rowBumpBy, hxa, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      rcases h with h | h
      · simp [h]
      · rcases ih h with h | h <;> simp [h]

/-- Bumping into a weakly increasing row gives a weakly increasing row. -/
theorem pairwise_rowBumpBy_fst {R : List ℕ} (x : ℕ) (hR : R.Pairwise (· ≤ ·)) :
    (rowBumpBy rskLt R x).1.Pairwise (· ≤ ·) := by
  induction R with
  | nil => simp [rowBumpBy]
  | cons a r ih =>
    rw [List.pairwise_cons] at hR
    by_cases hxa : x < a
    · simp only [rowBumpBy, rskLt, hxa, decide_true, ↓reduceIte, List.pairwise_cons]
      exact ⟨fun c hc => hxa.le.trans (hR.1 c hc), hR.2⟩
    · simp only [rowBumpBy, rskLt, hxa, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.pairwise_cons]
      refine ⟨fun c hc => ?_, ih hR.2⟩
      rcases mem_of_mem_rowBumpBy_fst hc with rfl | hc
      · omega
      · exact hR.1 c hc

/-- When `x` bumps `y` out of a weakly increasing row, `x < y`, and every other entry of the new
row is `≤ x` or `≥ y`. -/
theorem rowBumpBy_some_spec {R : List ℕ} {x y : ℕ} (hR : R.Pairwise (· ≤ ·))
    (h : (rowBumpBy rskLt R x).2 = some y) :
    x < y ∧ ∀ u ∈ (rowBumpBy rskLt R x).1, u ≤ x ∨ y ≤ u := by
  induction R with
  | nil => simp [rowBumpBy] at h
  | cons a r ih =>
    rw [List.pairwise_cons] at hR
    by_cases hxa : x < a
    · simp only [rowBumpBy, rskLt, hxa, decide_true, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      refine ⟨hxa, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Or.inl le_rfl
      · exact Or.inr (hR.1 u hu)
    · simp only [rowBumpBy, rskLt, hxa, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hxy, hu⟩ := ih hR.2 h
      refine ⟨hxy, fun u hu' => ?_⟩
      rcases List.mem_cons.mp hu' with rfl | hu'
      · exact Or.inl (not_lt.mp hxa)
      · exact hu u hu'

/-- Bumping commutes with an entrywise map `f` when every comparison agrees. -/
theorem rowBumpBy_map (f : ℕ → ℕ) {R : List ℕ} {x : ℕ} (h : ∀ a ∈ R, (x < a ↔ f x < f a)) :
    rowBumpBy rskLt (R.map f) (f x) =
      ((rowBumpBy rskLt R x).1.map f, (rowBumpBy rskLt R x).2.map f) := by
  induction R with
  | nil => simp [rowBumpBy]
  | cons a r ih =>
    have ha := h a (by simp)
    have ih' := ih fun a' ha' => h a' (by simp [ha'])
    by_cases hxa : x < a
    · simp [rowBumpBy, rskLt, hxa, ha.mp hxa]
    · simp [rowBumpBy, rskLt, hxa, mt ha.mpr hxa, ih']

/-- The column of the bump is unchanged by an entrywise map `f` when every comparison agrees. -/
theorem length_takeWhile_map (f : ℕ → ℕ) {R : List ℕ} {x : ℕ}
    (h : ∀ a ∈ R, (x < a ↔ f x < f a)) :
    ((R.map f).takeWhile fun a => !rskLt (f x) a).length =
      (R.takeWhile fun a => !rskLt x a).length := by
  induction R with
  | nil => simp
  | cons a r ih =>
    have ha := h a (by simp)
    have ih' := ih fun a' ha' => h a' (by simp [ha'])
    by_cases hxa : x < a
    · simp [rskLt, hxa, ha.mp hxa]
    · simp only [rskLt] at ih'
      simp [rskLt, hxa, mt ha.mpr hxa, ih']

end rowBump

/-! ### Row insertion -/

section rowInsert

/-- `Dom f R R'`: every entry `a` of the lower row `R'` is at most every entry `u` of the higher
row `R` carrying the same label `f a = f u`. -/
def Dom (f : ℕ → ℕ) (R R' : List ℕ) : Prop := ∀ u ∈ R, ∀ a ∈ R', f a = f u → a ≤ u

/-- The entries of `T ← x` are `x` and the entries of `T`. -/
theorem mem_of_mem_rowInsertBy {lt : ℕ → ℕ → Bool} {T : List (List ℕ)} {x a : ℕ} {R : List ℕ}
    (hR : R ∈ rowInsertBy lt T x) (ha : a ∈ R) : a = x ∨ ∃ R₀ ∈ T, a ∈ R₀ := by
  induction T generalizing x R with
  | nil =>
    simp only [rowInsertBy, List.mem_singleton] at hR
    subst hR
    simpa using ha
  | cons R₁ rs ih =>
    have hfst : a ∈ (rowBumpBy lt R₁ x).1 → a = x ∨ ∃ R₀ ∈ R₁ :: rs, a ∈ R₀ := fun h' =>
      (mem_of_mem_rowBumpBy_fst h').imp_right fun h'' => ⟨R₁, by simp, h''⟩
    rcases h : rowBumpBy lt R₁ x with ⟨R', _ | y⟩
    · simp only [rowInsertBy, h, List.mem_cons] at hR
      rcases hR with rfl | hR
      · exact hfst (by rwa [h])
      · exact Or.inr ⟨R, by simp [hR], ha⟩
    · simp only [rowInsertBy, h, List.mem_cons] at hR
      rcases hR with rfl | hR
      · exact hfst (by rwa [h])
      · rcases ih hR ha with rfl | ⟨R₀, hR₀, ha₀⟩
        · exact Or.inr ⟨R₁, by simp,
            mem_of_rowBumpBy_snd (lt := lt) (R := R₁) (x := x) (by rw [h])⟩
        · exact Or.inr ⟨R₀, by simp [hR₀], ha₀⟩

variable {f : ℕ → ℕ} {S : Set ℕ}

/-- If `f` is weakly increasing on `S` and no entry `a` labelled like `x` exceeds `x`, then
comparing with `x` agrees with comparing labels. -/
theorem lt_iff_of_dom (hmono : ∀ a ∈ S, ∀ c ∈ S, a ≤ c → f a ≤ f c) {x a : ℕ} (hx : x ∈ S)
    (ha : a ∈ S) (hdom : f a = f x → a ≤ x) : x < a ↔ f x < f a := by
  refine ⟨fun h => (hmono x hx a ha h.le).lt_of_ne fun h' => absurd (hdom h'.symm) (not_le.mpr h),
    fun h => ?_⟩
  by_contra! h'
  exact absurd (hmono a ha x hx h') (not_le.mpr h)

/-- Row insertion, and its insertion path, commute with the entrywise map `f` under the
invariant `T.Pairwise (Dom f)`, when no entry labelled like `x` exceeds `x`. -/
theorem rowInsertBy_map (hmono : ∀ a ∈ S, ∀ c ∈ S, a ≤ c → f a ≤ f c) {T : List (List ℕ)}
    {x : ℕ} (hS : ∀ R ∈ T, ∀ a ∈ R, a ∈ S) (hx : x ∈ S)
    (hdom : ∀ R ∈ T, ∀ a ∈ R, f a = f x → a ≤ x) (hpw : T.Pairwise (Dom f)) (i : ℕ) :
    rowInsertBy rskLt (T.map (List.map f)) (f x) = (rowInsertBy rskLt T x).map (List.map f) ∧
      insertionPathFromBy rskLt i (T.map (List.map f)) (f x) = insertionPathFromBy rskLt i T x := by
  induction T generalizing x i with
  | nil => simp [rowInsertBy, insertionPathFromBy]
  | cons R rs ih =>
    obtain ⟨hpw1, hpw2⟩ := List.pairwise_cons.mp hpw
    have hiff : ∀ a ∈ R, (x < a ↔ f x < f a) := fun a ha =>
      lt_iff_of_dom hmono hx (hS R (by simp) a ha) (hdom R (by simp) a ha)
    have hb := rowBumpBy_map f hiff
    have hw := length_takeWhile_map f hiff
    rcases h : rowBumpBy rskLt R x with ⟨R', _ | y⟩
    · rw [h] at hb
      simp [rowInsertBy, insertionPathFromBy, hb, h, hw]
    · rw [h] at hb
      have hyR : y ∈ R := mem_of_rowBumpBy_snd (lt := rskLt) (R := R) (x := x) (by rw [h])
      have ih' := ih (fun R₂ hR₂ => hS R₂ (by simp [hR₂])) (hS R (by simp) y hyR)
        (fun R₂ hR₂ a ha => hpw1 R₂ hR₂ y hyR a ha) hpw2 (i + 1)
      simp [rowInsertBy, insertionPathFromBy, hb, h, hw, ih'.1, ih'.2]

/-- Row insertion preserves weakly increasing rows and the invariant `Pairwise (Dom f)`, when no
entry labelled like `x` exceeds `x`. -/
theorem rowInsertBy_inv (hmono : ∀ a ∈ S, ∀ c ∈ S, a ≤ c → f a ≤ f c) {T : List (List ℕ)}
    {x : ℕ} (hS : ∀ R ∈ T, ∀ a ∈ R, a ∈ S) (hx : x ∈ S)
    (hdom : ∀ R ∈ T, ∀ a ∈ R, f a = f x → a ≤ x) (hpw : T.Pairwise (Dom f))
    (hsort : ∀ R ∈ T, R.Pairwise (· ≤ ·)) :
    (rowInsertBy rskLt T x).Pairwise (Dom f) ∧
      ∀ R ∈ rowInsertBy rskLt T x, R.Pairwise (· ≤ ·) := by
  induction T generalizing x with
  | nil => simp [rowInsertBy]
  | cons R rs ih =>
    obtain ⟨hpw1, hpw2⟩ := List.pairwise_cons.mp hpw
    have hmemR' : ∀ u ∈ (rowBumpBy rskLt R x).1, u = x ∨ u ∈ R := fun u hu =>
      mem_of_mem_rowBumpBy_fst hu
    have hsortR' := pairwise_rowBumpBy_fst x (hsort R (by simp))
    have hsortrs : ∀ R₂ ∈ rs, R₂.Pairwise (· ≤ ·) := fun R₂ hR₂ => hsort R₂ (by simp [hR₂])
    rcases h : rowBumpBy rskLt R x with ⟨R', _ | y⟩
    · simp only [h] at hmemR' hsortR'
      simp only [rowInsertBy, h]
      refine ⟨List.pairwise_cons.mpr ⟨fun R₂ hR₂ u hu a ha hfa => ?_, hpw2⟩, ?_⟩
      · rcases hmemR' u hu with rfl | hu
        · exact hdom R₂ (by simp [hR₂]) a ha hfa
        · exact hpw1 R₂ hR₂ u hu a ha hfa
      · intro R₂ hR₂
        rcases List.mem_cons.mp hR₂ with rfl | hR₂
        · exact hsortR'
        · exact hsortrs R₂ hR₂
    · have hyR : y ∈ R := mem_of_rowBumpBy_snd (lt := rskLt) (R := R) (x := x) (by rw [h])
      have hspec := rowBumpBy_some_spec (hsort R (by simp))
        (show (rowBumpBy rskLt R x).2 = some y by rw [h])
      have hy : y ∈ S := hS R (by simp) y hyR
      have hfxy : f x < f y := (lt_iff_of_dom hmono hx hy (hdom R (by simp) y hyR)).mp hspec.1
      obtain ⟨ihpw, ihsort⟩ := ih (fun R₂ hR₂ => hS R₂ (by simp [hR₂])) hy
        (fun R₂ hR₂ a ha => hpw1 R₂ hR₂ y hyR a ha) hpw2 hsortrs
      simp only [h] at hmemR' hsortR' hspec
      simp only [rowInsertBy, h]
      refine ⟨List.pairwise_cons.mpr ⟨fun R₂ hR₂ u hu a ha hfa => ?_, ihpw⟩, ?_⟩
      · have huS : u ∈ S := (hmemR' u hu).elim (fun e => e ▸ hx) (hS R (by simp) u)
        rcases mem_of_mem_rowInsertBy hR₂ ha with rfl | ⟨R₀, hR₀, ha₀⟩
        · rcases hspec.2 u hu with hux | hau
          · have := hmono u huS x hx hux
            omega
          · exact hau
        · rcases hmemR' u hu with rfl | hu'
          · exact hdom R₀ (by simp [hR₀]) a ha₀ hfa
          · exact hpw1 R₀ hR₀ u hu' a ha₀ hfa
      · intro R₂ hR₂
        rcases List.mem_cons.mp hR₂ with rfl | hR₂
        · exact hsortR'
        · exact ihsort R₂ hR₂

end rowInsert

/-- Appending at a row commutes with an entrywise map. -/
theorem appendAtRow_map (g : ℕ → ℕ) (Q : List (List ℕ)) (r v : ℕ) :
    (appendAtRow Q r v).map (List.map g) = appendAtRow (Q.map (List.map g)) r (g v) := by
  induction Q generalizing r with
  | nil => simp [appendAtRow]
  | cons R rs ih => cases r <;> simp [appendAtRow, ih]

/-! ### RSK of a two-line array and of its standardization -/

section rskList

/-- Standardization of a two-line array preserves its length. -/
theorem length_standardize (L : List (ℕ × ℕ)) : (standardize L).length = L.length := by
  simp [standardize, length_stdWord]

/-- The prefixes of the standardization. -/
theorem take_add_one_standardize (L : List (ℕ × ℕ)) {t : ℕ} (ht : t < L.length) :
    (standardize L).take (t + 1) = (standardize L).take t ++
      [(t, (stdWord (L.map Prod.snd))[t]'(by simpa [length_stdWord] using ht))] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [length_standardize] using ht)]
  simp [standardize]

/-- The prefix statement: after `t` steps, RSK of `L` is RSK of its standardization
relabelled, and the standardized insertion tableau has weakly increasing rows, satisfies the
invariant `Pairwise (Dom (unstd b))`, and has its entries among the first `t` standardized
letters. -/
theorem rskList_take_eq (L : List (ℕ × ℕ)) (t : ℕ) (ht : t ≤ L.length) :
    rskList (L.take t) =
        ((rskList ((standardize L).take t)).1.map (List.map (unstd (L.map Prod.snd))),
          (rskList ((standardize L).take t)).2.map
            (List.map fun k => (L.map Prod.fst).getD k 0)) ∧
      (rskList ((standardize L).take t)).1.Pairwise (Dom (unstd (L.map Prod.snd))) ∧
      (∀ R ∈ (rskList ((standardize L).take t)).1, R.Pairwise (· ≤ ·)) ∧
      ∀ R ∈ (rskList ((standardize L).take t)).1, ∀ a ∈ R,
        a ∈ (stdWord (L.map Prod.snd)).take t := by
  induction t with
  | zero => simp [rskList, rskListBy]
  | succ t ih =>
    have htn : t < L.length := by omega
    obtain ⟨heq, hpw, hsort, hmem⟩ := ih (by omega)
    set b := L.map Prod.snd with hb
    set s := stdWord b with hs
    have hst : t < s.length := by simpa [hs, length_stdWord, hb] using htn
    have hfst : unstd b s[t] = L[t].2 := (unstd_getElem b t hst).trans (by simp [hb])
    have hgt : (L.map Prod.fst).getD t 0 = L[t].1 := by
      rw [List.getD_eq_getElem _ _ (by simpa using htn)]
      simp
    rw [List.take_add_one, List.getElem?_eq_getElem htn, Option.toList_some,
      take_add_one_standardize L htn, rskList_append_singleton, rskList_append_singleton, heq]
    generalize rskList ((standardize L).take t) = PQ at hpw hsort hmem ⊢
    obtain ⟨P, Q⟩ := PQ
    simp only at hpw hsort hmem
    have hmono : ∀ a ∈ {v | v ∈ s}, ∀ c ∈ {v | v ∈ s}, a ≤ c → unstd b a ≤ unstd b c :=
      fun a ha c hc hac => unstd_mono b ha hc hac
    have hS : ∀ R ∈ P, ∀ a ∈ R, a ∈ {v | v ∈ s} := fun R hR a ha =>
      List.mem_of_mem_take (hmem R hR a ha)
    have hx : s[t] ∈ {v | v ∈ s} := List.getElem_mem hst
    have hdom : ∀ R ∈ P, ∀ a ∈ R, unstd b a = unstd b s[t] → a ≤ s[t] :=
      fun R hR a ha hfa => le_getElem_stdWord_of_unstd_eq b hst (hmem R hR a ha) hfa
    obtain ⟨hins, hpath⟩ := rowInsertBy_map hmono hS hx hdom hpw 0
    obtain ⟨hpw', hsort'⟩ := rowInsertBy_inv hmono hS hx hdom hpw hsort
    rw [hfst] at hins hpath
    refine ⟨?_, hpw', hsort', ?_⟩
    · simp only [rowInsert, newCell, newCellBy, insertionPathBy, hins, hpath, appendAtRow_map,
        hgt]
      rfl
    · intro R hR a ha
      rw [List.take_add_one, List.getElem?_eq_getElem hst, Option.toList_some, List.mem_append]
      rcases mem_of_mem_rowInsertBy hR ha with rfl | ⟨R₀, hR₀, ha₀⟩
      · exact Or.inr (List.mem_singleton_self _)
      · exact Or.inl (hmem R₀ hR₀ a ha₀)

/-- Standardization commutes with RSK, for every list of pairs `L`: RSK of `L` is RSK of its
standardization with each entry `s_p` of the insertion tableau replaced by `b_p` and each entry
`k` of the recording tableau replaced by the `k`-th top entry. -/
theorem rskList_eq_relabel (L : List (ℕ × ℕ)) :
    rskList L =
      ((rskList (standardize L)).1.map (List.map fun v =>
          (L.map Prod.snd).getD ((stdWord (L.map Prod.snd)).idxOf v) 0),
        (rskList (standardize L)).2.map (List.map fun k => (L.map Prod.fst).getD k 0)) := by
  have h := (rskList_take_eq L L.length le_rfl).1
  rwa [List.take_length, List.take_of_length_le (le_of_eq (length_standardize L))] at h

end rskList

end

end EnumerativeCombinatorics
