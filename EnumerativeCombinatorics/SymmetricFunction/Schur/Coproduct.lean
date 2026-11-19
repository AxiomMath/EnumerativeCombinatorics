/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.Kernel
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity
public import EnumerativeCombinatorics.SymmetricFunction.Schur.LittlewoodRichardsonCoeff

/-!
# The coproduct of Schur functions (Section 7.15)

Lemmas for (7.66) of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 341:
`s_λ(x, y) = ∑_{μ ⊆ λ} s_μ(x) s_{λ/μ}(y) = ∑_{μ, ν} c^λ_{μν} s_μ(x) s_ν(y)`, which is in
this file.

Order the alphabet `x ∪ y` as `x_0 < x_1 < ⋯ < y_0 < y_1 < ⋯`. In an SSYT `T` of shape `λ` in
this alphabet the cells filled with `x`'s form a shape `μ ⊆ λ`, filled by an SSYT of shape `μ`
in the `x`'s, and the other cells form an SSYT of shape `λ/μ` in the `y`'s; this is a bijection,
which gives the first identity. The second follows from `s_{λ/μ} = ∑_ν c^λ_{μν} s_ν`.

Section 7.15 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 341: the Schur
function `s_λ(x, y)` in the alphabet `x_1, x_2, …, y_1, y_2, …` expands as
`s_λ(x, y) = ∑_{μ ⊆ λ} s_μ(x) s_{λ/μ}(y) = ∑_{μ, ν} c^λ_{μν} s_μ(x) s_ν(y)` (7.66).

The two alphabets are those of `MvPowerSeries (ℕ ⊕ ℕ) R`: `f(x)` is `xVars R f`, `f(y)` is
`yVars R f`, and `f(x, y)` is `jointVars R f`.

## Main results

* `EnumerativeCombinatorics.kostka_eq_sum_kostka_mul_skewKostka`:
  `K_{λα} = ∑_{μ ⊆ λ} K_{μa} K_{λ/μ, b}` when `α` is `a` on the letters `< n` followed by `b`.
* `EnumerativeCombinatorics.kostka_equivMapDomain_cast`: Kostka numbers do not change
  when the type is permuted.

## Implementation notes

The series `f(x, y)` uses the interleaved alphabet `x_0, y_0, x_1, y_1, …` (`jointVars`), and no
order of `ℕ` puts all of the `x`'s before all of the `y`'s. A monomial `x^a y^b` involves only
`x_i, y_i` with `i < n` for some `n`, so the letters `< n` are used for `x_0, …, x_{n-1}` and the
letters `n + j` for `y_j`; the permutation `interleavePerm n` of `ℕ` relates the two orders, and
the coefficients of `s_λ` agree by the symmetry of `s_λ` (Theorem 7.10.2).

## References

* [Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

variable {lam mu : YoungDiagram}

/-- Entries of a semistandard tableau weakly increase towards the south-east. -/
theorem ssyt_le_of_le (T : SemistandardYoungTableau lam) {i j i' j' : ℕ}
    (hi : i' ≤ i) (hj : j' ≤ j) (h : (i, j) ∈ lam) : T i' j' ≤ T i j :=
  (T.row_weak_of_le hj (lam.up_left_mem hi le_rfl h)).trans (T.col_weak hi h)

/-- Two skew semistandard tableaux with the same entries are equal. -/
theorem skewSSYT_ext {U U' : SkewSemistandardYoungTableau lam mu}
    (h : ∀ i j, U.entry i j = U'.entry i j) : U = U' := by
  cases U
  cases U'
  congr
  exact funext fun i => funext (h i)

/-- The cells of `λ` whose entry in `T` is `< n` form a Young diagram. -/
def ssytLowerPart (T : SemistandardYoungTableau lam) (n : ℕ) : YoungDiagram where
  cells := lam.cells.filter fun c => T c.1 c.2 < n
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hle hc
    simp only [coe_filter, Set.mem_ofPred_eq, YoungDiagram.mem_cells] at hc ⊢
    exact ⟨lam.up_left_mem hle.1 hle.2 hc.1, (ssyt_le_of_le T hle.1 hle.2 hc.1).trans_lt hc.2⟩

/-- A cell lies in `ssytLowerPart T n` if and only if it lies in `λ` and its entry is `< n`. -/
theorem mem_ssytLowerPart (T : SemistandardYoungTableau lam) (n : ℕ) (c : ℕ × ℕ) :
    c ∈ ssytLowerPart T n ↔ c ∈ lam ∧ T c.1 c.2 < n := by
  rw [← YoungDiagram.mem_cells]
  simp [ssytLowerPart]

/-- The shape `ssytLowerPart T n` is contained in `λ`. -/
theorem ssytLowerPart_le (T : SemistandardYoungTableau lam) (n : ℕ) : ssytLowerPart T n ≤ lam :=
  fun c hc => ((mem_ssytLowerPart T n c).1 hc).1

/-- The part of a tableau of shape `λ` on the cells of `λ/μ`, lowered by `n`, as a skew tableau,
when all these entries are at least `n`. -/
def ssytUpperPart (T : SemistandardYoungTableau lam) (h : mu ≤ lam) (n : ℕ)
    (hn : ∀ i j, (i, j) ∈ lam → (i, j) ∉ mu → n ≤ T i j) :
    SkewSemistandardYoungTableau lam mu where
  inner_le := h
  entry i j := if (i, j) ∈ lam ∧ (i, j) ∉ mu then T i j - n else 0
  row_weak' {i j₁ j₂} hj hc hm := by
    have h₁ : (i, j₁) ∈ lam := lam.up_left_mem le_rfl hj.le hc
    have h₂ : (i, j₂) ∉ mu := fun h₂ => hm (mu.up_left_mem le_rfl hj.le h₂)
    rw [if_pos ⟨h₁, hm⟩, if_pos ⟨hc, h₂⟩]
    exact Nat.sub_le_sub_right (T.row_weak hj hc) n
  col_strict' {i₁ i₂ j} hi hc hm := by
    have h₁ : (i₁, j) ∈ lam := lam.up_left_mem hi.le le_rfl hc
    have h₂ : (i₂, j) ∉ mu := fun h₂ => hm (mu.up_left_mem hi.le le_rfl h₂)
    rw [if_pos ⟨h₁, hm⟩, if_pos ⟨hc, h₂⟩]
    have := T.col_strict hi hc
    have := hn i₁ j h₁ hm
    omega
  zeros' hc := by
    rw [if_neg]
    tauto

/-- The entries of `ssytUpperPart T h n hn` are those of `T` lowered by `n` on `λ/μ`, and `0`
elsewhere. -/
theorem ssytUpperPart_apply (T : SemistandardYoungTableau lam) (h : mu ≤ lam) (n : ℕ)
    (hn : ∀ i j, (i, j) ∈ lam → (i, j) ∉ mu → n ≤ T i j) (i j : ℕ) :
    ssytUpperPart T h n hn i j = if (i, j) ∈ lam ∧ (i, j) ∉ mu then T i j - n else 0 :=
  rfl

/-- A tableau of shape `μ` with entries `< n` together with a skew tableau of shape `λ/μ`, raised
by `n`, glue to a tableau of shape `λ`. -/
def ssytGlue (h : mu ≤ lam) (S : SemistandardYoungTableau mu)
    (U : SkewSemistandardYoungTableau lam mu) (n : ℕ) (hS : ∀ i j, (i, j) ∈ mu → S i j < n) :
    SemistandardYoungTableau lam where
  entry i j := if (i, j) ∈ mu then S i j else if (i, j) ∈ lam then U.entry i j + n else 0
  row_weak' {i j₁ j₂} hj hc := by
    have h₁ : (i, j₁) ∈ lam := lam.up_left_mem le_rfl hj.le hc
    by_cases m₂ : (i, j₂) ∈ mu
    · rw [if_pos (mu.up_left_mem le_rfl hj.le m₂), if_pos m₂]
      exact S.row_weak hj m₂
    · rw [if_neg m₂, if_pos hc]
      by_cases m₁ : (i, j₁) ∈ mu
      · rw [if_pos m₁]
        have := hS i j₁ m₁
        omega
      · rw [if_neg m₁, if_pos h₁]
        have := U.row_weak' hj hc m₁
        omega
  col_strict' {i₁ i₂ j} hi hc := by
    have h₁ : (i₁, j) ∈ lam := lam.up_left_mem hi.le le_rfl hc
    by_cases m₂ : (i₂, j) ∈ mu
    · rw [if_pos (mu.up_left_mem hi.le le_rfl m₂), if_pos m₂]
      exact S.col_strict hi m₂
    · rw [if_neg m₂, if_pos hc]
      by_cases m₁ : (i₁, j) ∈ mu
      · rw [if_pos m₁]
        have := hS i₁ j m₁
        omega
      · rw [if_neg m₁, if_pos h₁]
        have := U.col_strict' hi hc m₁
        omega
  zeros' hc := by
    rw [if_neg fun hm => hc (h hm), if_neg hc]

/-- The entries of `ssytGlue h S U n hS` are those of `S` on `μ`, those of `U` raised by `n` on
`λ/μ`, and `0` outside `λ`. -/
theorem ssytGlue_apply (h : mu ≤ lam) (S : SemistandardYoungTableau mu)
    (U : SkewSemistandardYoungTableau lam mu) (n : ℕ) (hS : ∀ i j, (i, j) ∈ mu → S i j < n)
    (i j : ℕ) :
    ssytGlue h S U n hS i j =
      if (i, j) ∈ mu then S i j else if (i, j) ∈ lam then U.entry i j + n else 0 :=
  rfl

section Split

variable {n : ℕ} {a b α : ℕ →₀ ℕ}

/-- If a tableau `S` has type `a` and `a` vanishes on the letters `≥ n`, then every entry of `S`
is `< n`. -/
theorem ssyt_lt_of_tabContent (ha : ∀ k, n ≤ k → a k = 0) (S : SemistandardYoungTableau mu)
    (hS : ∀ k, tabContent S k = a k) (i j : ℕ) (hc : (i, j) ∈ mu) : S i j < n := by
  by_contra hlt
  have : 0 < tabContent S (S i j) :=
    card_pos.2 ⟨(i, j), mem_filter.2 ⟨(YoungDiagram.mem_cells _).2 hc, rfl⟩⟩
  simp [hS, ha _ (not_lt.1 hlt)] at this

/-- If the entries `< n` of `T` fill exactly `μ`, then every entry of `T` on `λ/μ` is `≥ n`. -/
theorem le_of_ssytLowerPart_eq {T : SemistandardYoungTableau lam} (hT : ssytLowerPart T n = mu)
    (i j : ℕ) (hc : (i, j) ∈ lam) (hm : (i, j) ∉ mu) : n ≤ T i j := by
  subst hT
  by_contra hlt
  exact hm ((mem_ssytLowerPart T n _).2 ⟨hc, not_le.1 hlt⟩)

/-- If `T` has type `α`, its entries `< n` fill exactly `μ`, and `α` agrees on the letters `< n`
with `a`, which vanishes on the letters `≥ n`, then the restriction of `T` to `μ` has type `a`. -/
theorem tabContent_ssytRestrict (ha : ∀ k, n ≤ k → a k = 0) (h₁ : ∀ k < n, α k = a k)
    {T : SemistandardYoungTableau lam} (hα : ∀ k, tabContent T k = α k) (h : mu ≤ lam)
    (hT : ssytLowerPart T n = mu) (k : ℕ) : tabContent (ssytRestrict T h) k = a k := by
  subst hT
  have : (ssytLowerPart T n).cells.filter (fun c => ssytRestrict T h c.1 c.2 = k) =
      lam.cells.filter fun c => T c.1 c.2 < n ∧ T c.1 c.2 = k := by
    ext ⟨i, j⟩
    rw [mem_filter, mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      ssytRestrict_apply]
    by_cases hc : (i, j) ∈ ssytLowerPart T n
    · rw [if_pos hc]
      have := (mem_ssytLowerPart T n _).1 hc
      tauto
    · rw [if_neg hc]
      rw [mem_ssytLowerPart] at hc ⊢
      tauto
  unfold tabContent
  rw [this]
  by_cases hk : k < n
  · rw [← h₁ k hk, ← hα k]
    exact congrArg card (filter_congr fun c _ => by omega)
  · rw [ha k (not_lt.1 hk), card_eq_zero, filter_eq_empty_iff]
    omega

/-- If `T` has type `α`, its entries `< n` fill exactly `μ`, and `α` shifted by `n` is `b`, then
the part of `T` on `λ/μ`, lowered by `n`, has type `b`. -/
theorem content_ssytUpperPart (h₂ : ∀ k, α (k + n) = b k) {T : SemistandardYoungTableau lam}
    (hα : ∀ k, tabContent T k = α k) (h : mu ≤ lam) (hT : ssytLowerPart T n = mu) (k : ℕ) :
    (ssytUpperPart T h n (le_of_ssytLowerPart_eq hT)).content k = b k := by
  rw [← h₂ k, ← hα]
  unfold SkewSemistandardYoungTableau.content tabContent
  refine card_bij (fun c _ => c) ?_ (fun _ _ _ _ he => he) ?_
  · intro c hc
    rw [mem_filter, mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      ssytUpperPart_apply] at hc
    rw [mem_filter, YoungDiagram.mem_cells]
    obtain ⟨⟨hl, hm⟩, he⟩ := hc
    rw [if_pos ⟨hl, hm⟩] at he
    have := le_of_ssytLowerPart_eq hT c.1 c.2 hl hm
    exact ⟨hl, by omega⟩
  · intro c hc
    rw [mem_filter, YoungDiagram.mem_cells] at hc
    have hm : c ∉ mu := by
      subst hT
      rw [mem_ssytLowerPart]
      omega
    refine ⟨c, ?_, rfl⟩
    rw [mem_filter, mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      ssytUpperPart_apply, if_pos ⟨hc.1, hm⟩]
    exact ⟨⟨hc.1, hm⟩, by omega⟩

/-- Gluing a tableau of shape `μ` and type `a` to a skew tableau of shape `λ/μ` and type `b`
gives a tableau of type `α`, if `α` is `a` on the letters `< n` followed by `b` shifted by `n`. -/
theorem tabContent_ssytGlue (ha : ∀ k, n ≤ k → a k = 0) (h₁ : ∀ k < n, α k = a k)
    (h₂ : ∀ k, α (k + n) = b k) (h : mu ≤ lam) {S : SemistandardYoungTableau mu}
    (hSa : ∀ k, tabContent S k = a k) {U : SkewSemistandardYoungTableau lam mu}
    (hUb : ∀ k, U.content k = b k) (k : ℕ) :
    tabContent (ssytGlue h S U n (ssyt_lt_of_tabContent ha S hSa)) k = α k := by
  have hS := ssyt_lt_of_tabContent ha S hSa
  unfold tabContent
  rw [← union_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 h), filter_union,
    card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff)]
  have e₁ : mu.cells.filter (fun c => ssytGlue h S U n hS c.1 c.2 = k) =
      mu.cells.filter fun c => S c.1 c.2 = k := by
    refine filter_congr fun ⟨i, j⟩ hc => ?_
    rw [ssytGlue_apply, if_pos ((YoungDiagram.mem_cells _).1 hc)]
  have e₂ : (lam.cells \ mu.cells).filter (fun c => ssytGlue h S U n hS c.1 c.2 = k) =
      (lam.cells \ mu.cells).filter fun c => U c.1 c.2 + n = k := by
    refine filter_congr fun ⟨i, j⟩ hc => ?_
    rw [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc
    rw [ssytGlue_apply, if_neg hc.2, if_pos hc.1]
    exact Iff.rfl
  rw [e₁, e₂]
  change tabContent S k + _ = _
  rw [hSa]
  by_cases hk : k < n
  · rw [h₁ k hk, card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ => by omega), add_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + n := ⟨k - n, by omega⟩
    rw [ha _ (by omega), h₂, ← hUb, zero_add]
    exact congrArg card (filter_congr fun _ _ => by omega)

/-- In the tableau glued from `S` of shape `μ` and a skew tableau of shape `λ/μ`, the entries
`< n` fill exactly `μ`. -/
theorem ssytLowerPart_ssytGlue (ha : ∀ k, n ≤ k → a k = 0) (h : mu ≤ lam)
    {S : SemistandardYoungTableau mu} (hSa : ∀ k, tabContent S k = a k)
    (U : SkewSemistandardYoungTableau lam mu) :
    ssytLowerPart (ssytGlue h S U n (ssyt_lt_of_tabContent ha S hSa)) n = mu := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_ssytLowerPart, ssytGlue_apply]
  by_cases hm : (i, j) ∈ mu
  · rw [if_pos hm]
    exact iff_of_true ⟨h hm, ssyt_lt_of_tabContent ha S hSa i j hm⟩ hm
  · rw [if_neg hm]
    refine iff_of_false ?_ hm
    rintro ⟨hl, hlt⟩
    rw [if_pos hl] at hlt
    omega

/-- The entries of `ssytUpperPart T h n hn`, as a skew tableau, are those of `T` lowered by `n`
on `λ/μ`, and `0` elsewhere. -/
theorem ssytUpperPart_entry (T : SemistandardYoungTableau lam) (h : mu ≤ lam) (n : ℕ)
    (hn : ∀ i j, (i, j) ∈ lam → (i, j) ∉ mu → n ≤ T i j) (i j : ℕ) :
    (ssytUpperPart T h n hn).entry i j = if (i, j) ∈ lam ∧ (i, j) ∉ mu then T i j - n else 0 :=
  rfl

variable (n a b α) in
/-- For `μ ⊆ λ`, a tableau of shape `λ` and type `α` whose entries `< n` fill exactly `μ` is the
same as a tableau of shape `μ` and type `a` together with a skew tableau of shape `λ/μ` and type
`b`, where `α` is `a` on the letters `< n` followed by `b` shifted by `n`. -/
def ssytSplitEquiv (ha : ∀ k, n ≤ k → a k = 0) (h₁ : ∀ k < n, α k = a k)
    (h₂ : ∀ k, α (k + n) = b k) (h : mu ≤ lam) :
    {T : SemistandardYoungTableau lam // (∀ k, tabContent T k = α k) ∧ ssytLowerPart T n = mu} ≃
      {S : SemistandardYoungTableau mu // ∀ k, tabContent S k = a k} ×
        {U : SkewSemistandardYoungTableau lam mu // ∀ k, U.content k = b k} where
  toFun T := (⟨ssytRestrict T.1 h, tabContent_ssytRestrict ha h₁ T.2.1 h T.2.2⟩,
    ⟨ssytUpperPart T.1 h n (le_of_ssytLowerPart_eq T.2.2),
      content_ssytUpperPart h₂ T.2.1 h T.2.2⟩)
  invFun SU := ⟨ssytGlue h SU.1.1 SU.2.1 n (ssyt_lt_of_tabContent ha _ SU.1.2),
    tabContent_ssytGlue ha h₁ h₂ h SU.1.2 SU.2.2, ssytLowerPart_ssytGlue ha h SU.1.2 _⟩
  left_inv T := by
    obtain ⟨T, -, hT⟩ := T
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
    dsimp only
    rw [ssytGlue_apply, ssytRestrict_apply, ssytUpperPart_entry]
    by_cases hm : (i, j) ∈ mu
    · rw [if_pos hm, if_pos hm]
    · rw [if_neg hm]
      by_cases hl : (i, j) ∈ lam
      · rw [if_pos hl, if_pos ⟨hl, hm⟩]
        have := le_of_ssytLowerPart_eq hT i j hl hm
        omega
      · rw [if_neg hl, T.zeros hl]
  right_inv SU := by
    obtain ⟨⟨S, hS⟩, ⟨U, hU⟩⟩ := SU
    refine Prod.ext (Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_))
      (Subtype.ext (skewSSYT_ext fun i j => ?_))
    · dsimp only
      rw [ssytRestrict_apply, ssytGlue_apply]
      by_cases hm : (i, j) ∈ mu
      · rw [if_pos hm, if_pos hm]
      · rw [if_neg hm, S.zeros hm]
    · dsimp only
      rw [ssytUpperPart_entry, ssytGlue_apply]
      by_cases hc : (i, j) ∈ lam ∧ (i, j) ∉ mu
      · rw [if_pos hc, if_neg hc.2, if_pos hc.1]
        omega
      · rw [if_neg hc, U.zeros' (by tauto)]

/-- Only finitely many semistandard tableaux of a given shape have a given type: their entries
lie in the support of the type. -/
theorem finite_ssyt_tabContent (lam : YoungDiagram) (α : ℕ →₀ ℕ) :
    Finite {T : SemistandardYoungTableau lam // ∀ k, tabContent T k = α k} := by
  have hmem (T : {T : SemistandardYoungTableau lam // ∀ k, tabContent T k = α k})
      (c : lam.cells) : T.1 c.1.1 c.1.2 ∈ α.support := by
    have : 0 < tabContent T.1 (T.1 c.1.1 c.1.2) := card_pos.2 ⟨c.1, mem_filter.2 ⟨c.2, rfl⟩⟩
    rw [Finsupp.mem_support_iff, ← T.2]
    exact this.ne'
  refine Finite.of_injective
    (fun T (c : lam.cells) => (⟨T.1 c.1.1 c.1.2, hmem T c⟩ : α.support)) fun T T' hTT => ?_
  refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
  by_cases hc : (i, j) ∈ lam
  · exact congrArg Subtype.val (congrFun hTT ⟨(i, j), (YoungDiagram.mem_cells _).2 hc⟩)
  · rw [T.1.zeros hc, T'.1.zeros hc]

/-- Splitting a tableau into its entries `< n` and its entries `≥ n`: if `α` is `a` on the
letters `< n` (where `a` lives) followed by `b` shifted by `n`, then
`K_{λα} = ∑_{μ ⊆ λ} K_{μa} K_{λ/μ, b}`. -/
theorem kostka_eq_sum_kostka_mul_skewKostka (ha : ∀ k, n ≤ k → a k = 0)
    (h₁ : ∀ k < n, α k = a k) (h₂ : ∀ k, α (k + n) = b k) (lam : YoungDiagram) :
    kostka lam α = ∑ mu ∈ Icc ⊥ lam, kostka mu a * skewKostka lam mu b := by
  have := finite_ssyt_tabContent lam α
  let f : {T : SemistandardYoungTableau lam // ∀ k, tabContent T k = α k} → Icc ⊥ lam :=
    fun T => ⟨ssytLowerPart T.1 n, mem_Icc.2 ⟨bot_le, ssytLowerPart_le _ _⟩⟩
  rw [kostka, ← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
    ← sum_coe_sort (Icc ⊥ lam)]
  refine sum_congr rfl fun m _ => ?_
  rw [kostka, skewKostka, ← Nat.card_prod,
    ← Nat.card_congr (ssytSplitEquiv n a b α ha h₁ h₂ (mem_Icc.1 m.2).2)]
  exact Nat.card_congr ((Equiv.subtypeEquivRight fun T => Subtype.ext_iff).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ fun T => ssytLowerPart T n = m.1))

end Split

/-- The permutation of `ℕ` sending `k < n` to `2k`, `n ≤ k < 2n` to `2(k - n) + 1`, and fixing
every `k ≥ 2n`: it reorders the alphabet `x_0 < y_0 < x_1 < y_1 < ⋯` restricted to the first `n`
letters of each alphabet as `x_0 < ⋯ < x_{n-1} < y_0 < ⋯ < y_{n-1}`. -/
noncomputable def interleavePerm (n : ℕ) : Equiv.Perm ℕ :=
  Equiv.ofBijective (fun k => if k < n then 2 * k else if k < 2 * n then 2 * (k - n) + 1 else k)
    ⟨fun k l hkl => by
      simp only at hkl
      split_ifs at hkl <;> omega,
    fun m => by
      by_cases hm : m < 2 * n
      · obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m
        · exact ⟨i, by grind⟩
        · exact ⟨i + n, by grind⟩
      · exact ⟨m, by grind⟩⟩

/-- The explicit formula for `interleavePerm n`. -/
theorem interleavePerm_apply (n k : ℕ) :
    interleavePerm n k = if k < n then 2 * k else if k < 2 * n then 2 * (k - n) + 1 else k :=
  rfl

section Series

variable (R : Type*) [CommRing R]

/-- The coefficient of `x` in the power series `p` with variables renamed along `e` is the
coefficient of `x` transported back along `e` in `p`. -/
theorem coeff_renameEquiv {σ τ : Type*} (e : σ ≃ τ) (p : MvPowerSeries σ R) (x : τ →₀ ℕ) :
    coeff x (renameEquiv R e p) = coeff (x.equivMapDomain e.symm) p := by
  classical
  change coeff x (rename e p) = _
  rw [coeff_rename]
  convert sum_singleton (fun u => coeff u p) (x.equivMapDomain e.symm)
  ext u
  simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, mem_singleton,
    ← Finsupp.equivMapDomain_eq_mapDomain]
  constructor <;> rintro rfl <;> ext <;> simp

/-- The coefficient of `x^d` in `s_{λ/μ}` is the skew Kostka number `K_{λ/μ, d}`. -/
theorem coeff_skewSchurFun (lam mu : YoungDiagram) (d : ℕ →₀ ℕ) :
    coeff d (skewSchurFun R lam mu) = skewKostka lam mu d :=
  rfl

/-- The Schur function `s_λ` is invariant under every permutation of the variables. -/
theorem schurFun_mem_permInvariant (lam : YoungDiagram) : schurFun R lam ∈ permInvariant R := by
  have h := skewSchurFun_mem_symmetricFunctionsDeg R (bot_le : ⊥ ≤ lam)
  rw [skewSchurFun_bot] at h
  exact (Submodule.mem_inf.1 h).1.1

/-- Kostka numbers do not change when the type is permuted (Theorem 7.10.2), as elements of `R`. -/
theorem kostka_equivMapDomain_cast (lam : YoungDiagram) (σ : Equiv.Perm ℕ) (α : ℕ →₀ ℕ) :
    (kostka lam (α.equivMapDomain σ) : R) = kostka lam α := by
  have h : renameEquiv R σ (schurFun R lam) = schurFun R lam := by
    have := schurFun_mem_permInvariant R lam
    rw [permInvariant, Algebra.mem_iInf] at this
    exact (AlgHom.mem_equalizer _ _ _).1 (this σ)
  rw [← coeff_schurFun, ← coeff_schurFun]
  conv_lhs => rw [← h, coeff_renameEquiv]
  congr 2
  ext
  simp

/-- `Equiv.natSumNatEquivNat` sends `Sum.inl k` to `2k`. -/
theorem natSumNatEquivNat_symm_two_mul (k : ℕ) :
    Equiv.natSumNatEquivNat.symm (2 * k) = Sum.inl k := by
  rw [Equiv.symm_apply_eq]
  simp

/-- `Equiv.natSumNatEquivNat` sends `Sum.inr k` to `2k + 1`. -/
theorem natSumNatEquivNat_symm_two_mul_add_one (k : ℕ) :
    Equiv.natSumNatEquivNat.symm (2 * k + 1) = Sum.inr k := by
  rw [Equiv.symm_apply_eq]
  simp

end Series

/-- The Littlewood–Richardson coefficients are symmetric: `c^λ_{μν} = c^λ_{νμ}`. -/
theorem lrCoeff_comm (lam mu nu : YoungDiagram) : lrCoeff lam mu nu = lrCoeff lam nu mu := by
  rw [lrCoeff, lrCoeff, mul_comm]

/-- (7.64c) from (7.64b): `s_{λ/μ} = ∑_ν c^λ_{μν} s_ν`, the sum over the partitions `ν ⊢ N - a`
when `|λ| = N` and `|μ| = a`. -/
theorem skewSchurFun_eq_sum_lrCoeff_smul_of_card {N a : ℕ} {lam mu : YoungDiagram}
    (hlam : lam.cells.card = N) (hmu : mu.cells.card = a) :
    skewSchurFun ℚ lam mu =
      ∑ nu : (N - a).Partition, lrCoeff lam mu (youngDiagramOf nu) •
        schurFun ℚ (youngDiagramOf nu) := by
  rw [skewSchurFun_eq_sum_lrCoeff_smul, hlam, hmu]
  exact sum_congr rfl fun nu _ => by rw [lrCoeff_comm]

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open Finset

variable (R : Type*) [CommRing R]

/-- **(7.66), first line** (p. 341). For every shape `λ`,
`s_λ(x, y) = ∑_{μ ⊆ λ} s_μ(x) s_{λ/μ}(y)`, the sum over the shapes `μ` contained in `λ`.
Stated over any commutative ring. -/
@[enumerative_combinatorics "lem_7_15_p341_schur_add_alphabet"]
theorem jointVars_schurFun_eq_sum (lam : YoungDiagram) :
    jointVars R (schurFun R lam) =
      ∑ mu ∈ Icc ⊥ lam, xVars R (schurFun R mu) * yVars R (skewSchurFun R lam mu) :=
  open MvPowerSeries in by
  ext d
  rw [map_sum]
  simp_rw [coeff_xVars_mul_yVars, coeff_schurFun, coeff_skewSchurFun]
  rw [jointVars, coeff_renameEquiv, Equiv.symm_symm, coeff_schurFun]
  set n := d.support.sup (Sum.elim (· + 1) (· + 1))
  have hd (x : ℕ ⊕ ℕ) (hx : d x ≠ 0) : Sum.elim (· + 1) (· + 1) x ≤ n :=
    le_sup (f := Sum.elim (· + 1) (· + 1)) (Finsupp.mem_support_iff.2 hx)
  have hl (i : ℕ) (hi : n ≤ i) : d (Sum.inl i) = 0 := by
    by_contra h
    have := hd _ h
    simp only [Sum.elim_inl] at this
    omega
  have hr (i : ℕ) (hi : n ≤ i) : d (Sum.inr i) = 0 := by
    by_contra h
    have := hd _ h
    simp only [Sum.elim_inr] at this
    omega
  rw [← kostka_equivMapDomain_cast R lam (interleavePerm n).symm,
    kostka_eq_sum_kostka_mul_skewKostka (n := n) (a := (Finsupp.sumFinsuppEquivProdFinsupp d).1)
      (b := (Finsupp.sumFinsuppEquivProdFinsupp d).2) ?_ ?_ ?_ lam]
  · push_cast
    rfl
  · intro k hk
    rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]
    exact hl k hk
  · intro k hk
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Finsupp.equivMapDomain_apply,
      interleavePerm_apply, if_pos hk, natSumNatEquivNat_symm_two_mul,
      Finsupp.fst_sumFinsuppEquivProdFinsupp]
  · intro k
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Finsupp.equivMapDomain_apply,
      interleavePerm_apply, if_neg (by omega), Finsupp.snd_sumFinsuppEquivProdFinsupp]
    by_cases hk : k < n
    · rw [if_pos (by omega), Nat.add_sub_cancel, natSumNatEquivNat_symm_two_mul_add_one]
    · rw [if_neg (by omega), hr k (by omega)]
      obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' (k + n)
      · rw [hi, natSumNatEquivNat_symm_two_mul, hl i (by omega)]
      · rw [hi, natSumNatEquivNat_symm_two_mul_add_one, hr i (by omega)]

/-- **(7.66)** (p. 341). For `λ ⊢ N`,
`s_λ(x, y) = ∑_{μ, ν} c^λ_{μν} s_μ(x) s_ν(y)`, the sum over the partitions `μ ⊢ a` and
`ν ⊢ N - a`, `0 ≤ a ≤ N` (the other coefficients `c^λ_{μν}` vanish). -/
@[enumerative_combinatorics "lem_7_15_p341_eq7_66"]
theorem jointVars_schurFun_eq_sum_lrCoeff {N : ℕ} (lam : N.Partition) :
    jointVars ℚ (schurFun ℚ (youngDiagramOf lam)) =
      ∑ a ∈ range (N + 1), ∑ mu : a.Partition, ∑ nu : (N - a).Partition,
        lrCoeff (youngDiagramOf lam) (youngDiagramOf mu) (youngDiagramOf nu) •
          (xVars ℚ (schurFun ℚ (youngDiagramOf mu)) *
            yVars ℚ (schurFun ℚ (youngDiagramOf nu))) := by
  classical
  set L := youngDiagramOf lam
  have hcard (a : ℕ) (mu : a.Partition) : (youngDiagramOf mu).cells.card = a :=
    (bijOn_youngDiagramOf a).mapsTo (Set.mem_univ mu)
  have hinner (a : ℕ) (mu : a.Partition) :
      ∑ nu : (N - a).Partition, lrCoeff L (youngDiagramOf mu) (youngDiagramOf nu) •
          (xVars ℚ (schurFun ℚ (youngDiagramOf mu)) * yVars ℚ (schurFun ℚ (youngDiagramOf nu))) =
        xVars ℚ (schurFun ℚ (youngDiagramOf mu)) *
          yVars ℚ (skewSchurFun ℚ L (youngDiagramOf mu)) := by
    rw [skewSchurFun_eq_sum_lrCoeff_smul_of_card (hcard N lam) (hcard a mu), map_sum,
      mul_sum]
    exact sum_congr rfl fun nu _ => by rw [map_smul, mul_smul_comm]
  simp_rw [hinner]
  rw [jointVars_schurFun_eq_sum, ← sum_fiberwise_of_maps_to (g := fun mu => mu.cells.card)
    (t := range (N + 1)) fun mu hmu => mem_range.2 (Nat.lt_succ_of_le (hcard N lam ▸
      card_le_card (YoungDiagram.cells_subset_iff.2 (mem_Icc.1 hmu).2)))]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_image (f := fun mu => xVars ℚ (schurFun ℚ mu) * yVars ℚ (skewSchurFun ℚ L mu))
    (s := univ) fun mu _ nu _ h => (bijOn_youngDiagramOf a).injOn (Set.mem_univ mu)
      (Set.mem_univ nu) h]
  refine sum_subset (fun mu hmu => ?_) fun mu hmu hmu' => ?_
  · obtain ⟨nu, -, rfl⟩ := (bijOn_youngDiagramOf a).surjOn (mem_filter.1 hmu).2
    exact mem_image_of_mem _ (mem_univ nu)
  · obtain ⟨nu, -, rfl⟩ := mem_image.1 hmu
    have hle : ¬ youngDiagramOf nu ≤ L := fun hle =>
      hmu' (mem_filter.2 ⟨mem_Icc.2 ⟨bot_le, hle⟩, hcard a nu⟩)
    rw [skewSchurFun_of_not_le ℚ hle, map_zero, mul_zero]

end EnumerativeCombinatorics
