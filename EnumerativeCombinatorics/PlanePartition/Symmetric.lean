/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PlanePartition.ReverseTableauPair
public import EnumerativeCombinatorics.SymmetricFunction.SumSchurFun
public import EnumerativeCombinatorics.YoungTableau.RSK.Symmetry
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Kostka

/-!
# Symmetric plane partitions: lemmas for Theorem 7.20.4 and Corollary 7.20.5

Section 7.20 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 370-371. The
lemmas behind the following, which are proved in
`EnumerativeCombinatorics.PlanePartition.GeneratingFunction`:

* Theorem 7.20.4: `∑_{σ ∈ 𝒮(r)} q^{tr(σ)} x^{|σ|} = ∏_{i=1}^r (1 - q x^{2i-1})^{-1}
  · ∏_{1 ≤ i < j ≤ r} (1 - q² x^{2(i+j-1)})^{-1}`;
* Corollary 7.20.5: `∑_{σ ∈ 𝒮} x^{|σ|} = ∏_{i ≥ 1} (1 - x^{2i-1})^{-1} (1 - x^{2i})^{-⌊i/2⌋}`.

## Implementation notes

Both identities are proved coefficient by coefficient, by a chain of type-preserving bijections:
a symmetric plane partition `σ` is `π′(P, P)` for a unique reverse SSYT `P` (`piPrime_bijOn`,
`isSymmetric_iff_of_toFinsupp_eq_piPrime`), with `tr(σ) = |sh(P)|`, `|σ| = 2|P| - |sh(P)|` and
`ℓ₁(σ) = max(P)` ((7.98)); reverse SSYT and SSYT of the same shape and type are equinumerous
(Proposition 7.10.4); SSYT of type `α` correspond to symmetric `ℕ`-matrices with row sums `α`
(Corollary 7.13.7); and a symmetric matrix is determined by its upper triangle, whose entries
are the exponents of a monomial in the product of geometric series `∏ (1 - x^{w(i,j)})⁻¹`. This
replaces the specialization of Corollary 7.13.8 used in the book.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

noncomputable section

section Infrastructure

open MvPowerSeries

/-! ### Products of geometric series -/

/-- For `e ≠ 0`, `e` is a multiple of `m` iff `m ≤ e` and `e - m` is a multiple of `m`. -/
theorem exists_nsmul_eq_iff_le_and_exists_nsmul_eq_tsub {σ : Type*} {m e : σ →₀ ℕ} (he : e ≠ 0) :
    (∃ k : ℕ, k • m = e) ↔ m ≤ e ∧ ∃ k : ℕ, k • m = e - m := by
  constructor
  · rintro ⟨k, rfl⟩
    obtain _ | k := k
    · exact absurd (zero_smul _ _) he
    · refine ⟨?_, k, ?_⟩
      · rw [succ_nsmul]
        exact le_add_self
      · rw [succ_nsmul, add_tsub_cancel_right]
  · rintro ⟨hle, k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [succ_nsmul, hk, tsub_add_cancel_of_le hle]

open Classical in
/-- The coefficients of `(1 - x^m)⁻¹` for a nonconstant monomial `x^m`. -/
theorem coeff_inv_one_sub_monomial {σ : Type*} {m : σ →₀ ℕ} (hm : m ≠ 0)
    (e : σ →₀ ℕ) :
    coeff e ((1 - monomial m (1 : ℚ))⁻¹) = if ∃ k : ℕ, k • m = e then 1 else 0 := by
  set G : MvPowerSeries σ ℚ := fun e => if ∃ k : ℕ, k • m = e then 1 else 0
  have hc : constantCoeff (1 - monomial m (1 : ℚ)) ≠ 0 := by
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_monomial,
      if_neg (Ne.symm hm)]
    norm_num
  have key : G = (1 - monomial m (1 : ℚ))⁻¹ := by
    rw [MvPowerSeries.eq_inv_iff_mul_eq_one hc]
    ext e
    rw [mul_sub, mul_one, map_sub, coeff_mul_monomial, coeff_one]
    change (if ∃ k : ℕ, k • m = e then (1 : ℚ) else 0) -
      (if m ≤ e then (if ∃ k : ℕ, k • m = e - m then (1 : ℚ) else 0) * 1 else 0) = _
    obtain rfl | he := eq_or_ne e 0
    · have : ¬ m ≤ 0 := fun h => hm (le_antisymm h (zero_le))
      rw [if_pos ⟨0, zero_smul _ _⟩, if_neg this, if_pos rfl]
      norm_num
    · rw [if_neg he]
      have hiff := exists_nsmul_eq_iff_le_and_exists_nsmul_eq_tsub (m := m) he
      by_cases h : ∃ k : ℕ, k • m = e
      · obtain ⟨hle, h'⟩ := hiff.1 h
        rw [if_pos h, if_pos hle, if_pos h']
        norm_num
      · rw [if_neg h]
        by_cases hle : m ≤ e
        · rw [if_pos hle, if_neg fun h' => h (hiff.2 ⟨hle, h'⟩)]
          norm_num
        · rw [if_neg hle]
          norm_num
  rw [← key]
  rfl

/-- For a nonzero `m`, `k • m = k' • m` implies `k = k'`. -/
theorem eq_of_nsmul_eq_nsmul_of_ne_zero {σ : Type*} {m : σ →₀ ℕ} (hm : m ≠ 0) {k k' : ℕ}
    (h : k • m = k' • m) : k = k' := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hm
  have := DFunLike.congr_fun h j
  simp only [Finsupp.smul_apply, smul_eq_mul] at this
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hj) this

open Classical in
/-- The map `c ↦ (cᵢ mᵢ)ᵢ` from the families `c` with `∑ᵢ cᵢ mᵢ = e` to the decompositions
`l ∈ s.finsuppAntidiag e` whose parts are multiples of the `mᵢ` is a bijection. -/
theorem exists_bijective_sum_nsmul_eq_to_finsuppAntidiag {σ ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ι → σ →₀ ℕ)
    (hm : ∀ i ∈ s, m i ≠ 0) (e : σ →₀ ℕ) :
    ∃ f : {c : ι →₀ ℕ // c.support ⊆ s ∧ ∑ i ∈ s, c i • m i = e} →
        {l // l ∈ (s.finsuppAntidiag e).filter fun l => ∀ i ∈ s, ∃ k : ℕ, k • m i = l i},
      Function.Bijective f := by
  have happ : ∀ (c : ι →₀ ℕ) j, (∑ i ∈ s, Finsupp.single i (c i • m i)) j =
      if j ∈ s then c j • m j else 0 := by
    intro c j
    rw [Finsupp.finsetSum_apply]
    split_ifs with hj
    · rw [Finset.sum_eq_single j (fun b _ hb => Finsupp.single_eq_of_ne hb.symm)
        (fun h => absurd hj h), Finsupp.single_eq_same]
    · exact Finset.sum_eq_zero fun b hb =>
        Finsupp.single_eq_of_ne (fun h => hj (h ▸ hb))
  refine ⟨fun c => ⟨∑ i ∈ s, Finsupp.single i (c.1 i • m i), ?_⟩, ?_, ?_⟩
  · simp only [mem_filter, mem_finsuppAntidiag]
    refine ⟨⟨?_, ?_⟩, fun i hi => ⟨c.1 i, by rw [happ, if_pos hi]⟩⟩
    · exact (Finset.sum_congr rfl fun i hi => by rw [happ, if_pos hi]).trans c.2.2
    · exact fun j hj => by_contra fun hjs =>
        (Finsupp.mem_support_iff.1 hj) (by rw [happ, if_neg hjs])
  · intro c c' h
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ s
    · have := DFunLike.congr_fun (congrArg Subtype.val h) i
      simp only [happ, if_pos hi] at this
      exact eq_of_nsmul_eq_nsmul_of_ne_zero (hm i hi) this
    · rw [Finsupp.notMem_support_iff.1 fun h => hi (c.2.1 h),
        Finsupp.notMem_support_iff.1 fun h => hi (c'.2.1 h)]
  · rintro ⟨l, hl⟩
    have hl1 := mem_filter.1 hl
    have hl' := mem_finsuppAntidiag.1 hl1.1
    choose! k hk using hl1.2
    let c : ι →₀ ℕ := Finsupp.onFinset s (fun i => if i ∈ s then k i else 0)
      fun i hi => Classical.byContradiction fun his => hi (if_neg his)
    have hc : ∀ i ∈ s, c i = k i := fun i hi => by
      simp only [c, Finsupp.onFinset_apply, if_pos hi]
    refine ⟨⟨c, Finsupp.support_onFinset_subset, ?_⟩, ?_⟩
    · rw [← hl'.1]
      exact Finset.sum_congr rfl fun i hi => by rw [hc i hi, hk i hi]
    · apply Subtype.ext
      ext1 i
      change (∑ i ∈ s, Finsupp.single i (c i • m i)) i = l i
      rw [happ]
      split_ifs with hi
      · rw [hc i hi, hk i hi]
      · exact (Finsupp.notMem_support_iff.1 fun h => hi (hl'.2 h)).symm

/-- The coefficient of `x^e` in `∏_{i ∈ s} (1 - x^{mᵢ})⁻¹` is the number of families
`(cᵢ)_{i ∈ s}` with `∑ᵢ cᵢ mᵢ = e`, and there are finitely many of them. -/
theorem coeff_prod_inv_one_sub_monomial_eq_card {σ ι : Type*} (s : Finset ι)
    (m : ι → σ →₀ ℕ) (hm : ∀ i ∈ s, m i ≠ 0) (e : σ →₀ ℕ) :
    Finite {c : ι →₀ ℕ // c.support ⊆ s ∧ ∑ i ∈ s, c i • m i = e} ∧
      coeff (R := ℚ) e (∏ i ∈ s, (1 - monomial (m i) 1)⁻¹) =
        Nat.card {c : ι →₀ ℕ // c.support ⊆ s ∧ ∑ i ∈ s, c i • m i = e} := by
  classical
  obtain ⟨f, hf⟩ := exists_bijective_sum_nsmul_eq_to_finsuppAntidiag s m hm e
  refine ⟨Finite.of_injective f hf.1, ?_⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe,
    coeff_prod]
  rw [Finset.sum_congr rfl fun l _ => Finset.prod_congr rfl fun i hi =>
    coeff_inv_one_sub_monomial (hm i hi) (l i)]
  simp only [Finset.prod_boole, Finset.sum_boole]

/-- A family of monomials `x^{w t}` whose fibre `{t | w t = e}` is in bijection with the families
counted by the coefficient of `x^e` in `∏_{i ∈ s} (1 - x^{mᵢ})⁻¹` sums, at the coefficient of
`x^e`, to that coefficient. -/
theorem hasSum_coeff_monomial_of_equiv {σ T ι : Type*} (w : T → σ →₀ ℕ)
    (s : Finset ι) (m : ι → σ →₀ ℕ) (hm : ∀ i ∈ s, m i ≠ 0) (e : σ →₀ ℕ)
    (E : {t // w t = e} ≃ {c : ι →₀ ℕ // c.support ⊆ s ∧ ∑ i ∈ s, c i • m i = e}) :
    HasSum (fun t => coeff e (monomial (w t) (1 : ℚ)))
      (coeff (R := ℚ) e (∏ i ∈ s, (1 - monomial (m i) 1)⁻¹)) := by
  classical
  obtain ⟨hfin, hc⟩ := coeff_prod_inv_one_sub_monomial_eq_card s m hm e
  have hT : Set.Finite {t | w t = e} := Set.finite_coe_iff.1 (Finite.of_equiv _ E.symm)
  rw [hc, ← Nat.card_congr E]
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional T)
    (f := fun t => coeff e (monomial (w t) (1 : ℚ))) (s := hT.toFinset) (fun t ht => by
      rw [coeff_monomial, if_neg]
      intro h
      exact ht (by simp [h]))
  convert h using 1
  rw [Finset.sum_congr rfl fun t ht => by
    rw [coeff_monomial, if_pos ((Set.Finite.mem_toFinset hT).1 ht).symm]]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_card_finite_toFinset hT]
  rfl

/-! ### Symmetric `ℕ`-matrices and their upper triangles -/

/-- The multiplicity of a cell `(i, j)` with `i ≤ j` in a symmetric matrix: `1` on the diagonal,
`2` off it. -/
def upperCellMult (p : ℕ × ℕ) : ℕ := if p.1 = p.2 then 1 else 2

/-- The multiplicity of a diagonal cell is `1`. -/
theorem upperCellMult_self (i : ℕ) : upperCellMult (i, i) = 1 := if_pos rfl

/-- The weight `i + j + 1` is invariant under swapping the coordinates. -/
theorem swap_fst_add_swap_snd_add_one (p : ℕ × ℕ) : p.swap.1 + p.swap.2 + 1 = p.1 + p.2 + 1 := by
  simp only [Prod.fst_swap, Prod.snd_swap]
  omega

/-- A symmetric `ℕ`-matrix is determined by its upper triangle `{(i, j) | i ≤ j}`. -/
def symmMatEquivUpper :
    {A : ℕ × ℕ →₀ ℕ // transposeMat A = A} ≃ {c : ℕ × ℕ →₀ ℕ // ∀ p ∈ c.support, p.1 ≤ p.2} where
  toFun A := ⟨A.1.filter fun p => p.1 ≤ p.2, fun p hp => by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hp) (by rw [Finsupp.filter_apply, if_neg h])⟩
  invFun c := ⟨c.1 + transposeMat (c.1.filter fun p => p.1 < p.2), by
    ext p
    have h1 := c.2 p
    have h2 := c.2 p.swap
    simp only [Finsupp.mem_support_iff, ne_eq] at h1 h2
    simp only [Prod.fst_swap, Prod.snd_swap] at h2
    have z1 : p.2 < p.1 → c.1 p = 0 := fun h => of_not_not fun h' => absurd (h1 h') (by omega)
    have z2 : p.1 < p.2 → c.1 p.swap = 0 := fun h => of_not_not fun h' => absurd (h2 h') (by omega)
    simp only [transposeMat_apply, Finsupp.add_apply, Finsupp.filter_apply, Prod.fst_swap,
      Prod.snd_swap, Prod.swap_swap]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · have := z2 h
      split_ifs <;> omega
    · have : c.1 p.swap = c.1 p := by rw [show p.swap = p from Prod.ext h.symm h]
      split_ifs <;> omega
    · have := z1 h
      split_ifs <;> omega⟩
  left_inv A := by
    apply Subtype.ext
    ext p
    have hA := DFunLike.congr_fun A.2 p
    rw [transposeMat_apply] at hA
    simp only [transposeMat_apply, Finsupp.add_apply, Finsupp.filter_apply, Prod.fst_swap,
      Prod.snd_swap]
    by_cases h : p.1 ≤ p.2
    · rw [if_pos h, if_neg (by omega)]
      simp
    · rw [if_neg h, if_pos (by omega), if_pos (by omega), hA]
      simp
  right_inv c := by
    apply Subtype.ext
    ext p
    have h1 := c.2 p
    simp only [Finsupp.mem_support_iff, ne_eq] at h1
    simp only [transposeMat_apply, Finsupp.add_apply, Finsupp.filter_apply, Prod.fst_swap,
      Prod.snd_swap]
    by_cases h : p.1 ≤ p.2
    · rw [if_pos h, if_neg (by omega)]
      simp
    · rw [if_neg h, of_not_not fun h' => absurd (h1 h') h]

/-- The upper triangle of a symmetric matrix `A` agrees with `A` at the cells `(i, j)` with
`i ≤ j` and vanishes elsewhere. -/
theorem symmMatEquivUpper_apply (A : {A : ℕ × ℕ →₀ ℕ // transposeMat A = A}) (p : ℕ × ℕ) :
    (symmMatEquivUpper A).1 p = if p.1 ≤ p.2 then A.1 p else 0 :=
  Finsupp.filter_apply _ _ _

/-- A symmetric matrix is its upper triangle plus the reflection of its strict upper
triangle. -/
theorem apply_eq_symmMatEquivUpper_add (A : {A : ℕ × ℕ →₀ ℕ // transposeMat A = A}) (p : ℕ × ℕ) :
    A.1 p = (symmMatEquivUpper A).1 p +
      if p.2 < p.1 then (symmMatEquivUpper A).1 p.swap else 0 := by
  have hA := DFunLike.congr_fun A.2 p
  rw [transposeMat_apply] at hA
  rw [symmMatEquivUpper_apply, symmMatEquivUpper_apply]
  simp only [Prod.fst_swap, Prod.snd_swap]
  by_cases h : p.1 ≤ p.2
  · rw [if_pos h, if_neg (by omega)]
    simp
  · rw [if_neg h, if_pos (by omega), if_pos (by omega), hA]
    simp

/-- The support of a symmetric matrix lies in `s ∪ swap(s)` whenever the support of its upper
triangle lies in `s`. -/
theorem support_subset_union_image_swap_of_symmMatEquivUpper
    (A : {A : ℕ × ℕ →₀ ℕ // transposeMat A = A})
    {s : Finset (ℕ × ℕ)} (hs : (symmMatEquivUpper A).1.support ⊆ s) :
    A.1.support ⊆ s ∪ s.image Prod.swap := by
  intro p hp
  have hA := DFunLike.congr_fun A.2 p
  rw [transposeMat_apply] at hA
  rw [Finsupp.mem_support_iff] at hp
  by_cases h : p.1 ≤ p.2
  · refine Finset.mem_union_left _ (hs ?_)
    rw [Finsupp.mem_support_iff, symmMatEquivUpper_apply, if_pos h]
    exact hp
  · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨p.swap, hs ?_, Prod.swap_swap _⟩)
    rw [Finsupp.mem_support_iff, symmMatEquivUpper_apply,
      if_pos (by simp only [Prod.fst_swap, Prod.snd_swap]; omega), hA]
    exact hp

/-- For a symmetric matrix `A` with upper triangle `c` and a symmetric weight `g`,
`∑_{p} A_p g(p) = ∑_{p ∈ s} c_p · mult(p) · g(p)` for any finite `s` containing the support of
`c`. -/
theorem sum_mul_eq_sum_symmMatEquivUpper_mul (A : {A : ℕ × ℕ →₀ ℕ // transposeMat A = A})
    (g : ℕ × ℕ → ℕ)
    (hg : ∀ p, g p.swap = g p) {s : Finset (ℕ × ℕ)}
    (hs : (symmMatEquivUpper A).1.support ⊆ s) :
    A.1.sum (fun p v => v * g p) =
      ∑ p ∈ s, (symmMatEquivUpper A).1 p * (upperCellMult p * g p) := by
  classical
  set c := (symmMatEquivUpper A).1
  set S := s ∪ s.image Prod.swap
  have hAS : A.1.support ⊆ S := support_subset_union_image_swap_of_symmMatEquivUpper A hs
  have hcS : ∀ p ∉ s, c p = 0 := fun p hp =>
    Finsupp.notMem_support_iff.1 fun h => hp (hs h)
  rw [Finsupp.sum_of_support_subset _ hAS (fun p v => v * g p) (fun _ _ => zero_mul _)]
  rw [Finset.sum_subset (s₁ := s) (s₂ := S) Finset.subset_union_left
    (fun p _ hp => by rw [hcS p hp, zero_mul])]
  have hsplit : ∀ p, A.1 p = c p + (if p.2 < p.1 then c p.swap else 0) :=
    apply_eq_symmMatEquivUpper_add A
  simp_rw [hsplit, add_mul, Finset.sum_add_distrib]
  have hswap : ∑ p ∈ S, (if p.2 < p.1 then c p.swap else 0) * g p =
      ∑ p ∈ S, (if p.1 < p.2 then c p else 0) * g p := by
    have hS : ∀ p ∈ S, p.swap ∈ S := fun p hp => by
      rcases Finset.mem_union.1 hp with hp | hp
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        exact Finset.mem_union_left _ (by simpa using hq)
    refine Finset.sum_nbij' Prod.swap Prod.swap hS hS (fun p _ => p.swap_swap)
      (fun p _ => p.swap_swap) fun p _ => ?_
    simp only [Prod.fst_swap, Prod.snd_swap, hg]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold upperCellMult
  by_cases h0 : c p = 0
  · simp [h0]
  · rcases ((symmMatEquivUpper A).2 p (Finsupp.mem_support_iff.2 h0)).lt_or_eq with h | h
    · rw [if_pos h, if_neg h.ne]
      ring
    · rw [if_neg (by omega), if_pos h]
      ring

/-- For a symmetric matrix, a weighted sum is unchanged by swapping the coordinates of the
weight. -/
theorem sum_mul_swap_of_transposeMat_eq_self {A : ℕ × ℕ →₀ ℕ} (hA : transposeMat A = A)
    (f : ℕ × ℕ → ℕ) :
    A.sum (fun p v => v * f p.swap) = A.sum (fun p v => v * f p) := by
  conv_rhs => rw [← hA, transposeMat, Finsupp.sum_equivMapDomain]
  rfl

/-- The row sums of a symmetric matrix are supported in `[0, r)` iff its upper triangle is
supported in `{(i, j) | i ≤ j < r}`. -/
theorem forall_mem_support_rowSums_lt_iff (A : {A : ℕ × ℕ →₀ ℕ // transposeMat A = A}) (r : ℕ) :
    (∀ k ∈ (rowSums A.1).support, k < r) ↔
      (symmMatEquivUpper A).1.support ⊆ (range r ×ˢ range r).filter fun p => p.1 ≤ p.2 := by
  classical
  have hrow : ∀ p ∈ A.1.support, p.1 ∈ (rowSums A.1).support := fun p hp =>
    Finsupp.mem_support_iff.2 fun h => (Finsupp.mem_support_iff.1 hp)
      (Nat.eq_zero_of_le_zero (h ▸ apply_le_rowSums_apply A.1 p))
  have hsym : ∀ p, A.1 p.swap = A.1 p := fun p => by
    rw [← transposeMat_apply, A.2]
  constructor
  · intro h p hp
    have hcp := Finsupp.mem_support_iff.1 hp
    rw [symmMatEquivUpper_apply] at hcp
    split_ifs at hcp with hle
    · have h1 := h _ (hrow p (Finsupp.mem_support_iff.2 hcp))
      have h2 := h _ (hrow p.swap (Finsupp.mem_support_iff.2 (by rw [hsym]; exact hcp)))
      simp only [Prod.fst_swap] at h2
      simp only [mem_filter, mem_product, mem_range]
      exact ⟨⟨h1, h2⟩, hle⟩
    · exact absurd rfl hcp
  · intro h k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hk)
    have hp' := Finsupp.mem_support_iff.1 hp
    by_cases hle : p.1 ≤ p.2
    · have hc : (symmMatEquivUpper A).1 p ≠ 0 := by
        rw [symmMatEquivUpper_apply, if_pos hle]
        exact hp'
      have := h (Finsupp.mem_support_iff.2 hc)
      simp only [mem_filter, mem_product, mem_range] at this
      exact this.1.1
    · have hc : (symmMatEquivUpper A).1 p.swap ≠ 0 := by
        rw [symmMatEquivUpper_apply, if_pos (by simp only [Prod.fst_swap, Prod.snd_swap]; omega),
          hsym]
        exact hp'
      have := h (Finsupp.mem_support_iff.2 hc)
      simp only [mem_filter, mem_product, mem_range, Prod.fst_swap, Prod.snd_swap] at this
      exact this.1.2

/-! ### Reverse SSYT, SSYT and symmetric matrices with the same type -/

/-- The type of a reverse SSYT of straight shape, as a finitely supported function. -/
def revContentFinsupp {lam : YoungDiagram} (P : SkewReverseTableau lam ⊥) : ℕ →₀ ℕ :=
  Finsupp.onFinset (lam.cells.image fun u => P.entry u.1 u.2) P.content fun k hk => by
    obtain ⟨u, hu⟩ := Finset.card_ne_zero.1 hk
    simp only [YoungDiagram.cells_bot, sdiff_empty, mem_filter] at hu
    exact Finset.mem_image.2 ⟨u, hu⟩

/-- The type of an SSYT, as a finitely supported function. -/
def ssytContentFinsupp {μ : YoungDiagram} (T : SemistandardYoungTableau μ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (μ.cells.image fun u => T u.1 u.2) (tabContent T) fun k hk => by
    obtain ⟨u, hu⟩ := Finset.card_ne_zero.1 hk
    simp only [mem_filter] at hu
    exact Finset.mem_image.2 ⟨u, hu⟩

/-- The multiplicity of `k` in the type of `P` is the number of cells of `λ` with entry `k`. -/
theorem revContentFinsupp_apply {lam : YoungDiagram} (P : SkewReverseTableau lam ⊥) (k : ℕ) :
    revContentFinsupp P k = (lam.cells.filter fun u => P.entry u.1 u.2 = k).card := by
  simp [revContentFinsupp, SkewReverseTableau.content]

/-- The multiplicity of `k` in the type of `T` is `tabContent T k`. -/
theorem ssytContentFinsupp_apply {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (k : ℕ) :
    ssytContentFinsupp T k = tabContent T k := rfl

/-- Every entry of a reverse SSYT `P` lies in the support of its type. -/
theorem entry_mem_support_revContentFinsupp {lam : YoungDiagram} (P : SkewReverseTableau lam ⊥)
    {u : ℕ × ℕ} (hu : u ∈ lam.cells) : P.entry u.1 u.2 ∈ (revContentFinsupp P).support := by
  rw [Finsupp.mem_support_iff, revContentFinsupp_apply]
  exact Finset.card_ne_zero.2 ⟨u, mem_filter.2 ⟨hu, rfl⟩⟩

/-- Every element of the support of the type of a reverse SSYT `P` is an entry of `P`. -/
theorem exists_entry_eq_of_mem_support_revContentFinsupp {lam : YoungDiagram}
    (P : SkewReverseTableau lam ⊥) {k : ℕ} (hk : k ∈ (revContentFinsupp P).support) :
    ∃ u ∈ lam.cells, P.entry u.1 u.2 = k := by
  rw [Finsupp.mem_support_iff, revContentFinsupp_apply] at hk
  obtain ⟨u, hu⟩ := Finset.card_ne_zero.1 hk
  exact ⟨u, (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩

/-- Every entry of an SSYT `T` lies in the support of its type. -/
theorem entry_mem_support_ssytContentFinsupp {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {u : ℕ × ℕ} (hu : u ∈ μ.cells) : T u.1 u.2 ∈ (ssytContentFinsupp T).support := by
  rw [Finsupp.mem_support_iff, ssytContentFinsupp_apply]
  exact Finset.card_ne_zero.2 ⟨u, mem_filter.2 ⟨hu, rfl⟩⟩

/-- `∑_k α_k f(k) = ∑_{u ∈ λ} f(P(u))` for the type `α` of a reverse SSYT `P` of shape `λ`. -/
theorem sum_revContentFinsupp_mul {lam : YoungDiagram} (P : SkewReverseTableau lam ⊥) (f : ℕ → ℕ) :
    (revContentFinsupp P).sum (fun k v => v * f k) = ∑ u ∈ lam.cells, f (P.entry u.1 u.2) := by
  classical
  rw [revContentFinsupp, Finsupp.onFinset_sum _ (fun _ => zero_mul _)]
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := lam.cells.image fun u : ℕ × ℕ => P.entry u.1 u.2)
    (g := fun u : ℕ × ℕ => P.entry u.1 u.2) (fun u hu => Finset.mem_image_of_mem _ hu)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : P.content k = (lam.cells.filter fun u => P.entry u.1 u.2 = k).card := by
    simp [SkewReverseTableau.content]
  rw [this, Finset.sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], Finset.sum_const,
    smul_eq_mul]

/-- The largest entry of a reverse SSYT of straight shape is `P₁₁`. -/
theorem entry_le_entry_zero_zero_of_bot {lam : YoungDiagram} (P : SkewReverseTableau lam ⊥)
    {i j : ℕ}
    (h : (i, j) ∈ lam) : P.entry i j ≤ P.entry 0 0 := by
  have h0j : (0, j) ∈ lam := lam.up_left_mem (zero_le) le_rfl h
  have h1 : P.entry i j ≤ P.entry 0 j := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact le_rfl
    · exact (P.col_strict' hi h (YoungDiagram.notMem_bot _)).le
  have h2 : P.entry 0 j ≤ P.entry 0 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact le_rfl
    · exact P.row_weak' hj h0j (YoungDiagram.notMem_bot _)
  exact h1.trans h2

/-- `max(P) ≤ r` iff the type of `P` is supported in `[0, r)` (book entries are Lean entries
plus one). -/
theorem bookEntry_zero_zero_le_iff_support_lt {lam : YoungDiagram} (P : SkewReverseTableau lam ⊥)
    (r : ℕ) :
    P.bookEntry 0 0 ≤ r ↔ ∀ k ∈ (revContentFinsupp P).support, k < r := by
  unfold SkewReverseTableau.bookEntry
  constructor
  · intro h k hk
    obtain ⟨u, hu, rfl⟩ := exists_entry_eq_of_mem_support_revContentFinsupp P hk
    have hu' : (u.1, u.2) ∈ lam := hu
    have h00 : (0, 0) ∈ lam := lam.up_left_mem (zero_le) (zero_le) hu'
    rw [if_pos h00] at h
    have := entry_le_entry_zero_zero_of_bot P hu'
    omega
  · intro h
    split_ifs with h00
    · exact h _ (entry_mem_support_revContentFinsupp P (u := (0, 0)) h00)
    · exact zero_le

/-- Two reverse SSYT of shape `λ` with the same entries on the cells of `λ` are equal. -/
theorem skewReverseTableau_bot_ext {lam : YoungDiagram} {P Q : SkewReverseTableau lam ⊥}
    (h : ∀ u ∈ lam.cells, P.entry u.1 u.2 = Q.entry u.1 u.2) : P = Q := by
  obtain ⟨_, eP, _, _, zP⟩ := P
  obtain ⟨_, eQ, _, _, zQ⟩ := Q
  have : eP = eQ := by
    funext i j
    by_cases hij : (i, j) ∈ lam
    · exact h (i, j) hij
    · rw [zP (Or.inl hij), zQ (Or.inl hij)]
  subst this
  rfl

/-- There are finitely many reverse SSYT of shape `λ` and type `α`. -/
instance instFiniteSubtypeRevContentFinsuppEq (lam : YoungDiagram) (α : ℕ →₀ ℕ) :
    Finite {P : SkewReverseTableau lam ⊥ // revContentFinsupp P = α} := by
  refine Finite.of_injective (β := lam.cells → α.support)
    (fun P u => ⟨P.1.entry u.1.1 u.1.2, by
      have := entry_mem_support_revContentFinsupp P.1 u.2
      rwa [P.2] at this⟩)
    fun P Q h => Subtype.ext (skewReverseTableau_bot_ext fun u hu =>
      congrArg Subtype.val (congrFun h ⟨u, hu⟩))

/-- There are finitely many SSYT of shape `μ` and type `α`. -/
instance instFiniteSubtypeSsytContentFinsuppEq (μ : YoungDiagram) (α : ℕ →₀ ℕ) :
    Finite {T : SemistandardYoungTableau μ // ssytContentFinsupp T = α} := by
  refine Finite.of_injective (β := μ.cells → α.support)
    (fun T u => ⟨T.1 u.1.1 u.1.2, by
      have := entry_mem_support_ssytContentFinsupp T.1 u.2
      rwa [T.2] at this⟩) ?_
  intro T T' h
  apply Subtype.ext
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hij : (i, j) ∈ μ
  · exact congrArg Subtype.val (congrFun h ⟨(i, j), hij⟩)
  · rw [T.1.zeros hij, T'.1.zeros hij]

/-- Proposition 7.10.4 in the form needed here: reverse SSYT and SSYT of shape `λ` and type `α`
are equinumerous. -/
theorem card_revContentFinsupp_eq_card_ssytContentFinsupp (lam : YoungDiagram) (α : ℕ →₀ ℕ) :
    Nat.card {P : SkewReverseTableau lam ⊥ // revContentFinsupp P = α} =
      Nat.card {T : SemistandardYoungTableau lam // ssytContentFinsupp T = α} := by
  have h1 : Nat.card {P : SkewReverseTableau lam ⊥ // revContentFinsupp P = α} =
      reverseKostka lam ⊥ α := by
    unfold reverseKostka
    refine Nat.card_congr (Equiv.subtypeEquivRight fun P => ?_)
    simp [Finsupp.ext_iff, revContentFinsupp]
  have h2 : skewKostka lam ⊥ α =
      Nat.card {T : SemistandardYoungTableau lam // ssytContentFinsupp T = α} := by
    unfold skewKostka
    refine Nat.card_congr (Equiv.subtypeEquiv (SkewSemistandardYoungTableau.equivOfBot lam)
      fun T => ?_)
    simp only [Finsupp.ext_iff, ssytContentFinsupp_apply]
    refine forall_congr' fun k => ?_
    simp only [SkewSemistandardYoungTableau.content, YoungDiagram.cells_bot, sdiff_empty,
      tabContent]
    rfl
  rw [h1, reverseKostka_eq_skewKostka, h2]

/-- A bijection between reverse SSYT and SSYT of shape `λ` preserving the type
(Proposition 7.10.4). -/
def reverseTableauBotEquivSSYT (lam : YoungDiagram) :
    SkewReverseTableau lam ⊥ ≃ SemistandardYoungTableau lam :=
  Equiv.ofFiberEquiv (f := revContentFinsupp) (g := ssytContentFinsupp) fun α =>
    (Finite.card_eq.1 (card_revContentFinsupp_eq_card_ssytContentFinsupp lam α)).some

/-- The bijection `reverseTableauBotEquivSSYT` preserves the type. -/
theorem ssytContentFinsupp_reverseTableauBotEquivSSYT {lam : YoungDiagram}
    (P : SkewReverseTableau lam ⊥) :
    ssytContentFinsupp (reverseTableauBotEquivSSYT lam P) = revContentFinsupp P :=
  Equiv.ofFiberEquiv_map _ P

/-- For a cell `(i, j)` of `μ`, the `j`-th element of the `i`-th row list of `T` is `T i j`. -/
theorem bind_getElem?_ssytRows_getElem? {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {i j : ℕ}
    (h : (i, j) ∈ μ) : ((ssytRows T)[i]?).bind (fun l => l[j]?) = some (T i j) := by
  have hi : i < μ.rowLens.length := by
    rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen]
    exact μ.up_left_mem le_rfl (zero_le) h
  have hj : j < μ.rowLens[i] := by
    rw [YoungDiagram.get_rowLens, ← YoungDiagram.mem_iff_lt_rowLen]
    exact h
  have hj' : j < μ.rowLen i := by rwa [YoungDiagram.get_rowLens] at hj
  simp only [ssytRows, List.getElem?_mapIdx, List.getElem?_eq_getElem hi, Option.map_some,
    Option.bind_some, List.getElem?_map, YoungDiagram.get_rowLens, List.getElem?_range hj']

/-- The row lists determine an SSYT together with its shape. -/
theorem sigma_eq_of_ssytRows_eq {μ μ' : YoungDiagram} (T : SemistandardYoungTableau μ)
    (T' : SemistandardYoungTableau μ') (h : ssytRows T = ssytRows T') :
    (⟨μ, T⟩ : Σ μ, SemistandardYoungTableau μ) = ⟨μ', T'⟩ := by
  have hl : μ.rowLens = μ'.rowLens := by
    rw [← map_length_ssytRows T, ← map_length_ssytRows T', h]
  have hμ : μ = μ' := YoungDiagram.equivListRowLens.injective (Subtype.ext hl)
  subst hμ
  congr 1
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hij : (i, j) ∈ μ
  · have h1 := bind_getElem?_ssytRows_getElem? T hij
    rw [h, bind_getElem?_ssytRows_getElem? T' hij] at h1
    exact (Option.some.inj h1).symm
  · rw [T.zeros hij, T'.zeros hij]

/-- Corollary 7.13.7 as a bijection: SSYT (of all shapes) correspond to symmetric `ℕ`-matrices,
the type of the tableau being the row sums of the matrix. -/
theorem exists_ssyt_rsk_eq_of_transposeMat_eq_self (A : {A : ℕ × ℕ →₀ ℕ // transposeMat A = A}) :
    ∃ x : Σ μ, SemistandardYoungTableau μ,
      ssytContentFinsupp x.2 = rowSums A.1 ∧ rsk A.1 = (ssytRows x.2, ssytRows x.2) := by
  obtain ⟨μ, P, hP, hrsk⟩ := (rsk_symmetric_rowSums_bijective (rowSums A.1)).1 A.1 A.2 rfl
  exact ⟨⟨μ, P⟩, Finsupp.ext hP, hrsk⟩

/-- The map sending a symmetric `ℕ`-matrix to the SSYT `P` with `RSK(A) = (P, P)` is a
bijection onto SSYT of all shapes. -/
theorem bijective_choose_exists_ssyt_rsk_eq :
    Function.Bijective fun A : {A : ℕ × ℕ →₀ ℕ // transposeMat A = A} =>
      (exists_ssyt_rsk_eq_of_transposeMat_eq_self A).choose := by
  constructor
  · intro A A' h
    obtain ⟨hc, hr⟩ := (exists_ssyt_rsk_eq_of_transposeMat_eq_self A).choose_spec
    obtain ⟨hc', hr'⟩ := (exists_ssyt_rsk_eq_of_transposeMat_eq_self A').choose_spec
    simp only at h
    set x := (exists_ssyt_rsk_eq_of_transposeMat_eq_self A).choose
    have hrow : rowSums A.1 = rowSums A'.1 := by rw [← hc, ← hc', h]
    obtain ⟨_, -, huniq⟩ := (rsk_symmetric_rowSums_bijective (rowSums A.1)).2 x.1 x.2
      fun k => by rw [← ssytContentFinsupp_apply, hc]
    apply Subtype.ext
    rw [huniq A.1 ⟨A.2, rfl, by rw [hr]⟩, huniq A'.1 ⟨A'.2, hrow.symm, by rw [hr', h]⟩]
  · rintro ⟨μ, P⟩
    obtain ⟨A, ⟨hA, hrow, hrsk⟩, -⟩ := (rsk_symmetric_rowSums_bijective (ssytContentFinsupp P)).2
      μ P fun k => rfl
    refine ⟨⟨A, hA⟩, ?_⟩
    obtain ⟨-, hr⟩ := (exists_ssyt_rsk_eq_of_transposeMat_eq_self ⟨A, hA⟩).choose_spec
    exact sigma_eq_of_ssytRows_eq _ P ((congrArg Prod.fst hr).symm.trans hrsk)

/-- SSYT of all shapes correspond to symmetric `ℕ`-matrices (Corollary 7.13.7). -/
def ssytSigmaEquivSymmMat :
    (Σ μ, SemistandardYoungTableau μ) ≃ {A : ℕ × ℕ →₀ ℕ // transposeMat A = A} :=
  (Equiv.ofBijective _ bijective_choose_exists_ssyt_rsk_eq).symm

/-- The row sums of the symmetric matrix corresponding to an SSYT are the type of the SSYT. -/
theorem rowSums_ssytSigmaEquivSymmMat (x : Σ μ, SemistandardYoungTableau μ) :
    rowSums (ssytSigmaEquivSymmMat x).1 = ssytContentFinsupp x.2 := by
  have h := (exists_ssyt_rsk_eq_of_transposeMat_eq_self (ssytSigmaEquivSymmMat x)).choose_spec.1
  have hx : (exists_ssyt_rsk_eq_of_transposeMat_eq_self (ssytSigmaEquivSymmMat x)).choose = x :=
    Equiv.apply_symm_apply (Equiv.ofBijective _ bijective_choose_exists_ssyt_rsk_eq) x
  rw [← h, hx]

/-- Reverse SSYT of all shapes correspond to symmetric `ℕ`-matrices, the type of the tableau
being the row sums of the matrix. -/
def reverseTableauSigmaEquivSymmMat :
    (Σ lam, SkewReverseTableau lam ⊥) ≃ {A : ℕ × ℕ →₀ ℕ // transposeMat A = A} :=
  (Equiv.sigmaCongrRight reverseTableauBotEquivSSYT).trans ssytSigmaEquivSymmMat

/-- The row sums of the symmetric matrix corresponding to a reverse SSYT are the type of the
reverse SSYT. -/
theorem rowSums_reverseTableauSigmaEquivSymmMat (x : Σ lam, SkewReverseTableau lam ⊥) :
    rowSums (reverseTableauSigmaEquivSymmMat x).1 = revContentFinsupp x.2 := by
  rw [reverseTableauSigmaEquivSymmMat, Equiv.trans_apply, rowSums_ssytSigmaEquivSymmMat]
  exact ssytContentFinsupp_reverseTableauBotEquivSSYT x.2

/-! ### Symmetric plane partitions as `π′(P, P)` -/

/-- The plane partition `π′(P, P)` of a reverse SSYT `P`. -/
def piPrimeSelf (x : Σ lam, SkewReverseTableau lam ⊥) : PlanePartition :=
  (exists_planePartition_eq_piPrime x.2 x.2).choose

/-- The entries of `piPrimeSelf x` are those of `π′(P, P)` for the reverse SSYT `P = x.2`. -/
theorem toFinsupp_piPrimeSelf (x : Σ lam, SkewReverseTableau lam ⊥) :
    ⇑(piPrimeSelf x).toFinsupp = piPrime x.2 x.2 :=
  (exists_planePartition_eq_piPrime x.2 x.2).choose_spec

/-- The map `P ↦ π′(P, P)` on reverse SSYT of all shapes is injective. -/
theorem piPrimeSelf_injective : Function.Injective piPrimeSelf := by
  rintro ⟨l, P⟩ ⟨l', P'⟩ h
  have h' := congrArg (fun π : PlanePartition => ⇑π.toFinsupp) h
  simp only [toFinsupp_piPrimeSelf] at h'
  have hs : (⟨l, (P, P)⟩ : Σ lam, SkewReverseTableau lam ⊥ × SkewReverseTableau lam ⊥) =
      ⟨l', (P', P')⟩ :=
    piPrime_bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) h'
  injection hs with h1 h2
  subst h1
  obtain rfl : P = P' := congrArg Prod.fst (eq_of_heq h2)
  rfl

/-- The plane partitions of the form `π′(P, P)` are exactly the symmetric ones. -/
theorem range_piPrimeSelf : Set.range piPrimeSelf = {σ | σ.IsSymmetric} := by
  ext σ
  constructor
  · rintro ⟨x, rfl⟩
    exact (isSymmetric_iff_of_toFinsupp_eq_piPrime x.2 x.2 _ (toFinsupp_piPrimeSelf x)).2 rfl
  · intro hσ
    obtain ⟨⟨lam, P, Q⟩, -, hPQ⟩ := piPrime_bijOn.surjOn (Set.mem_range_self σ)
    obtain rfl : P = Q := (isSymmetric_iff_of_toFinsupp_eq_piPrime P Q σ hPQ.symm).1 hσ
    exact ⟨⟨lam, P⟩, PlanePartition.ext_of_coe_eq ((toFinsupp_piPrimeSelf _).trans hPQ)⟩

/-- Symmetric plane partitions correspond to reverse SSYT of all shapes, `σ = π′(P, P)`
(Lemma 7.20 p. 370 with the bijectivity of `π′`). -/
def symmPlanePartitionEquivReverseTableau :
    {σ : PlanePartition // σ.IsSymmetric} ≃ Σ lam, SkewReverseTableau lam ⊥ :=
  ((Equiv.ofInjective _ piPrimeSelf_injective).trans (Equiv.setCongr range_piPrimeSelf)).symm

/-- A symmetric plane partition `σ` is `π′(P, P)` for the reverse SSYT `P` corresponding to it. -/
theorem piPrimeSelf_symmPlanePartitionEquivReverseTableau
    (σ : {σ : PlanePartition // σ.IsSymmetric}) :
    piPrimeSelf (symmPlanePartitionEquivReverseTableau σ) = σ.1 :=
  congrArg Subtype.val <| Equiv.apply_symm_apply
    ((Equiv.ofInjective _ piPrimeSelf_injective).trans (Equiv.setCongr range_piPrimeSelf)) σ

/-- Symmetric plane partitions correspond to symmetric `ℕ`-matrices. -/
def symmPlanePartitionEquivSymmMat :
    {σ : PlanePartition // σ.IsSymmetric} ≃ {A : ℕ × ℕ →₀ ℕ // transposeMat A = A} :=
  symmPlanePartitionEquivReverseTableau.trans reverseTableauSigmaEquivSymmMat

/-- `∑_k (∑_j A_{kj}) f(k) = ∑_{(i, j)} A_{ij} f(i)`. -/
theorem sum_rowSums_mul (A : ℕ × ℕ →₀ ℕ) (f : ℕ → ℕ) :
    (rowSums A).sum (fun k v => v * f k) = A.sum (fun p v => v * f p.1) :=
  Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

/-- The statistics of a symmetric plane partition in terms of the corresponding symmetric
matrix `A`: `tr(σ) = ∑ A_{ij}`, `|σ| = ∑ (i + j + 1) A_{ij}` (`0`-based), and `σ` has at most
`r` rows iff the row sums of `A` vanish from index `r` on. -/
theorem trace_size_numRows_symmPlanePartitionEquivSymmMat
    (σ : {σ : PlanePartition // σ.IsSymmetric}) (r : ℕ) :
    σ.1.trace = (symmPlanePartitionEquivSymmMat σ).1.sum (fun _ v => v * 1) ∧
      σ.1.size = (symmPlanePartitionEquivSymmMat σ).1.sum (fun p v => v * (p.1 + p.2 + 1)) ∧
      (σ.1.numRows ≤ r ↔ ∀ k ∈ (rowSums (symmPlanePartitionEquivSymmMat σ).1).support, k < r) := by
  set x := symmPlanePartitionEquivReverseTableau σ
  set A := symmPlanePartitionEquivSymmMat σ
  have hσ : piPrimeSelf x = σ.1 := piPrimeSelf_symmPlanePartitionEquivReverseTableau σ
  have hrow : rowSums A.1 = revContentFinsupp x.2 := rowSums_reverseTableauSigmaEquivSymmMat x
  have hfx := toFinsupp_piPrimeSelf x
  rw [hσ] at hfx
  have hcard : x.1.cells.card = A.1.sum (fun _ v => v * 1) := by
    rw [← sum_rowSums_mul A.1 fun _ => 1, hrow, sum_revContentFinsupp_mul]
    simp
  have hsum : ∑ u ∈ x.1.cells, (x.2.entry u.1 u.2 + 1) = A.1.sum (fun p v => v * (p.1 + 1)) := by
    rw [← sum_rowSums_mul A.1 fun k => k + 1, hrow, sum_revContentFinsupp_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [trace_eq_of_toFinsupp_eq_piPrime x.2 x.2 σ.1 hfx, hcard]
  · rw [size_eq_of_toFinsupp_eq_piPrime x.2 x.2 σ.1 hfx, hsum, hcard]
    have h1 : A.1.sum (fun p v => v * (p.1 + 1)) =
        A.1.sum (fun p v => v * p.1) + A.1.sum (fun _ v => v * 1) := by
      rw [← Finsupp.sum_add]
      simp only [mul_add]
    have h2 : A.1.sum (fun p v => v * (p.1 + p.2 + 1)) =
        A.1.sum (fun p v => v * p.1) + A.1.sum (fun p v => v * p.2) +
          A.1.sum (fun _ v => v * 1) := by
      rw [← Finsupp.sum_add, ← Finsupp.sum_add]
      simp only [mul_add]
    have h3 : A.1.sum (fun p v => v * p.2) = A.1.sum (fun p v => v * p.1) := by
      simpa using sum_mul_swap_of_transposeMat_eq_self A.2 fun p => p.1
    omega
  · rw [numRows_eq_of_toFinsupp_eq_piPrime x.2 x.2 σ.1 hfx, bookEntry_zero_zero_le_iff_support_lt,
      hrow]

/-! ### Theorem 7.20.4 -/

/-- The cells `(i, j)` with `i ≤ j < r`. -/
def upperTriangleBox (r : ℕ) : Finset (ℕ × ℕ) := (range r ×ˢ range r).filter fun p => p.1 ≤ p.2

/-- The exponent `(mult(p), mult(p) (i + j + 1))` of `q` and `x` contributed by the entry of a
symmetric matrix at the upper cell `p = (i, j)`. -/
def upperCellTraceSizeExp (p : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (upperCellMult p) + Finsupp.single 1 (upperCellMult p * (p.1 + p.2 + 1))

/-- The exponent `upperCellTraceSizeExp p` is nonzero. -/
theorem upperCellTraceSizeExp_ne_zero (p : ℕ × ℕ) : upperCellTraceSizeExp p ≠ 0 := by
  intro h
  have := DFunLike.congr_fun h 0
  simp [upperCellTraceSizeExp, upperCellMult] at this
  split_ifs at this

/-- `∑_{p ∈ s} c_p wt(p)` computed coordinatewise. -/
theorem sum_smul_upperCellTraceSizeExp (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ →₀ ℕ) :
    ∑ p ∈ s, c p • upperCellTraceSizeExp p =
      Finsupp.single 0 (∑ p ∈ s, c p * (upperCellMult p * 1)) +
        Finsupp.single 1 (∑ p ∈ s, c p * (upperCellMult p * (p.1 + p.2 + 1))) := by
  simp only [upperCellTraceSizeExp, smul_add, Finsupp.smul_single, smul_eq_mul,
    Finset.sum_add_distrib, ← Finsupp.single_finsetSum, mul_one]

/-- `q^a x^b` is the monomial with exponent `(a, b)`. -/
theorem X_zero_pow_mul_X_one_pow_eq_monomial (a b : ℕ) :
    (X 0 ^ a * X 1 ^ b : MvPowerSeries (Fin 2) ℚ) =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, mul_one]

/-- The fibres of `σ ↦ (tr σ, |σ|)` on `𝒮(r)` are the families counted by the coefficients of
`∏_{i ≤ j < r} (1 - x^{wt(i, j)})⁻¹`. -/
def symmPlanePartitionsRFiberEquiv (r : ℕ) (e : Fin 2 →₀ ℕ) :
    {σ : symmPlanePartitionsR r //
        Finsupp.single 0 σ.1.trace + Finsupp.single 1 σ.1.size = e} ≃
      {c : ℕ × ℕ →₀ ℕ // c.support ⊆ upperTriangleBox r ∧
        ∑ p ∈ upperTriangleBox r, c p • upperCellTraceSizeExp p = e} :=
  let step1 : {σ : symmPlanePartitionsR r //
        Finsupp.single 0 σ.1.trace + Finsupp.single 1 σ.1.size = e} ≃
      {σ : {σ : PlanePartition // σ.IsSymmetric} // σ.1.numRows ≤ r ∧
        Finsupp.single 0 σ.1.trace + Finsupp.single 1 σ.1.size = e} :=
    { toFun := fun σ => ⟨⟨σ.1.1, σ.1.2.1⟩, σ.1.2.2, σ.2⟩
      invFun := fun σ => ⟨⟨σ.1.1, σ.1.2, σ.2.1⟩, σ.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  step1.trans <| (Equiv.subtypeEquiv (symmPlanePartitionEquivSymmMat.trans symmMatEquivUpper)
    fun σ => by
      obtain ⟨htr, hsz, hrows⟩ := trace_size_numRows_symmPlanePartitionEquivSymmMat σ r
      set A := symmPlanePartitionEquivSymmMat σ
      rw [Equiv.trans_apply, htr, hsz, hrows, forall_mem_support_rowSums_lt_iff A r,
        ← upperTriangleBox]
      refine and_congr_right fun hsupp => ?_
      rw [sum_mul_eq_sum_symmMatEquivUpper_mul A _ (fun _ => rfl) hsupp,
        sum_mul_eq_sum_symmMatEquivUpper_mul A (fun p => p.1 + p.2 + 1)
          swap_fst_add_swap_snd_add_one hsupp,
        sum_smul_upperCellTraceSizeExp]).trans <|
    Equiv.subtypeSubtypeEquivSubtype fun h p hp => (mem_filter.1 (h.1 hp)).2

/-- The product of Theorem 7.20.4 as a product over the cells `(i, j)` with `i ≤ j < r`. -/
theorem prod_inv_one_sub_eq_prod_upperTriangleBox (r : ℕ) :
    ((∏ i ∈ range r, (1 - X 0 * X 1 ^ (2 * i + 1) : MvPowerSeries (Fin 2) ℚ)⁻¹) *
        ∏ j ∈ range r, ∏ i ∈ range j,
          (1 - X 0 ^ 2 * X 1 ^ (2 * (i + j + 1)) : MvPowerSeries (Fin 2) ℚ)⁻¹) =
      ∏ p ∈ upperTriangleBox r, (1 - monomial (upperCellTraceSizeExp p) (1 : ℚ))⁻¹ := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not (upperTriangleBox r) fun p => p.1 = p.2]
  congr 1
  · have hdiag : (upperTriangleBox r).filter (fun p => p.1 = p.2) =
        (range r).image fun i => (i, i) := by
      ext ⟨a, b⟩
      simp only [upperTriangleBox, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, -⟩, -⟩, rfl⟩
        exact ⟨a, ha, rfl, rfl⟩
      · rintro ⟨i, hi, rfl, rfl⟩
        exact ⟨⟨⟨hi, hi⟩, le_rfl⟩, rfl⟩
    rw [hdiag, Finset.prod_image fun i _ j _ h => (Prod.mk.inj h).1]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_one (X 0 : MvPowerSeries (Fin 2) ℚ), X_zero_pow_mul_X_one_pow_eq_monomial]
    simp only [upperCellTraceSizeExp, upperCellMult_self]
    rw [show 1 * (i + i + 1) = 2 * i + 1 by omega]
  · rw [Finset.prod_sigma']
    refine Finset.prod_nbij' (fun x => (x.2, x.1)) (fun p => ⟨p.2, p.1⟩) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · rintro ⟨j, i⟩ h
      simp only [mem_sigma, mem_range] at h
      simp only [upperTriangleBox, mem_filter, mem_product, mem_range]
      omega
    · rintro ⟨i, j⟩ h
      simp only [upperTriangleBox, mem_filter, mem_product, mem_range] at h
      simp only [mem_sigma, mem_range]
      omega
    · rintro ⟨j, i⟩ h
      simp only [mem_sigma, mem_range] at h
      rw [X_zero_pow_mul_X_one_pow_eq_monomial]
      simp only [upperCellTraceSizeExp, upperCellMult, if_neg (show i ≠ j by omega)]

/-! ### Corollary 7.20.5 -/

/-- The cells `(i, i)` with `i < N` and `(i, j)` with `i < j` and `i + j < N`. -/
def upperCellsSumLt (N : ℕ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter fun p => p.1 = p.2 ∨ (p.1 < p.2 ∧ p.1 + p.2 < N)

/-- The exponent `mult(p) (i + j + 1)` of `x` contributed by the entry of a symmetric matrix at
the upper cell `p = (i, j)`. -/
def upperCellSizeExp (p : ℕ × ℕ) : Unit →₀ ℕ :=
  Finsupp.single () (upperCellMult p * (p.1 + p.2 + 1))

/-- The exponent `upperCellSizeExp p` is nonzero. -/
theorem upperCellSizeExp_ne_zero (p : ℕ × ℕ) : upperCellSizeExp p ≠ 0 := by
  rw [upperCellSizeExp, Ne, Finsupp.single_eq_zero]
  refine Nat.mul_ne_zero ?_ (Nat.succ_ne_zero _)
  unfold upperCellMult
  split_ifs <;> omega

/-- If `∑_p A_p (i + j + 1) = n`, the upper triangle of `A` is supported in
`upperCellsSumLt (n + 1)`. -/
theorem support_symmMatEquivUpper_subset_upperCellsSumLt
    (A : {A : ℕ × ℕ →₀ ℕ // transposeMat A = A}) {n : ℕ}
    (hn : A.1.sum (fun p v => v * (p.1 + p.2 + 1)) = n) :
    (symmMatEquivUpper A).1.support ⊆ upperCellsSumLt (n + 1) := by
  intro p hp
  have hup := (symmMatEquivUpper A).2 p hp
  have hcp := Finsupp.mem_support_iff.1 hp
  rw [symmMatEquivUpper_apply, if_pos hup] at hcp
  have hle : A.1 p * (p.1 + p.2 + 1) ≤ A.1.sum (fun q v => v * (q.1 + q.2 + 1)) :=
    Finset.single_le_sum (f := fun q => A.1 q * (q.1 + q.2 + 1)) (fun _ _ => zero_le)
      (Finsupp.mem_support_iff.2 hcp)
  rw [hn] at hle
  have : p.1 + p.2 + 1 ≤ n := le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hcp)) hle
  simp only [upperCellsSumLt, mem_filter, mem_product, mem_range]
  omega

/-- The fibres of `σ ↦ |σ|` on the symmetric plane partitions are the families counted by the
coefficients of `∏_{p ∈ upperCellsSumLt (n + 1)} (1 - x^{wt(p)})⁻¹`. -/
def symmPlanePartitionSizeFiberEquiv (n : ℕ) :
    {σ : {σ : PlanePartition // σ.IsSymmetric} //
        Finsupp.single () σ.1.size = Finsupp.single () n} ≃
      {c : ℕ × ℕ →₀ ℕ // c.support ⊆ upperCellsSumLt (n + 1) ∧
        ∑ p ∈ upperCellsSumLt (n + 1), c p • upperCellSizeExp p = Finsupp.single () n} :=
  (Equiv.subtypeEquiv (symmPlanePartitionEquivSymmMat.trans symmMatEquivUpper) fun σ => by
      obtain ⟨-, hsz, -⟩ := trace_size_numRows_symmPlanePartitionEquivSymmMat σ 0
      set A := symmPlanePartitionEquivSymmMat σ
      have hsum : ∀ s : Finset (ℕ × ℕ), ∑ p ∈ s, (symmMatEquivUpper A).1 p • upperCellSizeExp p =
          Finsupp.single () (∑ p ∈ s, (symmMatEquivUpper A).1 p *
            (upperCellMult p * (p.1 + p.2 + 1))) := fun s => by
        simp only [upperCellSizeExp, Finsupp.smul_single, smul_eq_mul, Finsupp.single_finsetSum]
      have hsingle : ∀ a : ℕ, Finsupp.single () a = Finsupp.single () n ↔ a = n := fun a =>
        (Finsupp.single_injective ()).eq_iff
      have hg := swap_fst_add_swap_snd_add_one
      rw [Equiv.trans_apply, hsz, hsum, hsingle, hsingle]
      constructor
      · intro hn
        have hsupp := support_symmMatEquivUpper_subset_upperCellsSumLt A hn
        exact ⟨hsupp, by rw [← sum_mul_eq_sum_symmMatEquivUpper_mul A _ hg hsupp, hn]⟩
      · rintro ⟨hsupp, h⟩
        rw [sum_mul_eq_sum_symmMatEquivUpper_mul A _ hg hsupp, h]).trans <|
    Equiv.subtypeSubtypeEquivSubtype fun h p hp => by
      have := h.1 hp
      simp only [upperCellsSumLt, mem_filter] at this
      omega

/-- `X^d` divides `(1 - X^d)⁻¹ - 1`. -/
theorem X_pow_dvd_inv_one_sub_X_pow_sub_one {d : ℕ} (hd : 1 ≤ d) :
    (PowerSeries.X ^ d : PowerSeries ℚ) ∣ (1 - PowerSeries.X ^ d)⁻¹ - 1 := by
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.X ^ d : PowerSeries ℚ) ≠ 0 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
    norm_num
  refine ⟨(1 - PowerSeries.X ^ d)⁻¹, ?_⟩
  linear_combination PowerSeries.inv_mul_cancel _ hc

/-- If `x ∣ a - 1` and `x ∣ b - 1`, then `x ∣ ab - 1`. -/
theorem dvd_mul_sub_one_of_dvd_sub_one {R : Type*} [CommRing R] {x a b : R} (ha : x ∣ a - 1)
    (hb : x ∣ b - 1) : x ∣ a * b - 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact dvd_add (dvd_mul_of_dvd_right hb _) ha

open PowerSeries.WithPiTopology in
/-- If `X^{i+1} ∣ fᵢ - 1` for all `i`, then the coefficient of `x^n` in `∏' i, fᵢ` is that of
`∏_{i ≤ n} fᵢ`. -/
theorem coeff_tprod_eq_coeff_prod_range_of_X_pow_dvd_sub_one {f : ℕ → PowerSeries ℚ}
    (hf : ∀ i, (PowerSeries.X ^ (i + 1) : PowerSeries ℚ) ∣ f i - 1) (n : ℕ) :
    PowerSeries.coeff n (∏' i, f i) = PowerSeries.coeff n (∏ i ∈ range (n + 1), f i) := by
  have hmul : Multipliable f := by
    simpa using multipliable_one_add_of_tendsto_order_atTop_nhds_top ℚ (f := fun i => f i - 1) (by
      rw [ENat.tendsto_nhds_top_iff_natCast_lt]
      intro m
      refine Filter.eventually_atTop.2 ⟨m, fun i hi => ?_⟩
      refine lt_of_lt_of_le ?_ (PowerSeries.nat_le_order _ (i + 1)
        (PowerSeries.X_pow_dvd_iff.1 (hf i)))
      exact_mod_cast Nat.lt_succ_of_le hi)
  have hc := ((continuous_coeff ℚ n).tendsto _).comp hmul.hasProd.tendsto_prod_nat
  have hev : ∀ k ≥ n + 1, PowerSeries.coeff n (∏ i ∈ range k, f i) =
      PowerSeries.coeff n (∏ i ∈ range (n + 1), f i) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      obtain ⟨g, hg⟩ := hf k
      rw [Finset.prod_range_succ, show f k = 1 + PowerSeries.X ^ (k + 1) * g by
        linear_combination hg, mul_add, mul_one, map_add, mul_left_comm,
        PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero, ih]
  exact tendsto_nhds_unique hc (tendsto_const_nhds.congr'
    (Filter.eventually_atTop.2 ⟨n + 1, fun k hk => (hev k hk).symm⟩))

/-- The power series `X^k` as a monomial in one variable indexed by `Unit`. -/
theorem X_pow_eq_monomial_single_unit (k : ℕ) :
    (PowerSeries.X ^ k : PowerSeries ℚ) = monomial (Finsupp.single () k) 1 := by
  rw [PowerSeries.X_pow_eq]
  rfl

/-- The `N`-th partial product of Corollary 7.20.5 as a product over `upperCellsSumLt N`. -/
theorem prod_inv_one_sub_eq_prod_upperCellsSumLt (N : ℕ) :
    ∏ i ∈ range N, ((1 - PowerSeries.X ^ (2 * i + 1) : PowerSeries ℚ)⁻¹ *
        (1 - PowerSeries.X ^ (2 * i + 2) : PowerSeries ℚ)⁻¹ ^ ((i + 1) / 2)) =
      ∏ p ∈ upperCellsSumLt N, (1 - monomial (upperCellSizeExp p) (1 : ℚ))⁻¹ := by
  classical
  rw [Finset.prod_mul_distrib,
    ← Finset.prod_filter_mul_prod_filter_not (upperCellsSumLt N) fun p => p.1 = p.2]
  congr 1
  · have hdiag : (upperCellsSumLt N).filter (fun p => p.1 = p.2) =
        (range N).image fun i => (i, i) := by
      ext ⟨a, b⟩
      simp only [upperCellsSumLt, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, -⟩, -⟩, rfl⟩
        exact ⟨a, ha, rfl, rfl⟩
      · rintro ⟨i, hi, rfl, rfl⟩
        exact ⟨⟨⟨hi, hi⟩, Or.inl rfl⟩, rfl⟩
    rw [hdiag, Finset.prod_image fun i _ j _ h => (Prod.mk.inj h).1]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [X_pow_eq_monomial_single_unit, upperCellSizeExp, upperCellMult_self,
      show 1 * (i + i + 1) = 2 * i + 1 by omega]
  · set off := (upperCellsSumLt N).filter fun p => ¬ p.1 = p.2
    rw [← Finset.prod_fiberwise_of_maps_to (s := off) (t := range N)
      (g := fun p : ℕ × ℕ => p.1 + p.2) (fun p hp => by
        simp only [off, upperCellsSumLt, mem_filter, mem_product, mem_range] at hp ⊢
        omega)]
    refine Finset.prod_congr rfl fun m hm => ?_
    have hfib : off.filter (fun p => p.1 + p.2 = m) =
        (range ((m + 1) / 2)).image fun i => (i, m - i) := by
      ext ⟨a, b⟩
      simp only [off, upperCellsSumLt, mem_filter, mem_product, mem_range, mem_image,
        Prod.mk.injEq] at hm ⊢
      constructor
      · rintro ⟨⟨⟨⟨ha, hb⟩, h⟩, hne⟩, rfl⟩
        exact ⟨a, by omega, rfl, by omega⟩
      · rintro ⟨i, hi, rfl, rfl⟩
        omega
    rw [Finset.prod_congr rfl fun p hp => by
      rw [upperCellSizeExp, upperCellMult, if_neg (mem_filter.1 (mem_filter.1 hp).1).2,
        (mem_filter.1 hp).2, ← X_pow_eq_monomial_single_unit,
        show 2 * (m + 1) = 2 * m + 2 by ring], Finset.prod_const, hfib,
      Finset.card_image_of_injective _ fun i j h => (Prod.mk.inj h).1, card_range]

end Infrastructure

end

end EnumerativeCombinatorics
