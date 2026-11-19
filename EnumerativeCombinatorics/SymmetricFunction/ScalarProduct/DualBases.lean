/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial
public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.Kernel
public import EnumerativeCombinatorics.SymmetricFunction.Omega.Involution
public import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct.Gram

/-!
# Dual bases and the Cauchy kernel

Lemma 7.9.2 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 307: two families
`u, v` which are, in every degree `n`, bases of `Λⁿ_R` are dual for the scalar product if and only
if `∑_{λ ⊢ n} u_λ(x) v_λ(y)` is the degree-`2n` part of the Cauchy kernel `∏_{i,j} (1 - x_i y_j)⁻¹`
for every `n`.

## Main results

* `EnumerativeCombinatorics.homogeneousComponent_cauchyKernel`: the degree-`2n` part of the Cauchy
  kernel is `∑_{ρ ⊢ n} m_ρ(x) h_ρ(y)`.
* `sum_xVars_mul_yVars_eq_iff`: `∑_λ u_λ(x) v_λ(y) = ∑_ρ m_ρ(x) h_ρ(y)`
  if and only if `Aᵀ V = H`.

Lemma 7.9.2 itself is stated and proved in
`EnumerativeCombinatorics.SymmetricFunction.ScalarProduct`.

## Implementation notes

Fix `n` and let `A`, `V` and `H` be the matrices of the coefficients of `x^α` (`α ⊢ n`) in `u_λ`,
`v_λ` and `h_λ`. By definition of the scalar product, `(⟨u_λ, v_μ⟩)_{λμ} = A (Hᵀ)⁻¹ Vᵀ`. Expanding
`u_λ`, `v_λ` and `h_ρ` in the monomial basis, `∑_λ u_λ(x) v_λ(y) = ∑_ρ m_ρ(x) h_ρ(y)` if and only
if `Aᵀ V = H`. Since `H` is invertible (the `h_λ` form a basis), the two conditions are
equivalent. This is the book's argument with the matrices `A` and `Bᵀ` of the book replaced by `A`
and `(Hᵀ)⁻¹ Vᵀ`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp Finset

section ScalarProductDuality

/-! ### Coefficients of `m_λ`, `h_λ` and of homogeneous series -/

variable (R : Type*) [CommRing R]

/-- For `α, ρ ⊢ n`, the coefficient of `x^α` in `m_ρ` is `1` if `α = ρ` and `0` otherwise. -/
theorem coeff_partitionExp_monomialSymm_eq_ite_eq_comm {n : ℕ} (α ρ : n.Partition) :
    coeff (partitionExp α) (monomialSymm R ρ) = if α = ρ then 1 else 0 := by
  rw [coeff_monomialSymm, expMultiset_partitionExp]
  exact if_congr ⟨Nat.Partition.ext, fun h => h ▸ rfl⟩ rfl rfl

/-- For `ρ ⊢ n`, the coefficient of `x^d` in `m_ρ` vanishes unless `|d| = n`. -/
theorem coeff_monomialSymm_eq_zero_of_degree_ne {n : ℕ} (ρ : n.Partition) {d : ℕ →₀ ℕ}
    (hd : d.degree ≠ n) : coeff d (monomialSymm R ρ) = 0 := by
  rw [coeff_monomialSymm, if_neg]
  intro h
  exact hd (by rw [degree_eq_sum_expMultiset, h, ρ.parts_sum])

/-- Every element of `Λⁿ_R` is homogeneous of degree `n`. -/
theorem mem_homogeneousSeries_of_mem {n : ℕ} {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctionsDeg R n) : f ∈ homogeneousSeries R n :=
  (Submodule.mem_inf.mp hf).2

/-- The coefficient of `x^a` in `f ∈ Λⁿ_R` from the coefficients of the `x^α`, `α ⊢ n`. -/
theorem coeff_eq_sum_coeff_partitionExp_mul {n : ℕ} {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctionsDeg R n) (a : ℕ →₀ ℕ) :
    coeff a f = ∑ α : n.Partition, coeff (partitionExp α) f * coeff a (monomialSymm R α) := by
  conv_lhs => rw [eq_sum_coeff_partitionExp_smul_monomialSymm R hf]
  simp only [map_sum, map_smul, smul_eq_mul]

/-! ### The transition matrix of the `h_λ` -/

/-- The matrix `H = ([x^α] h_λ)_{λ, α ⊢ n}`. -/
noncomputable abbrev hTransition (n : ℕ) : Matrix n.Partition n.Partition R :=
  monomialTransition R fun μ : n.Partition => hsymmPartFun R μ

/-- The matrix `H = ([x^α] h_λ)_{λ, α ⊢ n}` has a unit determinant. -/
theorem isUnit_det_hTransition (n : ℕ) : IsUnit (hTransition R n).det := by
  obtain ⟨b, hb⟩ := exists_basis_hsymmPartFun R n
  let C : Matrix n.Partition n.Partition R := Matrix.of fun ρ ν =>
    b.repr ⟨monomialSymm R ρ, monomialSymm_mem_symmetricFunctionsDeg R ρ⟩ ν
  refine Matrix.isUnit_det_of_left_inverse (B := C) ?_
  ext ρ α
  have hsum := congrArg (fun g : symmetricFunctionsDeg R n => coeff (partitionExp α)
    (g : MvPowerSeries ℕ R))
    (b.sum_repr ⟨monomialSymm R ρ, monomialSymm_mem_symmetricFunctionsDeg R ρ⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, hb, map_sum, map_smul, smul_eq_mul] at hsum
  rw [Matrix.mul_apply, Matrix.one_apply]
  convert hsum using 1
  · rfl
  rw [coeff_partitionExp_monomialSymm_eq_ite_eq_comm]
  exact if_congr eq_comm rfl rfl

/-! ### The scalar product in degree `n` -/

/-- For `f` homogeneous of degree `n`, the scalar product `hallInner R f g` equals
`hallInnerDeg R n f g`. -/
theorem hallInner_eq_hallInnerDeg_of_mem_homogeneousSeries {n : ℕ} {f : MvPowerSeries ℕ R}
    (hf : f ∈ homogeneousSeries R n) (g : MvPowerSeries ℕ R) :
    hallInner R f g = hallInnerDeg R n f g := by
  refine finsum_eq_single _ n fun m hm => ?_
  rw [hallInnerDeg_eq_sum_inv_hallGram_mul]
  refine Finset.sum_eq_zero fun lam _ => Finset.sum_eq_zero fun μ _ => ?_
  rw [coeff_eq_zero_of_mem_homogeneousSeries R hf (by rw [degree_partitionExp]; exact hm),
    zero_mul, mul_zero]

/-- `(⟨u_λ, v_μ⟩)_{λ μ} = A (Hᵀ)⁻¹ Vᵀ` for families `u`, `v` of `Λⁿ_R`. -/
theorem hallInner_eq_mul_apply {n : ℕ} (u v : n.Partition → MvPowerSeries ℕ R)
    (hu : ∀ lam, u lam ∈ symmetricFunctionsDeg R n) (lam μ : n.Partition) :
    hallInner R (u lam) (v μ) = (monomialTransition R u * (hTransition R n).transpose⁻¹ *
      (monomialTransition R v).transpose) lam μ := by
  rw [hallInner_eq_hallInnerDeg_of_mem_homogeneousSeries R
      (mem_homogeneousSeries_of_mem R (hu lam)), hallInnerDeg_eq_sum_inv_hallGram_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, hallGram, monomialTransition]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  ring

/-- If `H` is invertible, then `A (Hᵀ)⁻¹ Vᵀ = 1` if and only if `Aᵀ V = H`. -/
theorem mul_transpose_inv_mul_transpose_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A V H : Matrix ι ι R} (hH : IsUnit H.det) :
    A * H.transpose⁻¹ * V.transpose = 1 ↔ A.transpose * V = H := by
  rw [← Matrix.transpose_nonsing_inv]
  constructor
  · intro h
    have h1 : V * (H⁻¹ * A.transpose) = 1 := by
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose h
    have h2 : H⁻¹ * (A.transpose * V) = 1 := by
      rw [← Matrix.mul_assoc]
      exact mul_eq_one_comm.mp h1
    calc A.transpose * V = H * (H⁻¹ * (A.transpose * V)) := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hH, Matrix.one_mul]
      _ = H := by rw [h2, Matrix.mul_one]
  · intro h
    have h2 : H⁻¹ * A.transpose * V = 1 := by
      rw [Matrix.mul_assoc, h, Matrix.nonsing_inv_mul _ hH]
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using
      congrArg Matrix.transpose (mul_eq_one_comm.mp h2)

/-! ### Series in two alphabets -/

/-- The exponent vector in two alphabets with `x`-part `a` and `y`-part `b` is the sum of the
images of `a` and `b` under `Sum.inl` and `Sum.inr`. -/
theorem sumFinsuppEquivProdFinsupp_symm_eq_add (a b : ℕ →₀ ℕ) :
    sumFinsuppEquivProdFinsupp.symm (a, b) = a.mapDomain Sum.inl + b.mapDomain Sum.inr := by
  ext x
  rcases x with i | i
  · rw [sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.add_apply,
      Finsupp.mapDomain_apply Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
  · rw [sumFinsuppEquivProdFinsupp_symm_inr, Finsupp.add_apply,
      Finsupp.mapDomain_apply Sum.inr_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]

/-- The exponent vector with `x`-part `a` and `y`-part `b` has degree `|a| + |b|`. -/
theorem degree_sumFinsuppEquivProdFinsupp_symm (a b : ℕ →₀ ℕ) :
    (sumFinsuppEquivProdFinsupp.symm (a, b)).degree = a.degree + b.degree := by
  rw [sumFinsuppEquivProdFinsupp_symm_eq_add, map_add, Finsupp.degree_mapDomain,
    Finsupp.degree_mapDomain]

/-- The coefficient of `x^a y^b` in `∑_{i ∈ s} f_i(x) g_i(y)` is
`∑_{i ∈ s} [x^a] f_i · [x^b] g_i`. -/
theorem coeff_sum_xVars_mul_yVars {ι : Type*} (s : Finset ι) (f g : ι → MvPowerSeries ℕ R)
    (a b : ℕ →₀ ℕ) :
    coeff (sumFinsuppEquivProdFinsupp.symm (a, b)) (∑ i ∈ s, xVars R (f i) * yVars R (g i)) =
      ∑ i ∈ s, coeff a (f i) * coeff b (g i) := by
  simp only [map_sum, coeff_xVars_mul_yVars, Equiv.apply_symm_apply]

/-- The coefficient of `x^a y^b` in the Cauchy kernel `∏_{i,j} (1 - x_i y_j)⁻¹` is
`natMatrixCount a b`. -/
theorem coeff_cauchyKernel (a b : ℕ →₀ ℕ) :
    coeff (sumFinsuppEquivProdFinsupp.symm (a, b)) (cauchyKernel R) = (natMatrixCount a b : R) := by
  change (natMatrixCount (sumFinsuppEquivProdFinsupp (sumFinsuppEquivProdFinsupp.symm (a, b))).1
    (sumFinsuppEquivProdFinsupp (sumFinsuppEquivProdFinsupp.symm (a, b))).2 : R) = _
  rw [Equiv.apply_symm_apply]

end ScalarProductDuality

variable (R : Type*) [CommRing R]

/-- The degree-`2n` part of the Cauchy kernel `∏_{i,j} (1 - x_i y_j)⁻¹` is
`∑_{ρ ⊢ n} m_ρ(x) h_ρ(y)` ((7.10), p. 296, in degree `2n`). -/
theorem homogeneousComponent_cauchyKernel (n : ℕ) :
    homogeneousComponent (2 * n) (cauchyKernel R) =
      ∑ ρ : n.Partition, xVars R (monomialSymm R ρ) * yVars R (hsymmPartFun R ρ) := by
  ext d
  obtain ⟨⟨a, b⟩, rfl⟩ := sumFinsuppEquivProdFinsupp.symm.surjective d
  rw [coeff_homogeneousComponent, degree_sumFinsuppEquivProdFinsupp_symm,
    coeff_sum_xVars_mul_yVars, coeff_cauchyKernel]
  by_cases hab : a.degree = n ∧ b.degree = n
  · obtain ⟨ha, hb⟩ := hab
    rw [if_pos (by omega), Finset.sum_eq_single (partitionOfExp a ha)]
    · have hpa : expMultiset a = (partitionOfExp a ha).parts := rfl
      rw [coeff_monomialSymm, if_pos hpa, one_mul, coeff_hsymmPartFun R _ b hb,
        natMatrixCount_eq_of_expMultiset_eq_parts (l := partitionOfExp a ha)
          (μ := partitionOfExp b hb) rfl rfl,
        natMatrixCount_eq_of_expMultiset_eq_parts (l := partitionOfExp a ha)
          (μ := partitionOfExp b hb) (expMultiset_partitionExp _) rfl]
    · intro ρ _ hρ
      rw [coeff_monomialSymm, if_neg, zero_mul]
      intro h
      exact hρ (Nat.Partition.ext h.symm)
    · simp
  · rw [Finset.sum_eq_zero]
    · split_ifs with h
      · rw [natMatrixCount_eq_zero_of_degree_ne (by omega), Nat.cast_zero]
      · rfl
    · intro ρ _
      by_cases ha : a.degree = n
      · rw [coeff_eq_zero_of_mem_homogeneousSeries R (mem_homogeneousSeries_of_mem R
          (hsymmPartFun_mem_symmetricFunctionsDeg R ρ)) (by tauto), mul_zero]
      · rw [coeff_monomialSymm_eq_zero_of_degree_ne R ρ ha, zero_mul]

section ScalarProductDuality

/-- For families `u`, `v` of `Λⁿ_R`, `∑_λ u_λ(x) v_λ(y) = ∑_ρ m_ρ(x) h_ρ(y)` if and only if
`Aᵀ V = H`, where `A`, `V`, `H` are the transition matrices of `u`, `v` and the `h_λ` to the
`m_λ`. -/
theorem sum_xVars_mul_yVars_eq_iff {n : ℕ} (u v : n.Partition → MvPowerSeries ℕ R)
    (hu : ∀ lam, u lam ∈ symmetricFunctionsDeg R n)
    (hv : ∀ lam, v lam ∈ symmetricFunctionsDeg R n) :
    ∑ lam, xVars R (u lam) * yVars R (v lam) =
        ∑ ρ : n.Partition, xVars R (monomialSymm R ρ) * yVars R (hsymmPartFun R ρ) ↔
      (monomialTransition R u).transpose * monomialTransition R v = hTransition R n := by
  constructor
  · intro h
    ext α β
    have hc := congrArg (coeff (sumFinsuppEquivProdFinsupp.symm (partitionExp α, partitionExp β))) h
    rw [coeff_sum_xVars_mul_yVars, coeff_sum_xVars_mul_yVars] at hc
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, monomialTransition]
    rw [hc, Finset.sum_eq_single α]
    · rw [coeff_partitionExp_monomialSymm_eq_ite_eq_comm, if_pos rfl, one_mul]
    · intro ρ _ hρ
      rw [coeff_partitionExp_monomialSymm_eq_ite_eq_comm, if_neg (Ne.symm hρ), zero_mul]
    · simp
  · intro h
    have hH : ∀ ρ β : n.Partition, coeff (partitionExp β) (hsymmPartFun R ρ) =
        ∑ lam, coeff (partitionExp ρ) (u lam) * coeff (partitionExp β) (v lam) := by
      intro ρ β
      have := congrFun (congrFun h ρ) β
      rw [Matrix.mul_apply] at this
      exact this.symm
    ext d
    obtain ⟨⟨a, b⟩, rfl⟩ := sumFinsuppEquivProdFinsupp.symm.surjective d
    rw [coeff_sum_xVars_mul_yVars, coeff_sum_xVars_mul_yVars]
    simp_rw [coeff_eq_sum_coeff_partitionExp_mul R (hu _) a,
      coeff_eq_sum_coeff_partitionExp_mul R (hv _) b,
      coeff_eq_sum_coeff_partitionExp_mul R (hsymmPartFun_mem_symmetricFunctionsDeg R _) b, hH,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun lam _ => ?_
    ring

/-- The `u_λ` of a family of bases of the `Λⁿ_R` lie in `Λⁿ_R`. -/
theorem mem_symmetricFunctionsDeg_of_basis {u : ∀ n : ℕ, n.Partition → MvPowerSeries ℕ R}
    (hu : ∀ n, ∃ b : Module.Basis n.Partition R (symmetricFunctionsDeg R n),
      ∀ lam, (b lam : MvPowerSeries ℕ R) = u n lam) (n : ℕ) (lam : n.Partition) :
    u n lam ∈ symmetricFunctionsDeg R n := by
  obtain ⟨b, hb⟩ := hu n
  rw [← hb]
  exact (b lam).2

end ScalarProductDuality

end EnumerativeCombinatorics
