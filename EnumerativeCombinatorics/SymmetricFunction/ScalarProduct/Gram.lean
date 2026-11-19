/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial
public import EnumerativeCombinatorics.SymmetricFunction.Omega.Involution

/-!
# Basic properties of the scalar product

Section 7.9 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 306. The scalar
product `⟨f, g⟩ = ∑ₙ ∑_{λ, μ ⊢ n} [x^λ]f · (N⁻¹)_{λμ} · [x^μ]g` (`hallInner`), where `N` is the
matrix `N_{λμ} = [x^λ] h_μ` (`hallGram`), has the following properties.

## Main results

* `hallInnerDeg_monomialSymm_hsymmPartFun_self`: (7.30) in one degree;
* `hallInner_eq_sum_range`: `⟨f, g⟩` is a finite sum when `f` has bounded
  degree, which gives the bilinearity of `⟨ , ⟩` on `Λ_R`;
* `hallInner_comm_aux`: Proposition 7.9.1, `⟨ , ⟩` is symmetric.

(7.30), the bilinearity, the grading and Proposition 7.9.1 are stated and proved in
`EnumerativeCombinatorics.SymmetricFunction.ScalarProduct`.

## Implementation notes

The matrix `N` is invertible over every commutative ring: it is the change-of-basis matrix from
the basis `(m_λ)` to the basis `(h_λ)` of `Λⁿ_R`. It is symmetric (`N_{λμ} = N_{μλ}`), so `N⁻¹` is
symmetric, which gives the symmetry of `⟨ , ⟩` on all power series.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

section ScalarProductBasic

/-! ### The monomial `x^λ` -/

/-- `[x^κ] m_λ = δ_{κλ}` for partitions `κ, λ` of possibly different sizes. -/
theorem coeff_partitionExp_monomialSymm_par (R : Type*) [CommRing R] {k n : ℕ} (κ : k.Partition)
    (l : n.Partition) :
    coeff (partitionExp κ) (monomialSymm R l) =
      if (⟨k, κ⟩ : Par) = ⟨n, l⟩ then 1 else 0 := by
  classical
  change (if expMultiset (partitionExp κ) = l.parts then (1 : R) else 0) = _
  rw [expMultiset_partitionExp]
  congr 1
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · obtain rfl : k = n := by rw [← κ.parts_sum, ← l.parts_sum, h]
    rw [Nat.Partition.ext h]
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
    rw [eq_of_heq h]

/-- A homogeneous series of degree `m` has no monomial of degree other than `m`. -/
theorem coeff_eq_zero_of_mem_symmetricFunctionsDeg {R : Type*} [CommRing R] {m : ℕ}
    {f : MvPowerSeries ℕ R} (hf : f ∈ symmetricFunctionsDeg R m) {d : ℕ →₀ ℕ}
    (hd : d.degree ≠ m) : coeff d f = 0 := by
  have h : f = homogeneousComponent m f := LinearMap.mem_eqLocus.mp hf.2
  rw [h, coeff_homogeneousComponent, if_neg hd]

variable (R : Type*) [CommRing R]

/-! ### The degree parts -/

/-- The degree-`n` part of the scalar product is `∑_{λ, μ ⊢ n} (N⁻¹)_{λμ} · [x^λ]f · [x^μ]g`. -/
theorem hallInnerDeg_eq_sum_inv_hallGram_mul (n : ℕ) (f g : MvPowerSeries ℕ R) :
    hallInnerDeg R n f g = ∑ l : n.Partition, ∑ μ : n.Partition,
      (hallGram R n)⁻¹ l μ * (coeff (partitionExp l) f * coeff (partitionExp μ) g) := by
  simp [hallInnerDeg]

/-- The degree-`n` part of `⟨f, g⟩` vanishes when `[x^κ]f = 0` for every `κ ⊢ n`. -/
theorem hallInnerDeg_eq_zero_of_left {n : ℕ} {f : MvPowerSeries ℕ R}
    (hf : ∀ κ : n.Partition, coeff (partitionExp κ) f = 0) (g : MvPowerSeries ℕ R) :
    hallInnerDeg R n f g = 0 := by
  simp [hallInnerDeg_eq_sum_inv_hallGram_mul, hf]

/-- The degree-`n` part of `⟨f, g⟩` vanishes when `[x^κ]g = 0` for every `κ ⊢ n`. -/
theorem hallInnerDeg_eq_zero_of_right {n : ℕ} (f : MvPowerSeries ℕ R) {g : MvPowerSeries ℕ R}
    (hg : ∀ κ : n.Partition, coeff (partitionExp κ) g = 0) :
    hallInnerDeg R n f g = 0 := by
  simp [hallInnerDeg_eq_sum_inv_hallGram_mul, hg]

/-! ### The matrix `N` -/

/-- `N_{λμ} = [x^λ] h_μ`. -/
theorem hallGram_apply (n : ℕ) (l μ : n.Partition) :
    hallGram R n l μ = coeff (partitionExp l) (hsymmPartFun R μ) :=
  rfl

/-- `N_{λμ} = N_{μλ}`. -/
theorem hallGram_transpose (n : ℕ) : (hallGram R n).transpose = hallGram R n := by
  ext l μ
  rw [Matrix.transpose_apply, hallGram_apply, hallGram_apply,
    coeff_hsymmPartFun R l _ (degree_partitionExp μ),
    coeff_hsymmPartFun R μ _ (degree_partitionExp l), natMatrixCount_partitionExp_comm]

/-- The inverse matrix `N⁻¹` is symmetric: `(N⁻¹)_{λμ} = (N⁻¹)_{μλ}`. -/
theorem inv_hallGram_apply_comm (n : ℕ) (l μ : n.Partition) :
    (hallGram R n)⁻¹ l μ = (hallGram R n)⁻¹ μ l := by
  conv_lhs => rw [← hallGram_transpose]
  rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]

/-! ### Symmetry -/

/-- The degree-`n` part of the scalar product is symmetric. -/
theorem hallInnerDeg_comm (n : ℕ) (f g : MvPowerSeries ℕ R) :
    hallInnerDeg R n f g = hallInnerDeg R n g f := by
  rw [hallInnerDeg_eq_sum_inv_hallGram_mul, hallInnerDeg_eq_sum_inv_hallGram_mul,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun l _ => ?_
  rw [inv_hallGram_apply_comm, mul_comm (coeff _ f)]

/-! ### `⟨m_λ, h_μ⟩` -/

/-- For `λ, μ ⊢ n`, the degree-`n` part of `⟨m_λ, h_μ⟩` is `δ_{λμ}`. -/
theorem hallInnerDeg_monomialSymm_hsymmPartFun_self {n : ℕ} (l μ : n.Partition) :
    hallInnerDeg R n (monomialSymm R l) (hsymmPartFun R μ) = if l = μ then 1 else 0 := by
  rw [hallInnerDeg_eq_sum_inv_hallGram_mul, Finset.sum_eq_single l]
  · rw [coeff_partitionExp_monomialSymm_par, if_pos rfl]
    simp only [one_mul, ← hallGram_apply]
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_det_hallGram R n),
      Matrix.one_apply]
  · intro κ _ hκ
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [coeff_partitionExp_monomialSymm_par, if_neg, zero_mul, mul_zero]
    intro h
    exact hκ (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  · simp

/-- For `λ ⊢ n` and `k ≠ n`, the degree-`k` part of `⟨m_λ, g⟩` vanishes. -/
theorem hallInnerDeg_monomialSymm_eq_zero {k n : ℕ} (hkn : k ≠ n) (l : n.Partition)
    (g : MvPowerSeries ℕ R) : hallInnerDeg R k (monomialSymm R l) g = 0 := by
  refine hallInnerDeg_eq_zero_of_left R (fun κ => ?_) g
  rw [coeff_partitionExp_monomialSymm_par, if_neg fun h => hkn (congrArg Sigma.fst h)]

/-- For `μ ⊢ n` and `k ≠ n`, the degree-`k` part of `⟨f, h_μ⟩` vanishes. -/
theorem hallInnerDeg_hsymmPartFun_eq_zero {k n : ℕ} (hkn : k ≠ n) (f : MvPowerSeries ℕ R)
    (μ : n.Partition) : hallInnerDeg R k f (hsymmPartFun R μ) = 0 :=
  hallInnerDeg_eq_zero_of_right R f fun κ =>
    coeff_eq_zero_of_mem_symmetricFunctionsDeg (hsymmPartFun_mem_symmetricFunctionsDeg R μ)
      (by rwa [degree_partitionExp])

/-! ### Degree bounds -/

/-- If `f` has degree at most `N` and `N < k`, the degree-`k` part of `⟨f, g⟩` vanishes. -/
theorem hallInnerDeg_eq_zero_of_degreeLE {N k : ℕ} {f : MvPowerSeries ℕ R}
    (hf : DegreeLE R N f) (hk : N < k) (g : MvPowerSeries ℕ R) : hallInnerDeg R k f g = 0 :=
  hallInnerDeg_eq_zero_of_left R (fun κ => hf _ (by rwa [degree_partitionExp])) g

/-- If `f` has degree at most `N`, then `⟨f, g⟩` is the sum of its degree-`k` parts for `k ≤ N`. -/
theorem hallInner_eq_sum_range {N : ℕ} {f : MvPowerSeries ℕ R} (hf : DegreeLE R N f)
    (g : MvPowerSeries ℕ R) : hallInner R f g = ∑ k ∈ range (N + 1), hallInnerDeg R k f g := by
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Function.mem_support] at hk
  rw [coe_range, Set.mem_Iio]
  by_contra h
  exact hk (hallInnerDeg_eq_zero_of_degreeLE R hf (by omega) g)

/-- A series of degree at most `N` has degree at most `M` for every `M ≥ N`. -/
theorem degreeLE_mono {N M : ℕ} {f : MvPowerSeries ℕ R} (hf : DegreeLE R N f) (h : N ≤ M) :
    DegreeLE R M f := fun d hd => hf d (lt_of_le_of_lt h hd)

/-- Every symmetric function has bounded degree. -/
theorem exists_degreeLE (f : symmetricFunctions R) : ∃ N, DegreeLE R N (f : MvPowerSeries ℕ R) :=
  f.2.2

end ScalarProductBasic

variable (R : Type*) [CommRing R]

/-- **Proposition 7.9.1.** The scalar product is symmetric (indeed on all power series). -/
theorem hallInner_comm_aux {f g : MvPowerSeries ℕ R} (_hf : f ∈ symmetricFunctions R)
    (_hg : g ∈ symmetricFunctions R) :
    hallInner R f g = hallInner R g f :=
  finsum_congr fun n => hallInnerDeg_comm R n f g

end EnumerativeCombinatorics
