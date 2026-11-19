/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Algebraic power series and algebraic Laurent series

The facts about algebraic series of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
pp. 159-161, relating Definition 6.1.1 (`IsAlgebraicSeries`, `algebraicDegree`) to algebraicity
over the field `K(x)` of rational functions inside the field `K((x))` of Laurent series:

* the degree of an algebraic power series is its degree over `K(x)`, the dimension of
  `K(x, η)` (p. 160);
* a power series is algebraic if and only if its image in `K((x))` is algebraic over `K(x)`, so
  that `K_alg[[x]] = K_alg((x)) ∩ K[[x]]` (6.4), and the same for Laurent series (p. 161);
* `K_alg[[x]]` is a `K`-subalgebra of `K[[x]]` containing `K(x) ∩ K[[x]]`; in particular rational
  power series are algebraic (p. 161).

Power series are embedded in `K((x))` by the coercion `HahnSeries.ofPowerSeries ℤ K`, and `K(x)` in
`K((x))` by the scoped algebra `RatFunc.liftAlgebra` (`open scoped RatFunc`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

/-! ### Algebraic power series (Section 6.1) -/

section Algebraic

variable {K : Type*} [Field K]

/-- Definition 6.1.1 unfolded: a nonzero `P ∈ K[x][y]` with `P(x, η) = 0`. -/
theorem isAlgebraicSeries_iff (η : K⟦X⟧) :
    IsAlgebraicSeries η ↔ ∃ P : K[X][X], P ≠ 0 ∧ aeval η P = 0 :=
  Iff.rfl

end Algebraic

end EnumerativeCombinatorics

/-!
## Algebraic generating functions: definitions

The objects of Section 6.1 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999) —
the ring `K_alg[[x]]` of algebraic power series (p. 159), the field `K^fra((x))` of fractional
(Puiseux) series (p. 161) with its embeddings, the rescaling and the conjugates of a root
(pp. 162-163), and the evaluation `f(1, …, 1)` of Laurent series in several variables
(pp. 167-168) — are in `EnumerativeCombinatorics.Definitions`; this section adds the scalar
tower `K(x) ⊆ K((x)) ⊆ K^fra((x))`.

Laurent series are Mathlib's `LaurentSeries K`, rational functions `RatFunc K`; the algebra
`K(x) → K((x))` is the scoped instance `RatFunc.liftAlgebra` (`open scoped RatFunc`).
-/

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

open scoped RatFunc

variable (K : Type*) [Field K]

/-- The algebras `K(x) → K((x)) → K^fra((x))` form a scalar tower. -/
instance instIsScalarTowerRatFuncLaurentSeriesPuiseuxSeries :
    IsScalarTower (RatFunc K) (LaurentSeries K) (PuiseuxSeries K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

open scoped RatFunc

variable {K : Type*} [Field K]

/-- The constant series `1` is algebraic. -/
@[enumerative_combinatorics "lem_6_1_p159_algebraic_witness"]
theorem isAlgebraicSeries_one : IsAlgebraicSeries (1 : K⟦X⟧) :=
  isAlgebraic_one

/-- The embedding `K[[x]] → K((x))` as a homomorphism of `K[x]`-algebras. -/
noncomputable def ofPowerSeriesPolyAlgHom : K⟦X⟧ →ₐ[K[X]] LaurentSeries K :=
  { HahnSeries.ofPowerSeries ℤ K with commutes' := fun _ => rfl }

/-- `ofPowerSeriesPolyAlgHom η` is the image of `η` in `K((x))`. -/
theorem ofPowerSeriesPolyAlgHom_apply (η : K⟦X⟧) :
    ofPowerSeriesPolyAlgHom η = HahnSeries.ofPowerSeries ℤ K η :=
  rfl

/-- A power series is algebraic over `K[x]` if and only if its image in `K((x))` is. -/
theorem isAlgebraic_polynomial_coe_iff (η : K⟦X⟧) :
    IsAlgebraic K[X] (HahnSeries.ofPowerSeries ℤ K η) ↔ IsAlgebraic K[X] η :=
  isAlgebraic_algHom_iff (ofPowerSeriesPolyAlgHom (K := K)) HahnSeries.ofPowerSeries_injective
    (a := η)

/-- Evaluating a polynomial `P` over `K[x]` at the image of `η` in `K((x))` gives the image of
`P(η)`. -/
theorem aeval_coe_laurentSeries (η : K⟦X⟧) (P : K[X][X]) :
    aeval (HahnSeries.ofPowerSeries ℤ K η) P = HahnSeries.ofPowerSeries ℤ K (aeval η P) :=
  Polynomial.aeval_algHom_apply (ofPowerSeriesPolyAlgHom (K := K)) η P

/-- A power series `η ∈ K[[x]]` lies in `K_alg[[x]] = K_alg((x)) ∩ K[[x]]` if and only if it is
algebraic in the sense of Definition 6.1.1, i.e. `η` is algebraic (Definition 6.1.1) if and only if
it is algebraic over `K(x)` (p. 161, (6.4)). -/
@[enumerative_combinatorics "lem_6_1_p161_alg_iff_ratfunc_a"]
theorem mem_algebraicSeries_iff (η : K⟦X⟧) : η ∈ algebraicSeries K ↔ IsAlgebraicSeries η := by
  change HahnSeries.ofPowerSeries ℤ K η ∈ algebraicClosure (RatFunc K) (LaurentSeries K) ↔ _
  rw [mem_algebraicClosure_iff, ← IsFractionRing.isAlgebraic_iff K[X] (RatFunc K),
    isAlgebraic_polynomial_coe_iff]
  rfl

/-- A Laurent series `η ∈ K((x))` satisfies a nontrivial polynomial equation with coefficients in
`K[x]` if and only if it is algebraic over `K(x)` (p. 161, "The same is true for `η ∈ K((x))`"). -/
@[enumerative_combinatorics "lem_6_1_p161_alg_iff_ratfunc_b"]
theorem isAlgebraic_polynomial_iff_ratFunc (η : LaurentSeries K) :
    IsAlgebraic K[X] η ↔ IsAlgebraic (RatFunc K) η :=
  IsFractionRing.isAlgebraic_iff K[X] (RatFunc K) (LaurentSeries K)

/-- The degree of an algebraic power series `η` (Definition 6.1.1) is its degree `deg_{K(x)} η`
over `K(x)`, the degree of the minimal polynomial of `η` over `K(x)`, and it is also the dimension
of the field `K(x, η)` as a `K(x)`-vector space (p. 160). -/
@[enumerative_combinatorics "lem_6_1_p160_degree_eq_finrank"]
theorem algebraicDegree_eq_finrank {η : K⟦X⟧} (h : IsAlgebraicSeries η) :
    algebraicDegree η = (minpoly (RatFunc K) (η : LaurentSeries K)).natDegree ∧
      algebraicDegree η =
        Module.finrank (RatFunc K)
          (IntermediateField.adjoin (RatFunc K) {(η : LaurentSeries K)}) := by
  have halg : IsAlgebraic (RatFunc K) (HahnSeries.ofPowerSeries ℤ K η) :=
    (isAlgebraic_polynomial_iff_ratFunc _).1 ((isAlgebraic_polynomial_coe_iff η).2 h)
  have hint := halg.isIntegral
  suffices key : algebraicDegree η =
      (minpoly (RatFunc K) (HahnSeries.ofPowerSeries ℤ K η)).natDegree by
    exact ⟨key, key.trans (IntermediateField.adjoin.finrank hint).symm⟩
  set μ := minpoly (RatFunc K) (HahnSeries.ofPowerSeries ℤ K η)
  set P := IsLocalization.integerNormalization (nonZeroDivisors K[X]) μ with hP
  have hmem : μ.natDegree ∈
      {d : ℕ | 0 < d ∧ ∃ P : K[X][X], P ≠ 0 ∧ P.natDegree ≤ d ∧ aeval η P = 0} := by
    refine ⟨minpoly.natDegree_pos hint, P, ?_, ?_, ?_⟩
    · rw [hP, Ne, IsLocalization.integerNormalization_eq_zero_iff le_rfl]
      exact minpoly.ne_zero hint
    · obtain ⟨b, -, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) μ
      rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective K[X] (RatFunc K)),
        hP, hb]
      exact Polynomial.natDegree_smul_le _ _
    · have h0 : aeval (HahnSeries.ofPowerSeries ℤ K η) P = 0 :=
        IsLocalization.integerNormalization_aeval_eq_zero _ μ (minpoly.aeval _ _)
      rw [aeval_coe_laurentSeries] at h0
      exact HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero])
  refine le_antisymm (csInf_le' hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro d ⟨-, Q, hQ, hQd, hQη⟩
  have hQ' : Q.map (algebraMap K[X] (RatFunc K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective K[X] (RatFunc K))).2 hQ
  calc μ.natDegree ≤ (Q.map (algebraMap K[X] (RatFunc K))).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ (by
          rw [Polynomial.aeval_map_algebraMap, aeval_coe_laurentSeries, hQη, map_zero])) hQ'
    _ = Q.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective K[X] (RatFunc K)) Q
    _ ≤ d := hQd

/-- `K_alg[[x]]` is a `K`-subalgebra of `K[[x]]`: besides being a subring of `K[[x]]`, it contains
the constants `K` (p. 161; p. 166, "a subalgebra"). -/
@[enumerative_combinatorics "lem_6_1_p161_alg_series_subalgebra"]
theorem algebraMap_mem_algebraicSeries (a : K) : algebraMap K K⟦X⟧ a ∈ algebraicSeries K := by
  rw [mem_algebraicSeries_iff, show algebraMap K K⟦X⟧ a = algebraMap K[X] K⟦X⟧ (Polynomial.C a) by
    simp [PowerSeries.algebraMap_apply', Polynomial.coe_C]]
  exact isAlgebraic_algebraMap _

/-- `K_alg[[x]]` contains `K(x) ∩ K[[x]]`: a power series that is the expansion of a rational
function `r ∈ K(x)` is an algebraic power series (p. 161). -/
@[enumerative_combinatorics "lem_6_1_p161_ratfunc_inter_subset"]
theorem mem_algebraicSeries_of_isExpansion {η : K⟦X⟧} {r : RatFunc K} (h : IsExpansion η r) :
    η ∈ algebraicSeries K := by
  change HahnSeries.ofPowerSeries ℤ K η ∈ algebraicClosure (RatFunc K) (LaurentSeries K)
  rw [mem_algebraicClosure_iff,
    show HahnSeries.ofPowerSeries ℤ K η = algebraMap (RatFunc K) (LaurentSeries K) r from h]
  exact isAlgebraic_algebraMap r

/-- A rational power series `P/Q`, `P, Q ∈ K[x]`, `Q(0) ≠ 0`, is algebraic (p. 161; the bottom
edge of the hierarchy (6.1)). -/
@[enumerative_combinatorics "lem_6_1_p161_rational_isAlgebraic"]
theorem IsRationalSeries.isAlgebraicSeries {η : K⟦X⟧} (h : IsRationalSeries η) :
    IsAlgebraicSeries η := by
  obtain ⟨P, Q, hQ, hPQ⟩ := h
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hQ
  refine ⟨Polynomial.C Q * Polynomial.X - Polynomial.C P, fun h0 => hQ0 ?_, ?_⟩
  · simpa using congrArg (fun p => Polynomial.coeff p 1) h0
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change (Q : K⟦X⟧) * η - (P : K⟦X⟧) = 0
    rw [mul_comm, hPQ, sub_self]

/-! ### Derivatives and intermediate fields of `K((x)) / K(x)` -/

/-- The image in `K((x))` of a polynomial `p ∈ K[x] ⊆ K[[x]]` is the image of `p ∈ K(x)`. -/
theorem ofPowerSeries_algebraMap (p : K[X]) :
    ((algebraMap K[X] K⟦X⟧ p : K⟦X⟧) : LaurentSeries K) =
      algebraMap (RatFunc K) (LaurentSeries K) (algebraMap K[X] (RatFunc K) p) :=
  RatFunc.coe_coe p

/-- If `u ∈ K[[x]]` lies in an intermediate field `S` of `K((x)) / K(x)`, then so does `Q(x, u)`
for every `Q ∈ K[x][y]`. -/
theorem ofPowerSeries_aeval_mem {u : K⟦X⟧} {S : IntermediateField (RatFunc K) (LaurentSeries K)}
    (hu : (u : LaurentSeries K) ∈ S) (Q : K[X][X]) :
    ((aeval u Q : K⟦X⟧) : LaurentSeries K) ∈ S := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n a =>
    simp only [aeval_monomial, map_mul, map_pow, ofPowerSeries_algebraMap]
    exact mul_mem (S.algebraMap_mem _) (pow_mem hu _)

/-- The chain rule for `Q(x, u)` with `Q ∈ K[x][y]`: the derivative of `Q(x, u)` is
`R(x, u) + (∂Q/∂y)(x, u) u'`, where `R` (the partial derivative in `x`) is again in
`K[x][y]`. -/
theorem exists_derivative_aeval_eq (u : K⟦X⟧) (Q : K[X][X]) :
    ∃ R : K[X][X], d⁄dX K (aeval u Q) =
      aeval u R + aeval u (derivative Q) * d⁄dX K u := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Q₁, h₁⟩ := hp
    obtain ⟨Q₂, h₂⟩ := hq
    exact ⟨Q₁ + Q₂, by simp only [map_add, h₁, h₂]; ring⟩
  | monomial n a =>
    refine ⟨monomial n (Polynomial.derivative a), ?_⟩
    simp only [aeval_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    rw [show (algebraMap K[X] K⟦X⟧) = Polynomial.coeToPowerSeries.ringHom from rfl]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, PowerSeries.derivative_coe]
    ring

end EnumerativeCombinatorics
