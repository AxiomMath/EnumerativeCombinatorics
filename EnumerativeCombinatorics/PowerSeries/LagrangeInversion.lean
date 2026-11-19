/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PowerSeries.LaurentCalculus

/-!
# The Lagrange inversion formula (Theorem 5.4.2, Corollary 5.4.3)

Section 5.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 38-42. For
`F = a₁x + a₂x² + ⋯` with `a₁ ≠ 0` over a field of characteristic `0` and `k, n ∈ ℤ`,
`n [xⁿ] F^{⟨-1⟩}(x)^k = k [x^{n-k}] (x/F(x))^n = k [x^{-k}] F(x)^{-n}` (5.53); equivalently, for
`f = x G(f)`, `n [xⁿ] f^k = k [x^{n-k}] Gⁿ` (5.55). Coefficients with integer indices are read in
the field `K((x))` of Laurent series; `F^{⟨-1⟩}` is Mathlib's `PowerSeries.substInvOfIsUnit`.
Corollary 5.4.3 is stated for a Laurent series `H`, the book's parenthetical generality.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries

variable {K : Type*} [Field K]

local notation "ι" => HahnSeries.ofPowerSeries ℤ K

/-- `[x^a] (x^m y) = [x^{a-m}] y` for a Laurent series `y` and `m, a ∈ ℤ`. -/
theorem coeff_ofPowerSeries_X_zpow_mul (m a : ℤ) (y : LaurentSeries K) :
    (ι X ^ m * y).coeff a = y.coeff (a - m) := by
  rw [← single_one_eq_ofPowerSeries_X_zpow, HahnSeries.coeff_single_mul, one_mul]

/-- `n [xⁿ] y = [x⁻¹] (y' x^{-n})` for a Laurent series `y` and `n ∈ ℤ`. -/
theorem natCast_mul_coeff_eq_coeff_neg_one_derivative_mul (y : LaurentSeries K) (n : ℤ) :
    (n : K) * y.coeff n = (LaurentSeries.derivative K y * ι X ^ (-n)).coeff (-1) := by
  rw [mul_comm (LaurentSeries.derivative K y), coeff_ofPowerSeries_X_zpow_mul,
    coeff_derivative_laurentSeries]
  congr 2 <;> ring

/-- Substituting `x` into a Laurent series does nothing: `H(x) = H`. -/
theorem laurentSubst_X (H : LaurentSeries K) : laurentSubst X H = H := by
  rw [laurentSubst, X_subst, ofPowerSeries_X_zpow_order_mul_powerSeriesPart]

/-- The Laurent derivative of `x` is `1`. -/
theorem derivative_ofPowerSeries_X : LaurentSeries.derivative K (ι X) = 1 := by
  rw [derivative_ofPowerSeries, derivative_X, map_one]

/-- `(x / F)^n = x^n F^{-n}` in `K((x))`. -/
theorem ofPowerSeries_X_div_zpow (F : PowerSeries K) (n : ℤ) :
    (ι X / ι F) ^ n = ι X ^ n * ι F ^ (-n) := by
  rw [div_eq_mul_inv, mul_zpow, inv_zpow']

/-- The residue change of variables applied to `y' x^{-n}`: for `F` of order one,
`[x⁻¹] (y' x^{-n}) = [x⁻¹] ((y(F))' F^{-n})`. -/
theorem coeff_neg_one_derivative_mul_zpow_X_eq [CharZero K] {F : PowerSeries K}
    (hF : constantCoeff F = 0) (ha : coeff 1 F ≠ 0) (y : LaurentSeries K) (n : ℤ) :
    (LaurentSeries.derivative K y * ι X ^ (-n)).coeff (-1) =
      (LaurentSeries.derivative K (laurentSubst F y) * ι F ^ (-n)).coeff (-1) := by
  have hF0 := ne_zero_of_coeff_one_ne_zero ha
  rw [← coeff_neg_one_laurentSubst_mul_derivative hF ha, laurentSubst_mul hF hF0,
    laurentSubst_zpow hF hF0, laurentSubst_ofPowerSeries hF,
    subst_X (HasSubst.of_constantCoeff_zero hF), derivative_laurentSubst hF hF0, mul_right_comm]

/-- **Theorem 5.4.2 (the Lagrange inversion formula), (5.53).** Let `F = a₁x + a₂x² + ⋯` with
`a₁ ≠ 0`, char `K = 0`, and `k, n ∈ ℤ`. Then, in `K((x))`,
`n [xⁿ] F^{⟨-1⟩}(x)^k = k [x^{n-k}] (x/F(x))^n = k [x^{-k}] F(x)^{-n}`. -/
@[enumerative_combinatorics "thm_5_4_2a"]
theorem lagrange_inversion [CharZero K] {F : PowerSeries K} (hF : constantCoeff F = 0)
    (ha : coeff 1 F ≠ 0) (k n : ℤ) :
    (n : K) * (ι (F.substInvOfIsUnit (isUnit_iff_ne_zero.mpr ha)) ^ k).coeff n =
        (k : K) * ((ι X / ι F) ^ n).coeff (n - k) ∧
      (k : K) * ((ι X / ι F) ^ n).coeff (n - k) = (k : K) * (ι F ^ (-n)).coeff (-k) := by
  have h2 : (k : K) * ((ι X / ι F) ^ n).coeff (n - k) = (k : K) * (ι F ^ (-n)).coeff (-k) := by
    rw [ofPowerSeries_X_div_zpow, coeff_ofPowerSeries_X_zpow_mul]
    congr 2
    ring
  refine ⟨?_, h2⟩
  rw [h2, natCast_mul_coeff_eq_coeff_neg_one_derivative_mul,
    coeff_neg_one_derivative_mul_zpow_X_eq hF ha, laurentSubst_zpow_substInvOfIsUnit hF ha,
    derivative_zpow_laurentSeries, derivative_ofPowerSeries_X, mul_one,
    ← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    coeff_ofPowerSeries_X_zpow_mul, smul_eq_mul]
  congr 2
  ring

/-- **Note 2 to Theorem 5.4.2.** For `G(0) ≠ 0` and `f(0) = 0`, `f = x G(f)` if and only if `f` is
the compositional inverse of `x / G(x)`. -/
@[enumerative_combinatorics "lem_5_4_p38_inverse_iff_functional_eq"]
theorem eq_X_mul_subst_iff_isCompInverse {G f : PowerSeries K} (hG : constantCoeff G ≠ 0)
    (hf : constantCoeff f = 0) : f = X * G.subst f ↔ IsCompInverse (X * G⁻¹) f := by
  have hfS : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have hsubstGi : (G⁻¹).subst f * G.subst f = 1 := by
    rw [← subst_mul hfS, PowerSeries.inv_mul_cancel G hG, ← map_one PowerSeries.C, subst_C,
      map_one, map_one]
  constructor
  · intro h
    refine isCompInverse_of_subst_eq_X (by simp) hf (.inl ?_)
    rw [subst_mul hfS, subst_X hfS, h, mul_assoc, mul_comm (G.subst f), ← h, hsubstGi, mul_one]
  · rintro ⟨_, _, hPf, _⟩
    rw [subst_mul hfS, subst_X hfS] at hPf
    calc
      f = f * ((G⁻¹).subst f * G.subst f) := by rw [hsubstGi, mul_one]
      _ = (f * (G⁻¹).subst f) * G.subst f := by ring
      _ = X * G.subst f := by rw [hPf]

/-- For `G(0) ≠ 0` there is exactly one `f` with `f(0) = 0` and `f = x G(f)` (5.54). -/
@[enumerative_combinatorics "lem_5_4_p38_functional_eq_exists_unique"]
theorem existsUnique_eq_X_mul_subst {G : PowerSeries K} (hG : constantCoeff G ≠ 0) :
    ∃! f : PowerSeries K, constantCoeff f = 0 ∧ f = X * G.subst f := by
  have hP1 : IsUnit (coeff 1 (X * G⁻¹)) := isUnit_iff_ne_zero.mpr (by simp [hG])
  have hInv := isCompInverse_substInvOfIsUnit (by simp) hP1
  refine ⟨_, ⟨hInv.2.1, (eq_X_mul_subst_iff_isCompInverse hG hInv.2.1).mpr hInv⟩, fun g hg => ?_⟩
  exact ((eq_X_mul_subst_iff_isCompInverse hG hg.1).mp hg.2).eq hInv

/-- With `F = x / G`, `f = x G(f)` makes `f` the inverse `F^{⟨-1⟩}`, and `x / F = G`. -/
theorem eq_substInvOfIsUnit_of_eq_X_mul_subst {G f : PowerSeries K} (hG : constantCoeff G ≠ 0)
    (hf0 : constantCoeff f = 0) (hf : f = X * G.subst f) :
    constantCoeff (X * G⁻¹) = 0 ∧ ∃ ha : coeff 1 (X * G⁻¹) ≠ 0,
      f = (X * G⁻¹).substInvOfIsUnit (isUnit_iff_ne_zero.mpr ha) ∧
        ι X / ι (X * G⁻¹) = ι G := by
  have hF : constantCoeff (X * G⁻¹) = 0 := by simp
  have ha : coeff 1 (X * G⁻¹) ≠ 0 := by simp [hG]
  refine ⟨hF, ha, ?_, ?_⟩
  · exact ((eq_X_mul_subst_iff_isCompInverse hG hf0).mp hf).eq
      (isCompInverse_substInvOfIsUnit hF _)
  · have hne : ι (X * G⁻¹) ≠ 0 := by
      intro h
      apply ha
      rw [HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm)]
      simp
    rw [div_eq_iff hne, ← map_mul, mul_comm X, ← mul_assoc, mul_comm G,
      PowerSeries.inv_mul_cancel _ hG, one_mul]

/-- **Theorem 5.4.2, (5.55).** If `G(0) ≠ 0`, `f(0) = 0` and `f = x G(f)`, then
`n [xⁿ] f^k = k [x^{n-k}] Gⁿ` for all `k, n ∈ ℤ` (char `K = 0`). -/
@[enumerative_combinatorics "thm_5_4_2b"]
theorem lagrange_inversion_of_eq_X_mul_subst [CharZero K] {G f : PowerSeries K}
    (hG : constantCoeff G ≠ 0) (hf0 : constantCoeff f = 0) (hf : f = X * G.subst f) (k n : ℤ) :
    (n : K) * (ι f ^ k).coeff n = (k : K) * (ι G ^ n).coeff (n - k) := by
  obtain ⟨hF, ha, hfeq, hXF⟩ := eq_substInvOfIsUnit_of_eq_X_mul_subst hG hf0 hf
  rw [hfeq, ← hXF]
  exact (lagrange_inversion hF ha k n).1

/-- **Corollary 5.4.3, (5.64).** In the notation of Theorem 5.4.2, for every Laurent series `H`
and `n ∈ ℤ`, `n [xⁿ] H(F^{⟨-1⟩}(x)) = [x^{n-1}] H'(x) (x/F(x))^n`. -/
@[enumerative_combinatorics "cor_5_4_3a"]
theorem lagrange_inversion_laurentSubst [CharZero K] {F : PowerSeries K}
    (hF : constantCoeff F = 0) (ha : coeff 1 F ≠ 0) (H : LaurentSeries K) (n : ℤ) :
    (n : K) * (laurentSubst (F.substInvOfIsUnit (isUnit_iff_ne_zero.mpr ha)) H).coeff n =
      (LaurentSeries.derivative K H * (ι X / ι F) ^ n).coeff (n - 1) := by
  have hinv := isCompInverse_substInvOfIsUnit hF (isUnit_iff_ne_zero.mpr ha)
  rw [natCast_mul_coeff_eq_coeff_neg_one_derivative_mul,
    coeff_neg_one_derivative_mul_zpow_X_eq hF ha,
    laurentSubst_laurentSubst hF (ne_zero_of_coeff_one_ne_zero ha) hinv.2.1,
    hinv.2.2.2, laurentSubst_X, ofPowerSeries_X_div_zpow, mul_left_comm,
    coeff_ofPowerSeries_X_zpow_mul]
  congr 1
  ring

/-- **Corollary 5.4.3, (5.65).** If `G(0) ≠ 0`, `f(0) = 0` and `f = x G(f)`, then for every
Laurent series `H` and `n ∈ ℤ`, `n [xⁿ] H(f(x)) = [x^{n-1}] H'(x) G(x)^n`. -/
@[enumerative_combinatorics "cor_5_4_3b"]
theorem lagrange_inversion_laurentSubst_of_eq_X_mul_subst [CharZero K] {G f : PowerSeries K}
    (hG : constantCoeff G ≠ 0) (hf0 : constantCoeff f = 0) (hf : f = X * G.subst f)
    (H : LaurentSeries K) (n : ℤ) :
    (n : K) * (laurentSubst f H).coeff n =
      (LaurentSeries.derivative K H * ι G ^ n).coeff (n - 1) := by
  obtain ⟨hF, ha, hfeq, hXF⟩ := eq_substInvOfIsUnit_of_eq_X_mul_subst hG hf0 hf
  rw [hfeq, ← hXF]
  exact lagrange_inversion_laurentSubst hF ha H n

end EnumerativeCombinatorics
