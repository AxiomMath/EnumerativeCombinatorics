/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PowerSeries.CompositionalInverse

/-!
# Calculus of Laurent series and substitution into a Laurent series

## Definitions

The one object of Section 5.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
that Mathlib does not provide, the substitution `H(g(x))` of a power series `g` with `g(0) = 0`
into a Laurent series `H ∈ K((x))`, is `EnumerativeCombinatorics.laurentSubst` in
`EnumerativeCombinatorics.Definitions`.

Laurent series are Mathlib's `LaurentSeries K`, with the embedding
`HahnSeries.ofPowerSeries ℤ K : K⟦X⟧ → K⸨X⸩` and the derivative `LaurentSeries.derivative`;
the compositional inverse `F^{⟨-1⟩}` is Mathlib's `PowerSeries.substInvOfIsUnit`, and the
predicate "is a compositional inverse" is `EnumerativeCombinatorics.IsCompInverse`.

## Calculus

The facts about `K((x))` that the first proof of the Lagrange inversion formula (Stanley,
*Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 38-39) uses: the coefficients of the
derivative, `[x⁻¹] y' = 0` (5.56), the Leibniz and power rules, the derivative of an embedded power
series, the residue `[x⁻¹] F'/F = 1` of a series of order one, antiderivatives of series without
residue, and the ring-homomorphism, composition and chain-rule properties of `laurentSubst`,
ending with the residue change of variables `[x⁻¹] (H(F) · F') = [x⁻¹] H`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries

variable {K : Type*} [Field K]

local notation "ι" => HahnSeries.ofPowerSeries ℤ K

/-! ### The derivative of a Laurent series -/

/-- `[x^m] y' = (m + 1) [x^{m+1}] y` for a Laurent series `y` and `m ∈ ℤ`. -/
@[enumerative_combinatorics "lem_5_4_p38_coeff_laurent_derivative"]
theorem coeff_derivative_laurentSeries (y : LaurentSeries K) (m : ℤ) :
    (LaurentSeries.derivative K y).coeff m = ((m + 1 : ℤ) : K) * y.coeff (m + 1) := by
  simp [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]

/-- (5.56): the derivative of a Laurent series has no `x⁻¹` term. -/
@[enumerative_combinatorics "lem_5_4_p38_coeff_neg_one_derivative"]
theorem coeff_neg_one_derivative_laurentSeries (y : LaurentSeries K) :
    (LaurentSeries.derivative K y).coeff (-1) = 0 := by
  rw [coeff_derivative_laurentSeries]
  simp

/-- The Laurent derivative of a power series is its power-series derivative. -/
@[enumerative_combinatorics "lem_5_4_p38_laurent_derivative_coe"]
theorem derivative_ofPowerSeries (f : PowerSeries K) :
    LaurentSeries.derivative K (ι f) = ι (d⁄dX K f) := by
  have coeff_negSucc (g : PowerSeries K) (m : ℕ) : (ι g).coeff (Int.negSucc m) = 0 := by
    rw [PowerSeries.coeff_coe, if_pos (Int.negSucc_lt_zero m)]
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    ← Int.cast_smul_eq_zsmul K]
  simp only [smul_eq_mul]
  cases n with
  | ofNat n =>
    rw [show Int.ofNat n + (↑(1 : ℕ) : ℤ) = Int.ofNat (n + 1) by norm_num [Int.ofNat_eq_natCast],
      show (ι f).coeff (Int.ofNat (n + 1)) = coeff (n + 1) f from
        HahnSeries.ofPowerSeries_apply_coeff f (n + 1),
      show (ι (d⁄dX K f)).coeff (Int.ofNat n) = coeff n (d⁄dX K f) from
        HahnSeries.ofPowerSeries_apply_coeff (d⁄dX K f) n]
    simp [PowerSeries.coeff_derivative, mul_comm]
  | negSucc n =>
    rw [coeff_negSucc]
    cases n with
    | zero => simp
    | succ n =>
      rw [show Int.negSucc (n + 1) + (↑(1 : ℕ) : ℤ) = Int.negSucc n by omega]
      simp [coeff_negSucc]

/-- The Leibniz rule for a monomial factor: `(x^z f)' = (x^z)' f + x^z f'`. -/
theorem derivative_single_mul (z : ℤ) (f : LaurentSeries K) :
    LaurentSeries.derivative K (HahnSeries.single z 1 * f) =
      LaurentSeries.derivative K (HahnSeries.single z 1) * f +
        HahnSeries.single z 1 * LaurentSeries.derivative K f := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single,
    LaurentSeries.derivative_apply, HahnSeries.coeff_add']
  simp only [Pi.add_apply]
  rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul]
  simp only [Nat.cast_one, Ring.choose_one_right', pow_one, one_mul, zsmul_eq_mul, Int.cast_add,
    Int.cast_one, mul_one, LaurentSeries.hasseDeriv_coeff, Int.cast_sub]
  rw [show n + 1 - z = n - z + 1 by ring, show n - (z - 1) = n - z + 1 by ring]
  ring

/-- The Leibniz rule `(ab)' = a'b + ab'` for Laurent series. -/
@[enumerative_combinatorics "lem_5_4_p38_laurent_derivative_mul"]
theorem derivative_mul_laurentSeries (a b : LaurentSeries K) :
    LaurentSeries.derivative K (a * b) =
      LaurentSeries.derivative K a * b + a * LaurentSeries.derivative K b := by
  let oa := a.order
  let ob := b.order
  let pa := a.powerSeriesPart
  let pb := b.powerSeriesPart
  have ha : (HahnSeries.single oa 1 : LaurentSeries K) * ι pa = a :=
    a.single_order_mul_powerSeriesPart
  have hb : (HahnSeries.single ob 1 : LaurentSeries K) * ι pb = b :=
    b.single_order_mul_powerSeriesPart
  rw [← ha, ← hb]
  have hs0 : (HahnSeries.single (oa + ob) 1 : LaurentSeries K) =
      HahnSeries.single oa 1 * HahnSeries.single ob 1 := by
    rw [HahnSeries.single_mul_single, mul_one]
  rw [show HahnSeries.single oa 1 * ι pa * (HahnSeries.single ob 1 * ι pb) =
      HahnSeries.single (oa + ob) 1 * ι (pa * pb) by
        rw [map_mul, hs0]
        ring,
    derivative_single_mul, derivative_ofPowerSeries, (PowerSeries.derivative K).leibniz,
    derivative_single_mul, derivative_ofPowerSeries, derivative_single_mul,
    derivative_ofPowerSeries]
  have hsA : (HahnSeries.single (oa + ob - 1) (oa : K) : LaurentSeries K) =
      HahnSeries.single (oa - 1) (oa : K) * HahnSeries.single ob 1 := by
    rw [HahnSeries.single_mul_single]
    congr 2 <;> ring
  have hsB : (HahnSeries.single (oa + ob - 1) (ob : K) : LaurentSeries K) =
      HahnSeries.single oa 1 * HahnSeries.single (ob - 1) (ob : K) := by
    rw [HahnSeries.single_mul_single]
    congr 2 <;> ring
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single, Nat.cast_one,
    Ring.choose_one_right', pow_one, zsmul_eq_mul, Int.cast_add, mul_one, HahnSeries.single_add,
    map_mul, smul_eq_mul, map_add]
  rw [hsA, hsB, hs0]
  ring

/-- The derivative of the constant Laurent series `1` vanishes. -/
theorem derivative_one_laurentSeries : LaurentSeries.derivative K (1 : LaurentSeries K) = 0 := by
  ext n
  rw [coeff_derivative_laurentSeries]
  by_cases h : n + 1 = 0
  · simp [h]
  · simp [HahnSeries.coeff_one, h]

/-- The power rule `(a^n)' = n a^{n-1} a'` for Laurent series and natural exponents. -/
theorem derivative_pow_laurentSeries (a : LaurentSeries K) (n : ℕ) :
    LaurentSeries.derivative K (a ^ n) = n • (a ^ (n - 1) * LaurentSeries.derivative K a) := by
  induction n with
  | zero => simpa using derivative_one_laurentSeries
  | succ n ih =>
    rw [pow_succ, derivative_mul_laurentSeries, ih]
    simp only [add_nsmul, one_nsmul]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, pow_succ, nsmul_eq_mul]
      ring

/-- The derivative of an inverse: `(x⁻¹)' = -x⁻² x'` for Laurent series. -/
theorem derivative_inv_laurentSeries (x : LaurentSeries K) :
    LaurentSeries.derivative K x⁻¹ = -x⁻¹ ^ 2 * LaurentSeries.derivative K x := by
  by_cases hx : x = 0
  · simp [hx]
  have h := derivative_mul_laurentSeries x⁻¹ x
  rw [inv_mul_cancel₀ hx, derivative_one_laurentSeries] at h
  linear_combination (-x⁻¹) * h - LaurentSeries.derivative K x⁻¹ * mul_inv_cancel₀ hx

/-- The power rule `(a^m)' = m a^{m-1} a'` for Laurent series and integer exponents. -/
@[enumerative_combinatorics "lem_5_4_p39_laurent_derivative_zpow"]
theorem derivative_zpow_laurentSeries (a : LaurentSeries K) (m : ℤ) :
    LaurentSeries.derivative K (a ^ m) =
      (m : K) • (a ^ (m - 1) * LaurentSeries.derivative K a) := by
  rw [Int.cast_smul_eq_zsmul]
  by_cases ha : a = 0
  · subst a
    by_cases hm : m = 0
    · simpa [hm] using derivative_one_laurentSeries (K := K)
    · simp [zero_zpow m hm]
  rcases Int.natAbs_eq m with h | h
  · rw [h, zpow_natCast, derivative_pow_laurentSeries]
    cases m.natAbs with
    | zero => simp
    | succ n => simp
  · rw [h]
    cases m.natAbs with
    | zero => simpa using derivative_one_laurentSeries (K := K)
    | succ n =>
      rw [zpow_neg, zpow_natCast, derivative_inv_laurentSeries, derivative_pow_laurentSeries]
      have hp : (a ^ (-(n + 1 : ℤ))) ^ (2 : ℕ) * a ^ n = a ^ (-(n + 1 : ℤ) - 1) := by
        calc
          (a ^ (-(n + 1 : ℤ))) ^ (2 : ℕ) * a ^ n =
              a ^ (-(n + 1 : ℤ) * (2 : ℤ)) * a ^ (n : ℤ) := by
            rw [zpow_mul, zpow_natCast]
            rfl
          _ = a ^ (-(n + 1 : ℤ) * (2 : ℤ) + (n : ℤ)) := by rw [zpow_add₀ ha]
          _ = a ^ (-(n + 1 : ℤ) - 1) := by
            congr 1
            omega
      simp only [neg_zsmul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      rw [Nat.succ_sub_one]
      have hinv : (a ^ (n + 1))⁻¹ = a ^ (-(n + 1 : ℤ)) := by
        simpa only [zpow_neg, Nat.cast_add, Nat.cast_one] using
          (congrArg Inv.inv (zpow_natCast a (n + 1))).symm
      rw [hinv]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [← hp]
      ring

/-- A power series `F = a₁x + a₂x² + ⋯` with `a₁ ≠ 0` has order one as a Laurent series. -/
theorem order_ofPowerSeries_eq_one {F : PowerSeries K} (hF : constantCoeff F = 0)
    (ha : coeff 1 F ≠ 0) : (ι F).order = 1 := by
  have hf1 : (ι F).coeff 1 ≠ 0 := by rwa [PowerSeries.coeff_coe, if_neg (by omega)]
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hf1)
    ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hf1)).2 fun z hz => ?_)
  obtain hz0 | rfl : z < 0 ∨ z = 0 := by omega
  · rw [PowerSeries.coeff_coe, if_pos hz0]
  · simpa [PowerSeries.coeff_coe] using hF

/-- The derivative of `F = a₁x + a₂x² + ⋯` with `a₁ ≠ 0` has order zero as a Laurent series. -/
theorem order_derivative_ofPowerSeries_eq_zero {F : PowerSeries K} (ha : coeff 1 F ≠ 0) :
    (LaurentSeries.derivative K (ι F)).order = 0 := by
  have hd0 : (LaurentSeries.derivative K (ι F)).coeff 0 ≠ 0 := by
    simpa [coeff_derivative_laurentSeries, PowerSeries.coeff_coe] using ha
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hd0)
    ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hd0)).2 fun z hz => ?_)
  rw [coeff_derivative_laurentSeries]
  obtain h | h : z + 1 < 0 ∨ z + 1 = 0 := by omega
  · rw [PowerSeries.coeff_coe, if_pos h, mul_zero]
  · simp [h]

/-- For `F = a₁x + a₂x² + ⋯` with `a₁ ≠ 0`, `[x⁻¹] F'(x)/F(x) = 1` (EC2 p. 39). -/
@[enumerative_combinatorics "lem_5_4_p39_coeff_neg_one_logDeriv"]
theorem coeff_neg_one_derivative_div_ofPowerSeries {F : PowerSeries K}
    (hF : constantCoeff F = 0) (ha : coeff 1 F ≠ 0) :
    (LaurentSeries.derivative K (ι F) / ι F).coeff (-1) = 1 := by
  have hf1 : (ι F).coeff 1 ≠ 0 := by rwa [PowerSeries.coeff_coe, if_neg (by omega)]
  have hf := HahnSeries.ne_zero_of_coeff_ne_zero hf1
  have hd0 : (LaurentSeries.derivative K (ι F)).coeff 0 = coeff 1 F := by
    simp [PowerSeries.coeff_coe]
  have hqf := div_mul_cancel₀ (LaurentSeries.derivative K (ι F)) hf
  have hq := div_ne_zero (HahnSeries.ne_zero_of_coeff_ne_zero (hd0 ▸ ha)) hf
  have hqorder := HahnSeries.order_mul hq hf
  rw [hqf, order_derivative_ofPowerSeries_eq_zero ha,
    order_ofPowerSeries_eq_one hF ha] at hqorder
  have h := congrArg HahnSeries.leadingCoeff hqf
  rw [HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq,
    HahnSeries.leadingCoeff_eq, order_derivative_ofPowerSeries_eq_zero ha,
    order_ofPowerSeries_eq_one hF ha, hd0, show (HahnSeries.order _) = -1 by omega] at h
  apply mul_right_cancel₀ ha
  simpa [PowerSeries.coeff_coe] using h

/-- In characteristic `0`, a Laurent series without `x⁻¹` term is a derivative. -/
@[enumerative_combinatorics "lem_5_4_p39_exists_antiderivative"]
theorem exists_derivative_eq_laurentSeries [CharZero K] {y : LaurentSeries K}
    (hy : y.coeff (-1) = 0) : ∃ J : LaurentSeries K, LaurentSeries.derivative K J = y := by
  let f : ℤ → K := fun n => if n = 0 then 0 else (n : K)⁻¹ * y.coeff (n - 1)
  have hf : BddBelow (Function.support f) := by
    refine ⟨y.order + 1, fun n hn => ?_⟩
    simp only [Function.mem_support] at hn
    have hcoeff : y.coeff (n - 1) ≠ 0 := fun h => hn (by simp [f, h])
    have hnot : ¬n - 1 < y.order := fun h => hcoeff (HahnSeries.coeff_eq_zero_of_lt_order h)
    omega
  refine ⟨HahnSeries.ofSuppBddBelow f hf, ?_⟩
  ext m
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp only [HahnSeries.coeff_ofSuppBddBelow, f]
  by_cases hm : m = -1
  · subst m
    simpa using hy.symm
  · have hm0 : m + 1 ≠ 0 := by omega
    have hcast' : (m : K) + 1 ≠ 0 := by exact_mod_cast hm0
    simp [hm0, hcast']

/-! ### Substitution into a Laurent series -/

/-- The order of an embedded power series is nonnegative. -/
theorem order_ofPowerSeries_nonneg (h : PowerSeries K) : 0 ≤ (ι h).order := by
  by_cases h0 : ι h = 0
  · simp [h0]
  exact (HahnSeries.le_order_iff_forall h0).2 fun z hz => by rw [PowerSeries.coeff_coe, if_pos hz]

/-- Comparing two presentations `x^m P = x^n Q` with `m ≤ n` of a Laurent series. -/
theorem ofPowerSeries_zpow_mul_subst_eq_of_le {g : PowerSeries K} (hg : constantCoeff g = 0)
    {m n : ℤ} (hmn : m ≤ n) (hm : 0 ≤ m ∨ g ≠ 0) {P Q : PowerSeries K}
    (h : HahnSeries.single m 1 * ι P = HahnSeries.single n 1 * ι Q) :
    ι g ^ m * ι (P.subst g) = ι g ^ n * ι (Q.subst g) := by
  have hs := HasSubst.of_constantCoeff_zero (a := g) hg
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmn)
  obtain rfl : n = m + k := by omega
  have hP : P = X ^ k * Q := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    have h' := congrArg ((HahnSeries.single (-m) (1 : K) : LaurentSeries K) * ·) h
    simp only [← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one] at h'
    rw [neg_add_cancel_left, HahnSeries.single_zero_one, one_mul] at h'
    rw [h', map_mul, HahnSeries.ofPowerSeries_X_pow]
  subst hP
  rw [subst_mul hs, subst_pow hs, subst_X hs, map_mul, map_pow, ← mul_assoc]
  congr 1
  rcases hm with hm | hm
  · lift m to ℕ using hm
    rw [← Int.natCast_add, zpow_natCast, zpow_natCast, pow_add]
  · have : ι g ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
    rw [zpow_add₀ this, zpow_natCast]

/-- Two presentations `x^m P = x^n Q` of a Laurent series give the same substitution. -/
theorem ofPowerSeries_zpow_mul_subst_eq {g : PowerSeries K} (hg : constantCoeff g = 0)
    (hg0 : g ≠ 0) {m n : ℤ} {P Q : PowerSeries K}
    (h : HahnSeries.single m 1 * ι P = HahnSeries.single n 1 * ι Q) :
    ι g ^ m * ι (P.subst g) = ι g ^ n * ι (Q.subst g) := by
  rcases le_total m n with hmn | hnm
  · exact ofPowerSeries_zpow_mul_subst_eq_of_le hg hmn (Or.inr hg0) h
  · exact (ofPowerSeries_zpow_mul_subst_eq_of_le hg hnm (Or.inr hg0) h.symm).symm

/-- For a power series `h`, `(ι h)(g) = ι (h(g))`. -/
@[enumerative_combinatorics "lem_5_4_p42_laurentSubst_coe"]
theorem laurentSubst_ofPowerSeries {g : PowerSeries K} (hg : constantCoeff g = 0)
    (h : PowerSeries K) : laurentSubst g (ι h) = ι (h.subst g) := by
  have key := ofPowerSeries_zpow_mul_subst_eq_of_le hg (order_ofPowerSeries_nonneg h)
    (Or.inl le_rfl) (P := h) (Q := LaurentSeries.powerSeriesPart (ι h))
    (by rw [LaurentSeries.single_order_mul_powerSeriesPart, HahnSeries.single_zero_one, one_mul])
  rw [laurentSubst, ← key, zpow_zero, one_mul]

/-- `(x^m P)(g) = g^m P(g)` for every `m ∈ ℤ` and power series `P`. -/
@[enumerative_combinatorics "lem_5_4_p42_laurentSubst_monomial_mul"]
theorem laurentSubst_single_mul {g : PowerSeries K} (hg : constantCoeff g = 0) (hg0 : g ≠ 0)
    (m : ℤ) (P : PowerSeries K) :
    laurentSubst g (HahnSeries.single m 1 * ι P) = ι g ^ m * ι (P.subst g) := by
  rw [laurentSubst]
  exact ofPowerSeries_zpow_mul_subst_eq hg hg0
    (LaurentSeries.single_order_mul_powerSeriesPart _)

/-- A Laurent series of order at least `m` (or zero) is `x^m` times a power series. -/
theorem exists_eq_single_mul_ofPowerSeries (H : LaurentSeries K) {m : ℤ}
    (hm : H ≠ 0 → m ≤ H.order) : ∃ P : PowerSeries K, H = HahnSeries.single m 1 * ι P := by
  by_cases H0 : H = 0
  · exact ⟨0, by simp [H0]⟩
  obtain ⟨k, hk'⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (hm H0))
  have hk : H.order = m + k := by omega
  refine ⟨X ^ k * H.powerSeriesPart, ?_⟩
  conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart H]
  rw [map_mul, HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single,
    mul_one, hk]

/-- Substitution into Laurent series is additive. -/
@[enumerative_combinatorics "lem_5_4_p38_laurentSubst_add"]
theorem laurentSubst_add {g : PowerSeries K} (hg : constantCoeff g = 0) (hg0 : g ≠ 0)
    (H₁ H₂ : LaurentSeries K) :
    laurentSubst g (H₁ + H₂) = laurentSubst g H₁ + laurentSubst g H₂ := by
  have hs := HasSubst.of_constantCoeff_zero (a := g) hg
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : ℤ, m ≤ H₁.order ∧ m ≤ H₂.order :=
    ⟨min H₁.order H₂.order, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨P₁, rfl⟩ := exists_eq_single_mul_ofPowerSeries H₁ (fun _ => hm₁)
  obtain ⟨P₂, rfl⟩ := exists_eq_single_mul_ofPowerSeries H₂ (fun _ => hm₂)
  rw [← mul_add, ← map_add, laurentSubst_single_mul hg hg0, laurentSubst_single_mul hg hg0,
    laurentSubst_single_mul hg hg0, subst_add hs, map_add, mul_add]

/-- Substitution into Laurent series is multiplicative. -/
@[enumerative_combinatorics "lem_5_4_p38_laurentSubst_mul"]
theorem laurentSubst_mul {g : PowerSeries K} (hg : constantCoeff g = 0) (hg0 : g ≠ 0)
    (H₁ H₂ : LaurentSeries K) :
    laurentSubst g (H₁ * H₂) = laurentSubst g H₁ * laurentSubst g H₂ := by
  have hs := HasSubst.of_constantCoeff_zero (a := g) hg
  rw [← LaurentSeries.single_order_mul_powerSeriesPart H₁,
    ← LaurentSeries.single_order_mul_powerSeriesPart H₂]
  generalize H₁.order = m
  generalize H₂.order = n
  generalize H₁.powerSeriesPart = P
  generalize H₂.powerSeriesPart = Q
  have hι : ι g ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  rw [show HahnSeries.single m 1 * ι P * (HahnSeries.single n 1 * ι Q) =
      HahnSeries.single (m + n) 1 * ι (P * Q) by
    rw [map_mul, show HahnSeries.single (m + n) (1 : K) =
      HahnSeries.single m 1 * HahnSeries.single n 1 by
        rw [HahnSeries.single_mul_single, mul_one]]
    ring,
    laurentSubst_single_mul hg hg0, laurentSubst_single_mul hg hg0,
    laurentSubst_single_mul hg hg0, subst_mul hs, map_mul, zpow_add₀ hι]
  ring

/-- Substitution sends `0` to `0`. -/
theorem laurentSubst_zero {g : PowerSeries K} (hg : constantCoeff g = 0) :
    laurentSubst g 0 = 0 := by
  rw [laurentSubst, LaurentSeries.powerSeriesPart_zero,
    ← coe_substAlgHom (HasSubst.of_constantCoeff_zero (a := g) hg), map_zero, map_zero,
    mul_zero]

/-- Substitution sends `1` to `1`. -/
theorem laurentSubst_one {g : PowerSeries K} (hg : constantCoeff g = 0) :
    laurentSubst g 1 = 1 := by
  rw [← map_one ι, laurentSubst_ofPowerSeries hg,
    ← coe_substAlgHom (HasSubst.of_constantCoeff_zero (a := g) hg), map_one, map_one]

/-- Substitution commutes with inversion. -/
theorem laurentSubst_inv {g : PowerSeries K} (hg : constantCoeff g = 0) (hg0 : g ≠ 0)
    (H : LaurentSeries K) : laurentSubst g H⁻¹ = (laurentSubst g H)⁻¹ := by
  by_cases H0 : H = 0
  · rw [H0, inv_zero, laurentSubst_zero hg, inv_zero]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← laurentSubst_mul hg hg0, inv_mul_cancel₀ H0, laurentSubst_one hg]

/-- Substitution commutes with natural powers. -/
theorem laurentSubst_pow {g : PowerSeries K} (hg : constantCoeff g = 0) (hg0 : g ≠ 0)
    (H : LaurentSeries K) (n : ℕ) : laurentSubst g (H ^ n) = laurentSubst g H ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, laurentSubst_one hg]
  | succ n ih => rw [pow_succ, pow_succ, laurentSubst_mul hg hg0, ih]

/-- Substitution into Laurent series commutes with integer powers. -/
@[enumerative_combinatorics "lem_5_4_p38_laurentSubst_zpow"]
theorem laurentSubst_zpow {g : PowerSeries K} (hg : constantCoeff g = 0) (hg0 : g ≠ 0)
    (H : LaurentSeries K) (k : ℤ) : laurentSubst g (H ^ k) = laurentSubst g H ^ k := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, laurentSubst_pow hg hg0]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, laurentSubst_inv hg hg0, laurentSubst_pow hg hg0]

/-- `(H(g))(F) = H(g(F))`. -/
@[enumerative_combinatorics "lem_5_4_p38_laurentSubst_comp"]
theorem laurentSubst_laurentSubst {F g : PowerSeries K} (hF : constantCoeff F = 0) (hF0 : F ≠ 0)
    (hg : constantCoeff g = 0) (H : LaurentSeries K) :
    laurentSubst F (laurentSubst g H) = laurentSubst (g.subst F) H := by
  have hFs : HasSubst F := HasSubst.of_constantCoeff_zero hF
  have hgs : HasSubst g := HasSubst.of_constantCoeff_zero hg
  rw [show laurentSubst g H = ι g ^ H.order * ι (H.powerSeriesPart.subst g) from rfl,
    laurentSubst_mul hF hF0, laurentSubst_zpow hF hF0, laurentSubst_ofPowerSeries hF,
    laurentSubst_ofPowerSeries hF, PowerSeries.subst_comp_subst_apply hgs hFs, laurentSubst]

/-- The monomial `x^m` of `K((x))` is the `m`-th integer power of `x`. -/
theorem single_one_eq_ofPowerSeries_X_zpow (m : ℤ) :
    (HahnSeries.single m (1 : K) : LaurentSeries K) = ι X ^ m := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast, ← map_pow, HahnSeries.ofPowerSeries_X_pow]
  · rw [zpow_neg, zpow_natCast, ← map_pow, HahnSeries.ofPowerSeries_X_pow]
    refine (eq_inv_of_mul_eq_one_left ?_)
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
    rfl

/-- A Laurent series is `x^{ord H}` times its power-series part. -/
theorem ofPowerSeries_X_zpow_order_mul_powerSeriesPart (H : LaurentSeries K) :
    ι X ^ H.order * ι H.powerSeriesPart = H := by
  rw [← single_one_eq_ofPowerSeries_X_zpow, LaurentSeries.single_order_mul_powerSeriesPart]

/-- The chain rule `(H(F))' = H'(F) · F'`. -/
@[enumerative_combinatorics "lem_5_4_p38_laurentSubst_derivative"]
theorem derivative_laurentSubst {F : PowerSeries K} (hF : constantCoeff F = 0) (hF0 : F ≠ 0)
    (H : LaurentSeries K) :
    LaurentSeries.derivative K (laurentSubst F H) =
      laurentSubst F (LaurentSeries.derivative K H) * LaurentSeries.derivative K (ι F) := by
  have hFs : HasSubst F := HasSubst.of_constantCoeff_zero hF
  have hX : laurentSubst F (ι X) = ι F := by
    rw [laurentSubst_ofPowerSeries hF, PowerSeries.subst_X hFs]
  have hsmul : ∀ (c : K) (y : LaurentSeries K), laurentSubst F (c • y) = c • laurentSubst F y := by
    intro c y
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.ofPowerSeries_C,
      laurentSubst_mul hF hF0, laurentSubst_ofPowerSeries hF, PowerSeries.subst_C]
    rfl
  set m := H.order
  set P := H.powerSeriesPart
  have hH : H = ι X ^ m * ι P := (ofPowerSeries_X_zpow_order_mul_powerSeriesPart H).symm
  have hL : laurentSubst F H = ι F ^ m * ι (P.subst F) := rfl
  rw [hL]
  conv_rhs => rw [hH]
  simp only [derivative_mul_laurentSeries, derivative_zpow_laurentSeries,
    derivative_ofPowerSeries, derivative_X, map_one, mul_one, PowerSeries.derivative_subst hFs,
    laurentSubst_add hF hF0, laurentSubst_mul hF hF0, hsmul, laurentSubst_zpow hF hF0, hX,
    laurentSubst_ofPowerSeries hF, map_mul]
  simp only [← HahnSeries.C_mul_eq_smul]
  ring

/-- A power series whose `x`-coefficient is nonzero is nonzero. -/
theorem ne_zero_of_coeff_one_ne_zero {F : PowerSeries K} (ha : coeff 1 F ≠ 0) : F ≠ 0 := by
  rintro rfl
  simp at ha

/-- With `g = F^{⟨-1⟩}`, `(g^k)(F) = x^k` for every `k ∈ ℤ` (EC2 p. 38). -/
@[enumerative_combinatorics "lem_5_4_p38_subst_zpow_inverse"]
theorem laurentSubst_zpow_substInvOfIsUnit {F : PowerSeries K} (hF : constantCoeff F = 0)
    (ha : coeff 1 F ≠ 0) (k : ℤ) :
    laurentSubst F (ι (F.substInvOfIsUnit (isUnit_iff_ne_zero.mpr ha)) ^ k) = ι X ^ k := by
  have hinv := isCompInverse_substInvOfIsUnit hF (isUnit_iff_ne_zero.mpr ha)
  rw [laurentSubst_zpow hF (ne_zero_of_coeff_one_ne_zero ha),
    laurentSubst_ofPowerSeries hF, hinv.2.2.2]

/-- Substituting `F` into the monomial `c x⁻¹` gives `c F⁻¹`. -/
theorem laurentSubst_single_neg_one {F : PowerSeries K} (hF : constantCoeff F = 0) (hF0 : F ≠ 0)
    (c : K) : laurentSubst F (HahnSeries.single (-1) c) = HahnSeries.C c * (ι F)⁻¹ := by
  have h : (HahnSeries.single (-1) c : LaurentSeries K) =
      HahnSeries.single (-1) 1 * ι (PowerSeries.C c) := by
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.single_mul_single]
    simp
  rw [h, laurentSubst_single_mul hF hF0, PowerSeries.subst_C, zpow_neg_one, mul_comm]
  exact congrArg (· * (ι F)⁻¹) (HahnSeries.ofPowerSeries_C c)

/-- The residue change of variables: `[x⁻¹] (H(F) · F') = [x⁻¹] H` for `F` of order one, in
characteristic `0`. -/
@[enumerative_combinatorics "lem_5_4_p39_residue_subst"]
theorem coeff_neg_one_laurentSubst_mul_derivative [CharZero K] {F : PowerSeries K}
    (hF : constantCoeff F = 0) (ha : coeff 1 F ≠ 0) (H : LaurentSeries K) :
    (laurentSubst F H * LaurentSeries.derivative K (ι F)).coeff (-1) = H.coeff (-1) := by
  have hF0 := ne_zero_of_coeff_one_ne_zero ha
  set c := H.coeff (-1)
  obtain ⟨J, hJ⟩ : ∃ J : LaurentSeries K,
      LaurentSeries.derivative K J = H - HahnSeries.single (-1) c :=
    exists_derivative_eq_laurentSeries (by simp [c])
  have hH : H = LaurentSeries.derivative K J + HahnSeries.single (-1) c := by
    rw [hJ, sub_add_cancel]
  rw [hH, laurentSubst_add hF hF0, laurentSubst_single_neg_one hF hF0, add_mul,
    ← derivative_laurentSubst hF hF0, HahnSeries.coeff_add,
    coeff_neg_one_derivative_laurentSeries, zero_add, mul_assoc, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, inv_mul_eq_div, coeff_neg_one_derivative_div_ofPowerSeries hF ha]
  simp [c]

end EnumerativeCombinatorics
