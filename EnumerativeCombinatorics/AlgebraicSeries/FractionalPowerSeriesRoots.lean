/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.Basic

/-!
# Fractional-power-series roots of a polynomial

Let `v` be a valuation with values in `ℚ ∪ {∞}` on a commutative ring `L`, and let
`P = a ∏ᵢ (y - ηᵢ) ∈ L[y]` with `a ≠ 0`. Let `c` be the least value of `v` on the coefficients
of `P`. Then the largest index `j` with `v(F_j) = c` is the number of roots `ηᵢ` with
`v(ηᵢ) ≥ 0`, counted with multiplicity (the slope-zero part of the Newton polygon). Applied to
the order valuation of `K^fra((x))`, for which the fractional power series are the series of
nonnegative order and, among those, the series of order `0` are those with `F(0) ≠ 0`, this is
Proposition 6.1.8 of Stanley, *Enumerative Combinatorics* Vol. 2 (p. 164).

## Main definitions

* `EnumerativeCombinatorics.IsMinCoeffIndex`: `c` is the least value of `v`
  on the coefficients of `P`, and `N` is the largest index where it is attained.

## Main results

* `EnumerativeCombinatorics.isMinCoeffIndex_C_mul_prod`: for
  `a ∏ᵢ (y - ηᵢ)`, the largest index is the number of `ηᵢ` with `v(ηᵢ) ≥ 0`.
* `EnumerativeCombinatorics.isFracPowerSeries_iff`,
  `EnumerativeCombinatorics.coeff_zero_ne_zero_iff`: the fractional power
  series are the series of nonnegative order, and those with `F(0) ≠ 0` the series of order `0`;
  Proposition 6.1.8 itself is `EnumerativeCombinatorics.isGreatest_countP_isFracPowerSeries_roots`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Proposition 6.1.8
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Polynomial

section Valuation

variable {L : Type*} [CommRing L] (v : AddValuation L (WithTop ℚ))

/-- `c` is the least value of `v` on the coefficients of `P`, and `N` is the largest index at
which it is attained. -/
def IsMinCoeffIndex (P : L[X]) (c : ℚ) (N : ℕ) : Prop :=
  (∀ j, (c : WithTop ℚ) ≤ v (P.coeff j)) ∧ v (P.coeff N) = c ∧
    ∀ j, N < j → (c : WithTop ℚ) < v (P.coeff j)

variable {v}

/-- The polynomial `1` has least coefficient value `0`, attained last at index `0`. -/
theorem isMinCoeffIndex_one : IsMinCoeffIndex v (1 : L[X]) 0 0 := by
  refine ⟨fun j => ?_, by simp, fun j hj => ?_⟩
  · rcases j with _ | j
    · simp
    · simp [coeff_one]
  · simp [coeff_one, Nat.pos_iff_ne_zero.mp hj]

/-- The constant coefficient of `Q * (y - η)` is `-(Q₀ η)`. -/
theorem coeff_mul_X_sub_C_zero (Q : L[X]) (η : L) :
    (Q * (X - C η)).coeff 0 = -(Q.coeff 0 * η) := by
  simp [mul_sub]

/-- Multiplying by `y - η` with `v(η) ≥ 0` shifts the largest index by one. -/
theorem IsMinCoeffIndex.mul_X_sub_C_of_nonneg {Q : L[X]} {c : ℚ} {N : ℕ}
    (h : IsMinCoeffIndex v Q c N) {η : L} (hη : 0 ≤ v η) :
    IsMinCoeffIndex v (Q * (X - C η)) c (N + 1) := by
  obtain ⟨hle, hN, hlt⟩ := h
  refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
  · rcases j with _ | j
    · rw [coeff_mul_X_sub_C_zero, AddValuation.map_neg, AddValuation.map_mul]
      simpa using add_le_add (hle 0) hη
    · rw [coeff_mul_X_sub_C]
      refine le_trans (le_min (hle j) ?_) (AddValuation.map_sub v _ _)
      rw [AddValuation.map_mul]
      simpa using add_le_add (hle (j + 1)) hη
  · rw [coeff_mul_X_sub_C, sub_eq_add_neg, AddValuation.map_add_eq_of_lt_left, hN]
    rw [AddValuation.map_neg, AddValuation.map_mul, hN]
    exact lt_add_of_lt_of_nonneg (hlt (N + 1) (Nat.lt_succ_self N)) hη
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [coeff_mul_X_sub_C]
    refine lt_of_lt_of_le (lt_min (hlt k (by omega)) ?_) (AddValuation.map_sub v _ _)
    rw [AddValuation.map_mul]
    exact lt_add_of_lt_of_nonneg (hlt (k + 1) (by omega)) hη

/-- Multiplying by `y - η` with `v(η) = e < 0` keeps the largest index and lowers the least value
by `-e`. -/
theorem IsMinCoeffIndex.mul_X_sub_C_of_neg {Q : L[X]} {c : ℚ} {N : ℕ}
    (h : IsMinCoeffIndex v Q c N) {η : L} {e : ℚ} (hη : v η = e) (he : e < 0) :
    IsMinCoeffIndex v (Q * (X - C η)) (c + e) N := by
  obtain ⟨hle, hN, hlt⟩ := h
  have hce : ((c + e : ℚ) : WithTop ℚ) < c := by exact_mod_cast (by linarith : c + e < c)
  refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
  · rcases j with _ | j
    · rw [coeff_mul_X_sub_C_zero, AddValuation.map_neg, AddValuation.map_mul, hη,
        WithTop.coe_add]
      exact add_le_add_left (hle 0) _
    · rw [coeff_mul_X_sub_C]
      refine le_trans (le_min (hce.le.trans (hle j)) ?_) (AddValuation.map_sub v _ _)
      rw [AddValuation.map_mul, hη, WithTop.coe_add]
      exact add_le_add_left (hle (j + 1)) _
  · rcases N with _ | k
    · rw [coeff_mul_X_sub_C_zero, AddValuation.map_neg, AddValuation.map_mul, hη, hN,
        WithTop.coe_add]
    · rw [coeff_mul_X_sub_C, sub_eq_neg_add, AddValuation.map_add_eq_of_lt_left,
        AddValuation.map_neg, AddValuation.map_mul, hη, hN, WithTop.coe_add]
      rw [AddValuation.map_neg, AddValuation.map_mul, hη, hN, ← WithTop.coe_add]
      exact hce.trans_le (hle k)
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [coeff_mul_X_sub_C]
    refine lt_of_lt_of_le (lt_min (hce.trans_le (hle k)) ?_) (AddValuation.map_sub v _ _)
    rw [AddValuation.map_mul, hη, WithTop.coe_add]
    exact WithTop.add_lt_add_right WithTop.coe_ne_top (hlt (k + 1) hj)

/-- For `∏ᵢ (y - ηᵢ)`, the largest index of least value is the number of `ηᵢ` with
`v(ηᵢ) ≥ 0`. -/
theorem exists_isMinCoeffIndex_prod [DecidablePred fun η : L => 0 ≤ v η] (s : Multiset L) :
    ∃ c, IsMinCoeffIndex v (s.map fun η => X - C η).prod c (s.countP fun η => 0 ≤ v η) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simpa using isMinCoeffIndex_one⟩
  | cons η s ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, Multiset.countP_cons]
    by_cases hη : 0 ≤ v η
    · exact ⟨c, by simpa [hη] using hc.mul_X_sub_C_of_nonneg hη⟩
    · obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp
        (fun h => hη (h ▸ le_top) : v η ≠ ⊤)
      have he0 : e < 0 := by
        have : ¬ ((0 : ℚ) : WithTop ℚ) ≤ e := by rw [he]; exact_mod_cast hη
        exact_mod_cast not_le.mp this
      exact ⟨c + e, by simpa [hη] using hc.mul_X_sub_C_of_neg he.symm he0⟩

/-- Multiplying by a constant of value `α` raises the least value by `α`. -/
theorem IsMinCoeffIndex.C_mul {Q : L[X]} {c : ℚ} {N : ℕ} (h : IsMinCoeffIndex v Q c N) {a : L}
    {α : ℚ} (ha : v a = α) : IsMinCoeffIndex v (C a * Q) (α + c) N := by
  obtain ⟨hle, hN, hlt⟩ := h
  refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
  · rw [coeff_C_mul, AddValuation.map_mul, ha, WithTop.coe_add]
    exact add_le_add_right (hle j) _
  · rw [coeff_C_mul, AddValuation.map_mul, ha, hN, WithTop.coe_add]
  · rw [coeff_C_mul, AddValuation.map_mul, ha, WithTop.coe_add]
    exact WithTop.add_lt_add_left WithTop.coe_ne_top (hlt j hj)

/-- For `a ∏ᵢ (y - ηᵢ)` with `v(a) ≠ ∞`, the largest index of least value is the number of `ηᵢ`
with `v(ηᵢ) ≥ 0`. -/
theorem isMinCoeffIndex_C_mul_prod [DecidablePred fun η : L => 0 ≤ v η] {a : L} (ha : v a ≠ ⊤)
    (s : Multiset L) :
    ∃ c, IsMinCoeffIndex v (C a * (s.map fun η => X - C η).prod) c
      (s.countP fun η => 0 ≤ v η) := by
  obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp ha
  obtain ⟨c, hc⟩ := exists_isMinCoeffIndex_prod (v := v) s
  exact ⟨α + c, hc.C_mul hα.symm⟩

end Valuation

/-! ### The order valuation of `K^fra((x))` -/

variable {K : Type*} [Field K]

variable (K) in
/-- The order valuation of `K^fra((x))`, the least exponent of a series (`∞` for `0`). -/
noncomputable def puiseuxOrderVal : AddValuation (PuiseuxSeries K) (WithTop ℚ) :=
  (HahnSeries.addVal ℚ K).comap (puiseuxSubfield K).subtype

/-- The order valuation of `η` is the order of `η` as a Hahn series. -/
theorem puiseuxOrderVal_apply (η : PuiseuxSeries K) :
    puiseuxOrderVal K η = (η : HahnSeries ℚ K).orderTop :=
  HahnSeries.addVal_apply

/-- A Puiseux series is a fractional power series iff its order is nonnegative. -/
theorem isFracPowerSeries_iff (η : PuiseuxSeries K) :
    IsFracPowerSeries η ↔ 0 ≤ puiseuxOrderVal K η := by
  rw [puiseuxOrderVal_apply]
  refine ⟨fun h => ?_, fun h q hq => ?_⟩
  · rcases ho : (η : HahnSeries ℚ K).orderTop with _ | g
    · exact le_top
    · exact WithTop.coe_le_coe.mpr
        (h g (HahnSeries.mem_support _ _ |>.mpr (HahnSeries.coeff_orderTop_ne ho)))
  · exact_mod_cast
      h.trans (HahnSeries.orderTop_le_of_coeff_ne_zero ((HahnSeries.mem_support _ _).mp hq))

/-- A fractional power series has nonzero constant term iff its order is `0`. -/
theorem coeff_zero_ne_zero_iff {η : PuiseuxSeries K} (hη : IsFracPowerSeries η) :
    (η : HahnSeries ℚ K).coeff 0 ≠ 0 ↔ puiseuxOrderVal K η = (0 : ℚ) := by
  rw [isFracPowerSeries_iff] at hη
  rw [puiseuxOrderVal_apply] at hη ⊢
  exact ⟨fun h => le_antisymm (by exact_mod_cast HahnSeries.orderTop_le_of_coeff_ne_zero h) hη,
    HahnSeries.coeff_orderTop_ne⟩

end EnumerativeCombinatorics
