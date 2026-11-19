/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Partition.DurfeeSquare

/-!
# The q-exponential function and Proposition 1.8.6(c)

Section 1.8 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 73-74): the identity
`∏_{i ≥ 1} (1 + x q ^ i) = ∑_k x ^ k q ^ (k+1 choose 2) / ((1 - q) ⋯ (1 - q ^ k))`
(Proposition 1.8.6(c)), proved through its finite q-binomial version, the q-exponential function
and its finite version.

Two-variable identities live in `ℚ⟦x, q⟧ = MvPowerSeries (Fin 2) ℚ`, with `x = X 0` and `q = X 1`,
converging coefficientwise (`MvPowerSeries.WithPiTopology`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section TwoVariables

open MvPowerSeries MvPowerSeries.WithPiTopology

/-- The variable `x` of `ℚ⟦x, q⟧`. -/
local notation "𝔵" => (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)
/-- The variable `q` of `ℚ⟦x, q⟧`. -/
local notation "𝔮" => (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)

/-- The embedding `ℚ⟦q⟧ → ℚ⟦x, q⟧`. -/
local notation "𝔦" => (PowerSeries.toMvPowerSeries (σ := Fin 2) (R := ℚ) 1)

/-- The coefficient of `x ^ a q ^ b` in `x ^ k g(q)` is the coefficient of `q ^ b` in `g` if
`a = k`, and `0` otherwise. -/
theorem coeff_X_zero_pow_mul_toMvPowerSeries (k : ℕ) (g : PowerSeries ℚ) (e : Fin 2 →₀ ℕ) :
    coeff e (𝔵 ^ k * 𝔦 g) = if e 0 = k then PowerSeries.coeff (e 1) g else 0 := by
  rw [X_pow_eq, coeff_monomial_mul, PowerSeries.toMvPowerSeries_eq_subst,
    PowerSeries.coeff_subst_single]
  have h1 : (e - Finsupp.single 0 k : Fin 2 →₀ ℕ) 1 = e 1 := by simp
  rw [h1]
  by_cases he : e 0 = k
  · have hle : Finsupp.single 0 k ≤ e := by
      rw [Finsupp.le_def]; intro i; fin_cases i <;> simp [he]
    have heq : e - Finsupp.single 0 k = Finsupp.single 1 (e 1) := by
      ext i; fin_cases i <;> simp [he]
    simp [hle, heq, he]
  · rw [if_neg he]
    split_ifs with hle heq
    · exfalso; apply he
      have h0 := congrArg (· 0) heq
      have h2 := (Finsupp.le_def.mp hle) 0
      simp at h0 h2
      omega
    · simp
    · rfl

/-- The two-variable power series whose coefficient of `x ^ a q ^ b` is the coefficient of `q ^ b`
in `f a`, that is, `∑_k x ^ k f_k(q)`. -/
noncomputable def ofCoeffSeq (f : ℕ → PowerSeries ℚ) : MvPowerSeries (Fin 2) ℚ :=
  fun e => PowerSeries.coeff (e 1) (f (e 0))

/-- The coefficient of `x ^ a q ^ b` in `ofCoeffSeq f` is the coefficient of `q ^ b` in `f a`. -/
theorem coeff_ofCoeffSeq (f : ℕ → PowerSeries ℚ) (e : Fin 2 →₀ ℕ) :
    coeff e (ofCoeffSeq f) = PowerSeries.coeff (e 1) (f (e 0)) := rfl

/-- The series `∑_k x ^ k f_k(q)` converges to `ofCoeffSeq f`. -/
theorem hasSum_ofCoeffSeq (f : ℕ → PowerSeries ℚ) :
    HasSum (fun k => 𝔵 ^ k * 𝔦 (f k)) (ofCoeffSeq f) := by
  rw [hasSum_iff_hasSum_coeff]
  intro e
  simp_rw [coeff_X_zero_pow_mul_toMvPowerSeries, coeff_ofCoeffSeq]
  refine (hasSum_ite_eq (e 0) (PowerSeries.coeff (e 1) (f (e 0)))).congr_fun fun k => ?_
  by_cases h : k = e 0
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `ofCoeffSeq` sends a termwise difference to the difference. -/
theorem ofCoeffSeq_sub (f g : ℕ → PowerSeries ℚ) :
    ofCoeffSeq (fun k => f k - g k) = ofCoeffSeq f - ofCoeffSeq g := by
  ext e; simp [coeff_ofCoeffSeq]

/-- `ofCoeffSeq` sends a termwise sum to the sum. -/
theorem ofCoeffSeq_add (f g : ℕ → PowerSeries ℚ) :
    ofCoeffSeq (fun k => f k + g k) = ofCoeffSeq f + ofCoeffSeq g := by
  ext e; simp [coeff_ofCoeffSeq]

/-- The sequence that is `1` at `0` and `0` elsewhere gives the power series `1`. -/
theorem ofCoeffSeq_single_zero_one :
    ofCoeffSeq (fun k => if k = 0 then 1 else 0) = 1 := by
  ext e
  rw [coeff_ofCoeffSeq, coeff_one]
  have : e = 0 ↔ e 0 = 0 ∧ e 1 = 0 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]
  by_cases h0 : e 0 = 0 <;> by_cases h1 : e 1 = 0 <;> simp [h0, h1, this, PowerSeries.coeff_one]

/-- `g(q) · ∑_k x ^ k f_k(q) = ∑_k x ^ k g(q) f_k(q)`. -/
theorem toMvPowerSeries_mul_ofCoeffSeq (g : PowerSeries ℚ) (f : ℕ → PowerSeries ℚ) :
    𝔦 g * ofCoeffSeq f = ofCoeffSeq (fun k => g * f k) := by
  refine ((hasSum_ofCoeffSeq f).mul_left (𝔦 g)).unique
    ((hasSum_ofCoeffSeq (fun k => g * f k)).congr_fun fun k => ?_)
  rw [map_mul]; ring

/-- `x · ∑_k x ^ k f_k(q) = ∑_{k ≥ 1} x ^ k f_{k-1}(q)`. -/
theorem X_zero_mul_ofCoeffSeq (f : ℕ → PowerSeries ℚ) :
    𝔵 * ofCoeffSeq f = ofCoeffSeq (fun k => if k = 0 then 0 else f (k - 1)) := by
  have h := (hasSum_ofCoeffSeq f).mul_left 𝔵
  have h' := hasSum_ofCoeffSeq (fun k => if k = 0 then 0 else f (k - 1))
  have h'' := (hasSum_nat_add_iff' 1).mpr h'
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel,
    range_one, sum_singleton, if_true, map_zero, mul_zero, sub_zero] at h''
  exact h.unique (h''.congr_fun fun k => by ring)

/-- `(1 - x u(q)) · ∑_k x ^ k f_k(q) = ∑_k x ^ k (f_k(q) - u(q) f_{k-1}(q))`, where the second
term is absent for `k = 0`. -/
theorem one_sub_mul_ofCoeffSeq (u : PowerSeries ℚ) (f : ℕ → PowerSeries ℚ) :
    (1 - 𝔵 * 𝔦 u) * ofCoeffSeq f =
      ofCoeffSeq (fun k => f k - if k = 0 then 0 else u * f (k - 1)) := by
  rw [sub_mul, one_mul, mul_assoc, toMvPowerSeries_mul_ofCoeffSeq, X_zero_mul_ofCoeffSeq,
    ofCoeffSeq_sub]

/-- `(1 + x u(q)) · ∑_k x ^ k f_k(q) = ∑_k x ^ k (f_k(q) + u(q) f_{k-1}(q))`, where the second
term is absent for `k = 0`. -/
theorem one_add_mul_ofCoeffSeq (u : PowerSeries ℚ) (f : ℕ → PowerSeries ℚ) :
    (1 + 𝔵 * 𝔦 u) * ofCoeffSeq f =
      ofCoeffSeq (fun k => f k + if k = 0 then 0 else u * f (k - 1)) := by
  rw [add_mul, one_mul, mul_assoc, toMvPowerSeries_mul_ofCoeffSeq, X_zero_mul_ofCoeffSeq,
    ofCoeffSeq_add]

/-- A polynomial `p`, viewed in `ℚ⟦x, q⟧`, is `p(q)`. -/
theorem toMvPowerSeries_coe (p : Polynomial ℚ) : 𝔦 (p : PowerSeries ℚ) = Polynomial.aeval 𝔮 p := by
  have h : (𝔦).comp (Polynomial.coeToPowerSeries.algHom ℚ) = Polynomial.aeval 𝔮 := by
    apply Polynomial.algHom_ext
    simp [Polynomial.coeToPowerSeries.algHom_apply]
  have := AlgHom.congr_fun h p
  simpa [Polynomial.coeToPowerSeries.algHom_apply] using this

/-- The embedding `ℚ⟦q⟧ → ℚ⟦x, q⟧` preserves constant coefficients. -/
theorem constantCoeff_toMvPowerSeries (f : PowerSeries ℚ) :
    constantCoeff (𝔦 f) = PowerSeries.constantCoeff f := by
  have := coeff_X_zero_pow_mul_toMvPowerSeries 0 f 0
  simpa using this

/-- The embedding `ℚ⟦q⟧ → ℚ⟦x, q⟧` commutes with inverses of series with nonzero constant
coefficient. -/
theorem toMvPowerSeries_inv (f : PowerSeries ℚ) (hf : PowerSeries.constantCoeff f ≠ 0) :
    𝔦 f⁻¹ = (𝔦 f)⁻¹ := by
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by rwa [constantCoeff_toMvPowerSeries]), ← map_mul,
    PowerSeries.inv_mul_cancel _ hf, map_one]

/-- The symmetry `(n k) = (n n-k)` over `ℚ`. -/
theorem qBinom_rat_eq_qBinom_sub {n k : ℕ} (h : k ≤ n) :
    qBinom ℚ n k = qBinom ℚ n (n - k) := by
  have h1 := qFactorial_eq_qBinom_mul ℚ h
  have h2 := qFactorial_eq_qBinom_mul ℚ (Nat.sub_le n k)
  rw [Nat.sub_sub_self h] at h2
  have hne : qFactorial ℚ k * qFactorial ℚ (n - k) ≠ 0 :=
    mul_ne_zero (qFactorial_ne_zero ℚ k) (qFactorial_ne_zero ℚ (n - k))
  refine mul_right_cancel₀ hne ?_
  rw [← mul_assoc, ← h1, h2]; ring

/-- The second q-Pascal recurrence `(n+1 m+1) = (n m) + q ^ (m+1) (n m+1)` over `ℚ`. -/
theorem qBinom_rat_succ_succ' (n m : ℕ) :
    qBinom ℚ (n + 1) (m + 1) = qBinom ℚ n m + Polynomial.X ^ (m + 1) * qBinom ℚ n (m + 1) := by
  rcases lt_trichotomy n m with h | rfl | h
  · rw [qBinom_eq_zero_of_lt ℚ (by omega), qBinom_eq_zero_of_lt ℚ h,
      qBinom_eq_zero_of_lt ℚ (by omega)]
    simp
  · rw [qBinom_self, qBinom_self, qBinom_eq_zero_of_lt ℚ (Nat.lt_succ_self n)]
    simp
  · obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
    rw [qBinom_rat_eq_qBinom_sub (show m + 1 ≤ m + d + 1 + 1 by omega),
      show m + d + 1 + 1 - (m + 1) = d + 1 by omega, qBinom_succ_succ,
      qBinom_rat_eq_qBinom_sub (show d + 1 ≤ m + d + 1 by omega),
      show m + d + 1 - (d + 1) = m by omega, show m + d + 1 - d = m + 1 by omega,
      qBinom_rat_eq_qBinom_sub (show d ≤ m + d + 1 by omega),
      show m + d + 1 - d = m + 1 by omega]

/-- The finite q-exponential identity in the form
`∏_{i=0}^{j} (1 - x c q ^ i) · ∑_k x ^ k c ^ k (j+k j) = 1`, for a power series `c` in `q`. -/
theorem prod_one_sub_mul_ofCoeffSeq_qBinom (c : PowerSeries ℚ) (j : ℕ) :
    (∏ i ∈ range (j + 1), (1 - 𝔵 * 𝔦 (c * PowerSeries.X ^ i))) *
      ofCoeffSeq (fun k => c ^ k * (qBinom ℚ (j + k) j : PowerSeries ℚ)) = 1 := by
  induction j with
  | zero =>
    rw [prod_range_one, one_sub_mul_ofCoeffSeq, ← ofCoeffSeq_single_zero_one]
    congr 1
    funext k
    rcases k with _ | k
    · simp
    · simp only [zero_add, qBinom_zero_right, Polynomial.coe_one, mul_one, pow_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
      ring
  | succ j ih =>
    rw [prod_range_succ, mul_assoc, one_sub_mul_ofCoeffSeq]
    refine Eq.trans (congrArg (fun F => (∏ i ∈ range (j + 1),
      (1 - 𝔵 * 𝔦 (c * PowerSeries.X ^ i))) * ofCoeffSeq F) (funext fun k => ?_)) ih
    rcases k with _ | k
    · simp [qBinom_self]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
      rw [show j + 1 + (k + 1) = (j + k + 1) + 1 by ring, qBinom_rat_succ_succ',
        show j + k + 1 = j + (k + 1) by ring, show j + 1 + k = j + (k + 1) by ring]
      push_cast
      ring

/-- The finite q-binomial theorem in the form
`∏_{i=1}^{j} (1 + x q ^ i) = ∑_k x ^ k q ^ (k+1 choose 2) (j k)`. -/
theorem prod_one_add_eq_ofCoeffSeq_qBinom (j : ℕ) :
    ∏ i ∈ range j, (1 + 𝔵 * 𝔦 (PowerSeries.X ^ (i + 1))) =
      ofCoeffSeq (fun k => PowerSeries.X ^ (k + 1).choose 2 * (qBinom ℚ j k : PowerSeries ℚ)) := by
  induction j with
  | zero =>
    rw [prod_range_zero, ← ofCoeffSeq_single_zero_one]
    congr 1
    funext k
    rcases k with _ | k
    · simp
    · simp [qBinom_eq_zero_of_lt ℚ (Nat.succ_pos k)]
  | succ j ih =>
    rw [prod_range_succ, ih, mul_comm, one_add_mul_ofCoeffSeq]
    congr 1
    funext k
    rcases k with _ | k
    · simp [qBinom_zero_right]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
      rw [qBinom_succ_succ]
      rcases le_or_gt k j with hk | hk
      · have hc : (k + 1 + 1).choose 2 = (k + 1).choose 2 + (k + 1) := by
          rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
        have hj : j + 1 = (k + 1) + (j - k) := by omega
        rw [hc, hj]
        push_cast
        ring
      · rw [qBinom_eq_zero_of_lt ℚ hk]
        simp

open PowerSeries.WithPiTopology in
/-- `(j+k j) → 1 / ((1 - q) ⋯ (1 - q ^ k))` coefficientwise as `j → ∞`. -/
theorem tendsto_qBinom_add_left (k : ℕ) :
    Filter.Tendsto (fun j => (qBinom ℚ (j + k) j : PowerSeries ℚ)) Filter.atTop
      (nhds (∏ i ∈ range k, (1 - PowerSeries.X ^ (i + 1)))⁻¹) := by
  rw [← powerSeries_card_length_le_eq, tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop n] with j hj
  rw [Polynomial.coeff_coe, coeff_qBinom_eq_numPartitionsBox, PowerSeries.coeff_mk,
    numPartitionsBox]
  congr 2
  refine Finset.filter_congr fun l _ => ?_
  exact ⟨fun h => ⟨h, fun i hi => (Nat.Partition.le_of_mem_parts hi).trans hj⟩, fun h => h.1⟩

open PowerSeries.WithPiTopology in
/-- `(j k) → 1 / ((1 - q) ⋯ (1 - q ^ k))` coefficientwise as `j → ∞`. -/
theorem tendsto_qBinom_left (k : ℕ) :
    Filter.Tendsto (fun j => (qBinom ℚ j k : PowerSeries ℚ)) Filter.atTop
      (nhds (∏ i ∈ range k, (1 - PowerSeries.X ^ (i + 1)))⁻¹) := by
  rw [← powerSeries_card_parts_le_eq, tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (k + n)] with j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = k + m := ⟨j - k, by omega⟩
  rw [Polynomial.coeff_coe, coeff_qBinom_eq_numPartitionsBox, PowerSeries.coeff_mk,
    numPartitionsBox]
  congr 2
  refine Finset.filter_congr fun l _ => ?_
  exact ⟨fun h => ⟨(card_parts_le l).trans (by omega), h⟩, fun h => h.2⟩

/-- A product `∏ (1 + x u_i(q))` converges when `u_i` has no terms of degree `< i`. -/
theorem multipliable_one_add_X_zero_mul (u : ℕ → PowerSeries ℚ)
    (hu : ∀ i, ∀ n < i, PowerSeries.coeff n (u i) = 0) :
    Multipliable fun i => 1 + 𝔵 * 𝔦 (u i) := by
  refine multipliable_one_add_of_tendsto_order_atTop_nhds_top ?_
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro n
  filter_upwards [Filter.eventually_ge_atTop n] with i hi
  refine lt_of_lt_of_le (b := ((i + 1 : ℕ) : ℕ∞)) (by exact_mod_cast Nat.lt_succ_of_le hi) ?_
  refine MvPowerSeries.le_order fun d hd => ?_
  rw [← pow_one 𝔵, coeff_X_zero_pow_mul_toMvPowerSeries]
  split_ifs with h0
  · apply hu
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    norm_cast at hd
    omega
  · rfl

/-- **Proposition 1.8.6(c)**, (1.83):
`∏_{i ≥ 1} (1 + x q ^ i) = ∑_{k ≥ 0} x ^ k q ^ (k+1 choose 2) / ((1 - q) ⋯ (1 - q ^ k))`, the
product and the series converging. -/
@[enumerative_combinatorics "prop_1_8_6c"]
theorem tprod_one_add_eq_tsum :
    Multipliable (fun i : ℕ => 1 + 𝔵 * 𝔮 ^ (i + 1)) ∧
      HasSum (fun k : ℕ => 𝔵 ^ k * 𝔮 ^ (k + 1).choose 2 * (∏ i ∈ range k, (1 - 𝔮 ^ (i + 1)))⁻¹)
        (∏' i : ℕ, (1 + 𝔵 * 𝔮 ^ (i + 1))) := by
  have hf : (fun i : ℕ => 1 + 𝔵 * 𝔮 ^ (i + 1)) =
      fun i => 1 + 𝔵 * 𝔦 (PowerSeries.X ^ (i + 1)) := by
    funext i; simp
  have hmult : Multipliable fun i : ℕ => 1 + 𝔵 * 𝔦 (PowerSeries.X ^ (i + 1)) :=
    multipliable_one_add_X_zero_mul _ fun i n hn => by
      rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
  rw [hf]
  refine ⟨hmult, ?_⟩
  set G : ℕ → PowerSeries ℚ := fun k => PowerSeries.X ^ (k + 1).choose 2 *
    (∏ i ∈ range k, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℚ))⁻¹
  have hS : Filter.Tendsto
      (fun j => ofCoeffSeq (fun k => PowerSeries.X ^ (k + 1).choose 2 *
        (qBinom ℚ j k : PowerSeries ℚ))) Filter.atTop (nhds (ofCoeffSeq G)) := by
    rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro e
    simp only [coeff_ofCoeffSeq, G]
    open PowerSeries.WithPiTopology in
    exact ((PowerSeries.WithPiTopology.continuous_coeff ℚ (e 1)).tendsto _).comp
      ((tendsto_qBinom_left (e 0)).const_mul _)
  have heq : ∏' i : ℕ, (1 + 𝔵 * 𝔦 (PowerSeries.X ^ (i + 1))) = ofCoeffSeq G :=
    tendsto_nhds_unique hmult.hasProd.tendsto_prod_nat
      (hS.congr fun j => (prod_one_add_eq_ofCoeffSeq_qBinom j).symm)
  rw [heq]
  refine (hasSum_ofCoeffSeq G).congr_fun fun k => ?_
  simp only [G, map_mul, map_pow, PowerSeries.toMvPowerSeries_X]
  rw [toMvPowerSeries_inv _ (by simp [map_prod]), map_prod]
  simp [mul_assoc]

open PowerSeries.WithPiTopology in
/-- `1 / ∏_{i ≥ 0} (1 - x c q ^ i) = ∑_k x ^ k c ^ k / ((1 - q) ⋯ (1 - q ^ k))`, for a power series
`c` in `q`, the product converging. -/
theorem inv_tprod_one_sub_eq_ofCoeffSeq (c : PowerSeries ℚ) :
    Multipliable (fun i : ℕ => 1 - 𝔵 * 𝔦 (c * PowerSeries.X ^ i)) ∧
      (∏' i : ℕ, (1 - 𝔵 * 𝔦 (c * PowerSeries.X ^ i)))⁻¹ =
        ofCoeffSeq (fun k => c ^ k * (∏ i ∈ range k, (1 - PowerSeries.X ^ (i + 1)))⁻¹) := by
  have hmult : Multipliable (fun i : ℕ => 1 - 𝔵 * 𝔦 (c * PowerSeries.X ^ i)) := by
    have := multipliable_one_add_X_zero_mul (fun i => -(c * PowerSeries.X ^ i)) fun i n hn => by
      rw [map_neg, PowerSeries.coeff_mul_X_pow', if_neg (by omega), neg_zero]
    simpa only [map_neg, mul_neg, ← sub_eq_add_neg] using this
  refine ⟨hmult, ?_⟩
  set Q := ∏' i : ℕ, (1 - 𝔵 * 𝔦 (c * PowerSeries.X ^ i))
  set S := ofCoeffSeq (fun k => c ^ k * (∏ i ∈ range k, (1 - PowerSeries.X ^ (i + 1)))⁻¹)
  have hQ : Filter.Tendsto (fun j => ∏ i ∈ range (j + 1), (1 - 𝔵 * 𝔦 (c * PowerSeries.X ^ i)))
      Filter.atTop (nhds Q) :=
    hmult.hasProd.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hS : Filter.Tendsto
      (fun j => ofCoeffSeq (fun k => c ^ k * (qBinom ℚ (j + k) j : PowerSeries ℚ)))
      Filter.atTop (nhds S) := by
    rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro e
    simp only [coeff_ofCoeffSeq, S]
    exact ((PowerSeries.WithPiTopology.continuous_coeff ℚ (e 1)).tendsto _).comp
      ((tendsto_qBinom_add_left (e 0)).const_mul (c ^ e 0))
  have hQS : Q * S = 1 := tendsto_nhds_unique (hQ.mul hS)
    (tendsto_const_nhds.congr fun j => (prod_one_sub_mul_ofCoeffSeq_qBinom c j).symm)
  have hcc : constantCoeff Q ≠ 0 := by
    have := congrArg constantCoeff hQS
    rw [map_mul, map_one] at this
    exact left_ne_zero_of_mul_eq_one this
  exact ((MvPowerSeries.eq_inv_iff_mul_eq_one hcc).mpr (by rw [mul_comm]; exact hQS)).symm

/-- The q-exponential function:
`1 / ∏_{i ≥ 0} (1 - x q ^ i) = ∑_{k ≥ 0} x ^ k / ((1 - q) ⋯ (1 - q ^ k))`. -/
@[enumerative_combinatorics "lem_1_8_p73_q_exp"]
theorem inv_tprod_one_sub_eq_tsum_qExp :
    (∏' i : ℕ, (1 - 𝔵 * 𝔮 ^ i))⁻¹ =
      ∑' k : ℕ, 𝔵 ^ k * (∏ i ∈ range k, (1 - 𝔮 ^ (i + 1)))⁻¹ := by
  have hf : (fun i : ℕ => 1 - 𝔵 * 𝔮 ^ i) = fun i => 1 - 𝔵 * 𝔦 (1 * PowerSeries.X ^ i) := by
    funext i; simp
  rw [hf, (inv_tprod_one_sub_eq_ofCoeffSeq 1).2, ← (hasSum_ofCoeffSeq _).tsum_eq]
  congr 1
  funext k
  rw [one_pow, one_mul, toMvPowerSeries_inv _ (by simp [map_prod]), map_prod]
  simp

/-- `(1 - q) ^ k / ((1 - q) ⋯ (1 - q ^ k)) = 1 / (k)!`,
the constant term of `(k)!` being nonzero. -/
theorem one_sub_X_pow_mul_inv_eq_inv_qFactorial (k : ℕ) :
    PowerSeries.constantCoeff (qFactorial ℚ k : PowerSeries ℚ) ≠ 0 ∧
      (1 - PowerSeries.X) ^ k * (∏ i ∈ range k, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℚ))⁻¹ =
        ((qFactorial ℚ k : PowerSeries ℚ))⁻¹ := by
  have hpoly : qFactorial ℚ k * (1 - Polynomial.X) ^ k =
      ∏ i ∈ range k, (1 - Polynomial.X ^ (i + 1)) := by
    rw [qFactorial, ← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [qNat, mul_comm, mul_neg_geom_sum]
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) hpoly
  simp only [map_mul, map_pow, map_prod, map_sub, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X] at h
  have hL : PowerSeries.constantCoeff
      (∏ i ∈ range k, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℚ)) = 1 := by
    simp [map_prod]
  have hcc : PowerSeries.constantCoeff (qFactorial ℚ k : PowerSeries ℚ) ≠ 0 := by
    have := congrArg PowerSeries.constantCoeff h
    rw [map_mul, hL] at this
    exact left_ne_zero_of_mul_eq_one this
  refine ⟨hcc, (PowerSeries.eq_inv_iff_mul_eq_one hcc).mpr ?_⟩
  rw [show ∀ a b c : PowerSeries ℚ, a * b * c = b * (c * a) from fun a b c => by ring, h,
    PowerSeries.inv_mul_cancel _ (by rw [hL]; exact one_ne_zero)]

/-- (1.85): `1 / ∏_{i ≥ 0} (1 - x (1 - q) q ^ i) = ∑_{k ≥ 0} x ^ k / (k)!`. -/
@[enumerative_combinatorics "lem_1_8_p74_q_exp_factorial"]
theorem inv_tprod_one_sub_eq_tsum_qFactorial :
    (∏' i : ℕ, (1 - 𝔵 * (1 - 𝔮) * 𝔮 ^ i))⁻¹ =
      ∑' k : ℕ, 𝔵 ^ k * (Polynomial.aeval 𝔮 (qFactorial ℚ k))⁻¹ := by
  have hf : (fun i : ℕ => 1 - 𝔵 * (1 - 𝔮) * 𝔮 ^ i) =
      fun i => 1 - 𝔵 * 𝔦 ((1 - PowerSeries.X) * PowerSeries.X ^ i) := by
    funext i; simp [mul_assoc]
  rw [hf, (inv_tprod_one_sub_eq_ofCoeffSeq _).2, ← (hasSum_ofCoeffSeq _).tsum_eq]
  congr 1
  funext k
  obtain ⟨hcc, heq⟩ := one_sub_X_pow_mul_inv_eq_inv_qFactorial k
  rw [heq, toMvPowerSeries_inv _ hcc, toMvPowerSeries_coe]

/-- The finite q-exponential identity:
`1 / ∏_{i=0}^{j} (1 - x q ^ i) = ∑_{k ≥ 0} x ^ k (j+k j)`. -/
@[enumerative_combinatorics "lem_1_8_p74_finite_q_exp"]
theorem inv_prod_one_sub_eq_tsum_qBinom (j : ℕ) :
    (∏ i ∈ range (j + 1), (1 - 𝔵 * 𝔮 ^ i))⁻¹ =
      ∑' k : ℕ, 𝔵 ^ k * Polynomial.aeval 𝔮 (qBinom ℚ (j + k) j) := by
  have h := prod_one_sub_mul_ofCoeffSeq_qBinom 1 j
  have hf : ∀ i : ℕ, 1 - 𝔵 * 𝔦 (1 * PowerSeries.X ^ i) = 1 - 𝔵 * 𝔮 ^ i := fun i => by simp
  simp only [hf] at h
  have hcc : constantCoeff (∏ i ∈ range (j + 1), (1 - 𝔵 * 𝔮 ^ i)) ≠ 0 := by
    have := congrArg constantCoeff h
    rw [map_mul, map_one] at this
    exact left_ne_zero_of_mul_eq_one this
  rw [← (MvPowerSeries.eq_inv_iff_mul_eq_one hcc).mpr (by rw [mul_comm]; exact h),
    ← (hasSum_ofCoeffSeq _).tsum_eq]
  congr 1
  funext k
  rw [one_pow, one_mul, toMvPowerSeries_coe]

end TwoVariables

end EnumerativeCombinatorics
