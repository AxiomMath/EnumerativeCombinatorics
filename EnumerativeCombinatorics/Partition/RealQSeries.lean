/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Partition.QBinomial
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Auxiliary q-series identities for the cycle indicator of `Mat(n, q)`

Real-valued `q`-series facts used for Lemma 1.10.9 of Stanley, *Enumerative Combinatorics*
Vol. 1: for a real `0 ≤ u < 1`, write `(u)_m = (1 - u) ⋯ (1 - u^m)` (`bracketFactorial u m`) and
`[a, b]_u` for the Gaussian coefficient, the value `(qBinom ℝ a b).eval u` of the `q`-binomial
coefficient at `u` (`eval_qBinom_eq_ite`: it is `(u)_a / ((u)_b (u)_{a-b})` for `b ≤ a`).

* the coefficients of the partial products `∏_{r < N} (1 - u^{r+1} x)^{-1}` are
  `u^k ∏_{i < k} (1 - u^{N+i}) / (u)_k`, and tend to `u^k / (u)_k`;
* a product of real power series with nonnegative coefficients and constant term `1`
  converges coefficientwise once its partial products over `range N` do;
* the identity `∑_{b ≤ a} [a, b]_u u^{b^2} x^b ∏_{b ≤ r < a} (1 - u^{r+1} x) = 1`;
* removing the first column of a partition, `w(λ) = u^{ℓ(λ)^2} / (u)_{m_1(λ)} · w(λ⁻)` for the
  weight `w(λ) = u^{⟨λ', λ'⟩} / ∏_i (u)_{m_i(λ)}`, and hence `∑_{λ ⊢ n} w(λ) = u^n / (u)_n`.

## Main results

* `EnumerativeCombinatorics.hasProd_of_tendsto_coeff_prod_range`
* `EnumerativeCombinatorics.tendsto_coeff_qInvProd`
* `EnumerativeCombinatorics.sum_durfeeWeight`
-/

@[expose] public section

open PowerSeries Finset Filter

namespace EnumerativeCombinatorics

/-- `(x; x)_{m+1} = (x; x)_m (1 - x^{m+1})`. -/
lemma bracketFactorial_succ {A : Type*} [CommRing A] (x : A) (m : ℕ) :
    bracketFactorial x (m + 1) = bracketFactorial x m * (1 - x ^ (m + 1)) := by
  simp [bracketFactorial, prod_range_succ]

/-- For `0 ≤ u < 1` and `m ≠ 0`, `1 - u^m` is positive. -/
lemma one_sub_pow_pos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {m : ℕ} (hm : m ≠ 0) :
    0 < 1 - u ^ m := by
  have := pow_lt_one₀ hu0 hu1 hm; linarith

/-- For `0 ≤ u < 1`, `(u; u)_m` is positive. -/
lemma bracketFactorial_pos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (m : ℕ) : 0 < bracketFactorial u m :=
  prod_pos fun i _ => one_sub_pow_pos hu0 hu1 (Nat.succ_ne_zero i)

/-- For `0 ≤ u < 1`, `(u; u)_m` is nonzero. -/
lemma bracketFactorial_ne_zero {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (m : ℕ) :
    bracketFactorial u m ≠ 0 :=
  (bracketFactorial_pos hu0 hu1 m).ne'

/-- `∏_{1 ≤ i ≤ m} (1 - u^i) = (u; u)_m`. -/
lemma prod_Icc_one_sub_pow_eq_bracketFactorial (u : ℝ) (m : ℕ) :
    ∏ i ∈ Icc 1 m, (1 - u ^ i) = bracketFactorial u m := by
  rw [show Icc 1 m = Ico 1 (m + 1) from rfl, prod_Ico_eq_prod_range, bracketFactorial]
  simp [add_comm]

/-- The inverse of `1 - a X` is the geometric series `∑_m a^m X^m`. -/
lemma one_sub_C_mul_X_inv (a : ℝ) :
    (1 - C a * X : ℝ⟦X⟧)⁻¹ = mk fun m => a ^ m := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  ext n
  rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm _ (C a), mul_assoc]
  rcases n with _ | n
  · simp
  · rw [coeff_C_mul, coeff_succ_mul_X]; simp [pow_succ']

/-- Partial products `∏_{r < N} (1 - u^{r+1} X)^{-1}`. -/
noncomputable def qInvProd (u : ℝ) (N : ℕ) : ℝ⟦X⟧ :=
  ∏ r ∈ range N, (1 - C (u ^ (r + 1)) * X)⁻¹

/-- `qInvProd u N` is the inverse of `∏_{r < N} (1 - u^{r+1} X)`. -/
lemma qInvProd_mul_prod (u : ℝ) (N : ℕ) :
    qInvProd u N * ∏ r ∈ range N, (1 - C (u ^ (r + 1)) * X) = 1 := by
  rw [qInvProd, ← prod_mul_distrib]
  exact prod_eq_one fun r _ => PowerSeries.inv_mul_cancel _ (by simp)

/-- For `0 ≤ u < 1`, the `k`-th coefficient of `∏_{r < N} (1 - u^{r+1} X)^{-1}` is
`u^k ∏_{i < k} (1 - u^{N+i}) / (u; u)_k`. -/
lemma coeff_qInvProd {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (N k : ℕ) :
    coeff k (qInvProd u N) = u ^ k * (∏ i ∈ range k, (1 - u ^ (N + i))) / bracketFactorial u k := by
  induction N generalizing k with
  | zero =>
    rcases k with _ | k
    · simp [qInvProd, bracketFactorial]
    · simp [qInvProd, prod_range_succ']
  | succ N ih =>
    have hP : qInvProd u (N + 1) =
        mk (fun k => u ^ k * (∏ i ∈ range k, (1 - u ^ (N + 1 + i))) / bracketFactorial u k) := by
      have key :
          (mk fun k => u ^ k * (∏ i ∈ range k, (1 - u ^ (N + 1 + i))) / bracketFactorial u k) *
          (1 - C (u ^ (N + 1)) * X) = qInvProd u N := by
        ext k
        rw [ih, mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm _ (C _), mul_assoc]
        rcases k with _ | k
        · simp [bracketFactorial]
        · rw [coeff_C_mul, coeff_succ_mul_X, coeff_mk, coeff_mk]
          rw [prod_range_succ, prod_range_succ', bracketFactorial_succ]
          have h1 := bracketFactorial_ne_zero hu0 hu1 k
          have h2 : 1 - u ^ (k + 1) ≠ 0 := (one_sub_pow_pos hu0 hu1 (Nat.succ_ne_zero k)).ne'
          have h3 : ∀ x, N + (x + 1) = N + 1 + x := fun x => by omega
          rw [show (∏ x ∈ range k, (1 - u ^ (N + (x + 1)))) =
            ∏ x ∈ range k, (1 - u ^ (N + 1 + x)) from prod_congr rfl fun x _ => by rw [h3]]
          field_simp
          ring
      rw [qInvProd, prod_range_succ, ← qInvProd, ← key, mul_assoc,
        PowerSeries.mul_inv_cancel _ (by simp), mul_one]
    rw [hP, coeff_mk]

/-- For `0 ≤ u < 1`, the `k`-th coefficient of `∏_{r < N} (1 - u^{r+1} X)^{-1}` tends to
`u^k / (u; u)_k` as `N → ∞`. -/
lemma tendsto_coeff_qInvProd {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (k : ℕ) :
    Tendsto (fun N => coeff k (qInvProd u N)) atTop (nhds (u ^ k / bracketFactorial u k)) := by
  simp_rw [coeff_qInvProd hu0 hu1]
  have : Tendsto (fun N => ∏ i ∈ range k, (1 - u ^ (N + i))) atTop
      (nhds (∏ i ∈ range k, (1 - 0 : ℝ))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    refine tendsto_const_nhds.sub ?_
    simp_rw [pow_add]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1).mul_const (u ^ i)
  simpa using (this.const_mul (u ^ k)).div_const (bracketFactorial u k)

/-- A product of real power series with nonnegative coefficients has nonnegative coefficients. -/
lemma coeff_mul_nonneg {p q : ℝ⟦X⟧} (hp : ∀ n, 0 ≤ coeff n p) (hq : ∀ n, 0 ≤ coeff n q) (n : ℕ) :
    0 ≤ coeff n (p * q) := by
  rw [coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

/-- If `p` and `q` have nonnegative coefficients and `q` has constant term `1`, then each
coefficient of `p` is at most the corresponding coefficient of `p * q`. -/
lemma coeff_le_coeff_mul {p q : ℝ⟦X⟧} (hp : ∀ n, 0 ≤ coeff n p) (hq : ∀ n, 0 ≤ coeff n q)
    (hq1 : constantCoeff q = 1) (n : ℕ) : coeff n p ≤ coeff n (p * q) := by
  rw [coeff_mul]
  have hmem : (n, 0) ∈ antidiagonal n := by simp
  have := single_le_sum (f := fun x : ℕ × ℕ => coeff x.1 p * coeff x.2 q)
    (fun x _ => mul_nonneg (hp _) (hq _)) hmem
  simpa [hq1] using this

/-- A finite product of real power series with nonnegative coefficients has nonnegative
coefficients. -/
lemma coeff_prod_nonneg {f : ℕ → ℝ⟦X⟧} (hf0 : ∀ r n, 0 ≤ coeff n (f r)) (s : Finset ℕ) (n : ℕ) :
    0 ≤ coeff n (∏ r ∈ s, f r) := by
  induction s using Finset.induction_on generalizing n with
  | empty => rw [prod_empty, coeff_one]; split_ifs <;> norm_num
  | insert a s ha ih => rw [prod_insert ha]; exact coeff_mul_nonneg (hf0 a) ih n

open PowerSeries.WithPiTopology in
/-- A product of power series with nonnegative real coefficients and constant term `1`
converges coefficientwise as soon as its partial products over `range N` do. -/
lemma hasProd_of_tendsto_coeff_prod_range {f : ℕ → ℝ⟦X⟧} (hf0 : ∀ r n, 0 ≤ coeff n (f r))
    (hf1 : ∀ r, constantCoeff (f r) = 1) {g : ℝ⟦X⟧}
    (hg : ∀ n, Tendsto (fun N => coeff n (∏ r ∈ range N, f r)) atTop (nhds (coeff n g))) :
    HasProd f g := by
  unfold HasProd
  simp only [SummationFilter.unconditional_filter]
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  have hmono : Monotone fun s : Finset ℕ => coeff n (∏ r ∈ s, f r) := by
    intro s t hst
    simp only
    rw [← prod_sdiff hst, mul_comm]
    exact coeff_le_coeff_mul (coeff_prod_nonneg hf0 s) (coeff_prod_nonneg hf0 _)
      (by rw [map_prod]; exact prod_eq_one fun r _ => hf1 r) n
  have hle : ∀ s : Finset ℕ, coeff n (∏ r ∈ s, f r) ≤ coeff n g := by
    intro s
    obtain ⟨M, hM⟩ : ∃ M, s ⊆ range M :=
      ⟨s.sup id + 1, fun x hx => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hx))⟩
    exact (hmono hM).trans ((hmono.comp fun a b h => range_mono h).ge_of_tendsto (hg n) M)
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun s => (hle s).trans_lt hb⟩
  obtain ⟨N, hN⟩ := ((hg n).eventually (lt_mem_nhds ha)).exists
  filter_upwards [eventually_ge_atTop (range N)] with s hs
  exact hN.trans_le (hmono hs)

/-- `(1 - x)^n (n)!_x = (x; x)_n`: the `q`-factorial evaluated at `x`, times `(1 - x)^n`, is
the `q`-Pochhammer symbol `bracketFactorial x n`. -/
lemma one_sub_pow_mul_eval_qFactorial {A : Type*} [CommRing A] (x : A) (n : ℕ) :
    (1 - x) ^ n * (qFactorial A n).eval x = bracketFactorial x n := by
  induction n with
  | zero => simp [qFactorial, bracketFactorial]
  | succ n ih =>
    rw [qFactorial_succ, Polynomial.eval_mul, bracketFactorial_succ, ← ih, qNat,
      Polynomial.eval_finsetSum, ← mul_neg_geom_sum]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    ring

/-- For `0 ≤ u < 1`, the value at `u` of the `q`-binomial coefficient `qBinom ℝ a b` is the
Gaussian coefficient `[a, b]_u = (u)_a / ((u)_b (u)_{a-b})`, and `0` for `b > a`. -/
lemma eval_qBinom_eq_ite {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (a b : ℕ) :
    (qBinom ℝ a b).eval u =
      if b ≤ a then bracketFactorial u a / (bracketFactorial u b * bracketFactorial u (a - b))
      else 0 := by
  split_ifs with h
  · have hb := bracketFactorial_ne_zero hu0 hu1
    rw [eq_div_iff (mul_ne_zero (hb b) (hb (a - b))), ← one_sub_pow_mul_eval_qFactorial,
      ← one_sub_pow_mul_eval_qFactorial, ← one_sub_pow_mul_eval_qFactorial,
      qFactorial_eq_qBinom_mul ℝ h, ← Nat.add_sub_cancel' h, Nat.add_sub_cancel_left, pow_add]
    simp only [Polynomial.eval_mul]
    ring
  · rw [qBinom_eq_zero_of_lt ℝ (by omega), Polynomial.eval_zero]

/-- The `q`-Pascal recurrence at a real `0 ≤ u < 1`, in the form
`[a + 1, b + 1]_u = u^{b+1} [a, b + 1]_u + [a, b]_u`. -/
lemma eval_qBinom_succ_succ {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (a b : ℕ) :
    (qBinom ℝ (a + 1) (b + 1)).eval u =
      u ^ (b + 1) * (qBinom ℝ a (b + 1)).eval u + (qBinom ℝ a b).eval u := by
  rcases lt_trichotomy (b + 1) a with h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, a = b + 1 + t + 1 := ⟨a - b - 2, by omega⟩
    have e1 : b + 1 + t + 1 + 1 - (b + 1) = t + 1 + 1 := by omega
    have e2 : b + 1 + t + 1 - (b + 1) = t + 1 := by omega
    have e3 : b + 1 + t + 1 - b = t + 1 + 1 := by omega
    simp only [eval_qBinom_eq_ite hu0 hu1, show b + 1 ≤ b + 1 + t + 1 + 1 by omega,
      show b + 1 ≤ b + 1 + t + 1 by omega, show b ≤ b + 1 + t + 1 by omega, if_true, e1, e2, e3]
    have hp := bracketFactorial_ne_zero hu0 hu1
    rw [bracketFactorial_succ u (b + 1 + t + 1), bracketFactorial_succ u b,
      bracketFactorial_succ u (t + 1)]
    have h1 := one_sub_pow_pos hu0 hu1 (m := b + 1) (by omega)
    have h2 := one_sub_pow_pos hu0 hu1 (m := t + 1 + 1) (by omega)
    have h4 := hp b; have h5 := hp (t + 1); have h6 := hp (b + 1 + t + 1)
    field_simp
    ring
  · subst h
    rw [qBinom_self, Polynomial.eval_one, mul_one]
    simp only [eval_qBinom_eq_ite hu0 hu1, show b + 1 ≤ b + 1 + 1 by omega,
      show b ≤ b + 1 by omega, if_true, show b + 1 + 1 - (b + 1) = 0 + 1 by omega,
      show b + 1 - b = 0 + 1 by omega]
    have hp := bracketFactorial_ne_zero hu0 hu1
    rw [bracketFactorial_succ u (b + 1), bracketFactorial_succ u b, bracketFactorial_succ u 0,
      show bracketFactorial u 0 = 1 by simp [bracketFactorial]]
    have h1 := one_sub_pow_pos hu0 hu1 (m := b + 1) (by omega)
    have h2 := one_sub_pow_pos hu0 hu1 (m := b + 1 + 1) (by omega)
    have h3 := one_sub_pow_pos hu0 hu1 (m := 0 + 1) (by omega)
    have h4 := hp b
    field_simp
    ring
  · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [qBinom_eq_zero_of_lt ℝ (by omega : a + 1 < b + 1),
        qBinom_eq_zero_of_lt ℝ (by omega : a < b + 1), qBinom_eq_zero_of_lt ℝ h]
      simp
    · rw [qBinom_eq_zero_of_lt ℝ (Nat.lt_succ_self a)]
      simp

/-- `∏_{b ≤ r < a} (1 - u^{r+1} x)`. -/
noncomputable def qShiftProd (u : ℝ) (x : ℝ⟦X⟧) (b a : ℕ) : ℝ⟦X⟧ :=
  ∏ r ∈ Ico b a, (1 - C (u ^ (r + 1)) * x)

/-- Shifting both endpoints:
`∏_{c+1 ≤ r < a+1} (1 - u^{r+1} x) = ∏_{c ≤ r < a} (1 - u^{r+1} (u x))`. -/
lemma qShiftProd_succ_succ (u : ℝ) (x : ℝ⟦X⟧) (c a : ℕ) :
    qShiftProd u x (c + 1) (a + 1) = qShiftProd u (C u * x) c a := by
  rw [qShiftProd, qShiftProd, ← prod_Ico_add']
  refine prod_congr rfl fun r _ => ?_
  rw [← mul_assoc, ← map_mul, ← pow_succ]

/-- For `c ≤ a`,
`∏_{c ≤ r < a+1} (1 - u^{r+1} x) = (1 - u^{c+1} x) ∏_{c ≤ r < a} (1 - u^{r+1} (u x))`. -/
lemma qShiftProd_of_le (u : ℝ) (x : ℝ⟦X⟧) {c a : ℕ} (h : c ≤ a) :
    qShiftProd u x c (a + 1) = (1 - C (u ^ (c + 1)) * x) * qShiftProd u (C u * x) c a := by
  rw [qShiftProd, prod_eq_prod_Ico_succ_bot (by omega), ← qShiftProd, qShiftProd_succ_succ]

/-- `∑_{b ≤ a} [a, b]_u u^{b^2} x^b ∏_{b ≤ r < a} (1 - u^{r+1} x) = 1`, i.e.
`1/(xu; u)_a = ∑_b [a, b]_u u^{b^2} x^b / (xu; u)_b`. -/
lemma sum_eval_qBinom_mul_qShiftProd {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (a : ℕ) (x : ℝ⟦X⟧) :
    ∑ b ∈ range (a + 1),
      C ((qBinom ℝ a b).eval u * u ^ (b ^ 2)) * x ^ b * qShiftProd u x b a = 1 := by
  induction a generalizing x with
  | zero => simp [qShiftProd]
  | succ a ih =>
    set h : ℕ → ℝ⟦X⟧ := fun c =>
      C ((qBinom ℝ a c).eval u * u ^ c * u ^ (c ^ 2)) * x ^ c * qShiftProd u x c (a + 1) with hh
    set k : ℕ → ℝ⟦X⟧ := fun c =>
      C ((qBinom ℝ a c).eval u * u ^ ((c + 1) ^ 2)) * x ^ (c + 1) *
        qShiftProd u x (c + 1) (a + 1) with hk
    have hg : ∀ b, C ((qBinom ℝ (a + 1) (b + 1)).eval u * u ^ ((b + 1) ^ 2)) * x ^ (b + 1) *
        qShiftProd u x (b + 1) (a + 1) = h (b + 1) + k b := by
      intro b
      rw [eval_qBinom_succ_succ hu0 hu1, hh, hk]
      simp only [map_mul, map_add, map_pow]
      ring
    have hIH : ∀ c ∈ range (a + 1), C ((qBinom ℝ a c).eval u * u ^ (c ^ 2)) * (C u * x) ^ c *
        qShiftProd u (C u * x) c a = h c + k c := by
      intro c hc
      have hc : c ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hc)
      rw [hh, hk]
      simp only
      rw [qShiftProd_of_le u x hc, qShiftProd_succ_succ]
      simp only [map_mul, map_pow]
      ring
    rw [sum_range_succ', ← ih (C u * x), sum_congr rfl hIH, sum_add_distrib]
    simp only [hg, sum_add_distrib]
    have h0 :
        C ((qBinom ℝ (a + 1) 0).eval u * u ^ (0 ^ 2)) * x ^ 0 * qShiftProd u x 0 (a + 1) = h 0 := by
      rw [hh]; simp
    have ha : h (a + 1) = 0 := by rw [hh]; simp [qBinom_eq_zero_of_lt ℝ (Nat.lt_succ_self a)]
    rw [h0, add_right_comm, ← sum_range_succ' h, sum_range_succ, ha, add_zero]

/-- `G_a = (u)_a^{-1} ∏_{r < a} (1 - u^{r+1} X)^{-1}`. -/
noncomputable def qGenSeries (u : ℝ) (a : ℕ) : ℝ⟦X⟧ := C (bracketFactorial u a)⁻¹ * qInvProd u a

/-- For `b ≤ a`, `∏_{b ≤ r < a} (1 - u^{r+1} X) · ∏_{r < a} (1 - u^{r+1} X)^{-1}` equals
`∏_{r < b} (1 - u^{r+1} X)^{-1}`. -/
lemma qShiftProd_X_mul_qInvProd (u : ℝ) {b a : ℕ} (h : b ≤ a) :
    qShiftProd u X b a * qInvProd u a = qInvProd u b := by
  rw [qInvProd, ← prod_range_mul_prod_Ico _ h, ← qInvProd, qShiftProd, mul_left_comm,
    ← prod_mul_distrib, prod_eq_one fun r _ => PowerSeries.mul_inv_cancel _ (by simp), mul_one]

/-- For `0 ≤ u < 1`, `G_a = ∑_{b ≤ a} u^{b^2} X^b G_b / (u; u)_{a-b}`. -/
lemma qGenSeries_eq_sum {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (a : ℕ) :
    qGenSeries u a = ∑ b ∈ range (a + 1),
      C (u ^ (b ^ 2) / bracketFactorial u (a - b)) * X ^ b * qGenSeries u b := by
  conv_lhs => rw [← mul_one (qGenSeries u a), ← sum_eval_qBinom_mul_qShiftProd hu0 hu1 a X, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb : b ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hb)
  have e : qGenSeries u a * (C ((qBinom ℝ a b).eval u * u ^ (b ^ 2)) * X ^ b * qShiftProd u X b a) =
      C ((bracketFactorial u a)⁻¹ * ((qBinom ℝ a b).eval u * u ^ (b ^ 2))) * X ^ b *
        (qShiftProd u X b a * qInvProd u a) := by
    rw [qGenSeries]; simp only [map_mul]; ring
  have hs : (bracketFactorial u a)⁻¹ * ((qBinom ℝ a b).eval u * u ^ (b ^ 2)) =
      u ^ (b ^ 2) / bracketFactorial u (a - b) * (bracketFactorial u b)⁻¹ := by
    have := bracketFactorial_ne_zero hu0 hu1
    rw [eval_qBinom_eq_ite hu0 hu1, if_pos hb]
    field_simp [this a, this b, this (a - b)]
  rw [e, qShiftProd_X_mul_qInvProd u hb, qGenSeries, hs, map_mul]
  ring

/-- For `0 ≤ u < 1`, the `n`-th coefficient of `G_a` is
`∑_{b ≤ a} u^{b^2} / (u; u)_{a-b} · [X^{n-b}] G_b`, the terms with `b > n` being `0`. -/
lemma coeff_qGenSeries {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (a n : ℕ) :
    coeff n (qGenSeries u a) = ∑ b ∈ range (a + 1),
      u ^ (b ^ 2) / bracketFactorial u (a - b) *
        if b ≤ n then coeff (n - b) (qGenSeries u b) else 0 := by
  conv_lhs => rw [qGenSeries_eq_sum hu0 hu1 a]
  rw [map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']

/-- The constant coefficient of `G_a` is `(u; u)_a^{-1}`. -/
lemma coeff_zero_qGenSeries (u : ℝ) (a : ℕ) :
    coeff 0 (qGenSeries u a) = (bracketFactorial u a)⁻¹ := by
  rw [qGenSeries, coeff_C_mul, coeff_zero_eq_constantCoeff, qInvProd, map_prod]
  rw [prod_eq_one fun r _ => ?_, mul_one]
  rw [one_sub_C_mul_X_inv]; simp

/-- `G_0 = 1`. -/
lemma qGenSeries_zero (u : ℝ) : qGenSeries u 0 = 1 := by
  simp [qGenSeries, qInvProd, bracketFactorial]

/-- For `0 ≤ u < 1`, `(u; u)_a [X^n] G_a = [X^n] ∏_{r < a} (1 - u^{r+1} X)^{-1}`. -/
lemma bracketFactorial_mul_coeff_qGenSeries {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (a n : ℕ) :
    bracketFactorial u a * coeff n (qGenSeries u a) = coeff n (qInvProd u a) := by
  rw [qGenSeries, coeff_C_mul, ← mul_assoc, mul_inv_cancel₀ (bracketFactorial_ne_zero hu0 hu1 a),
    one_mul]

/-- Remove the first column of a partition (given by its multiset of parts). -/
def partsDecr (s : Multiset ℕ) : Multiset ℕ := (s.filter (2 ≤ ·)).map (· - 1)

/-- Add a first column of length `card μ + k` to a partition `μ`. -/
def partsIncr (μ : Multiset ℕ) (k : ℕ) : Multiset ℕ := μ.map (· + 1) + Multiset.replicate k 1

/-- For a multiset of positive parts, adding back the first column, of length the number of
parts, to the partition with its first column removed recovers it. -/
lemma partsIncr_partsDecr {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) :
    partsIncr (partsDecr s) (s.count 1) = s := by
  rw [partsIncr, partsDecr, Multiset.map_map, ← Multiset.filter_eq']
  have h1 : Multiset.map ((· + 1) ∘ (· - 1)) (s.filter (2 ≤ ·)) = s.filter (2 ≤ ·) := by
    conv_rhs => rw [← Multiset.map_id (s.filter (2 ≤ ·))]
    refine Multiset.map_congr rfl fun x hx => ?_
    have := (Multiset.mem_filter.1 hx).2
    simp only [Function.comp, id]; omega
  rw [h1]
  have h2 : s.filter (fun x => x = 1) = s.filter (fun x => ¬ 2 ≤ x) :=
    Multiset.filter_congr fun x hx => by have := hs x hx; omega
  rw [h2, Multiset.filter_add_not]

/-- For a multiset of positive parts `μ`, removing the first column of `partsIncr μ k`
gives `μ`. -/
lemma partsDecr_partsIncr {μ : Multiset ℕ} (hμ : ∀ x ∈ μ, 0 < x) (k : ℕ) :
    partsDecr (partsIncr μ k) = μ := by
  rw [partsDecr, partsIncr, Multiset.filter_add]
  rw [Multiset.filter_eq_self.2 (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; have := hμ y hy; omega),
    Multiset.filter_eq_nil.2 (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; omega),
    add_zero, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id μ]
  exact Multiset.map_congr rfl fun x _ => by simp

/-- For a multiset of positive parts `μ`, `partsIncr μ k` has exactly `k` parts equal to `1`. -/
lemma count_one_partsIncr {μ : Multiset ℕ} (hμ : ∀ x ∈ μ, 0 < x) (k : ℕ) :
    (partsIncr μ k).count 1 = k := by
  rw [partsIncr, Multiset.count_add, Multiset.count_replicate_self,
    Multiset.count_eq_zero.2 (fun h => ?_), zero_add]
  obtain ⟨y, hy, hy1⟩ := Multiset.mem_map.1 h
  have := hμ y hy; omega

/-- `partsIncr μ k` has `card μ + k` parts. -/
lemma card_partsIncr (μ : Multiset ℕ) (k : ℕ) : (partsIncr μ k).card = μ.card + k := by
  simp [partsIncr]

/-- The parts of `partsIncr μ k` sum to `sum μ + card μ + k`. -/
lemma sum_partsIncr (μ : Multiset ℕ) (k : ℕ) : (partsIncr μ k).sum = μ.sum + μ.card + k := by
  simp [partsIncr, Multiset.sum_map_add]

/-- Every part of `partsIncr μ k` is positive. -/
lemma pos_of_mem_partsIncr {μ : Multiset ℕ} {k x : ℕ} (hx : x ∈ partsIncr μ k) : 0 < x := by
  rcases Multiset.mem_add.1 hx with h | h
  · obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 h; omega
  · rw [Multiset.eq_of_mem_replicate h]; omega

/-- Every part of `partsDecr s` is positive. -/
lemma pos_of_mem_partsDecr {s : Multiset ℕ} {x : ℕ} (hx : x ∈ partsDecr s) : 0 < x := by
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  have := (Multiset.mem_filter.1 hy).2; omega

/-- The number of parts of `partsIncr μ k` that are at least `j + 2` equals the number of parts
of `μ` that are at least `j + 1`. -/
lemma card_filter_partsIncr (μ : Multiset ℕ) (k j : ℕ) :
    ((partsIncr μ k).filter (j + 2 ≤ ·)).card = (μ.filter (j + 1 ≤ ·)).card := by
  have h0 : (Multiset.replicate k 1).filter (j + 2 ≤ ·) = 0 :=
    Multiset.filter_eq_nil.2 (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; omega)
  rw [partsIncr, Multiset.filter_add, Multiset.filter_map, h0]
  simp only [Multiset.card_map, add_zero]
  congr 1
  exact Multiset.filter_congr fun x _ => by simp

/-- Every one of the `card μ + k` parts of `partsIncr μ k` is at least `1`. -/
lemma card_filter_one_le_partsIncr (μ : Multiset ℕ) (k : ℕ) :
    ((partsIncr μ k).filter (1 ≤ ·)).card = μ.card + k := by
  rw [Multiset.filter_eq_self.2 (fun x hx => Nat.succ_le_of_lt (pos_of_mem_partsIncr hx)),
    card_partsIncr]

/-- The multiplicity of `i + 2` in `partsIncr μ k` is the multiplicity of `i + 1` in `μ`. -/
lemma count_partsIncr (μ : Multiset ℕ) (k i : ℕ) :
    (partsIncr μ k).count (i + 2) = μ.count (i + 1) := by
  rw [partsIncr, Multiset.count_add, Multiset.count_replicate, if_neg (by omega), add_zero]
  exact Multiset.count_map_eq_count' (· + 1) μ (add_left_injective 1) (i + 1)

/-- The summand `u^{⟨λ', λ'⟩} / ∏_{i ≥ 1} (u)_{m_i(λ)}` of (1.111), with the index ranges cut
off at `N`. -/
noncomputable def durfeeWeight (u : ℝ) (N : ℕ) (s : Multiset ℕ) : ℝ :=
  u ^ (∑ j ∈ range N, (s.filter (j + 1 ≤ ·)).card ^ 2) /
    ∏ i ∈ range N, bracketFactorial u (s.count (i + 1))

/-- For a multiset of positive parts `μ`,
`w_{N+1}(partsIncr μ k) = u^{(card μ + k)^2} / (u; u)_k · w_N(μ)`. -/
lemma durfeeWeight_partsIncr (u : ℝ) {μ : Multiset ℕ} (hμ : ∀ x ∈ μ, 0 < x) (k N : ℕ) :
    durfeeWeight u (N + 1) (partsIncr μ k) =
      u ^ ((μ.card + k) ^ 2) / bracketFactorial u k * durfeeWeight u N μ := by
  have h1 : ∀ j, ((partsIncr μ k).filter (j + 1 + 1 ≤ ·)).card = (μ.filter (j + 1 ≤ ·)).card :=
    card_filter_partsIncr μ k
  have h2 : ∀ i, (partsIncr μ k).count (i + 1 + 1) = μ.count (i + 1) := count_partsIncr μ k
  rw [durfeeWeight, durfeeWeight, sum_range_succ', prod_range_succ']
  simp only [h1, h2, zero_add, card_filter_one_le_partsIncr, count_one_partsIncr hμ, pow_add]
  ring

/-- If every part of `s` is at most `M` and `M ≤ N`, then
`durfeeWeight u N s = durfeeWeight u M s`. -/
lemma durfeeWeight_eq_of_le (u : ℝ) {s : Multiset ℕ} {M N : ℕ} (hM : ∀ x ∈ s, x ≤ M)
    (h : M ≤ N) : durfeeWeight u N s = durfeeWeight u M s := by
  have hc : ∀ j ∈ range N, j ∉ range M → (s.filter (j + 1 ≤ ·)).card ^ 2 = 0 := by
    intro j _ hj
    rw [Multiset.filter_eq_nil.2 fun x hx => by have := hM x hx; simp at hj; omega]
    simp
  have hp : ∀ i ∈ range N, i ∉ range M → bracketFactorial u (s.count (i + 1)) = 1 := by
    intro i _ hi
    rw [Multiset.count_eq_zero.2 fun hx => by have := hM _ hx; simp at hi; omega]
    simp [bracketFactorial]
  rw [durfeeWeight, durfeeWeight, ← sum_subset (range_mono h) hc, ← prod_subset (range_mono h) hp]

/-- `E(n, a) = ∑_{λ ⊢ n, ℓ(λ) ≤ a} w(λ) / (u)_{a - ℓ(λ)}`. -/
noncomputable def durfeeE (u : ℝ) (n a : ℕ) : ℝ :=
  ∑ l : n.Partition, if l.parts.card ≤ a then
    durfeeWeight u n l.parts / bracketFactorial u (a - l.parts.card) else 0

/-- Removing and adding back the first column of a partition of `n` recovers its parts. -/
lemma partsIncr_partsDecr_parts {n : ℕ} (l : n.Partition) :
    partsIncr (partsDecr l.parts) (l.parts.count 1) = l.parts :=
  partsIncr_partsDecr fun _ hx => l.parts_pos hx

/-- For a partition `λ` of `n`, the parts of `λ⁻` sum to `n - ℓ(λ)`. -/
lemma sum_partsDecr_parts {n : ℕ} (l : n.Partition) :
    (partsDecr l.parts).sum + l.parts.card = n := by
  have h := (partsIncr_partsDecr_parts l)
  have h1 := congrArg Multiset.sum h
  have h2 := congrArg Multiset.card h
  rw [sum_partsIncr, l.parts_sum] at h1
  rw [card_partsIncr] at h2
  omega

/-- A partition of `n` has at most `n` parts. -/
lemma card_parts_le_of_partition {n : ℕ} (l : n.Partition) : l.parts.card ≤ n := by
  have := sum_partsDecr_parts l; omega

/-- A partition of `n ≠ 0` has at least one part. -/
lemma card_parts_ne_zero_of_partition {n : ℕ} (hn : n ≠ 0) (l : n.Partition) :
    l.parts.card ≠ 0 := by
  intro h
  rw [Multiset.card_eq_zero] at h
  have := l.parts_sum
  rw [h] at this; simp at this; omega

/-- For `1 ≤ b ≤ n`, the sum of the weights `w(λ)` over the partitions `λ ⊢ n` with `b` parts is
`u^{b^2} E(n - b, b)`. -/
lemma sum_durfeeWeight_card_eq {u : ℝ} {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) :
    ∑ l ∈ univ.filter (fun l : n.Partition => l.parts.card = b), durfeeWeight u n l.parts =
      u ^ (b ^ 2) * durfeeE u (n - b) b := by
  rw [durfeeE, mul_sum]
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter]
  refine sum_bij' (fun l hl => ⟨partsDecr l.parts, pos_of_mem_partsDecr, ?_⟩)
    (fun μ hμ => ⟨partsIncr μ.parts (b - μ.parts.card), pos_of_mem_partsIncr, ?_⟩)
    (fun l hl => ?_) (fun μ hμ => ?_) (fun l hl => ?_) (fun μ hμ => ?_) (fun l hl => ?_)
  · have := sum_partsDecr_parts l
    have hl := (mem_filter.1 hl).2
    omega
  · have hμ := (mem_filter.1 hμ).2
    rw [sum_partsIncr, μ.parts_sum]; omega
  · have hl := (mem_filter.1 hl).2
    have h2 := congrArg Multiset.card (partsIncr_partsDecr_parts l)
    rw [card_partsIncr] at h2
    simp only [mem_filter, mem_univ, true_and]; omega
  · have hμ := (mem_filter.1 hμ).2
    simp only [mem_filter, mem_univ, true_and, card_partsIncr]; omega
  · have hl := (mem_filter.1 hl).2
    have h2 := congrArg Multiset.card (partsIncr_partsDecr_parts l)
    rw [card_partsIncr] at h2
    apply Nat.Partition.ext
    simp only
    rw [show b - (partsDecr l.parts).card = l.parts.count 1 by omega, (partsIncr_partsDecr_parts l)]
  · apply Nat.Partition.ext
    exact partsDecr_partsIncr (fun _ hx => μ.parts_pos hx) _
  · have hl := (mem_filter.1 hl).2
    have h2 := congrArg Multiset.card (partsIncr_partsDecr_parts l)
    rw [card_partsIncr] at h2
    have hs := sum_partsDecr_parts l
    simp only
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    conv_lhs => rw [← (partsIncr_partsDecr_parts l)]
    rw [durfeeWeight_partsIncr u (fun _ hx => pos_of_mem_partsDecr hx),
      durfeeWeight_eq_of_le u (M := m + 1 - b) (fun x hx => by
        have := Multiset.le_sum_of_mem hx; omega) (by omega),
      show b - (partsDecr l.parts).card = l.parts.count 1 by omega, h2, hl]
    ring

/-- For `n ≠ 0`, `E(n, 0) = 0`. -/
lemma durfeeE_zero_right {u : ℝ} {n : ℕ} (hn : n ≠ 0) : durfeeE u n 0 = 0 :=
  sum_eq_zero fun l _ => if_neg (by have := card_parts_ne_zero_of_partition hn l; omega)

/-- For `n ≠ 0`, `E(n, a) = ∑_{b ≤ a} u^{b^2} / (u; u)_{a-b} · E(n - b, b)`, the terms with
`b > n` being `0`. -/
lemma durfeeE_eq_sum {u : ℝ} {n : ℕ} (hn : n ≠ 0) (a : ℕ) :
    durfeeE u n a = ∑ b ∈ range (a + 1),
      u ^ (b ^ 2) / bracketFactorial u (a - b) * if b ≤ n then durfeeE u (n - b) b else 0 := by
  rw [durfeeE, ← sum_filter, ← sum_fiberwise_of_maps_to (g := fun l : n.Partition => l.parts.card)
    (t := range (a + 1)) (fun l hl => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hl).2))]
  refine sum_congr rfl fun b hb => ?_
  have hb : b ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hb)
  rw [filter_filter]
  have e : (univ.filter fun l : n.Partition => l.parts.card ≤ a ∧ l.parts.card = b) =
      univ.filter fun l : n.Partition => l.parts.card = b :=
    filter_congr fun l _ => ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩
  rw [e, sum_congr rfl
    (g := fun l : n.Partition => durfeeWeight u n l.parts / bracketFactorial u (a - b))
    (fun l hl => by rw [(mem_filter.1 hl).2]), ← sum_div]
  rcases Nat.eq_zero_or_pos b with rfl | hb1
  · rw [filter_eq_empty_iff.2 fun l _ => card_parts_ne_zero_of_partition hn l, sum_empty,
      if_pos (Nat.zero_le _)]
    simp only [Nat.sub_zero, durfeeE_zero_right hn]; ring
  split_ifs with hbn
  · rw [sum_durfeeWeight_card_eq hb1 hbn]; ring
  · rw [filter_eq_empty_iff.2 fun l _ => by have := card_parts_le_of_partition l; omega,
      sum_empty]; ring

/-- For `0 ≤ u < 1`, `E(n, a)` is the `n`-th coefficient of `G_a`. -/
lemma durfeeE_eq_coeff {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (n a : ℕ) :
    durfeeE u n a = coeff n (qGenSeries u a) := by
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_zero_qGenSeries, durfeeE, Fintype.sum_unique]
      simp [durfeeWeight]
    · rw [durfeeE_eq_sum hn.ne', coeff_qGenSeries hu0 hu1]
      refine sum_congr rfl fun b _ => ?_
      split_ifs with hbn
      · rcases Nat.eq_zero_or_pos b with rfl | hb1
        · simp only [Nat.sub_zero]
          rw [durfeeE_zero_right hn.ne', qGenSeries_zero, coeff_one, if_neg hn.ne']
        · rw [ih (n - b) (by omega)]
      · rfl

/-- For `0 ≤ u < 1`, `(u; u)_a E(n, a)` tends to `∑_{λ ⊢ n} w(λ)` as `a → ∞`. -/
lemma tendsto_bracketFactorial_mul_durfeeE {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (n : ℕ) :
    Tendsto (fun a => bracketFactorial u a * durfeeE u n a) atTop
      (nhds (∑ l : n.Partition, durfeeWeight u n l.parts)) := by
  simp_rw [durfeeE, mul_sum]
  refine tendsto_finsetSum _ fun l _ => ?_
  set c := l.parts.card
  rw [← Filter.tendsto_add_atTop_iff_nat c]
  have e : ∀ t, bracketFactorial u (t + c) * (if c ≤ t + c then
      durfeeWeight u n l.parts / bracketFactorial u (t + c - c) else 0) =
      durfeeWeight u n l.parts * ∏ i ∈ range c, (1 - u ^ (t + i + 1)) := by
    intro t
    rw [if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel, bracketFactorial, prod_range_add,
      ← bracketFactorial]
    field_simp [bracketFactorial_ne_zero hu0 hu1 t]
  simp_rw [e]
  have : Tendsto (fun t => ∏ i ∈ range c, (1 - u ^ (t + i + 1))) atTop
      (nhds (∏ i ∈ range c, (1 - 0 : ℝ))) := by
    refine tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub ?_
    simp_rw [add_assoc _ i, pow_add _ _ (i + 1)]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1).mul_const (u ^ (i + 1))
  simpa using this.const_mul (durfeeWeight u n l.parts)

/-- For `0 ≤ u < 1`, `∑_{λ ⊢ n} w(λ) = u^n / (u; u)_n`. -/
lemma sum_durfeeWeight {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (n : ℕ) :
    ∑ l : n.Partition, durfeeWeight u n l.parts = u ^ n / bracketFactorial u n := by
  refine tendsto_nhds_unique (tendsto_bracketFactorial_mul_durfeeE hu0 hu1 n) ?_
  simp_rw [durfeeE_eq_coeff hu0 hu1, bracketFactorial_mul_coeff_qGenSeries hu0 hu1]
  exact tendsto_coeff_qInvProd hu0 hu1 n

/-- `∏_{1 ≤ j ≤ n} f j = ∏_{j < n} f (j + 1)`. -/
@[to_additive sum_Icc_one_eq_sum_range
  /-- `∑_{1 ≤ j ≤ n} f j = ∑_{j < n} f (j + 1)`. -/]
lemma prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ j ∈ Icc 1 n, f j = ∏ j ∈ range n, f (j + 1) := by
  rw [show Icc 1 n = Ico 1 (n + 1) from rfl, prod_Ico_eq_prod_range]
  simp [add_comm]

end EnumerativeCombinatorics
