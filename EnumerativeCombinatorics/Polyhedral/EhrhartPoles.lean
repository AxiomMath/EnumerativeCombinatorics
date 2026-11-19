/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Polyhedral.RationalPolytope
public import EnumerativeCombinatorics.RationalSeries.Basic

/-!
# The poles of the Ehrhart series

Let `P` be a nonempty rational polytope of dimension `d` and write its Ehrhart series
`F(P, λ) = ∑ i(P, n) λⁿ` in lowest terms as `N / D`. Granting that `i(P, n)` is a quasipolynomial
of some quasiperiod `M`, this file shows that `D ∣ (1 - λ^M)^{d+1}`, so that no root of `D` has
multiplicity above `d + 1`, and that `λ = 1` is a root of `D` of multiplicity exactly `d + 1`.

The argument compares growth rates. The lattice points of `nP` lie in the affine span of `nP`
and in a cube of side `O(n)`, and they are determined by at most `d` of their coordinates, so
`i(P, n) ≤ C (n + 1)^d`; hence every constituent of the quasipolynomial has degree at most `d`,
and `(1 - λ^M)^{d+1} F(P, λ)` is a polynomial. Conversely, `P` contains `d + 1` affinely
independent rational points, and the integral combinations of them give `i(P, Lk) ≥ (k + 1)^d`.
If `1` were a root of `D` of multiplicity at most `d`, then `F(P, λ) (1 + λ + ⋯ + λ^{M-1})` would
be a polynomial divided by `(1 - λ^M)^d`, whose coefficients are `O(n^{d-1})`, a contradiction.

## Main results

* `EnumerativeCombinatorics.exists_ehrhartCount_le`: `i(P, n) ≤ C (n + 1)^{dim P}` for bounded `P`.
* `EnumerativeCombinatorics.exists_le_ehrhartCount_mul`: `i(P, Lk) ≥ (k + 1)^{dim P}`.
* `EnumerativeCombinatorics.IsQuasipolynomialDegLE.exists_mk_mul_one_sub_X_pow_pow`: a
  quasipolynomial of degree at most `d` has generating function `P(x) / (1 - x^M)^{d+1}`.
* `EnumerativeCombinatorics.rootMultiplicity_one_eq_of_isQuasipolynomial_ehrhartCount` and
  `EnumerativeCombinatorics.rootMultiplicity_le_of_isQuasipolynomial_ehrhartCount`: the orders of
  the poles of the Ehrhart series.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Section 4.6 (Theorem 4.6.8).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

section Algebra

variable {K : Type*} [Field K]

/-- For `M > 0`, the polynomial `1 - X^M` is nonzero. -/
theorem one_sub_X_pow_ne_zero {M : ℕ} (hM : 0 < M) : (1 - X ^ M : K[X]) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp [zero_pow hM.ne'] at this

/-- In characteristic zero, `1 - X^M` is separable for `M > 0`. -/
theorem separable_one_sub_X_pow [CharZero K] {M : ℕ} (hM : 0 < M) :
    (1 - X ^ M : K[X]).Separable :=
  (separable_X_pow_sub_C (1 : K) (by exact_mod_cast hM.ne') one_ne_zero).of_dvd ⟨-1, by simp⟩

/-- In characteristic zero, every root of `(1 - X^M)^e`, `M > 0`, has multiplicity at most `e`. -/
theorem rootMultiplicity_one_sub_X_pow_pow_le [CharZero K] {M : ℕ} (hM : 0 < M) (e : ℕ)
    (z : K) : ((1 - X ^ M : K[X]) ^ e).rootMultiplicity z ≤ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (one_sub_X_pow_ne_zero hM))
      (one_sub_X_pow_ne_zero hM))]
    have := rootMultiplicity_le_one_of_separable (separable_one_sub_X_pow (K := K) hM) z
    omega

/-- In characteristic zero, if `D ∣ (1 - X^M)^e` with `M > 0`, then every root of `D` has
multiplicity at most `e`. -/
theorem rootMultiplicity_le_of_dvd_one_sub_X_pow_pow [CharZero K] {M e : ℕ} (hM : 0 < M)
    {D : K[X]} (hD : D ∣ (1 - X ^ M) ^ e) (z : K) : D.rootMultiplicity z ≤ e :=
  (rootMultiplicity_le_rootMultiplicity_of_dvd (pow_ne_zero _ (one_sub_X_pow_ne_zero hM)) hD
    z).trans (rootMultiplicity_one_sub_X_pow_pow_le hM e z)

/-- If `F D = N` with `N, D` coprime and `F Q = P` for polynomials `P, Q`, then `D ∣ Q`. -/
theorem dvd_of_isCoprime_of_mul_eq {F : PowerSeries K} {N D P Q : K[X]} (hND : IsCoprime N D)
    (hF : F * (D : PowerSeries K) = N) (hQ : F * (Q : PowerSeries K) = P) : D ∣ Q := by
  have h : N * Q = D * P := by
    apply Polynomial.coe_inj.1
    push_cast
    rw [← hF, ← hQ]
    ring
  exact hND.symm.dvd_of_dvd_mul_left ⟨P, h⟩

end Algebra

section Growth

/-- The power series `1 / (1 - x^M) = ∑_{M ∣ n} xⁿ`. -/
noncomputable def invOneSubXPow (M : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if M ∣ n then 1 else 0

/-- The coefficients of `invOneSubXPow M`. -/
@[simp] theorem coeff_invOneSubXPow (M n : ℕ) :
    PowerSeries.coeff n (invOneSubXPow M) = if M ∣ n then 1 else 0 :=
  PowerSeries.coeff_mk _ _

/-- For `M > 0`, `invOneSubXPow M` is the inverse of `1 - x^M`. -/
theorem invOneSubXPow_mul {M : ℕ} (hM : 0 < M) :
    invOneSubXPow M * (((1 - X ^ M : ℚ[X])) : PowerSeries ℚ) = 1 := by
  ext n
  push_cast
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', coeff_invOneSubXPow,
    PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.not_le.2 hM]
  · rw [if_neg hn.ne']
    by_cases hle : M ≤ n
    · have h : M ∣ n ↔ M ∣ n - M := by
        conv_lhs => rw [← Nat.sub_add_cancel hle]
        exact Nat.dvd_add_self_right
      rw [if_pos hle, coeff_invOneSubXPow]
      by_cases h1 : M ∣ n
      · rw [if_pos h1, if_pos (h.1 h1)]
        norm_num
      · rw [if_neg h1, if_neg (fun h2 => h1 (h.2 h2))]
        norm_num
    · have h1 : ¬ M ∣ n := fun h => hle (Nat.le_of_dvd hn h)
      rw [if_neg hle, if_neg h1]
      norm_num

/-- The coefficient of `xⁿ` in `(1 - x^M)^{-(d+1)}` lies between `0` and `(n + 1)^d`. -/
theorem coeff_invOneSubXPow_pow_le (M d n : ℕ) :
    0 ≤ PowerSeries.coeff n (invOneSubXPow M ^ (d + 1)) ∧
      PowerSeries.coeff n (invOneSubXPow M ^ (d + 1)) ≤ ((n : ℚ) + 1) ^ d := by
  induction d generalizing n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, coeff_invOneSubXPow]
    split_ifs <;> norm_num
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have he : ∀ j, 0 ≤ PowerSeries.coeff j (invOneSubXPow M) ∧
        PowerSeries.coeff j (invOneSubXPow M) ≤ 1 := by
      intro j
      simp only [coeff_invOneSubXPow]
      split_ifs <;> norm_num
    refine ⟨Finset.sum_nonneg fun p _ => mul_nonneg (ih p.1).1 (he p.2).1, ?_⟩
    calc ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 (invOneSubXPow M ^ (d + 1)) *
          PowerSeries.coeff p.2 (invOneSubXPow M)
        ≤ ∑ _p ∈ antidiagonal n, ((n : ℚ) + 1) ^ d := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp1 : (p.1 : ℚ) ≤ n := by
            have := (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
            exact_mod_cast (show p.1 ≤ n by omega)
          calc _ ≤ ((p.1 : ℚ) + 1) ^ d * 1 :=
                mul_le_mul (ih p.1).2 (he p.2).2 (he p.2).1
                  (pow_nonneg (by positivity) _)
            _ ≤ ((n : ℚ) + 1) ^ d := by
                rw [mul_one]
                exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = ((n : ℚ) + 1) ^ (d + 1) := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, pow_succ]
          push_cast
          ring

/-- The coefficient of `xⁿ` in `H(x) / (1 - x^M)^{d+1}` has absolute value at most
`(∑ᵢ |hᵢ|) (n + 1)^d`, where `hᵢ` are the coefficients of `H`. -/
theorem abs_coeff_mul_invOneSubXPow_pow_le (H : ℚ[X]) (M d n : ℕ) :
    |PowerSeries.coeff n ((H : PowerSeries ℚ) * invOneSubXPow M ^ (d + 1))| ≤
      (∑ i ∈ H.support, |H.coeff i|) * ((n : ℚ) + 1) ^ d := by
  rw [PowerSeries.coeff_mul]
  calc _ ≤ ∑ p ∈ antidiagonal n, |H.coeff p.1| * ((n : ℚ) + 1) ^ d := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        rw [Polynomial.coeff_coe, abs_mul]
        have h := coeff_invOneSubXPow_pow_le M d p.2
        have hp2 : (p.2 : ℚ) ≤ n := by
          have := (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
          exact_mod_cast (show p.2 ≤ n by omega)
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg h.1]
        exact h.2.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
    _ = (∑ i ∈ range (n + 1), |H.coeff i|) * ((n : ℚ) + 1) ^ d := by
        rw [← Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    _ ≤ (∑ i ∈ H.support, |H.coeff i|) * ((n : ℚ) + 1) ^ d := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← Finset.sum_filter_of_ne (p := fun i => i ∈ H.support)
          (fun i _ h => by simpa using fun h' => h (by simp [h']))]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (Finset.mem_filter.1 hi).2)
          fun i _ _ => abs_nonneg _

/-- If `f ≥ 0` and `S` is a polynomial with nonnegative coefficients and constant term `1`, then
`f(n)` is at most the coefficient of `xⁿ` in `S(x) ∑ f(m) xᵐ`. -/
theorem le_coeff_mk_mul_of_nonneg {f : ℕ → ℚ} (hf : ∀ n, 0 ≤ f n) {S : ℚ[X]}
    (hS : ∀ j, 0 ≤ S.coeff j) (hS0 : S.coeff 0 = 1) (n : ℕ) :
    f n ≤ PowerSeries.coeff n (PowerSeries.mk f * (S : PowerSeries ℚ)) := by
  rw [PowerSeries.coeff_mul]
  calc f n = PowerSeries.coeff (n, 0).1 (PowerSeries.mk f) *
        PowerSeries.coeff (n, 0).2 (S : PowerSeries ℚ) := by
        simp [Polynomial.coeff_coe, hS0]
    _ ≤ _ := Finset.single_le_sum (f := fun p : ℕ × ℕ => PowerSeries.coeff p.1 (PowerSeries.mk f) *
        PowerSeries.coeff p.2 (S : PowerSeries ℚ))
        (fun p _ => by simpa [Polynomial.coeff_coe] using mul_nonneg (hf p.1) (hS p.2))
        (by simp)

/-- The coefficients of `1 + x + ⋯ + x^{M-1}` are nonnegative. -/
theorem coeff_geom_sum_nonneg (M j : ℕ) : 0 ≤ (∑ i ∈ range M, X ^ i : ℚ[X]).coeff j := by
  rw [finsetSum_coeff]
  exact Finset.sum_nonneg fun i _ => by rw [coeff_X_pow]; split_ifs <;> norm_num

/-- For `M > 0`, the constant term of `1 + x + ⋯ + x^{M-1}` is `1`. -/
theorem coeff_zero_geom_sum {M : ℕ} (hM : 0 < M) : (∑ i ∈ range M, X ^ i : ℚ[X]).coeff 0 = 1 := by
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp [hM]

/-- If `F D = N` with `D ∣ (1 - x^M)^{d+1}` and `1` a root of `D` of multiplicity at most `d`, then
`F(x) (1 + x + ⋯ + x^{M-1}) = H(x) / (1 - x^M)^d` for a polynomial `H`. -/
theorem exists_mul_geom_sum_eq_mul_invOneSubXPow_pow {F : PowerSeries ℚ} {M d : ℕ} (hM : 0 < M)
    {N D : ℚ[X]} (hF : F * (D : PowerSeries ℚ) = N) (hD : D ∣ (1 - X ^ M) ^ (d + 1))
    (hlt : D.rootMultiplicity 1 < d + 1) :
    ∃ H : ℚ[X], F * ((∑ i ∈ range M, X ^ i : ℚ[X]) : PowerSeries ℚ) = H * invOneSubXPow M ^ d := by
  set S : ℚ[X] := ∑ i ∈ range M, X ^ i with hSdef
  have hfac : (X - C 1) * S = -(1 - X ^ M : ℚ[X]) := by
    rw [hSdef, C_1, mul_geom_sum]
    ring
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact pow_ne_zero _ (one_sub_X_pow_ne_zero (K := ℚ) hM) (zero_dvd_iff.1 hD)
  obtain ⟨E, hE, hEndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD0 1
  have hcop : IsCoprime ((X - C 1) ^ (d + 1)) E :=
    ((irreducible_X_sub_C (1 : ℚ)).coprime_iff_not_dvd.2 hEndvd).pow_left
  have hD' : D ∣ (X - C 1) ^ (d + 1) * S ^ (d + 1) :=
    hD.trans ⟨(-1) ^ (d + 1), by rw [← mul_pow, hfac, neg_pow]; ring⟩
  have hES : E ∣ S ^ (d + 1) :=
    hcop.symm.dvd_of_dvd_mul_left ((Dvd.intro_left _ hE.symm).trans hD')
  have hD2 : D ∣ (X - C 1) ^ d * S ^ (d + 1) := by
    rw [hE]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) hES
  obtain ⟨G, hG⟩ := hD2
  set H : ℚ[X] := (-1) ^ d * N * G with hHdef
  have hH : F * (S : PowerSeries ℚ) * (((1 - X ^ M : ℚ[X])) : PowerSeries ℚ) ^ d = H := by
    have h1 : ((1 - X ^ M) ^ d * S : ℚ[X]) = (-1) ^ d * ((X - C 1) ^ d * S ^ (d + 1)) := by
      calc ((1 - X ^ M) ^ d * S : ℚ[X]) = ((-1) ^ d * (-1) ^ d) * (1 - X ^ M) ^ d * S := by
            rw [← mul_pow]
            norm_num
        _ = (-1) ^ d * ((-(1 - X ^ M)) ^ d * S) := by
            rw [neg_pow (1 - X ^ M : ℚ[X])]
            ring
        _ = (-1) ^ d * (((X - C 1) * S) ^ d * S) := by rw [hfac]
        _ = (-1) ^ d * ((X - C 1) ^ d * S ^ (d + 1)) := by
            rw [mul_pow, pow_succ]
            ring
    calc F * (S : PowerSeries ℚ) * (((1 - X ^ M : ℚ[X])) : PowerSeries ℚ) ^ d
        = F * (((1 - X ^ M) ^ d * S : ℚ[X]) : PowerSeries ℚ) := by
          rw [Polynomial.coe_mul, Polynomial.coe_pow]
          ring
      _ = F * (((-1) ^ d * (D * G) : ℚ[X]) : PowerSeries ℚ) := by rw [h1, hG]
      _ = H := by
          rw [hHdef, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
            Polynomial.coe_mul, ← hF]
          ring
  refine ⟨H, ?_⟩
  rw [← hH, mul_assoc, ← mul_pow, mul_comm _ (invOneSubXPow M), invOneSubXPow_mul hM,
    one_pow, mul_one]

/-- If `f ≥ 0` and `(∑ f(n) xⁿ) S(x) = H(x) / (1 - x^M)^d` for polynomials `S, H`, where `S` has
nonnegative coefficients and constant term `1`, then `f(Lk) < (k + 1)^d` for some `k ≥ 1`. -/
theorem not_forall_pow_le_of_mk_mul_eq_mul_invOneSubXPow_pow {f : ℕ → ℚ} (hf : ∀ n, 0 ≤ f n)
    {S H : ℚ[X]} (hS : ∀ j, 0 ≤ S.coeff j) (hS0 : S.coeff 0 = 1) {M d L : ℕ} (hL : 0 < L)
    (hW : PowerSeries.mk f * (S : PowerSeries ℚ) = H * invOneSubXPow M ^ d) :
    ¬ ∀ k : ℕ, 1 ≤ k → ((k : ℚ) + 1) ^ d ≤ f (L * k) := by
  intro hgrowth
  have hlow := le_coeff_mk_mul_of_nonneg hf hS hS0
  rcases d with _ | d
  · set k := H.natDegree + 1
    have hk := hgrowth k (by omega)
    have hlt' : H.natDegree < L * k := by
      have : k ≤ L * k := Nat.le_mul_of_pos_left k hL
      omega
    have h0 := hlow (L * k)
    rw [hW, pow_zero, mul_one, Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt hlt'] at h0
    norm_num at hk
    linarith
  · set B := ∑ i ∈ H.support, |H.coeff i|
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
    set k := ⌈B * (L : ℚ) ^ d⌉₊ + 1
    have hk := hgrowth k (by omega)
    have hup := (le_abs_self _).trans (abs_coeff_mul_invOneSubXPow_pow_le H M d (L * k))
    rw [← hW] at hup
    have h1 := (hk.trans (hlow (L * k))).trans hup
    have hLk : ((L * k : ℕ) : ℚ) + 1 ≤ (L : ℚ) * ((k : ℚ) + 1) := by
      push_cast
      have : (1 : ℚ) ≤ L := by exact_mod_cast hL
      nlinarith
    have hk1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have h2 : ((k : ℚ) + 1) ^ (d + 1) ≤ B * ((L : ℚ) ^ d * ((k : ℚ) + 1) ^ d) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hB)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hLk _
    have h3 : (k : ℚ) + 1 ≤ B * (L : ℚ) ^ d := by
      rw [pow_succ, ← mul_assoc, mul_comm B, mul_assoc, mul_comm _ (((k : ℚ) + 1) ^ d)] at h2
      have hpos : (0 : ℚ) < ((k : ℚ) + 1) ^ d := by positivity
      nlinarith [h2, hpos]
    have h5 : (k : ℚ) = (⌈B * (L : ℚ) ^ d⌉₊ : ℚ) + 1 := by simp [k]
    linarith [Nat.le_ceil (B * (L : ℚ) ^ d)]

/-- The lower bound for the order of the pole at `1`: if `F = ∑ f(n) xⁿ = N / D`
with `f ≥ 0`, `D ∣ (1 - x^M)^{d+1}`, and `f(Lk) ≥ (k + 1)^d` for `k ≥ 1`, then `1` is a root of
`D` of multiplicity at least `d + 1`. -/
theorem le_rootMultiplicity_one_of_growth {f : ℕ → ℚ} (hf : ∀ n, 0 ≤ f n) {M d L : ℕ}
    (hM : 0 < M) (hL : 0 < L) {N D : ℚ[X]}
    (hF : PowerSeries.mk f * (D : PowerSeries ℚ) = N) (hD : D ∣ (1 - X ^ M) ^ (d + 1))
    (hgrowth : ∀ k : ℕ, 1 ≤ k → ((k : ℚ) + 1) ^ d ≤ f (L * k)) :
    d + 1 ≤ D.rootMultiplicity 1 := by
  by_contra hlt
  obtain ⟨H, hW⟩ := exists_mul_geom_sum_eq_mul_invOneSubXPow_pow hM hF hD (not_le.1 hlt)
  exact not_forall_pow_le_of_mk_mul_eq_mul_invOneSubXPow_pow hf (coeff_geom_sum_nonneg M)
    (coeff_zero_geom_sum hM) hL hW hgrowth

end Growth

section Degree

open Filter

/-- A polynomial bounded by `B (x + 1)^d` along a sequence of naturals tending to infinity has
degree at most `d`. -/
theorem natDegree_le_of_abs_eval_le {p : ℚ[X]} {d : ℕ} {B : ℚ} {u : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) (h : ∀ k, |p.eval (u k : ℚ)| ≤ B * ((u k : ℚ) + 1) ^ d) :
    p.natDegree ≤ d := by
  by_contra! hlt
  have hp : p ≠ 0 := by rintro rfl; simp at hlt
  set Q : ℚ[X] := (X + C 1) ^ d with hQ
  have hQ0 : Q ≠ 0 := pow_ne_zero _ (X_add_C_ne_zero 1)
  have hQdeg : Q.degree < p.degree := by
    rw [hQ, degree_pow, degree_X_add_C, nsmul_one, degree_eq_natDegree hp]
    exact_mod_cast hlt
  have ht := (Polynomial.abs_div_tendsto_atTop_atTop_of_degree_gt p Q hQdeg hQ0).comp
    (tendsto_natCast_atTop_atTop.comp hu)
  obtain ⟨k, hk⟩ := (ht.eventually_gt_atTop B).exists
  have hpos : (0 : ℚ) < ((u k : ℚ) + 1) ^ d := by positivity
  have hQe : Q.eval (u k : ℚ) = ((u k : ℚ) + 1) ^ d := by simp [hQ]
  simp only [Function.comp_apply, hQe, abs_div, abs_of_pos hpos] at hk
  rw [lt_div_iff₀ hpos] at hk
  linarith [h k]

/-- A quasipolynomial of quasiperiod `M` bounded by `B (n + 1)^d` has degree at most `d`. -/
theorem IsQuasipolynomial.isQuasipolynomialDegLE_of_abs_le {M d : ℕ} {f : ℕ → ℚ}
    (hf : IsQuasipolynomial M f) {B : ℚ} (hb : ∀ n, |f n| ≤ B * ((n : ℚ) + 1) ^ d) :
    IsQuasipolynomialDegLE M d f := by
  obtain ⟨hM, p, hp⟩ := hf
  refine ⟨hM, p, fun i hi => ?_, hp⟩
  refine natDegree_le_of_abs_eval_le (B := B) (u := fun k => i + M * k)
    (tendsto_atTop_mono (fun k => ?_) tendsto_id) (fun k => ?_)
  · simp only [id]
    nlinarith
  · have hmod : (i + M * k) % M = i := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    have := hp (i + M * k)
    rw [hmod] at this
    rw [← this]
    exact hb _

/-- The binomial expansion `(1 - x^M)^e = ∑ₘ (-1)^m (e choose m) x^{Mm}`. -/
theorem one_sub_X_pow_pow_eq_sum (M e : ℕ) : ((1 - X ^ M) ^ e : ℚ[X]) =
    ∑ m ∈ range (e + 1), C ((-1) ^ m * (e.choose m : ℚ)) * X ^ (M * m) := by
  rw [sub_eq_neg_add, add_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_pow, mul_one, neg_pow, ← pow_mul, C_mul, C_pow, C_neg, C_1, map_natCast]
  ring

/-- The `(d + 1)`-st difference of a polynomial `q` of degree at most `d` vanishes:
`∑ₘ (-1)^m (d + 1 choose m) q(a - bm) = 0`. -/
theorem sum_neg_one_pow_mul_choose_mul_eval_sub_eq_zero {q : ℚ[X]} {d : ℕ} (hq : q.natDegree ≤ d)
    (a b : ℚ) :
    ∑ m ∈ range (d + 1 + 1), (-1) ^ m * ((d + 1).choose m : ℚ) * q.eval (a - b * m) = 0 := by
  set Q := q.comp (C a - C b * X)
  have hQ : Q.natDegree < d + 1 := by
    have h1 : Q.natDegree ≤ q.natDegree * (C a - C b * X).natDegree :=
      natDegree_comp_le
    have h2 : (C a - C b * X).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact natDegree_C_mul_le _ _ |>.trans natDegree_X_le
    have : q.natDegree * (C a - C b * X).natDegree ≤ d := by nlinarith
    omega
  have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQ) 0
  rw [fwdDiff_iter_eq_sum_shift] at h0
  simp only [Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at h0
  have hsign : ∀ m ∈ range (d + 1 + 1), (-1 : ℚ) ^ m = (-1) ^ (d + 1) * (-1) ^ (d + 1 - m) := by
    intro m hm
    have hm' : m ≤ d + 1 := by simpa [Nat.lt_succ_iff] using hm
    rw [← pow_add, show d + 1 + (d + 1 - m) = m + 2 * (d + 1 - m) by omega, pow_add, pow_mul]
    norm_num
  calc ∑ m ∈ range (d + 1 + 1), (-1) ^ m * ((d + 1).choose m : ℚ) * q.eval (a - b * m)
      = (-1) ^ (d + 1) * ∑ m ∈ range (d + 1 + 1),
          (-1) ^ (d + 1 - m) * ((d + 1).choose m : ℚ) * Q.eval (m : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hsign m hm]
        simp only [Q, eval_comp, eval_sub, eval_C, eval_mul, eval_X]
        ring
    _ = 0 := by rw [h0, mul_zero]

/-- If `f` is a quasipolynomial of quasiperiod `M` and degree at most `d`, then
`(1 - x^M)^{d+1} ∑ f(n) xⁿ` is a polynomial: its coefficient of `xⁿ`, `n ≥ M(d + 1)`, is a
`(d + 1)`-st difference of a constituent of degree at most `d`. -/
theorem IsQuasipolynomialDegLE.exists_mk_mul_one_sub_X_pow_pow {M d : ℕ} {f : ℕ → ℚ}
    (hf : IsQuasipolynomialDegLE M d f) :
    ∃ P : ℚ[X], PowerSeries.mk f * (((1 - X ^ M) ^ (d + 1) : ℚ[X]) : PowerSeries ℚ) = P := by
  obtain ⟨hM, p, hdeg, hp⟩ := hf
  set G := PowerSeries.mk f * (((1 - X ^ M) ^ (d + 1) : ℚ[X]) : PowerSeries ℚ) with hG
  refine ⟨PowerSeries.trunc (M * (d + 1)) G, ?_⟩
  ext n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  rw [not_lt] at h
  have hsum : ∀ (s : Finset ℕ) (g : ℕ → ℚ[X]),
      ((∑ i ∈ s, g i : ℚ[X]) : PowerSeries ℚ) = ∑ i ∈ s, (g i : PowerSeries ℚ) :=
    fun s g => map_sum (Polynomial.coeToPowerSeries.ringHom) g s
  have hcoef : PowerSeries.coeff n G = ∑ m ∈ range (d + 1 + 1),
      (-1) ^ m * ((d + 1).choose m : ℚ) * (p (n % M)).eval ((n : ℚ) - M * m) := by
    rw [hG, one_sub_X_pow_pow_eq_sum, hsum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmle : M * m ≤ n :=
      (Nat.mul_le_mul_left M (by simpa [Nat.lt_succ_iff] using hm)).trans h
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', if_pos hmle,
      PowerSeries.coeff_mk, hp, Nat.sub_mul_mod hmle]
    push_cast [hmle]
    ring
  rw [hcoef]
  exact sum_neg_one_pow_mul_choose_mul_eval_sub_eq_zero (hdeg _ (Nat.mod_lt _ hM)) _ _

/-- If the coefficients `f(n)` of `F = N / D` (in lowest terms) form a quasipolynomial of
quasiperiod `M` bounded in absolute value by `B (n + 1)^d`, then `D ∣ (1 - x^M)^{d+1}`. -/
theorem dvd_one_sub_X_pow_pow_of_isQuasipolynomial {M d : ℕ} {f : ℕ → ℚ}
    (hf : IsQuasipolynomial M f) {B : ℚ} (hb : ∀ n, |f n| ≤ B * ((n : ℚ) + 1) ^ d)
    {N D : ℚ[X]} (hND : IsCoprime N D) (hF : PowerSeries.mk f * (D : PowerSeries ℚ) = N) :
    D ∣ (1 - X ^ M) ^ (d + 1) := by
  obtain ⟨P, hP⟩ := (hf.isQuasipolynomialDegLE_of_abs_le hb).exists_mk_mul_one_sub_X_pow_pow
  exact dvd_of_isCoprime_of_mul_eq hND hF hP

end Degree

section Geometry

open Pointwise

variable {ι : Type*} [Finite ι]

/-- The coordinates of the points of a bounded set `P ⊆ ℝ^ι` are bounded in absolute value by a
natural number. -/
theorem exists_nat_abs_le_of_isBounded {P : Set (ι → ℝ)} (hb : Bornology.IsBounded P) :
    ∃ R : ℕ, ∀ x ∈ P, ∀ j, |x j| ≤ R := by
  have := Fintype.ofFinite ι
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  refine ⟨⌈r⌉₊, fun x hx j => ?_⟩
  have h1 : ‖x‖ ≤ r := by simpa using hr hx
  have h2 : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
  exact h2.trans (h1.trans (Nat.le_ceil r))

/-- A subspace `V ⊆ ℝ^ι` of dimension `d` is detected by at most `d` coordinates: there is a set
`J` of at most `d` coordinates such that the only vector of `V` vanishing on `J` is `0`. -/
theorem exists_finset_card_le_finrank_forall_eq_zero (V : Submodule ℝ (ι → ℝ)) :
    ∃ J : Finset ι, J.card ≤ Module.finrank ℝ V ∧ ∀ v ∈ V, (∀ j ∈ J, v j = 0) → v = 0 := by
  classical
  have := Fintype.ofFinite ι
  let φ : ι → Module.Dual ℝ V := fun j => (LinearMap.proj j).comp V.subtype
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ φ
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  refine ⟨Finset.univ.image a, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ, ← Subspace.dual_finrank_eq]
    exact hli.fintype_card_le_finrank
  · intro v hv hJ
    have hker : ∀ ψ ∈ Submodule.span ℝ (Set.range (φ ∘ a)), ψ ⟨v, hv⟩ = 0 := by
      intro ψ hψ
      induction hψ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact hJ _ (Finset.mem_image_of_mem a (Finset.mem_univ k))
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul c x _ hx => simp [hx]
    funext j
    exact hker (φ j) (hspan ▸ Submodule.subset_span ⟨j, rfl⟩)

omit [Finite ι] in
/-- If the coordinates of the points of `P` are bounded by `R` in absolute value, then the lattice
points of `nP` lie in the cube `[-nR, nR]^ι`. -/
theorem latticePoints_smul_subset {P : Set (ι → ℝ)} {R : ℕ} (hR : ∀ x ∈ P, ∀ j, |x j| ≤ R)
    (n : ℕ) : latticePoints ((n : ℝ) • P) ⊆
      Set.univ.pi fun _ => Set.Icc (-((n * R : ℕ) : ℤ)) ((n * R : ℕ) : ℤ) := by
  intro z hz j _
  obtain ⟨p, hp, hpz⟩ := Set.mem_smul_set.1 hz
  have h1 : ((z j : ℤ) : ℝ) = n * p j := by
    have := congrFun hpz j
    simp only [intVec, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have h2 : |((z j : ℤ) : ℝ)| ≤ ((n * R : ℕ) : ℝ) := by
    rw [h1, abs_mul, Nat.abs_cast]
    push_cast
    exact mul_le_mul_of_nonneg_left (hR p hp j) (Nat.cast_nonneg n)
  rw [abs_le] at h2
  exact ⟨mod_cast h2.1, mod_cast h2.2⟩

/-- For bounded `P`, the dilate `nP` contains finitely many lattice points. -/
theorem finite_latticePoints_smul_of_isBounded {P : Set (ι → ℝ)} (hb : Bornology.IsBounded P)
    (n : ℕ) : (latticePoints ((n : ℝ) • P)).Finite := by
  obtain ⟨R, hR⟩ := exists_nat_abs_le_of_isBounded hb
  exact (Set.Finite.pi fun _ => Set.finite_Icc _ _).subset (latticePoints_smul_subset hR n)

/-- The upper bound `i(P, n) ≤ C (n + 1)^{dim P}` for a bounded `P`. -/
theorem exists_ehrhartCount_le {P : Set (ι → ℝ)} (hb : Bornology.IsBounded P) :
    ∃ C : ℕ, ∀ n : ℕ, ehrhartCount P n ≤ C * (n + 1) ^ polytopeDim P := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨R, hR⟩ := exists_nat_abs_le_of_isBounded hb
  obtain ⟨J, hJcard, hJ⟩ :=
    exists_finset_card_le_finrank_forall_eq_zero (affineSpan ℝ P).direction
  refine ⟨(2 * R + 1) ^ polytopeDim P, fun n => ?_⟩
  set T : Finset (J → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-((n * R : ℕ) : ℤ)) ((n * R : ℕ) : ℤ) with hT
  calc ehrhartCount P n ≤ (T : Set (J → ℤ)).ncard := by
        refine Set.ncard_le_ncard_of_injOn (fun z j => z j) ?_ ?_ (Finset.finite_toSet T)
        · intro z hz
          have := latticePoints_smul_subset hR n hz
          simp only [Set.mem_pi, Set.mem_univ, true_implies] at this
          rw [Finset.mem_coe, hT, Fintype.mem_piFinset]
          exact fun j => Finset.mem_Icc.2 (this j)
        · intro z hz z' hz' hzz
          obtain ⟨p, hp, hpz⟩ := Set.mem_smul_set.1 hz
          obtain ⟨p', hp', hpz'⟩ := Set.mem_smul_set.1 hz'
          have hv : intVec z - intVec z' ∈ (affineSpan ℝ P).direction := by
            rw [← hpz, ← hpz', ← smul_sub, direction_affineSpan]
            exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hp hp')
          have h0 := hJ _ hv (fun j hj => by
            have := congrFun hzz ⟨j, hj⟩
            simp only at this
            simp [intVec, this])
          funext j
          simpa [intVec, sub_eq_zero] using congrFun h0 j
    _ = (2 * (n * R) + 1) ^ J.card := by
        rw [Set.ncard_coe_finset, hT, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc,
          Finset.card_univ, Fintype.card_coe]
        congr 1
        omega
    _ ≤ (2 * R + 1) ^ polytopeDim P * (n + 1) ^ polytopeDim P := by
        rw [← mul_pow]
        calc (2 * (n * R) + 1) ^ J.card ≤ (2 * (n * R) + 1) ^ polytopeDim P :=
              Nat.pow_le_pow_right (by omega) hJcard
          _ ≤ ((2 * R + 1) * (n + 1)) ^ polytopeDim P :=
              Nat.pow_le_pow_left (by nlinarith) _

/-- For a finite set `s` of rational vectors there is `L > 0` such that `L q` is an integer vector
for every `q ∈ s`. -/
theorem exists_intVec_eq_smul_ratVec (s : Finset (ι → ℚ)) :
    ∃ L : ℕ, 0 < L ∧ ∀ q ∈ s, ∃ z : ι → ℤ, intVec z = (L : ℝ) • ratVec q := by
  have := Fintype.ofFinite ι
  refine ⟨∏ q ∈ s, ∏ j, (q j).den,
    Finset.prod_pos fun q _ => Finset.prod_pos fun j _ => (q j).den_pos, fun q hq => ?_⟩
  set L := ∏ q ∈ s, ∏ j, (q j).den
  have hdvd : ∀ j, (q j).den ∣ L := fun j =>
    (Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun q : ι → ℚ => ∏ j, (q j).den) hq)
  refine ⟨fun j => (q j).num * ((L / (q j).den : ℕ) : ℤ), funext fun j => ?_⟩
  simp only [intVec, ratVec, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [Nat.cast_div (hdvd j) (by exact_mod_cast (q j).den_ne_zero), Rat.cast_def]
  have : ((q j).den : ℝ) ≠ 0 := by exact_mod_cast (q j).den_ne_zero
  field_simp

/-- In a convex set `K` containing `p₀` and every `v x`, the point `p₀ + ∑ₓ cₓ (v x - p₀)` lies in
`K` whenever `c ≥ 0` and `∑ₓ cₓ ≤ 1`. -/
theorem add_sum_smul_sub_mem_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK : Convex ℝ K) {κ : Type*} [Fintype κ] {p₀ : E} (hp₀ : p₀ ∈ K) {v : κ → E}
    (hv : ∀ x, v x ∈ K) {c : κ → ℝ} (hc : ∀ x, 0 ≤ c x) (hc1 : ∑ x, c x ≤ 1) :
    p₀ + ∑ x, c x • (v x - p₀) ∈ K := by
  have h := hK.sum_mem (t := Finset.univ) (w := fun o : Option κ => o.elim (1 - ∑ x, c x) c)
    (z := fun o => o.elim p₀ v)
    (fun o _ => by
      cases o with
      | none => simpa using hc1
      | some x => simpa using hc x)
    (by simp [Fintype.sum_option])
    (fun o _ => by
      cases o with
      | none => simpa using hp₀
      | some x => simpa using hv x)
  convert h using 1
  simp only [Fintype.sum_option, Option.elim, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    sub_smul, one_smul]
  abel

/-- For linearly independent `w`, the points `p₀ + ∑ₓ (aₓ / m) wₓ`, `a : κ → Fin N`, are
pairwise distinct. -/
theorem injective_add_sum_div_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {κ : Type*}
    [Fintype κ] {w : κ → E} (hw : LinearIndependent ℝ w) (p₀ : E) {m : ℝ} (hm : m ≠ 0)
    (N : ℕ) : Function.Injective fun a : κ → Fin N => p₀ + ∑ x, (((a x : ℕ) : ℝ) / m) • w x := by
  intro a b hab
  have h : ∑ x, ((((a x : ℕ) : ℝ) / m) - ((b x : ℕ) : ℝ) / m) • w x = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact add_left_cancel hab
  funext x
  have hx := Fintype.linearIndependent_iff.1 hw _ h x
  rw [sub_eq_zero, div_left_inj' hm] at hx
  exact Fin.ext (by exact_mod_cast hx)

/-- Let `K ⊆ ℝ^ι` be convex and bounded, containing `p₀` and points `v x` whose differences
`v x - p₀` are linearly independent, and such that `L₀ p₀` and every `L₀ v x` are integer vectors.
Then `i(K, L₀ (|κ| + 1) k) ≥ (k + 1)^|κ|` for every `k ≥ 1`. -/
theorem pow_le_ehrhartCount_of_linearIndependent {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    (hb : Bornology.IsBounded K) {κ : Type*} [Fintype κ] {p₀ : ι → ℝ} (hp₀ : p₀ ∈ K)
    {v : κ → ι → ℝ} (hv : ∀ x, v x ∈ K) (hli : LinearIndependent ℝ fun x => v x - p₀)
    {L₀ : ℕ} (hL₀ : 0 < L₀) {y₀ : ι → ℤ} (hy₀ : intVec y₀ = (L₀ : ℝ) • p₀) {y : κ → ι → ℤ}
    (hy : ∀ x, intVec (y x) = (L₀ : ℝ) • v x) {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) ^ Fintype.card κ ≤ ehrhartCount K (L₀ * (Fintype.card κ + 1) * k) := by
  classical
  set d := Fintype.card κ with hd
  set n : ℕ := L₀ * (d + 1) * k with hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let c : (κ → Fin (k + 1)) → κ → ℝ := fun a x => ((a x : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) * k)
  let q : (κ → Fin (k + 1)) → (ι → ℝ) := fun a => p₀ + ∑ x, c a x • (v x - p₀)
  have hcsum : ∀ a, ∑ x, c a x ≤ 1 := by
    intro a
    calc ∑ x, c a x ≤ ∑ _x : κ, 1 / ((d + 1 : ℕ) : ℝ) := Finset.sum_le_sum fun x _ => by
          have hax : ((a x : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (a x).2
          simp only [c]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = (d : ℝ) / ((d + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, ← hd, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          push_cast
          linarith
  have hqmem : ∀ a, q a ∈ K := fun a =>
    add_sum_smul_sub_mem_of_convex hK hp₀ hv (fun x => by positivity) (hcsum a)
  let Φ : (κ → Fin (k + 1)) → (ι → ℤ) := fun a =>
    (((d + 1) * k : ℕ) : ℤ) • y₀ + ∑ x, ((a x : ℕ) : ℤ) • (y x - y₀)
  have hΦ : ∀ a, intVec (Φ a) = (n : ℝ) • q a := by
    intro a
    funext j
    have hyj : ∀ x, ((y x j : ℤ) : ℝ) = L₀ * v x j := fun x => by
      simpa [intVec] using congrFun (hy x) j
    have hy₀j : ((y₀ j : ℤ) : ℝ) = L₀ * p₀ j := by simpa [intVec] using congrFun hy₀ j
    simp only [intVec, Φ, q, c, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Pi.sub_apply, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_sub,
      Int.cast_natCast, hyj, hy₀j, hn, mul_add, Finset.mul_sum]
    congr 1
    · push_cast
      ring
    · refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      field_simp
  have hΦinj : Function.Injective Φ := by
    intro a b hab
    have h : (n : ℝ) • q a = (n : ℝ) • q b := by rw [← hΦ, ← hΦ, hab]
    have hn0 : (n : ℝ) ≠ 0 := by
      rw [hn]
      push_cast
      positivity
    exact injective_add_sum_div_smul hli p₀ (m := ((d + 1 : ℕ) : ℝ) * k) (by positivity) (k + 1)
      (smul_right_injective _ hn0 h)
  calc (k + 1) ^ d = (Set.univ : Set (κ → Fin (k + 1))).ncard := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    _ ≤ (latticePoints ((n : ℝ) • K)).ncard := by
        refine Set.ncard_le_ncard_of_injOn Φ (fun a _ => ?_) hΦinj.injOn
          (finite_latticePoints_smul_of_isBounded hb n)
        have h := Set.smul_mem_smul_set (a := (n : ℝ)) (hqmem a)
        rw [← hΦ a] at h
        exact h
    _ = ehrhartCount K n := rfl

/-- The lower bound for a nonempty rational polytope: for some `L > 0`,
`i(P, Lk) ≥ (k + 1)^{dim P}` for every `k ≥ 1`. -/
theorem exists_le_ehrhartCount_mul {P : Set (ι → ℝ)} (hP : IsRationalPolytope P)
    (hne : P.Nonempty) :
    ∃ L : ℕ, 0 < L ∧ ∀ k : ℕ, 1 ≤ k → (k + 1) ^ polytopeDim P ≤ ehrhartCount P (L * k) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨s, rfl⟩ := hP
  set A : Set (ι → ℝ) := ratVec '' (s : Set (ι → ℚ))
  obtain ⟨L₀, hL₀, hz⟩ := exists_intVec_eq_smul_ratVec s
  have hzA : ∀ x ∈ A, ∃ z : ι → ℤ, intVec z = (L₀ : ℝ) • x := by
    rintro _ ⟨q, hq, rfl⟩
    exact hz q hq
  obtain ⟨t, htA, htspan, hti⟩ := exists_affineIndependent ℝ (ι → ℝ) A
  have htne : t.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, AffineSubspace.span_empty, eq_comm, affineSpan_eq_bot] at htspan
    exact (convexHull_nonempty_iff.1 hne).ne_empty htspan
  obtain ⟨p₀, hp₀⟩ := htne
  have := ((s.finite_toSet.image ratVec).subset htA).fintype
  set i₀ : t := ⟨p₀, hp₀⟩
  let w : {x : t // x ≠ i₀} → (ι → ℝ) := fun x => (x.1 : ι → ℝ) -ᵥ (i₀ : ι → ℝ)
  have hli : LinearIndependent ℝ w :=
    (affineIndependent_iff_linearIndependent_vsub ℝ _ i₀).1 hti
  have hspan : vectorSpan ℝ t = Submodule.span ℝ (Set.range w) := by
    conv_lhs => rw [← Subtype.range_coe (s := t)]
    exact vectorSpan_range_eq_span_range_vsub_right_ne ℝ _ i₀
  have hdim : polytopeDim (convexHull ℝ A) = Fintype.card {x : t // x ≠ i₀} := by
    unfold polytopeDim
    rw [affineSpan_convexHull, ← htspan, direction_affineSpan, hspan]
    exact finrank_span_eq_card hli
  rw [hdim]
  choose y hy using fun x : t => hzA x (htA x.2)
  refine ⟨L₀ * (Fintype.card {x : t // x ≠ i₀} + 1), by positivity, fun k hk => ?_⟩
  exact pow_le_ehrhartCount_of_linearIndependent (convex_convexHull ℝ A)
    ((s.finite_toSet.image ratVec).isCompact_convexHull (𝕜 := ℝ)).isBounded
    (subset_convexHull ℝ A (htA hp₀)) (v := fun x => (x.1 : ι → ℝ))
    (fun x => subset_convexHull ℝ A (htA x.1.2)) hli hL₀ (hy i₀) (fun x => hy x.1) hk

end Geometry

section Poles

variable {ι : Type*} [Finite ι]

omit [Finite ι] in
/-- For nonempty `P`, the Ehrhart series of `P` is `∑ i(P, n) xⁿ`. -/
theorem ehrhartSeries_eq_mk {P : Set (ι → ℝ)} (hne : P.Nonempty) :
    ehrhartSeries P = PowerSeries.mk fun n => (ehrhartCount P n : ℚ) := by
  ext n
  rw [ehrhartSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs with h
  · subst h
    rw [ehrhartCount_zero hne, Nat.cast_one]
  · rfl

/-- If `i(P, n)` is a quasipolynomial of quasiperiod `M` and the Ehrhart series of the nonempty
rational polytope `P` is `N / D` in lowest terms, then `D ∣ (1 - x^M)^{dim P + 1}`. -/
theorem dvd_one_sub_X_pow_pow_of_isQuasipolynomial_ehrhartCount {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hne : P.Nonempty) {M : ℕ}
    (hq : IsQuasipolynomial M fun n => (ehrhartCount P n : ℚ)) {N D : ℚ[X]}
    (hND : IsCoprime N D) (hF : ehrhartSeries P * (D : PowerSeries ℚ) = N) :
    D ∣ (1 - X ^ M) ^ (polytopeDim P + 1) := by
  have := Fintype.ofFinite ι
  obtain ⟨s, hs⟩ := hP
  have hb : Bornology.IsBounded P := by
    rw [hs]
    exact ((s.finite_toSet.image ratVec).isCompact_convexHull (𝕜 := ℝ)).isBounded
  obtain ⟨C, hC⟩ := exists_ehrhartCount_le hb
  rw [ehrhartSeries_eq_mk hne] at hF
  refine dvd_one_sub_X_pow_pow_of_isQuasipolynomial hq (B := C) (fun n => ?_) hND hF
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hC n

/-- If `i(P, n)` is a quasipolynomial and the Ehrhart series of the nonempty rational polytope
`P` is `N / D` in lowest terms, then `1` is a root of `D` of multiplicity exactly `dim P + 1`. -/
theorem rootMultiplicity_one_eq_of_isQuasipolynomial_ehrhartCount {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hne : P.Nonempty) {M : ℕ}
    (hq : IsQuasipolynomial M fun n => (ehrhartCount P n : ℚ)) {N D : ℚ[X]}
    (hND : IsCoprime N D) (hF : ehrhartSeries P * (D : PowerSeries ℚ) = N) :
    D.rootMultiplicity 1 = polytopeDim P + 1 := by
  have hdvd := dvd_one_sub_X_pow_pow_of_isQuasipolynomial_ehrhartCount hP hne hq hND hF
  obtain ⟨L, hL, hlow⟩ := exists_le_ehrhartCount_mul hP hne
  rw [ehrhartSeries_eq_mk hne] at hF
  exact le_antisymm (rootMultiplicity_le_of_dvd_one_sub_X_pow_pow hq.1 hdvd 1)
    (le_rootMultiplicity_one_of_growth (fun n => Nat.cast_nonneg _) hq.1 hL hF hdvd
      fun k hk => mod_cast hlow k hk)

/-- If `i(P, n)` is a quasipolynomial and the Ehrhart series of the nonempty rational polytope
`P` is `N / D` in lowest terms, then no complex root of `D` has multiplicity above `dim P + 1`. -/
theorem rootMultiplicity_le_of_isQuasipolynomial_ehrhartCount {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hne : P.Nonempty) {M : ℕ}
    (hq : IsQuasipolynomial M fun n => (ehrhartCount P n : ℚ)) {N D : ℚ[X]}
    (hND : IsCoprime N D) (hF : ehrhartSeries P * (D : PowerSeries ℚ) = N) (z : ℂ) :
    (D.map (algebraMap ℚ ℂ)).rootMultiplicity z ≤ polytopeDim P + 1 := by
  have hdvd := Polynomial.map_dvd (algebraMap ℚ ℂ)
    (dvd_one_sub_X_pow_pow_of_isQuasipolynomial_ehrhartCount hP hne hq hND hF)
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
    at hdvd
  exact rootMultiplicity_le_of_dvd_one_sub_X_pow_pow hq.1 hdvd z

end Poles

end EnumerativeCombinatorics
