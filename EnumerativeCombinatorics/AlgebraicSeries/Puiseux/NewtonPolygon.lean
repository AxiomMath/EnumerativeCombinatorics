/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.Basic
public import EnumerativeCombinatorics.AlgebraicSeries.Puiseux.Hensel

/-!
# The Newton-polygon factorization step

After the substitution `x ↦ x^N`, `y ↦ x^m y` given by the least slope of the Newton polygon, a
monic polynomial over `K[[x]]` with no `y^{n-1}` term factors nontrivially (a step of the
Newton-Puiseux proof of Theorem 6.1.5 of Stanley, *Enumerative Combinatorics* Vol. 2, p. 162).

## Main results

* `EnumerativeCombinatorics.exists_map_expand_comp_eq_mul`: the Newton-polygon step.

## Implementation notes

The least slope is taken at an index `i₀` minimizing `ord(aᵢ) / (n - i)` over the nonzero
coefficients `aᵢ` (`i < n`) of `Q`, and we use `N = n - i₀`, `m = ord(a_{i₀})`. After the
substitution every coefficient is divisible by `x^{mn}`; the quotient reduces modulo `x` to a
monic polynomial with no `y^{n-1}` term which is not `yⁿ`, so in characteristic zero it is not
a power of a single linear factor, and Hensel's lemma
`EnumerativeCombinatorics.exists_monic_mul_eq_of_map_constantCoeff_eq_mul` lifts a
coprime factorization of it.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], p. 162
-/

@[expose] public section

/-!
## The Tschirnhaus shift

Shifting the variable of a monic polynomial of degree `n` by `a_{n-1}/n` removes its `y^{n-1}`
term (a step of the Newton-Puiseux proof of Theorem 6.1.5 of Stanley, *Enumerative
Combinatorics* Vol. 2, p. 162).
-/

namespace EnumerativeCombinatorics

open Polynomial

/-- The Tschirnhaus shift: if `Q = yⁿ + a_{n-1} y^{n-1} + ⋯` is monic of degree `n ≥ 1` over a
commutative ring in which `n` is a unit, then `Q(y - a_{n-1}/n)` has no `y^{n-1}` term. -/
@[enumerative_combinatorics "lem_6_1_p162_tschirnhaus"]
theorem coeff_comp_X_sub_C_eq_zero.{u_2} {R : Type u_2} [CommRing R] {Q : R[X]} (hQ : Q.Monic)
    (hn : 1 ≤ Q.natDegree) (hu : IsUnit (Q.natDegree : R)) :
    (Q.comp (Polynomial.X - Polynomial.C (↑hu.unit⁻¹ * Q.coeff (Q.natDegree - 1)))).coeff
      (Q.natDegree - 1) = 0 := by
  set n := Q.natDegree with hn'
  set c := (↑hu.unit⁻¹ * Q.coeff (n - 1) : R)
  -- The `(n-1)`-st Hasse derivative of `Q` is `a_{n-1} + n y`.
  have hD : hasseDeriv (n - 1) Q = C (Q.coeff (n - 1)) + C (n : R) * X := by
    ext m
    rw [hasseDeriv_coeff, coeff_add, coeff_C, coeff_C_mul, coeff_X]
    rcases m with _ | _ | m
    · simp
    · have h1 : 0 + 1 + (n - 1) = n := by omega
      rw [h1, Nat.choose_symm_of_eq_add (show n = (n - 1) + 1 by omega), Nat.choose_one_right,
        hn', hQ.coeff_natDegree]
      simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hc : Q.comp (X - C c) = taylor (-c) Q := by
    rw [taylor_apply, sub_eq_add_neg, C_neg]
  rw [hc, taylor_coeff, hD]
  simp only [eval_add, eval_C, eval_mul, eval_X, c]
  have : (n : R) * ↑hu.unit⁻¹ = 1 := hu.mul_val_inv
  linear_combination (-Q.coeff (n - 1)) * this

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

variable (K : Type*) [Field K]

variable {K} in
/-- If `m n ≤ N ord(a) + m i`, then `x^{mn}` divides `a(x^N) x^{mi}`; when equality holds, the
quotient has nonzero constant coefficient. -/
theorem exists_expand_mul_X_pow_eq_X_pow_mul (N : ℕ) (hN : N ≠ 0) {a : K⟦X⟧} {m n i : ℕ}
    (h : a ≠ 0 → m * n ≤ N * a.order.toNat + m * i) :
    ∃ b : K⟦X⟧, PowerSeries.expand N hN a * PowerSeries.X ^ (m * i) =
        PowerSeries.X ^ (m * n) * b ∧
      (a ≠ 0 → m * n = N * a.order.toNat + m * i → PowerSeries.constantCoeff b ≠ 0) := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha], absurd ha⟩
  set d := a.order.toNat
  have hle := h ha
  refine ⟨PowerSeries.X ^ (N * d + m * i - m * n) * PowerSeries.expand N hN a.divXPowOrder,
    ?_, fun _ heq => ?_⟩
  · have hexp : PowerSeries.expand N hN a =
        PowerSeries.X ^ (N * d) * PowerSeries.expand N hN a.divXPowOrder := by
      conv_lhs => rw [← X_pow_order_mul_divXPowOrder (f := a)]
      rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul]
    rw [hexp, mul_right_comm, ← pow_add, ← mul_assoc, ← pow_add]
    congr 2
    omega
  · rw [← heq, Nat.sub_self, pow_zero, one_mul, PowerSeries.constantCoeff_expand,
      constantCoeff_divXPowOrder]
    exact coeff_order ha

variable {K} in
/-- Over an algebraically closed field of characteristic zero, a monic polynomial with no
`y^{n-1}` term other than `yⁿ` is a product of two coprime monic factors of positive degree. -/
theorem exists_isCoprime_monic_mul_eq [IsAlgClosed K] [CharZero K] {P : K[X]} (hP : P.Monic)
    (hc : P.coeff (P.natDegree - 1) = 0) (hne : P ≠ Polynomial.X ^ P.natDegree) :
    ∃ g h : K[X], g.Monic ∧ h.Monic ∧ IsCoprime g h ∧ 1 ≤ g.natDegree ∧ 1 ≤ h.natDegree ∧
      P = g * h := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have hdeg : P.natDegree ≠ 0 := fun h0 =>
    hne ((eq_one_of_monic_natDegree_zero hP h0).trans (by rw [h0, pow_zero]))
  obtain ⟨c, hroot⟩ := IsAlgClosed.exists_root P (degree_ne_of_natDegree_ne hdeg)
  obtain ⟨q, hq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 c
  set k := rootMultiplicity c P
  have hk : 0 < k := (rootMultiplicity_pos hP0).2 hroot
  have hmon : ((Polynomial.X - Polynomial.C c) ^ k).Monic := (monic_X_sub_C c).pow k
  have hqm : q.Monic := hmon.of_mul_monic_left (hq ▸ hP)
  have hdegP : P.natDegree = k + q.natDegree := by
    conv_lhs => rw [hq]
    rw [hmon.natDegree_mul hqm, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hqdeg : 1 ≤ q.natDegree := by
    by_contra hlt
    have hq0 : q.natDegree = 0 := by omega
    have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hqm hq0
    have hPk : P = (Polynomial.X - Polynomial.C c) ^ P.natDegree := by
      rw [hdegP, hq0, add_zero]
      conv_lhs => rw [hq, hq1, mul_one]
    have hnext : P.nextCoeff = P.natDegree • (-c) := by
      conv_lhs => rw [hPk]
      rw [(monic_X_sub_C c).nextCoeff_pow, nextCoeff_X_sub_C]
    rw [nextCoeff_of_natDegree_pos (Nat.pos_of_ne_zero hdeg), hc, nsmul_eq_mul] at hnext
    have hc0 : c = 0 := by simpa [hdeg] using hnext.symm
    exact hne (hPk.trans (by rw [hc0, map_zero, sub_zero]))
  exact ⟨_, q, hmon, hqm, ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 hndvd).pow_left,
    by rwa [natDegree_pow, natDegree_X_sub_C, mul_one], hqdeg, hq⟩

/-- A monic polynomial whose coefficients below the leading one all vanish is `X ^ natDegree`. -/
theorem eq_X_pow_natDegree_of_monic_of_coeff_eq_zero {R : Type*} [Semiring R] {Q : R[X]}
    (hQ : Q.Monic) (h : ∀ i < Q.natDegree, Q.coeff i = 0) :
    Q = Polynomial.X ^ Q.natDegree := by
  ext j : 1
  rw [Polynomial.coeff_X_pow]
  rcases lt_trichotomy j Q.natDegree with hj | hj | hj
  · rw [if_neg hj.ne, h j hj]
  · rw [if_pos hj, hj, hQ.coeff_natDegree]
  · rw [if_neg hj.ne', coeff_eq_zero_of_natDegree_lt hj]

/-- If `m / (n - i₀) ≤ a / (n - i)` with `i₀, i < n`, then `m n ≤ (n - i₀) a + m i`. -/
theorem mul_le_sub_mul_add_mul_of_div_le_div {m a n i₀ i : ℕ} (hi₀ : i₀ < n) (hi : i < n)
    (h : (m : ℚ) / ((n : ℚ) - i₀) ≤ a / ((n : ℚ) - i)) : m * n ≤ (n - i₀) * a + m * i := by
  rw [div_le_div_iff₀ (sub_pos.2 (by exact_mod_cast hi₀)) (sub_pos.2 (by exact_mod_cast hi))] at h
  have key : ((m * n : ℕ) : ℚ) ≤ (((n - i₀) * a + m * i : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub hi₀.le]
    nlinarith
  exact_mod_cast key

/-- The Newton-polygon step: let `K` be algebraically closed of characteristic zero and
`Q ∈ K[[x]][y]` monic of degree `n ≥ 2` with no `y^{n-1}` term and `Q ≠ yⁿ`. Then there are
`N ≥ 1`, `m ≥ 0` and monic `g, h ∈ K[[x]][y]` of positive degree with
`Q(x^N, x^m y) = x^{mn} g h`. -/
@[enumerative_combinatorics "lem_6_1_p162_newton_step"]
theorem exists_map_expand_comp_eq_mul [IsAlgClosed K] [CharZero K] {Q : K⟦X⟧[X]} (hQ : Q.Monic)
    (hn : 2 ≤ Q.natDegree) (hc : Q.coeff (Q.natDegree - 1) = 0)
    (hne : Q ≠ Polynomial.X ^ Q.natDegree) :
    ∃ (N : ℕ) (hN : N ≠ 0) (m : ℕ) (g h : K⟦X⟧[X]), g.Monic ∧ h.Monic ∧
      1 ≤ g.natDegree ∧ 1 ≤ h.natDegree ∧
      (Q.map (PowerSeries.expand N hN).toRingHom).comp
          (Polynomial.C (PowerSeries.X ^ m) * Polynomial.X) =
        Polynomial.C (PowerSeries.X ^ (m * Q.natDegree)) * (g * h) := by
  classical
  set n := Q.natDegree with hn_def
  set S := (Finset.range n).filter (fun i => Q.coeff i ≠ 0) with hS_def
  have hS : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hS0
    rw [hS_def, Finset.filter_eq_empty_iff] at hS0
    exact hne (eq_X_pow_natDegree_of_monic_of_coeff_eq_zero hQ fun i hi => by
      simpa using hS0 (Finset.mem_range.2 hi))
  obtain ⟨i₀, hi₀S, hmin⟩ := S.exists_min_image
    (fun i => ((Q.coeff i).order.toNat : ℚ) / ((n : ℚ) - i)) hS
  rw [hS_def, Finset.mem_filter, Finset.mem_range] at hi₀S
  obtain ⟨hi₀n, hai₀⟩ := hi₀S
  set N := n - i₀ with hN_def
  have hN : N ≠ 0 := by omega
  set m := (Q.coeff i₀).order.toNat with hm_def
  have hcond : ∀ i, Q.coeff i ≠ 0 → m * n ≤ N * (Q.coeff i).order.toNat + m * i := by
    intro i hai
    rcases lt_trichotomy i n with hi | hi | hi
    · exact mul_le_sub_mul_add_mul_of_div_le_div hi₀n hi
        (hmin i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hai⟩))
    · rw [hi]
      omega
    · exact absurd (coeff_eq_zero_of_natDegree_lt hi) hai
  choose b hb hb0 using fun i =>
    exists_expand_mul_X_pow_eq_X_pow_mul N hN (a := Q.coeff i) (m := m) (n := n) (i := i)
      (hcond i)
  have hXne : (PowerSeries.X : K⟦X⟧) ^ (m * n) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  set Q' : K⟦X⟧[X] := ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (b i) with hQ'_def
  have hcoeff : ∀ j, Q'.coeff j = if j < n + 1 then b j else 0 := fun j => by
    simp [hQ'_def, finsetSum_coeff, Polynomial.coeff_monomial]
  have hbn : b n = 1 := by
    have := hb n
    rw [hn_def, hQ.coeff_natDegree, map_one, one_mul] at this
    rw [← hn_def] at this
    exact (mul_left_cancel₀ hXne (this.symm.trans (mul_one _).symm))
  have hbz : ∀ i, Q.coeff i = 0 → b i = 0 := by
    intro i hi
    have := hb i
    rw [hi, map_zero, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hXne
  have hQ'le : Q'.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hcoeff, if_neg (by omega)]
  have hQ'n : Q'.coeff n = 1 := by rw [hcoeff, if_pos (by omega), hbn]
  have hQ'm : Q'.Monic := monic_of_natDegree_le_of_coeff_eq_one n hQ'le hQ'n
  have hQ'deg : Q'.natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hQ'le (by simp [hQ'n])
  have hsub : (Q.map (PowerSeries.expand N hN).toRingHom).comp
      (Polynomial.C (PowerSeries.X ^ m) * Polynomial.X) =
        Polynomial.C (PowerSeries.X ^ (m * n)) * Q' := by
    ext j : 1
    rw [comp_C_mul_X_coeff, Polynomial.coeff_map, Polynomial.coeff_C_mul, hcoeff]
    split_ifs with hj
    · rw [← pow_mul]
      exact hb j
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  set P₀ := Q'.map (PowerSeries.constantCoeff (R := K)) with hP₀_def
  have hP₀m : P₀.Monic := hQ'm.map _
  have hP₀deg : P₀.natDegree = n := by rw [hP₀_def, hQ'm.natDegree_map, hQ'deg]
  have hP₀c : P₀.coeff (P₀.natDegree - 1) = 0 := by
    rw [hP₀deg, hP₀_def, Polynomial.coeff_map, hcoeff, if_pos (by omega), hbz _ hc, map_zero]
  have hP₀ne : P₀ ≠ Polynomial.X ^ P₀.natDegree := by
    intro heq
    have h1 := congrArg (fun p => p.coeff i₀) heq
    rw [hP₀deg, Polynomial.coeff_X_pow, if_neg hi₀n.ne, hP₀_def, Polynomial.coeff_map, hcoeff,
      if_pos (by omega)] at h1
    refine hb0 i₀ hai₀ ?_ h1
    rw [← hm_def, hN_def, mul_comm (n - i₀), ← mul_add, Nat.sub_add_cancel hi₀n.le]
  obtain ⟨g₀, h₀, hg₀, hh₀, hcop, hg₀d, hh₀d, hfac⟩ :=
    exists_isCoprime_monic_mul_eq hP₀m hP₀c hP₀ne
  obtain ⟨g, h, hg, hh, hQ'gh, hgm, hhm⟩ :=
    exists_monic_mul_eq_of_map_constantCoeff_eq_mul K hQ'm hg₀ hh₀ hcop hfac
  refine ⟨N, hN, m, g, h, hg, hh, ?_, ?_, by rw [hsub, hQ'gh]⟩
  · rwa [← hg.natDegree_map (PowerSeries.constantCoeff (R := K)), hgm]
  · rwa [← hh.natDegree_map (PowerSeries.constantCoeff (R := K)), hhm]

end EnumerativeCombinatorics
