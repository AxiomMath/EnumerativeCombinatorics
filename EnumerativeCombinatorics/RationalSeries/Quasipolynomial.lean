/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.RationalSeries.Basic
public import EnumerativeCombinatorics.RationalSeries.PolynomialFunction
public import EnumerativeCombinatorics.RationalSeries.MinimalRecurrence
public import EnumerativeCombinatorics.RationalSeries.ExpPolySum
public import EnumerativeCombinatorics.RationalSeries.QuasipolynomialDenominator

/-!
# Quasipolynomials

Section 4.4 of Stanley, *Enumerative Combinatorics* Vol. 1: the periodic-coefficient form of a
quasipolynomial, the uniqueness of its constituents, the behaviour of quasiperiods (a multiple of
a quasiperiod is one, and quasiperiod `1` means a polynomial function), the generating function
`P(x)/(1 - x^N)^{d+1}` of a quasipolynomial of degree at most `d`, Proposition 4.4.1 (the three
equivalent descriptions of a quasipolynomial over `ℂ`; its "Moreover", the degrees of the
polynomials in (4.9), is in
`EnumerativeCombinatorics.RationalSeries.QuasipolynomialDenominator`), the extension of a
quasipolynomial to `ℤ` with the recurrence it satisfies there, and a quasipolynomial that is not a
polynomial function.

Quasipolynomials (`IsQuasipolynomial`, `IsQuasipolynomialInt`) and quasipolynomials of bounded
degree (`IsQuasipolynomialDegLE`) are defined in `EnumerativeCombinatorics.Definitions`, the
degree (`IsQuasipolynomialDeg`) in `EnumerativeCombinatorics.RationalSeries.Basic`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {K : Type*}

/-- The book's primary definition of a quasipolynomial (p. 546) agrees with the constituent form:
`f` is a quasipolynomial of quasiperiod `N` if and only if `N > 0` and
`f(n) = c_d(n) nᵈ + ⋯ + c₀(n)` for some `d` and functions `c₀, …, c_d` that are all periodic
with period `N`. -/
@[enumerative_combinatorics "lem_4_4_p546_periodic_coeffs"]
theorem isQuasipolynomial_iff_exists_periodic_coeffs [CommSemiring K] (N : ℕ) (f : ℕ → K) :
    IsQuasipolynomial N f ↔
      0 < N ∧ ∃ (d : ℕ) (c : ℕ → ℕ → K), (∀ i, Function.Periodic (c i) N) ∧
        ∀ n : ℕ, f n = ∑ i ∈ range (d + 1), c i n * (n : K) ^ i := by
  constructor
  · rintro ⟨hN, p, hp⟩
    refine ⟨hN, (range N).sup fun i => (p i).natDegree, fun i n => (p (n % N)).coeff i,
      fun i n => by simp only [Nat.add_mod_right], fun n => ?_⟩
    rw [hp n, eval_eq_sum_range' (Nat.lt_succ_of_le
      (le_sup (f := fun i => (p i).natDegree) (mem_range.2 (Nat.mod_lt n hN))))]
  · rintro ⟨hN, d, c, hc, hf⟩
    refine ⟨hN, fun r => ∑ i ∈ range (d + 1), C (c i r) * X ^ i, fun n => ?_⟩
    simp only [hf n, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, (hc _).map_mod_nat]

/-- Over a field of characteristic zero, two polynomials that agree at every point
`i + N k` (`k ∈ ℕ`) of an arithmetic progression with `N > 0` are equal. -/
theorem eq_of_forall_eval_add_mul_eq [Field K] [CharZero K] {N : ℕ} (hN : 0 < N) (i : ℕ)
    {p q : K[X]} (h : ∀ k : ℕ, p.eval ((i + N * k : ℕ) : K) = q.eval ((i + N * k : ℕ) : K)) :
    p = q := by
  refine eq_of_infinite_eval_eq p q
    (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((i + N * k : ℕ) : K))
      (fun a b hab => ?_) h)
  exact Nat.eq_of_mul_eq_mul_left hN (Nat.add_left_cancel (Nat.cast_injective hab))

/-- Over a field of characteristic zero the constituents of a quasipolynomial are determined by
the function and the quasiperiod (p. 546): if `f(n) = pᵢ(n)` and `f(n) = qᵢ(n)` whenever
`n ≡ i (mod N)`, then `pᵢ = qᵢ` for every `0 ≤ i < N`. -/
@[enumerative_combinatorics "lem_4_4_p546_constituents_unique"]
theorem constituents_eq_of_forall_eval_mod_eq [Field K] [CharZero K] {N : ℕ} {f : ℕ → K}
    {p q : ℕ → K[X]} (hp : ∀ n : ℕ, f n = (p (n % N)).eval (n : K))
    (hq : ∀ n : ℕ, f n = (q (n % N)).eval (n : K)) {i : ℕ} (hi : i < N) : p i = q i := by
  refine eq_of_forall_eval_add_mul_eq (Nat.zero_lt_of_lt hi) i fun k => ?_
  have hmod : (i + N * k) % N = i := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have h := (hp (i + N * k)).symm.trans (hq (i + N * k))
  rwa [hmod] at h

/-- A quasiperiod is not unique (p. 546): if `N` is a quasiperiod of `f` and `k > 0`, then `kN` is
a quasiperiod of `f`. -/
@[enumerative_combinatorics "lem_4_4_p546_quasiperiod_mul"]
theorem IsQuasipolynomial.mul_quasiperiod [Semiring K] {N : ℕ} {f : ℕ → K}
    (hf : IsQuasipolynomial N f) {k : ℕ} (hk : 0 < k) : IsQuasipolynomial (k * N) f := by
  obtain ⟨hN, p, hp⟩ := hf
  refine ⟨Nat.mul_pos hk hN, fun j => p (j % N), fun n => ?_⟩
  change f n = (p (n % (k * N) % N)).eval (n : K)
  rw [Nat.mod_mod_of_dvd n (dvd_mul_left N k), hp]

/-- `f` is a quasipolynomial of quasiperiod `1` if and only if it is a polynomial function: there
is a polynomial `p` with `f(n) = p(n)` for all `n ∈ ℕ` (p. 546). -/
@[enumerative_combinatorics "lem_4_4_p546_quasiperiod_one"]
theorem isQuasipolynomial_one_iff [Semiring K] (f : ℕ → K) :
    IsQuasipolynomial 1 f ↔ ∃ p : K[X], ∀ n : ℕ, f n = p.eval (n : K) := by
  constructor
  · rintro ⟨-, p, hp⟩
    exact ⟨p 0, fun n => by rw [hp, Nat.mod_one]⟩
  · rintro ⟨p, hp⟩
    exact ⟨Nat.one_pos, fun _ => p, hp⟩

/-! ### The polynomial `(1 - x^N)^{d+1}` and its recurrence -/

/-- `(1 - x^N)^d` is `(1 - x)^d` with `x` replaced by `x^N`. -/
private theorem one_sub_X_pow_pow_eq_expand [CommRing K] (N d : ℕ) :
    ((1 - X ^ N : K[X]) ^ d) = expand K N ((1 - X) ^ d) := by
  simp [map_pow, map_sub]

/-- `(1 - x^N)^d` has degree `N d`. -/
theorem natDegree_one_sub_X_pow_pow [Field K] (N d : ℕ) :
    ((1 - X ^ N : K[X]) ^ d).natDegree = N * d := by
  rw [one_sub_X_pow_pow_eq_expand, natDegree_expand, natDegree_pow]
  have hdeg : (1 - X : K[X]).natDegree = 1 := by
    rw [sub_eq_neg_add, natDegree_add_eq_left_of_natDegree_lt] <;> simp
  rw [hdeg]
  ring

/-- The recurrence sum of `(1 - x^N)^{d+1}`: for `N > 0` and any `ψ : ℕ → K`,
`∑_{i ≤ N(d+1)} [x^i](1 - x^N)^{d+1} ψ(N(d+1) - i) = ∑_{i ≤ d+1} (-1)^{d+1-i} C(d+1, i) ψ(N i)`. -/
private theorem sum_coeff_one_sub_X_pow_pow_mul [Field K] {N : ℕ} (hN : 0 < N) (d : ℕ)
    (ψ : ℕ → K) :
    ∑ i ∈ range (N * (d + 1) + 1), ((1 - X ^ N : K[X]) ^ (d + 1)).coeff i * ψ (N * (d + 1) - i) =
      ∑ i ∈ range (d + 2), (-1) ^ (d + 1 - i) * ((d + 1).choose i : K) * ψ (N * i) := by
  have hc : ∀ i, ((1 - X ^ N : K[X]) ^ (d + 1)).coeff i =
      if N ∣ i then (-1) ^ (i / N) * ((d + 1).choose (i / N) : K) else 0 := fun i => by
    rw [one_sub_X_pow_pow_eq_expand, coeff_expand hN, coeff_one_sub_X_pow]
  have hle : ∀ j, N * j < N * (d + 1) + 1 ↔ j < d + 2 := fun j => by
    rw [Nat.lt_succ_iff, Nat.lt_succ_iff]
    exact Nat.mul_le_mul_left_iff hN
  have hinj : Set.InjOn (fun j => N * j) (range (d + 2)) := fun a _ b _ h =>
    Nat.eq_of_mul_eq_mul_left hN h
  rw [← sum_subset (s₁ := (range (d + 2)).image (fun j => N * j)), sum_image hinj,
    ← sum_range_reflect]
  · refine sum_congr rfl fun j hj => ?_
    have hj : j ≤ d + 1 := Nat.lt_succ_iff.1 (mem_range.1 hj)
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hj
    rw [hc, if_pos (dvd_mul_right N _), Nat.mul_div_cancel_left _ hN,
      show d + 2 - 1 - j = t by omega, ht, mul_add,
      Nat.add_sub_cancel_left, Nat.add_sub_cancel, Nat.choose_symm_add]
  · intro i hi
    simp only [mem_image, mem_range] at hi ⊢
    obtain ⟨j, hj, rfl⟩ := hi
    exact (hle j).2 hj
  · intro i hi hni
    rw [hc, if_neg, zero_mul]
    rintro ⟨j, rfl⟩
    exact hni (mem_image.2 ⟨j, mem_range.2 ((hle j).1 (mem_range.1 hi)), rfl⟩)

/-- For `N > 0`, `f : ℕ → K` satisfies the recurrence (4.2) of `(1 - x^N)^{d+1}` if and only if
`∑_{i ≤ d+1} (-1)^{d+1-i} C(d+1, i) f(n + N i) = 0` for every `n ∈ ℕ`. -/
private theorem satisfiesRecurrence_one_sub_X_pow_pow_iff [Field K] {N : ℕ} (hN : 0 < N) (d : ℕ)
    (f : ℕ → K) :
    SatisfiesRecurrence ((1 - X ^ N) ^ (d + 1)) f ↔
      ∀ n : ℕ, ∑ i ∈ range (d + 2), (-1) ^ (d + 1 - i) * ((d + 1).choose i : K) * f (n + N * i)
        = 0 := by
  unfold SatisfiesRecurrence
  rw [natDegree_one_sub_X_pow_pow]
  refine forall_congr' fun n => ?_
  rw [← sum_coeff_one_sub_X_pow_pow_mul hN d fun m => f (n + m)]
  refine Eq.congr_left (sum_congr rfl fun i hi => ?_)
  rw [Nat.add_sub_assoc (Nat.lt_succ_iff.1 (mem_range.1 hi))]

/-- For `N > 0`, `F : ℤ → K` satisfies the recurrence (4.2) of `(1 - x^N)^{d+1}` on `ℤ` if and
only if `∑_{i ≤ d+1} (-1)^{d+1-i} C(d+1, i) F(n + N i) = 0` for every `n ∈ ℤ`. -/
private theorem satisfiesRecurrenceInt_one_sub_X_pow_pow_iff [Field K] {N : ℕ} (hN : 0 < N) (d : ℕ)
    (F : ℤ → K) :
    SatisfiesRecurrenceInt ((1 - X ^ N) ^ (d + 1)) F ↔
      ∀ n : ℤ, ∑ i ∈ range (d + 2), (-1) ^ (d + 1 - i) * ((d + 1).choose i : K) *
        F (n + ((N * i : ℕ) : ℤ)) = 0 := by
  unfold SatisfiesRecurrenceInt
  rw [natDegree_one_sub_X_pow_pow]
  refine forall_congr' fun n => ?_
  rw [← sum_coeff_one_sub_X_pow_pow_mul hN d fun m => F (n + (m : ℤ))]
  refine Eq.congr_left (sum_congr rfl fun i hi => ?_)
  rw [Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hi)), add_sub_assoc]

/-- The `(d+1)`-st difference with step `b` of a polynomial of degree at most `d` vanishes:
`∑_{i ≤ d+1} (-1)^{d+1-i} C(d+1, i) h(a + b i) = 0`. -/
private theorem sum_neg_one_pow_choose_mul_eval_eq_zero [Field K] {d : ℕ} {h : K[X]}
    (hd : h.natDegree ≤ d) (a b : K) :
    ∑ i ∈ range (d + 2), (-1) ^ (d + 1 - i) * ((d + 1).choose i : K) * h.eval (a + b * i) = 0 := by
  set h' := h.comp (C b * X + C a)
  have hdeg : h'.natDegree < d + 1 :=
    Nat.lt_succ_of_le (natDegree_comp_le.trans (by
      simpa using Nat.mul_le_mul hd (natDegree_linear_le (a := b) (b := a))))
  have := congrFun (fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at this
  refine (sum_congr rfl fun i _ => ?_).trans this
  simp [h', add_comm a, mul_comm b]

/-- For `N > 0`, a quasipolynomial of quasiperiod `N` and degree at most `d` satisfies the
recurrence (4.2) of `(1 - x^N)^{d+1}`. -/
theorem satisfiesRecurrence_one_sub_X_pow_pow_of_isQuasipolynomialDegLE [Field K] {N d : ℕ}
    {f : ℕ → K} (hf : IsQuasipolynomialDegLE N d f) :
    SatisfiesRecurrence ((1 - X ^ N : K[X]) ^ (d + 1)) f := by
  obtain ⟨hN, p, hpd, hp⟩ := hf
  rw [satisfiesRecurrence_one_sub_X_pow_pow_iff hN]
  intro n
  refine (sum_congr rfl fun i _ => ?_).trans
    (sum_neg_one_pow_choose_mul_eval_eq_zero (hpd (n % N) (Nat.mod_lt n hN)) (n : K) (N : K))
  rw [hp, Nat.add_mul_mod_self_left]
  push_cast
  rfl

/-- Over a field of characteristic zero, for `N > 0`, a function satisfying the recurrence (4.2)
of `(1 - x^N)^{d+1}` is a quasipolynomial of quasiperiod `N` and degree at most `d`. -/
theorem isQuasipolynomialDegLE_of_satisfiesRecurrence_one_sub_X_pow_pow [Field K] [CharZero K]
    {N d : ℕ} {f : ℕ → K} (hN : 0 < N)
    (hrec : SatisfiesRecurrence ((1 - X ^ N : K[X]) ^ (d + 1)) f) :
    IsQuasipolynomialDegLE N d f := by
  rw [satisfiesRecurrence_one_sub_X_pow_pow_iff hN] at hrec
  have hres : ∀ r : ℕ, ∃ h : K[X], h.degree ≤ d ∧ ∀ k : ℕ, f (r + N * k) = h.eval (k : K) := by
    intro r
    refine ((tfae_mk_mul_one_sub_X_pow_sum_choose_shift_polynomial
      (fun k => f (r + N * k)) d).out 1 2).1 fun n => ?_
    refine (sum_congr rfl fun i _ => ?_).trans (hrec (r + N * n))
    simp only [mul_add, add_assoc]
  choose h hhd hh using hres
  have hN' : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  refine ⟨hN, fun r => (h r).comp (C (N : K)⁻¹ * X + C (-((N : K)⁻¹ * r))), fun r _ => ?_,
    fun n => ?_⟩
  · refine natDegree_comp_le.trans ?_
    simpa using Nat.mul_le_mul (natDegree_le_of_degree_le (hhd r))
      (natDegree_linear_le (a := (N : K)⁻¹) (b := -((N : K)⁻¹ * r)))
  · have hn : (n : K) = ((n % N : ℕ) : K) + N * ((n / N : ℕ) : K) := by
      exact_mod_cast (Nat.mod_add_div n N).symm
    conv_lhs => rw [← Nat.mod_add_div n N]
    rw [hh, eval_comp]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    congr 1
    rw [hn]
    field_simp
    ring

/-- Over a field of characteristic zero, for `N > 0`, `f` is a quasipolynomial of quasiperiod `N`
and degree at most `d` if and only if `∑ f(n) xⁿ = P(x)/(1 - x^N)^{d+1}` for a polynomial `P`
with `deg P < N(d + 1)`, written with the denominator cleared (p. 546, the route of
Proposition 4.4.1). -/
@[enumerative_combinatorics "lem_4_4_p546_one_sub_pow_N"]
theorem isQuasipolynomialDegLE_iff_exists_mk_mul_one_sub_X_pow_pow [Field K] [CharZero K]
    {N : ℕ} (hN : 0 < N) (d : ℕ) (f : ℕ → K) :
    IsQuasipolynomialDegLE N d f ↔
      ∃ P : K[X], P.degree < ↑(N * (d + 1)) ∧
        PowerSeries.mk f * (((1 - X ^ N) ^ (d + 1) : K[X]) : PowerSeries K) = P := by
  constructor
  · intro hf
    obtain ⟨P, hP, hPf⟩ := (exists_degree_lt_mk_mul_eq_iff_satisfiesRecurrence _ f).2
      (satisfiesRecurrence_one_sub_X_pow_pow_of_isQuasipolynomialDegLE hf)
    rw [natDegree_one_sub_X_pow_pow] at hP
    exact ⟨P, hP, hPf⟩
  · rintro ⟨P, hP, hPf⟩
    exact isQuasipolynomialDegLE_of_satisfiesRecurrence_one_sub_X_pow_pow hN
      ((exists_degree_lt_mk_mul_eq_iff_satisfiesRecurrence _ f).1
        ⟨P, by rwa [natDegree_one_sub_X_pow_pow], hPf⟩)

/-! ### Factorising the denominator over `ℂ` -/

/-- Over `ℂ`, a polynomial `Q` with `Q(0) ≠ 0` is `Q(0) ∏ᵢ (1 - γᵢ x)^{mᵢ}` for distinct nonzero
`γ₁, …, γ_k` with each `γᵢ⁻¹` a root of `Q` of multiplicity `mᵢ`. -/
private theorem exists_fin_factorization (Q : ℂ[X]) (hQ0 : Q.coeff 0 ≠ 0) :
    ∃ (k : ℕ) (γ : Fin k → ℂ), Function.Injective γ ∧ (∀ i, γ i ≠ 0) ∧
      (∀ i, Q.IsRoot (γ i)⁻¹) ∧
      C (Q.coeff 0)⁻¹ * Q = ∏ i, (1 - C (γ i) * X) ^ Q.rootMultiplicity (γ i)⁻¹ := by
  classical
  have hQ : Q ≠ 0 := fun h => hQ0 (by simp [h])
  have h := C_inv_coeff_zero_mul_eq_prod hQ0
  set c := Q.coeff 0
  set S := Q.roots.toFinset
  have hS : ∀ α ∈ S, Q.IsRoot α := fun α hα => (mem_roots hQ).1 (Multiset.mem_toFinset.1 hα)
  have hS0 : ∀ α ∈ S, α ≠ 0 := by
    rintro α hα rfl
    have h0 := hS 0 hα
    rw [IsRoot, ← coeff_zero_eq_eval_zero] at h0
    exact hQ0 h0
  let e := S.equivFin.symm
  refine ⟨S.card, fun i => ((e i : ℂ))⁻¹, fun i j hij => e.injective (Subtype.ext
    (inv_injective hij)), fun i => inv_ne_zero (hS0 _ (e i).2), fun i => ?_, ?_⟩
  · simpa only [inv_inv] using hS _ (e i).2
  · rw [h, ← prod_coe_sort S, ← e.prod_comp]
    simp only [inv_inv]

/-- Proposition 4.4.1 (ii) ⇒ (iii): if `∑ f(n) xⁿ = P(x)/Q(x)` with `Q(0) ≠ 0`, `deg P < deg Q`
and every root of `Q` an `N`-th root of unity, then `f(n) = ∑_γ R_γ(n) γⁿ` over the `N`-th roots
of unity `γ`. -/
private theorem exists_sum_nthRoots_of_mk_mul_eq {N : ℕ} (hN : 0 < N) {f : ℕ → ℂ} {P Q : ℂ[X]}
    (hQ0 : Q.coeff 0 ≠ 0) (hdeg : P.degree < Q.degree)
    (hroots : ∀ α : ℂ, Q.IsRoot α → α ^ N = 1)
    (hF : PowerSeries.mk f * (Q : PowerSeries ℂ) = P) :
    ∃ R : ℂ → ℂ[X], ∀ n : ℕ,
      f n = ∑ γ ∈ nthRootsFinset N (1 : ℂ), (R γ).eval (n : ℂ) * γ ^ n := by
  classical
  have hQ : Q ≠ 0 := fun h => hQ0 (by simp [h])
  rcases Nat.eq_zero_or_pos Q.natDegree with hd | hd
  · refine ⟨0, fun n => ?_⟩
    have hP : P = 0 := by
      rw [degree_eq_natDegree hQ, hd] at hdeg
      exact degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 hdeg)
    have h := congrArg (PowerSeries.coeff n) hF
    rw [hP, eq_C_of_natDegree_eq_zero hd, coe_C, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_mk] at h
    simpa [hQ0] using h
  obtain ⟨k, γ, hinj, hγ0, hroot, hprod⟩ := exists_fin_factorization Q hQ0
  set c := Q.coeff 0
  have hc : c⁻¹ ≠ 0 := inv_ne_zero hQ0
  have hthm := (tfae_mk_mul_eq_satisfiesRecurrence_expPolySum (C c⁻¹ * Q)
    (by rw [coeff_C_mul, inv_mul_cancel₀ hQ0]) (by rwa [natDegree_C_mul hc]) γ
    (fun i => Q.rootMultiplicity (γ i)⁻¹) hinj hγ0
    (fun i => (rootMultiplicity_pos hQ).2 (hroot i)) hprod f).out 0 2
  obtain ⟨Pi, -, hPi⟩ := hthm.1 ⟨C c⁻¹ * P,
    by rwa [degree_C_mul hc, natDegree_C_mul hc, ← degree_eq_natDegree hQ],
    by rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hF]; ring⟩
  refine ⟨fun β => ∑ i, if γ i = β then Pi i else 0, fun n => ?_⟩
  rw [hPi n]
  simp only [expPolySum, Int.cast_natCast, zpow_natCast, eval_finsetSum, apply_ite (eval _),
    eval_zero, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq, if_pos]
  rw [mem_nthRootsFinset hN]
  have := hroots _ (hroot i)
  rwa [inv_pow, inv_eq_one] at this

/-- Proposition 4.4.1 (i) ⇔ (ii) ⇔ (iii). For `f : ℕ → ℂ` and `N > 0` the following are
equivalent:
(i) `f` is a quasipolynomial of quasiperiod `N`;
(ii) `∑ f(n) xⁿ = P(x)/Q(x)` for polynomials `P, Q` with `Q(0) ≠ 0`, `deg P < deg Q`, and every
zero `α` of `Q` satisfying `α^N = 1` (the denominator cleared; no reduction to lowest terms is
required);
(iii) `f(n) = ∑_γ P_γ(n) γⁿ` for all `n ≥ 0`, the sum over the distinct `N`-th roots of unity
`γ`, for polynomials `P_γ`. -/
@[enumerative_combinatorics "prop_4_4_1a"]
theorem tfae_isQuasipolynomial_mk_mul_eq_sum_nthRoots {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ) :
    List.TFAE
      [IsQuasipolynomial N f,
        ∃ P Q : ℂ[X], Q.coeff 0 ≠ 0 ∧ P.degree < Q.degree ∧ (∀ α : ℂ, Q.IsRoot α → α ^ N = 1) ∧
          PowerSeries.mk f * (Q : PowerSeries ℂ) = P,
        ∃ P : ℂ → ℂ[X], ∀ n : ℕ,
          f n = ∑ γ ∈ nthRootsFinset N (1 : ℂ), (P γ).eval (n : ℂ) * γ ^ n] := by
  tfae_have 1 → 2 := by
    rintro ⟨-, p, hp⟩
    set d := (range N).sup fun i => (p i).natDegree
    obtain ⟨P, hP, hPf⟩ := (isQuasipolynomialDegLE_iff_exists_mk_mul_one_sub_X_pow_pow hN d f).1
      ⟨hN, p, fun i hi => le_sup (f := fun i => (p i).natDegree) (mem_range.2 hi), hp⟩
    have h0 : ((1 - X ^ N : ℂ[X]) ^ (d + 1)).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero]
      simp [zero_pow hN.ne']
    have hne : ((1 - X ^ N : ℂ[X]) ^ (d + 1)) ≠ 0 := fun h => by simp [h] at h0
    refine ⟨P, (1 - X ^ N) ^ (d + 1), h0 ▸ one_ne_zero, ?_, fun α hα => ?_, hPf⟩
    · rwa [degree_eq_natDegree hne, natDegree_one_sub_X_pow_pow]
    · rw [IsRoot, eval_pow, eval_sub, eval_one, eval_pow, eval_X,
        pow_eq_zero_iff (Nat.succ_ne_zero d)] at hα
      exact (sub_eq_zero.1 hα).symm
  tfae_have 2 → 3 := fun ⟨_, _, h0, hd, hr, hF⟩ => exists_sum_nthRoots_of_mk_mul_eq hN h0 hd hr hF
  tfae_have 3 → 1 := by
    rintro ⟨R, hR⟩
    refine ⟨hN, fun r => ∑ γ ∈ nthRootsFinset N (1 : ℂ), C (γ ^ r) * R γ, fun n => ?_⟩
    rw [hR n, eval_finsetSum]
    refine sum_congr rfl fun γ hγ => ?_
    rw [eval_mul, eval_C, mul_comm]
    congr 1
    rw [mem_nthRootsFinset hN] at hγ
    conv_lhs => rw [← Nat.mod_add_div n N, pow_add, pow_mul, hγ, one_pow, mul_one]
  tfae_finish

/-- On natural numbers the residue `(n mod N).toNat` taken in `ℤ` is the residue taken in `ℕ`. -/
private theorem toNat_natCast_emod (n N : ℕ) : ((n : ℤ) % (N : ℤ)).toNat = n % N := by
  rw [← Int.natCast_mod, Int.toNat_natCast]

/-- The residue `(m mod N).toNat` of an integer `m` is less than `N`, for `N > 0`. -/
private theorem toNat_emod_lt {N : ℕ} (hN : 0 < N) (m : ℤ) : (m % (N : ℤ)).toNat < N := by
  have h1 := Int.emod_nonneg m (Int.natCast_ne_zero.2 hN.ne')
  have h2 := Int.emod_lt_of_pos m (Int.natCast_pos.2 hN)
  omega

/-- Over a field of characteristic zero, the constituent of a residue class `r < N` of a
quasipolynomial `F : ℤ → K` is determined by the values of `F` on `ℕ`. -/
private theorem IsQuasipolynomialInt.constituent_eq [Field K] [CharZero K] {N : ℕ} {F : ℤ → K}
    {p : ℕ → K[X]} (hN : 0 < N) (hp : ∀ n : ℤ, F n = (p (n % (N : ℤ)).toNat).eval (n : K))
    {q : ℕ → K[X]} (hq : ∀ n : ℕ, F n = (q (n % N)).eval (n : K)) {r : ℕ} (hr : r < N) :
    p r = q r := by
  refine eq_of_forall_eval_add_mul_eq hN r fun k => ?_
  have hmod : (r + N * k) % N = r := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have h1 := hp (r + N * k : ℕ)
  rw [toNat_natCast_emod, hmod, Int.cast_natCast, hq, hmod] at h1
  exact h1.symm

/-- Over a field of characteristic zero, a quasipolynomial `f : ℕ → K` of quasiperiod `N` has a
unique extension `F : ℤ → K` that is a quasipolynomial of quasiperiod `N` on `ℤ`
(p. 546, "or `f : ℤ → ℂ`"; used for Theorem 4.6.9). -/
@[enumerative_combinatorics "lem_4_4_p546_int_extension"]
theorem IsQuasipolynomial.existsUnique_isQuasipolynomialInt [Field K] [CharZero K] {N : ℕ}
    {f : ℕ → K} (hf : IsQuasipolynomial N f) :
    ∃! F : ℤ → K, IsQuasipolynomialInt N F ∧ ∀ n : ℕ, F n = f n := by
  obtain ⟨hN, p, hp⟩ := hf
  have hF : IsQuasipolynomialInt N fun m : ℤ => (p (m % (N : ℤ)).toNat).eval (m : K) :=
    ⟨hN, p, fun _ => rfl⟩
  refine ⟨_, ⟨hF, fun n => ?_⟩, fun G hG => ?_⟩
  · simp only [toNat_natCast_emod, Int.cast_natCast, hp n]
  · obtain ⟨-, q, hq⟩ := hG.1
    funext m
    have hpq := IsQuasipolynomialInt.constituent_eq hN hq (q := p)
      (fun n => by rw [hG.2 n, hp n]) (toNat_emod_lt hN m)
    rw [hq, hpq]

/-- Over a field of characteristic zero, if `f : ℕ → K` is a quasipolynomial of quasiperiod `N`
and degree at most `d`, and `F : ℤ → K` is a quasipolynomial of quasiperiod `N` extending `f`,
then `F` satisfies the recurrence (4.2) of `(1 - x^N)^{d+1}` for all `n ∈ ℤ`, so that
Proposition 4.2.3 applies to it (p. 546). -/
@[enumerative_combinatorics "lem_4_4_p546_int_extension_recurrence"]
theorem satisfiesRecurrenceInt_one_sub_X_pow_pow_of_isQuasipolynomialDegLE [Field K] [CharZero K]
    {N d : ℕ} {f : ℕ → K} (hf : IsQuasipolynomialDegLE N d f) {F : ℤ → K}
    (hF : IsQuasipolynomialInt N F) (hFf : ∀ n : ℕ, F n = f n) :
    SatisfiesRecurrenceInt ((1 - X ^ N) ^ (d + 1)) F := by
  obtain ⟨hN, p, hpd, hp⟩ := hf
  obtain ⟨-, q, hq⟩ := hF
  rw [satisfiesRecurrenceInt_one_sub_X_pow_pow_iff hN]
  intro n
  have hqp : q (n % (N : ℤ)).toNat = p (n % (N : ℤ)).toNat :=
    IsQuasipolynomialInt.constituent_eq hN hq (fun m => by rw [hFf, hp]) (toNat_emod_lt hN n)
  have hd : (q (n % (N : ℤ)).toNat).natDegree ≤ d := hqp ▸ hpd _ (toNat_emod_lt hN n)
  refine (sum_congr rfl fun i _ => ?_).trans
    (sum_neg_one_pow_choose_mul_eval_eq_zero hd (n : K) (N : K))
  rw [hq, Nat.cast_mul, Int.add_mul_emod_self_left]
  push_cast
  rfl

/-- Over a field of characteristic zero, `f(n) = n mod 2` is a quasipolynomial of quasiperiod `2`
that is not a polynomial function: quasipolynomials are more than polynomials (p. 546). -/
@[enumerative_combinatorics "lem_4_4_p546_witness"]
theorem isQuasipolynomial_mod_two_and_not_exists_eval_eq [Field K] [CharZero K] :
    IsQuasipolynomial 2 (fun n : ℕ => ((n % 2 : ℕ) : K)) ∧
      ¬ ∃ p : K[X], ∀ n : ℕ, ((n % 2 : ℕ) : K) = p.eval (n : K) := by
  refine ⟨⟨two_pos, fun j => C (j : K), fun n => by rw [eval_C]⟩, ?_⟩
  rintro ⟨p, hp⟩
  have h0 : p = 0 := eq_of_forall_eval_add_mul_eq (N := 2) (by norm_num) 0 fun k => by
    rw [← hp, eval_zero, Nat.zero_add, Nat.mul_mod_right, Nat.cast_zero]
  simpa [h0] using hp 1

end EnumerativeCombinatorics
