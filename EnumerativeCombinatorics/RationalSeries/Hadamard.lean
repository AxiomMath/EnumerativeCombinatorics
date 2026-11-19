/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.RationalSeries.Basic

/-!
# Closure properties of rational power series and the Hadamard product

## Linear combinations, products, quotients, recurrences and the Hadamard product

Section 4.2 of Stanley, *Enumerative Combinatorics* Vol. 1 (p. 542): rational power series are
closed under linear combinations, products and exact quotients; a power series `∑ f(n) xⁿ` is
rational if and only if, from some index `N` on, its coefficients satisfy a linear recurrence
(4.2); a solution of a linear recurrence is a sequence `n ↦ uᵀ Cⁿ w` of a matrix power, and every
such sequence satisfies (after a shift) the recurrence of the reversed characteristic polynomial
of the matrix; and Proposition 4.2.5, the closure of rational power series under the Hadamard
product, over any field.

## Sums, products, determinants and adjugates

The closure of rational power series `F ∈ K[[x]]` under `0`, `1`, `+`, `-`, negation, finite sums
and products, and determinants and adjugate entries of matrices of rational series, used in the
proof of Proposition 4.7.20(b) of Stanley, *Enumerative Combinatorics* Vol. 1.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

section Field

variable {K : Type*} [Field K]

/-- Rational power series are closed under linear combinations: if `F` and `G` are rational, then
so is `αF + βG` for all scalars `α, β` (p. 542). -/
@[enumerative_combinatorics "lem_4_2_p542_rational_closure"]
theorem IsRationalSeries.smul_add_smul {F G : PowerSeries K} (hF : IsRationalSeries F)
    (hG : IsRationalSeries G) (α β : K) : IsRationalSeries (α • F + β • G) := by
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hF
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hG
  refine ⟨C α * P₁ * Q₂ + C β * P₂ * Q₁, Q₁ * Q₂, by
    rw [mul_coeff_zero]; exact mul_ne_zero hQ₁ hQ₂, ?_⟩
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, ← h₁, ← h₂,
    PowerSeries.smul_eq_C_mul]
  ring

/-- Rational power series are closed under products: if `F` and `G` are rational, then so is
`FG` (p. 542). -/
@[enumerative_combinatorics "lem_4_2_p542_rational_mul"]
theorem IsRationalSeries.mul {F G : PowerSeries K} (hF : IsRationalSeries F)
    (hG : IsRationalSeries G) : IsRationalSeries (F * G) := by
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hF
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hG
  refine ⟨P₁ * P₂, Q₁ * Q₂, by rw [mul_coeff_zero]; exact mul_ne_zero hQ₁ hQ₂, ?_⟩
  simp only [Polynomial.coe_mul, ← h₁, ← h₂]
  ring

/-- Rational power series are closed under exact quotients: if `F` and `G ≠ 0` are rational and
`F = GH` for a power series `H` (that is, `F/G ∈ K[[x]]`), then `H = F/G` is rational
(p. 542). -/
@[enumerative_combinatorics "lem_4_2_p542_rational_div"]
theorem IsRationalSeries.of_eq_mul {F G H : PowerSeries K} (hF : IsRationalSeries F)
    (hG : IsRationalSeries G) (hG0 : G ≠ 0) (h : F = G * H) : IsRationalSeries H := by
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hF
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hG
  have hQ₂0 : (Q₂ : PowerSeries K) ≠ 0 := fun h0 => hQ₂ <| by
    rw [← Polynomial.coeff_coe, h0, map_zero]
  have hP₂ : P₂ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coe_zero] at h₂
    exact mul_ne_zero hG0 hQ₂0 h₂
  -- write `P₂ = X^k P₂'` with `P₂'(0) ≠ 0`
  set k := P₂.natTrailingDegree
  obtain ⟨P₂', hP₂'⟩ : X ^ k ∣ P₂ :=
    X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have hP₂'0 : P₂'.coeff 0 ≠ 0 := by
    rw [← show P₂.coeff k = P₂'.coeff 0 by
      rw [hP₂', coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]]
    exact mt coeff_natTrailingDegree_eq_zero.1 hP₂
  -- `X^k (H P₂' Q₁) = P₁ Q₂`
  have hkey : (PowerSeries.X : PowerSeries K) ^ k * (H * ((P₂' * Q₁ : K[X]) : PowerSeries K)) =
      ((P₁ * Q₂ : K[X]) : PowerSeries K) := by
    have e : ((X ^ k * P₂' : K[X]) : PowerSeries K) = G * Q₂ := by rw [← hP₂', h₂]
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at e ⊢
    rw [← h₁, h]
    linear_combination (H * (Q₁ : PowerSeries K)) * e
  -- hence `X^k ∣ P₁ Q₂` as polynomials
  obtain ⟨R, hR⟩ : X ^ k ∣ P₁ * Q₂ := by
    refine X_pow_dvd_iff.2 fun d hd => ?_
    rw [← Polynomial.coeff_coe, ← hkey, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  refine ⟨R, P₂' * Q₁, by rw [mul_coeff_zero]; exact mul_ne_zero hP₂'0 hQ₁, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero k (PowerSeries.X_ne_zero (R := K)))
  rw [hkey, hR, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]

/-- The power series `∑ f(n) xⁿ` is rational if and only if there are `N ∈ ℕ` and a polynomial
`Q` with `Q(0) = 1` such that the shifted sequence `n ↦ f(n + N)` satisfies the linear recurrence
(4.2) of `Q`, over any field (p. 542, the route to Proposition 4.2.5). -/
@[enumerative_combinatorics "lem_4_2_p542_rational_iff_eventually_recurrence"]
theorem isRationalSeries_mk_iff_exists_satisfiesRecurrence_add (f : ℕ → K) :
    IsRationalSeries (PowerSeries.mk f) ↔
      ∃ N : ℕ, ∃ Q : K[X], Q.coeff 0 = 1 ∧ SatisfiesRecurrence Q (fun n => f (n + N)) := by
  constructor
  · rintro ⟨P, Q, hQ, hFQ⟩
    -- normalise the denominator to `Q(0) = 1`
    set c := Q.coeff 0
    set Q' := C c⁻¹ * Q
    set P' := C c⁻¹ * P
    have hQ' : Q'.coeff 0 = 1 := by rw [coeff_C_mul, inv_mul_cancel₀ hQ]
    have hFQ' : PowerSeries.mk f * (Q' : PowerSeries K) = P' := by
      simp only [Q', P', Polynomial.coe_mul, ← hFQ]
      ring
    refine ⟨P'.natDegree + 1, Q', hQ', fun n => ?_⟩
    have e := congrArg (PowerSeries.coeff (n + Q'.natDegree + (P'.natDegree + 1))) hFQ'
    rw [coeff_mk_mul_coe_of_natDegree_le le_rfl f (by omega), Polynomial.coeff_coe,
      coeff_eq_zero_of_natDegree_lt (by omega)] at e
    rw [← e]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    change Q'.coeff i * f (n + Q'.natDegree - i + (P'.natDegree + 1)) = _
    congr 2
    omega
  · rintro ⟨N, Q, hQ, hrec⟩
    refine ⟨PowerSeries.trunc (N + Q.natDegree) (PowerSeries.mk f * (Q : PowerSeries K)), Q,
      hQ ▸ one_ne_zero, ?_⟩
    ext m
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hm
    · rfl
    rw [coeff_mk_mul_coe_of_natDegree_le le_rfl f (by omega), ← hrec (m - N - Q.natDegree)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    change _ = Q.coeff i * f (m - N - Q.natDegree + Q.natDegree - i + N)
    congr 2
    omega

end Field

section CommRing

variable {R : Type*} [CommRing R]

/-- A solution of the linear recurrence (4.2) of a polynomial `Q` with `Q(0) = 1` is a matrix
power sequence: there are `d ∈ ℕ`, a `d × d` matrix `C` (the companion matrix) and vectors
`u, w` with `f(n) = uᵀ Cⁿ w` for all `n` (p. 542, the route to Proposition 4.2.5). -/
@[enumerative_combinatorics "lem_4_2_p542_recurrence_matrix_power"]
theorem SatisfiesRecurrence.exists_eq_dotProduct_pow_mulVec {Q : R[X]} (hQ0 : Q.coeff 0 = 1)
    {f : ℕ → R} (hf : SatisfiesRecurrence Q f) :
    ∃ (d : ℕ) (C : Matrix (Fin d) (Fin d) R) (u w : Fin d → R),
      ∀ n : ℕ, f n = u ⬝ᵥ (C ^ n).mulVec w := by
  set d := Q.natDegree with hd
  -- the companion matrix, acting on the state vectors `(f(n), …, f(n + d))`
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) R := fun i j =>
    if (i : ℕ) < d then (if (j : ℕ) = i + 1 then 1 else 0) else -Q.coeff (d + 1 - j)
  let s : ℕ → Fin (d + 1) → R := fun n j => f (n + j)
  have hstep : ∀ n, A.mulVec (s n) = s (n + 1) := by
    intro n
    funext i
    simp only [Matrix.mulVec, dotProduct, A, s]
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by omega⟩]
      · simp only [if_true, one_mul]
        congr 1
        omega
      · intro j _ hj
        rw [if_neg (fun h => hj (Fin.ext h)), zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · have hi' : (i : ℕ) = d := by omega
      have hr := hf (n + 1)
      rw [← hd, Finset.sum_range_succ', hQ0, one_mul, Nat.sub_zero] at hr
      rw [Fin.sum_univ_eq_sum_range (fun j => -Q.coeff (d + 1 - j) * f (n + j)) (d + 1),
        Finset.sum_range_succ', Nat.sub_zero, coeff_eq_zero_of_natDegree_lt (by omega), neg_zero,
        zero_mul, add_zero, hi']
      have hrefl : ∑ k ∈ range d, Q.coeff (k + 1) * f (n + 1 + d - (k + 1)) =
          ∑ j ∈ range d, Q.coeff (d + 1 - (j + 1)) * f (n + (j + 1)) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        congr 2 <;> omega
      simp only [neg_mul, Finset.sum_neg_distrib]
      linear_combination hrefl - hr
  have hpow : ∀ n, (A ^ n).mulVec (s 0) = s n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hstep]
  refine ⟨d + 1, A, Pi.single 0 1, s 0, fun n => ?_⟩
  rw [hpow]
  simp [s]

/-- For a square matrix `M` over a finite index type and vectors `u, w`, let `χ` be the
characteristic polynomial of `M` and `t` its trailing degree (the order of vanishing of `χ` at
`0`). Then the shifted sequence `n ↦ uᵀ M^{n + t} w` satisfies the linear recurrence (4.2) of the
reversal `x^{deg χ} χ(1/x)` of `χ` (Cayley–Hamilton; p. 542, the route to
Proposition 4.2.5). -/
@[enumerative_combinatorics "lem_4_2_p542_matrix_power_recurrence"]
theorem satisfiesRecurrence_reverse_charpoly_dotProduct_pow_mulVec {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R) (u w : ι → R) :
    SatisfiesRecurrence M.charpoly.reverse
      (fun n => u ⬝ᵥ (M ^ (n + M.charpoly.natTrailingDegree)).mulVec w) := by
  set χ := M.charpoly
  set t := χ.natTrailingDegree
  set D := χ.natDegree
  have htD : t ≤ D := natTrailingDegree_le_natDegree χ
  set g : ℕ → R := fun m => u ⬝ᵥ (M ^ m).mulVec w
  intro n
  -- Cayley–Hamilton: `∑_k χ_k M^{n+k} = Mⁿ χ(M) = 0`
  have hCH : ∑ k ∈ range (D + 1), χ.coeff k * g (n + k) = 0 := by
    have e := congrArg (fun A => u ⬝ᵥ (M ^ n * A).mulVec w) (Matrix.aeval_self_charpoly M)
    simpa only [aeval_eq_sum_range, Finset.mul_sum, Matrix.mul_smul, ← pow_add,
      Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
      mul_zero, Matrix.zero_mulVec, dotProduct_zero] using e
  change ∑ i ∈ range (χ.reverse.natDegree + 1),
    χ.reverse.coeff i * g (n + χ.reverse.natDegree - i + t) = 0
  have hD : χ.natDegree = D := rfl
  have ht : χ.natTrailingDegree = t := rfl
  rw [reverse_natDegree, hD, ht, ← hCH,
    ← Finset.sum_range_reflect (fun k => χ.coeff k * g (n + k)) (D + 1)]
  apply Finset.sum_subset_zero_on_sdiff
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hi
    have hlt : D + 1 - 1 - i < χ.natTrailingDegree := by rw [ht]; omega
    rw [coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_mul]
  · intro i hi
    simp only [Finset.mem_range] at hi
    rw [coeff_reverse, revAt_le (by omega), hD]
    congr 2
    omega

/-- The product of two bilinear forms `uᵀ A w` and `u'ᵀ B w'` is the bilinear form of the
Kronecker product `(u ⊗ u')ᵀ (A ⊗ B) (w ⊗ w')`. -/
private theorem dotProduct_mulVec_mul_dotProduct_mulVec {m p : Type*} [Fintype m] [Fintype p]
    (u w : m → R) (A : Matrix m m R) (u' w' : p → R) (B : Matrix p p R) :
    (u ⬝ᵥ A.mulVec w) * (u' ⬝ᵥ B.mulVec w') =
      (fun q : m × p => u q.1 * u' q.2) ⬝ᵥ
        (Matrix.kroneckerMap (· * ·) A B).mulVec (fun q : m × p => w q.1 * w' q.2) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end CommRing

/-- Proposition 4.2.5. If `F` and `G` are rational power series over a field `K`, then so is
their Hadamard product `F ∗ G = ∑ f(n) g(n) xⁿ` (p. 542; the book takes `K = ℂ`). -/
@[enumerative_combinatorics "prop_4_2_5"]
theorem IsRationalSeries.hadamardProd {K : Type*} [Field K] {F G : PowerSeries K}
    (hF : IsRationalSeries F) (hG : IsRationalSeries G) :
    IsRationalSeries (EnumerativeCombinatorics.hadamardProd F G) := by
  have hmk : ∀ H : PowerSeries K, PowerSeries.mk (fun n => PowerSeries.coeff n H) = H :=
    fun H => PowerSeries.ext fun n => by simp
  have hF' : IsRationalSeries (PowerSeries.mk fun n => PowerSeries.coeff n F) := by rwa [hmk]
  have hG' : IsRationalSeries (PowerSeries.mk fun n => PowerSeries.coeff n G) := by rwa [hmk]
  obtain ⟨N, Q, hQ, hrec⟩ := (isRationalSeries_mk_iff_exists_satisfiesRecurrence_add _).1 hF'
  obtain ⟨N', Q', hQ', hrec'⟩ := (isRationalSeries_mk_iff_exists_satisfiesRecurrence_add _).1 hG'
  obtain ⟨d, A, u, w, hA⟩ := hrec.exists_eq_dotProduct_pow_mulVec hQ
  obtain ⟨e, B, u', w', hB⟩ := hrec'.exists_eq_dotProduct_pow_mulVec hQ'
  set M : Matrix (Fin d × Fin e) (Fin d × Fin e) K := Matrix.kroneckerMap (· * ·) A B
  set U : Fin d × Fin e → K := fun q => u q.1 * u' q.2
  set W : Fin d × Fin e → K := fun q => (A ^ N').mulVec w q.1 * (B ^ N).mulVec w' q.2
  have hkey : ∀ n, PowerSeries.coeff (n + (N + N')) F * PowerSeries.coeff (n + (N + N')) G =
      U ⬝ᵥ (M ^ n).mulVec W := by
    intro n
    have h1 := hA (n + N')
    have h2 := hB (n + N)
    rw [show n + N' + N = n + (N + N') by omega] at h1
    rw [show n + N + N' = n + (N + N') by omega] at h2
    have hkron : ∀ k : ℕ, Matrix.kroneckerMap (· * ·) A B ^ k =
        Matrix.kroneckerMap (· * ·) (A ^ k) (B ^ k) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ]
    rw [h1, h2, pow_add, pow_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_mul_dotProduct_mulVec, hkron]
  unfold EnumerativeCombinatorics.hadamardProd
  rw [isRationalSeries_mk_iff_exists_satisfiesRecurrence_add]
  refine ⟨N + N' + M.charpoly.natTrailingDegree, M.charpoly.reverse,
    by rw [coeff_zero_reverse, (Matrix.charpoly_monic M).leadingCoeff], ?_⟩
  have hfun : (fun n => PowerSeries.coeff (n + (N + N' + M.charpoly.natTrailingDegree)) F *
      PowerSeries.coeff (n + (N + N' + M.charpoly.natTrailingDegree)) G) =
      fun n => U ⬝ᵥ (M ^ (n + M.charpoly.natTrailingDegree)).mulVec W := by
    funext n
    rw [← hkey, ← add_assoc, add_right_comm n]
  rw [hfun]
  exact satisfiesRecurrence_reverse_charpoly_dotProduct_pow_mulVec M U W

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset PowerSeries

variable {K : Type*} [Field K]

/-- The zero series is rational. -/
theorem isRationalSeries_zero : IsRationalSeries (0 : PowerSeries K) :=
  ⟨0, 1, by simp, by simp⟩

/-- The series `1` is rational. -/
theorem isRationalSeries_one : IsRationalSeries (1 : PowerSeries K) :=
  ⟨1, 1, by simp, by simp⟩

/-- Rational series are closed under addition. -/
theorem IsRationalSeries.add {F G : PowerSeries K} (hF : IsRationalSeries F)
    (hG : IsRationalSeries G) : IsRationalSeries (F + G) := by
  simpa using hF.smul_add_smul hG 1 1

/-- Rational series are closed under subtraction. -/
theorem IsRationalSeries.sub {F G : PowerSeries K} (hF : IsRationalSeries F)
    (hG : IsRationalSeries G) : IsRationalSeries (F - G) := by
  simpa [sub_eq_add_neg] using hF.smul_add_smul hG 1 (-1)

/-- Rational series are closed under negation. -/
theorem IsRationalSeries.neg {F : PowerSeries K} (hF : IsRationalSeries F) :
    IsRationalSeries (-F) := by
  simpa using isRationalSeries_zero.sub hF

/-- A finite sum of rational series is rational. -/
theorem isRationalSeries_sum {ι : Type*} (s : Finset ι) {F : ι → PowerSeries K}
    (hF : ∀ i ∈ s, IsRationalSeries (F i)) : IsRationalSeries (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRationalSeries_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hF a (mem_insert_self a s)).add (ih fun i hi => hF i (mem_insert_of_mem hi))

/-- A finite product of rational series is rational. -/
theorem isRationalSeries_prod {ι : Type*} (s : Finset ι) {F : ι → PowerSeries K}
    (hF : ∀ i ∈ s, IsRationalSeries (F i)) : IsRationalSeries (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRationalSeries_one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (hF a (mem_insert_self a s)).mul (ih fun i hi => hF i (mem_insert_of_mem hi))

/-- The determinant of a matrix of rational series is rational. -/
theorem isRationalSeries_det {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n (PowerSeries K)} (hM : ∀ i j, IsRationalSeries (M i j)) :
    IsRationalSeries M.det := by
  rw [Matrix.det_apply']
  refine isRationalSeries_sum _ fun σ _ => ?_
  have hprod : IsRationalSeries (∏ i, M (σ i) i) :=
    isRationalSeries_prod _ fun i _ => hM (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using hprod
  · simpa [h] using hprod.neg

/-- The `(1⋯1, 0⋯0)`-entry of the adjugate of a matrix of rational series is rational. -/
theorem isRationalSeries_adjugate_apply {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n (PowerSeries K)} (hM : ∀ i j, IsRationalSeries (M i j)) (i j : n) :
    IsRationalSeries (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine isRationalSeries_det fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact isRationalSeries_one
    · exact isRationalSeries_zero
  · exact hM a b

end EnumerativeCombinatorics
