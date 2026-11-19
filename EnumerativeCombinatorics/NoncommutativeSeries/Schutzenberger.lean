/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Recognizable
public import EnumerativeCombinatorics.NoncommutativeSeries.InfiniteAlphabet

/-!
# The fundamental theorem of rational formal series (Lemma 6.5.6, Theorem 6.5.7)

Section 6.5 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 201-202: a
linear system `∑ⱼ Bⱼ(δᵢⱼ + cᵢⱼ) = dᵢ` with rational `cᵢⱼ` of zero constant term and rational `dᵢ`
has rational solutions, and its solution is unique (Lemma 6.5.6); the series
`Aᵢⱼ = ∑_{w ∈ X*} μ(w)ᵢⱼ w` of a matrix representation satisfy the system (6.48); and over a
finite alphabet a series is rational if and only if it is recognizable (Theorem 6.5.7). For an
infinite alphabet the theorem fails: `∑_{x ∈ X} x` is recognizable and not rational.
-/

@[expose] public section

namespace EnumerativeCombinatorics

namespace NCPowerSeries

open Matrix

variable {X : Type*}

section Field

variable {K : Type*} [Field K]

open Finset

/-- The coefficient of `w` in `-S` is the negative of the coefficient of `w` in `S`. -/
theorem coeff_neg (S : NCPowerSeries X K) (w : FreeMonoid X) : coeff w (-S) = -coeff w S :=
  rfl

/-- For the Kronecker delta `δᵢⱼ`, `∑ⱼ Bⱼ(δᵢⱼ + cⱼ) = Bᵢ + ∑ⱼ Bⱼcⱼ`. -/
theorem sum_mul_delta_add {n : ℕ} (B c : Fin n → NCPowerSeries X K) (i : Fin n) :
    ∑ j, B j * ((if i = j then 1 else 0) + c j) = B i + ∑ j, B j * c j := by
  simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
    if_true]

/-- Lemma 6.5.6, rationality: if `B₁, …, Bₙ` satisfy `∑ⱼ Bⱼ(δᵢⱼ + cᵢⱼ) = dᵢ` for `1 ≤ i ≤ n`,
where every `cᵢⱼ` is rational with zero constant term and every `dᵢ` is rational, then every `Bⱼ`
is rational. -/
@[enumerative_combinatorics "lem_6_5_6a"]
theorem isRational_of_linear_system {n : ℕ} (B d : Fin n → NCPowerSeries X K)
    (c : Fin n → Fin n → NCPowerSeries X K) (hc : ∀ i j, IsRational (c i j))
    (hc0 : ∀ i j, constantCoeff (c i j) = 0) (hd : ∀ i, IsRational (d i))
    (hB : ∀ i, ∑ j, B j * ((if i = j then 1 else 0) + c i j) = d i) (j : Fin n) :
    IsRational (B j) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    have hB2 : ∀ i, B i + ∑ j, B j * c i j = d i := fun i => by
      rw [← sum_mul_delta_add]
      exact hB i
    let l := Fin.last n
    let a := 1 + c l l
    have ha0 : constantCoeff a = 1 := by simp [a, hc0]
    have hunit : IsUnit a :=
      (isUnit_iff_constantCoeff_ne_zero a).mpr (by rw [ha0]; exact one_ne_zero)
    let e := Ring.inverse a
    have hae : a * e = 1 := Ring.mul_inverse_cancel a hunit
    have he : IsRational e := IsRational.inverse (add_mem (one_mem _) (hc l l))
    let s := ∑ k : Fin n, B k.castSucc * c l k.castSucc
    have hl : s + B l * a = d l := by
      have h := hB2 l
      rw [Fin.sum_univ_castSucc] at h
      rw [← h, mul_add, mul_one]
      abel
    have hBl : B l = (d l - s) * e := by
      rw [← hl, add_sub_cancel_left, mul_assoc, hae, mul_one]
    have hse : s * e = d l * e - B l := by
      rw [hBl, sub_mul]
      abel
    have hrat : ∀ k : Fin n, IsRational (B k.castSucc) := by
      refine ih (fun k => B k.castSucc) (fun i => d i.castSucc - d l * e * c i.castSucc l)
        (fun i k => c i.castSucc k.castSucc - c l k.castSucc * e * c i.castSucc l)
        (fun i k => sub_mem (hc _ _) (mul_mem (mul_mem (hc _ _) he) (hc _ _)))
        (fun i k => by simp [hc0]) (fun i => sub_mem (hd _) (mul_mem (mul_mem (hd _) he) (hc _ _)))
        ?_
      intro i
      have h := hB2 i.castSucc
      rw [Fin.sum_univ_castSucc] at h
      rw [sum_mul_delta_add]
      simp only [mul_sub, sum_sub_distrib]
      have h4 : ∑ k : Fin n, B k.castSucc * (c l k.castSucc * e * c i.castSucc l) =
          s * e * c i.castSucc l := by
        simp only [s, sum_mul, mul_assoc]
      rw [h4, hse, ← h, sub_mul]
      abel
    refine Fin.lastCases ?_ hrat j
    rw [hBl]
    exact mul_mem (sub_mem (hd l) (sum_mem fun k _ => mul_mem (hrat k) (hc _ _))) he

/-- Lemma 6.5.6, uniqueness: a system `∑ⱼ Bⱼ(δᵢⱼ + cᵢⱼ) = dᵢ` with every `cᵢⱼ` of zero constant
term has at most one solution (no rationality is needed for this). -/
@[enumerative_combinatorics "lem_6_5_6b"]
theorem linear_system_unique {n : ℕ} (B B' d : Fin n → NCPowerSeries X K)
    (c : Fin n → Fin n → NCPowerSeries X K) (hc0 : ∀ i j, constantCoeff (c i j) = 0)
    (hB : ∀ i, ∑ j, B j * ((if i = j then 1 else 0) + c i j) = d i)
    (hB' : ∀ i, ∑ j, B' j * ((if i = j then 1 else 0) + c i j) = d i) : B' = B := by
  set D : Fin n → NCPowerSeries X K := fun j => B' j - B j with hD
  have hsys : ∀ i, D i = -∑ j, D j * c i j := by
    intro i
    have h1 := hB i
    have h2 := hB' i
    rw [sum_mul_delta_add] at h1 h2
    rw [eq_neg_iff_add_eq_zero, hD]
    simp only [sub_mul, sum_sub_distrib]
    rw [← sub_eq_zero.mpr (h2.trans h1.symm)]
    abel
  have key : ∀ m, ∀ w : FreeMonoid X, w.length = m → ∀ i, coeff w (D i) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro w hw i
      rw [hsys i, coeff_neg, coeff_sum, neg_eq_zero]
      refine sum_eq_zero fun j _ => ?_
      rw [coeff_mul]
      refine sum_eq_zero fun p hp => ?_
      rw [mem_splits] at hp
      by_cases h2 : p.2 = 1
      · rw [h2]
        have : coeff 1 (c i j) = 0 := hc0 i j
        rw [this, mul_zero]
      · have hlen : p.1.length < m := by
          have h3 : p.2.length ≠ 0 := fun h => h2 (FreeMonoid.length_eq_zero.mp h)
          rw [← hw, ← hp, FreeMonoid.length_mul]
          omega
        rw [ih _ hlen p.1 rfl j, zero_mul]
  funext j
  have : D j = 0 := NCPowerSeries.ext fun w => key _ w rfl j
  exact sub_eq_zero.mp this

end Field

/-- The system (6.48): for a monoid homomorphism `μ : X* → K^{n × n}` on a finite alphabet, the
series `Aᵢⱼ = ∑_{w ∈ X*} μ(w)ᵢⱼ w` satisfy `∑ₜ Aᵢₜ (δₜⱼ - ∑_{x ∈ X} μ(x)ₜⱼ x) = δᵢⱼ` for all
`i, j` (the book prints the sum over `X⁺`; the term `δᵢⱼ` is that of the empty word, so the sum
runs over `X*`). -/
@[enumerative_combinatorics "lem_6_5_p202_row_series_system"]
theorem row_series_system {K : Type*} [CommRing K] [Fintype X] {n : ℕ}
    (μ : FreeMonoid X →* Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    ∑ t, (id fun w => μ w i t : NCPowerSeries X K) *
        ((if t = j then 1 else 0) - ∑ x, μ (FreeMonoid.of x) t j • ofLetter x) =
      (if i = j then 1 else 0 : NCPowerSeries X K) := by
  classical
  suffices key : ∀ A : Fin n → NCPowerSeries X K, (∀ t w, coeff w (A t) = μ w i t) →
      ∑ t, A t * ((if t = j then 1 else 0) - ∑ x, μ (FreeMonoid.of x) t j • ofLetter x) =
        (if i = j then 1 else 0 : NCPowerSeries X K) from key _ fun _ _ => rfl
  intro A hA
  refine NCPowerSeries.ext fun w => ?_
  simp only [mul_sub, Finset.mul_sum, mul_smul_comm, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, coeff_sub,
    coeff_sum, coeff_smul]
  rcases eq_one_or_exists_eq_mul_of w with rfl | ⟨w', y, rfl⟩
  · simp only [coeff_one_mul_ofLetter, mul_zero, Finset.sum_const_zero, sub_zero, hA,
      map_one]
    split_ifs with h
    · subst h
      rw [coeff_one, if_pos rfl, Matrix.one_apply_eq]
    · rw [coeff_zero, Matrix.one_apply_ne h]
  · simp only [coeff_mul_of_mul_ofLetter, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, hA]
    rw [map_mul, Matrix.mul_apply]
    have h1 : w' * FreeMonoid.of y ≠ 1 := by
      intro h
      simpa using congrArg FreeMonoid.toList h
    split_ifs <;> simp [coeff_one, coeff_zero, h1, mul_comm]

/-- The entry series `Aᵢⱼ = ∑_{w ∈ X*} μ(w)ᵢⱼ w` of a matrix representation over a finite alphabet
are rational. -/
theorem isRational_entrySeries {K : Type*} [Field K] [Finite X] {n : ℕ}
    (μ : FreeMonoid X →* Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    IsRational (fun w => μ w i j : NCPowerSeries X K) := by
  have := Fintype.ofFinite X
  refine isRational_of_linear_system (fun t w => μ w i t) (fun j' => if i = j' then 1 else 0)
    (fun j' t => -∑ x, μ (FreeMonoid.of x) t j' • ofLetter x) (fun j' t => ?_)
    (fun j' t => ?_) (fun j' => ?_) (fun j' => ?_) j
  · exact Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun x _ =>
      Subalgebra.smul_mem _ (polynomials_le_ratSubalgebra (ofLetter_mem_polynomials x)) _)
  · rw [map_neg, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    change μ (FreeMonoid.of x) t j' * coeff 1 (ofLetter x : NCPowerSeries X K) = 0
    simp [coeff, ofLetter, ofWord]
  · split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  · refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (row_series_system μ i j')
    simp only [id, sub_eq_add_neg, @eq_comm _ j' t]

/-- Theorem 6.5.7 (fundamental theorem of rational formal series): over a finite alphabet `X`, a
series `S ∈ K⟨⟨X⟩⟩` is rational if and only if it is recognizable. (The book's alphabet is an
arbitrary set; for an infinite alphabet the statement is false, see
`not_isRational_sum_letters`.) -/
@[enumerative_combinatorics "thm_6_5_7"]
theorem isRational_iff_isRecognizable {K : Type*} [Field K] [Finite X] (S : NCPowerSeries X K) :
    IsRational S ↔ IsRecognizable S := by
  refine ⟨IsRational.isRecognizable, ?_⟩
  rintro ⟨n, -, μ, l, g, hS⟩
  have := Fintype.ofFinite X
  let A : Fin n → Fin n → NCPowerSeries X K := fun i j w => μ w i j
  have hEq : S = algebraMap K _ (constantCoeff S - l ⬝ᵥ g) +
      ∑ i, ∑ j, (l i * g j) • A i j := by
    ext w
    rw [coeff_add, coeff_sum]
    simp only [coeff_sum, coeff_smul, Algebra.algebraMap_eq_smul_one, coeff_one]
    have hsum : ∑ i, ∑ j, l i * g j * coeff w (A i j) = l ⬝ᵥ (μ w *ᵥ g) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change l i * g j * μ w i j = l i * (μ w i j * g j)
      ring
    rw [hsum]
    by_cases hw : w = 1
    · subst hw
      simp [constantCoeff, map_one, one_mulVec]
      rfl
    · rw [hS w hw, if_neg hw]
      ring
  rw [hEq]
  exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (isRational_entrySeries μ i j) _)

/-- Over an infinite alphabet `X` the series `∑_{x ∈ X} x` (coefficient `1` on the words of
length one, `0` elsewhere) is recognizable but not rational: the finiteness of `X` in Theorem 6.5.7
cannot be dropped. -/
@[enumerative_combinatorics "lem_6_5_p202_infinite_alphabet_counterexample"]
theorem not_isRational_sum_letters {K : Type*} [Field K] [Infinite X] :
    IsRecognizable (fun w => if w.length = 1 then 1 else 0 : NCPowerSeries X K) ∧
      ¬ IsRational (fun w => if w.length = 1 then 1 else 0 : NCPowerSeries X K) :=
  ⟨isRecognizable_sum_letters, not_isRational_sum_letters_of_infinite⟩

end NCPowerSeries

end EnumerativeCombinatorics
