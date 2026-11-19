/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Basic

/-!
# Inverses and rational series in `K⟨⟨X⟩⟩` (p. 196)

Section 6.5 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 196.

* The geometric series: if `U` has zero constant term, the partial sums of `∑_{n ≥ 0} Uⁿ`
  converge coefficientwise to a series `geomLimit U`, which is a two-sided inverse of `1 - U`.
* Closure properties of the rational series `K_rat⟨⟨X⟩⟩`: every polynomial is a sum of words, a
  subalgebra containing the letters contains every polynomial, and the rational series contain
  the polynomials and are closed under existing inverses (Definition 6.5.2(b)).
* Inverses: a series `S` with constant term `α ≠ 0` has the inverse `α⁻¹ ∑_{n ≥ 0} (1 - S/α)ⁿ`,
  so over a field `S` is invertible exactly when `⟨S, 1⟩ ≠ 0`; the rational series of Definition
  6.5.2(b) are closed under inverses, and they form the smallest inverse-closed subalgebra
  containing the letters.
-/

@[expose] public section

namespace EnumerativeCombinatorics

namespace NCPowerSeries

open Finset

variable {X : Type*}

section Semiring

variable {K : Type*} [Semiring K]

/-- The coefficient of a finite sum is the sum of the coefficients. -/
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → NCPowerSeries X K) (w : FreeMonoid X) :
    coeff w (∑ i ∈ s, f i) = ∑ i ∈ s, coeff w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, coeff_add, ih]

/-- If `U` has zero constant term, then `⟨Uⁿ, w⟩ = 0` for every word `w` of length `< n`. -/
theorem coeff_pow_eq_zero_of_length_lt {U : NCPowerSeries X K} (hU : constantCoeff U = 0)
    {n : ℕ} {w : FreeMonoid X} (hw : w.length < n) : coeff w (U ^ n) = 0 := by
  induction n generalizing w with
  | zero => exact absurd hw (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ, coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    rw [mem_splits] at hp
    by_cases h2 : p.2 = 1
    · rw [h2]
      exact mul_eq_zero_of_right _ hU
    · have hlen : p.2.length ≠ 0 := fun h => h2 (FreeMonoid.length_eq_zero.mp h)
      have : p.1.length + p.2.length = w.length := by rw [← FreeMonoid.length_mul, hp]
      exact mul_eq_zero_of_left (ih (by omega)) _

/-- If `A` and `B` agree on all words of length `≤ |w|`, then `C * A` and `C * B` have the same
coefficient at `w`. -/
theorem coeff_mul_congr_right {A B : NCPowerSeries X K} (C : NCPowerSeries X K)
    {w : FreeMonoid X} (h : ∀ v : FreeMonoid X, v.length ≤ w.length → coeff v A = coeff v B) :
    coeff w (C * A) = coeff w (C * B) := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_splits] at hp
  have : p.1.length + p.2.length = w.length := by rw [← FreeMonoid.length_mul, hp]
  rw [h p.2 (by omega)]

/-- If `A` and `B` agree on all words of length `≤ |w|`, then `A * C` and `B * C` have the same
coefficient at `w`. -/
theorem coeff_mul_congr_left {A B : NCPowerSeries X K} (C : NCPowerSeries X K)
    {w : FreeMonoid X} (h : ∀ v : FreeMonoid X, v.length ≤ w.length → coeff v A = coeff v B) :
    coeff w (A * C) = coeff w (B * C) := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_splits] at hp
  have : p.1.length + p.2.length = w.length := by rw [← FreeMonoid.length_mul, hp]
  rw [h p.1 (by omega)]

/-- If `U` has zero constant term, the partial sums `∑_{n < N} Uⁿ` are eventually constant at
each word `w`: for `N > |w|` they agree with the sum up to `|w|`. -/
theorem coeff_geom_sum_eq {U : NCPowerSeries X K} (hU : constantCoeff U = 0)
    {w : FreeMonoid X} {N : ℕ} (hN : w.length < N) :
    coeff w (∑ n ∈ range N, U ^ n) = coeff w (∑ n ∈ range (w.length + 1), U ^ n) := by
  rw [← sum_range_add_sum_Ico _ hN, coeff_add, coeff_sum (Ico _ _)]
  have : ∑ n ∈ Ico (w.length + 1) N, coeff w (U ^ n) = 0 := by
    refine sum_eq_zero fun n hn => coeff_pow_eq_zero_of_length_lt hU ?_
    rw [mem_Ico] at hn
    omega
  rw [this, add_zero]

/-- The series whose coefficient at a word `w` is that of the partial sum `∑_{n ≤ |w|} Uⁿ`; when
`constantCoeff U = 0` it is the coefficientwise limit of the partial sums `∑_{n < N} Uⁿ`. -/
noncomputable def geomLimit (U : NCPowerSeries X K) : NCPowerSeries X K :=
  fun w => coeff w (∑ n ∈ range (w.length + 1), U ^ n)

/-- The coefficient of `geomLimit U` at a word `w` is that of the partial sum `∑_{n ≤ |w|} Uⁿ`. -/
theorem coeff_geomLimit (U : NCPowerSeries X K) (w : FreeMonoid X) :
    coeff w (geomLimit U) = coeff w (∑ n ∈ range (w.length + 1), U ^ n) := rfl

/-- If `U` has zero constant term, then `⟨geomLimit U, w⟩ = ⟨∑_{n < N} Uⁿ, w⟩` for every
`N > |w|`. -/
theorem coeff_geomLimit_eq {U : NCPowerSeries X K} (hU : constantCoeff U = 0)
    {w : FreeMonoid X} {N : ℕ} (hN : w.length < N) :
    coeff w (geomLimit U) = coeff w (∑ n ∈ range N, U ^ n) :=
  (coeff_geom_sum_eq hU hN).symm

end Semiring

section CommRing

variable {K : Type*} [CommRing K]

/-- If `U` has zero constant term, then `geomLimit U` is a right inverse of `1 - U`. -/
theorem one_sub_mul_geomLimit {U : NCPowerSeries X K} (hU : constantCoeff U = 0) :
    (1 - U) * geomLimit U = 1 := by
  ext w
  have hN : w.length < w.length + 1 := Nat.lt_succ_self _
  rw [coeff_mul_congr_right (B := ∑ n ∈ range (w.length + 1), U ^ n) _
      fun v hv => coeff_geomLimit_eq hU (by omega),
    mul_neg_geom_sum]
  change coeff w 1 - coeff w (U ^ (w.length + 1)) = coeff w 1
  rw [coeff_pow_eq_zero_of_length_lt hU hN, sub_zero]

/-- If `U` has zero constant term, then `geomLimit U` is a left inverse of `1 - U`. -/
theorem geomLimit_mul_one_sub {U : NCPowerSeries X K} (hU : constantCoeff U = 0) :
    geomLimit U * (1 - U) = 1 := by
  ext w
  have hN : w.length < w.length + 1 := Nat.lt_succ_self _
  rw [coeff_mul_congr_left (B := ∑ n ∈ range (w.length + 1), U ^ n) _
      fun v hv => coeff_geomLimit_eq hU (by omega),
    geom_sum_mul_neg]
  change coeff w 1 - coeff w (U ^ (w.length + 1)) = coeff w 1
  rw [coeff_pow_eq_zero_of_length_lt hU hN, sub_zero]

end CommRing

end NCPowerSeries

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

namespace NCPowerSeries

open Finset

variable {X : Type*} {K : Type*} [CommRing K]

open Classical in
/-- The coefficient of `w` in the word `u` is `1` if `w = u` and `0` otherwise. -/
theorem coeff_ofWord (u w : FreeMonoid X) :
    coeff w (ofWord u : NCPowerSeries X K) = if w = u then 1 else 0 :=
  rfl

/-- A series with finite support is the finite sum `∑_{w ∈ supp S} ⟨S, w⟩ w`. -/
theorem sum_coeff_smul_ofWord {S : NCPowerSeries X K} (hS : (Function.support S).Finite) :
    ∑ w ∈ hS.toFinset, coeff w S • (ofWord w : NCPowerSeries X K) = S := by
  classical
  ext v
  rw [coeff_sum]
  simp only [coeff_smul, coeff_ofWord, mul_ite, mul_one, mul_zero, sum_ite_eq,
    Set.Finite.mem_toFinset]
  split_ifs with h
  · rfl
  · exact (Function.notMem_support.mp h).symm

/-- A subalgebra containing every letter contains every word. -/
theorem ofWord_mem_of_ofLetter_mem (A : Subalgebra K (NCPowerSeries X K))
    (h : ∀ x, ofLetter x ∈ A) (w : FreeMonoid X) : (ofWord w : NCPowerSeries X K) ∈ A := by
  induction w using FreeMonoid.inductionOn' with
  | one => rw [ofWord_one]; exact one_mem A
  | of_mul x w ih =>
    rw [ofWord_mul]
    exact mul_mem (h x) ih

/-- A subalgebra containing every letter contains every polynomial. -/
theorem polynomials_le_of_ofLetter_mem (A : Subalgebra K (NCPowerSeries X K))
    (h : ∀ x, ofLetter x ∈ A) : polynomials ≤ A := by
  intro S hS
  rw [← sum_coeff_smul_ofWord hS]
  exact sum_mem fun w _ => Subalgebra.smul_mem A (ofWord_mem_of_ofLetter_mem A h w) _

/-- Every letter is a polynomial. -/
theorem ofLetter_mem_polynomials (x : X) :
    (ofLetter x : NCPowerSeries X K) ∈ (polynomials : Subalgebra K (NCPowerSeries X K)) := by
  classical
  refine (Set.finite_singleton (FreeMonoid.of x)).subset ?_
  intro w hw
  by_contra hne
  exact hw (by
    change coeff w (ofWord (FreeMonoid.of x) : NCPowerSeries X K) = 0
    rw [coeff_ofWord, if_neg (Set.mem_singleton_iff.not.mp hne)])

/-- Every polynomial is a rational series. -/
theorem polynomials_le_ratSubalgebra :
    (polynomials : Subalgebra K (NCPowerSeries X K)) ≤ ratSubalgebra :=
  le_sInf fun _ hA => hA.1

/-- `K_rat⟨⟨X⟩⟩` is closed under existing inverses. -/
theorem IsRational.unit_inv {S : NCPowerSeries X K} (hS : IsRational S) (h : IsUnit S) :
    IsRational ((h.unit⁻¹ : (NCPowerSeries X K)ˣ) : NCPowerSeries X K) :=
  Algebra.mem_sInf.mpr fun A hA => hA.2 S (Algebra.mem_sInf.mp hS A hA) h

end NCPowerSeries

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

namespace NCPowerSeries

open Finset

variable {X : Type*}

section Field

variable {K : Type*} [Field K]

/-- If `⟨S, 1⟩ = α ≠ 0`, the partial sums of `α⁻¹ ∑_{n ≥ 0} (1 - S/α)ⁿ` converge to a series `T`
with `ST = TS = 1` (p. 196). -/
@[enumerative_combinatorics "lem_6_5_p196_inverse"]
theorem exists_converges_geom_mul_eq_one (S : NCPowerSeries X K) (hS : constantCoeff S ≠ 0) :
    ∃ T : NCPowerSeries X K,
      Converges (fun N => (constantCoeff S)⁻¹ •
        ∑ n ∈ range N, (1 - (constantCoeff S)⁻¹ • S) ^ n) T ∧ S * T = 1 ∧ T * S = 1 := by
  set α := constantCoeff S
  set U := 1 - α⁻¹ • S with hUdef
  have hU : constantCoeff U = 0 := by
    change coeff 1 (1 - α⁻¹ • S) = 0
    change coeff 1 (1 : NCPowerSeries X K) - α⁻¹ * coeff 1 S = 0
    rw [coeff_one, if_pos rfl]
    change 1 - α⁻¹ * α = 0
    rw [inv_mul_cancel₀ hS, sub_self]
  have hSU : S = α • (1 - U) := by
    rw [hUdef, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hS, one_smul]
  refine ⟨α⁻¹ • geomLimit U, fun w => ?_, ?_, ?_⟩
  · refine (Set.finite_lt_nat (w.length + 1)).subset fun N hN => ?_
    simp only [Set.mem_ofPred_eq] at hN ⊢
    by_contra hlt
    apply hN
    rw [coeff_smul, coeff_smul, coeff_geomLimit_eq hU (by omega : w.length < N)]
  · rw [hSU, smul_mul_smul_comm, mul_inv_cancel₀ hS, one_smul, one_sub_mul_geomLimit hU]
  · rw [hSU, smul_mul_smul_comm, inv_mul_cancel₀ hS, one_smul, geomLimit_mul_one_sub hU]

/-- Over a field, a series `S` is invertible in `K⟨⟨X⟩⟩` if and only if its constant term
`⟨S, 1⟩` is nonzero (p. 196). -/
@[enumerative_combinatorics "lem_6_5_p196_isUnit_iff"]
theorem isUnit_iff_constantCoeff_ne_zero (S : NCPowerSeries X K) :
    IsUnit S ↔ constantCoeff S ≠ 0 := by
  constructor
  · intro h
    exact (h.map constantCoeff).ne_zero
  · intro h
    obtain ⟨T, -, h1, h2⟩ := exists_converges_geom_mul_eq_one S h
    exact ⟨⟨S, T, h1, h2⟩, rfl⟩

end Field

section CommRing

variable {K : Type*} [CommRing K]

/-- The inverse of a rational series is rational: if `S ∈ K_rat⟨⟨X⟩⟩` and `S⁻¹` exists then
`S⁻¹ ∈ K_rat⟨⟨X⟩⟩` (Definition 6.5.2(b)). Here `S⁻¹` is `Ring.inverse S`, which is `0` when `S` is
not invertible. -/
@[enumerative_combinatorics "lem_6_5_p196_rat_inverse_mem"]
theorem IsRational.inverse {S : NCPowerSeries X K} (hS : IsRational S) :
    IsRational (Ring.inverse S) := by
  by_cases h : IsUnit S
  · rw [← h.unit_spec, Ring.inverse_unit]
    exact hS.unit_inv h
  · rw [Ring.inverse_non_unit S h]
    exact zero_mem _

/-- `K_rat⟨⟨X⟩⟩` is also the smallest subalgebra containing the letters `x ∈ X` and closed under
existing inverses (Definition 6.5.2(b), "or equivalently, containing `X`"). -/
@[enumerative_combinatorics "lem_6_5_p196_rat_letters"]
theorem ratSubalgebra_eq_sInf_letters :
    (ratSubalgebra : Subalgebra K (NCPowerSeries X K)) =
      sInf {A | (∀ x, ofLetter x ∈ A) ∧ ∀ S ∈ A, ∀ h : IsUnit S,
        ((h.unit⁻¹ : (NCPowerSeries X K)ˣ) : NCPowerSeries X K) ∈ A} :=
  le_antisymm (le_sInf fun A hA => sInf_le ⟨polynomials_le_of_ofLetter_mem A hA.1, hA.2⟩)
    (le_sInf fun _ hA => sInf_le ⟨fun x => hA.1 (ofLetter_mem_polynomials x), hA.2⟩)

end CommRing

end NCPowerSeries

end EnumerativeCombinatorics
