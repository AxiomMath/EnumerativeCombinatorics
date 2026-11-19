/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.FreeMonoidGF
public import EnumerativeCombinatorics.RationalSeries.Hadamard
public import EnumerativeCombinatorics.Digraph.TransferMatrix

/-!
# Sums over compositions

## Compositions as walks in the graph of the transfer matrix `A_k`

Let `k = m + 2 ≥ 2`. The sum `f(n)` of (4.47) is the coefficient of `xⁿ` in
`∑_{L ≤ n} (A_k^L)_{1⋯1, 0⋯0}`, where `A_k` is the transfer matrix of Proposition 4.7.20.

The proof runs by a transfer-matrix induction on the number `q` of parts read so far. Fix the parts
`n₁, n₂, …` of a composition and write `a p i` for the weight `f_{i+1}(n_{p+1})` of choosing, in a
factor `φ_j`, the term at position `p` (counting from `0`). A vertex `v ∈ {0,1}^{m+1}` records, for
the `m + 1` factors whose windows are still open after `q` parts, whether a term has already been
chosen from them. The `v`-entry of the row `1⋯1` of the product of the `q` step matrices
(`compositionStepMatrix`, the entries of `A_k` at the parts) is then the product
(`compositionStateWeight`) of the closed factors `φ_j` with, for every open factor, the partial
sum of its terms already read (if its digit is `1`) or `1` (if its digit is `0`). The induction
step factors over the digits of `v` (`Fintype.prod_sum`), one digit at a time. At `v = 0⋯0` and
`q = L` the state weight is the term `∏_j φ_j` of (4.47).

The coefficient of `xⁿ` in an entry of `A^L` is a sum over the `L`-tuples summing to `n` of the
entries of the products of the coefficient matrices; the tuples with a zero part contribute `0`,
and the others are the compositions of `n` with `L` parts.

### Main results

* `coeff_compositionGF_eq_sum_coeff_pow`: for `k ≥ 2`,
  `[xⁿ] F(x) = ∑_{L ≤ n} [xⁿ] (A_k^L)_{1⋯1, 0⋯0}`.

### References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Section 4.7.5

## Sums over compositions (Section 4.7.5)

The results of Section 4.7.5 of Stanley, *Enumerative Combinatorics* Vol. 1, on the sum (4.47)
over compositions and its generating function `F(x)`, computed with the transfer matrix `A_k`.

### Main results

* `hadamardFinsetProd_empty_mul_one_sub_X`: the empty Hadamard product is `J = x / (1 - x)`.
* `hadamardFinsetProd_insert`: the Hadamard products of the entries of `A_k` are iterated
  Hadamard products of two series.
* `constantCoeff_compositionTransferMatrix`: the entries of `A_k` have constant term `0`.
* `coeff_compositionGF_eq_sum_coeff_pow`: `f(n)` is a sum over walks in the graph of `A_k`.
* `compositionGF_mul_det_eq_adjugate`: Proposition 4.7.20, `F(x) = det B_k / det (I - A_k)`.
* `isRationalSeries_compositionGF`: if every `F_i(x)` is rational, so is `F(x)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries

section CompositionWalks

variable {R : Type*} [CommRing R] {m : ℕ}

/-! ### Coefficients of matrix powers -/

/-- Splitting a sum over the `(L + 1)`-tuples summing to `n` by the first entry. -/
theorem sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (L n : ℕ)
    (F : (Fin (L + 1) → ℕ) → M) :
    ∑ t ∈ Nat.antidiagonalTuple (L + 1) n, F t =
      ∑ x ∈ antidiagonal n, ∑ s ∈ Nat.antidiagonalTuple L x.2, F (Fin.cons x.1 s) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun t _ => ⟨(t 0, n - t 0), Fin.tail t⟩)
    (fun p _ => Fin.cons p.1.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at ht
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, Nat.mem_antidiagonalTuple]
    exact ⟨by omega, by simp only [Fin.tail]; omega⟩
  · rintro ⟨⟨x₁, x₂⟩, s⟩ hp
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, Nat.mem_antidiagonalTuple] at hp
    rw [Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
    simpa [hp.2] using hp.1
  · intro t _
    simp
  · rintro ⟨⟨x₁, x₂⟩, s⟩ hp
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at hp
    simp only [Fin.cons_zero, Fin.tail_cons, Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true,
      true_and]
    omega
  · intro t _
    simp

/-- The coefficient of `xⁿ` in an entry of `A^L`, for a square matrix `A` of power series, is the
sum over the `L`-tuples `t` summing to `n` of the entry of the product of the coefficient matrices
`[x^{t_p}] A`. -/
theorem coeff_matrix_pow_apply {S : Type*} [Semiring S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (PowerSeries S)) (L n : ℕ) (u v : ι) :
    coeff n ((A ^ L) u v) = ∑ t ∈ Nat.antidiagonalTuple L n,
      (List.ofFn fun p => A.map (coeff (t p))).prod u v := by
  induction L generalizing n u with
  | zero =>
    rcases n with _ | n
    · by_cases h : u = v <;> simp [h]
    · by_cases h : u = v <;> simp [h, coeff_one]
  | succ L ih =>
    rw [pow_succ', Matrix.mul_apply, map_sum, sum_antidiagonalTuple_succ]
    simp only [coeff_mul, ih, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ,
      Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]

/-! ### The step matrices and the state weights -/

/-- The digit `ε'_t` of a vertex `v'` seen from the digit `t` of the previous vertex: the digit
`t - 1` of `v'`, and `1` for `t = 0` (the convention `ε'_0 = 1`). -/
def compositionPrevBit (v' : Fin (m + 1) → Bool) (t : Fin (m + 1)) : Bool :=
  if h : t.val = 0 then true else v' ⟨t.val - 1, by omega⟩

/-- The contribution of one factor to a step: a factor with bit `ε` before and `b` after the step
contributes `0` if its bit drops, `x` if it is chosen at this step and `1` otherwise. -/
def compositionStepFactor (x : R) (ε b : Bool) : R :=
  if ε then (if b then 1 else 0) else (if b then x else 1)

/-- The step matrix for a part with weights `h i` (the weight of choosing a term with index `i`
at this part): the entries of `A_{m+2}` at a positive exponent, written digit by digit. -/
def compositionStepMatrix (m : ℕ) (h : ℕ → R) :
    Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) R :=
  Matrix.of fun v v' => (if v' (Fin.last m) then h 0 else 1) *
    ∏ t : Fin (m + 1),
      compositionStepFactor (h (m + 1 - (t : ℕ))) (v t) (compositionPrevBit v' t)

/-- The weight of the open factor with digit `t` after `q` parts, with bit `ε`: a virtual factor
(before the first part) must have bit `1` and weighs `1`; a real one weighs the partial sum of its
terms read so far if `ε = 1`, and `1` if `ε = 0`. -/
def compositionDigitWeight (a : ℕ → ℕ → R) (q : ℕ) (t : Fin (m + 1)) (ε : Bool) : R :=
  if q + t < m + 1 then (if ε then 1 else 0)
  else if ε then ∑ i ∈ range (m + 1 - t), a (q + t - (m + 1) + i) i else 1

/-- The weight of the vertex `v` after `q` parts: the product of the closed factors
`∑_{i ≤ m+1} a (j + i) i` with the weights of the open factors. -/
def compositionStateWeight (a : ℕ → ℕ → R) (q : ℕ) (v : Fin (m + 1) → Bool) : R :=
  (∏ j ∈ range (q - (m + 1)), ∑ i ∈ range (m + 2), a (j + i) i) *
    ∏ t, compositionDigitWeight a q t (v t)

/-- The closed factors after `q + 1` parts are those after `q` parts and, once `q ≥ m + 1`, the
factor `q - (m + 1)`. -/
theorem prod_range_succ_sub_eq_mul_ite (Φ : ℕ → R) (q : ℕ) :
    ∏ j ∈ range (q + 1 - (m + 1)), Φ j =
      (∏ j ∈ range (q - (m + 1)), Φ j) * (if q < m + 1 then 1 else Φ (q - (m + 1))) := by
  split_ifs with h
  · rw [show q + 1 - (m + 1) = q - (m + 1) by omega, mul_one]
  · rw [show q + 1 - (m + 1) = q - (m + 1) + 1 by omega, prod_range_succ]

/-- The oldest open factor (digit `0`) is closed by the step. -/
theorem sum_compositionDigitWeight_zero (a : ℕ → ℕ → R) (q : ℕ) :
    ∑ ε : Bool, compositionDigitWeight a q (0 : Fin (m + 1)) ε *
        compositionStepFactor (a q (m + 1 - ((0 : Fin (m + 1)) : ℕ))) ε true =
      if q < m + 1 then 1 else ∑ i ∈ range (m + 2), a (q - (m + 1) + i) i := by
  simp only [Fintype.sum_bool, compositionDigitWeight, compositionStepFactor, Fin.val_zero,
    add_zero, Nat.sub_zero]
  by_cases h : q < m + 1
  · simp [h]
  · simp only [h, ↓reduceIte, Bool.false_eq_true, mul_one, one_mul]
    rw [sum_range_succ (n := m + 1), show q - (m + 1) + (m + 1) = q by omega]

/-- An open factor with digit `s + 1` becomes the open factor with digit `s` after the step. -/
theorem sum_compositionDigitWeight_succ (a : ℕ → ℕ → R) (q : ℕ) (s : Fin m) (b : Bool) :
    ∑ ε : Bool, compositionDigitWeight a q s.succ ε *
        compositionStepFactor (a q (m + 1 - (s.succ : ℕ))) ε b =
      compositionDigitWeight a (q + 1) s.castSucc b := by
  have hs := s.isLt
  simp only [Fintype.sum_bool, compositionDigitWeight, compositionStepFactor, Fin.val_succ,
    Fin.val_castSucc]
  by_cases h : q + (s + 1) < m + 1
  · have h' : q + 1 + (s : ℕ) < m + 1 := by omega
    cases b <;> simp only [h, h', ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero,
      zero_mul]
  · have h' : ¬ q + 1 + (s : ℕ) < m + 1 := by omega
    cases b
    · simp only [h, h', ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, zero_add]
    · simp only [h, h', ↓reduceIte, Bool.false_eq_true, mul_one, one_mul]
      rw [show m + 1 - (s : ℕ) = m + 1 - (s + 1) + 1 by omega, sum_range_succ,
        show q + 1 + (s : ℕ) - (m + 1) = q + (s + 1) - (m + 1) by omega,
        show q + (s + 1) - (m + 1) + (m + 1 - (s + 1)) = q by omega]

/-- The new open factor (digit `m`) after the step weighs `a q 0` if it is chosen at once. -/
@[simp]
theorem compositionDigitWeight_last (a : ℕ → ℕ → R) (q : ℕ) (b : Bool) :
    compositionDigitWeight a (q + 1) (Fin.last m) b = if b then a q 0 else 1 := by
  simp only [compositionDigitWeight, Fin.val_last, show ¬ q + 1 + m < m + 1 by omega, if_false,
    show m + 1 - m = 1 by omega, show q + 1 + m - (m + 1) = q by omega, sum_range_one, add_zero]

/-- `compositionPrevBit v'` at the digit `0` is `1`. -/
@[simp]
theorem compositionPrevBit_zero (v' : Fin (m + 1) → Bool) : compositionPrevBit v' 0 = true := by
  simp [compositionPrevBit]

/-- `compositionPrevBit v'` at the digit `s + 1` is the digit `s` of `v'`. -/
@[simp]
theorem compositionPrevBit_succ (v' : Fin (m + 1) → Bool) (s : Fin m) :
    compositionPrevBit v' s.succ = v' s.castSucc := by
  simp only [compositionPrevBit, Fin.val_succ, Nat.add_one_ne_zero, dif_neg, not_false_eq_true]
  rfl

/-- The transfer-matrix recursion of the state weights. -/
theorem compositionStateWeight_succ (a : ℕ → ℕ → R) (q : ℕ) (v' : Fin (m + 1) → Bool) :
    compositionStateWeight a (q + 1) v' =
      ∑ v, compositionStateWeight a q v * compositionStepMatrix m (a q) v v' := by
  have key : ∑ v : Fin (m + 1) → Bool,
      compositionStateWeight a q v * compositionStepMatrix m (a q) v v' =
      (∏ j ∈ range (q - (m + 1)), ∑ i ∈ range (m + 2), a (j + i) i) *
        (if v' (Fin.last m) then a q 0 else 1) *
        ∏ t, ∑ ε : Bool, compositionDigitWeight a q t ε *
          compositionStepFactor (a q (m + 1 - t)) ε (compositionPrevBit v' t) := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [compositionStateWeight, compositionStepMatrix, Matrix.of_apply,
      Finset.prod_mul_distrib]
    ring
  rw [key, Fin.prod_univ_succ]
  simp only [compositionPrevBit_succ, sum_compositionDigitWeight_succ]
  rw [compositionPrevBit_zero, sum_compositionDigitWeight_zero, compositionStateWeight,
    Fin.prod_univ_castSucc, prod_range_succ_sub_eq_mul_ite, compositionDigitWeight_last]
  ring

/-- The row `1⋯1` of the product of the step matrices of the first `q` parts is the state
weight after `q` parts. -/
theorem prod_compositionStepMatrix_apply (a : ℕ → ℕ → R) (q : ℕ) (v : Fin (m + 1) → Bool) :
    (List.ofFn fun p : Fin q => compositionStepMatrix m (a p)).prod (fun _ => true) v =
      compositionStateWeight a q v := by
  induction q generalizing v with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply, compositionStateWeight,
      Nat.zero_sub, range_zero, prod_empty, one_mul, compositionDigitWeight, zero_add, Fin.is_lt,
      if_true]
    rw [Finset.prod_boole]
    by_cases h : ∀ i, v i = true
    · rw [if_pos (funext fun i => (h i).symm), if_pos fun i _ => h i]
    · rw [if_neg fun h' => h fun i => (congrFun h' i).symm, if_neg fun h' => h fun i => h' i
        (mem_univ i)]
  | succ q ih =>
    rw [List.ofFn_succ', List.prod_concat, Matrix.mul_apply, compositionStateWeight_succ]
    simp only [Fin.val_castSucc, Fin.val_last, ih]

/-- At the vertex `0⋯0` after `L` parts every factor is closed: the state weight is the product of
the `L - (m + 1)` factors, and `0` if `L < m + 1`. -/
theorem compositionStateWeight_false (a : ℕ → ℕ → R) (L : ℕ) :
    compositionStateWeight a L (fun _ : Fin (m + 1) => false) =
      if m + 1 ≤ L then ∏ j ∈ range (L - (m + 1)), ∑ i ∈ range (m + 2), a (j + i) i else 0 := by
  simp only [compositionStateWeight, compositionDigitWeight, Bool.false_eq_true, if_false]
  split_ifs with h
  · rw [Finset.prod_eq_one fun t _ => if_neg (by omega), mul_one]
  · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ 0) (if_pos (by simp; omega)))

/-! ### The entries of `A_k` at a positive exponent -/

/-- A step factor is the indicator that the bit does not drop times the weight of a choice. -/
theorem compositionStepFactor_eq (x : R) (ε b : Bool) :
    compositionStepFactor x ε b =
      (if ε = true ∧ b = false then 0 else 1) * (if ε = false ∧ b = true then x else 1) := by
  cases ε <;> cases b <;> simp [compositionStepFactor]

/-- The entries of `A_k` have constant coefficient `0`. -/
theorem coeff_zero_transferEntry {k : ℕ} (f : Fin k → ℕ → R) (v v' : Fin (k - 1) → Bool) :
    coeff 0 (transferEntry k f v v') = 0 := by
  dsimp only [transferEntry]
  split_ifs <;> simp [hadamardFinsetProd]

/-- The weights `f_{i+1}(y)` of the terms with index `i` at a part `y`, extended by `0` for
`i ≥ k`. -/
def compositionPartWeight {k : ℕ} (f : Fin k → ℕ → R) (y i : ℕ) : R :=
  if hi : i < k then f ⟨i, hi⟩ y else 0

/-- The coefficient of `x^y`, `y ≥ 1`, in an entry of `A_{m+2}` is the entry of the step matrix
of the weights `f_{i+1}(y)`. -/
theorem coeff_transferEntry (f : Fin (m + 2) → ℕ → R) {y : ℕ} (hy : y ≠ 0)
    (v v' : Fin (m + 1) → Bool) :
    coeff y (transferEntry (m + 2) f v v') =
      compositionStepMatrix m (compositionPartWeight f y) v v' := by
  dsimp only [transferEntry]
  rw [apply_ite (coeff y), map_zero, compositionStepMatrix, Matrix.of_apply]
  simp_rw [compositionStepFactor_eq, Finset.prod_mul_distrib]
  split
  next hbad =>
    obtain ⟨i, hi, h1, h2⟩ := hbad
    rw [Finset.mem_Icc] at hi
    rw [dif_pos (by omega)] at h1 h2
    have hz : (∏ t : Fin (m + 1),
        if v t = true ∧ compositionPrevBit v' t = false then (0 : R) else 1) = 0 :=
      Finset.prod_eq_zero (mem_univ ⟨i, by omega⟩) (if_pos ⟨by simpa using h1, by
        rw [compositionPrevBit, dif_neg (by simp; omega)]; exact h2⟩)
    rw [hz, zero_mul, mul_zero]
  next hbad =>
    have hgood : ∀ t : Fin (m + 1), ¬ (v t = true ∧ compositionPrevBit v' t = false) := by
      rintro t ⟨h1, h2⟩
      have ht : (t : ℕ) ≠ 0 := fun h => by simp [compositionPrevBit, h] at h2
      refine hbad ⟨t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_, ?_⟩
      · rw [dif_pos (by omega)]; simpa using h1
      · rw [dif_pos (by omega)]; rwa [compositionPrevBit, dif_neg ht] at h2
    rw [Finset.prod_eq_one fun t _ => if_neg (hgood t), one_mul]
    simp only [hadamardFinsetProd, posSeries, coeff_mk, hy, if_false]
    rw [Finset.prod_filter, Fin.prod_univ_succ, ← Equiv.prod_comp Fin.revPerm]
    simp only [Fin.revPerm_apply]
    congr 1
    · refine if_congr ?_ ?_ rfl
      · rw [dif_neg (by simp only [Fin.val_zero]; omega),
          dif_pos (by simp only [Fin.val_zero]; omega)]
        simp only [true_and, Fin.val_zero]
        rfl
      · simp [compositionPartWeight]
    · refine Finset.prod_congr rfl fun s _ => ?_
      have hs := s.isLt
      have e : m + 2 - ↑s.rev.succ = (s : ℕ) + 1 := by
        simp only [Fin.val_succ, Fin.val_rev]; omega
      refine if_congr ?_ ?_ rfl
      · simp only [e, Nat.add_sub_cancel]
        rw [dif_pos (by omega)]
        simp only [Fin.eta]
        unfold compositionPrevBit
        by_cases hs0 : (s : ℕ) = 0
        · rw [dif_neg (by omega), dif_pos hs0]
        · rw [dif_pos (by omega), dif_neg hs0]
      · simp only [compositionPartWeight, dif_pos (show m + 1 - (s : ℕ) < m + 2 by omega)]
        congr 1
        ext
        simp only [Fin.val_succ, Fin.val_rev]
        omega

/-! ### Summing over compositions -/

/-- The term of (4.47), for `k = m + 2`, of a composition with `L` parts `T 0, T 1, …`: the product
of the `L - (m + 1)` factors `∑ᵢ f i (T (j + i))`, and `0` if `L < m + 1`. -/
def compositionTerm (f : Fin (m + 2) → ℕ → R) (L : ℕ) (T : ℕ → ℕ) : R :=
  if m + 1 ≤ L then ∏ j ∈ range (L - (m + 1)), ∑ i : Fin (m + 2), f i (T (j + i)) else 0

/-- The `(1⋯1, 0⋯0)`-entry of the product of the coefficient matrices of `A_{m+2}` along a tuple
`t` is the term of (4.47) of `t` if all parts are positive, and `0` otherwise. -/
theorem prod_map_coeff_compositionTransferMatrix_apply (f : Fin (m + 2) → ℕ → R) {L : ℕ}
    (t : Fin L → ℕ) :
    (List.ofFn fun p => (compositionTransferMatrix (m + 2) f).map (coeff (t p))).prod
        (fun _ => true) (fun _ => false) =
      if ∀ p, t p ≠ 0 then compositionTerm f L (fun p => (List.ofFn t).getD p 0) else 0 := by
  split_ifs with ht
  · set a : ℕ → ℕ → R := fun p i => compositionPartWeight f ((List.ofFn t).getD p 0) i with ha
    have hl : (List.ofFn fun p => (compositionTransferMatrix (m + 2) f).map (coeff (t p))) =
        List.ofFn fun p : Fin L => compositionStepMatrix m (a p) := by
      congr 1
      funext p
      ext v v'
      have hap : a p = compositionPartWeight f (t p) := by
        funext i
        simp [ha]
      rw [hap]
      exact coeff_transferEntry f (ht p) v v'
    rw [hl]
    refine (prod_compositionStepMatrix_apply a L (fun _ => false)).trans ?_
    rw [compositionStateWeight_false, compositionTerm]
    refine if_congr Iff.rfl (Finset.prod_congr rfl fun j _ => ?_) rfl
    rw [← Fin.sum_univ_eq_sum_range (fun i => a (j + i) i)]
    simp [ha, compositionPartWeight]
  · simp only [ne_eq, not_forall, not_not] at ht
    obtain ⟨p, hp⟩ := ht
    rw [List.prod_eq_zero]
    · rfl
    · refine List.mem_ofFn.2 ⟨p, ?_⟩
      ext v v'
      simp only [hp, Matrix.map_apply, compositionTransferMatrix, Matrix.of_apply,
        coeff_zero_transferEntry, Matrix.zero_apply]

/-- Rebuilding a list of length `L` from its entries. -/
theorem ofFn_getD_of_length_eq {α : Type*} {L : ℕ} (l : List α) {d : α} (h : l.length = L) :
    List.ofFn (fun p : Fin L => l.getD p d) = l := by
  refine List.ext_getElem (by simp [h]) fun i h₁ h₂ => ?_
  simp [List.getElem?_eq_getElem h₂]

/-- The compositions of `n` with `L` parts are the `L`-tuples of positive integers summing to
`n`. -/
theorem sum_composition_length_eq_sum_antidiagonalTuple (F : List ℕ → R) (n L : ℕ) :
    ∑ c : Composition n with c.length = L, F c.blocks =
      ∑ t ∈ Nat.antidiagonalTuple L n with ∀ p, t p ≠ 0, F (List.ofFn t) := by
  symm
  refine Finset.sum_bij' (fun t ht => ⟨List.ofFn t, fun {i} hi => ?_, ?_⟩)
    (fun c _ => fun p : Fin L => c.blocks.getD p 0) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hi
    exact Nat.pos_of_ne_zero ((mem_filter.1 ht).2 p)
  · rw [List.sum_ofFn]
    exact Nat.mem_antidiagonalTuple.1 (mem_filter.1 ht).1
  · intro t _
    simp [Composition.length]
  · intro c hc
    have hc' : c.blocks.length = L := (mem_filter.1 hc).2
    refine mem_filter.2 ⟨Nat.mem_antidiagonalTuple.2 ?_, fun p => ?_⟩
    · rw [← List.sum_ofFn, ofFn_getD_of_length_eq _ hc', c.blocks_sum]
    · have hp : (p : ℕ) < c.blocks.length := hc' ▸ p.isLt
      change c.blocks.getD p 0 ≠ 0
      rw [List.getD_eq_getElem _ _ hp]
      exact (c.blocks_pos (List.getElem_mem _)).ne'
  · intro t _
    funext p
    simp
  · intro c hc
    exact Composition.ext (ofFn_getD_of_length_eq _ (mem_filter.1 hc).2)
  · intro t _
    rfl

/-- The sum (4.47), for `k = m + 2`, grouped by the number `L ≤ n` of parts, as a sum over the
`L`-tuples of positive integers summing to `n`. -/
theorem compositionSum_eq_sum_antidiagonalTuple (f : Fin (m + 2) → ℕ → R) (n : ℕ) :
    compositionSum f n = ∑ L ∈ range (n + 1), ∑ t ∈ Nat.antidiagonalTuple L n with ∀ p, t p ≠ 0,
      compositionTerm f L (fun p => (List.ofFn t).getD p 0) := by
  rw [compositionSum, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (g := Composition.length)
    (t := range (n + 1)) fun c _ => mem_range.2 (Nat.lt_succ_of_le c.length_le)]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [← sum_composition_length_eq_sum_antidiagonalTuple
    (fun l => compositionTerm f L (fun p => l.getD p 0))]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [(mem_filter.1 hc).2]
  rfl

end CompositionWalks

/-- For `k ≥ 2`, the sum `f(n)` of (4.47) is the sum over `L ≤ n` of the coefficient of `xⁿ` in
the `(1⋯1, 0⋯0)`-entry of `A_k^L`, i.e. a sum over walks from `1⋯1` to `0⋯0` in the graph of
`A_k` (proof of Proposition 4.7.20, p. 593). -/
@[enumerative_combinatorics "lem_4_7_p593_path_sum"]
theorem coeff_compositionGF_eq_sum_coeff_pow {R : Type*} [CommRing R] {k : ℕ}
    (f : Fin k → ℕ → R) (hk : 2 ≤ k) (n : ℕ) :
    coeff n (compositionGF f) = ∑ L ∈ range (n + 1),
      coeff n ((compositionTransferMatrix k f ^ L) (fun _ => true) (fun _ => false)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have key : ∑ L ∈ range (n + 1),
      coeff n ((compositionTransferMatrix (m + 2) f ^ L) (fun _ => true) (fun _ => false)) =
        compositionSum f n := by
    rw [compositionSum_eq_sum_antidiagonalTuple]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [coeff_matrix_pow_apply, Finset.sum_filter]
    exact Finset.sum_congr rfl fun t _ => prod_map_coeff_compositionTransferMatrix_apply f t
  rw [key, compositionGF, posSeries, coeff_mk]
  split_ifs with hn
  · subst hn
    rw [compositionSum_eq_sum_antidiagonalTuple]
    simp [compositionTerm]
  · rfl

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset PowerSeries

section Compositions

variable {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → ℕ → R)

/-- The empty Hadamard product of Proposition 4.7.20 is `J = x / (1 - x)`, written with the
denominator cleared: `J (1 - x) = x` (p. 594). -/
@[enumerative_combinatorics "lem_4_7_p594_hadamard_empty"]
theorem hadamardFinsetProd_empty_mul_one_sub_X {ι : Type*} (F : ι → PowerSeries R) :
    hadamardFinsetProd F ∅ * (1 - X) = X := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_X]
  rcases n with _ | n
  · simp [hadamardFinsetProd]
  · rw [coeff_succ_mul_X]
    rcases n with _ | n <;> simp [hadamardFinsetProd]

/-- The Hadamard product `F_{i} ∗ F_{i₁} ∗ ⋯ ∗ F_{i_r}` over `insert i I`, `i ∉ I`, is the
Hadamard product (p. 542) of `F i` with the product over `I` (p. 594). -/
@[enumerative_combinatorics "lem_4_7_p594_entry_hadamard"]
theorem hadamardFinsetProd_insert {ι : Type*} [DecidableEq ι] (F : ι → PowerSeries R) {i : ι}
    {I : Finset ι} (hi : i ∉ I) :
    hadamardFinsetProd F (insert i I) = hadamardProd (F i) (hadamardFinsetProd F I) := by
  ext m
  by_cases hm : m = 0 <;> simp [hadamardFinsetProd, hadamardProd, hm, prod_insert hi]

/-- Every entry of the matrix `A_k` of Proposition 4.7.20 has constant term `0` (p. 594). -/
@[enumerative_combinatorics "lem_4_7_p594_entry_constant_coeff"]
theorem constantCoeff_compositionTransferMatrix (v v' : Fin (k - 1) → Bool) :
    constantCoeff (compositionTransferMatrix k f v v') = 0 := by
  simp only [compositionTransferMatrix, transferEntry, Matrix.of_apply]
  split_ifs
  · exact map_zero _
  · simp [hadamardFinsetProd]

/-- Proposition 4.7.20 (p. 594): for `k ≥ 2`, `F(x) = det B_k / det (I - A_k)`, where `det B_k`
is (up to the appropriate sign) the `(1⋯1, 0⋯0)`-entry of the adjugate of `I - A_k`; written with
the denominator cleared. -/
@[enumerative_combinatorics "prop_4_7_20a"]
theorem compositionGF_mul_det_eq_adjugate (hk : 2 ≤ k) :
    compositionGF f * (1 - compositionTransferMatrix k f).det =
      (1 - compositionTransferMatrix k f).adjugate (fun _ => true) (fun _ => false) := by
  obtain ⟨hunit, hcoeff⟩ := isUnit_one_sub_and_coeff_inv_one_sub (compositionTransferMatrix k f)
    (constantCoeff_compositionTransferMatrix f)
  have hdet : IsUnit (1 - compositionTransferMatrix k f).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hF : compositionGF f = (1 - compositionTransferMatrix k f)⁻¹ (fun _ => true)
      (fun _ => false) := by
    ext n
    rw [coeff_compositionGF_eq_sum_coeff_pow f hk, hcoeff]
  rw [hF, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, mul_comm, ← mul_assoc,
    Ring.mul_inverse_cancel _ hdet, one_mul]

section Rational

variable {K : Type*} [Field K]

/-- The Hadamard product `F_{i₁} ∗ ⋯ ∗ F_{i_r}` (with empty product `J = x / (1 - x)`) of
rational series is rational. -/
theorem isRationalSeries_hadamardFinsetProd {ι : Type*} {F : ι → PowerSeries K}
    (hF : ∀ i, IsRationalSeries (F i)) (I : Finset ι) :
    IsRationalSeries (hadamardFinsetProd F I) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨Polynomial.X, 1 - Polynomial.X, by simp, ?_⟩
    simpa using hadamardFinsetProd_empty_mul_one_sub_X F
  | insert a s ha ih =>
    rw [hadamardFinsetProd_insert F ha]
    exact (hF a).hadamardProd ih

/-- If every `F_i` is rational, every entry of the transfer matrix `A_k` is rational. -/
theorem isRationalSeries_compositionTransferMatrix_apply (f : Fin k → ℕ → K)
    (hf : ∀ i, IsRationalSeries (posSeries (f i))) (v v' : Fin (k - 1) → Bool) :
    IsRationalSeries (compositionTransferMatrix k f v v') := by
  simp only [compositionTransferMatrix, Matrix.of_apply, transferEntry]
  split_ifs
  · exact isRationalSeries_zero
  · exact isRationalSeries_hadamardFinsetProd hf _

/-- Proposition 4.7.20(b) for `k ≥ 2`, from the determinant formula of Proposition 4.7.20(a). -/
theorem isRationalSeries_compositionGF_of_two_le (hk : 2 ≤ k) (f : Fin k → ℕ → K)
    (hf : ∀ i, IsRationalSeries (posSeries (f i))) : IsRationalSeries (compositionGF f) := by
  set N := 1 - compositionTransferMatrix k f with hN
  have hNij : ∀ v v', IsRationalSeries (N v v') := fun v v' => by
    rw [hN, Matrix.sub_apply, Matrix.one_apply]
    split_ifs
    · exact isRationalSeries_one.sub (isRationalSeries_compositionTransferMatrix_apply f hf v v')
    · exact isRationalSeries_zero.sub (isRationalSeries_compositionTransferMatrix_apply f hf v v')
  have hdet0 : N.det ≠ 0 := by
    intro h
    have hc : constantCoeff N.det = 1 := by
      rw [RingHom.map_det]
      have : constantCoeff.mapMatrix N = 1 := by
        ext v v'
        simp [hN, Matrix.one_apply, apply_ite, constantCoeff_compositionTransferMatrix]
      simp [this]
    simp [h] at hc
  exact (isRationalSeries_adjugate_apply hNij _ _).of_eq_mul (isRationalSeries_det hNij) hdet0
    (by rw [mul_comm]; exact (compositionGF_mul_det_eq_adjugate f hk).symm)

/-- For `k = 0`, every factor of (4.47) is an empty sum, so `F(x) = 0`. -/
theorem compositionGF_eq_zero_of_fin_zero {R : Type*} [CommRing R] (f : Fin 0 → ℕ → R) :
    compositionGF f = 0 := by
  ext n
  simp only [compositionGF, posSeries, coeff_mk, map_zero]
  split_ifs with hn
  · rfl
  · refine sum_eq_zero fun c _ => ?_
    have hc := c.length_pos_of_pos (Nat.pos_of_ne_zero hn)
    exact prod_eq_zero (mem_range.2 (by omega)) (by simp)

/-- A product over the indices of a list of a function of its entries is the product of the
mapped list. -/
theorem prod_range_length_getD {M : Type*} [CommMonoid M] (g : ℕ → M) (l : List ℕ) :
    ∏ j ∈ range l.length, g (l.getD j 0) = (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.map_cons, List.prod_cons]
    exact mul_comm _ _

/-- Splitting off the first part: for `n ≥ 1`, the compositions of `n` are in bijection with the
pairs `(m + 1, c')`, `m < n`, of a first part `m + 1` and a composition `c'` of `n - (m + 1)`. -/
theorem sum_composition_eq_sum_range_sum {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0 < n)
    (φ : List ℕ → M) :
    ∑ c : Composition n, φ c.blocks =
      ∑ m ∈ range n, ∑ c : Composition (n - (m + 1)), φ ((m + 1) :: c.blocks) := by
  symm
  refine (Finset.sum_sigma (range n) (fun m => (univ : Finset (Composition (n - (m + 1)))))
    (fun x => φ ((x.1 + 1) :: x.2.blocks))).symm.trans ?_
  refine Finset.sum_bij
    (fun x hx => (⟨(x.1 + 1) :: x.2.blocks, fun {i} hi => ?_, ?_⟩ : Composition n))
    (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · rcases List.mem_cons.1 hi with rfl | hi
    · omega
    · exact x.2.blocks_pos hi
  · have := mem_range.1 (Finset.mem_sigma.1 hx).1
    simp only [List.sum_cons, x.2.blocks_sum]
    omega
  · rintro ⟨m, c⟩ _ ⟨m', c'⟩ _ h
    simp only [Composition.mk.injEq, List.cons.injEq, add_left_inj] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl : c = c' := Composition.ext h
    rfl
  · intro c _
    rcases hb : c.blocks with _ | ⟨a, l⟩
    · have := c.length_pos_of_pos hn
      simp [Composition.length, hb] at this
    · have ha : 0 < a := c.blocks_pos (by simp [hb])
      have hsum : a + l.sum = n := by simpa [hb] using c.blocks_sum
      obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
      refine ⟨⟨m, ⟨l, fun {i} hi => c.blocks_pos (by simp [hb, hi]), by omega⟩⟩,
        Finset.mem_sigma.2 ⟨mem_range.2 (show m < n by omega), mem_univ _⟩, ?_⟩
      exact Composition.ext (by simp [hb])

/-- For `k = 1`, the sum (4.47) is the sum over all compositions of the product of `f₁` over the
parts. -/
theorem compositionSum_fin_one {R : Type*} [CommRing R] (f : Fin 1 → ℕ → R) (n : ℕ) :
    compositionSum f n = ∑ c : Composition n, (c.blocks.map (f 0)).prod := by
  simp only [compositionSum, Nat.sub_self, zero_le, Fin.sum_univ_one, Fin.val_zero, add_zero,
    Nat.sub_zero, prod_range_length_getD]
  simp

/-- For `k = 1`, the sum (4.47) at `0` is `1`, the empty composition. -/
theorem compositionSum_fin_one_zero {R : Type*} [CommRing R] (f : Fin 1 → ℕ → R) :
    compositionSum f 0 = 1 := by
  rw [compositionSum_fin_one]
  have hc : ∀ c : Composition 0, c.blocks = [] := fun c =>
    List.length_eq_zero_iff.1 (Nat.le_zero.1 c.length_le)
  simp [hc, composition_card]

/-- For `k = 1` and `n ≥ 1`, splitting off the first part gives
`f(n) = ∑_{m=1}^{n} f₁(m) f(n - m)` (with `f(0) = 1`). -/
theorem compositionSum_fin_one_of_pos {R : Type*} [CommRing R] (f : Fin 1 → ℕ → R) {n : ℕ}
    (hn : 0 < n) :
    compositionSum f n = ∑ m ∈ range n, f 0 (m + 1) * compositionSum f (n - (m + 1)) := by
  rw [compositionSum_fin_one]
  refine (sum_composition_eq_sum_range_sum hn (fun l => (l.map (f 0)).prod)).trans ?_
  simp only [compositionSum_fin_one, List.map_cons, List.prod_cons, mul_sum]

/-- For `k = 1`, `1 + F = 1 + F₁ (1 + F)`, i.e. `(1 - F₁) (1 + F) = 1`. -/
theorem one_sub_posSeries_mul_mk_compositionSum {R : Type*} [CommRing R] (f : Fin 1 → ℕ → R) :
    (1 - posSeries (f 0)) * PowerSeries.mk (compositionSum f) = 1 := by
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [compositionSum_fin_one_zero, posSeries]
  · rw [map_add, coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ', compositionSum_fin_one_of_pos f hn]
    simp [posSeries, hn.ne']

/-- Proposition 4.7.20(b) for `k = 1`: `F = 1 / (1 - F₁) - 1` is rational. -/
theorem isRationalSeries_compositionGF_fin_one (f : Fin 1 → ℕ → K)
    (hf : IsRationalSeries (posSeries (f 0))) : IsRationalSeries (compositionGF f) := by
  have h1 : (1 - posSeries (f 0)) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [posSeries] at this
  have hG : IsRationalSeries (PowerSeries.mk (compositionSum f)) :=
    isRationalSeries_one.of_eq_mul (isRationalSeries_one.sub hf) h1
      (one_sub_posSeries_mul_mk_compositionSum f).symm
  have hF : compositionGF f = PowerSeries.mk (compositionSum f) - 1 := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [compositionGF, posSeries, compositionSum_fin_one_zero]
    · simp [compositionGF, posSeries, hn.ne', coeff_one]
  rw [hF]
  exact hG.sub isRationalSeries_one

end Rational

/-- Proposition 4.7.20 (p. 594): if each `F_i(x) = ∑_{n ≥ 1} f_i(n) xⁿ` is rational, then so is
`F(x) = ∑_{n ≥ 1} f(n) xⁿ`. -/
@[enumerative_combinatorics "prop_4_7_20b"]
theorem isRationalSeries_compositionGF {K : Type*} [Field K] (f : Fin k → ℕ → K) :
    (∀ i, IsRationalSeries (posSeries (f i))) → IsRationalSeries (compositionGF f) := by
  intro hf
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · rw [compositionGF_eq_zero_of_fin_zero]
      exact isRationalSeries_zero
    · exact isRationalSeries_compositionGF_fin_one f (hf 0)
  · exact isRationalSeries_compositionGF_of_two_le hk f hf

end Compositions

end EnumerativeCombinatorics
