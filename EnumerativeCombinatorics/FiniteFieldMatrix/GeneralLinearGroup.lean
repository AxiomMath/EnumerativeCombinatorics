/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The order of `GL(n, q)` and of its trace-zero part

We compute the order `γ(n, q) = q^{C(n,2)} (q-1)^n (n)!` of `GL(n, q)`, the number of sequences
of nonzero elements of `F_q` with sum zero, and the number of elements of `GL(n, q)` with trace
zero. The product formula `γ(n, q) = ∏ (q^n - q^i)` is Mathlib's `Matrix.card_GL_field`.

## Main definitions

* `EnumerativeCombinatorics.glCount`: the number of invertible `m × m` matrices over `F`.
* `EnumerativeCombinatorics.glTraceCount`: the number of invertible `m × m` matrices
  over `F` with trace `t`.

## Main results

* `EnumerativeCombinatorics.card_GL_eq`: `#GL(n, q) = q^{C(n,2)} (q-1)^n (n)!`.
* `EnumerativeCombinatorics.card_units_sum_eq_zero`: the number of `α ∈ (F_q^*)^n` with
  `∑ α_i = 0` is `((q-1)^n + (q-1)(-1)^n)/q`.
* `EnumerativeCombinatorics.glTraceCount_formula`: the number of invertible matrices
  with trace `t`, for every `t`.
* `EnumerativeCombinatorics.card_GL_trace_eq_zero`: the number of elements of `GL(n, q)` with
  trace zero is `(γ(n, q) + (-1)^n (q-1) q^{C(n,2)})/q`.

## References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 1][stanley2012], Section 1.10.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable (F : Type*) [Field F] [Fintype F]

/-- For `1 ≤ q` and `i ≤ n`, `q^n - q^i = q^i (q - 1) ∑_{j < n - i} q^j` in `ℕ`. -/
theorem pow_sub_pow_eq_mul_geom_sum (q n i : ℕ) (hq : 1 ≤ q) (hi : i ≤ n) :
    q ^ n - q ^ i = q ^ i * (q - 1) * ∑ j ∈ range (n - i), q ^ j := by
  have h1 : q ^ i ≤ q ^ n := Nat.pow_le_pow_right hq hi
  zify [h1, hq]
  have := geom_sum_mul (q : ℤ) (n - i)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  simp only [Nat.add_sub_cancel_left] at this ⊢
  rw [mul_assoc, mul_comm ((q : ℤ) - 1), this]; ring

/-- For `1 ≤ q`, `∏_{i < n} (q^n - q^i) = q^{C(n,2)} (q-1)^n ∏_{i < n} (1 + q + ⋯ + q^i)`. -/
theorem prod_pow_sub_pow_eq (q n : ℕ) (hq : 1 ≤ q) :
    ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) = q ^ n.choose 2 * (q - 1) ^ n *
      ∏ i ∈ range n, ∑ j ∈ range (i + 1), q ^ j := by
  rw [Fin.prod_univ_eq_prod_range (fun i => q ^ n - q ^ i)]
  rw [prod_congr rfl (fun i hi => pow_sub_pow_eq_mul_geom_sum q n i hq (le_of_lt (mem_range.1 hi)))]
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, sum_range_id,
    ← Nat.choose_two_right, prod_const, card_range]
  congr 1
  rw [← prod_range_reflect (fun i => ∑ j ∈ range (i + 1), q ^ j)]
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  congr 2; omega

/-- The order of `GL(n, q)` is `q^{C(n,2)} (q-1)^n (n)!`, where `(n)!` is the `q`-factorial
`qFactorial ℕ n` evaluated at `q`. -/
@[enumerative_combinatorics "prop_1_10_1"]
theorem card_GL_eq (n : ℕ) :
    Nat.card (GL (Fin n) F) =
      Fintype.card F ^ n.choose 2 * (Fintype.card F - 1) ^ n *
        (qFactorial ℕ n).eval (Fintype.card F) := by
  rw [Matrix.card_GL_field, prod_pow_sub_pow_eq _ _ Fintype.card_pos]
  simp [qFactorial, qNat, Polynomial.eval_prod, Polynomial.eval_finsetSum]

/-- Sequences of `n + 1` nonzero elements with sum `0` correspond to sequences of `n` nonzero
elements with nonzero sum (drop the first term). -/
def unitsSumEqZeroEquiv (n : ℕ) :
    {α : Fin (n + 1) → Fˣ // ∑ i, (α i : F) = 0} ≃ {α : Fin n → Fˣ // ∑ i, (α i : F) ≠ 0} where
  toFun α := ⟨Fin.tail α.1, by
    intro h
    have := α.2
    rw [Fin.sum_univ_succ] at this
    simp only [Fin.tail] at h
    rw [h, add_zero] at this
    exact (α.1 0).ne_zero this⟩
  invFun α := ⟨Fin.cons (Units.mk0 (-∑ i, (α.1 i : F)) (neg_ne_zero.2 α.2)) α.1, by
    rw [Fin.sum_univ_succ]; simp⟩
  left_inv α := by
    ext1
    refine Fin.cons_self_tail _ |>.symm.trans ?_ |>.symm
    congr 1
    ext
    have := α.2
    rw [Fin.sum_univ_succ] at this
    simp only [Units.val_mk0, Fin.tail]
    linear_combination this
  right_inv α := by ext1; simp

/-- The number `a_n` of `α ∈ (F_q^*)^n` with `∑ α_i = 0` satisfies
`a_{n+1} = (q-1)^n - a_n`. -/
theorem card_units_sum_eq_zero_succ (n : ℕ) :
    (Nat.card {α : Fin (n + 1) → Fˣ // ∑ i, (α i : F) = 0} : ℤ) =
      ((Fintype.card F : ℤ) - 1) ^ n - Nat.card {α : Fin n → Fˣ // ∑ i, (α i : F) = 0} := by
  classical
  rw [Nat.card_congr (unitsSumEqZeroEquiv F n), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_units, Fintype.card_fin]
  have := Fintype.card_subtype_le (fun α : Fin n → Fˣ => ∑ i, (α i : F) = 0)
  rw [Fintype.card_fun, Fintype.card_units, Fintype.card_fin] at this
  have hq := Fintype.card_pos (α := F)
  push_cast [this, Nat.cast_sub, hq, Nat.one_le_iff_ne_zero]
  rfl

/-- The number `a_n` of `(α_1, …, α_n) ∈ (F_q^*)^n` with `∑ α_i = 0` is
`((q-1)^n + (q-1)(-1)^n)/q` (for `n = 0` this is `a_0 = 1`). -/
@[enumerative_combinatorics "lem_1_10_14"]
theorem card_units_sum_eq_zero (n : ℕ) :
    (Nat.card {α : Fin n → Fˣ // ∑ i, (α i : F) = 0} : ℚ) =
      (((Fintype.card F : ℚ) - 1) ^ n + ((Fintype.card F : ℚ) - 1) * (-1) ^ n) /
        Fintype.card F := by
  have hq : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  induction n with
  | zero =>
    have : Nat.card {α : Fin 0 → Fˣ // ∑ i, (α i : F) = 0} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨finZeroElim, by simp⟩⟩⟩
    rw [this]
    field_simp; ring
  | succ n ih =>
    have := congrArg (Int.cast : ℤ → ℚ) (card_units_sum_eq_zero_succ F n)
    push_cast at this
    rw [this, ih]
    field_simp; ring

/-! ### Counting invertible matrices by trace -/

section GLTrace

section

variable {F} [DecidableEq F]

open Matrix

variable (F) in
/-- The number of invertible `m × m` matrices over `F`. -/
noncomputable def glCount (m : ℕ) : ℕ := #{A : Matrix (Fin m) (Fin m) F | A.det ≠ 0}

/-- The number of invertible `m × m` matrices over `F` with trace `t`. -/
noncomputable def glTraceCount (m : ℕ) (t : F) : ℕ :=
  #{A : Matrix (Fin m) (Fin m) F | A.det ≠ 0 ∧ A.trace = t}

/-- The number of invertible matrices is the sum over `t` of the number with trace `t`. -/
theorem glCount_eq_sum (m : ℕ) : glCount F m = ∑ t : F, glTraceCount m t := by
  rw [glCount, card_eq_sum_card_fiberwise (f := Matrix.trace) (t := univ) (fun _ _ => mem_univ _)]
  simp [glTraceCount, filter_filter]

omit [Fintype F] [DecidableEq F] in
/-- Adding `v` to row `j` of `A` adds `v j` to the trace. -/
theorem trace_updateRow_add {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (j : Fin n) (v : Fin n → F) :
    (A.updateRow j (A j + v)).trace = A.trace + v j := by
  have : ∀ i, (A.updateRow j (A j + v)) i i = A i i + if i = j then v i else 0 := by
    intro i; by_cases h : i = j
    · subst h; simp
    · simp [h]
  simp only [Matrix.trace, Matrix.diag, this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

/-- An index `j ≠ 0` with `r j ≠ 0` if one exists, and `0` otherwise. -/
noncomputable def pivotOffZero {n : ℕ} (r : Fin (n + 1) → F) : Fin (n + 1) :=
  if h : ∃ j, j ≠ 0 ∧ r j ≠ 0 then h.choose else 0

omit [Fintype F] in
/-- If some `j ≠ 0` has `r j ≠ 0`, then `pivotOffZero r` is such an index. -/
theorem pivotOffZero_spec {n : ℕ} {r : Fin (n + 1) → F} (h : ∃ j, j ≠ 0 ∧ r j ≠ 0) :
    pivotOffZero r ≠ 0 ∧ r (pivotOffZero r) ≠ 0 := by
  rw [pivotOffZero, dif_pos h]; exact h.choose_spec

/-- The matrix obtained from `A` by adding `(δ / A 0 p) • A 0` to row `p`, where
`p = pivotOffZero (A 0)`. -/
noncomputable def shearRowZero {n : ℕ} (δ : F) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  A.updateRow (pivotOffZero (A 0)) (A (pivotOffZero (A 0)) + (δ / A 0 (pivotOffZero (A 0))) • A 0)

section shearRowZero

variable {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (δ : F)
  (hA : ∃ j, j ≠ 0 ∧ A 0 j ≠ 0)

include hA

omit [Fintype F] in
/-- `shearRowZero δ A` has the same row `0` as `A`. -/
theorem shearRowZero_zero : shearRowZero δ A 0 = A 0 := by
  rw [shearRowZero, updateRow_ne (pivotOffZero_spec hA).1.symm]

omit [Fintype F] in
/-- Row `0` of `shearRowZero δ A` has a nonzero entry off column `0`. -/
theorem exists_shearRowZero_zero_ne_zero : ∃ j, j ≠ 0 ∧ shearRowZero δ A 0 j ≠ 0 := by
  rwa [shearRowZero_zero δ hA]

omit [Fintype F] in
/-- `shearRowZero δ A` has the same determinant as `A`. -/
theorem det_shearRowZero : (shearRowZero δ A).det = A.det :=
  det_updateRow_add_smul_self A (pivotOffZero_spec hA).1 _

omit [Fintype F] in
/-- `shearRowZero δ A` has trace `tr A + δ`. -/
theorem trace_shearRowZero : (shearRowZero δ A).trace = A.trace + δ := by
  rw [shearRowZero, trace_updateRow_add]
  simp [div_mul_cancel₀ _ (pivotOffZero_spec hA).2]

omit [Fintype F] in
/-- Applying `shearRowZero δ` and then `shearRowZero δ'` adds `((δ + δ') / A 0 p) • A 0` to row
`p = pivotOffZero (A 0)` of `A`. -/
theorem shearRowZero_shearRowZero (δ' : F) :
    shearRowZero δ' (shearRowZero δ A) = A.updateRow (pivotOffZero (A 0))
    (A (pivotOffZero (A 0)) + ((δ + δ') / A 0 (pivotOffZero (A 0))) • A 0) := by
  rw [shearRowZero, shearRowZero_zero δ hA, shearRowZero, updateRow_self, updateRow_idem,
    add_assoc, ← add_smul, add_div]

omit [Fintype F] in
/-- `shearRowZero (-δ)` undoes `shearRowZero δ`. -/
theorem shearRowZero_neg_shearRowZero : shearRowZero (-δ) (shearRowZero δ A) = A := by
  rw [shearRowZero_shearRowZero δ hA, add_neg_cancel, zero_div, zero_smul, add_zero,
    updateRow_eq_self]

end shearRowZero

/-- Among the invertible matrices whose row `0` has a nonzero entry off column `0`, the number with
trace `t` equals the number with trace `0`. -/
theorem card_exists_row_zero_ne_trace_eq_card_trace_zero {n : ℕ} (t : F) :
    #{A : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
        (∃ j, j ≠ 0 ∧ A 0 j ≠ 0) ∧ (A.det ≠ 0 ∧ A.trace = t)} =
      #{A : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
        (∃ j, j ≠ 0 ∧ A 0 j ≠ 0) ∧ (A.det ≠ 0 ∧ A.trace = 0)} := by
  refine card_nbij' (shearRowZero (-t)) (shearRowZero t) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA ⊢
    obtain ⟨h1, h2, h3⟩ := hA
    exact ⟨exists_shearRowZero_zero_ne_zero _ h1, by rwa [det_shearRowZero _ h1],
      by rw [trace_shearRowZero _ h1, h3, add_neg_cancel]⟩
  · intro A hA
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA ⊢
    obtain ⟨h1, h2, h3⟩ := hA
    exact ⟨exists_shearRowZero_zero_ne_zero _ h1, by rwa [det_shearRowZero _ h1],
      by rw [trace_shearRowZero _ h1, h3, zero_add]⟩
  · intro A hA
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA
    have := shearRowZero_neg_shearRowZero (-t) hA.1
    rwa [neg_neg] at this
  · intro A hA
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA
    exact shearRowZero_neg_shearRowZero t hA.1

/-- The matrix `[[a, 0], [c, B]]`. -/
def consLowerBlock {n : ℕ} (a : F) (c : Fin n → F) (B : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (Fin.cons (Fin.cons a 0 : Fin (n + 1) → F)
    fun i => (Fin.cons (c i) (B i) : Fin (n + 1) → F))

section consLowerBlock

variable {n : ℕ} (a : F) (c : Fin n → F) (B : Matrix (Fin n) (Fin n) F)

omit [Fintype F] [DecidableEq F] in
/-- The `(0, 0)` entry of `consLowerBlock a c B` is `a`. -/
@[simp] theorem consLowerBlock_zero_zero : consLowerBlock a c B 0 0 = a := by simp [consLowerBlock]

omit [Fintype F] [DecidableEq F] in
/-- The entries of row `0` of `consLowerBlock a c B` off column `0` vanish. -/
@[simp] theorem consLowerBlock_zero_succ (j : Fin n) : consLowerBlock a c B 0 j.succ = 0 := by
  simp [consLowerBlock]

omit [Fintype F] [DecidableEq F] in
/-- The `(i + 1, 0)` entry of `consLowerBlock a c B` is `c i`. -/
@[simp] theorem consLowerBlock_succ_zero (i : Fin n) : consLowerBlock a c B i.succ 0 = c i := by
  simp [consLowerBlock]

omit [Fintype F] [DecidableEq F] in
/-- The `(i + 1, j + 1)` entry of `consLowerBlock a c B` is `B i j`. -/
@[simp] theorem consLowerBlock_succ_succ (i j : Fin n) :
    consLowerBlock a c B i.succ j.succ = B i j := by
  simp [consLowerBlock]

omit [Fintype F] [DecidableEq F] in
/-- `det [[a, 0], [c, B]] = a · det B`. -/
theorem det_consLowerBlock : (consLowerBlock a c B).det = a * B.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp only [consLowerBlock_zero_succ, mul_zero, zero_mul, sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul, consLowerBlock_zero_zero, Fin.succAbove_zero]
  rw [show (consLowerBlock a c B).submatrix Fin.succ Fin.succ = B by ext i j; simp]

omit [Fintype F] [DecidableEq F] in
/-- `tr [[a, 0], [c, B]] = a + tr B`. -/
theorem trace_consLowerBlock : (consLowerBlock a c B).trace = a + B.trace := by
  simp [Matrix.trace, Fin.sum_univ_succ]

end consLowerBlock

/-- The invertible matrices with trace `t` whose row `0` vanishes off column `0` are in bijection
with the triples `(a, c, B)` with `a ≠ 0`, `B` invertible and `tr B = t - a`. -/
theorem card_row_zero_trace_eq_card_triple {n : ℕ} (t : F) :
    #{A : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
        ¬(∃ j, j ≠ 0 ∧ A 0 j ≠ 0) ∧ (A.det ≠ 0 ∧ A.trace = t)} =
    #{x : F × (Fin n → F) × Matrix (Fin n) (Fin n) F |
        x.1 ≠ 0 ∧ x.2.2.det ≠ 0 ∧ x.2.2.trace = t - x.1} := by
  symm
  refine card_nbij' (fun x => consLowerBlock x.1 x.2.1 x.2.2)
    (fun A => (A 0 0, fun i => A i.succ 0, A.submatrix Fin.succ Fin.succ)) ?_ ?_ ?_ ?_
  · rintro ⟨a, c, B⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨j, hj, hj'⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
      exact hj' (consLowerBlock_zero_succ a c B j)
    · rw [det_consLowerBlock]; exact mul_ne_zero h1 h2
    · rw [trace_consLowerBlock, h3]; ring
  · intro A h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    have hA : consLowerBlock (A 0 0) (fun i => A i.succ 0) (A.submatrix Fin.succ Fin.succ) = A := by
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp only [consLowerBlock_zero_succ]
        by_contra h
        exact h1 ⟨j.succ, Fin.succ_ne_zero j, Ne.symm h⟩
      · simp
      · simp
    rw [← hA, det_consLowerBlock] at h2
    rw [← hA, trace_consLowerBlock] at h3
    exact ⟨left_ne_zero_of_mul h2, right_ne_zero_of_mul h2, by rw [← h3]; ring⟩
  · rintro ⟨a, c, B⟩ _
    simp only [consLowerBlock_zero_zero, consLowerBlock_succ_zero, Prod.mk.injEq, true_and]
    ext i j; simp
  · intro A h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp only [consLowerBlock_zero_succ]
      by_contra h'
      exact h.1 ⟨j.succ, Fin.succ_ne_zero j, Ne.symm h'⟩
    · simp
    · simp

/-- The number of triples `(a, c, B)` with `a ≠ 0`, `B` invertible and `tr B = t - a` is
`∑_{a ≠ 0} q^n · #{B invertible : tr B = t - a}`. -/
theorem card_triple_eq_sum_glTraceCount {n : ℕ} (t : F) :
    #{x : F × (Fin n → F) × Matrix (Fin n) (Fin n) F |
        x.1 ≠ 0 ∧ x.2.2.det ≠ 0 ∧ x.2.2.trace = t - x.1} =
      ∑ a : F, if a ≠ 0 then Fintype.card F ^ n * glTraceCount n (t - a) else 0 := by
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  split_ifs with ha
  · simp [ha, glTraceCount]
  · simp [ha]

/-- `∑_{a ≠ 0} f a = ∑_a f a - f 0`. -/
theorem sum_ite_ne_zero {M : Type*} [AddCommGroup M] (f : F → M) :
    ∑ a : F, (if a ≠ 0 then f a else 0) = ∑ a, f a - f 0 := by
  rw [← sum_filter, filter_ne', sum_erase_eq_sub (mem_univ _)]

/-- `∑_a glTraceCount n (t - a) = glCount F n`. -/
theorem sum_glTraceCount_sub (n : ℕ) (t : F) :
    ∑ a : F, glTraceCount n (t - a) = glCount F n := by
  rw [glCount_eq_sum]
  exact Fintype.sum_equiv (Equiv.subLeft t) _ _ (fun _ => rfl)

/-- The number of invertible `(n + 1) × (n + 1)` matrices with trace `t` is the number of
invertible ones with trace `0` whose row `0` has a nonzero entry off column `0`, plus
`∑_{a ≠ 0} q^n · glTraceCount n (t - a)`. -/
theorem glTraceCount_succ (n : ℕ) (t : F) :
    glTraceCount (n + 1) t =
      #{A : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
          (∃ j, j ≠ 0 ∧ A 0 j ≠ 0) ∧ (A.det ≠ 0 ∧ A.trace = 0)} +
      ∑ a : F, if a ≠ 0 then Fintype.card F ^ n * glTraceCount n (t - a) else 0 := by
  rw [glTraceCount, ← card_filter_add_card_filter_not
    (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) F => ∃ j, j ≠ 0 ∧ A 0 j ≠ 0), filter_filter,
    filter_filter, ← card_triple_eq_sum_glTraceCount, ← card_row_zero_trace_eq_card_triple,
    ← card_exists_row_zero_ne_trace_eq_card_trace_zero t]
  congr 2 <;> ext A <;> simp only [mem_filter, mem_univ, true_and] <;> tauto

/-- `q · #{A ∈ GL(m, q) : tr A = t} = γ(m, q) + (q [t = 0] - 1) (-1)^m q^{C(m,2)}`. -/
theorem glTraceCount_formula (m : ℕ) (t : F) :
    (Fintype.card F : ℤ) * glTraceCount m t = glCount F m +
      ((Fintype.card F : ℤ) * (if t = 0 then 1 else 0) - 1) * (-1) ^ m *
        (Fintype.card F : ℤ) ^ m.choose 2 := by
  induction m generalizing t with
  | zero =>
    have h0 : Fintype.card (Matrix (Fin 0) (Fin 0) F) = 1 := by
      rw [Fintype.card_eq_one_iff]; exact ⟨0, fun A => by ext i; exact i.elim0⟩
    have h1 : glCount F 0 = 1 := by
      simp [glCount, h0]
    have h2 : glTraceCount 0 t = if t = 0 then 1 else 0 := by
      simp only [glTraceCount, det_fin_zero, ne_eq, one_ne_zero, not_false_eq_true, true_and,
        trace_fin_zero]
      split_ifs with h
      · subst h; simp [h0]
      · simp [Ne.symm h]
    rw [h1, h2]; split_ifs <;> simp
  | succ n ih =>
    set q : ℤ := ((Fintype.card F : ℕ) : ℤ)
    set X0 := #{A : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
          (∃ j, j ≠ 0 ∧ A 0 j ≠ 0) ∧ (A.det ≠ 0 ∧ A.trace = 0)}
    have hY : ∀ s : F, ((∑ a : F, if a ≠ 0 then Fintype.card F ^ n * glTraceCount n (s - a)
        else 0 : ℕ) : ℤ) = q ^ n * (glCount F n - glTraceCount n s) := by
      intro s
      push_cast
      rw [sum_ite_ne_zero (fun a => q ^ n * (glTraceCount n (s - a) : ℤ)), ← mul_sum, sub_zero,
        ← mul_sub]
      congr 2
      exact_mod_cast sum_glTraceCount_sub n s
    have hγ : (glCount F (n + 1) : ℤ) = q * X0 + q * q ^ n * glCount F n - q ^ n * glCount F n := by
      rw [glCount_eq_sum]
      push_cast
      simp only [glTraceCount_succ]
      push_cast
      rw [sum_add_distrib, sum_const, card_univ]
      simp only [nsmul_eq_mul]
      have : ∑ s : F, ((∑ a : F, if a ≠ 0 then Fintype.card F ^ n * glTraceCount n (s - a)
        else 0 : ℕ) : ℤ) = ∑ s : F, (q ^ n * (glCount F n - glTraceCount n s)) :=
        sum_congr rfl fun s _ => hY s
      push_cast at this
      rw [this, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      have h3 := congrArg (Nat.cast : ℕ → ℤ) (glCount_eq_sum (F := F) n)
      push_cast at h3
      rw [← h3]; ring
    have h4 := hY t
    push_cast at h4
    rw [glTraceCount_succ]
    push_cast
    rw [h4, hγ, Nat.choose_succ_succ, Nat.choose_one_right]
    linear_combination (-q ^ n) * ih t

/-- Invertible matrices with a property `P`, as units or as matrices of nonzero determinant. -/
noncomputable def glSubtypeEquiv (n : ℕ) (P : Matrix (Fin n) (Fin n) F → Prop) :
    {A : GL (Fin n) F // P A} ≃ {A : Matrix (Fin n) (Fin n) F // A.det ≠ 0 ∧ P A} where
  toFun A := ⟨A.1, ((Matrix.isUnit_iff_isUnit_det _).1 A.1.isUnit).ne_zero, A.2⟩
  invFun A := ⟨((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 A.2.1)).unit, A.2.2⟩
  left_inv A := by ext1; ext1; rfl
  right_inv A := rfl

/-- The number of elements of `GL(n, F)` satisfying `P` is the number of matrices of nonzero
determinant satisfying `P`. -/
theorem natCard_GL_subtype (n : ℕ) (P : Matrix (Fin n) (Fin n) F → Prop) [DecidablePred P] :
    Nat.card {A : GL (Fin n) F // P A} = #{A : Matrix (Fin n) (Fin n) F | A.det ≠ 0 ∧ P A} := by
  rw [Nat.card_congr (glSubtypeEquiv n P), Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The order of `GL(n, F)` is `glCount F n`. -/
theorem natCard_GL (n : ℕ) : Nat.card (GL (Fin n) F) = glCount F n := by
  rw [← Nat.card_congr
      (Equiv.subtypeUnivEquiv (p := fun _ : GL (Fin n) F => True) fun _ => trivial),
    natCard_GL_subtype n (fun _ => True), glCount]
  simp

end

end GLTrace

/-- `γ_0(n, q) = #{A ∈ GL(n, q) : tr A = 0}` equals
`(γ(n, q) + (-1)^n (q-1) q^{C(n,2)})/q`. -/
@[enumerative_combinatorics "prop_1_10_15"]
theorem card_GL_trace_eq_zero (n : ℕ) :
    (Nat.card {A : GL (Fin n) F // Matrix.trace (A : Matrix (Fin n) (Fin n) F) = 0} : ℚ) =
      ((Nat.card (GL (Fin n) F) : ℚ) +
        (-1) ^ n * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ n.choose 2) /
        Fintype.card F := by
  classical
  have hq : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [natCard_GL_subtype n (fun A => A.trace = 0), natCard_GL]
  have h := congrArg (Int.cast : ℤ → ℚ) (glTraceCount_formula n (0 : F))
  push_cast at h
  simp only [if_true, mul_one] at h
  rw [eq_div_iff hq]
  change ((glTraceCount n (0 : F) : ℕ) : ℚ) * _ = _
  linear_combination h

end EnumerativeCombinatorics
