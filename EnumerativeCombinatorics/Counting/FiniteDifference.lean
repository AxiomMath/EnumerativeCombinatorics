/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import EnumerativeCombinatorics.Attr

/-!
# The calculus of finite differences (Section 1.9)

The first difference operator `Δ f (n) = f (n + 1) - f (n)` is Mathlib's `fwdDiff 1`, and its
iterates `Δ ^ k` are `(fwdDiff 1)^[k]`; the formulas (1.97)-(1.99) are Mathlib's
`fwdDiff_iter_eq_sum_shift` and `shift_eq_sum_fwdDiff_iter`. This file states
Proposition 1.9.2 and Corollary 1.9.3 for functions `ℤ → K`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

/-- `Δ ^ (d + 1) f = 0` if and only if `Δ ^ d f` is constant. -/
@[enumerative_combinatorics "lem_1_9_p87_iter_const"]
theorem fwdDiff_iter_succ_eq_zero_iff {K : Type*} [AddCommGroup K] (f : ℤ → K) (d : ℕ) :
    (fwdDiff 1)^[d + 1] f = 0 ↔ ∃ c : K, ∀ n, (fwdDiff 1)^[d] f n = c := by
  rw [Function.iterate_succ_apply']
  refine ⟨fun h => ⟨(fwdDiff 1)^[d] f 0, fun n => ?_⟩, fun ⟨c, hc⟩ => ?_⟩
  · have hg : Function.Periodic ((fwdDiff 1)^[d] f) 1 := fun n => by
      simpa [fwdDiff, sub_eq_zero] using congrFun h n
    simpa using hg.zsmul_eq n
  · rw [show (fwdDiff 1)^[d] f = fun _ => c from funext hc]
    exact fwdDiff_const 1 c

/-- Pascal's rule on `ℤ`: `Δ (n choose (k + 1)) = (n choose k)`. -/
@[enumerative_combinatorics "lem_1_9_p87_fwddiff_choose"]
theorem fwdDiff_ringChoose (k : ℕ) :
    fwdDiff 1 (fun n : ℤ => Ring.choose n (k + 1)) = fun n => Ring.choose n k := by
  funext n
  simp [fwdDiff, Ring.choose_succ_succ]

/-- Iterated differences commute with restricting a function on `K` to the integers. -/
theorem fwdDiff_iter_comp_intCast {K : Type*} [Ring K] (g : K → K) (m : ℕ) :
    (fwdDiff 1)^[m] (fun n : ℤ => g n) = fun n : ℤ => (fwdDiff 1)^[m] g (n : K) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : fwdDiff 1 (fun n : ℤ => g n) = fun n : ℤ => fwdDiff 1 g n := by
      funext n
      simp [fwdDiff]
    rw [this, ih]

/-- Iterated forward differences commute with subtraction. -/
theorem fwdDiff_iter_sub {K : Type*} [AddCommGroup K] (f g : ℤ → K) (m : ℕ) :
    (fwdDiff 1)^[m] (f - g) = (fwdDiff 1)^[m] f - (fwdDiff 1)^[m] g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : fwdDiff 1 (f - g) = fwdDiff 1 f - fwdDiff 1 g := by
      funext n
      simp [fwdDiff]
      abel
    rw [this, ih]

/-- A function `ℤ → K` with `Δ ^ m h = 0` vanishing on `ℕ` vanishes. -/
theorem eq_zero_of_fwdDiff_iter_eq_zero {K : Type*} [AddCommGroup K] (m : ℕ) (h : ℤ → K)
    (hm : (fwdDiff 1)^[m] h = 0) (h0 : ∀ n : ℕ, h n = 0) : h = 0 := by
  induction m generalizing h with
  | zero => simpa using hm
  | succ m ih =>
    have hd : fwdDiff 1 h = 0 := by
      refine ih _ (by rwa [← Function.iterate_succ_apply]) (fun n => ?_)
      rw [fwdDiff, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, h0, h0, sub_self]
    have hs : ∀ n, h (n + 1) = h n := fun n => sub_eq_zero.mp (congrFun hd n)
    funext n
    induction n using Int.induction_on with
    | zero => simpa using h0 0
    | succ i hi => rwa [hs]
    | pred i hi => rwa [← hs, show -(i : ℤ) - 1 + 1 = -i by ring]

/-- Casting `n choose k` from `ℤ` to `K`. -/
theorem intCast_ringChoose {K : Type*} [Field K] [CharZero K] (n : ℤ) (k : ℕ) :
    ((Ring.choose n k : ℤ) : K) = Ring.choose (n : K) k :=
  Ring.map_choose (Int.castRingHom K) n k

/-- The polynomial `X (X - 1) ⋯ (X - k + 1) / k!` giving `n choose k`. -/
noncomputable def choosePolynomial (K : Type*) [Field K] (k : ℕ) : K[X] :=
  C ((k.factorial : K)⁻¹) * descPochhammer K k

/-- The polynomial `choosePolynomial K k` has natural degree at most `k`. -/
theorem natDegree_choosePolynomial_le (K : Type*) [Field K] (k : ℕ) :
    (choosePolynomial K k).natDegree ≤ k :=
  (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree K k).le

/-- Evaluating `choosePolynomial K k` at an integer `n` gives `n choose k`. -/
theorem eval_intCast_choosePolynomial {K : Type*} [Field K] [CharZero K] (k : ℕ) (n : ℤ) :
    (choosePolynomial K k).eval (n : K) = (Ring.choose n k : K) := by
  have h1 : (descPochhammer ℤ k).eval n = k.factorial * Ring.choose n k := by
    rw [eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
  have h2 : (descPochhammer K k).eval (n : K) = ((descPochhammer ℤ k).eval n : ℤ) := by
    rw [← descPochhammer_map (Int.castRingHom K), eval_intCast_map]
    rfl
  rw [choosePolynomial, eval_mul, eval_C, h2, h1]
  push_cast
  have : (k.factorial : K) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp
  exact intCast_ringChoose n k

/-- A combination `∑_{k ≤ d} c k (n choose k)` is a polynomial function of degree at most `d`. -/
theorem exists_polynomial_sum_mul_ringChoose {K : Type*} [Field K] [CharZero K]
    (c : ℕ → K) (d : ℕ) :
    ∃ Q : K[X], Q.degree ≤ d ∧
      ∀ n : ℤ, ∑ k ∈ range (d + 1), c k * (Ring.choose n k : K) = Q.eval (n : K) := by
  refine ⟨∑ k ∈ range (d + 1), C (c k) * choosePolynomial K k, ?_, fun n => ?_⟩
  · refine degree_le_of_natDegree_le (natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    exact (natDegree_C_mul_le _ _).trans
      ((natDegree_choosePolynomial_le K k).trans (Nat.lt_succ_iff.mp (mem_range.mp hk)))
  · simp [eval_finsetSum, eval_intCast_choosePolynomial]

/-- Polynomial functions of degree at most `d` are killed by `Δ ^ (d + 1)`. -/
theorem fwdDiff_iter_succ_eq_zero_of_polynomial {K : Type*} [CommRing K] (f : ℤ → K) (d : ℕ)
    (hf : ∃ P : K[X], P.degree ≤ d ∧ ∀ n : ℤ, f n = P.eval (n : K)) :
    (fwdDiff 1)^[d + 1] f = 0 := by
  obtain ⟨P, hP, hfP⟩ := hf
  rw [show f = fun n : ℤ => (fun x : K => P.eval x) n from funext hfP,
    fwdDiff_iter_comp_intCast (fun x : K => P.eval x), Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
      (Nat.lt_succ_of_le (natDegree_le_of_degree_le hP))]
  rfl

/-- Newton's expansion of a function killed by `Δ ^ (d + 1)`, valid on all of `ℤ`. -/
theorem eq_sum_fwdDiff_iter_mul_choose_of_fwdDiff_iter_eq_zero {K : Type*} [Field K] [CharZero K]
    (f : ℤ → K) (d : ℕ) (hf : (fwdDiff 1)^[d + 1] f = 0) (n : ℤ) :
    f n = ∑ k ∈ range (d + 1), (fwdDiff 1)^[k] f 0 * (Ring.choose n k : K) := by
  set g : ℤ → K := fun n => ∑ k ∈ range (d + 1), (fwdDiff 1)^[k] f 0 * (Ring.choose n k : K)
  have hg : (fwdDiff 1)^[d + 1] g = 0 :=
    fwdDiff_iter_succ_eq_zero_of_polynomial g d (exists_polynomial_sum_mul_ringChoose _ d)
  have hz : ∀ k, d + 1 ≤ k → (fwdDiff 1)^[k] f = 0 := fun k hk => by
    rw [show k = (k - (d + 1)) + (d + 1) by omega, Function.iterate_add_apply, hf]
    exact Function.iterate_fixed (fwdDiff_const 1 0) _
  have key := eq_zero_of_fwdDiff_iter_eq_zero (d + 1) (f - g)
    (by rw [fwdDiff_iter_sub, hf, hg, sub_self]) (fun m => by
      have hs := shift_eq_sum_fwdDiff_iter (1 : ℤ) f m 0
      simp only [zero_add, nsmul_eq_mul, mul_one] at hs
      simp only [Pi.sub_apply, sub_eq_zero, hs, g]
      refine (sum_subset (range_subset_range.mpr (show m + 1 ≤ m + d + 1 by omega)) ?_).trans
        ((sum_congr rfl fun k _ => ?_).trans
          (sum_subset (range_subset_range.mpr (show d + 1 ≤ m + d + 1 by omega)) ?_).symm)
      · intro k _ hk
        simp [Nat.choose_eq_zero_of_lt (by simpa using hk : m < k)]
      · rw [Int.cast_natCast, Ring.choose_natCast, mul_comm]
      · intro k _ hk
        simp [hz k (by simpa using hk)])
  exact sub_eq_zero.mp (congrFun key n)

/-- Proposition 1.9.2(a): over a field of characteristic `0`, `f : ℤ → K` is a polynomial of degree
at most `d` if and only if `Δ ^ (d + 1) f = 0`. -/
@[enumerative_combinatorics "prop_1_9_2a"]
theorem exists_polynomial_iff_fwdDiff_iter_eq_zero {K : Type*} [Field K] [CharZero K]
    (f : ℤ → K) (d : ℕ) :
    (∃ P : K[X], P.degree ≤ d ∧ ∀ n : ℤ, f n = P.eval (n : K)) ↔ (fwdDiff 1)^[d + 1] f = 0 := by
  refine ⟨fwdDiff_iter_succ_eq_zero_of_polynomial f d, fun hf => ?_⟩
  obtain ⟨Q, hQ, hQe⟩ := exists_polynomial_sum_mul_ringChoose (fun k => (fwdDiff 1)^[k] f 0) d
  exact ⟨Q, hQ, fun n =>
    (eq_sum_fwdDiff_iter_mul_choose_of_fwdDiff_iter_eq_zero f d hf n).trans (hQe n)⟩

/-- Proposition 1.9.2(b): a polynomial function `f : ℤ → K` of degree at most `d` is
`f n = ∑_{k = 0}^{d} Δ ^ k f (0) (n choose k)`. -/
@[enumerative_combinatorics "prop_1_9_2b"]
theorem eq_sum_fwdDiff_iter_mul_choose {K : Type*} [Field K] [CharZero K] (f : ℤ → K) (d : ℕ)
    (hf : ∃ P : K[X], P.degree ≤ d ∧ ∀ n : ℤ, f n = P.eval (n : K)) (n : ℤ) :
    f n = ∑ k ∈ range (d + 1), (fwdDiff 1)^[k] f 0 * (Ring.choose n k : K) :=
  eq_sum_fwdDiff_iter_mul_choose_of_fwdDiff_iter_eq_zero f d
    (fwdDiff_iter_succ_eq_zero_of_polynomial f d hf) n

/-- `Δ ^ (k + 1) (n f(n))` at `0` is `(k + 1) Δ ^ k f (1)`. -/
theorem fwdDiff_iter_succ_intCast_mul_apply_zero {R : Type*} [CommRing R] (f : ℤ → R) (k : ℕ) :
    (fwdDiff 1)^[k + 1] (fun n : ℤ => (n : R) * f n) 0 = (k + 1 : R) * (fwdDiff 1)^[k] f 1 := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, sum_range_succ', mul_sum]
  simp only [nsmul_eq_mul, mul_one, Nat.cast_zero, zero_mul, Int.cast_zero, smul_zero, add_zero,
    zsmul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  have hc : ((k + 1).choose (i + 1) : R) * (i + 1) = (k + 1) * k.choose i := by
    have h := congrArg (Nat.cast (R := R)) (Nat.add_one_mul_choose_eq k i)
    push_cast at h
    linear_combination h.symm
  rw [show k + 1 - (i + 1) = k - i by omega, add_comm (1 : ℤ)]
  push_cast [zero_add]
  linear_combination (-1 : R) ^ (k - i) * f (i + 1) * hc

/-- `Δ ^ k f (1) = Δ ^ k f (0) + Δ ^ (k + 1) f (0)`. -/
theorem fwdDiff_iter_apply_one {G : Type*} [AddCommGroup G] (f : ℤ → G) (k : ℕ) :
    (fwdDiff 1)^[k] f 1 = (fwdDiff 1)^[k] f 0 + (fwdDiff 1)^[k + 1] f 0 := by
  rw [Function.iterate_succ_apply', fwdDiff, zero_add]
  abel

/-- `Δ ^ (k + 1)` kills constant functions. -/
theorem fwdDiff_iter_succ_const {G : Type*} [AddCommGroup G] (c : G) (k : ℕ) :
    (fwdDiff 1)^[k + 1] (fun _ : ℤ => c) = 0 := by
  rw [Function.iterate_succ_apply, fwdDiff_const]
  exact Function.iterate_fixed (fwdDiff_const 1 0) k

/-- Proposition 1.9.2(c): `Δ ^ k 0 ^ d = k! S(d, k)`. -/
@[enumerative_combinatorics "prop_1_9_2c"]
theorem fwdDiff_iter_pow_zero {R : Type*} [CommRing R] (k d : ℕ) :
    (fwdDiff 1)^[k] (fun n : ℤ => (n : R) ^ d) 0 =
      (k.factorial * Nat.stirlingSecond d k : ℕ) := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [fwdDiff_iter_succ_const]
  | succ d ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [pow_succ']
      rw [fwdDiff_iter_succ_intCast_mul_apply_zero, fwdDiff_iter_apply_one, ih, ih,
        Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      push_cast
      ring

/-- Corollary 1.9.3: a polynomial function `f : ℤ → K` of degree at most `d` takes integer values
on `ℤ` if and only if `Δ ^ k f (0) ∈ ℤ` for `0 ≤ k ≤ d`. -/
@[enumerative_combinatorics "cor_1_9_3"]
theorem forall_int_iff_fwdDiff_iter_int {K : Type*} [Field K] [CharZero K] (f : ℤ → K) (d : ℕ)
    (hf : ∃ P : K[X], P.degree ≤ d ∧ ∀ n : ℤ, f n = P.eval (n : K)) :
    (∀ n : ℤ, ∃ m : ℤ, f n = m) ↔ ∀ k ≤ d, ∃ m : ℤ, (fwdDiff 1)^[k] f 0 = m := by
  refine ⟨fun h k _ => ?_, fun h n => ?_⟩
  · suffices ∀ k n, ∃ m : ℤ, (fwdDiff 1)^[k] f n = m from this k 0
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      intro n
      obtain ⟨a, ha⟩ := ih (n + 1)
      obtain ⟨b, hb⟩ := ih n
      refine ⟨a - b, ?_⟩
      rw [Function.iterate_succ_apply', fwdDiff, ha, hb]
      push_cast
      rfl
  · obtain ⟨m, hm⟩ : f n ∈ (Int.castRingHom K).range := by
      rw [eq_sum_fwdDiff_iter_mul_choose f d hf n]
      refine Subring.sum_mem _ fun k hk =>
        Subring.mul_mem _ ?_ ⟨Ring.choose n k, intCast_ringChoose n k⟩
      obtain ⟨m, hm⟩ := h k (Nat.lt_succ_iff.mp (mem_range.mp hk))
      exact ⟨m, hm.symm⟩
    exact ⟨m, hm.symm⟩

/-- The coefficients of a combination of `n choose k`, `k ≤ d`, are determined by its values. -/
theorem eq_of_sum_mul_ringChoose_eq (d : ℕ) (c c' : Fin (d + 1) → ℤ)
    (h : ∀ n : ℤ, ∑ k : Fin (d + 1), c k * Ring.choose n k =
      ∑ k : Fin (d + 1), c' k * Ring.choose n k) : c = c' := by
  suffices H : ∀ j : ℕ, ∀ k : Fin (d + 1), k.val < j → c k = c' k from
    funext fun k => H (k.val + 1) k (Nat.lt_succ_self _)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · exact ih k hk
    have hk' := sub_eq_zero.mpr (h k.val)
    rw [← sum_sub_distrib] at hk'
    simp_rw [← sub_mul] at hk'
    rw [sum_eq_single k] at hk'
    · rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one] at hk'
      exact sub_eq_zero.mp hk'
    · intro i _ hi
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
      · rw [ih i (by omega), sub_self, zero_mul]
      · rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    · exact fun hk => absurd (mem_univ k) hk

/-- The parenthetical of Corollary 1.9.3: the polynomial functions `ℤ → ℤ` of degree at most `d`
form a free abelian group with basis `(n choose 0), …, (n choose d)`. A function `f : ℤ → ℤ` is
given by a rational polynomial of degree at most `d` if and only if it is a `ℤ`-linear combination
of these with unique coefficients. -/
@[enumerative_combinatorics "lem_1_9_p87_binomial_basis"]
theorem exists_polynomial_iff_existsUnique_choose (f : ℤ → ℤ) (d : ℕ) :
    (∃ P : ℚ[X], P.degree ≤ d ∧ ∀ n : ℤ, (f n : ℚ) = P.eval (n : ℚ)) ↔
      ∃! c : Fin (d + 1) → ℤ, ∀ n : ℤ, f n = ∑ k : Fin (d + 1), c k * Ring.choose n k := by
  constructor
  · intro hf
    have hf' : ∃ P : ℚ[X], P.degree ≤ d ∧ ∀ n : ℤ, (fun n => (f n : ℚ)) n = P.eval (n : ℚ) := hf
    choose m hm using (forall_int_iff_fwdDiff_iter_int _ d hf').mp fun n => ⟨f n, rfl⟩
    refine ⟨fun k => m k.val (Nat.lt_succ_iff.mp k.isLt), fun n => ?_, fun c' hc' =>
      eq_of_sum_mul_ringChoose_eq d _ _ fun n => (hc' n).symm.trans ?_⟩
    all_goals
      apply Int.cast_injective (α := ℚ)
      rw [eq_sum_fwdDiff_iter_mul_choose _ d hf' n, ← Fin.sum_univ_eq_sum_range]
      push_cast
      refine sum_congr rfl fun k _ => ?_
      rw [hm, intCast_ringChoose]
  · rintro ⟨c, hc, -⟩
    obtain ⟨Q, hQ, hQe⟩ :=
      exists_polynomial_sum_mul_ringChoose
        (fun k => if hk : k < d + 1 then (c ⟨k, hk⟩ : ℚ) else 0) d
    refine ⟨Q, hQ, fun n => ?_⟩
    rw [← hQe, hc n, ← Fin.sum_univ_eq_sum_range]
    push_cast
    refine sum_congr rfl fun k _ => ?_
    simp only [dif_pos k.isLt, Fin.eta, intCast_ringChoose]

end EnumerativeCombinatorics
