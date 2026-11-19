/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# q-binomial and q-multinomial coefficients

Section 1.7 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 62-64) and the q-binomial
theorem (1.87) of Section 1.8 (p. 74).

The q-binomial coefficient `qBinom R n k` is defined by the q-Pascal recurrence (1.67), so it is a
polynomial by construction; the book's definition `(n)! / ((k)! (n-k)!)` is
`qFactorial_eq_qBinom_mul`. Likewise the q-multinomial coefficient `qMultinomial R a` is defined
by the product formula (1.66), and the book's definition `(n)! / ((a_1)! ⋯ (a_m)!)` is
`qFactorial_sum_eq_qMultinomial_mul`.

The main result is Proposition 1.7.1: the inversion generating function of the permutations of
the multiset `{1 ^ a_1, ..., m ^ a_m}` is the q-multinomial coefficient. A permutation of that
multiset is a word in `wordsOf a`, with letters in `Fin m`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable (R : Type*) [CommSemiring R]

/-- The q-Pascal recurrence (1.67): `(n+1 k+1) = (n k+1) + q ^ (n-k) (n k)`. -/
@[enumerative_combinatorics "lem_1_7_p62_qpascal"]
theorem qBinom_succ_succ (n k : ℕ) :
    qBinom R (n + 1) (k + 1) = qBinom R n (k + 1) + X ^ (n - k) * qBinom R n k :=
  rfl

/-- `(n k) = 0` for `n < k`. -/
@[enumerative_combinatorics "lem_1_7_p62_qbinom_eq_zero"]
theorem qBinom_eq_zero_of_lt {n k : ℕ} (h : n < k) : qBinom R n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rfl
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [qBinom_succ_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

/-- `(n n) = 1`. -/
@[enumerative_combinatorics "lem_1_7_p62_qbinom_self", simp]
theorem qBinom_self (n : ℕ) : qBinom R n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qBinom_succ_succ, qBinom_eq_zero_of_lt R (Nat.lt_succ_self n), ih, Nat.sub_self, pow_zero,
      mul_one, zero_add]

/-- `(n 0) = 1`. -/
@[simp]
theorem qBinom_zero_right (n : ℕ) : qBinom R n 0 = 1 := by
  cases n <;> rfl

/-- `(n+1)! = (n)! (n+1)`. -/
theorem qFactorial_succ (n : ℕ) : qFactorial R (n + 1) = qFactorial R n * qNat R (n + 1) := by
  rw [qFactorial, prod_range_succ, qFactorial]

/-- The q-factorial `(n)!` is a monic polynomial. -/
theorem qFactorial_monic [Nontrivial R] (n : ℕ) : (qFactorial R n).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_geom_sum_X i.succ_ne_zero

/-- The q-factorial `(n)!` is a nonzero polynomial over any nontrivial commutative semiring. -/
theorem qFactorial_ne_zero [Nontrivial R] (n : ℕ) : qFactorial R n ≠ 0 :=
  (qFactorial_monic R n).ne_zero

/-- `(a + b) = (a) + q ^ a (b)`. -/
theorem qNat_add (a b : ℕ) : qNat R (a + b) = qNat R a + X ^ a * qNat R b := by
  rw [qNat, qNat, qNat, sum_range_add, mul_sum]
  simp only [pow_add]

/-- The book's definition of the q-binomial coefficient: `(n)! = (n k) (k)! (n-k)!` for `k ≤ n`. -/
@[enumerative_combinatorics "lem_1_7_p62_qbinom_factorial"]
theorem qFactorial_eq_qBinom_mul {n k : ℕ} (h : k ≤ n) :
    qFactorial R n = qBinom R n k * qFactorial R k * qFactorial R (n - k) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [qFactorial]
  | succ n ih =>
    rcases k with _ | k
    · simp [qBinom_zero_right, qFactorial]
    rw [qBinom_succ_succ, Nat.add_sub_add_right, qFactorial_succ R k]
    rcases Nat.lt_or_ge n (k + 1) with hn | hn
    · obtain rfl : k = n := by omega
      rw [qBinom_eq_zero_of_lt R (Nat.lt_succ_self k), Nat.sub_self, pow_zero, one_mul, zero_add,
        qBinom_self, qFactorial_succ]
      simp [qFactorial]
    · have h1 := ih hn
      rw [qFactorial_succ R k] at h1
      have h2 := ih (k := k) (by omega)
      have hs : n - k = (n - (k + 1)) + 1 := by omega
      have hq : qNat R (n + 1) = qNat R (n - k) + X ^ (n - k) * qNat R (k + 1) := by
        rw [← qNat_add]
        congr 1
        omega
      rw [qFactorial_succ, hq, hs, qFactorial_succ, ← hs]
      rw [hs, qFactorial_succ, ← hs] at h2
      calc qFactorial R n * (qNat R (n - k) + X ^ (n - k) * qNat R (k + 1))
          = qFactorial R n * qNat R (n - k) + X ^ (n - k) * qNat R (k + 1) * qFactorial R n := by
            ring
        _ = _ := by
            nth_rewrite 1 [h1]
            rw [h2]
            ring

/-- (1.66): `(n; a_1, ..., a_m) = ∏_i (a_i + a_{i+1} + ⋯ + a_m  a_i)`. -/
@[enumerative_combinatorics "lem_1_7_p62_qmultinomial_prod"]
theorem qMultinomial_eq_prod {m : ℕ} (a : Fin m → ℕ) :
    qMultinomial R a = ∏ i : Fin m, qBinom R (∑ j ∈ univ.filter (fun j => i ≤ j), a j) (a i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [qMultinomial, ih, Fin.prod_univ_succ]
    congr 1
    · simp
    · refine prod_congr rfl fun i _ => ?_
      congr 1
      rw [sum_filter, sum_filter, Fin.sum_univ_succ]
      simp [Fin.succ_le_succ_iff, Fin.tail]

/-- The book's definition of the q-multinomial coefficient:
`(a_1 + ⋯ + a_m)! = (n; a_1, ..., a_m) (a_1)! ⋯ (a_m)!`. -/
@[enumerative_combinatorics "lem_1_7_p62_qmultinomial_factorial"]
theorem qFactorial_sum_eq_qMultinomial_mul {m : ℕ} (a : Fin m → ℕ) :
    qFactorial R (∑ i, a i) = qMultinomial R a * ∏ i, qFactorial R (a i) := by
  induction m with
  | zero => simp [qMultinomial, qFactorial]
  | succ m ih =>
    have hs : ∑ i, a i = a 0 + ∑ i, Fin.tail a i := Fin.sum_univ_succ a
    rw [qMultinomial, hs, qFactorial_eq_qBinom_mul R (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ih, Fin.prod_univ_succ]
    simp only [Fin.tail]
    ring

/-- The q-multinomial coefficient is a polynomial with coefficients in `ℕ` (by construction) whose
value at `q = 1` is the multinomial coefficient. -/
@[enumerative_combinatorics "lem_1_7_p62_qmultinomial_poly"]
theorem qMultinomial_eval_one {m : ℕ} (a : Fin m → ℕ) :
    (qMultinomial ℕ a).eval 1 = Nat.multinomial univ a := by
  have hF : ∀ n, (qFactorial ℕ n).eval 1 = n.factorial := by
    intro n
    simp [qFactorial, qNat, eval_prod, eval_finsetSum, Finset.prod_range_add_one_eq_factorial]
  have h := congrArg (eval 1) (qFactorial_sum_eq_qMultinomial_mul ℕ a)
  simp only [eval_mul, eval_prod, hF] at h
  apply Nat.eq_of_mul_eq_mul_right (prod_pos fun i _ => Nat.factorial_pos (a i))
  rw [← h, mul_comm, Nat.multinomial_spec]

/-- `(j + k; j, k) = (j + k  j)`: the q-binomial coefficient is the two-part q-multinomial
coefficient. -/
@[enumerative_combinatorics "lem_1_7_p62_qbinom_eq_qmultinomial"]
theorem qMultinomial_pair (j k : ℕ) : qMultinomial R ![j, k] = qBinom R (j + k) j := by
  simp [qMultinomial, Fin.sum_univ_two, qBinom_self, Fin.tail]

/-- The number of inversions as a double sum, the outer sum over the later position. -/
theorem numInversions_eq_sum {α : Type*} [LinearOrder α] {n : ℕ} (w : Fin n → α) :
    numInversions w = ∑ j, ∑ i, if i < j ∧ w j < w i then 1 else 0 := by
  rw [numInversions, card_filter, Fintype.sum_prod_type, Finset.sum_comm]

/-- Appending a letter `a` to a word `v` adds one inversion for each letter of `v` above `a`. -/
theorem numInversions_snoc {α : Type*} [LinearOrder α] {n : ℕ} (v : Fin n → α) (a : α) :
    numInversions (Fin.snoc v a : Fin (n + 1) → α) = numInversions v + #{i | a < v i} := by
  rw [numInversions_eq_sum, numInversions_eq_sum, Fin.sum_univ_castSucc, card_filter]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last j).not_gt]
  · rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_last]

/-- The number of occurrences of a letter `b` in the word `v` with `a` appended. -/
theorem card_filter_snoc_eq {α : Type*} [DecidableEq α] {n : ℕ} (v : Fin n → α) (a b : α) :
    #{i | (Fin.snoc v a : Fin (n + 1) → α) i = b} = #{i | v i = b} + if a = b then 1 else 0 := by
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- A sum over `wordsOf m` is a sum over the words of any length `n` equal to `∑ a, m a` with
the prescribed letter counts. -/
theorem sum_wordsOf_eq_sum_filter {α : Type*} [DecidableEq α] [Fintype α] {M : Type*}
    [AddCommMonoid M] (m : α → ℕ) {n : ℕ} (h : ∑ a, m a = n) (f : ∀ {k : ℕ}, (Fin k → α) → M) :
    ∑ w ∈ wordsOf m, f w = ∑ w : Fin n → α with ∀ a, #{i | w i = a} = m a, f w := by
  subst h
  rfl

/-- A sum over the words of length `n + 1`, split by the last letter. -/
theorem sum_fun_fin_succ_eq_sum_snoc {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M]
    {n : ℕ} (g : (Fin (n + 1) → α) → M) :
    ∑ w, g w = ∑ a, ∑ v : Fin n → α, g (Fin.snoc v a) := by
  rw [← (Fin.snocEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- (1.70): splitting the permutations of `{1 ^ (i+1), 2 ^ (j+1)}` by their last letter. -/
@[enumerative_combinatorics "lem_1_7_p63_two_letter_recurrence"]
theorem sum_wordsOf_pair_succ_succ (i j : ℕ) :
    ∑ w ∈ wordsOf ![i + 1, j + 1], (X : R[X]) ^ numInversions w =
      ∑ w ∈ wordsOf ![i + 1, j], (X : R[X]) ^ numInversions w +
        X ^ (j + 1) * ∑ w ∈ wordsOf ![i, j + 1], (X : R[X]) ^ numInversions w := by
  rw [sum_wordsOf_eq_sum_filter _ (n := i + j + 1 + 1) (by simp; ring)
      (fun w => (X : R[X]) ^ numInversions w),
    sum_wordsOf_eq_sum_filter _ (n := i + j + 1) (by simp; ring)
      (fun w => (X : R[X]) ^ numInversions w),
    sum_wordsOf_eq_sum_filter _ (n := i + j + 1) (by simp; ring)
      (fun w => (X : R[X]) ^ numInversions w),
    sum_filter, sum_fun_fin_succ_eq_sum_snoc, Fin.sum_univ_two, add_comm, sum_filter, sum_filter,
    mul_sum]
  congr 1
  · refine sum_congr rfl fun v _ => ?_
    have h : #{x | (1 : Fin 2) < v x} = 0 :=
      card_eq_zero.2 (filter_false_of_mem fun x _ => not_lt.2 (Fin.le_last _))
    simp [Fin.forall_fin_two, card_filter_snoc_eq, numInversions_snoc, h]
  · refine sum_congr rfl fun v _ => ?_
    have h : #{x | (0 : Fin 2) < v x} = #{x | v x = 1} := by
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      generalize v x = y
      fin_cases y <;> simp
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, card_filter_snoc_eq,
      Fin.forall_fin_two, ↓reduceIte, Matrix.cons_val_zero, Nat.add_right_cancel_iff, zero_ne_one,
      add_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, numInversions_snoc, h, mul_ite,
      mul_zero]
    split_ifs with hc
    · rw [hc.2, pow_add, mul_comm]
    · rfl

/-- A constant word has no inversions. -/
@[simp]
theorem numInversions_const {α : Type*} [LinearOrder α] {n : ℕ} (a : α) :
    numInversions (fun _ : Fin n => a) = 0 := by
  simp [numInversions]

/-- The inversion generating function of a set of words consisting of one constant word. -/
theorem sum_X_pow_numInversions_of_eq_const {α : Type*} [LinearOrder α] {n : ℕ} (a : α)
    {s : Finset (Fin n → α)} (hs : s = {fun _ => a}) :
    ∑ w ∈ s, (X : R[X]) ^ numInversions w = 1 := by
  rw [hs, sum_singleton, numInversions_const, pow_zero]

/-- A two-letter word of length `n` with `n` letters `b` and no letter `c ≠ b` is constant. -/
theorem card_eq_and_card_eq_zero_iff_eq_const {n : ℕ} {b c : Fin 2} (hbc : b ≠ c)
    (w : Fin n → Fin 2) :
    (#{i | w i = b} = n ∧ #{i | w i = c} = 0) ↔ w = fun _ => b := by
  constructor
  · rintro ⟨-, h⟩
    funext i
    have : w i ≠ c := filter_eq_empty_iff.1 (card_eq_zero.1 h) (mem_univ i)
    revert this hbc
    generalize w i = y
    fin_cases y <;> fin_cases b <;> fin_cases c <;> simp
  · rintro rfl
    simp [hbc]

/-- The inversion generating function of the permutations of `{1 ^ i, 2 ^ j}` is `(i + j  i)`. -/
@[enumerative_combinatorics "lem_1_7_p63_two_letter"]
theorem sum_wordsOf_pair (i j : ℕ) :
    ∑ w ∈ wordsOf ![i, j], (X : R[X]) ^ numInversions w = qBinom R (i + j) i := by
  induction i generalizing j with
  | zero =>
    rw [sum_wordsOf_eq_sum_filter _ (n := j) (by simp)
      (fun w => (X : R[X]) ^ numInversions w), qBinom_zero_right]
    refine sum_X_pow_numInversions_of_eq_const R (1 : Fin 2) ?_
    ext w
    rw [mem_singleton, ← card_eq_and_card_eq_zero_iff_eq_const (c := 0) (by decide)]
    simp [Fin.forall_fin_two, and_comm]
  | succ i ihi =>
    induction j with
    | zero =>
      rw [show qBinom R (i + 1 + 0) (i + 1) = 1 from qBinom_self R (i + 1),
        sum_wordsOf_eq_sum_filter _ (n := i + 1) (by simp)
          (fun w => (X : R[X]) ^ numInversions w)]
      refine sum_X_pow_numInversions_of_eq_const R (0 : Fin 2) ?_
      ext w
      rw [mem_singleton, ← card_eq_and_card_eq_zero_iff_eq_const (c := 1) (by decide)]
      simp [Fin.forall_fin_two]
    | succ j ihj =>
      rw [sum_wordsOf_pair_succ_succ, ihj, ihi,
        show i + 1 + (j + 1) = (i + j + 1) + 1 by ring, qBinom,
        show i + j + 1 - i = j + 1 by omega, show i + 1 + j = i + j + 1 by ring,
        show i + (j + 1) = i + j + 1 by ring]

/-- The number of inversions of a list, by recursion on the first letter. -/
def listInversions {α : Type*} [LinearOrder α] : List α → ℕ
  | [] => 0
  | x :: l => l.countP (· < x) + listInversions l

/-- The number of entries of `List.ofFn w` satisfying `p` is the number of indices `i` with
`p (w i)`. -/
theorem countP_ofFn {α : Type*} {n : ℕ} (w : Fin n → α) (p : α → Prop) [DecidablePred p] :
    (List.ofFn w).countP (fun x => decide (p x)) = (univ.filter fun i => p (w i)).card := by
  rw [← Multiset.coe_countP, ← Fin.univ_val_map, Multiset.countP_map]
  rfl

/-- The inversions of `Fin.cons x w` are those of `w` together with one for each letter of `w`
smaller than `x`. -/
theorem numInversions_cons {α : Type*} [LinearOrder α] {n : ℕ} (x : α) (w : Fin n → α) :
    numInversions (Fin.cons x w : Fin (n + 1) → α) =
      (univ.filter fun i => w i < x).card + numInversions w := by
  simp only [numInversions, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, false_and, if_false, Fin.succ_pos, true_and,
    Fin.not_lt_zero, Fin.succ_lt_succ_iff, zero_add]

/-- The number of inversions of a word `w` equals that of the list `List.ofFn w`. -/
theorem numInversions_eq_listInversions {α : Type*} [LinearOrder α] :
    ∀ {n : ℕ} (w : Fin n → α), numInversions w = listInversions (List.ofFn w)
  | 0, w => by simp [numInversions, listInversions]
  | n + 1, w => by
    rw [← Fin.cons_self_tail w, numInversions_cons, List.ofFn_cons, listInversions,
      ← numInversions_eq_listInversions, countP_ofFn]

/-- The number of occurrences of `x` in `List.ofFn w` is the number of indices `i` with
`w i = x`. -/
theorem count_ofFn {α : Type*} [DecidableEq α] {n : ℕ} (w : Fin n → α) (x : α) :
    (List.ofFn w).count x = (univ.filter fun i => w i = x).card := by
  rw [List.count, ← countP_ofFn w (· = x)]
  congr 1

/-- Over a finite alphabet, the letter counts of a list sum to its length. -/
theorem sum_count_eq_length {α : Type*} [DecidableEq α] [Fintype α] (l : List α) :
    ∑ x, l.count x = l.length := by
  induction l with
  | nil => simp
  | cons y l ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

/-- The words with letter counts `c`, as lists. -/
def wordListsOf {α : Type*} [DecidableEq α] [Fintype α] (c : α → ℕ) : Finset (List α) :=
  (wordsOf c).map ⟨List.ofFn, List.ofFn_injective⟩

/-- A list lies in `wordListsOf c` if and only if each letter `x` occurs in it `c x` times. -/
theorem mem_wordListsOf {α : Type*} [DecidableEq α] [Fintype α] (c : α → ℕ) (l : List α) :
    l ∈ wordListsOf c ↔ ∀ x, l.count x = c x := by
  simp only [wordListsOf, Finset.mem_map, wordsOf, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, hw, rfl⟩ x
    rw [count_ofFn, hw]
  · intro h
    have hl : l.length = ∑ x, c x := by
      rw [← sum_count_eq_length]
      simp [h]
    have hw : List.ofFn (fun i => l[(Fin.cast hl.symm i : Fin l.length)]) = l := by
      rw [List.ofFn_congr hl.symm]
      simp
    refine ⟨_, fun x => ?_, hw⟩
    rw [← count_ofFn, hw, h]

/-- The inversion generating function of `wordsOf c` equals that of `wordListsOf c`. -/
theorem sum_wordsOf_eq_sum_wordListsOf {α : Type*} [DecidableEq α] [Fintype α] [LinearOrder α]
    (c : α → ℕ) :
    ∑ w ∈ wordsOf c, (X : R[X]) ^ numInversions w =
      ∑ l ∈ wordListsOf c, (X : R[X]) ^ listInversions l := by
  simp [wordListsOf, numInversions_eq_listInversions]

/-- Letter `0` goes to `0`, other letters to `1`. -/
def firstLetterPattern {m : ℕ} (x : Fin (m + 1)) : Fin 2 := if x = 0 then 0 else 1

/-- Deletes the letter `0` and lowers the other letters by one. -/
def lowerLetters {m : ℕ} : List (Fin (m + 1)) → List (Fin m) :=
  List.filterMap (Fin.cases none some)

/-- Rebuilds a word from a `0`/`1` pattern and lowered letters; inverse to
`l ↦ (l.map firstLetterPattern, lowerLetters l)` when `u.count 1 = v.length`. -/
def mergeLetters {m : ℕ} : List (Fin 2) → List (Fin m) → List (Fin (m + 1))
  | [], _ => []
  | b :: u, v => if b = 0 then 0 :: mergeLetters u v else
      match v with
      | [] => []
      | y :: v => y.succ :: mergeLetters u v

/-- `lowerLetters` sends the empty list to the empty list. -/
@[simp] theorem lowerLetters_nil {m : ℕ} : lowerLetters ([] : List (Fin (m + 1))) = [] := rfl

/-- `lowerLetters` deletes a leading letter `0`. -/
@[simp] theorem lowerLetters_cons_zero {m : ℕ} (l : List (Fin (m + 1))) :
    lowerLetters (0 :: l) = lowerLetters l := rfl

/-- `lowerLetters` lowers a leading letter `y.succ` to `y`. -/
@[simp] theorem lowerLetters_cons_succ {m : ℕ} (y : Fin m) (l : List (Fin (m + 1))) :
    lowerLetters (y.succ :: l) = y :: lowerLetters l := rfl

/-- `firstLetterPattern` sends the letter `0` to `0`. -/
@[simp] theorem firstLetterPattern_zero {m : ℕ} : firstLetterPattern (0 : Fin (m + 1)) = 0 := rfl

/-- `firstLetterPattern` sends every letter `y.succ` to `1`. -/
@[simp] theorem firstLetterPattern_succ {m : ℕ} (y : Fin m) : firstLetterPattern y.succ = 1 := by
  simp [firstLetterPattern, Fin.succ_ne_zero]

/-- The letters of `l` below `z.succ` are its letters `0` together with the letters of
`lowerLetters l` below `z`. -/
theorem countP_lt_succ {m : ℕ} (z : Fin m) (l : List (Fin (m + 1))) :
    l.countP (· < z.succ) = (l.map firstLetterPattern).countP (· < 1) +
      (lowerLetters l).countP (· < z) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    induction x using Fin.cases with
    | zero =>
      simp [-List.countP_map, ih, Fin.succ_pos]
      omega
    | succ y =>
      simp [-List.countP_map, List.countP_cons, ih, Fin.succ_lt_succ_iff]
      omega

/-- The inversions of `l` split as those of its pattern `l.map firstLetterPattern` plus those of
`lowerLetters l`. -/
theorem listInversions_eq_add {m : ℕ} (l : List (Fin (m + 1))) :
    listInversions l = listInversions (l.map firstLetterPattern) +
      listInversions (lowerLetters l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    induction x using Fin.cases with
    | zero => simp [listInversions, ih]
    | succ y =>
      simp only [List.map_cons, firstLetterPattern_succ, lowerLetters_cons_succ, listInversions]
      rw [countP_lt_succ, ih]
      omega

/-- The number of letters `1` in `l.map firstLetterPattern` is the length of `lowerLetters l`. -/
theorem count_one_map_firstLetterPattern {m : ℕ} (l : List (Fin (m + 1))) :
    (l.map firstLetterPattern).count 1 = (lowerLetters l).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    induction x using Fin.cases with
    | zero => simp [ih]
    | succ y => simp [ih]

/-- The number of letters `0` in `l.map firstLetterPattern` is the number of letters `0` in `l`. -/
theorem count_zero_map_firstLetterPattern {m : ℕ} (l : List (Fin (m + 1))) :
    (l.map firstLetterPattern).count 0 = l.count 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    induction x using Fin.cases with
    | zero => simp [ih]
    | succ y => simp [ih, Fin.succ_ne_zero]

/-- The letter `y` occurs in `lowerLetters l` as often as `y.succ` occurs in `l`. -/
theorem count_lowerLetters {m : ℕ} (l : List (Fin (m + 1))) (y : Fin m) :
    (lowerLetters l).count y = l.count y.succ := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    induction x using Fin.cases with
    | zero => simp [ih, (Fin.succ_ne_zero y).symm]
    | succ z => simp [List.count_cons, ih]

/-- Merging the pattern `l.map firstLetterPattern` with `lowerLetters l` recovers `l`. -/
theorem mergeLetters_map_lowerLetters {m : ℕ} (l : List (Fin (m + 1))) :
    mergeLetters (l.map firstLetterPattern) (lowerLetters l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    induction x using Fin.cases with
    | zero => simp [mergeLetters, ih]
    | succ z => simp [mergeLetters, ih]

/-- If the number of letters `1` in `u` is the length of `v`, then `mergeLetters u v` has
pattern `u` and lowered letters `v`. -/
theorem map_mergeLetters {m : ℕ} :
    ∀ (u : List (Fin 2)) (v : List (Fin m)), u.count 1 = v.length →
      (mergeLetters u v).map firstLetterPattern = u ∧ lowerLetters (mergeLetters u v) = v
  | [], v, h => by simp_all [mergeLetters, eq_comm (a := 0)]
  | b :: u, v, h => by
    fin_cases b
    · simp only [List.count_cons] at h
      have := map_mergeLetters u v (by simpa using h)
      simp [mergeLetters, this]
    · match v with
      | [] => simp at h
      | y :: v =>
        simp only [List.count_cons, List.length_cons] at h
        have := map_mergeLetters u v (by simpa using h)
        simp [mergeLetters, this]

/-- (1.69): the inversion generating function of the permutations of `{1 ^ a_1, ..., m ^ a_m}`
factors as that of `{1 ^ a_1, 2 ^ (n - a_1)}` times that of `{2 ^ a_2, ..., m ^ a_m}`. -/
@[enumerative_combinatorics "lem_1_7_p63_first_letter_split"]
theorem sum_wordsOf_eq_mul_tail {m : ℕ} (a : Fin (m + 1) → ℕ) :
    ∑ w ∈ wordsOf a, (X : R[X]) ^ numInversions w =
      (∑ w ∈ wordsOf ![a 0, ∑ i, Fin.tail a i], (X : R[X]) ^ numInversions w) *
        ∑ w ∈ wordsOf (Fin.tail a), (X : R[X]) ^ numInversions w := by
  simp only [sum_wordsOf_eq_sum_wordListsOf, Finset.sum_mul_sum, ← pow_add, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun l => (l.map firstLetterPattern, lowerLetters l))
    (fun p => mergeLetters p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [mem_wordListsOf] at hl
    simp only [Finset.mem_product, mem_wordListsOf, Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, fun y => ?_⟩
    · simp [count_zero_map_firstLetterPattern, hl]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, count_one_map_firstLetterPattern,
        ← sum_count_eq_length, count_lowerLetters, hl, Fin.tail]
    · rw [count_lowerLetters, hl]; rfl
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_product, mem_wordListsOf, Fin.forall_fin_two] at hp
    obtain ⟨⟨hu0, hu1⟩, hv⟩ := hp
    have huv : u.count 1 = v.length := by
      rw [hu1, ← sum_count_eq_length]; simp [hv]
    obtain ⟨h1, h2⟩ := map_mergeLetters u v huv
    rw [mem_wordListsOf]
    intro x
    induction x using Fin.cases with
    | zero => rw [← count_zero_map_firstLetterPattern, h1, hu0]; rfl
    | succ y => rw [← count_lowerLetters, h2, hv]; rfl
  · exact fun l _ => mergeLetters_map_lowerLetters l
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_product, mem_wordListsOf, Fin.forall_fin_two] at hp
    obtain ⟨⟨hu0, hu1⟩, hv⟩ := hp
    have huv : u.count 1 = v.length := by
      rw [hu1, ← sum_count_eq_length]; simp [hv]
    obtain ⟨h1, h2⟩ := map_mergeLetters u v huv
    simp [h1, h2]
  · intro l _
    dsimp only
    rw [listInversions_eq_add l]

/-- **Proposition 1.7.1.** For the multiset `M = {1 ^ a_1, ..., m ^ a_m}` of cardinality
`n = a_1 + ⋯ + a_m`, `∑_{w ∈ S_M} q ^ inv(w) = (n; a_1, ..., a_m)`. -/
@[enumerative_combinatorics "prop_1_7_1"]
theorem sum_wordsOf_X_pow_numInversions {m : ℕ} (a : Fin m → ℕ) :
    ∑ w ∈ wordsOf a, (X : R[X]) ^ numInversions w = qMultinomial R a := by
  induction m with
  | zero =>
    have hw : wordsOf a = {fun i => i.elim0} := by
      ext w
      simp [wordsOf, eq_iff_true_of_subsingleton]
    have : IsEmpty (Fin (∑ i, a i)) := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]; infer_instance
    rw [hw, Finset.sum_singleton]
    simp [qMultinomial, numInversions, Finset.univ_eq_empty]
  | succ m ih =>
    rw [sum_wordsOf_eq_mul_tail, sum_wordsOf_pair, ih, qMultinomial, Fin.sum_univ_succ]
    rfl

/-- The q-binomial theorem (1.87):
`∏_{i=0}^{j-1} (1 + x q ^ i) = ∑_{k=0}^{j} x ^ k q ^ (k choose 2) (j k)`,
as polynomials in `x` over `R[q]`. -/
@[enumerative_combinatorics "lem_1_8_p74_q_binomial_thm"]
theorem prod_one_add_X_mul_X_pow (j : ℕ) :
    ∏ i ∈ range j, (1 + (X : R[X][X]) * C ((X : R[X]) ^ i)) =
      ∑ k ∈ range (j + 1), (X : R[X][X]) ^ k * C ((X : R[X]) ^ k.choose 2 * qBinom R j k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, ih, sum_range_succ' _ (j + 1)]
    have h1 : ∀ k ∈ range (j + 1),
        (X : R[X][X]) ^ (k + 1) * C ((X : R[X]) ^ (k + 1).choose 2 * qBinom R (j + 1) (k + 1)) =
          X ^ (k + 1) * C (X ^ (k + 1).choose 2 * qBinom R j (k + 1)) +
            X ^ k * C (X ^ k.choose 2 * qBinom R j k) * (X * C (X ^ j)) := by
      intro k hk
      have hk : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [qBinom_succ_succ, mul_add, C_add, mul_add]
      congr 1
      have hc : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
      rw [hc, show (X : R[X]) ^ j = X ^ k * X ^ (j - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
      simp only [map_mul, map_pow, pow_add, pow_succ]
      ring
    rw [sum_congr rfl h1, sum_add_distrib, ← sum_mul]
    have h2 : ∑ k ∈ range (j + 1 + 1),
        (X : R[X][X]) ^ k * C ((X : R[X]) ^ k.choose 2 * qBinom R j k) =
          ∑ k ∈ range (j + 1), (X : R[X][X]) ^ k * C ((X : R[X]) ^ k.choose 2 * qBinom R j k) := by
      rw [sum_range_succ _ (j + 1), qBinom_eq_zero_of_lt R (Nat.lt_succ_self j)]
      simp
    rw [sum_range_succ', qBinom_zero_right] at h2
    rw [qBinom_zero_right, add_right_comm, h2]
    ring

end EnumerativeCombinatorics
