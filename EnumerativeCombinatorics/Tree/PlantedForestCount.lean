/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Tree.PlantedForestDegree
public import EnumerativeCombinatorics.Tree.PlantedForestRecursion

/-!
# The numbers of planted forests (Proposition 5.3.2)

We compute the numbers of planted forests on `[n]`: with a prescribed root set `S`, with `k`
components, with one component (rooted trees), and in total (Proposition 5.3.2 of EC2, p. 25).

## Main results

* `numPlantedForestsWithRoots_eq`: `p_S(n) = #S * n ^ (n - #S - 1)`.
* `numPlantedForests_eq`: `p_k(n) = k * (n choose k) * n ^ (n - k - 1)`.
* `numPlantedForests_eq_choose_pred`: `p_k(n) = (n - 1 choose k - 1) * n ^ (n - k)`.
* `numRootedTrees_eq`: Cayley's formula `r(n) = n ^ (n - 1)`.
* `numAllPlantedForests_eq`: `p(n) = (n + 1) ^ (n - 1)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- `p_S(n)` is the value of the degree generating polynomial `F([n], S)` at `x = (1, …, 1)`. -/
theorem numPlantedForestsWithRoots_eq_eval {n : ℕ} (S : Finset (Fin n)) :
    (numPlantedForestsWithRoots n S : ℤ) = MvPolynomial.eval (fun _ => 1) (degreeGF (Fin n) S) := by
  simp [degreeGF, numPlantedForestsWithRoots, map_sum, map_prod]

/-- Proposition 5.3.2: `p_S(n) = k n^{n-k-1}` for `n ≥ 1` and `S ⊆ [n]` with `#S = k`, with an
integer exponent (`1` when `n = k`, `0` when `k = 0`) (EC2 p. 25). -/
@[enumerative_combinatorics "prop_5_3_2a"]
theorem numPlantedForestsWithRoots_eq {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n)) :
    (numPlantedForestsWithRoots n S : ℚ) = #S * (n : ℚ) ^ ((n : ℤ) - #S - 1) := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h := numPlantedForestsWithRoots_eq_eval S
  by_cases hS : S = univ
  · subst hS
    rw [degreeGF_univ, map_one] at h
    have h1 : numPlantedForestsWithRoots n univ = 1 := by exact_mod_cast h
    rw [h1, card_univ, Fintype.card_fin, sub_self, zero_sub, zpow_neg_one, Nat.cast_one,
      mul_inv_cancel₀ hn0]
  · rw [degreeGF_eq_of_ne_univ hS] at h
    simp only [map_mul, map_pow, map_sum, MvPolynomial.eval_X, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    have hlt : #S < n := by
      have := card_lt_card (ssubset_univ_iff.2 hS)
      simpa using this
    have h' : (numPlantedForestsWithRoots n S : ℚ) = (n : ℚ) ^ (n - #S - 1) * #S := by
      exact_mod_cast h
    rw [h', mul_comm]
    congr 1
    rw [← zpow_natCast]
    congr 1
    omega

/-- Proposition 5.3.2: `p_k(n) = k C(n, k) n^{n-k-1}` for `n ≥ 1`, with an integer exponent
(EC2 p. 25). -/
@[enumerative_combinatorics "prop_5_3_2b"]
theorem numPlantedForests_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (numPlantedForests k n : ℚ) = k * n.choose k * (n : ℚ) ^ ((n : ℤ) - k - 1) := by
  by_cases hkn : k ≤ n
  · obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (by simpa using hkn)
    rw [numPlantedForests_eq_choose_mul hS, Nat.cast_mul, numPlantedForestsWithRoots_eq hn, hS]
    ring
  · have h0 : numPlantedForests k n = 0 := by
      rw [numPlantedForests, card_eq_zero, filter_eq_empty_iff]
      intro σ _ h
      have := card_le_univ σ.roots
      simp only [Fintype.card_fin] at this
      omega
    rw [h0, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Proposition 5.3.2: `p_k(n) = C(n - 1, k - 1) n^{n-k}` for `n, k ≥ 1`, with an integer exponent
(EC2 p. 25). -/
@[enumerative_combinatorics "lem_5_3_p25_pk_choose_pred"]
theorem numPlantedForests_eq_choose_pred {n k : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) :
    (numPlantedForests k n : ℚ) = (n - 1).choose (k - 1) * (n : ℚ) ^ ((n : ℤ) - k) := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : (k : ℚ) * n.choose k = n * (n - 1).choose (k - 1) := by
    have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk] at this
    exact_mod_cast (by rw [mul_comm]; exact this.symm)
  rw [numPlantedForests_eq hn, hc, zpow_sub_one₀ hn0]
  field_simp

/-- Proposition 5.3.2: `r(n) = n^{n-1}` for `n ≥ 1` (EC2 p. 25). -/
@[enumerative_combinatorics "prop_5_3_2c"]
theorem numRootedTrees_eq {n : ℕ} (hn : 1 ≤ n) :
    numRootedTrees n = n ^ (n - 1) := by
  have h := numPlantedForests_eq_choose_pred hn le_rfl
  rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_one,
    show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast] at h
  exact_mod_cast h

/-- Proposition 5.3.2: `p(n) = (n + 1)^{n-1}`, with an integer exponent (`p(0) = 1`)
(EC2 p. 25). -/
@[enumerative_combinatorics "prop_5_3_2e"]
theorem numAllPlantedForests_eq (n : ℕ) :
    (numAllPlantedForests n : ℚ) = ((n : ℚ) + 1) ^ ((n : ℤ) - 1) := by
  have h0 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h1 := numRootedTrees_eq_mul (n := n + 1) (by omega)
  rw [numRootedTrees_eq (by omega), Nat.add_sub_cancel] at h1
  have h2 : ((n : ℚ) + 1) ^ n = (n + 1) * numAllPlantedForests n := by exact_mod_cast h1
  have h3 : ((n : ℚ) + 1) ^ n = (n + 1) * ((n : ℚ) + 1) ^ ((n : ℤ) - 1) := by
    rw [zpow_sub_one₀ h0, ← zpow_natCast]
    field_simp
  exact (mul_left_cancel₀ h0 (h2.symm.trans h3))

end EnumerativeCombinatorics
