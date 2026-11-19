/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Inversions

The inversion table `I(w)` and the code `code(w) = I(w⁻¹)` of a permutation, from Section 1.3 of
Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 35-37): the inversion table is a bijection
from `S_n` onto `T_n = [0, n-1] × [0, n-2] × ⋯ × [0, 0]` (Proposition 1.3.12), the number of
inversions is the sum of the entries of the inversion table, the distribution of `inv` over `S_n`
is the q-factorial `(n)!` (Corollary 1.3.13), and `inv(w) = inv(w⁻¹)` (Proposition 1.3.14).

Values and positions are 0-indexed: the book's letter `i + 1` is `i : Fin n`, and the bound
`a_{i+1} ≤ n - (i + 1)` of `T_n` reads `a i < n - i`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {n : ℕ}

/-- The code of a permutation: `code(w) = I(w⁻¹)`. -/
def permCode (w : Equiv.Perm (Fin n)) : Fin n → ℕ := inversionTable w⁻¹

/-- The `i`-th entry of the code of `w` is the number of positions `j` to the right of `i` with
`w j < w i`. -/
@[enumerative_combinatorics "lem_1_3_p36_code_eq"]
theorem permCode_apply (w : Equiv.Perm (Fin n)) (i : Fin n) :
    permCode w i = (univ.filter fun j : Fin n => i < j ∧ w j < w i).card := by
  simp [permCode, inversionTable, Equiv.Perm.inv_def]

/-- The inversion table of `w` is the code of `w⁻¹`. -/
theorem inversionTable_eq_permCode_inv (w : Equiv.Perm (Fin n)) :
    inversionTable w = permCode w⁻¹ := by
  simp [permCode]

/-- The entries of the inversion table lie in the required ranges. -/
theorem inversionTable_mem_inversionTables (w : Equiv.Perm (Fin n)) :
    inversionTable w ∈ inversionTables n := by
  rw [inversionTables, Fintype.mem_piFinset]
  intro i
  rw [mem_range]
  calc inversionTable w i ≤ (Ioi i).card := by
        apply card_le_card
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        simpa using hj.1
    _ = n - 1 - i := Fin.card_Ioi i
    _ < n - i := by omega

/-- If two permutations agree before position `i` and `u i < v i`, then the code of `u` at `i`
is smaller than the code of `v` at `i`. -/
theorem permCode_lt_of_lt {u v : Equiv.Perm (Fin n)} {i : Fin n}
    (h : ∀ j < i, u j = v j) (hlt : u i < v i) : permCode u i < permCode v i := by
  rw [permCode_apply, permCode_apply]
  -- `j ↦ v⁻¹ (u j)` sends the left set strictly into the right one.
  set e : Fin n ↪ Fin n := (u.trans v.symm).toEmbedding
  have he : ∀ j, e j = v.symm (u j) := fun _ => rfl
  -- positions `j ≥ i` are sent to positions `> i`, unless `j = i`
  have hpos : ∀ j, i ≤ j → u j ≤ u i → i < v.symm (u j) := by
    intro j hij hj
    by_contra hk
    rcases (not_lt.mp hk).lt_or_eq with hk | hk
    · have := h _ hk
      rw [Equiv.apply_symm_apply] at this
      have := u.injective this
      exact absurd hij (not_le.mpr (this ▸ hk))
    · have : v i = u j := by rw [← hk, Equiv.apply_symm_apply]
      omega
  rw [← card_map e]
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨v.symm (u i), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
      exact ⟨hpos i le_rfl le_rfl, hlt⟩
    · simp only [mem_map, mem_filter, mem_univ, true_and, he, not_exists, not_and]
      intro j hij hj
      obtain rfl := u.injective (v.symm.injective hj)
      exact lt_irrefl _ hij.1
  · intro k hk
    simp only [mem_map, mem_filter, mem_univ, true_and, he] at hk ⊢
    obtain ⟨j, ⟨hij, hj⟩, rfl⟩ := hk
    rw [Equiv.apply_symm_apply]
    exact ⟨hpos j hij.le hj.le, hj.trans hlt⟩

/-- A permutation is determined by its code. -/
theorem permCode_injective : Function.Injective (permCode (n := n)) := by
  intro u v huv
  ext1 i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    rcases lt_trichotomy (u i) (v i) with hlt | heq | hgt
    · exact absurd (congrFun huv i) (permCode_lt_of_lt ih hlt).ne
    · exact heq
    · exact absurd (congrFun huv i)
        (permCode_lt_of_lt (fun j hj => (ih j hj).symm) hgt).ne'

/-- A permutation is determined by its inversion table. -/
theorem inversionTable_injective : Function.Injective (inversionTable (n := n)) := by
  intro u v huv
  rw [inversionTable_eq_permCode_inv, inversionTable_eq_permCode_inv] at huv
  exact inv_injective (permCode_injective huv)

/-- `T_n` has `n!` elements. -/
@[simp]
theorem card_inversionTables (n : ℕ) : (inversionTables n).card = n.factorial := by
  rw [inversionTables, Fintype.card_piFinset]
  simp only [card_range]
  rw [Fin.prod_univ_eq_prod_range (fun i => n - i), ← prod_range_add_one_eq_factorial,
    ← prod_range_reflect]
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  omega

/-- Proposition 1.3.12: the map `I : S_n → T_n` sending a permutation to its inversion table is
a bijection. -/
@[enumerative_combinatorics "prop_1_3_12"]
theorem bijOn_inversionTable (n : ℕ) :
    Set.BijOn (inversionTable (n := n)) Set.univ (inversionTables n : Set (Fin n → ℕ)) := by
  have himage : univ.image (inversionTable (n := n)) = inversionTables n := by
    refine eq_of_subset_of_card_le
      (image_subset_iff.2 fun w _ => inversionTable_mem_inversionTables w) ?_
    rw [card_image_of_injective _ inversionTable_injective, card_univ, Fintype.card_perm,
      Fintype.card_fin, card_inversionTables]
  refine ⟨fun w _ => inversionTable_mem_inversionTables w,
    inversionTable_injective.injOn, fun a ha => ?_⟩
  rw [mem_coe, ← himage] at ha
  obtain ⟨w, -, rfl⟩ := mem_image.mp ha
  exact ⟨w, Set.mem_univ _, rfl⟩

/-- Proposition 1.3.14: `inv(w) = inv(w⁻¹)`. -/
@[simp, enumerative_combinatorics "prop_1_3_14"]
theorem numInversions_inv (w : Equiv.Perm (Fin n)) : numInversions ⇑w⁻¹ = numInversions ⇑w := by
  unfold numInversions
  refine card_bij' (fun p _ => (w⁻¹ p.2, w⁻¹ p.1)) (fun p _ => (w p.2, w p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    simpa using hp.symm
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    simpa using hp.symm
  all_goals simp

/-- The number of inversions of a permutation is the sum of the entries of its inversion
table. -/
@[enumerative_combinatorics "lem_1_3_p36_inv_sum_table"]
theorem numInversions_eq_sum_inversionTable (w : Equiv.Perm (Fin n)) :
    numInversions ⇑w = ∑ i, inversionTable w i := by
  rw [← numInversions_inv, inversionTable_eq_permCode_inv]
  simp only [permCode_apply, numInversions, card_filter, Fintype.sum_prod_type]

/-- Corollary 1.3.13: `∑_{w ∈ S_n} q ^ inv(w) = (1 + q)(1 + q + q²)⋯(1 + q + ⋯ + q ^ (n - 1))`. -/
@[enumerative_combinatorics "cor_1_3_13"]
theorem sum_X_pow_numInversions (R : Type*) [CommSemiring R] (n : ℕ) :
    ∑ w : Equiv.Perm (Fin n), (X : R[X]) ^ numInversions ⇑w = qFactorial R n := by
  calc ∑ w : Equiv.Perm (Fin n), (X : R[X]) ^ numInversions ⇑w
      = ∑ w : Equiv.Perm (Fin n), ∏ i, (X : R[X]) ^ inversionTable w i := by
        simp only [numInversions_eq_sum_inversionTable, prod_pow_eq_pow_sum]
    _ = ∑ a ∈ inversionTables n, ∏ i, (X : R[X]) ^ a i :=
        sum_nbij _ (fun w _ => inversionTable_mem_inversionTables w)
          inversionTable_injective.injOn
          (by simpa using (bijOn_inversionTable n).surjOn) fun _ _ => rfl
    _ = ∏ i : Fin n, qNat R (n - i) := by
        rw [inversionTables, ← prod_univ_sum]
        rfl
    _ = qFactorial R n := by
        rw [Fin.prod_univ_eq_prod_range (fun i => qNat R (n - i)), qFactorial,
          ← prod_range_reflect]
        refine prod_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        congr 1
        omega

/-- The permutation `321` has inversion table `(2, 1, 0)`. -/
example : inversionTable (Equiv.swap (0 : Fin 3) 2) = ![2, 1, 0] := by decide

/-- The permutation `321` has code `(2, 1, 0)`. -/
example : permCode (Equiv.swap (0 : Fin 3) 2) = ![2, 1, 0] := by decide

/-- The permutation `231` has inversion table `(2, 0, 0)` and code `(1, 1, 0)`. -/
example : inversionTable (finRotate 3) = ![2, 0, 0] ∧ permCode (finRotate 3) = ![1, 1, 0] := by
  decide

example : ∀ w : Equiv.Perm (Fin 3), inversionTable w ∈ inversionTables 3 := by decide

example : (inversionTables 3).card = 6 := by decide

end EnumerativeCombinatorics
