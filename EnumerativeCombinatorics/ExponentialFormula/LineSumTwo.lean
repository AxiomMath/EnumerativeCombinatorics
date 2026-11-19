/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.ExponentialFormula.LineSumIrreducible
public import EnumerativeCombinatorics.ExponentialFormula.PermutationFormula
public import EnumerativeCombinatorics.Polyhedral.MagicSquare

/-!
# Matrices with line sums two

The matrices of `𝓜(n, 2)` as sums of two permutation matrices, their components and
irreducibility, the count `2 f₂(n) = (n - 1)! n!` of irreducible ones (pp. 52-53), and the
generating functions of Proposition 5.5.10 and Corollary 5.5.11 of Stanley, *Enumerative
Combinatorics* Vol. 2.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries

/-! ### Matrices with line sums two -/

section LineSumTwo

variable {n : ℕ}

/-- The sum of row `i` of `P_σ` over the columns in `T` is `1` if `σ i ∈ T` and `0` otherwise. -/
theorem sum_permMatrix_apply_right (σ : Equiv.Perm (Fin n)) (i : Fin n) (T : Finset (Fin n)) :
    ∑ j ∈ T, σ.permMatrix ℕ i j = if σ i ∈ T then 1 else 0 := by
  simp only [permMatrix_nat_apply, Finset.sum_ite_eq]

/-- The sum of column `j` of `P_σ` over the rows in `S` is `1` if `σ⁻¹ j ∈ S` and `0` otherwise. -/
theorem sum_permMatrix_apply_left (σ : Equiv.Perm (Fin n)) (j : Fin n) (S : Finset (Fin n)) :
    ∑ i ∈ S, σ.permMatrix ℕ i j = if σ.symm j ∈ S then 1 else 0 := by
  simp only [permMatrix_nat_apply, ← Equiv.eq_symm_apply, Finset.sum_ite_eq']

/-- A magic square of line sum one that is positive along `τ` is the permutation matrix of `τ`. -/
theorem eq_permMatrix_of_isMagicSquare_one {B : Matrix (Fin n) (Fin n) ℕ}
    (hB : IsMagicSquare 1 B) {τ : Equiv.Perm (Fin n)} (hτ : ∀ i, 1 ≤ B i (τ i)) :
    B = τ.permMatrix ℕ := by
  ext i j
  rw [permMatrix_nat_apply]
  have hsum := hB.1 i
  rw [← Finset.add_sum_erase _ _ (mem_univ (τ i))] at hsum
  have h1 := hτ i
  split_ifs with h
  · subst h
    omega
  · have : B i j ≤ ∑ k ∈ univ.erase (τ i), B i k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨Ne.symm h, mem_univ _⟩)
    omega

/-- Every `A ∈ 𝓜(n, 2)` is a sum `P_σ + P_τ` of two permutation matrices (p. 52). -/
@[enumerative_combinatorics "lem_5_5_p52_two_perm_sum"]
theorem exists_eq_permMatrix_add_permMatrix_of_mem_lineSumMatrices
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : A ∈ lineSumMatrices n 2) :
    ∃ σ τ : Equiv.Perm (Fin n), A = σ.permMatrix ℕ + τ.permMatrix ℕ := by
  classical
  have hA' : IsMagicSquare 2 A := (mem_filter.1 hA).2
  obtain ⟨σ, hσ⟩ := exists_perm_one_le_of_isMagicSquare (by norm_num) hA'
  have hB := hA'.sub (isMagicSquare_permMatrix σ) (permMatrix_le_of_one_le hσ)
  obtain ⟨τ, hτ⟩ := exists_perm_one_le_of_isMagicSquare le_rfl hB
  refine ⟨σ, τ, ?_⟩
  rw [← eq_permMatrix_of_isMagicSquare_one hB hτ]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply]
  have := permMatrix_le_of_one_le hσ i j
  omega

/-- The sum of the indicators of `p` and `q` equals `2` if and only if `p ∧ q`. -/
theorem ite_add_ite_eq_two_iff {p q : Prop} [Decidable p] [Decidable q] :
    ((if p then 1 else 0) + (if q then 1 else 0) : ℕ) = 2 ↔ p ∧ q := by
  split_ifs <;> simp_all

/-- `(S, T)` is a component of `P_σ + P_τ` for the line sum `2` if and only if `S` is nonempty
and `σ(S) = T = τ(S)` (p. 52). -/
@[enumerative_combinatorics "lem_5_5_p52_perm_sum_component"]
theorem isLineSumComponent_permMatrix_add_permMatrix_iff (σ τ : Equiv.Perm (Fin n))
    (S T : Finset (Fin n)) :
    IsLineSumComponent 2 (σ.permMatrix ℕ + τ.permMatrix ℕ) S T ↔
      S.Nonempty ∧ S.image σ = T ∧ S.image τ = T := by
  have hrow : ∀ i (T : Finset (Fin n)), ∑ j ∈ T, (σ.permMatrix ℕ + τ.permMatrix ℕ) i j =
      (if σ i ∈ T then 1 else 0) + (if τ i ∈ T then 1 else 0) := by
    intro i T
    simp only [Matrix.add_apply, Finset.sum_add_distrib, sum_permMatrix_apply_right]
  have hcol : ∀ j (S : Finset (Fin n)), ∑ i ∈ S, (σ.permMatrix ℕ + τ.permMatrix ℕ) i j =
      (if σ.symm j ∈ S then 1 else 0) + (if τ.symm j ∈ S then 1 else 0) := by
    intro j S
    simp only [Matrix.add_apply, Finset.sum_add_distrib, sum_permMatrix_apply_left]
  unfold IsLineSumComponent
  simp only [hrow, hcol, ite_add_ite_eq_two_iff]
  constructor
  · rintro ⟨hS, -, hST, hr, -⟩
    have key : ∀ e : Equiv.Perm (Fin n), (∀ i ∈ S, e i ∈ T) → S.image e = T := fun e he =>
      eq_of_subset_of_card_le (image_subset_iff.2 he)
        (by rw [card_image_of_injective _ e.injective]; omega)
    exact ⟨hS, key σ fun i hi => (hr i hi).1, key τ fun i hi => (hr i hi).2⟩
  · rintro ⟨hS, rfl, hτS⟩
    refine ⟨hS, hS.image _, (card_image_of_injective _ σ.injective).symm,
      fun i hi => ⟨mem_image_of_mem _ hi, hτS ▸ mem_image_of_mem _ hi⟩, fun j hj => ⟨?_, ?_⟩⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
      simpa using hi
    · rw [← hτS] at hj
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
      simpa using hi

/-- A set `S` is invariant under `σ⁻¹τ` if and only if `τ(S) = σ(S)`. -/
theorem image_inv_mul_eq_self_iff (σ τ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    S.image ⇑(σ⁻¹ * τ) = S ↔ S.image τ = S.image σ := by
  rw [Equiv.Perm.coe_mul, ← Finset.image_image]
  constructor
  · intro h
    calc S.image τ = ((S.image τ).image ⇑σ⁻¹).image σ := by
          rw [Finset.image_image]
          simp [Function.comp_def]
      _ = S.image σ := by rw [h]
  · intro h
    rw [h, Finset.image_image]
    simp [Function.comp_def]

/-- A predicate preserved by `ρ` and holding at `i` holds at `ρᵏ(i)` for every `k`. -/
theorem pow_apply_of_forall {ρ : Equiv.Perm (Fin n)} {p : Fin n → Prop}
    (h : ∀ i, p i → p (ρ i)) {i : Fin n} (hi : p i) (k : ℕ) : p ((ρ ^ k) i) := by
  induction k with
  | zero => simpa using hi
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact h _ ih

/-- For `n ≥ 1`, `P_σ + P_τ` is irreducible for the line sum `2` if and only if every `j` is
`(σ⁻¹τ)ᵏ(i)` for some `k`, for all `i, j` (p. 52). -/
@[enumerative_combinatorics "lem_5_5_p52_perm_sum_irreducible"]
theorem isIrreducibleComponent_permMatrix_add_permMatrix_iff (hn : 0 < n)
    (σ τ : Equiv.Perm (Fin n)) :
    IsIrreducibleComponent 2 (σ.permMatrix ℕ + τ.permMatrix ℕ) univ univ ↔
      ∀ i j : Fin n, ∃ k : ℕ, ((σ⁻¹ * τ) ^ k) i = j := by
  have huniv : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  have hσu : univ.image σ = univ := image_univ_of_surjective σ.surjective
  have hτu : univ.image τ = univ := image_univ_of_surjective τ.surjective
  simp only [IsIrreducibleComponent, isLineSumComponent_permMatrix_add_permMatrix_iff,
    subset_univ, forall_const]
  constructor
  · rintro ⟨-, h⟩ i j
    classical
    let S : Finset (Fin n) := univ.filter fun j => ∃ k, ((σ⁻¹ * τ) ^ k) i = j
    have hSρ : S.image ⇑(σ⁻¹ * τ) ⊆ S := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨k, hk⟩ := (mem_filter.1 hy).2
      exact mem_filter.2 ⟨mem_univ _, k + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hk]⟩
    have hS : S.image ⇑(σ⁻¹ * τ) = S :=
      eq_of_subset_of_card_le hSρ (card_image_of_injective _ (Equiv.injective _)).ge
    have hSne : S.Nonempty := ⟨i, mem_filter.2 ⟨mem_univ _, 0, by simp⟩⟩
    have hSu := (h S (S.image σ) ⟨hSne, rfl, (image_inv_mul_eq_self_iff σ τ S).1 hS⟩).1
    have hj : j ∈ S := hSu ▸ mem_univ j
    exact (mem_filter.1 hj).2
  · intro h
    refine ⟨⟨huniv, hσu, hτu⟩, ?_⟩
    rintro S' T' ⟨hS', rfl, hτS'⟩
    have hinv : S'.image ⇑(σ⁻¹ * τ) = S' := (image_inv_mul_eq_self_iff σ τ S').2 hτS'
    obtain ⟨i, hi⟩ := hS'
    have hS'u : S' = univ := eq_univ_of_forall fun j => by
      obtain ⟨k, rfl⟩ := h i j
      exact pow_apply_of_forall (p := (· ∈ S'))
        (fun x hx => hinv ▸ mem_image_of_mem _ hx) hi k
    subst hS'u
    exact ⟨rfl, hσu⟩

/-- If every `j` is `(σ⁻¹τ)ᵏ(i)` and `n ≥ 2`, then `σ` and `τ` differ everywhere. -/
theorem apply_ne_apply_of_forall_exists_pow_apply_eq (hn : 2 ≤ n) {σ τ : Equiv.Perm (Fin n)}
    (h : ∀ i j : Fin n, ∃ k : ℕ, ((σ⁻¹ * τ) ^ k) i = j) (i : Fin n) : σ i ≠ τ i := by
  intro hi
  have hfix : (σ⁻¹ * τ) i = i := by
    rw [Equiv.Perm.mul_apply, ← hi, Equiv.Perm.inv_eq_iff_eq]
  have hall : ∀ j, j = i := by
    intro j
    obtain ⟨k, rfl⟩ := h i j
    exact pow_apply_of_forall (p := fun x => x = i) (fun x hx => by rwa [hx]) rfl k
  have : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := (hall _).trans (hall _).symm
  simp [Fin.ext_iff] at this

/-- If every `j` is `ρᵏ(i)` for some `k`, for all `i, j`, then the same holds for `ρ⁻¹`. -/
theorem forall_exists_pow_inv_apply_eq {ρ : Equiv.Perm (Fin n)}
    (h : ∀ i j : Fin n, ∃ k : ℕ, (ρ ^ k) i = j) : ∀ i j : Fin n, ∃ k : ℕ, (ρ⁻¹ ^ k) i = j := by
  intro i j
  obtain ⟨k, hk⟩ := h j i
  exact ⟨k, by rw [inv_pow, Equiv.Perm.inv_eq_iff_eq, hk]⟩

/-- If `a ≠ b` and the indicator sums `[a = ·] + [b = ·]` and `[c = ·] + [d = ·]` agree, then
`(c, d)` is `(a, b)` or `(b, a)`. -/
theorem eq_and_eq_or_eq_and_eq_of_ite_add_ite {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b)
    (h : ∀ j, ((if a = j then 1 else 0) + (if b = j then 1 else 0) : ℕ) =
      (if c = j then 1 else 0) + (if d = j then 1 else 0)) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have h1 := h c
  have h2 := h d
  split_ifs at h1 h2 <;> first | omega | (subst_vars; simp_all)

/-- For `n ≥ 2`, if every `j` is `(σ⁻¹τ)ᵏ(i)` for some `k` and `P_σ + P_τ = P_σ' + P_τ'`, then
`(σ', τ')` is `(σ, τ)` or `(τ, σ)` (p. 53). -/
@[enumerative_combinatorics "lem_5_5_p53_perm_sum_unique"]
theorem eq_and_eq_or_eq_and_eq_of_permMatrix_add_permMatrix_eq (hn : 2 ≤ n)
    {σ τ σ' τ' : Equiv.Perm (Fin n)} (h : ∀ i j : Fin n, ∃ k : ℕ, ((σ⁻¹ * τ) ^ k) i = j)
    (hP : σ.permMatrix ℕ + τ.permMatrix ℕ = σ'.permMatrix ℕ + τ'.permMatrix ℕ) :
    (σ' = σ ∧ τ' = τ) ∨ (σ' = τ ∧ τ' = σ) := by
  have hne := apply_ne_apply_of_forall_exists_pow_apply_eq hn h
  set ρ := σ⁻¹ * τ with hρ
  have hentry : ∀ i j, (if σ i = j then 1 else 0) + (if τ i = j then 1 else 0) =
      ((if σ' i = j then 1 else 0) + (if τ' i = j then 1 else 0) : ℕ) := fun i j => by
    simpa only [Matrix.add_apply, permMatrix_nat_apply] using congrFun (congrFun hP i) j
  have hcase : ∀ i, (σ' i = σ i ∧ τ' i = τ i) ∨ (σ' i = τ i ∧ τ' i = σ i) := fun i =>
    eq_and_eq_or_eq_and_eq_of_ite_add_ite (hne i) (hentry i)
  have hσρ : ∀ i, σ (ρ i) = τ i := fun i => by simp [hρ]
  have hD : ∀ i, σ' i = σ i → σ' (ρ i) = σ (ρ i) := by
    intro i hi
    rcases hcase i with ⟨-, hτi⟩ | ⟨h1, -⟩
    · rcases hcase (ρ i) with ⟨h2, -⟩ | ⟨-, h2⟩
      · exact h2
      · have hfix : ρ i = i := τ'.injective (by rw [h2, hσρ, hτi])
        exact absurd (by simpa [hfix] using hσρ i) (hne i)
    · exact absurd (hi.symm.trans h1) (hne i)
  have hDc : ∀ i, σ' i ≠ σ i → σ' (ρ i) ≠ σ (ρ i) := by
    intro i hi
    rcases hcase i with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd h1 hi
    · intro h2
      have hfix : ρ i = i := σ'.injective (by rw [h2, hσρ, h1])
      exact hne i (by simpa [hfix] using hσρ i)
  let i₀ : Fin n := ⟨0, by omega⟩
  by_cases h0 : σ' i₀ = σ i₀
  · left
    have hall : ∀ j, σ' j = σ j := fun j => by
      obtain ⟨k, rfl⟩ := h i₀ j
      exact pow_apply_of_forall (p := fun x => σ' x = σ x) hD h0 k
    refine ⟨Equiv.ext hall, Equiv.ext fun j => ?_⟩
    rcases hcase j with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd ((hall j).symm.trans h1) (hne j)
  · right
    have hall : ∀ j, σ' j ≠ σ j := fun j => by
      obtain ⟨k, rfl⟩ := h i₀ j
      exact pow_apply_of_forall (p := fun x => σ' x ≠ σ x) hDc h0 k
    refine ⟨Equiv.ext fun j => ?_, Equiv.ext fun j => ?_⟩ <;> rcases hcase j with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact absurd h1 (hall j)
    · exact h1
    · exact absurd h1 (hall j)
    · exact h2

/-- The sum `P_σ + P_τ` of two permutation matrices lies in `𝓜(n, 2)`. -/
theorem permMatrix_add_permMatrix_mem_lineSumMatrices (σ τ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℕ + τ.permMatrix ℕ ∈ lineSumMatrices n 2 := by
  classical
  refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => ?_, ?_, ?_⟩
  · simp only [Matrix.add_apply, permMatrix_nat_apply, mem_range]
    split_ifs <;> omega
  · intro i
    simp only [Matrix.add_apply, Finset.sum_add_distrib, sum_permMatrix_apply_right,
      if_pos (mem_univ _)]
  · intro j
    simp only [Matrix.add_apply, Finset.sum_add_distrib, sum_permMatrix_apply_left,
      if_pos (mem_univ _)]

open Classical in
/-- For `n ≥ 2`, the number `f₂(n)` of irreducible `A ∈ 𝓜(n, 2)` satisfies
`2 f₂(n) = (n - 1)! n!` (pp. 52-53). -/
@[enumerative_combinatorics "lem_5_5_p53_f_two"]
theorem two_mul_numIrreducible_two (hn : 2 ≤ n) :
    2 * numIrreducible n 2 = (n - 1).factorial * n.factorial := by
  have hn0 : 0 < n := by omega
  set P : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    univ.filter fun p => ∀ i j : Fin n, ∃ k : ℕ, ((p.1⁻¹ * p.2) ^ k) i = j with hPdef
  set T : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun ρ => ∀ i j : Fin n, ∃ k : ℕ, (ρ ^ k) i = j with hTdef
  set I := (lineSumMatrices n 2).filter fun A => IsIrreducibleComponent 2 A univ univ with hIdef
  have hcardP : #P = n.factorial * (n - 1).factorial := by
    have : #((univ : Finset (Equiv.Perm (Fin n))) ×ˢ T) = n.factorial * (n - 1).factorial := by
      rw [card_product, card_univ, Fintype.card_perm, Fintype.card_fin,
        card_perm_forall_exists_pow_apply_eq hn0]
    rw [← this]
    exact card_nbij' (fun p => (p.1, p.1⁻¹ * p.2)) (fun p => (p.1, p.1 * p.2))
      (fun p hp => by simpa [hPdef, hTdef] using hp) (fun p hp => by simpa [hPdef, hTdef] using hp)
      (fun p _ => by simp) (fun p _ => by simp)
  have hmaps : ∀ p ∈ P, p.1.permMatrix ℕ + p.2.permMatrix ℕ ∈ I := fun p hp =>
    mem_filter.2 ⟨permMatrix_add_permMatrix_mem_lineSumMatrices _ _,
      (isIrreducibleComponent_permMatrix_add_permMatrix_iff hn0 _ _).2 (mem_filter.1 hp).2⟩
  have hfib : ∀ A ∈ I, #(P.filter fun p => p.1.permMatrix ℕ + p.2.permMatrix ℕ = A) = 2 := by
    intro A hA
    obtain ⟨hAL, hAirr⟩ := mem_filter.1 hA
    obtain ⟨σ, τ, rfl⟩ := exists_eq_permMatrix_add_permMatrix_of_mem_lineSumMatrices hAL
    have htr := (isIrreducibleComponent_permMatrix_add_permMatrix_iff hn0 σ τ).1 hAirr
    have htr' : ∀ i j : Fin n, ∃ k : ℕ, ((τ⁻¹ * σ) ^ k) i = j := by
      rw [show τ⁻¹ * σ = (σ⁻¹ * τ)⁻¹ by simp [mul_inv_rev]]
      exact forall_exists_pow_inv_apply_eq htr
    have hστ : σ ≠ τ := fun h =>
      apply_ne_apply_of_forall_exists_pow_apply_eq hn htr ⟨0, hn0⟩ (by rw [h])
    have : (P.filter fun p => p.1.permMatrix ℕ + p.2.permMatrix ℕ =
        σ.permMatrix ℕ + τ.permMatrix ℕ) = {(σ, τ), (τ, σ)} := by
      ext ⟨σ', τ'⟩
      simp only [mem_filter, hPdef, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨-, hP⟩
        exact eq_and_eq_or_eq_and_eq_of_permMatrix_add_permMatrix_eq hn htr hP.symm
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨htr, rfl⟩
        · exact ⟨htr', add_comm _ _⟩
    rw [this, card_pair]
    simp [hστ]
  have key := card_eq_sum_card_fiberwise hmaps
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, hcardP] at key
  change 2 * #I = _
  rw [mul_comm (n - 1).factorial, key, mul_comm]

/-- For `n ≥ 2`, `f₂(n) / n!² = 1 / (2n)` (p. 53). -/
theorem inv_factorial_sq_mul_numIrreducible_two (hn : 2 ≤ n) :
    ((n.factorial : ℚ) ^ 2)⁻¹ * (numIrreducible n 2 : ℚ) = 1 / 2 * (n : ℚ)⁻¹ := by
  have h : (2 : ℚ) * numIrreducible n 2 = (n - 1).factorial * n.factorial := by
    exact_mod_cast two_mul_numIrreducible_two hn
  have hf : (n : ℚ) * (n - 1).factorial = n.factorial := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : n ≠ 0)
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hf0 : ((n - 1).factorial : ℚ) ≠ 0 := by positivity
  have hf2 : (numIrreducible n 2 : ℚ) = (n - 1).factorial * n.factorial / 2 := by
    linarith
  rw [hf2, ← hf]
  field_simp

end LineSumTwo

/-! ### The generating functions for line sum two -/

/-- Proposition 5.5.10, equation (5.80): in `ℚ[t₁, t₂, …][[x]]`,
`∑_n ∑_a h₂(a) t₁^{a₁} ⋯ tₙ^{aₙ} xⁿ / n!² = exp(t₁ x + ½ ∑_{n ≥ 2} tₙ xⁿ / n)`. -/
@[enumerative_combinatorics "prop_5_5_10"]
theorem sqFactorialSeries_numByIrreducibleType_two :
    sqFactorialSeries (fun n => ∑ a ∈ Fintype.piFinset (fun _ : Fin n => range (n + 1)),
        (numByIrreducibleType n 2 a : MvPolynomial ℕ ℚ) *
          ∏ i : Fin n, MvPolynomial.X (i.1 + 1) ^ a i) =
      (exp (MvPolynomial ℕ ℚ)).subst
        ((MvPolynomial.X 1 : MvPolynomial ℕ ℚ) • (X : PowerSeries (MvPolynomial ℕ ℚ)) +
          (1 / 2 : ℚ) •
          cycleSeries fun n => if 2 ≤ n then (MvPolynomial.X n : MvPolynomial ℕ ℚ) else 0) := by
  rw [sqFactorialSeries_numByIrreducibleType_eq_exp (by norm_num : 0 < 2)]
  congr 1
  refine PowerSeries.ext fun m => ?_
  rcases m with _ | _ | m
  · simp [sqFactorialSeries, cycleSeries]
  · simp [sqFactorialSeries, cycleSeries, numIrreducible_one]
  · have h := inv_factorial_sq_mul_numIrreducible_two (n := m + 1 + 1) (by omega)
    simp only [sqFactorialSeries, MvPolynomial.algebraMap_eq, mul_ite, mul_zero, coeff_mk,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, and_self, ↓reduceIte, one_div, cycleSeries,
      map_add, map_smul, coeff_X, Nat.add_eq_right, smul_eq_mul, LinearMap.map_smul_of_tower,
      le_add_iff_nonneg_left, zero_le, Nat.cast_add, Nat.cast_one, zero_add]
    rw [← map_natCast (MvPolynomial.C (σ := ℕ)) (numIrreducible _ 2), ← mul_assoc, ← map_mul, h,
      MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
    congr 2
    push_cast
    ring

/-- Corollary 5.5.11, first identity of (5.81): `∑ H(n, 2) xⁿ / n!² = (1 - x)^{-1/2} e^{x/2}`. -/
@[enumerative_combinatorics "cor_5_5_11a"]
theorem sqFactorialSeries_magicCount_two :
    sqFactorialSeries (fun n => (magicCount n 2 : ℚ)) =
      binomialPow (-1 / 2 : ℚ) (-X : PowerSeries ℚ) * rescale (1 / 2 : ℚ) (exp ℚ) := by
  rw [sqFactorialSeries_magicCount_eq_exp (by norm_num : 0 < 2), binomialPow_neg_X_mul_rescale_exp]
  congr 1
  ext m
  rcases m with _ | _ | m
  · simp [sqFactorialSeries, cycleSeries]
  · simp [sqFactorialSeries, cycleSeries, numIrreducible_one]
    norm_num
  · have h := inv_factorial_sq_mul_numIrreducible_two (n := m + 1 + 1) (by omega)
    simp only [sqFactorialSeries, Algebra.algebraMap_self, map_inv₀, eq_ratCast, Rat.cast_pow,
      Rat.cast_natCast, mul_ite, mul_zero, coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      and_self, ↓reduceIte, one_div, cycleSeries, map_natCast, mul_one, map_add, map_smul, coeff_X,
      Nat.add_eq_right, smul_eq_mul, Nat.cast_add, Nat.cast_one, zero_add]
    rw [h]
    push_cast
    ring

/-- Corollary 5.5.11, second identity of (5.81): `∑ H*(n, 2) xⁿ / n!² = (1 - x)^{-1/2} e^{-x/2}`,
where `H*(n, 2)` counts the `A ∈ 𝓜(n, 2)` with no entry `2`. -/
@[enumerative_combinatorics "cor_5_5_11b"]
theorem sqFactorialSeries_numLineSumNoEntryEq_two :
    sqFactorialSeries (fun n => (numLineSumNoEntryEq n 2 : ℚ)) =
      binomialPow (-1 / 2 : ℚ) (-X : PowerSeries ℚ) * rescale (-1 / 2 : ℚ) (exp ℚ) := by
  rw [sqFactorialSeries_numLineSumNoEntryEq_eq_exp (by norm_num : 0 < 2),
    binomialPow_neg_X_mul_rescale_exp]
  congr 1
  ext m
  rcases m with _ | _ | m
  · simp [sqFactorialSeries, cycleSeries]
  · simp [sqFactorialSeries, cycleSeries]
    norm_num
  · have h := inv_factorial_sq_mul_numIrreducible_two (n := m + 1 + 1) (by omega)
    simp only [sqFactorialSeries, Algebra.algebraMap_self, map_inv₀, eq_ratCast, Rat.cast_pow,
      Rat.cast_natCast, Order.lt_two_iff, mul_ite, mul_zero, coeff_mk, add_le_iff_nonpos_left,
      nonpos_iff_eq_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, one_div,
      cycleSeries, map_natCast, mul_one, map_add, map_smul, coeff_X, Nat.add_eq_right,
      smul_eq_mul, Nat.cast_add, Nat.cast_one, zero_add]
    rw [h]
    push_cast
    ring

end EnumerativeCombinatorics
