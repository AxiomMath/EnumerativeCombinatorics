/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Magic squares (Section 4.6.1)

## Section 4.6: definitions

The objects of Section 4.6 of Stanley, *Enumerative Combinatorics* Vol. 1 that the main results
are not stated in: the counting functions `H̄_n(r)` and `S̄_n(r)` of magic squares with positive
entries (Section 4.6.1), and the Birkhoff polytope `Ω_n` with its symmetric part `Σ_n`
(Example 4.6.16). Magic squares, `H_n(r)`, `S_n(r)`, the monoids of `ℕ`-matrices with equal line
sums (Section 4.6.1), rational and integral polytopes in `ℝ^ι`, their dimension, the lattice-point
counts `i(P,n)` and `ī(P,n)`, the monoid `E_P`, the denominator `den α`, the Ehrhart series
`F(P,λ)` with its denominator `∏_{α ∈ V}(1 - λ^{den α})`, and the relative volume `ν(P)` through
a lattice chart (Section 4.6.2) are in `EnumerativeCombinatorics.Definitions`.

## Magic squares

Section 4.6.1 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 561-565): the finiteness of the
set of `n × n` magic squares of line sum `r`, the completely fundamental elements of the monoid of
`ℕ`-matrices with equal line sums (Lemma 4.6.1) and of its symmetric part (Lemma 4.6.3), and the
reduction of the counts `H̄_n(r)` and `S̄_n(r)` of magic squares with positive entries to
`H_n(r - n)` and `S_n(r - n)` by subtracting the all-ones matrix.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-! ### Magic squares (Section 4.6.1) -/

section MagicSquares

/-- `H̄_n(r)`, the number of `n × n` magic squares of line sum `r` with all entries positive
(p. 562). -/
@[enumerative_combinatorics "def_4_6_p562_positive_magic"]
noncomputable def posMagicCount (n r : ℕ) : ℕ :=
  {A : Matrix (Fin n) (Fin n) ℕ | IsMagicSquare r A ∧ ∀ i j, 0 < A i j}.ncard

/-- `S̄_n(r)`, the number of symmetric `n × n` magic squares of line sum `r` with all entries
positive (p. 565, proof of Proposition 4.6.4). -/
@[enumerative_combinatorics "def_4_6_p565_sym_positive_magic"]
noncomputable def symPosMagicCount (n r : ℕ) : ℕ :=
  {A : Matrix (Fin n) (Fin n) ℕ | A.IsSymm ∧ IsMagicSquare r A ∧ ∀ i j, 0 < A i j}.ncard

end MagicSquares

/-! ### The Birkhoff polytope (Example 4.6.16) -/

section Birkhoff

/-- The Birkhoff polytope `Ω_n ⊆ ℝ^{n × n}` of doubly stochastic matrices, as a set of points of
`ℝ^{[n] × [n]}` (p. 571; Mathlib's `doublyStochastic`). -/
@[enumerative_combinatorics "def_4_6_p571_birkhoff_polytope"]
def birkhoffPolytope (n : ℕ) : Set (Fin n × Fin n → ℝ) :=
  {x | Matrix.of (fun i j => x (i, j)) ∈ doublyStochastic ℝ (Fin n)}

/-- The polytope `Σ_n ⊆ Ω_n` of symmetric doubly stochastic matrices (p. 571). -/
@[enumerative_combinatorics "def_4_6_p571_sym_birkhoff_polytope"]
def symBirkhoffPolytope (n : ℕ) : Set (Fin n × Fin n → ℝ) :=
  {x | x ∈ birkhoffPolytope n ∧ ∀ i j, x (i, j) = x (j, i)}

end Birkhoff

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial Matrix

/-- The entries of a permutation matrix over `ℕ`. -/
theorem permMatrix_nat_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    σ.permMatrix ℕ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

/-- A permutation matrix is a magic square of line sum `1`. -/
theorem isMagicSquare_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsMagicSquare 1 (σ.permMatrix ℕ) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · simp
  · simp [← Equiv.eq_symm_apply]

/-- An entry of a magic square is at most its line sum. -/
theorem IsMagicSquare.apply_le {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsMagicSquare r A) (i j : Fin n) : A i j ≤ r := by
  rw [← hA.1 i]
  exact Finset.single_le_sum (f := fun j => A i j) (fun _ _ => Nat.zero_le _) (mem_univ j)

/-- A magic square of line sum `0` is the zero matrix. -/
theorem IsMagicSquare.eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsMagicSquare 0 A) : A = 0 := by
  ext i j
  exact Nat.le_zero.mp (hA.apply_le i j)

/-- A nonzero magic square has positive line sum. -/
theorem IsMagicSquare.one_le_of_ne_zero {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsMagicSquare r A) (hne : A ≠ 0) : 1 ≤ r := by
  rcases Nat.eq_zero_or_pos r with rfl | h
  · exact absurd hA.eq_zero hne
  · exact h

/-- The sum of magic squares of line sums `r` and `s` has line sum `r + s`. -/
theorem IsMagicSquare.add {n r s : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsMagicSquare r A) (hB : IsMagicSquare s B) : IsMagicSquare (r + s) (A + B) :=
  ⟨fun i => by simp [Finset.sum_add_distrib, hA.1 i, hB.1 i],
    fun j => by simp [Finset.sum_add_distrib, hA.2 j, hB.2 j]⟩

/-- The entrywise difference `A - B` of magic squares with `B ≤ A` has line sum `r - s`. -/
theorem IsMagicSquare.sub {n r s : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsMagicSquare r A) (hB : IsMagicSquare s B) (hle : ∀ i j, B i j ≤ A i j) :
    IsMagicSquare (r - s) (A - B) :=
  ⟨fun i => by
      simp only [Matrix.sub_apply]
      rw [Finset.sum_tsub_distrib _ fun j _ => hle i j, hA.1 i, hB.1 i],
    fun j => by
      simp only [Matrix.sub_apply]
      rw [Finset.sum_tsub_distrib _ fun i _ => hle i j, hA.2 j, hB.2 j]⟩

/-- `k • A` has line sum `k * r` when `A` has line sum `r`. -/
theorem IsMagicSquare.smul {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsMagicSquare r A) (k : ℕ) : IsMagicSquare (k * r) (k • A) :=
  ⟨fun i => by simp [← Finset.mul_sum, hA.1 i], fun j => by simp [← Finset.mul_sum, hA.2 j]⟩

/-- The transpose of a magic square is a magic square of the same line sum. -/
theorem IsMagicSquare.transpose {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsMagicSquare r A) : IsMagicSquare r Aᵀ :=
  ⟨fun i => by simpa using hA.2 i, fun j => by simpa using hA.1 j⟩

/-- A magic square of line sum `s` supported on the graph of `σ` is `s • P_σ`. -/
theorem IsMagicSquare.eq_smul_permMatrix {n s : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsMagicSquare s A) (σ : Equiv.Perm (Fin n)) (h : ∀ i j, σ i ≠ j → A i j = 0) :
    A = s • σ.permMatrix ℕ := by
  ext i j
  have hrow : ∑ j, A i j = A i (σ i) :=
    Finset.sum_eq_single (σ i) (fun j _ hj => h i j (Ne.symm hj)) (by simp)
  rw [hA.1 i] at hrow
  rw [Matrix.smul_apply, permMatrix_nat_apply, smul_eq_mul]
  by_cases hj : σ i = j
  · subst hj
    simp [hrow]
  · simp [hj, h i j hj]

/-- There are only finitely many `n × n` magic squares of line sum `r`: every entry is at most
`r`. -/
@[enumerative_combinatorics "lem_4_6_p561_magic_finite"]
theorem finite_setOf_isMagicSquare (n r : ℕ) :
    {A : Matrix (Fin n) (Fin n) ℕ | IsMagicSquare r A}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin n => Set.pi Set.univ fun _ : Fin n => Set.Iic r)
    fun _ => Set.Finite.pi fun _ => Set.finite_Iic r).subset ?_
  intro A hA
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_const]
  exact fun i j => IsMagicSquare.apply_le hA i j

/-- An `n × n` magic square of line sum `r ≥ 1` dominates a permutation matrix: there is a
permutation `σ` with `A i (σ i) ≥ 1` for every `i`. -/
@[enumerative_combinatorics "lem_4_6_p561_perm_le"]
theorem exists_perm_one_le_of_isMagicSquare {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsMagicSquare r A) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, 1 ≤ A i (σ i) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (A i j : ℝ) / r with hMdef
  have hM : M ∈ doublyStochastic ℝ (Fin n) := by
    refine mem_doublyStochastic_iff_sum.mpr
      ⟨fun i j => by simp only [hMdef, of_apply]; positivity, fun i => ?_, fun j => ?_⟩
    · simp only [hMdef, of_apply, ← Finset.sum_div]
      rw [← Nat.cast_sum, hA.1 i, div_self hr'.ne']
    · simp only [hMdef, of_apply, ← Finset.sum_div]
      rw [← Nat.cast_sum, hA.2 j, div_self hr'.ne']
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ) (f := w)
    (by simp [hw1])
  refine ⟨σ, fun i => ?_⟩
  have hentry : M i (σ i) = ∑ τ, w τ * τ.permMatrix ℝ i (σ i) := by
    rw [← hwM, Matrix.sum_apply]
    simp
  have hnonneg : ∀ τ ∈ (univ : Finset (Equiv.Perm (Fin n))),
      0 ≤ w τ * τ.permMatrix ℝ i (σ i) := by
    intro τ _
    refine mul_nonneg (hw0 τ) ?_
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    split_ifs <;> norm_num
  have hle := Finset.single_le_sum hnonneg (mem_univ σ)
  rw [← hentry] at hle
  have hσσ : σ.permMatrix ℝ i (σ i) = 1 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  rw [hσσ, mul_one] at hle
  exact_mod_cast (div_pos_iff_of_pos_right hr').mp
    ((lt_of_le_of_ne (hw0 σ) (Ne.symm hσ)).trans_le hle)

/-- If `A i (σ i) ≥ 1` for every `i`, then `P_σ ≤ A` entrywise. -/
theorem permMatrix_le_of_one_le {n : ℕ} {σ : Equiv.Perm (Fin n)} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : ∀ i, 1 ≤ A i (σ i)) (i j : Fin n) : σ.permMatrix ℕ i j ≤ A i j := by
  rw [permMatrix_nat_apply]
  split_ifs with hij
  · subst hij
    exact h i
  · exact Nat.zero_le _

/-- For `n ≥ 1`, every permutation matrix is a completely fundamental element of the monoid of
`n × n` matrices over `ℕ` with equal line sums. -/
theorem permMatrix_mem_cfSet_equalLineSumMonoid {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℕ ∈ cfSet (equalLineSumMonoid n) := by
  refine ⟨⟨1, isMagicSquare_permMatrix σ⟩, fun h => ?_, ?_⟩
  · have := congrFun (congrFun h ⟨0, hn⟩) (σ ⟨0, hn⟩)
    simp at this
  · rintro m - α ⟨s, hα⟩ α' ⟨s', hα'⟩ hsum
    have hzero : ∀ i j, σ i ≠ j → α i j = 0 ∧ α' i j = 0 := by
      intro i j hij
      have := congrFun (congrFun hsum i) j
      simp only [Matrix.smul_apply, Matrix.add_apply, permMatrix_nat_apply, if_neg hij,
        smul_zero] at this
      omega
    have e1 := hα.eq_smul_permMatrix σ fun i j h => (hzero i j h).1
    have e2 := hα'.eq_smul_permMatrix σ fun i j h => (hzero i j h).2
    have hm : m = s + s' := by
      have := congrFun (congrFun hsum ⟨0, hn⟩) (σ ⟨0, hn⟩)
      rw [e1, e2, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.smul_apply] at this
      simpa [permMatrix_nat_apply] using this
    refine ⟨s, by omega, e1, ?_⟩
    rw [e2, hm, Nat.add_sub_cancel_left]

/-- For `n ≥ 1`, the completely fundamental elements of the monoid of `n × n` matrices over `ℕ`
with equal line sums are exactly the `n!` permutation matrices. -/
@[enumerative_combinatorics "lem_4_6_1"]
theorem cfSet_equalLineSumMonoid {n : ℕ} (hn : 1 ≤ n) :
    cfSet (equalLineSumMonoid n) = Set.range fun σ : Equiv.Perm (Fin n) => σ.permMatrix ℕ := by
  ext β
  constructor
  · rintro ⟨⟨r, hβ⟩, hne, hcf⟩
    obtain ⟨τ, hτ⟩ := exists_perm_one_le_of_isMagicSquare (hβ.one_le_of_ne_zero hne) hβ
    have hle := permMatrix_le_of_one_le hτ
    obtain ⟨k, hk, hα, -⟩ := hcf 1 one_pos (τ.permMatrix ℕ) ⟨1, isMagicSquare_permMatrix τ⟩
      (β - τ.permMatrix ℕ) ⟨r - 1, hβ.sub (isMagicSquare_permMatrix τ) hle⟩
      (by
        ext i j
        rw [one_smul, Matrix.add_apply, Matrix.sub_apply]
        exact (Nat.add_sub_cancel' (hle i j)).symm)
    interval_cases k
    · exfalso
      have := congrFun (congrFun hα ⟨0, hn⟩) (τ ⟨0, hn⟩)
      simp at this
    · exact ⟨τ, by simpa using hα⟩
  · rintro ⟨σ, rfl⟩
    exact permMatrix_mem_cfSet_equalLineSumMonoid hn σ

/-- Every completely fundamental element of the monoid of symmetric `n × n` matrices over `ℕ` with
equal line sums is either a permutation matrix `π` or of the form `π + πᵗ` with `π` a permutation
matrix. -/
@[enumerative_combinatorics "lem_4_6_3"]
theorem cfSet_symEqualLineSumMonoid_subset (n : ℕ) :
    cfSet (symEqualLineSumMonoid n) ⊆
      (Set.range fun σ : Equiv.Perm (Fin n) => σ.permMatrix ℕ) ∪
        Set.range fun σ : Equiv.Perm (Fin n) => σ.permMatrix ℕ + (σ.permMatrix ℕ)ᵀ := by
  rintro β ⟨⟨hsym, r, hβ⟩, hne, hcf⟩
  obtain ⟨i₀, -⟩ : ∃ i j, β i j ≠ 0 := by
    by_contra! h
    exact hne (Matrix.ext h)
  obtain ⟨σ, hσ⟩ := exists_perm_one_le_of_isMagicSquare (hβ.one_le_of_ne_zero hne) hβ
  have hP := isMagicSquare_permMatrix σ
  have hle := permMatrix_le_of_one_le hσ
  have hleT : ∀ i j, (σ.permMatrix ℕ)ᵀ i j ≤ β i j := fun i j => by
    rw [transpose_apply, ← hsym.apply i j]
    exact hle j i
  have hγ := hP.add hP.transpose
  have h2β := hβ.smul 2
  have hγle : ∀ i j, (σ.permMatrix ℕ + (σ.permMatrix ℕ)ᵀ) i j ≤ (2 • β) i j := fun i j => by
    have h1 := hle i j
    have h2 := hleT i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h2 ⊢
    omega
  have hγsym := Matrix.isSymm_add_transpose_self (σ.permMatrix ℕ)
  have hρsym : (2 • β - (σ.permMatrix ℕ + (σ.permMatrix ℕ)ᵀ)).IsSymm :=
    Matrix.IsSymm.ext fun i j => by
      simp only [Matrix.sub_apply, Matrix.smul_apply, hsym.apply i j, hγsym.apply i j]
  obtain ⟨k, hk, hγk, -⟩ := hcf 2 two_pos _ ⟨hγsym, 2, hγ⟩ _
    ⟨hρsym, 2 * r - (1 + 1), h2β.sub hγ hγle⟩
    (by
      ext i j
      rw [Matrix.add_apply, Matrix.sub_apply]
      exact (Nat.add_sub_cancel' (hγle i j)).symm)
  interval_cases k
  · exfalso
    have := congrFun (congrFun hγk i₀) (σ i₀)
    simp at this
  · exact Or.inr ⟨σ, hγk.trans (one_smul _ _)⟩
  · have hr1 : r = 1 := by
      have := hγ.1 i₀
      rw [hγk, h2β.1 i₀] at this
      omega
    refine Or.inl ⟨σ, Matrix.ext fun i j => ?_⟩
    have := (Finset.sum_eq_sum_iff_of_le (s := univ) fun j _ => hle i j).mp
      (by rw [hP.1 i, hβ.1 i, hr1])
    exact this j (mem_univ j)

/-- The `n × n` all-ones matrix `J`. -/
abbrev allOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun _ _ => 1

/-- The all-ones matrix is a magic square of line sum `n`. -/
theorem isMagicSquare_allOnes (n : ℕ) : IsMagicSquare n (allOnes n) :=
  ⟨fun _ => by simp, fun _ => by simp⟩

/-- Subtracting `J` is injective on matrices with positive entries. -/
theorem sub_allOnes_injective {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℕ}
    (hpos : ∀ i j, 0 < B i j) (hpos' : ∀ i j, 0 < B' i j)
    (h : B - allOnes n = B' - allOnes n) : B = B' := by
  ext i j
  have h1 := congrFun (congrFun h i) j
  have := hpos i j
  have := hpos' i j
  simp only [Matrix.sub_apply, of_apply] at h1
  omega

/-- A magic square of line sum `r < n` has a zero entry. -/
theorem isMagicSquare_false_of_pos_of_lt {n r : ℕ} (h : ¬n ≤ r) {B : Matrix (Fin n) (Fin n) ℕ}
    (hB : IsMagicSquare r B) (hpos : ∀ i j, 0 < B i j) : False := by
  have hn : 0 < n := by omega
  have hsum := Finset.sum_le_sum (s := univ) (f := fun _ => 1) (g := fun j => B ⟨0, hn⟩ j)
    fun j _ => hpos ⟨0, hn⟩ j
  rw [hB.1] at hsum
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  omega

/-- `H̄_n(r) = H_n(r - n)` for `r ≥ n` and `H̄_n(r) = 0` for `r < n`: subtracting the all-ones
matrix is a bijection from the magic squares of line sum `r` with positive entries onto the magic
squares of line sum `r - n`. -/
@[enumerative_combinatorics "lem_4_6_p562_positive_shift"]
theorem posMagicCount_eq (n r : ℕ) :
    posMagicCount n r = if n ≤ r then magicCount n (r - n) else 0 := by
  unfold posMagicCount magicCount
  split_ifs with h
  · refine Set.ncard_congr (fun B _ => B - allOnes n) ?_ ?_ ?_
    · rintro B ⟨hB, hpos⟩
      exact hB.sub (isMagicSquare_allOnes n) fun i j => hpos i j
    · rintro B B' ⟨-, hpos⟩ ⟨-, hpos'⟩ hBB'
      exact sub_allOnes_injective hpos hpos' hBB'
    · intro A hA
      refine ⟨A + allOnes n, ⟨?_, fun i j => by simp [allOnes]⟩, by ext i j; simp [allOnes]⟩
      simpa [Nat.sub_add_cancel h] using hA.add (isMagicSquare_allOnes n)
  · convert Set.ncard_empty (Matrix (Fin n) (Fin n) ℕ)
    exact Set.eq_empty_of_forall_notMem fun B hB => isMagicSquare_false_of_pos_of_lt h hB.1 hB.2

/-- `S̄_n(r) = S_n(r - n)` for `r ≥ n` and `S̄_n(r) = 0` for `r < n`: subtracting the all-ones
matrix is a bijection from the symmetric magic squares of line sum `r` with positive entries onto
the symmetric magic squares of line sum `r - n`. -/
@[enumerative_combinatorics "lem_4_6_p565_sym_positive_shift"]
theorem symPosMagicCount_eq (n r : ℕ) :
    symPosMagicCount n r = if n ≤ r then symMagicCount n (r - n) else 0 := by
  unfold symPosMagicCount symMagicCount
  split_ifs with h
  · refine Set.ncard_congr (fun B _ => B - allOnes n) ?_ ?_ ?_
    · rintro B ⟨hsym, hB, hpos⟩
      exact ⟨Matrix.IsSymm.ext fun i j => by simp [allOnes, hsym.apply i j],
        hB.sub (isMagicSquare_allOnes n) fun i j => hpos i j⟩
    · rintro B B' ⟨-, -, hpos⟩ ⟨-, -, hpos'⟩ hBB'
      exact sub_allOnes_injective hpos hpos' hBB'
    · rintro A ⟨hsym, hA⟩
      refine ⟨A + allOnes n, ⟨Matrix.IsSymm.ext fun i j => by simp [allOnes, hsym.apply i j], ?_,
        fun i j => by simp [allOnes]⟩, by ext i j; simp [allOnes]⟩
      simpa [Nat.sub_add_cancel h] using hA.add (isMagicSquare_allOnes n)
  · convert Set.ncard_empty (Matrix (Fin n) (Fin n) ℕ)
    exact Set.eq_empty_of_forall_notMem fun B hB => isMagicSquare_false_of_pos_of_lt h hB.2.1 hB.2.2

end EnumerativeCombinatorics
