/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Differential.UpDownOperator

/-!
# Differential posets: eigenvalues of two consecutive levels (Section 3.21)

For an `r`-differential poset `P` with levels `P_i` of sizes `p_i`: the level up operator `U_i`
is injective, so `p_i ≤ p_{i+1}` and `dim ker D_{i+1} = p_{i+1} - p_i`; the characteristic
polynomial of the adjacency matrix of the Hasse diagram `P_{j-1,j}` of two consecutive levels
(Theorem 3.21.12); the traces of powers of a complex matrix as power sums of its eigenvalues;
and the number of closed walks of length `2m` in `P_{j-1,j}` from the elements of `P_j`
(Corollary 3.21.13).

On the way: the characteristic polynomial of a block matrix with zero diagonal blocks, the matrix
`B` of the covering relation between two consecutive levels, the identity
`BᵢᵀBᵢ = Bᵢ₋₁Bᵢ₋₁ᵀ + r I` (the matrix form of `Dᵢ₊₁Uᵢ = Uᵢ₋₁Dᵢ + r Iᵢ`), and the resulting
characteristic polynomial of `BᵢᵀBᵢ`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Polynomial Matrix

section LinearAlgebra

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- The characteristic polynomial of `M + c I` is that of `M` shifted by `c`. -/
theorem charpoly_add_scalar (M : Matrix n n R) (c : R) :
    (M + scalar n c).charpoly = M.charpoly.comp (X - C c) := by
  have := charpoly_sub_scalar M (-c)
  rw [map_neg, sub_neg_eq_add, map_neg, ← sub_eq_add_neg] at this
  exact this

/-- `det (p I - M) = χ_M(p)` for a polynomial `p`. -/
theorem det_smul_one_sub_map_C (M : Matrix n n R) (p : R[X]) :
    (p • (1 : Matrix n n R[X]) - M.map C).det = M.charpoly.comp p := by
  rw [charpoly, ← coe_compRingHom_apply, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, one_apply]

/-- The characteristic matrix of `0` is `X I`. -/
theorem charmatrix_zero_eq_smul_one :
    charmatrix (0 : Matrix n n R) = (X : R[X]) • (1 : Matrix n n R[X]) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, one_apply]

/-- The characteristic polynomial of the block matrix `(0 K; B 0)`:
`X^{#n} χ(0 K; B 0) = X^{#m} χ_{KB}(X²)`. -/
theorem pow_mul_charpoly_fromBlocks_zero [IsDomain R] (K : Matrix n m R) (B : Matrix m n R) :
    X ^ Fintype.card n * (fromBlocks 0 K B 0).charpoly =
      X ^ Fintype.card m * (K * B).charpoly.comp (X ^ 2) := by
  have hprod : (fromBlocks 0 K B 0).charmatrix *
      fromBlocks ((X : R[X]) • (1 : Matrix n n R[X])) 0 (B.map C)
        ((X : R[X]) • (1 : Matrix m m R[X])) =
      fromBlocks ((X ^ 2 : R[X]) • (1 : Matrix n n R[X]) - (K * B).map C)
        (-((X : R[X]) • K.map C)) 0 ((X ^ 2 : R[X]) • (1 : Matrix m m R[X])) := by
    rw [charmatrix_fromBlocks, charmatrix_zero_eq_smul_one, charmatrix_zero_eq_smul_one,
      fromBlocks_multiply, Matrix.map_mul]
    congr 1
    · rw [smul_mul_smul_comm, one_mul, pow_two, Matrix.neg_mul, ← sub_eq_add_neg]
    · simp
    · simp
    · simp [smul_smul, pow_two]
  have hdet := congrArg Matrix.det hprod
  rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_smul, det_smul, det_smul,
    det_smul_one_sub_map_C] at hdet
  simp only [det_one, mul_one] at hdet
  simp only [Matrix.charpoly] at hdet ⊢
  apply mul_right_cancel₀ (pow_ne_zero (Fintype.card m) (X_ne_zero : (X : R[X]) ≠ 0))
  linear_combination hdet

end LinearAlgebra

section Levels

variable {α : Type*} [PartialOrder α]

open Classical in
/-- The matrix of the covering relation from `S` to `T`: the entry at `(t, s)` is `1` if
`s ⋖ t` and `0` otherwise. For two consecutive levels it is the matrix of `Uᵢ`. -/
noncomputable def coverMatrix (S T : Set α) : Matrix T S ℂ :=
  Matrix.of fun t s => if (s : α) ⋖ t then 1 else 0

/-- The matrix on `S` whose entry at `(s, s')` is the number of common lower covers of `s`
and `s'`. -/
noncomputable def lowerCoverMatrix (S : Set α) : Matrix S S ℂ :=
  Matrix.of fun s s' => (({u | u ⋖ (s : α) ∧ u ⋖ (s' : α)}.ncard : ℕ) : ℂ)

omit [PartialOrder α] in
/-- Counting the elements of a finite set `S` that satisfy a predicate implying membership
in `S`. -/
theorem sum_subtype_ite_eq_ncard (S : Set α) [Fintype S] (p : α → Prop) [DecidablePred p]
    (hp : ∀ u, p u → u ∈ S) :
    ∑ x : S, (if p x then (1 : ℂ) else 0) = (({u | p u}.ncard : ℕ) : ℂ) := by
  rw [Finset.sum_boole]
  congr 1
  have : {u | p u} = Subtype.val '' {x : S | p x} := by
    ext u
    exact ⟨fun hu => ⟨⟨u, hp u hu⟩, hu, rfl⟩, fun ⟨x, hx, hxu⟩ => hxu ▸ hx⟩
  rw [this, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred]

omit [PartialOrder α] in
/-- For a set with a `Fintype` instance, `Fintype.card` is `Set.ncard`. -/
theorem fintype_card_eq_ncard (S : Set α) [Fintype S] : Fintype.card S = S.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

variable [OrderBot α] [LocallyFiniteOrder α] {r : ℕ}

/-- In an `r`-differential poset, `s` and `s'` have `r` more common upper covers than common
lower covers if `s = s'`, and equally many otherwise. -/
theorem IsDifferential.ncard_common_upper [DecidableEq α] (h : IsDifferential α r) (s s' : α) :
    {u | s ⋖ u ∧ s' ⋖ u}.ncard = {u | u ⋖ s ∧ u ⋖ s'}.ncard + if s = s' then r else 0 := by
  by_cases hss : s = s'
  · subst hss
    simp only [and_self, if_true]
    have hfin := finite_setOf_covBy_left s
    rw [Set.ncard_def, Set.ncard_def, h.card_up, ← hfin.cast_ncard_eq]
    rfl
  · rw [if_neg hss, add_zero, Set.ncard_def, Set.ncard_def, h.card_common s s' hss]

/-- The matrix form of `Dᵢ₊₁Uᵢ = Uᵢ₋₁Dᵢ + r Iᵢ`: `BᵢᵀBᵢ = L + r I`, where `L` counts common
lower covers. -/
theorem IsDifferential.transpose_coverMatrix_mul (h : IsDifferential α r) (i : ℕ)
    [DecidableEq α] [Fintype (rankLevel α i)] [Fintype (rankLevel α (i + 1))] :
    (coverMatrix (rankLevel α i) (rankLevel α (i + 1)))ᵀ *
        coverMatrix (rankLevel α i) (rankLevel α (i + 1)) =
      lowerCoverMatrix (rankLevel α i) + scalar (rankLevel α i) (r : ℂ) := by
  classical
  ext s s'
  simp only [mul_apply, transpose_apply, coverMatrix, of_apply, ite_zero_mul_ite_zero, mul_one]
  rw [sum_subtype_ite_eq_ncard (rankLevel α (i + 1)) (fun u => (s : α) ⋖ u ∧ (s' : α) ⋖ u)]
  · rw [h.ncard_common_upper, Matrix.add_apply, lowerCoverMatrix, of_apply, scalar_apply,
      diagonal_apply]
    by_cases hss : s = s'
    · subst hss
      simp
    · have hss' : (s : α) ≠ s' := fun e => hss (Subtype.ext e)
      simp [hss, hss']
  · rintro u ⟨hu, -⟩
    have := h.isGraded.posetRank_covBy hu
    simp only [rankLevel, Set.mem_ofPred_eq] at this ⊢
    rw [this, s.2]

omit [OrderBot α] [LocallyFiniteOrder α] in
/-- On the level `P₀` no element has a lower cover. -/
theorem IsGraded.lowerCoverMatrix_rankLevel_zero (hgr : IsGraded α) :
    lowerCoverMatrix (rankLevel α 0) = 0 := by
  ext s s'
  have : {u | u ⋖ (s : α) ∧ u ⋖ (s' : α)} = ∅ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hu _
    have := hgr.posetRank_covBy hu
    have hs := s.2
    simp only [rankLevel, Set.mem_ofPred_eq] at hs
    omega
  simp [lowerCoverMatrix, this]

omit [OrderBot α] [LocallyFiniteOrder α] in
/-- On the level `Pₖ₊₁` the common lower covers are counted by `BₖBₖᵀ`. -/
theorem IsGraded.lowerCoverMatrix_rankLevel_succ (hgr : IsGraded α) (k : ℕ)
    [Fintype (rankLevel α k)] :
    lowerCoverMatrix (rankLevel α (k + 1)) =
      coverMatrix (rankLevel α k) (rankLevel α (k + 1)) *
        (coverMatrix (rankLevel α k) (rankLevel α (k + 1)))ᵀ := by
  classical
  ext s s'
  simp only [mul_apply, transpose_apply, coverMatrix, of_apply, ite_zero_mul_ite_zero, mul_one]
  rw [sum_subtype_ite_eq_ncard (rankLevel α k) (fun u => u ⋖ (s : α) ∧ u ⋖ (s' : α))]
  · rfl
  · rintro u ⟨hu, -⟩
    have := hgr.posetRank_covBy hu
    have hs := s.2
    simp only [rankLevel, Set.mem_ofPred_eq] at this hs ⊢
    omega

/-- The characteristic polynomial of `BₐᵀBₐ` (the matrix of `Dₐ₊₁Uₐ`):
`∏_{t=0}^{a} (X - r(t+1))^{p_{a-t} - p_{a-t-1}}`, with `p_{-1} = 0`. -/
theorem IsDifferential.charpoly_transpose_coverMatrix_mul (h : IsDifferential α r)
    (hmono : ∀ i, (rankLevel α i).ncard ≤ (rankLevel α (i + 1)).ncard) [DecidableEq α]
    (a b : ℕ) (hab : b = a + 1) [Fintype (rankLevel α a)] [Fintype (rankLevel α b)] :
    ((coverMatrix (rankLevel α a) (rankLevel α b))ᵀ *
        coverMatrix (rankLevel α a) (rankLevel α b)).charpoly =
      ∏ t ∈ Finset.range (a + 1), (X - C ((r * (t + 1) : ℕ) : ℂ)) ^
        ((rankLevel α (a - t)).ncard - if t = a then 0 else (rankLevel α (a - t - 1)).ncard) := by
  subst hab
  revert ‹Fintype (rankLevel α a)› ‹Fintype (rankLevel α (a + 1))›
  induction a with
  | zero =>
    intro _ _
    rw [h.transpose_coverMatrix_mul, charpoly_add_scalar,
      h.isGraded.lowerCoverMatrix_rankLevel_zero, charpoly_zero, fintype_card_eq_ncard]
    simp
  | succ k ih =>
    intro _ _
    have : Fintype (rankLevel α k) := (h.finite_rankLevel k).fintype
    rw [h.transpose_coverMatrix_mul, charpoly_add_scalar,
      h.isGraded.lowerCoverMatrix_rankLevel_succ k]
    have hc := charpoly_mul_comm' (coverMatrix (rankLevel α k) (rankLevel α (k + 1)))
      (coverMatrix (rankLevel α k) (rankLevel α (k + 1)))ᵀ
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hmono k)
    rw [ih, fintype_card_eq_ncard, fintype_card_eq_ncard, hd, pow_add, mul_assoc] at hc
    rw [mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hc, mul_comp, pow_comp, X_comp, prod_comp,
      Finset.prod_range_succ' _ (k + 1), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_
      rw [pow_comp, sub_comp, X_comp, C_comp, sub_sub, ← C_add]
      have e1 : (r : ℂ) + ((r * (t + 1) : ℕ) : ℂ) = ((r * (t + 1 + 1) : ℕ) : ℂ) := by
        push_cast
        ring
      have e2 : (if t = k then 0 else (rankLevel α (k - t - 1)).ncard) =
          if t + 1 = k + 1 then 0 else (rankLevel α (k + 1 - (t + 1) - 1)).ncard := by
        simp only [Nat.add_right_cancel_iff, Nat.add_sub_add_right]
      rw [e1, e2, Nat.add_sub_add_right]
    · simp [hd]

end Levels

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

variable {α : Type*} [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α] {r : ℕ}

/-- The extension by zero of `f : S → K` along `Subtype.val` takes the value `f x` on `x ∈ S`. -/
theorem extendByZero_linearMap_val_apply_of_mem {K β : Type*} [CommRing K] {S : Set β}
    (f : S → K) {x : β} (hx : x ∈ S) :
    Function.ExtendByZero.linearMap K (Subtype.val : S → β) f x = f ⟨x, hx⟩ := by
  rw [Function.ExtendByZero.linearMap_apply]
  exact Subtype.val_injective.extend_apply f 0 ⟨x, hx⟩

/-- The extension by zero of `f : S → K` along `Subtype.val` vanishes off `S`. -/
theorem extendByZero_linearMap_val_apply_of_notMem {K β : Type*} [CommRing K] {S : Set β}
    (f : S → K) {x : β} (hx : x ∉ S) :
    Function.ExtendByZero.linearMap K (Subtype.val : S → β) f x = 0 := by
  rw [Function.ExtendByZero.linearMap_apply]
  exact Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hx (hy ▸ y.2)

/-- `D` is the transpose of `U`: if `a` vanishes off the finite set `S` and `L` contains every
lower cover of an element of `S`, then `∑_{s ∈ S} a(s) (U b)(s) = ∑_{u ∈ L} (D a)(u) b(u)`. -/
theorem sum_mul_upOp_eq_sum_downOp_mul {K : Type*} [CommRing K]
    (hfin : ∀ t : α, {u | t ⋖ u}.Finite) (a b : α → K) (S L : Finset α)
    (ha : ∀ s ∉ S, a s = 0) (hL : ∀ s ∈ S, ∀ u, u ⋖ s → u ∈ L) :
    ∑ s ∈ S, a s * upOp K α b s = ∑ u ∈ L, downOp K α a u * b u := by
  classical
  have h1 : ∀ s ∈ S, upOp K α b s = ∑ u ∈ L with u ⋖ s, b u := fun s hs => by
    rw [upOp_apply]
    exact Finset.sum_congr (by ext u; simpa using fun hu => hL s hs u hu) fun _ _ => rfl
  have h2 : ∀ u, downOp K α a u = ∑ s ∈ S with u ⋖ s, a s := fun u => by
    rw [downOp_apply_of_finite a (hfin u), ← Finset.sum_filter_of_ne (p := (· ∈ S))
      fun s _ hs => by_contra fun h => hs (ha s h)]
    exact Finset.sum_congr (by ext s; simp [and_comm]) fun _ _ => rfl
  rw [Finset.sum_congr rfl fun s hs => by rw [h1 s hs]]
  simp_rw [h2, Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]

/-- In an `r`-differential poset a finitely supported `F` with `U F = 0` vanishes, since
`DU = UD + rI` is positive definite. -/
theorem IsDifferential.eq_zero_of_upOp_eq_zero (h : IsDifferential α r) {F : α → ℂ}
    (S : Finset α) (hFS : ∀ s ∉ S, F s = 0) (hUF : upOp ℂ α F = 0) : F = 0 := by
  classical
  have hDU := congrArg (fun T : Module.End ℂ (α → ℂ) => T F)
    ((isDifferential_iff_downOp_mul_upOp_sub (K := ℂ) r h.pos h.isGraded).1 h)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, hUF, map_zero, zero_sub,
    Module.End.natCast_apply] at hDU
  set L := S.biUnion fun s => (finite_setOf_covBy_left s).toFinset
  have hadj := sum_mul_upOp_eq_sum_downOp_mul h.finite_setOf_covBy (star F)
    (downOp ℂ α F) S L (fun s hs => by simp [hFS s hs])
    (fun s hs u hu => Finset.mem_biUnion.2 ⟨s, hs, by simpa using hu⟩)
  have hstar : downOp ℂ α (star F) = star (downOp ℂ α F) := by
    funext u
    simp [downOp_apply_of_finite _ (h.finite_setOf_covBy u)]
  rw [hstar] at hadj
  have hU : ∀ s, upOp ℂ α (downOp ℂ α F) s = -((r : ℂ) * F s) := fun s => by
    have := congrFun hDU s
    simp only [Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul] at this
    linear_combination -this
  simp only [hU, Pi.star_apply, RCLike.star_def, mul_neg, Finset.sum_neg_distrib] at hadj
  have hsum : ((∑ u ∈ L, ‖downOp ℂ α F u‖ ^ 2 + r * ∑ s ∈ S, ‖F s‖ ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast
    simp_rw [← Complex.conj_mul', Finset.mul_sum]
    rw [← hadj]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => by ring
  rw [Complex.ofReal_eq_zero] at hsum
  have h0 : ∑ s ∈ S, ‖F s‖ ^ 2 = 0 := by
    have hr : (0 : ℝ) < r := by exact_mod_cast h.pos
    have hA : 0 ≤ ∑ u ∈ L, ‖downOp ℂ α F u‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have hB : 0 ≤ ∑ s ∈ S, ‖F s‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h0
  funext s
  by_cases hs : s ∈ S
  · simpa using h0 s hs
  · exact hFS s hs

/-- Lemma (p. 389): in an `r`-differential poset the level up operator `Uᵢ : ℂPᵢ → ℂPᵢ₊₁` is
injective, since `Dᵢ₊₁Uᵢ = Uᵢ₋₁Dᵢ + rIᵢ` is positive definite. -/
@[enumerative_combinatorics "lem_3_21_p389_up_injective"]
theorem IsDifferential.levelUp_injective (h : IsDifferential α r) (i : ℕ) :
    Function.Injective (levelUp ℂ α i) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  set F := Function.ExtendByZero.linearMap ℂ (Subtype.val : rankLevel α i → α) f with hF
  set S := (h.finite_rankLevel i).toFinset
  have hFS : ∀ s ∉ S, F s = 0 := fun s hs =>
    extendByZero_linearMap_val_apply_of_notMem f (by simpa [S] using hs)
  have hUF : upOp ℂ α F = 0 := by
    funext t
    by_cases ht : t ∈ rankLevel α (i + 1)
    · exact congrFun hf ⟨t, ht⟩
    · rw [upOp_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun s hs => hFS s ?_
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hs
      simp only [S, Set.Finite.mem_toFinset]
      intro hsi
      apply ht
      simp only [rankLevel, Set.mem_ofPred_eq] at hsi ⊢
      rw [h.isGraded.posetRank_covBy hs, hsi]
  funext s
  have := congrFun (h.eq_zero_of_upOp_eq_zero S hFS hUF) s
  rw [hF, extendByZero_linearMap_val_apply_of_mem f s.2] at this
  simpa using this

/-- The space of functions on a finite set `S` has dimension `#S`. -/
theorem finrank_fun_eq_ncard {β : Type*} {S : Set β} (hS : S.Finite) :
    Module.finrank ℂ (S → ℂ) = S.ncard := by
  have := hS.fintype
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- The extension by zero of a basis vector of `K S` is the corresponding basis vector of
`K̂P`. -/
theorem extendByZero_linearMap_val_single {K β : Type*} [CommRing K] [DecidableEq β] {S : Set β}
    [DecidableEq S] (t : S) :
    Function.ExtendByZero.linearMap K (Subtype.val : S → β) (Pi.single t 1) =
      Pi.single (t : β) 1 := by
  funext x
  by_cases hx : x ∈ S
  · rw [extendByZero_linearMap_val_apply_of_mem _ hx]
    simp [Pi.single_apply, Subtype.ext_iff]
  · rw [extendByZero_linearMap_val_apply_of_notMem _ hx, Pi.single_apply,
      if_neg fun hxt : x = t => hx (hxt ▸ t.2)]

/-- Consequence of the injectivity of `Uᵢ` (p. 389): `pᵢ ≤ pᵢ₊₁`. -/
@[enumerative_combinatorics "lem_3_21_p389_level_card_le"]
theorem IsDifferential.ncard_rankLevel_le_succ (h : IsDifferential α r) (i : ℕ) :
    (rankLevel α i).ncard ≤ (rankLevel α (i + 1)).ncard := by
  have := (h.finite_rankLevel i).fintype
  have := (h.finite_rankLevel (i + 1)).fintype
  rw [← finrank_fun_eq_ncard (h.finite_rankLevel i),
    ← finrank_fun_eq_ncard (h.finite_rankLevel (i + 1))]
  exact LinearMap.finrank_le_finrank_of_injective (h.levelUp_injective i)

/-- The matrix of `Dᵢ₊₁` is the transpose of the matrix of `Uᵢ`: both have entry `1` at `(s, t)`
exactly when `s ⋖ t`. -/
theorem IsDifferential.toMatrix'_levelDown (h : IsDifferential α r) (i : ℕ)
    [Fintype (rankLevel α i)] [Fintype (rankLevel α (i + 1))] [DecidableEq (rankLevel α i)]
    [DecidableEq (rankLevel α (i + 1))] :
    LinearMap.toMatrix' (levelDown ℂ α i) = (LinearMap.toMatrix' (levelUp ℂ α i)).transpose := by
  classical
  ext s t
  simp only [Matrix.transpose_apply, LinearMap.toMatrix'_apply, levelDown, levelUp,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply,
    extendByZero_linearMap_val_single, upOp_apply,
    downOp_apply_of_finite _ (h.finite_setOf_covBy _),
    Finset.sum_pi_single', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Consequence of the injectivity of `Uᵢ` (p. 389): `dim ker Dᵢ₊₁ = pᵢ₊₁ - pᵢ`. -/
@[enumerative_combinatorics "lem_3_21_p389_dim_ker_down"]
theorem IsDifferential.finrank_ker_levelDown (h : IsDifferential α r) (i : ℕ) :
    Module.finrank ℂ (LinearMap.ker (levelDown ℂ α i)) =
      (rankLevel α (i + 1)).ncard - (rankLevel α i).ncard := by
  classical
  have := (h.finite_rankLevel i).fintype
  have := (h.finite_rankLevel (i + 1)).fintype
  have hrank : ∀ {m n : Type _} [Fintype m] [Fintype n] [DecidableEq n]
      (f : (n → ℂ) →ₗ[ℂ] (m → ℂ)),
      Module.finrank ℂ (LinearMap.range f) = (LinearMap.toMatrix' f).rank := fun f => by
    rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have hD : Module.finrank ℂ (LinearMap.range (levelDown ℂ α i)) = (rankLevel α i).ncard := by
    rw [hrank, h.toMatrix'_levelDown, Matrix.rank_transpose, ← hrank,
      LinearMap.finrank_range_of_inj (h.levelUp_injective i),
      finrank_fun_eq_ncard (h.finite_rankLevel i)]
  have := LinearMap.finrank_range_add_finrank_ker (levelDown ℂ α i)
  rw [hD, finrank_fun_eq_ncard (h.finite_rankLevel (i + 1))] at this
  omega

omit [OrderBot α] [LocallyFiniteOrder α] in
/-- In a graded poset a cover from rank `a` to rank `b` has `b = a + 1`. -/
theorem IsGraded.eq_succ_of_covBy_of_mem_rankLevel (hP : IsGraded α) {a b : ℕ} {x y : α}
    (hx : x ∈ rankLevel α a) (hy : y ∈ rankLevel α b) (hxy : x ⋖ y) : b = a + 1 := by
  rw [← show posetRank x = a from hx, ← show posetRank y = b from hy]
  exact hP.posetRank_covBy hxy

/-- Reindexed along `P_{j-1,j} ≃ P_{j-1} ⊕ P_j`, the adjacency matrix of the Hasse diagram
`P_{j-1,j}` is the block matrix with off-diagonal blocks the cover matrix and its transpose. -/
theorem IsDifferential.reindex_adjMatrix_twoLevelHasse (h : IsDifferential α r) (j : ℕ)
    [DecidableRel (twoLevelHasse α j).Adj] [DecidablePred (· ∈ rankLevel α (j - 1))]
    (hdisj : Disjoint (rankLevel α (j - 1)) (rankLevel α j)) :
    Matrix.reindex (Equiv.Set.union hdisj) (Equiv.Set.union hdisj)
      ((twoLevelHasse α j).adjMatrix ℂ) =
      Matrix.fromBlocks 0 (coverMatrix (rankLevel α (j - 1)) (rankLevel α j)).transpose
        (coverMatrix (rankLevel α (j - 1)) (rankLevel α j)) 0 := by
  classical
  ext (s | t) (s' | t') <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.Set.union_symm_apply_left,
      Equiv.Set.union_symm_apply_right, SimpleGraph.adjMatrix_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.transpose_apply, coverMatrix, Matrix.of_apply] <;>
    simp only [twoLevelHasse, SimpleGraph.induce_adj, SimpleGraph.hasse_adj]
  · rw [if_neg]
    rintro (hc | hc)
    · have := h.isGraded.eq_succ_of_covBy_of_mem_rankLevel s.2 s'.2 hc
      omega
    · have := h.isGraded.eq_succ_of_covBy_of_mem_rankLevel s'.2 s.2 hc
      omega
  · by_cases hc : (s : α) ⋖ t'
    · rw [if_pos (Or.inl hc), if_pos hc]
    · rw [if_neg hc, if_neg]
      rintro (hc' | hc')
      · exact hc hc'
      · have := h.isGraded.eq_succ_of_covBy_of_mem_rankLevel t'.2 s.2 hc'
        omega
  · by_cases hc : (s' : α) ⋖ t
    · rw [if_pos (Or.inr hc), if_pos hc]
    · rw [if_neg hc, if_neg]
      rintro (hc' | hc')
      · have := h.isGraded.eq_succ_of_covBy_of_mem_rankLevel t.2 s'.2 hc'
        omega
      · exact hc hc'
  · rw [if_neg]
    rintro (hc | hc)
    · have := h.isGraded.eq_succ_of_covBy_of_mem_rankLevel t.2 t'.2 hc
      omega
    · have := h.isGraded.eq_succ_of_covBy_of_mem_rankLevel t'.2 t.2 hc
      omega

/-- Theorem 3.21.12: the adjacency matrix of the Hasse diagram `P_{j-1,j}` of an
`r`-differential poset has eigenvalue `0` with multiplicity `p_j - p_{j-1}` and eigenvalues
`±√(rs)` with multiplicity `p_{j-s} - p_{j-s-1}` for `1 ≤ s ≤ j` (with `p_{-1} = 0`). Stated as
the characteristic polynomial: the matrix is real symmetric, so algebraic and geometric
multiplicities agree, and `±√(rs)` are the roots of `X² - rs`. -/
@[enumerative_combinatorics "thm_3_21_12"]
theorem IsDifferential.charpoly_adjMatrix_twoLevelHasse (h : IsDifferential α r) (j : ℕ)
    (hj : 1 ≤ j) [Fintype ↥(rankLevel α (j - 1) ∪ rankLevel α j)] [DecidableEq α]
    [DecidableRel (twoLevelHasse α j).Adj] :
    ((twoLevelHasse α j).adjMatrix ℂ).charpoly =
      Polynomial.X ^ ((rankLevel α j).ncard - (rankLevel α (j - 1)).ncard) *
        ∏ s ∈ Finset.Icc 1 j, (Polynomial.X ^ 2 - Polynomial.C ((r * s : ℕ) : ℂ)) ^
          ((rankLevel α (j - s)).ncard -
            if s = j then 0 else (rankLevel α (j - s - 1)).ncard) := by
  classical
  have : Fintype (rankLevel α (j - 1)) := (h.finite_rankLevel _).fintype
  have : Fintype (rankLevel α j) := (h.finite_rankLevel _).fintype
  have hdisj : Disjoint (rankLevel α (j - 1)) (rankLevel α j) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [rankLevel, Set.mem_ofPred_eq] at hx hx'
    omega
  set B := coverMatrix (rankLevel α (j - 1)) (rankLevel α j)
  have hA := h.reindex_adjMatrix_twoLevelHasse j hdisj
  rw [← Matrix.charpoly_reindex (Equiv.Set.union hdisj), hA]
  have hblk := pow_mul_charpoly_fromBlocks_zero B.transpose B
  rw [h.charpoly_transpose_coverMatrix_mul h.ncard_rankLevel_le_succ (j - 1) j (by omega),
    fintype_card_eq_ncard, fintype_card_eq_ncard] at hblk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (h.ncard_rankLevel_le_succ (j - 1))
  rw [Nat.sub_add_cancel hj] at hd
  apply mul_left_cancel₀ (pow_ne_zero (rankLevel α (j - 1)).ncard Polynomial.X_ne_zero)
  rw [hblk, hd, Nat.add_sub_cancel_left, pow_add, mul_assoc, Polynomial.prod_comp,
    Nat.sub_add_cancel hj]
  congr 2
  refine Finset.prod_nbij' (fun t => t + 1) (fun s => s - 1) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_range, Finset.mem_Icc] at ht ⊢
    omega
  · intro s hs
    simp only [Finset.mem_range, Finset.mem_Icc] at hs ⊢
    omega
  · intro t _
    simp
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      show j - 1 - t = j - (t + 1) by omega]
    split_ifs <;> first | rfl | omega

/-- If `φ` on a submodule `N` agrees with `ψ` on the ambient module, so do their powers. -/
theorem Submodule.coe_pow_apply_of_coe_apply {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {N : Submodule R V} {φ : Module.End R N} {ψ : Module.End R V}
    (h : ∀ y : N, (φ y : V) = ψ y) (k : ℕ) (x : N) : ((φ ^ k) x : V) = (ψ ^ k) x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]

/-- On the maximal generalized eigenspace `V_μ` of `f`, the trace of `f ^ m` is `dim V_μ · μ ^ m`:
there `f - μ` is nilpotent, hence so is `f ^ m - μ ^ m`. -/
theorem Module.End.trace_restrict_pow_maxGenEigenspace {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (f : Module.End ℂ V) (μ : ℂ) (m : ℕ)
    (hf : Set.MapsTo (f ^ m) (f.maxGenEigenspace μ) (f.maxGenEigenspace μ)) :
    LinearMap.trace ℂ _ ((f ^ m).restrict hf) =
      Module.finrank ℂ (f.maxGenEigenspace μ) * μ ^ m := by
  have hg : Set.MapsTo f (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ
  let g := f.restrict hg
  have hpow : (f ^ m).restrict hf = g ^ m := LinearMap.ext fun x => Subtype.ext <|
    (Submodule.coe_pow_apply_of_coe_apply (fun _ => rfl) m x).symm
  have hnil : IsNilpotent (g - μ • 1) := by
    rw [Module.End.isNilpotent_iff_of_finite]
    rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace μ x).1 hx
    refine ⟨k, Subtype.ext ?_⟩
    rw [Submodule.coe_pow_apply_of_coe_apply (ψ := f - μ • 1) (fun _ => rfl), hk]
    rfl
  have hc : Commute g (μ • 1) := (Commute.one_right g).smul_right μ
  have hnil' : IsNilpotent (g ^ m - (μ • 1) ^ m) := by
    rw [← hc.geom_sum₂_mul m]
    exact Commute.isNilpotent_mul_left (Commute.sum_left _ _ _ fun i _ =>
      ((Commute.pow_left (Commute.sub_right (Commute.refl g) hc) i).mul_left
        (Commute.pow_left (Commute.sub_right hc.symm (Commute.refl _)) _))) hnil
  rw [hpow, ← sub_add_cancel (g ^ m) ((μ • 1) ^ m), map_add,
    (LinearMap.isNilpotent_trace_of_isNilpotent hnil').eq_zero, zero_add, _root_.smul_pow,
    one_pow, map_smul, LinearMap.trace_one, smul_eq_mul, mul_comm]

/-- Over `ℂ`, the trace of `f ^ m` is the sum of the `m`-th powers of the roots of the
characteristic polynomial of `f`, via the decomposition into generalized eigenspaces. -/
theorem Module.End.trace_pow_eq_sum_roots_charpoly {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) (m : ℕ) :
    LinearMap.trace ℂ V (f ^ m) = (f.charpoly.roots.map (· ^ m)).sum := by
  classical
  have hint : DirectSum.IsInternal f.maxGenEigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.independent_maxGenEigenspace
      f.iSup_maxGenEigenspace_eq_top
  have hsub : {μ | f.maxGenEigenspace μ ≠ ⊥} ⊆ f.charpoly.roots.toFinset := by
    intro μ hμ
    have hpos : 0 < Module.finrank ℂ (f.maxGenEigenspace μ) := Submodule.one_le_finrank_iff.2 hμ
    rw [LinearMap.finrank_maxGenEigenspace_eq] at hpos
    simpa [Multiset.mem_toFinset, ← Polynomial.count_roots, Multiset.count_pos] using hpos
  have hfin : {μ | f.maxGenEigenspace μ ≠ ⊥}.Finite := (Finset.finite_toSet _).subset hsub
  have hmaps : ∀ μ, Set.MapsTo (f ^ m) (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.pow_right (Commute.refl f) m)
  rw [LinearMap.trace_eq_sum_trace_restrict' hint hfin hmaps]
  simp_rw [Module.End.trace_restrict_pow_maxGenEigenspace]
  rw [Finset.sum_subset (s₂ := f.charpoly.roots.toFinset) (fun μ hμ => hsub (by simpa using hμ))
    (fun μ _ hμ => by simp_all), Finset.sum_multiset_map_count]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [LinearMap.finrank_maxGenEigenspace_eq, ← Polynomial.count_roots, nsmul_eq_mul]

/-- Theorem 4.7.1 of the book, used on p. 390: the trace of `A ^ m` is the sum of the `m`-th
powers of the eigenvalues of `A`, counted with algebraic multiplicity. (Mathlib has the case
`m = 1`, `Matrix.trace_eq_sum_roots_charpoly`.) -/
@[enumerative_combinatorics "lem_3_21_p390_trace_pow"]
theorem trace_pow_eq_sum_roots_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (m : ℕ) : (A ^ m).trace = (A.charpoly.roots.map (· ^ m)).sum := by
  rw [← Matrix.charpoly_toLin', ← Module.End.trace_pow_eq_sum_roots_charpoly, ← Matrix.toLin'_pow,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ n), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

/-- The number of closed walks of length `n` starting at the vertices satisfying `P` is the trace
of `Aⁿ` restricted to those vertices. -/
theorem finsum_card_closedWalks_eq_trace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Prop) [DecidablePred P] (n : ℕ) :
    ∑ᶠ (t : V) (_ : P t), Nat.card {w : G.Walk t t // w.length = n} =
      (G.adjMatrix ℕ ^ n * Matrix.diagonal fun t => if P t then 1 else 0).trace := by
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter P) fun _ => by simp,
    Matrix.trace, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, SimpleGraph.adjMatrix_pow_apply_eq_card_walk,
    ← Nat.card_eq_fintype_card]
  split_ifs <;> simp [Set.coe_ofPred]

/-- The number of closed walks of length `n` in `G` is the trace of `Aⁿ`. -/
theorem sum_card_closedWalks_eq_trace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    ((∑ t, Nat.card {w : G.Walk t t // w.length = n} : ℕ) : ℂ) = (G.adjMatrix ℂ ^ n).trace := by
  rw [Matrix.trace, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.diag_apply, SimpleGraph.adjMatrix_pow_apply_eq_card_walk, ← Nat.card_eq_fintype_card]
  rfl

/-- Adjacent vertices of `P_{j-1,j}` lie in different levels. -/
theorem IsDifferential.posetRank_eq_iff_of_twoLevelHasse_adj (h : IsDifferential α r) {j : ℕ}
    (hj : 1 ≤ j) {x y : ↥(rankLevel α (j - 1) ∪ rankLevel α j)}
    (hxy : (twoLevelHasse α j).Adj x y) : posetRank y.1 = j ↔ posetRank x.1 = j - 1 := by
  have hx := x.2
  have hy := y.2
  simp only [Set.mem_union, rankLevel, Set.mem_ofPred_eq] at hx hy
  simp only [twoLevelHasse, SimpleGraph.comap_adj, Function.Embedding.subtype_apply,
    SimpleGraph.hasse_adj] at hxy
  rcases hxy with hc | hc <;> have := h.isGraded.posetRank_covBy hc <;> omega

/-- Step in the proof of Corollary 3.21.13 (p. 390): exactly half of the closed walks of length
`2m > 0` in `P_{j-1,j}` start at an element of `P_j`; equivalently as many start in `P_j` as in
`P_{j-1}`. -/
@[enumerative_combinatorics "lem_3_21_p390_half_walks"]
theorem IsDifferential.card_closedWalks_upper_eq_lower (h : IsDifferential α r) (j : ℕ)
    (hj : 1 ≤ j) {m : ℕ} (hm : 0 < m) :
    ∑ᶠ (t : ↥(rankLevel α (j - 1) ∪ rankLevel α j)) (_ : posetRank t.1 = j),
        Nat.card {w : (twoLevelHasse α j).Walk t t // w.length = 2 * m} =
      ∑ᶠ (t : ↥(rankLevel α (j - 1) ∪ rankLevel α j)) (_ : posetRank t.1 = j - 1),
        Nat.card {w : (twoLevelHasse α j).Walk t t // w.length = 2 * m} := by
  classical
  have := ((h.finite_rankLevel (j - 1)).union (h.finite_rankLevel j)).fintype
  set A := (twoLevelHasse α j).adjMatrix ℕ
  rw [finsum_card_closedWalks_eq_trace, finsum_card_closedWalks_eq_trace]
  have hcomm : A * Matrix.diagonal (fun t => if posetRank t.1 = j then 1 else 0) =
      Matrix.diagonal (fun t => if posetRank t.1 = j - 1 then 1 else 0) * A := by
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hxy : (twoLevelHasse α j).Adj x y
    · simp [h.posetRank_eq_iff_of_twoLevelHasse_adj hj hxy, mul_comm]
    · simp [A, SimpleGraph.adjMatrix_apply, hxy]
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
  rw [hk, pow_succ, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← pow_succ', pow_succ]

/-- `X² - c` is a nonzero polynomial. -/
theorem X_sq_sub_C_ne_zero (c : ℂ) : (Polynomial.X ^ 2 - Polynomial.C c : Polynomial ℂ) ≠ 0 :=
  Polynomial.X_pow_sub_C_ne_zero two_pos c

/-- Power sums of roots are additive over products of nonzero polynomials. -/
theorem sum_roots_map_pow_mul {p q : Polynomial ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    ((p * q).roots.map (· ^ k)).sum = (p.roots.map (· ^ k)).sum + (q.roots.map (· ^ k)).sum := by
  rw [Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.map_add, Multiset.sum_add]

/-- Power sums of roots are additive over finite products of nonzero polynomials. -/
theorem sum_roots_map_pow_prod {ι : Type*} {s : Finset ι} {f : ι → Polynomial ℂ}
    (hf : ∀ i ∈ s, f i ≠ 0) (k : ℕ) :
    ((∏ i ∈ s, f i).roots.map (· ^ k)).sum = ∑ i ∈ s, ((f i).roots.map (· ^ k)).sum := by
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 hf), Multiset.map_bind,
    Multiset.sum_bind, Finset.sum_eq_multiset_sum]

/-- Power sums of the roots of `pᵉ` are `e` times those of `p`. -/
theorem sum_roots_map_pow_pow (p : Polynomial ℂ) (e k : ℕ) :
    ((p ^ e).roots.map (· ^ k)).sum = e • (p.roots.map (· ^ k)).sum := by
  rw [Polynomial.roots_pow, Multiset.map_nsmul, Multiset.sum_nsmul]

/-- The positive power sums of the roots of `Xᵃ` vanish. -/
theorem sum_roots_map_pow_X_pow {k : ℕ} (hk : 0 < k) (a : ℕ) :
    (((Polynomial.X : Polynomial ℂ) ^ a).roots.map (· ^ k)).sum = 0 := by
  simp [Multiset.map_nsmul, Multiset.sum_nsmul, zero_pow hk.ne']

/-- The roots `±√c` of `X² - c` have `2m`-th power sum `2 cᵐ`. -/
theorem sum_roots_map_pow_X_sq_sub_C (c : ℂ) (m : ℕ) :
    ((Polynomial.X ^ 2 - Polynomial.C c).roots.map (· ^ (2 * m))).sum = 2 * c ^ m := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have hfac : (Polynomial.X ^ 2 - Polynomial.C c : Polynomial ℂ) =
      (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (-z)) := by
    rw [← hz, Polynomial.C_pow, Polynomial.C_neg]
    ring
  rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero z)
    (Polynomial.X_sub_C_ne_zero (-z))), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.singleton_add, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, Even.neg_pow (even_two_mul m), ← hz]
  ring

/-- Corollary 3.21.13: for `m > 0`, the number of closed walks of length `2m` in `P_{j-1,j}`
starting (and ending) at an element of `P_j` is `∑_{s=1}^j (p_{j-s} - p_{j-s-1}) (rs)^m`, with
`p_{-1} = 0`. (In the proof on p. 390 the book misprints the size `p_{j-1} + p_j` of
`P_{j-1,j}` as `p_{s-1} + p_s`.) -/
@[enumerative_combinatorics "cor_3_21_13"]
theorem IsDifferential.card_closedWalks_twoLevelHasse (h : IsDifferential α r) (j : ℕ)
    (hj : 1 ≤ j) {m : ℕ} (hm : 0 < m) :
    ∑ᶠ (t : ↥(rankLevel α (j - 1) ∪ rankLevel α j)) (_ : posetRank t.1 = j),
        Nat.card {w : (twoLevelHasse α j).Walk t t // w.length = 2 * m} =
      ∑ s ∈ Finset.Icc 1 j,
        ((rankLevel α (j - s)).ncard - if s = j then 0 else (rankLevel α (j - s - 1)).ncard) *
          (r * s) ^ m := by
  classical
  have := ((h.finite_rankLevel (j - 1)).union (h.finite_rankLevel j)).fintype
  have hhalf := h.card_closedWalks_upper_eq_lower j hj hm
  have hsplit :
      (∑ᶠ (t : ↥(rankLevel α (j - 1) ∪ rankLevel α j)) (_ : posetRank t.1 = j),
        Nat.card {w : (twoLevelHasse α j).Walk t t // w.length = 2 * m}) +
      (∑ᶠ (t : ↥(rankLevel α (j - 1) ∪ rankLevel α j)) (_ : posetRank t.1 = j - 1),
        Nat.card {w : (twoLevelHasse α j).Walk t t // w.length = 2 * m}) =
      ∑ t, Nat.card {w : (twoLevelHasse α j).Walk t t // w.length = 2 * m} := by
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter fun t => posetRank t.1 = j)
        fun _ => by simp,
      finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter fun t => posetRank t.1 = j - 1)
        fun _ => by simp,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have ht := t.2
    simp only [Set.mem_union, rankLevel, Set.mem_ofPred_eq] at ht
    split_ifs <;> omega
  have htr := sum_card_closedWalks_eq_trace (twoLevelHasse α j) (2 * m)
  rw [trace_pow_eq_sum_roots_charpoly, h.charpoly_adjMatrix_twoLevelHasse j hj,
    sum_roots_map_pow_mul (pow_ne_zero _ Polynomial.X_ne_zero)
      (Finset.prod_ne_zero_iff.2 fun s _ => pow_ne_zero _ (X_sq_sub_C_ne_zero _)),
    sum_roots_map_pow_X_pow (Nat.mul_pos two_pos hm), zero_add, sum_roots_map_pow_prod
      fun s _ => pow_ne_zero _ (X_sq_sub_C_ne_zero _)] at htr
  simp_rw [sum_roots_map_pow_pow, sum_roots_map_pow_X_sq_sub_C] at htr
  rw [← hsplit, ← hhalf] at htr
  have h2 : ((2 * ∑ᶠ (t : ↥(rankLevel α (j - 1) ∪ rankLevel α j)) (_ : posetRank t.1 = j),
        Nat.card {w : (twoLevelHasse α j).Walk t t // w.length = 2 * m} : ℕ) : ℂ) =
      ((2 * ∑ s ∈ Finset.Icc 1 j,
        ((rankLevel α (j - s)).ncard - if s = j then 0 else (rankLevel α (j - s - 1)).ncard) *
          (r * s) ^ m : ℕ) : ℂ) := by
    rw [two_mul, htr]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [nsmul_eq_mul]
    ring
  have := Nat.cast_injective h2
  omega

end EnumerativeCombinatorics
