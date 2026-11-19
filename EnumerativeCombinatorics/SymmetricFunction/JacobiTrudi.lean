/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Schur.SkewAdjoint
public import EnumerativeCombinatorics.SymmetricFunction.Omega
public import EnumerativeCombinatorics.SymmetricFunction.Omega.Involution
public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.JacobiTrudi.FirstProof

/-!
# The Jacobi-Trudi identities (Section 7.16)

Corollary 7.16.2 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 344, the
dual Jacobi-Trudi identity in this file, follows
from the Jacobi-Trudi identity (Theorem 7.16.1) for `λ'/μ'` by applying `ω`: `ω` is a ring
endomorphism of `Λ`, so it commutes with determinants of matrices with entries in `Λ`, and
`ω s_{λ'/μ'} = s_{λ/μ}`, `ω h_k = e_k`. This file has these facts about `ω`.

Section 7.16 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 342-344:

* the polynomial `h(m; γ, 0)` of Section 2.7 of Volume 1 (`chainSum`) is the complete homogeneous
  symmetric polynomial `h_m(x_0, …, x_γ)` (the First Proof of Theorem 7.16.1, p. 342);
* the Jacobi-Trudi identity `s_{λ/μ} = det(h_{λ_i - μ_j - i + j})_{i,j=1}^n` for `ℓ(λ) ≤ n` and
  `μ ⊆ λ` (Theorem 7.16.1, (7.68));
* the dual Jacobi-Trudi identity `s_{λ/μ} = det(e_{λ'_i - μ'_j - i + j})_{i,j=1}^n` for `λ_1 ≤ n`
  and `μ ⊆ λ` (Corollary 7.16.2, (7.70)).

The variables are `0`-indexed (the book's `x_i` is `X (i - 1)`), and so are the rows and columns
of shapes and the indices of the determinants: the book's `λ_{i+1}` is `lam.rowLen i`, its
`λ'_{i+1}` is `lam.colLen i`. The integer-indexed `h_k`, `e_k` (zero for `k < 0`) are `hsymmInt`
and `esymmInt` of `EnumerativeCombinatorics.Definitions`.

## Main results

* `EnumerativeCombinatorics.omegaInvolution_det`: `ω (det M) = det (ω M)` for a square
  matrix `M` of symmetric functions.
* `EnumerativeCombinatorics.omegaInvolution_hsymmInt`: `ω h_k = e_k` for every integer `k`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable (R : Type*) [CommRing R]

/-- `ω` commutes with the determinant of a square matrix whose entries are symmetric functions,
since it is a ring endomorphism of `Λ_R`. -/
theorem omegaInvolution_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPowerSeries ℕ R)) (hM : ∀ i j, M i j ∈ symmetricFunctions R) :
    omegaInvolution R M.det = (M.map (omegaInvolution R)).det := by
  obtain ⟨hmem, hmul, hone, -⟩ := omega_spec R
  let φ : symmetricFunctions R →+* symmetricFunctions R :=
    { toFun f := ⟨omegaInvolution R f, hmem f f.2⟩
      map_one' := Subtype.ext hone
      map_mul' f g := Subtype.ext (hmul f f.2 g g.2)
      map_zero' := Subtype.ext (map_zero _)
      map_add' f g := Subtype.ext (map_add _ _ _) }
  let M' : Matrix ι ι (symmetricFunctions R) := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hM' : M = (symmetricFunctions R).val.toRingHom.mapMatrix M' := by
    ext i j
    rfl
  have hval : ∀ x, omegaInvolution R ((symmetricFunctions R).val x) =
      (symmetricFunctions R).val (φ x) := fun _ => rfl
  rw [hM', ← RingHom.map_det]
  change omegaInvolution R ((symmetricFunctions R).val M'.det) = _
  rw [hval, ← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.map_det]
  congr 1

/-- `h_k ∈ Λ_R` for every integer `k`. -/
theorem hsymmInt_mem_symmetricFunctions (k : ℤ) : hsymmInt R k ∈ symmetricFunctions R := by
  unfold hsymmInt
  split_ifs
  · exact zero_mem _
  · exact (hsymmFun_mem_symmetricFunctionsDeg R k.toNat).1

/-- `ω h_k = e_k` for every integer `k` (both sides vanish for `k < 0`). -/
theorem omegaInvolution_hsymmInt (k : ℤ) : omegaInvolution R (hsymmInt R k) = esymmInt R k := by
  unfold hsymmInt esymmInt
  split_ifs
  · exact map_zero _
  · exact omegaInvolution_hsymmFun R k.toNat

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

/-- The polynomial `h(m; γ, 0) = ∑ x_{k_1} ⋯ x_{k_m}`, `γ ≥ k_1 ≥ ⋯ ≥ k_m ≥ 0`, of Section 2.7 is
the complete homogeneous symmetric polynomial `h_m(x_0, …, x_γ)` in the variables `X 0, …, X γ`
(the book's `x_1, …, x_{γ+1}`), and `0` for `m < 0` (p. 342, First Proof of Theorem 7.16.1). -/
@[enumerative_combinatorics "lem_7_16_p342_chainSum_eq_hsymm"]
theorem chainSum_zero_eq_rename_hsymm (m : ℤ) (γ : ℕ) :
    chainSum m γ 0 =
      if m < 0 then 0
      else MvPolynomial.rename Fin.val (MvPolynomial.hsymm (Fin (γ + 1)) ℤ m.toNat) :=
  open MvPolynomial Finset in by
  split_ifs with hm
  · exact chainSum_of_neg hm γ 0
  simp only [chainSum, hm, if_false, zero_le, implies_true, and_true]
  rw [hsymm, map_sum]
  have := sum_antitone_eq_sum_sym m.toNat γ
    (fun t => (t.map fun i : Fin (γ + 1) => (X (i : ℕ) : MvPolynomial ℕ ℤ)).prod)
  convert this using 2 with k _ s
  · rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  · rw [map_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun i _ => rename_X _ _

variable (R : Type*) [CommRing R]

/-- **Theorem 7.16.1**, the Jacobi-Trudi identity (7.68) (p. 342): if `ℓ(λ) ≤ n` and `μ ⊆ λ`, then
`s_{λ/μ} = det(h_{λ_i - μ_j - i + j})_{i,j=1}^n`, with `h_0 = 1` and `h_k = 0` for `k < 0`. The
Lean indices `i, j` are the book's shifted by one, so the `(i, j)` entry is
`h_{λ_{i+1} - μ_{j+1} - i + j}`. -/
@[enumerative_combinatorics "thm_7_16_1"]
theorem skewSchurFun_eq_det_hsymmInt {n : ℕ} (lam mu : YoungDiagram) (hlam : lam.colLen 0 ≤ n)
    (hmu : mu ≤ lam) :
    skewSchurFun R lam mu =
      (Matrix.of fun i j : Fin n =>
        hsymmInt R ((lam.rowLen i : ℤ) - mu.rowLen j - (i : ℕ) + (j : ℕ))).det :=
  open MvPolynomial Finset in by
  -- reversing the variables `x_0, …, x_γ` fixes `h(k; γ, 0) = h_k(x_0, …, x_γ)`
  have hrev (k : ℤ) (γ : ℕ) : rename (revVar γ) (chainSum k γ 0) = chainSum k γ 0 := by
    rw [chainSum_zero_eq_rename_hsymm]
    split_ifs
    · exact map_zero _
    · rw [rename_rename]
      have : revVar γ ∘ Fin.val = Fin.val ∘ (Fin.revPerm : Equiv.Perm (Fin (γ + 1))) := by
        funext i
        have := i.isLt
        simp only [Function.comp_apply, revVar, Fin.revPerm_apply, Fin.val_rev]
        split_ifs <;> omega
      rw [this, ← rename_rename, hsymm_isSymmetric _ _ _ Fin.revPerm]
  -- the sum of the monomials `x^T` of the semistandard tableaux `T` of shape `λ/μ` with entries
  -- `≤ γ` is `det(h(λ_i - μ_j - i + j; γ, 0))`, by the Lindström-Gessel-Viennot theorem
  have hsum (γ : ℕ) :
      ∑ T ∈ (boundedTableaux_finite (mu := mu) hlam γ).toFinset,
          ∏ p ∈ lam.cells \ mu.cells, (X (T p.1 p.2) : MvPolynomial ℕ ℤ) =
        (Matrix.of fun i j : Fin n =>
          chainSum ((lam.rowLen i : ℤ) - mu.rowLen j - (i : ℕ) + (j : ℕ)) γ 0).det := by
    have h := finsum_prod_X_sub_eq_det_chainSum (γ := γ) hlam hmu
    rw [finsum_mem_eq_finite_toFinset_sum _ (boundedTableaux_finite hlam γ)] at h
    have h2 := congrArg (rename (revVar γ)) h
    rw [map_sum, AlgHom.map_det] at h2
    have hR : (rename (revVar γ)).mapMatrix (Matrix.of fun i j : Fin n =>
        chainSum ((shiftedRows n lam j : ℤ) - shiftedRows n mu i) γ 0) =
        (Matrix.of fun i j : Fin n =>
          chainSum ((lam.rowLen i : ℤ) - mu.rowLen j - (i : ℕ) + (j : ℕ)) γ 0).transpose := by
      refine Matrix.ext fun i j => ?_
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.transpose_apply, hrev, shiftedRows_apply]
      congr 1
      have := i.isLt
      have := j.isLt
      push_cast [Nat.sub_sub, Nat.cast_sub (by omega : 1 + (i : ℕ) ≤ n),
        Nat.cast_sub (by omega : 1 + (j : ℕ) ≤ n)]
      ring
    rw [hR, Matrix.det_transpose] at h2
    rw [← h2]
    refine sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [prod_cells_sdiff_eq hlam, map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine prod_congr rfl fun c _ => ?_
    rw [rename_X, revVar_sub (hT i c)]
    rfl
  ext d
  set γ := d.support.sup id
  have hd : ∀ k ∈ d.support, k ≤ γ := fun k hk => le_sup (f := id) hk
  set ψ : MvPolynomial ℕ ℤ →+* MvPowerSeries ℕ R :=
    (MvPolynomial.coeToMvPowerSeries.ringHom).comp (MvPolynomial.map (Int.castRingHom R))
  have hψ : ∀ (p : MvPolynomial ℕ ℤ) e, MvPowerSeries.coeff e (ψ p) = ((coeff e p : ℤ) : R) :=
    fun p e => by simp [ψ, coeff_map]
  rw [coeff_det_eq_coeff_det (M' := ψ.mapMatrix (Matrix.of fun i j : Fin n =>
    chainSum ((lam.rowLen i : ℤ) - mu.rowLen j - (i : ℕ) + (j : ℕ)) γ 0)) ?_]
  · rw [← RingHom.map_det, hψ, ← hsum γ, coeff_sum_prod_X hlam γ hd]
    simp only [Int.cast_natCast]
    rfl
  · intro i j e he
    have he' : ∀ k ∈ e.support, k ≤ γ := fun k hk => hd k (Finsupp.support_mono he hk)
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, hψ,
      chainSum_zero_eq_rename_hsymm, hsymmInt]
    split_ifs with hk
    · simp
    · rw [coeff_rename_val_hsymm γ _ he']
      change (if e.degree = _ then 1 else 0) = _
      split_ifs <;> simp

/-- **Corollary 7.16.2**, the dual Jacobi-Trudi identity (7.70) (p. 344): if `μ ⊆ λ` and
`λ_1 ≤ n`, then `s_{λ/μ} = det(e_{λ'_i - μ'_j - i + j})_{i,j=1}^n`, with `e_0 = 1` and `e_k = 0`
for `k < 0`. The Lean indices `i, j` are the book's shifted by one, so the `(i, j)` entry is
`e_{λ'_{i+1} - μ'_{j+1} - i + j}`, and `λ'_{i+1}` is the length of column `i` of `λ`. -/
@[enumerative_combinatorics "cor_7_16_2"]
theorem skewSchurFun_eq_det_esymmInt {n : ℕ} (lam mu : YoungDiagram) (hlam : lam.rowLen 0 ≤ n)
    (hmu : mu ≤ lam) :
    skewSchurFun R lam mu =
      (Matrix.of fun i j : Fin n =>
        esymmInt R ((lam.colLen i : ℤ) - mu.colLen j - (i : ℕ) + (j : ℕ))).det := by
  -- apply `ω` to the Jacobi-Trudi identity for `λ'/μ'`
  have h := skewSchurFun_eq_det_hsymmInt R (n := n) lam.transpose mu.transpose
    (by rwa [YoungDiagram.colLen_transpose]) (YoungDiagram.transpose_le_iff.2 hmu)
  simp only [YoungDiagram.rowLen_transpose] at h
  have h2 := congrArg (omegaInvolution R) h
  rw [omegaInvolution_skewSchurFun, YoungDiagram.transpose_transpose,
    YoungDiagram.transpose_transpose] at h2
  rw [h2, omegaInvolution_det]
  · congr 1
    ext i j : 1
    exact omegaInvolution_hsymmInt R _
  · exact fun _ _ => hsymmInt_mem_symmetricFunctions R _

end EnumerativeCombinatorics
