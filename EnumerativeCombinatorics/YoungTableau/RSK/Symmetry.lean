/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.RSK
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity
public import EnumerativeCombinatorics.YoungTableau.GrowthDiagram
public import EnumerativeCombinatorics.YoungTableau.RSK.Transpose

/-!
# The symmetry theorem of RSK (Section 7.13)

## The symmetry of the RSK algorithm (Theorem 7.13.1, Corollaries 7.13.6, 7.13.7 and 7.13.9)

Section 7.13 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 324, 330-331:

* the reduction of Theorem 7.13.1 to two-line arrays with distinct entries (p. 324, the printed
  "[why?]"): the standardizations of the bottom lines of `w_A` and `w_{Aᵗ}` are inverse
  permutations, and column `k` of `w_A` sits, swapped, in the column of `w_{Aᵗ}` given by the
  standardization;
* the permutation case of Theorem 7.13.1 (p. 330): `w⁻¹ ↦ (Q, P)` when `w ↦ (P, Q)`;
* Theorem 7.13.1: `Aᵗ ↦ (Q, P)` when `A ↦ (P, Q)` under RSK;
* Corollary 7.13.6: `A` is symmetric iff `P = Q`;
* Corollary 7.13.7: `A ↦ P` is a bijection from the symmetric `ℕ`-matrices with `row(A) = α` to
  the SSYT of type `α`;
* the transpose of the permutation matrix of `w` is that of `w⁻¹` (proof of Corollary 7.13.9),
  and Corollary 7.13.9: `∑_{λ ⊢ n} f^λ` is the number of involutions in `𝔖_n`.

Indices are `0`-based: `A (i, j)` is the book's `a_{i+1, j+1}`, the variable `X i` is the book's
`x_{i+1}`, and tableau entries are the book's entries minus one. The transpose `transposeMat`, RSK
`rsk`, the two-line array `twoLineArray`, the standardization `stdWord`, the permutation matrix
`permNatMatrix`, row sums `rowSums`, Schur functions `schurFun` and `numSYT` are those of
`EnumerativeCombinatorics.Definitions`.

## Corollaries of the symmetry of RSK (Corollaries 7.13.6, 7.13.7, 7.13.9)

Section 7.13 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 330-331.
From the symmetry theorem `rsk (transposeMat A) = (rsk A).swap` (Theorem 7.13.1):

* an `ℕ`-matrix `A` is symmetric iff its RSK pair `(P, Q)` has `P = Q`;
* the transpose of the permutation matrix of `w` is that of `w⁻¹`, and RSK restricts to a
  bijection from the standard Young tableaux with `n` cells onto the involutions of `𝔖_n`.

### Main results

* `EnumerativeCombinatorics.transposeMat_permNatMatrix`
* `EnumerativeCombinatorics.transposeMat_eq_self_iff_rsk_fst_eq_snd`
* `EnumerativeCombinatorics.involutionOfSYT_bijective`

### References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finsupp

/-- RSK is injective on `ℕ`-matrices of finite support (Theorem 7.11.5). -/
theorem rsk_injective : Function.Injective rsk := by
  intro A B h
  obtain ⟨μ, P, Q, hA⟩ := rsk_bijective.1 A
  obtain ⟨C, -, hC⟩ := rsk_bijective.2 μ P Q
  exact (hC A hA).trans (hC B (h.symm.trans hA)).symm

/-- The transpose of a single-entry matrix. -/
theorem transposeMat_single (p : ℕ × ℕ) (m : ℕ) :
    transposeMat (single p m) = single p.swap m := by
  simp [transposeMat, equivMapDomain_single]

/-- The transpose of a sum of matrices. -/
theorem transposeMat_sum {ι : Type*} (s : Finset ι) (A : ι → ℕ × ℕ →₀ ℕ) :
    transposeMat (∑ i ∈ s, A i) = ∑ i ∈ s, transposeMat (A i) := by
  simp only [transposeMat, equivMapDomain_eq_mapDomain, mapDomain_finsetSum]

/-- The transpose of the permutation matrix of `w ∈ 𝔖_n` is the permutation matrix of `w⁻¹`
(proof of Corollary 7.13.9, p. 331: so the permutation matrix of `w` is symmetric iff
`w² = 1`). -/
@[enumerative_combinatorics "lem_7_13_p331_transpose_permMatrix"]
theorem transposeMat_permNatMatrix {n : ℕ} (w : Equiv.Perm (Fin n)) :
    transposeMat (permNatMatrix w) = permNatMatrix w⁻¹ := by
  rw [permNatMatrix, transposeMat_sum, permNatMatrix]
  simp only [transposeMat_single, Prod.swap_prod_mk]
  exact Fintype.sum_equiv w _ _ fun i => by simp

/-- The entries of a permutation matrix in a row `i < n`. -/
theorem permNatMatrix_apply_mk {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) (b : ℕ) :
    permNatMatrix w ((i : ℕ), b) = if b = w i then 1 else 0 := by
  rw [permNatMatrix, finsetSum_apply, Fintype.sum_eq_single i]
  · simp [single_apply, eq_comm]
  · intro k hk
    rw [single_apply, if_neg]
    exact fun h => hk (Fin.ext (Prod.mk.inj h).1)

/-- A permutation matrix is symmetric iff the permutation is an involution. -/
theorem transposeMat_permNatMatrix_eq_self_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    transposeMat (permNatMatrix w) = permNatMatrix w ↔ w * w = 1 := by
  rw [transposeMat_permNatMatrix, permNatMatrix_injective.eq_iff, inv_eq_iff_mul_eq_one]

open MvPowerSeries

/-! ### The reduction to distinct entries (p. 324) -/

/-- Let `w_A = (u / v)` be the two-line array of an `ℕ`-matrix `A` of finite support, of length
`n`, and `σ = stdWord v` its standardized bottom line. Then `w_{Aᵗ}` has length `n`, and for every
`k < n` its column in position `σ(k)` is the `k`-th column `(u_k, v_k)` of `w_A` turned upside
down, `(v_k, u_k)`: the equal columns of `w_{Aᵗ} = (v / u)_sorted` are matched with those of `w_A`
consistently with the standardization (p. 324; this makes the relabelling maps of Lemma 7.11.6
for `Aᵗ` those for `A` with the roles of `P` and `Q` exchanged). -/
@[enumerative_combinatorics "lem_7_13_p324_standardize_transpose_b"]
theorem length_twoLineArray_transposeMat_and_getD_stdWord (A : ℕ × ℕ →₀ ℕ) :
    (twoLineArray (transposeMat A)).length = (twoLineArray A).length ∧
      ∀ k < (twoLineArray A).length,
        (twoLineArray (transposeMat A)).getD
            ((stdWord ((twoLineArray A).map Prod.snd)).getD k 0) (0, 0) =
          ((twoLineArray A).getD k (0, 0)).swap := by
  rw [twoLineArray_transposeMat_eq_ofFn, ← List.ofFn_getElem_eq_map,
    stdWord_ofFn]
  refine ⟨by simp, fun k hk => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk, keyRank_lt, dite_true,
    Option.getD_some]
  have key : ∀ (f : Fin (twoLineArray A).length → ℕ) (h),
      (keyRankPerm f).symm ⟨keyRank f ⟨k, hk⟩, h⟩ = ⟨k, hk⟩ := fun f h => by
    rw [show (⟨keyRank f ⟨k, hk⟩, h⟩ : Fin _) = keyRankPerm f ⟨k, hk⟩ from rfl,
      Equiv.symm_apply_apply]
  simp [key, List.getElem?_eq_getElem hk]

/-- Let `w_A = (u / v)` be the two-line array of an `ℕ`-matrix `A` of finite support, of length
`n`. The standardization of its bottom line `v` and the standardization of the bottom line of
`w_{Aᵗ} = (v / u)_sorted` are inverse permutations of `0, …, n - 1`: there is `σ ∈ 𝔖_n` with
`stdWord v = (σ 0, …, σ (n - 1))` and `stdWord (bottom line of w_{Aᵗ}) = (σ⁻¹ 0, …, σ⁻¹ (n - 1))`
(the printed "[why?]" of p. 324, "we may assume `u` and `v` have no repeated elements"). -/
@[enumerative_combinatorics "lem_7_13_p324_standardize_transpose"]
theorem exists_perm_stdWord_twoLineArray_transposeMat (A : ℕ × ℕ →₀ ℕ) :
    ∃ σ : Equiv.Perm (Fin (twoLineArray A).length),
      stdWord ((twoLineArray A).map Prod.snd) = List.ofFn (fun k => (σ k : ℕ)) ∧
        stdWord ((twoLineArray (transposeMat A)).map Prod.snd) =
          List.ofFn (fun k => (σ⁻¹ k : ℕ)) := by
  refine ⟨keyRankPerm fun i => ((twoLineArray A)[i]).2, ?_, ?_⟩
  · rw [← List.ofFn_getElem_eq_map, stdWord_ofFn]
    rfl
  · rw [twoLineArray_transposeMat_eq_ofFn, List.map_ofFn, stdWord_ofFn]
    congr 1
    funext j
    obtain ⟨k, rfl⟩ := (keyRankPerm fun i : Fin (twoLineArray A).length =>
      ((twoLineArray A)[i]).2).surjective j
    rw [Function.comp_def, keyRank_apply_perm]
    simp only [Equiv.symm_apply_apply, Prod.snd_swap, Equiv.Perm.inv_def]
    rw [← Fin.card_Iio]
    congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact toLex_fst_keyRankPerm_lt_iff (toLex_getElem_twoLineArray_le A) l k

/-! ### Theorem 7.13.1 and Corollaries 7.13.6-7.13.7 (pp. 324, 330) -/

/-- If `w ∈ 𝔖_n` and `w →RSK (P, Q)`, then `w⁻¹ →RSK (Q, P)`: RSK of the permutation matrix of
`w⁻¹` is RSK of that of `w` with the two tableaux exchanged (the second proof of Theorem 7.13.1,
p. 330: `P_w = Q_{w⁻¹}` and `Q_w = P_{w⁻¹}`). -/
@[enumerative_combinatorics "lem_7_13_p330_rsk_inv"]
theorem rsk_permNatMatrix_inv {n : ℕ} (w : Equiv.Perm (Fin n)) :
    rsk (permNatMatrix w⁻¹) = (rsk (permNatMatrix w)).swap := by
  rw [rsk_permNatMatrix_eq_growth, rsk_permNatMatrix_eq_growth]
  simp only [growthP, growthQ, growthDiagram_inv, Prod.swap_prod_mk]

/-- If `A` is an `ℕ`-matrix of finite support and `A →RSK (P, Q)`, then `Aᵗ →RSK (Q, P)`
(Theorem 7.13.1, p. 324). -/
@[enumerative_combinatorics "thm_7_13_1"]
theorem rsk_transposeMat (A : ℕ × ℕ →₀ ℕ) : rsk (transposeMat A) = (rsk A).swap := by
  obtain ⟨hlen, hcol⟩ := length_twoLineArray_transposeMat_and_getD_stdWord A
  obtain ⟨σ, hσA, hσT⟩ := exists_perm_stdWord_twoLineArray_transposeMat A
  have hstd : standardize (twoLineArray A) = twoLineArray (permNatMatrix σ) := by
    rw [twoLineArray_permNatMatrix, standardize, hσA]
  have hstd' : standardize (twoLineArray (transposeMat A)) =
      twoLineArray (permNatMatrix σ⁻¹) := by
    rw [twoLineArray_permNatMatrix, standardize, hσT, hlen]
  have hswap : rskList (standardize (twoLineArray (transposeMat A))) =
      (rskList (standardize (twoLineArray A))).swap := by
    rw [hstd, hstd']
    exact rsk_permNatMatrix_inv σ
  -- entries of the standardized tableaux are `< n`
  have hQ : ∀ x ∈ (rskList (standardize (twoLineArray A))).2.flatten,
      x < (twoLineArray A).length := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (mem_flatten_rskList_snd _ hx)
    rw [standardize] at hp
    exact List.mem_range.1 (List.of_mem_zip hp).1
  have hP : ∀ x ∈ (rskList (standardize (twoLineArray A))).1.flatten,
      x < (twoLineArray A).length := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (mem_flatten_rskList_fst _ hx)
    rw [standardize, hσA] at hp
    obtain ⟨k, hk⟩ := List.mem_ofFn.1 (List.of_mem_zip hp).2
    rw [← hk]
    exact (σ k).2
  have hgetσ : ∀ k : Fin (twoLineArray A).length,
      (stdWord ((twoLineArray A).map Prod.snd)).getD k 0 = σ k := by
    intro k
    rw [hσA, List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [rsk, rsk, rskList_twoLineArray_eq_relabel A,
    rskList_twoLineArray_eq_relabel (transposeMat A), hswap]
  simp only [Prod.swap]
  congr 1
  · -- the first tableau: `Q̃` relabelled
    refine List.map_congr_left fun row hrow => List.map_congr_left fun x hx => ?_
    have hxn := hQ x (List.mem_flatten.2 ⟨row, hrow, hx⟩)
    set k : Fin (twoLineArray A).length := ⟨x, hxn⟩
    have hidx : (stdWord ((twoLineArray (transposeMat A)).map Prod.snd)).idxOf x = σ k := by
      rw [hσT, show x = (k : ℕ) from rfl, idxOf_ofFn_perm, inv_inv]
    rw [hidx, ← hgetσ k, getD_map_snd, hcol k k.2, getD_map_fst]
    rfl
  · -- the second tableau: `P̃` relabelled
    refine List.map_congr_left fun row hrow => List.map_congr_left fun y hy => ?_
    have hyn := hP y (List.mem_flatten.2 ⟨row, hrow, hy⟩)
    set k : Fin (twoLineArray A).length := σ⁻¹ ⟨y, hyn⟩
    have hy' : y = (stdWord ((twoLineArray A).map Prod.snd)).getD k 0 := by
      rw [hgetσ k]
      simp [k]
    have hidx : (stdWord ((twoLineArray A).map Prod.snd)).idxOf y = k := by
      rw [hσA, show y = ((⟨y, hyn⟩ : Fin _) : ℕ) from rfl, idxOf_ofFn_perm]
    rw [hidx]
    conv_lhs => rw [hy']
    rw [getD_map_fst, hcol k k.2, getD_map_snd]
    rfl

/-- If `A` is an `ℕ`-matrix of finite support and `A →RSK (P, Q)`, then `A` is symmetric
(`A = Aᵗ`) if and only if `P = Q` (Corollary 7.13.6, p. 330). -/
@[enumerative_combinatorics "cor_7_13_6"]
theorem transposeMat_eq_self_iff_rsk_fst_eq_snd (A : ℕ × ℕ →₀ ℕ) :
    transposeMat A = A ↔ (rsk A).1 = (rsk A).2 :=
  ⟨fun h => congrArg Prod.fst (h ▸ rsk_transposeMat A),
    fun h => rsk_injective ((rsk_transposeMat A).trans (Prod.ext h.symm h))⟩

/-- Let `α = (α₁, α₂, …)` with `αᵢ ∈ ℕ` and `∑ αᵢ < ∞` (here `α : ℕ →₀ ℕ`, `α i` the book's
`α_{i+1}`). The map `A ↦ P`, where `A = Aᵗ →RSK (P, P)`, is a bijection from the symmetric
`ℕ`-matrices with `row(A) = α` to the SSYT of type `α`: every symmetric `A` with `row(A) = α` has
`A →RSK (P, P)` for an SSYT `P` of type `α`, and every SSYT `P` of type `α` is the insertion
tableau of exactly one symmetric `A` with `row(A) = α` (Corollary 7.13.7, p. 330). -/
@[enumerative_combinatorics "cor_7_13_7"]
theorem rsk_symmetric_rowSums_bijective (α : ℕ →₀ ℕ) :
    (∀ A : ℕ × ℕ →₀ ℕ, transposeMat A = A → rowSums A = α →
      ∃ (μ : YoungDiagram) (P : SemistandardYoungTableau μ),
        (∀ k, tabContent P k = α k) ∧ rsk A = (ssytRows P, ssytRows P)) ∧
    ∀ (μ : YoungDiagram) (P : SemistandardYoungTableau μ), (∀ k, tabContent P k = α k) →
      ∃! A : ℕ × ℕ →₀ ℕ, transposeMat A = A ∧ rowSums A = α ∧ (rsk A).1 = ssytRows P := by
  refine ⟨fun A hA hα => ?_, fun μ P hP => ?_⟩
  · obtain ⟨μ, P, Q, hPQ⟩ := rsk_bijective.1 A
    have hsym := (transposeMat_eq_self_iff_rsk_fst_eq_snd A).1 hA
    rw [hPQ] at hsym
    have hPP : rsk A = (ssytRows P, ssytRows P) := hPQ.trans (Prod.ext rfl hsym.symm)
    refine ⟨μ, P, fun k => ?_, hPP⟩
    rw [(tabContent_of_rsk_eq A P P hPP).2 k, hα]
  · obtain ⟨A, hA, hAu⟩ := rsk_bijective.2 μ P P
    refine ⟨A, ⟨?_, ?_, by rw [hA]⟩, ?_⟩
    · exact (transposeMat_eq_self_iff_rsk_fst_eq_snd A).2 (by rw [hA])
    · ext i
      rw [← (tabContent_of_rsk_eq A P P hA).2 i, hP]
    · rintro B ⟨hB, -, hB1⟩
      have hB2 := (transposeMat_eq_self_iff_rsk_fst_eq_snd B).1 hB
      exact hAu B (Prod.ext hB1 (hB2.symm.trans hB1))

/-! ### Corollary 7.13.9 (pp. 330-331) -/

/-- The map sending a standard Young tableau `P` of shape `λ ⊢ n` to the involution
`w ∈ 𝔖_n` with `w →RSK (P, P)`. -/
noncomputable def involutionOfSYT
    (n : ℕ)
    (x : Σ l : n.Partition, StandardYoungTableau (youngDiagramOf l)) :
    {w : Equiv.Perm (Fin n) // w * w = 1} :=
  let h := (rsk_permNatMatrix n).2 (youngDiagramOf x.1) x.2.1 x.2.1
    ((bijOn_youngDiagramOf n).mapsTo (Set.mem_univ x.1)) x.2.2 x.2.2
  ⟨h.choose, (transposeMat_permNatMatrix_eq_self_iff _).1 <|
    (transposeMat_eq_self_iff_rsk_fst_eq_snd _).2 (by rw [h.choose_spec.1])⟩

/-- The involution attached to `P` has RSK pair `(P, P)`. -/
theorem rsk_permNatMatrix_involutionOfSYT
    (n : ℕ)
    (x : Σ l : n.Partition, StandardYoungTableau (youngDiagramOf l)) :
    rsk (permNatMatrix (involutionOfSYT n x).1) = (ssytRows x.2.1, ssytRows x.2.1) :=
  ((rsk_permNatMatrix n).2 (youngDiagramOf x.1) x.2.1 x.2.1
    ((bijOn_youngDiagramOf n).mapsTo (Set.mem_univ x.1)) x.2.2 x.2.2).choose_spec.1

/-- RSK restricts to a bijection from the standard Young tableaux with `n` cells (indexed by
`λ ⊢ n`) onto the involutions of `𝔖_n`. -/
theorem involutionOfSYT_bijective
    (n : ℕ) :
    Function.Bijective (involutionOfSYT n) := by
  constructor
  · rintro ⟨l, P, hP⟩ ⟨l', P', hP'⟩ h
    have h₁ := rsk_permNatMatrix_involutionOfSYT n ⟨l, P, hP⟩
    rw [h, rsk_permNatMatrix_involutionOfSYT] at h₁
    obtain ⟨hl, hPP⟩ := Sigma.mk.inj_iff.1 (ssytRows_injective P' P (congrArg Prod.fst h₁))
    obtain rfl := (bijOn_youngDiagramOf n).injOn (Set.mem_univ _) (Set.mem_univ _) hl
    obtain rfl := eq_of_heq hPP
    rfl
  · rintro ⟨w, hw⟩
    obtain ⟨μ, P, Q, hμ, hP, hQ, hPQ⟩ := (rsk_permNatMatrix n).1 w
    have hsym := (transposeMat_eq_self_iff_rsk_fst_eq_snd _).1
      ((transposeMat_permNatMatrix_eq_self_iff w).2 hw)
    rw [hPQ] at hsym
    obtain ⟨l, -, rfl⟩ := (bijOn_youngDiagramOf n).surjOn hμ
    refine ⟨⟨l, P, hP⟩, Subtype.ext <| permNatMatrix_injective <| rsk_injective ?_⟩
    rw [rsk_permNatMatrix_involutionOfSYT, hPQ]
    exact Prod.ext rfl hsym

/-- `∑_{λ ⊢ n} f^λ = #{w ∈ 𝔖_n : w² = 1}`, the number of involutions in `𝔖_n`
(Corollary 7.13.9, pp. 330-331). -/
@[enumerative_combinatorics "cor_7_13_9"]
theorem sum_numSYT_eq_card_involutions (n : ℕ) :
    ∑ l : n.Partition, numSYT (youngDiagramOf l) =
      Fintype.card {w : Equiv.Perm (Fin n) // w * w = 1} := by
  have hbij := involutionOfSYT_bijective n
  have hfin : Finite (Σ l : n.Partition, StandardYoungTableau (youngDiagramOf l)) :=
    Finite.of_injective _ hbij.1
  have hfib : ∀ l : n.Partition, Finite (StandardYoungTableau (youngDiagramOf l)) :=
    fun l => Finite.of_injective
      (Sigma.mk (β := fun l : n.Partition => StandardYoungTableau (youngDiagramOf l)) l)
      sigma_mk_injective
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_of_bijective _ hbij, Nat.card_sigma]
  rfl

end EnumerativeCombinatorics
