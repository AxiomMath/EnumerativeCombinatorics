/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.RowList
public import EnumerativeCombinatorics.YoungTableau.DualRSK.Content
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf
public import EnumerativeCombinatorics.YoungTableau.PartitionYoungDiagram
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity
public import EnumerativeCombinatorics.YoungTableau.DualRSK

/-!
# The dual Cauchy identity from the dual RSK algorithm

This file proves the coefficients of the dual Cauchy identity
`∏_{i,j} (1 + x_i y_j) = ∑_λ s_λ(x) s_{λ'}(y)` (Theorem 7.14.3 of
[Stanley, *Enumerative Combinatorics* Vol. 2]) from Theorem 7.14.2: the dual
RSK algorithm is a bijection from `(0,1)`-matrices onto pairs `(Tᵗ, Q)` of tableaux of transposed
shapes (taken here as a hypothesis), and it sends `row(A)`, `col(A)` to the types of `Q` and `T`
(`tabContent_eq_colSums_and_rowSums_of_rskStar_eq`).

## Main results

* `EnumerativeCombinatorics.zeroOneMatrixCount_eq_sum_kostka_mul_kostka`:
  `M_{αβ} = ∑_{λ ⊢ |α|} K_{λα} K_{λ'β}`, the coefficient form of the dual Cauchy identity.

## Implementation notes

The coefficient of `x^α y^β` of the sum is the finite sum `∑_{λ ⊢ |α|} K_{λα} K_{λ'β}`, since
`K_{λα} = 0` unless `|λ| = |α|`; so the family of coefficients has finite support and converges
in every topology on `R`.

## The dual Cauchy identity

With Theorem 7.14.2 (`rskStar_bijective`, in `EnumerativeCombinatorics.YoungTableau.DualRSK`)
this gives Theorem 7.14.3 itself,
`hasSum_schurFun_mul_schurFun_transpose_dualCauchyKernel`: `∏_{i,j} (1 + x_i y_j) =
∑_{λ ∈ Par} s_λ(x) s_{λ'}(y)`, the sum converging coefficientwise.

## References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp

open scoped MvPowerSeries.WithPiTopology

noncomputable section

/-! ### Tableaux of a given type -/

/-- There are finitely many tableaux of a given shape and type. -/
theorem finite_tabContent_eq (μ : YoungDiagram) (α : ℕ →₀ ℕ) :
    Finite {T : SemistandardYoungTableau μ // ∀ k, tabContent T k = α k} := by
  classical
  have hmem : ∀ (T : {T : SemistandardYoungTableau μ // ∀ k, tabContent T k = α k})
      (c : μ.cells), T.1 c.1.1 c.1.2 ∈ α.support := by
    intro T c
    rw [Finsupp.mem_support_iff, ← T.2, tabContent, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    exact ⟨c.1, Finset.mem_filter.mpr ⟨c.2, rfl⟩⟩
  refine Finite.of_injective (fun T (c : μ.cells) => (⟨T.1 c.1.1 c.1.2, hmem T c⟩ : α.support))
    fun T T' hT => Subtype.ext ?_
  ext i j
  by_cases hij : (i, j) ∈ μ
  · exact congrArg Subtype.val (congrFun hT ⟨(i, j), hij⟩)
  · rw [T.1.zeros hij, T'.1.zeros hij]

/-! ### Reading a tableau as a list of rows -/

/-- The row lists of a filling `F` of a diagram `ν`: row `i` is `F i 0, …, F i (ν_i - 1)`. -/
def fillingRows (ν : YoungDiagram) (F : ℕ → ℕ → ℕ) : List (List ℕ) :=
  ν.rowLens.mapIdx fun i l => (List.range l).map (F i)

/-- `ssytRows T` is `fillingRows` of the entries of `T`. -/
theorem ssytRows_eq_fillingRows {ν : YoungDiagram} (T : SemistandardYoungTableau ν) :
    ssytRows T = fillingRows ν fun i j => T i j :=
  rfl

/-- `ssytCols T` is `fillingRows` of the transposed entries of `T` on the transposed shape. -/
theorem ssytCols_eq_fillingRows {ν : YoungDiagram} (T : SemistandardYoungTableau ν) :
    ssytCols T = fillingRows ν.transpose fun j i => T i j :=
  rfl

/-- The rows of `fillingRows ν F` have the lengths of the rows of `ν`. -/
theorem map_length_fillingRows (ν : YoungDiagram) (F : ℕ → ℕ → ℕ) :
    (fillingRows ν F).map List.length = ν.rowLens := by
  apply List.ext_getElem
  · simp [fillingRows]
  · intro i _ _
    simp [fillingRows]

/-- The row lists of a filling determine the shape. -/
theorem eq_of_fillingRows_eq {ν ν' : YoungDiagram} {F G : ℕ → ℕ → ℕ}
    (h : fillingRows ν F = fillingRows ν' G) : ν = ν' := by
  apply rowLens_injective
  rw [← map_length_fillingRows ν F, ← map_length_fillingRows ν' G, h]

/-- The row lists of a filling determine the filling on the cells of the diagram. -/
theorem apply_eq_of_fillingRows_eq {ν : YoungDiagram} {F G : ℕ → ℕ → ℕ}
    (h : fillingRows ν F = fillingRows ν G) {i j : ℕ} (hij : (i, j) ∈ ν) : F i j = G i j := by
  have hi : i < ν.rowLens.length := by
    rw [YoungDiagram.length_rowLens]
    exact YoungDiagram.mem_iff_lt_colLen.mp (ν.up_left_mem le_rfl (Nat.zero_le j) hij)
  have hj : j < ν.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hij
  have := congrArg (fun L : List (List ℕ) => L[i]?.bind (·[j]?)) h
  simpa [fillingRows, List.getElem?_mapIdx, List.getElem?_eq_getElem hi, hj] using this

/-- A tableau and its shape are determined by its row lists. -/
theorem exists_eq_and_eq_of_ssytRows_eq {μ μ' : YoungDiagram} {Q : SemistandardYoungTableau μ}
    {Q' : SemistandardYoungTableau μ'} (h : ssytRows Q = ssytRows Q') :
    ∃ hμ : μ = μ', hμ ▸ Q = Q' := by
  obtain rfl : μ = μ' := eq_of_fillingRows_eq (F := fun i j => Q i j) (G := fun i j => Q' i j) h
  refine ⟨rfl, ?_⟩
  ext i j
  by_cases hij : (i, j) ∈ μ
  · exact apply_eq_of_fillingRows_eq (F := fun i j => Q i j) (G := fun i j => Q' i j) h hij
  · rw [Q.zeros hij, Q'.zeros hij]

/-- A tableau is determined by its column lists. -/
theorem eq_of_ssytCols_eq {ν : YoungDiagram} {T T' : SemistandardYoungTableau ν}
    (h : ssytCols T = ssytCols T') : T = T' := by
  ext i j
  by_cases hij : (i, j) ∈ ν
  · exact apply_eq_of_fillingRows_eq (F := fun j i => T i j) (G := fun j i => T' i j) h
      (YoungDiagram.mem_transpose.mpr hij)
  · rw [T.zeros hij, T'.zeros hij]

/-! ### Counting `(0,1)`-matrices by pairs of tableaux -/

/-- The pairs `(Q, T)` of tableaux of shapes `μ` and `μᵗ` and types `α` and `β`. -/
abbrev DualTableauPair (α β : ℕ →₀ ℕ) (μ : YoungDiagram) : Type :=
  {Q : SemistandardYoungTableau μ // ∀ k, tabContent Q k = α k} ×
    {T : SemistandardYoungTableau μ.transpose // ∀ k, tabContent T k = β k}

/-- Given Theorem 7.14.2, the `(0,1)`-matrices `A` with `row(A) = α` and `col(A) = β` are in
bijection with the pairs `(Q, T)` of tableaux of transposed shapes `μ, μᵗ` with `|μ| = |α|`,
`type(Q) = α` and `type(T) = β`. -/
theorem nonempty_equiv_sigma_dualTableauPair
    (h2a : (∀ A : ℕ × ℕ →₀ ℕ, IsZeroOneMatrix A →
      ∃ (μ : YoungDiagram) (T : SemistandardYoungTableau μ.transpose)
        (Q : SemistandardYoungTableau μ), rskStar A = (ssytCols T, ssytRows Q)) ∧
    ∀ (μ : YoungDiagram) (T : SemistandardYoungTableau μ.transpose)
      (Q : SemistandardYoungTableau μ),
      ∃! A : ℕ × ℕ →₀ ℕ, IsZeroOneMatrix A ∧ rskStar A = (ssytCols T, ssytRows Q))
    (α β : ℕ →₀ ℕ) :
    Nonempty ((Σ μ : {μ : YoungDiagram // μ.cells.card = α.degree}, DualTableauPair α β μ.1) ≃
      {A : ℕ × ℕ →₀ ℕ // IsZeroOneMatrix A ∧ rowSums A = α ∧ colSums A = β}) := by
  classical
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : (Σ μ : {μ : YoungDiagram // μ.cells.card = α.degree},
      DualTableauPair α β μ.1) → ℕ × ℕ →₀ ℕ, ∀ x, IsZeroOneMatrix (A₀ x) ∧
        rskStar (A₀ x) = (ssytCols x.2.2.1, ssytRows x.2.1.1) :=
    ⟨fun x => (h2a.2 x.1.1 x.2.2.1 x.2.1.1).exists.choose,
      fun x => (h2a.2 x.1.1 x.2.2.1 x.2.1.1).exists.choose_spec⟩
  have hsums : ∀ x, rowSums (A₀ x) = α ∧ colSums (A₀ x) = β := by
    intro x
    obtain ⟨hcol, hrow⟩ := tabContent_eq_colSums_and_rowSums_of_rskStar_eq (hA₀ x).2
    exact ⟨Finsupp.ext fun i => (hrow i).symm.trans (x.2.1.2 i),
      Finsupp.ext fun j => (hcol j).symm.trans (x.2.2.2 j)⟩
  refine ⟨Equiv.ofBijective (fun x => ⟨A₀ x, (hA₀ x).1, hsums x⟩) ⟨?_, ?_⟩⟩
  · rintro ⟨⟨μ, hμ⟩, ⟨Q, hQ⟩, ⟨T, hT⟩⟩ ⟨⟨μ', hμ'⟩, ⟨Q', hQ'⟩, ⟨T', hT'⟩⟩ h
    have hA : A₀ ⟨⟨μ, hμ⟩, ⟨Q, hQ⟩, ⟨T, hT⟩⟩ = A₀ ⟨⟨μ', hμ'⟩, ⟨Q', hQ'⟩, ⟨T', hT'⟩⟩ :=
      congrArg Subtype.val h
    have h' := (hA₀ ⟨⟨μ, hμ⟩, ⟨Q, hQ⟩, ⟨T, hT⟩⟩).2
    rw [hA, (hA₀ ⟨⟨μ', hμ'⟩, ⟨Q', hQ'⟩, ⟨T', hT'⟩⟩).2] at h'
    have hQQ : ssytRows Q = ssytRows Q' := (Prod.mk.inj h').2.symm
    obtain rfl : μ = μ' := (exists_eq_and_eq_of_ssytRows_eq hQQ).1
    obtain rfl : Q = Q' := (exists_eq_and_eq_of_ssytRows_eq hQQ).2
    obtain rfl := eq_of_ssytCols_eq (Prod.mk.inj h').1.symm
    rfl
  · rintro ⟨A, hA, hrow, hcol⟩
    obtain ⟨μ, T, Q, hAQT⟩ := h2a.1 A hA
    obtain ⟨hTc, hQc⟩ := tabContent_eq_colSums_and_rowSums_of_rskStar_eq hAQT
    have hQα : ∀ k, tabContent Q k = α k := fun k => (hQc k).trans (by rw [hrow])
    have hTβ : ∀ k, tabContent T k = β k := fun k => (hTc k).trans (by rw [hcol])
    let x : Σ μ : {μ : YoungDiagram // μ.cells.card = α.degree}, DualTableauPair α β μ.1 :=
      ⟨⟨μ, (degree_eq_card_of_tabContent_eq Q α hQα).symm⟩, ⟨Q, hQα⟩, ⟨T, hTβ⟩⟩
    exact ⟨x, Subtype.ext ((h2a.2 μ T Q).unique (hA₀ x) ⟨hA, hAQT⟩)⟩

/-- Given Theorem 7.14.2, `M_{αβ} = ∑_{λ ⊢ |α|} K_{λα} K_{λ'β}` (proof of Theorem 7.14.3). -/
theorem zeroOneMatrixCount_eq_sum_kostka_mul_kostka
    (h2a : (∀ A : ℕ × ℕ →₀ ℕ, IsZeroOneMatrix A →
      ∃ (μ : YoungDiagram) (T : SemistandardYoungTableau μ.transpose)
        (Q : SemistandardYoungTableau μ), rskStar A = (ssytCols T, ssytRows Q)) ∧
    ∀ (μ : YoungDiagram) (T : SemistandardYoungTableau μ.transpose)
      (Q : SemistandardYoungTableau μ),
      ∃! A : ℕ × ℕ →₀ ℕ, IsZeroOneMatrix A ∧ rskStar A = (ssytCols T, ssytRows Q))
    (α β : ℕ →₀ ℕ) :
    zeroOneMatrixCount α β = ∑ l : α.degree.Partition,
      kostka (youngDiagramOf l) α * kostka (youngDiagramOf l).transpose β := by
  obtain ⟨e⟩ := nonempty_equiv_sigma_dualTableauPair h2a α β
  have : ∀ μ, Finite (DualTableauPair α β μ) := fun μ =>
    have := finite_tabContent_eq μ α
    have := finite_tabContent_eq μ.transpose β
    inferInstance
  rw [zeroOneMatrixCount, ← Nat.card_congr e,
    ← Nat.card_congr (Equiv.sigmaCongrLeft (partitionEquivYoungDiagram α.degree)), Nat.card_sigma]
  exact Finset.sum_congr rfl fun _ _ => Nat.card_prod _ _

end

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp

open scoped MvPowerSeries.WithPiTopology

noncomputable section

/-! ### The dual Cauchy identity (Theorem 7.14.3) -/

/-- The dual Cauchy identity (Theorem 7.14.3, p. 332): `∏_{i,j} (1 + x_i y_j) =
∑_{λ ∈ Par} s_λ(x) s_{λ'}(y)`, the sum converging coefficientwise, over any commutative ring
with any topology. The product is the coefficientwise `dualCauchyKernel R`. -/
@[enumerative_combinatorics "thm_7_14_3"]
theorem hasSum_schurFun_mul_schurFun_transpose_dualCauchyKernel (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    HasSum (fun l : Par => xVars R (schurFun R (youngDiagramOf l.2)) *
      yVars R (schurFun R (youngDiagramOf l.2).transpose)) (dualCauchyKernel R) := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  obtain ⟨⟨α, β⟩, rfl⟩ := sumFinsuppEquivProdFinsupp.symm.surjective d
  simp_rw [coeff_sumFinsuppEquivProdFinsupp_symm_xVars_mul_yVars]
  have hval : coeff (sumFinsuppEquivProdFinsupp.symm (α, β)) (dualCauchyKernel R) =
      (zeroOneMatrixCount α β : R) := by
    change (zeroOneMatrixCount (sumFinsuppEquivProdFinsupp
      (sumFinsuppEquivProdFinsupp.symm (α, β))).1 (sumFinsuppEquivProdFinsupp
        (sumFinsuppEquivProdFinsupp.symm (α, β))).2 : R) = _
    rw [Equiv.apply_symm_apply]
  rw [hval]
  let S : Finset Par := Finset.univ.map ⟨Sigma.mk α.degree, sigma_mk_injective⟩
  have hS : ∀ l ∉ S, coeff α (schurFun R (youngDiagramOf l.2)) *
      coeff β (schurFun R (youngDiagramOf l.2).transpose) = 0 := by
    rintro ⟨n, l⟩ hl
    have hn : n ≠ α.degree := by
      rintro rfl
      exact hl (Finset.mem_map_of_mem _ (Finset.mem_univ l))
    have hk : kostka (youngDiagramOf l) α = 0 :=
      kostka_eq_zero_of_card_ne (by rwa [card_cells_youngDiagramOf])
    change (kostka (youngDiagramOf l) α : R) * _ = 0
    rw [hk, Nat.cast_zero, zero_mul]
  have hsum : HasSum (fun l : Par => coeff α (schurFun R (youngDiagramOf l.2)) *
      coeff β (schurFun R (youngDiagramOf l.2).transpose))
      (∑ l ∈ S, coeff α (schurFun R (youngDiagramOf l.2)) *
        coeff β (schurFun R (youngDiagramOf l.2).transpose)) :=
    hasSum_sum_of_ne_finset_zero hS
  convert hsum using 1
  rw [Finset.sum_map, zeroOneMatrixCount_eq_sum_kostka_mul_kostka rskStar_bijective,
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => Nat.cast_mul _ _

end

end EnumerativeCombinatorics
