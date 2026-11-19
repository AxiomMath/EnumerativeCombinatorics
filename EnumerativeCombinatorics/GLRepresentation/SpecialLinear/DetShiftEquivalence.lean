/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Classification.CharacterEquivalence
public import EnumerativeCombinatorics.GLRepresentation.SpecialLinear.XiSchurBasis

/-!
# Equivalence of representations of `SL(n, ℂ)`

Theorem A2.5, third sentence (Stanley, *Enumerative Combinatorics* Vol. 2, p. 445): if
`ℓ(λ) = n`, the restrictions of `φ^λ` and `φ^{(λ_1 - λ_n, …, λ_{n-1} - λ_n, 0)}` to `SL(n, ℂ)`
are equivalent. The proof twists `φ^μ` by `det^{λ_n}`, which multiplies its character by
`(x_1 ⋯ x_n)^{λ_n}` and turns `s_μ` into `s_λ`, and applies Theorem A2.4 (II).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Module

noncomputable section

variable {n : ℕ}

section

/-! ## `x_1 ⋯ x_n` as a Laurent monomial -/

/-- `e_n(x_1, …, x_n) = x_1 ⋯ x_n`. -/
theorem esymm_self_eq_prod_X : esymm (Fin n) ℂ n = ∏ i, X i := by
  have h : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [esymm, h, Finset.sum_singleton]

/-- `(x_1 ⋯ x_n)^c` as a Laurent polynomial is the monomial `x^{(c, …, c)}`. -/
theorem toLaurentMv_esymm_pow (c : ℕ) :
    toLaurentMv n (esymm (Fin n) ℂ n ^ c) =
      AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm fun _ => (c : ℤ)) (1 : ℂ) := by
  have hX : ∀ i : Fin n, toLaurentMv n (X i) =
      AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) (1 : ℂ) := by
    intro i
    simp [toLaurentMv, X, MvPolynomial.monomial, AddMonoidAlgebra.mapDomain_single]
  rw [esymm_self_eq_prod_X, map_pow, map_prod]
  simp only [hX, AddMonoidAlgebra.prod_single]
  have he : (c • ∑ i : Fin n, Finsupp.single i (1 : ℤ)) =
      Finsupp.equivFunOnFinite.symm fun _ => (c : ℤ) := by
    ext j
    simp [Finsupp.single_apply]
  simp [he]

/-! ## Adding full columns to a partition -/

/-- A Young diagram with at most `n` rows contains exactly the cells `(i, j)` with `i < n` and
`j < λ_i` (rows `0`-indexed). -/
theorem mem_iff_of_colLen_le {D : YoungDiagram} (hD : D.colLen 0 ≤ n) {i j : ℕ} :
    (i, j) ∈ D ↔ i < n ∧ j < D.rowLen i := by
  refine ⟨fun h => ⟨?_, YoungDiagram.mem_iff_lt_rowLen.1 h⟩,
    fun h => YoungDiagram.mem_iff_lt_rowLen.2 h.2⟩
  have h0 : (i, 0) ∈ D := D.isLowerSet (show ((i, 0) : ℕ × ℕ) ≤ (i, j) from ⟨le_rfl, by simp⟩) h
  exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1 h0) hD

/-- The partition `μ^{(k)} = (μ_1 + k, …, μ_n + k)`: `μ` truncated to its first `n` rows, with
`k` full columns of length `n` added on the left. -/
def addCols (mu : YoungDiagram) (n k : ℕ) : YoungDiagram where
  cells := (Finset.range n ×ˢ Finset.range (mu.rowLen 0 + k)).filter
    fun c => c.2 < mu.rowLen c.1 + k
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at ha ⊢
    have h1 := mu.rowLen_anti b.1 a.1 hba.1
    have h2 := mu.rowLen_anti 0 b.1 (Nat.zero_le _)
    have h3 := hba.2
    exact ⟨⟨lt_of_le_of_lt hba.1 ha.1.1, by omega⟩, by omega⟩

/-- The cells of `μ^{(k)}` are the `(i, j)` with `i < n` and `j < μ_i + k` (rows `0`-indexed). -/
theorem mem_addCols {mu : YoungDiagram} {k i j : ℕ} :
    (i, j) ∈ addCols mu n k ↔ i < n ∧ j < mu.rowLen i + k := by
  change (i, j) ∈ (Finset.range n ×ˢ Finset.range (mu.rowLen 0 + k)).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  have := mu.rowLen_anti 0 i (Nat.zero_le _)
  omega

/-- For `i < n`, row `i` of `μ^{(k)}` has length `μ_i + k`. -/
theorem rowLen_addCols {mu : YoungDiagram} {k i : ℕ} (hi : i < n) :
    (addCols mu n k).rowLen i = mu.rowLen i + k := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_addCols]
  simp [hi]

/-- `μ^{(k)}` has at most `n` rows. -/
theorem colLen_addCols_le {mu : YoungDiagram} {k : ℕ} : (addCols mu n k).colLen 0 ≤ n := by
  by_contra h
  have hmem : (n, 0) ∈ addCols mu n k := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
  exact lt_irrefl n (mem_addCols.1 hmem).1

/-- Adding no columns to a partition with at most `n` rows leaves it unchanged. -/
theorem addCols_zero {mu : YoungDiagram} (hmu : mu.colLen 0 ≤ n) : addCols mu n 0 = mu := by
  ext ⟨i, j⟩
  change (i, j) ∈ addCols mu n 0 ↔ (i, j) ∈ mu
  rw [mem_addCols, mem_iff_of_colLen_le hmu, add_zero]

/-- `(x_1 ⋯ x_n)^k s_μ(x_1, …, x_n) = s_{μ^{(k)}}(x_1, …, x_n)` for `ℓ(μ) ≤ n`. -/
theorem esymm_pow_mul_schurPoly {mu : YoungDiagram} (hmu : mu.colLen 0 ≤ n) (k : ℕ) :
    esymm (Fin n) ℂ n ^ k * schurPoly ℂ n mu = schurPoly ℂ n (addCols mu n k) := by
  induction k with
  | zero => simp [addCols_zero hmu]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih]
    exact esymm_mul_schurPoly_eq_schurPoly_of_rowLen_eq_add_one _ _
      colLen_addCols_le
      (fun i hi => by rw [rowLen_addCols hi, rowLen_addCols hi, add_assoc]) colLen_addCols_le

end

section


/-- Theorem A2.5, third sentence (p. 445): if `ℓ(λ) = n`, then
`φ^λ = φ^{(λ_1 - λ_n, λ_2 - λ_n, …, 0)}` as representations of `SL(n, ℂ)`. The partition `μ`
with `μ_i = λ_i - λ_n` (`i ≤ n`, so at most `n` parts) is `λ` with its `λ_n` full columns of
length `n` removed; rows are `0`-indexed, so `λ_n` is `lam.rowLen (n - 1)`. `X` and `Y` are
polynomial representations of `GL(n, ℂ)` with characters `s_λ(x_1, …, x_n)` and
`s_μ(x_1, …, x_n)`. (For `n = 0` both partitions are empty and the statement holds as written.) -/
@[enumerative_combinatorics "thm_7A2_5c"]
theorem nonempty_equiv_restrictSL_of_colLen_eq {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (lam mu : YoungDiagram) (hlam : lam.colLen 0 = n)
    (hmu : ∀ i < n, mu.rowLen i + lam.rowLen (n - 1) = lam.rowLen i) (hmu' : mu.colLen 0 ≤ n)
    (X : Representation ℂ (GL (Fin n) ℂ) V) (Y : Representation ℂ (GL (Fin n) ℂ) W)
    (hX : IsPolynomialRep X) (hY : IsPolynomialRep Y)
    (hXchar : charLaurent X = toLaurentMv n (schurPoly ℂ n lam))
    (hYchar : charLaurent Y = toLaurentMv n (schurPoly ℂ n mu)) :
    Nonempty ((restrictSL X).Equiv (restrictSL Y)) := by
  set c := lam.rowLen (n - 1)
  have hcols : addCols mu n c = lam := by
    ext ⟨i, j⟩
    change (i, j) ∈ addCols mu n c ↔ (i, j) ∈ lam
    rw [mem_addCols, mem_iff_of_colLen_le hlam.le]
    exact and_congr_right fun hi => by rw [hmu i hi]
  have hchar : charLaurent X = charLaurent (detTwist Y c) := by
    rw [charLaurent_detTwist, hYchar, hXchar, ← toLaurentMv_esymm_pow, ← map_mul,
      esymm_pow_mul_schurPoly hmu', hcols]
  obtain ⟨e⟩ := (nonempty_equiv_iff_charLaurent_eq
    (isRationalRep_of_isPolynomialRep hX)
    (isRationalRep_of_isPolynomialRep (isPolynomialRep_detTwist hY c))).2 hchar
  refine ⟨Representation.Equiv.mk e.toLinearEquiv fun g => ?_⟩
  ext v
  have h := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap
    (Matrix.SpecialLinearGroup.toGL g) v
  have hdet : Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL g) = 1 := by
    ext
    simp
  simp only [detTwist, hdet, one_zpow, Units.val_one, one_smul, MonoidHom.coe_mk,
    OneHom.coe_mk] at h
  exact h

end

end

end EnumerativeCombinatorics
