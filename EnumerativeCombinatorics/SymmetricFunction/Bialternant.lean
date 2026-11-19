/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Omega.Involution
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Kostka
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity
public import EnumerativeCombinatorics.YoungTableau.DualRSK
public import EnumerativeCombinatorics.SymmetricFunction.DualCauchyIdentity
public import EnumerativeCombinatorics.SymmetricFunction.OmegaSchur
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.RestrictVars
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf
public import EnumerativeCombinatorics.SymmetricFunction.Bialternant.StripTableau
public import EnumerativeCombinatorics.SymmetricFunction.Bialternant.Alternant

/-!
# Schur functions as quotients of alternants (Section 7.15)

Lemmas for Section 7.15 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
pp. 335-337: Kostka numbers vanish off the right degree, the first column of an SSYT, the empty
shape, the unitriangularity of the matrix `(K_{ρ'μ})`, and `e_μ = ∑_ρ K_{ρ'μ} s_ρ` (which is `ω`
applied to `h_μ = ∑_ρ K_{ρμ} s_ρ`).

Section 7.15 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 335-337: the
Schur polynomial `s_λ(x_1, …, x_n)` is the restriction of the Schur function `s_λ` to `n`
variables, which vanishes when `ℓ(λ) > n`; the expansion (7.58)
`a_{ν+δ} e_μ = ∑_λ K_{λ'/ν', μ} a_{λ+δ}` in `n` variables; and the bialternant formula
`a_{λ+δ} = a_δ s_λ(x_1, …, x_n)` (Theorem 7.15.1), stated as a product so that it holds over any
commutative ring.

Variables are `0`-indexed: the book's `x_i` is `X (i - 1)`, and the `i`-th entry of an exponent
vector `Fin n → ℕ` is the book's `(i + 1)`-st.

The case of `n` variables of Corollary 7.15.3 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 337: for a shape `ν`, a partition `μ ⊢ m` and `n ≥ |ν| + m`,
`s_ν(x_1, …, x_n) e_μ(x_1, …, x_n) = ∑_{λ ⊢ |ν| + m} K_{λ'/ν', μ} s_λ(x_1, …, x_n)`, over any
commutative ring. Corollary 7.15.3 itself, `schurFun_mul_esymmPartFun`, is in
`EnumerativeCombinatorics.SymmetricFunction.Schur.SkewAdjoint`: a series is determined by its
restrictions to all large numbers of variables.

Following the book, we divide (7.58), `a_{ν+δ} e_μ = ∑_λ K_{λ'/ν', μ} a_{λ+δ}` in `n`
variables, by the Vandermonde determinant `a_δ` using the bialternant formula
`a_{λ+δ} = a_δ s_λ(x_1, …, x_n)` (Theorem 7.15.1).

## Main results

* `EnumerativeCombinatorics.eq_zero_of_sum_kostka_transpose_nsmul_eq_zero`: the
  unitriangularity of `(K_{ρ'μ})`.
* `EnumerativeCombinatorics.esymmPartFun_eq_sum_kostka_transpose_smul_schurFun`:
  `e_μ = ∑_ρ K_{ρ'μ} s_ρ`.

* `EnumerativeCombinatorics.alternant_staircase_mem_nonZeroDivisors`: `a_δ` is a
  non-zero-divisor in `R[x_1, …, x_n]`, for any commutative ring `R`.
* `EnumerativeCombinatorics.schurPoly_mul_esymmPart`: (7.59) in `n ≥ |ν| + m`
  variables.

## Implementation notes

The unitriangularity of `(K_{ρ'μ})` is used as an induction along dominance order on the
conjugate partitions, which needs no matrix inverse and so works over any commutative ring.

The Schur polynomial is the restriction `r_n(s_λ)` since `s_λ` is homogeneous of degree `|λ|`; it
vanishes when `ℓ(λ) > n`, the entries of an SSYT strictly increasing down its first column.
(7.58) is proved by multiplying by the factors `e_{μ_1}, e_{μ_2}, …` one at a time: the number of
strict chains from `ν + δ` ending at `λ + δ` is `K_{λ'/ν', μ}`. The bialternant formula follows by
comparing two expansions of `a_δ e_μ(x_1, …, x_n)` for `μ ⊢ |λ|`: the case `ν = ∅` of (7.58) and
`a_δ` times the restriction of `e_μ = ∑_ρ K_{ρ'μ} s_ρ`, and inverting the unitriangular matrix
`(K_{ρ'μ})` by an induction along dominance order, which works over any commutative ring.

Over an arbitrary commutative ring the division by `a_δ` is a cancellation: each factor
`x_i - x_j` (`i < j`) of `a_δ = ∏_{i<j} (x_i - x_j)` has leading coefficient `1` for the
lexicographic monomial order, so `a_δ` is a non-zero-divisor.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries

variable (R : Type*) [CommRing R]

/-- The Kostka number `K_{λα}` vanishes unless `|α| = |λ|`. -/
theorem kostka_eq_zero_of_degree_ne {lam : YoungDiagram} {d : ℕ →₀ ℕ}
    (hd : d.degree ≠ lam.cells.card) : kostka lam d = 0 := by
  rw [kostka, Nat.card_eq_zero]
  exact Or.inl ⟨fun T => hd (degree_eq_card_of_tabContent_eq T.1 d T.2)⟩

/-- The entries of the first column of an SSYT are at least their row indices. -/
theorem le_entry_zero {lam : YoungDiagram} (T : SemistandardYoungTableau lam) :
    ∀ i, i < lam.colLen 0 → i ≤ T i 0
  | 0, _ => Nat.zero_le _
  | i + 1, hi => by
    have hmem : (i + 1, 0) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr hi
    have : T i 0 < T (i + 1) 0 := T.col_strict (Nat.lt_succ_self i) hmem
    have := le_entry_zero T i (by omega)
    omega

/-! ### The bialternant formula -/

/-- Skew tableaux of shape `λ/∅` are tableaux of shape `λ`: `K_{λ/∅, α} = K_{λα}`. -/
theorem skewKostka_bot (lam : YoungDiagram) (α : ℕ →₀ ℕ) : skewKostka lam ⊥ α = kostka lam α := by
  rw [skewKostka, kostka]
  refine Nat.card_congr (Equiv.subtypeEquiv (SkewSemistandardYoungTableau.equivOfBot lam) ?_)
  intro T
  simp only [SkewSemistandardYoungTableau.content, tabContent, YoungDiagram.cells_bot,
    Finset.sdiff_empty]
  rfl

/-- The empty diagram has no rows. -/
theorem colLen_bot : (⊥ : YoungDiagram).colLen 0 = 0 := by
  by_contra h
  exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero h))

/-- `∅ + δ = δ`. -/
theorem shiftedRows_bot (n : ℕ) : shiftedRows n ⊥ = staircase n := by
  funext i
  rw [shiftedRows, Nat.add_eq_right]
  by_contra h
  exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h))

/-- The unitriangularity of the matrix `(K_{ρ'μ})`: if `∑_{ρ ∈ S} K_{ρ'μ} D_ρ = 0` for every
partition `μ ⊢ k`, then `D_ρ = 0` for every `ρ ∈ S`. By induction along dominance order on the
conjugates: `K_{ρ'σ'} ≠ 0` forces `σ' ≤ ρ'`, and `K_{σ'σ'} = 1`. -/
theorem eq_zero_of_sum_kostka_transpose_nsmul_eq_zero {M : Type*} [AddCommGroup M] {k : ℕ}
    (S : Finset k.Partition) (D : k.Partition → M)
    (h : ∀ μ : k.Partition,
      ∑ ρ ∈ S, kostka (youngDiagramOf ρ).transpose (partitionExp μ) • D ρ = 0) :
    ∀ σ ∈ S, D σ = 0 := by
  set τ : k.Partition → k.Partition := partitionConjugate
  have hτ : ∀ σ, youngDiagramOf (τ σ) = (youngDiagramOf σ).transpose :=
    youngDiagramOf_partitionConjugate
  have hτinj : ∀ ρ σ, τ ρ = τ σ → ρ = σ := fun ρ σ h =>
    youngDiagramOf_injective k (transpose_injective (by rw [← hτ, ← hτ, h]))
  let r : k.Partition → k.Partition → Prop := fun ρ σ => DominanceLE (τ σ) (τ ρ) ∧ ρ ≠ σ
  have : IsTrans _ r := ⟨fun a b c hab hbc => ⟨DominanceLE.trans hbc.1 hab.1, fun hac => by
    subst hac
    exact hab.2 (hτinj _ _ (eq_of_dominanceLE_of_dominanceLE hbc.1 hab.1))⟩⟩
  have : Std.Irrefl r := ⟨fun a h => h.2 rfl⟩
  intro σ
  refine WellFounded.induction (C := fun σ => σ ∈ S → D σ = 0)
    (Finite.wellFounded_of_trans_of_irrefl r) σ fun σ ih hσ => ?_
  have hs := h (τ σ)
  rw [Finset.sum_eq_single_of_mem σ hσ] at hs
  · have h1 : kostka (youngDiagramOf σ).transpose (partitionExp (τ σ)) = 1 := by
      rw [← kostka_self (τ σ), hτ σ]
    rwa [h1, one_smul] at hs
  · intro ρ hρ hne
    by_cases hK : kostka (youngDiagramOf ρ).transpose (partitionExp (τ σ)) = 0
    · rw [hK, zero_smul]
    · rw [← hτ ρ] at hK
      rw [ih ρ ⟨dominanceLE_of_kostka_ne_zero hK, hne⟩ hρ, smul_zero]

/-- `e_μ = ∑_{ρ ⊢ m} K_{ρ'μ} s_ρ` (p. 335, "applying `ω` to (7.46) and replacing `λ` by `λ'`"):
apply `ω` to `h_μ = ∑_λ K_{λμ} s_λ`, using `ω h_μ = e_μ` and `ω s_λ = s_{λ'}`, and reindex the sum
by conjugation. -/
theorem esymmPartFun_eq_sum_kostka_transpose_smul_schurFun {m : ℕ} (μ : m.Partition) :
    esymmPartFun R μ =
      ∑ ρ : m.Partition,
        (kostka (youngDiagramOf ρ).transpose (partitionExp μ) : R) •
          schurFun R (youngDiagramOf ρ) := by
  rw [← omegaInvolution_hsymmPartFun, hsymmPartFun_eq_sum_kostka_smul_schurFun, map_sum,
    ← Equiv.sum_comp (Function.Involutive.toPerm _
      (show Function.Involutive (partitionConjugate (n := m)) from
        partitionConjugate_partitionConjugate))]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [map_smul, omegaInvolution_schurFun, Function.Involutive.coe_toPerm,
    youngDiagramOf_partitionConjugate, YoungDiagram.transpose_transpose]

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

variable (R : Type*) [CommRing R]

/-- The Schur polynomial `s_λ(x_1, …, x_n)` is a polynomial (p. 335): read as a power series in
`n` variables, it is the restriction `r_n(s_λ) = s_λ(x_1, …, x_n, 0, 0, …)` of the Schur
function `s_λ`. -/
@[enumerative_combinatorics "lem_7_15_p335_schurPoly_coe"]
theorem coe_schurPoly (n : ℕ) (lam : YoungDiagram) :
    (schurPoly R n lam : MvPowerSeries (Fin n) R) = restrictVars R n (schurFun R lam) := by
  ext β
  rw [MvPolynomial.coeff_coe, schurPoly, MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs with h
  · rfl
  · rw [restrictVars, MvPowerSeries.coeff_killCompl]
    change 0 = ((kostka lam _ : ℕ) : R)
    rw [kostka_eq_zero_of_degree_ne, Nat.cast_zero]
    rw [degree_embDomain]
    omega

/-- `s_λ(x_1, …, x_n) = 0` if `ℓ(λ) > n` (p. 336): the restriction of the Schur function `s_λ`
to `n` variables vanishes when `λ` has more than `n` rows. -/
@[enumerative_combinatorics "lem_7_15_p336_schur_restrict_eq_zero"]
theorem restrictVars_schurFun_eq_zero {n : ℕ} {lam : YoungDiagram} (hlam : n < lam.colLen 0) :
    restrictVars R n (schurFun R lam) = 0 := by
  ext β
  rw [restrictVars, MvPowerSeries.coeff_killCompl, map_zero]
  change ((kostka lam _ : ℕ) : R) = 0
  rw [kostka, Nat.card_eq_zero.mpr (Or.inl ⟨fun T => ?_⟩), Nat.cast_zero]
  have hmem : (n, 0) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr hlam
  have hge : n ≤ T.1 n 0 := le_entry_zero T.1 n hlam
  have hpos : 0 < tabContent T.1 (T.1 n 0) :=
    Finset.card_pos.mpr ⟨(n, 0), Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
  rw [T.2, Finsupp.embDomain_of_notMem_range] at hpos
  · exact absurd hpos (lt_irrefl 0)
  · rintro ⟨k, hk⟩
    have : (k : ℕ) < n := k.2
    simp only [Fin.valEmbedding_apply] at hk
    omega

/-- **(7.58)** (p. 337). In `n` variables, for `ν` with `ℓ(ν) ≤ n` and `μ ⊢ m`,
`a_{ν+δ} e_μ(x_1, …, x_n) = ∑_λ K_{λ'/ν', μ} a_{λ+δ}`, the sum over the partitions `λ` of
`|ν| + m` with `ℓ(λ) ≤ n` (the skew Kostka number vanishes for every other `λ`, and when
`ν' ⊄ λ'`). Its case `ν = ∅` is (7.56) (p. 335). -/
@[enumerative_combinatorics "lem_7_15_p337_eq7_58"]
theorem alternant_shiftedRows_mul_esymmPart {n : ℕ} {nu : YoungDiagram} (hnu : nu.colLen 0 ≤ n)
    {m : ℕ} (mu : m.Partition) :
    alternant R (shiftedRows n nu) * MvPolynomial.esymmPart (Fin n) R mu =
      ∑ lam : (nu.cells.card + m).Partition with (youngDiagramOf lam).colLen 0 ≤ n,
        (skewKostka (youngDiagramOf lam).transpose nu.transpose (partitionExp mu) : R) •
          alternant R (shiftedRows n (youngDiagramOf lam)) :=
  open MvPolynomial Finset in by
  classical
  set L := mu.parts.sort (· ≥ ·) with hL
  have hLsum : L.sum = m := by
    rw [← Multiset.sum_coe, hL, Multiset.sort_eq, mu.parts_sum]
  have hprod : MvPolynomial.esymmPart (Fin n) R mu = (L.map (esymm (Fin n) R)).prod := by
    rw [esymmPart, hL]
    conv_lhs => rw [← Multiset.sort_eq mu.parts (· ≥ ·)]
    rw [Multiset.map_coe, Multiset.prod_coe]
  set C := strictChains (shiftedRows n nu) L
  set N : (Fin n → ℕ) → ℕ := fun γ => (C.filter fun c => chainEnd (shiftedRows n nu) c = γ).card
  rw [hprod, alternant_mul_prod_esymm R (strictAnti_shiftedRows nu) L, Finset.sum_comp]
  have hK : ∀ lam ∈ (univ : Finset (nu.cells.card + m).Partition).filter
      (fun lam => (youngDiagramOf lam).colLen 0 ≤ n),
      (skewKostka (youngDiagramOf lam).transpose nu.transpose (partitionExp mu) : R) •
          alternant R (shiftedRows n (youngDiagramOf lam)) =
        N (shiftedRows n (youngDiagramOf lam)) •
          alternant R (shiftedRows n (youngDiagramOf lam)) := by
    intro lam hlam
    rw [skewKostka_partitionExp, ← hL,
      ← card_filter_strictChains L hnu (Finset.mem_filter.1 hlam).2, Nat.cast_smul_eq_nsmul]
  set F := (univ : Finset (nu.cells.card + m).Partition).filter
    (fun lam => (youngDiagramOf lam).colLen 0 ≤ n)
  have himg : ∑ lam ∈ F, N (shiftedRows n (youngDiagramOf lam)) •
      alternant R (shiftedRows n (youngDiagramOf lam)) =
      ∑ γ ∈ F.image (fun lam => shiftedRows n (youngDiagramOf lam)), N γ • alternant R γ := by
    refine (Finset.sum_image (f := fun γ => N γ • alternant R γ) fun p hp q hq hpq => ?_).symm
    exact youngDiagramOf_injective _ (shiftedRows_injective (Finset.mem_filter.1 hp).2
      (Finset.mem_filter.1 hq).2 hpq)
  rw [Finset.sum_congr rfl hK, himg]
  refine Finset.sum_subset (fun γ hγ => ?_) (fun γ _ hγ => ?_)
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hγ
    obtain ⟨ρ, hρ, hcard, hend⟩ := exists_chainEnd_eq_shiftedRows L hnu hc
    obtain ⟨p, rfl⟩ := exists_youngDiagramOf_eq ρ (hcard.trans (by rw [hLsum]))
    exact Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hρ⟩, hend.symm⟩
  · have : N γ = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c hc hcγ => hγ ?_)
      exact Finset.mem_image.2 ⟨c, hc, hcγ⟩
    exact (congrArg (· • alternant R γ) this).trans (zero_smul ℕ _)

/-- **Theorem 7.15.1** (the bialternant formula, p. 335). If `ℓ(λ) ≤ n`, then
`a_{λ+δ}/a_δ = s_λ(x_1, …, x_n)`; stated as the product `a_{λ+δ} = a_δ · s_λ(x_1, …, x_n)`,
over any commutative ring. -/
@[enumerative_combinatorics "thm_7_15_1"]
theorem alternant_shiftedRows_eq_mul_schurPoly {n : ℕ} {lam : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) :
    alternant R (shiftedRows n lam) = alternant R (staircase n) * schurPoly R n lam :=
  by
  -- `e_μ(x_1, …, x_n) = ∑_ρ K_{ρ'μ} s_ρ(x_1, …, x_n)` over the `ρ ⊢ m` with `ℓ(ρ) ≤ n`: the
  -- restriction of `e_μ = ∑_ρ K_{ρ'μ} s_ρ`, in which the terms with `ℓ(ρ) > n` vanish
  have hE : ∀ {m : ℕ} (μ : m.Partition), MvPolynomial.esymmPart (Fin n) R μ =
      ∑ ρ : m.Partition with (youngDiagramOf ρ).colLen 0 ≤ n,
        (kostka (youngDiagramOf ρ).transpose (partitionExp μ) : R) •
          schurPoly R n (youngDiagramOf ρ) := by
    intro m μ
    apply MvPolynomial.coe_injective
    rw [← restrictVars_esymmPartFun, esymmPartFun_eq_sum_kostka_transpose_smul_schurFun, map_sum,
      ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [map_smul]
    split_ifs with hρ
    · rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_smul, coe_schurPoly]
    · rw [restrictVars_schurFun_eq_zero R (not_le.mp hρ), smul_zero]
  have hsys : ∀ μ : lam.cells.card.Partition,
      ∑ ρ : lam.cells.card.Partition with (youngDiagramOf ρ).colLen 0 ≤ n,
        kostka (youngDiagramOf ρ).transpose (partitionExp μ) •
        (alternant R (shiftedRows n (youngDiagramOf ρ)) -
          alternant R (staircase n) * schurPoly R n (youngDiagramOf ρ)) = 0 := by
    intro μ
    have hA := alternant_shiftedRows_mul_esymmPart R (n := n) (nu := ⊥)
      (colLen_bot.trans_le (Nat.zero_le n)) μ
    simp only [shiftedRows_bot, transpose_bot, skewKostka_bot] at hA
    -- the sum in (7.58) runs over the partitions of `|∅| + |λ|`, which is `|λ|` propositionally
    have hA' := hA.trans (sum_filter_youngDiagramOf_congr (k' := lam.cells.card) (by simp)
      (fun D => D.colLen 0 ≤ n)
      fun D => (kostka D.transpose (partitionExp μ) : R) • alternant R (shiftedRows n D))
    have hS := congrArg (alternant R (staircase n) * ·) (hE μ)
    simp only [Nat.cast_smul_eq_nsmul] at hA' hS
    rw [Finset.mul_sum] at hS
    simp only [mul_smul_comm] at hS
    simp only [smul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hA'.symm.trans hS)
  have hL := eq_zero_of_sum_kostka_transpose_nsmul_eq_zero _ _ hsys
    ((partitionEquivYoungDiagram _).symm ⟨lam, rfl⟩)
    (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rwa [youngDiagramOf_partitionEquivYoungDiagram_symm]⟩)
  rwa [youngDiagramOf_partitionEquivYoungDiagram_symm, sub_eq_zero] at hL

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- For `i < j`, the polynomial `x_i - x_j` is a non-zero-divisor: its leading coefficient for
the lexicographic order is `1`. -/
theorem X_sub_X_mem_nonZeroDivisors {n : ℕ} {i j : Fin n} (hij : i < j) :
    (X i - X j : MvPolynomial (Fin n) R) ∈ nonZeroDivisors (MvPolynomial (Fin n) R) := by
  nontriviality R
  have hlt : MonomialOrder.lex.toSyn (Finsupp.single j 1) <
      MonomialOrder.lex.toSyn (Finsupp.single i 1) :=
    MonomialOrder.lex_lt_iff.2 (Finsupp.Lex.single_lt_iff.2 hij)
  refine MonomialOrder.mem_nonZeroDivisors_of_leadingCoeff_mem_nonZeroDivisors
    (m := MonomialOrder.lex) ?_
  rw [MonomialOrder.leadingCoeff_sub_of_lt
    (by rwa [MonomialOrder.degree_X, MonomialOrder.degree_X]), MonomialOrder.leadingCoeff_X]
  exact one_mem _

variable (R) in
/-- The Vandermonde alternant `a_δ = ∏_{i < j} (xᵢ - xⱼ)` in `n` variables is a non-zero-divisor
of `R[x_1, …, x_n]`, for any commutative ring `R` (used to divide by `a_δ` in the proof of
Theorem 7.17.1). -/
@[enumerative_combinatorics "lem_7_17_p345_alternant_staircase_nonZeroDivisor"]
theorem alternant_staircase_mem_nonZeroDivisors (n : ℕ) :
    alternant R (staircase n) ∈ nonZeroDivisors (MvPolynomial (Fin n) R) := by
  rw [alternant_staircase_eq_prod]
  exact prod_mem fun i _ => prod_mem fun j hj =>
    X_sub_X_mem_nonZeroDivisors (Finset.mem_Ioi.1 hj)

/-- A shape `μ` has at most `|μ|` rows. -/
theorem colLen_zero_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.cells.card := by
  have hsub : (Finset.range (μ.colLen 0)).map ⟨fun i => (i, 0), fun _ _ h => by simpa using h⟩ ⊆
      μ.cells := by
    intro c hc
    simp only [Finset.mem_map, Finset.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    exact YoungDiagram.mem_iff_lt_colLen.2 hi
  simpa using Finset.card_le_card hsub

/-- A partition of `N` has at most `N` parts. -/
theorem colLen_zero_youngDiagramOf_le {N : ℕ} (lam : N.Partition) :
    (youngDiagramOf lam).colLen 0 ≤ N := by
  by_contra h
  have hmem : (N, 0) ∈ youngDiagramOf lam := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
  rw [youngDiagramOf, YoungDiagram.mem_ofRowLens] at hmem
  obtain ⟨hN, -⟩ := hmem
  rw [Multiset.length_sort] at hN
  have : lam.parts.card ≤ N := by
    conv_rhs => rw [← lam.parts_sum]
    simpa using Multiset.card_nsmul_le_sum (s := lam.parts) (a := 1) fun x hx => lam.parts_pos hx
  omega

/-- (7.59) in `n` variables, for `n ≥ |ν| + m`:
`s_ν(x_1, …, x_n) e_μ(x_1, …, x_n) = ∑_{λ ⊢ |ν| + m} K_{λ'/ν', μ} s_λ(x_1, …, x_n)`. -/
theorem schurPoly_mul_esymmPart (nu : YoungDiagram) {m : ℕ} (μ : m.Partition) {n : ℕ}
    (hn : nu.cells.card + m ≤ n) :
    schurPoly R n nu * esymmPart (Fin n) R μ =
      ∑ lam : (nu.cells.card + m).Partition,
        (skewKostka (youngDiagramOf lam).transpose nu.transpose (partitionExp μ) : R) •
          schurPoly R n (youngDiagramOf lam) := by
  have hnu : nu.colLen 0 ≤ n := (colLen_zero_le_card nu).trans (by omega)
  refine (mul_cancel_left_mem_nonZeroDivisors
    (alternant_staircase_mem_nonZeroDivisors R n)).mp ?_
  rw [← mul_assoc, ← alternant_shiftedRows_eq_mul_schurPoly R hnu,
    alternant_shiftedRows_mul_esymmPart R hnu, Finset.mul_sum,
    Finset.filter_true_of_mem fun lam _ => (colLen_zero_youngDiagramOf_le lam).trans hn]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [mul_smul_comm, ← alternant_shiftedRows_eq_mul_schurPoly R
    ((colLen_zero_youngDiagramOf_le lam).trans hn)]

end EnumerativeCombinatorics
