/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Character.HomogeneousComponent
public import EnumerativeCombinatorics.GLRepresentation.RationalRepBasis
public import EnumerativeCombinatorics.GLRepresentation.Character.WeightMultiset
public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.Substitution
public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.ExpandPow
public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.Basic
public import EnumerativeCombinatorics.GLRepresentation.Composition
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.PowerSumBasis
public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# The character of a composition is a plethysm

Appendix 2 of Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
p. 448: for polynomial representations `φ : GL(n, ℂ) → GL(N, ℂ)` and `ψ : GL(N, ℂ) → GL(N', ℂ)`,
`char(ψφ) = (char ψ)[char φ]`, the variables restricted to `x_1, …, x_n`
(`charLaurent_comp_eq_plethysm`).

The characters `char φ` and `char ψ` are polynomials in `n` and `N` variables; the statement
takes symmetric functions `F, G ∈ Λ_ℚ` restricting to them, `F(x_1, …, x_n) = char φ` and
`G(x_1, …, x_N) = char ψ`, and says that `G[F](x_1, …, x_n) = char(ψφ)`.
-/

@[expose] public section

/-!
## The proof

Appendix 2 of Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
p. 448: `char(ψφ) = (char ψ)[char φ]`, the variables restricted to `x_1, …, x_n`.

The character of a polynomial representation `φ` of dimension `N` is a sum of `N` monomials
`x^{a^1} + ⋯ + x^{a^N}`. Restricting to `x_1, …, x_n` commutes with `f ↦ f(x_1^m, x_2^m, …)`,
so `p_λ[F]` restricts to `∏_i ∑_j x^{λ_i a^j} = p_λ(x^{a^1}, …, x^{a^N})`; expanding `G` in the
power-sum basis gives `G[F](x_1, …, x_n) = G(x^{a^1}, …, x^{a^N}, 0, 0, …)`, which is
`char(ψφ)` by (A2.159).
-/

namespace EnumerativeCombinatorics

section

open MvPolynomial Finset Module

variable {n N N' : ℕ}

/-- The character of a polynomial representation `φ : GL(n, ℂ) → GL(N, ℂ)` is a sum of `N`
monomials `x^{a^1} + ⋯ + x^{a^N}` with `a^i ∈ ℕ^n`. -/
theorem exists_charLaurent_eq_sum_monomial (φ : GL (Fin n) ℂ →* GL (Fin N) ℂ)
    (hφ : IsPolynomialRep ((stdRep N).comp φ)) :
    ∃ a : Fin N → (Fin n →₀ ℕ),
      charLaurent ((stdRep N).comp φ) = toLaurentMv n (∑ i, monomial (a i) 1) := by
  have hrat := isRationalRep_of_isPolynomialRep hφ
  obtain ⟨M, hM, hchar⟩ := exists_isWeightMultiset_charLaurent_eq hrat
  obtain ⟨M', hcard, hM'⟩ := exists_isWeightMultiset hrat
  obtain rfl := isWeightMultiset_unique hM' hM
  have hnn := nonneg_of_mem_of_isWeightMultiset hφ hM'
  set l := M'.toList
  have hl : l.length = N := by
    rw [Multiset.length_toList, hcard, Module.finrank_fin_fun]
  have hMl : M' = univ.val.map l.get := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  refine ⟨fun i => Finsupp.mapRange Int.toNat Int.toNat_zero (l.get (Fin.cast hl.symm i)), ?_⟩
  have hsum : (M'.map fun a => (AddMonoidAlgebra.single a (1 : ℂ) : LaurentMv n)).sum =
      ∑ j, (AddMonoidAlgebra.single (l.get j) (1 : ℂ) : LaurentMv n) := by
    conv_lhs => rw [hMl, Multiset.map_map]
    rfl
  rw [hchar, map_sum, hsum]
  refine Fintype.sum_equiv (finCongr hl) _ _ fun j => ?_
  have hj : l.get j ∈ M' := Multiset.mem_toList.mp (List.get_mem l j)
  rw [toLaurentMv, AddMonoidAlgebra.mapDomainAlgHom_apply]
  change _ = AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1)
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  ext i
  simpa using hnn _ hj i

/-! ### Restricting to `x_1, …, x_m` with complex coefficients -/

/-- `f ↦ f(x_1, …, x_m, 0, 0, …)`, with the rational coefficients read in `ℂ`. -/
noncomputable def restrictC (m : ℕ) : MvPowerSeries ℕ ℚ →+* MvPowerSeries (Fin m) ℂ :=
  (restrictVars ℂ m).toRingHom.comp (MvPowerSeries.map (algebraMap ℚ ℂ))

/-- `restrictC m f` is `restrictVars ℂ m` applied to `f` with coefficients mapped to `ℂ`. -/
theorem restrictC_apply (m : ℕ) (f : MvPowerSeries ℕ ℚ) :
    restrictC m f = restrictVars ℂ m (MvPowerSeries.map (algebraMap ℚ ℂ) f) :=
  rfl

/-- The coefficient of `x^d` in `restrictC m f` is the image in `ℂ` of the coefficient of `f`
at `d` extended by zero to `ℕ`. -/
theorem coeff_restrictC (m : ℕ) (f : MvPowerSeries ℕ ℚ) (d : Fin m →₀ ℕ) :
    MvPowerSeries.coeff d (restrictC m f) =
      algebraMap ℚ ℂ (MvPowerSeries.coeff (d.embDomain Fin.valEmbedding) f) := by
  rw [restrictC_apply, coeff_restrictVars, MvPowerSeries.coeff_map]

/-- `restrictC m` maps `c • f` to `c • restrictC m f`, with `c` read in `ℂ`. -/
theorem restrictC_smul (m : ℕ) (c : ℚ) (f : MvPowerSeries ℕ ℚ) :
    restrictC m (c • f) = algebraMap ℚ ℂ c • restrictC m f := by
  ext d
  rw [MvPowerSeries.coeff_smul, coeff_restrictC, coeff_restrictC, MvPowerSeries.coeff_smul,
    map_mul]

/-- The restriction of `p_λ` is `p_λ(x_1, …, x_m)`. -/
theorem restrictC_psumPartFun (m : ℕ) {k : ℕ} (lam : k.Partition) :
    restrictC m (psumPartFun ℚ lam) =
      (((lam.parts.map (psum (Fin m) ℂ)).prod : MvPolynomial (Fin m) ℂ) :
        MvPowerSeries (Fin m) ℂ) := by
  have hmap : ∀ r, MvPowerSeries.map (algebraMap ℚ ℂ) (psumFun ℚ r) = psumFun ℂ r := by
    intro r
    ext d
    rw [MvPowerSeries.coeff_map]
    change algebraMap ℚ ℂ (if r = 0 then _ else _) = (if r = 0 then _ else _)
    split_ifs <;> simp
  rw [restrictC_apply, psumPartFun, map_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, hmap]
  exact restrictVars_psumPartFun ℂ m lam

open Classical in
/-- Restricting commutes with `f ↦ f(x_1^k, x_2^k, …)`. -/
theorem coeff_restrictC_expandPow (m k : ℕ) (f : MvPowerSeries ℕ ℚ) (d : Fin m →₀ ℕ) :
    MvPowerSeries.coeff d (restrictC m (expandPow k f)) =
      if ∀ i, k ∣ d i then
        MvPowerSeries.coeff (Finsupp.mapRange (· / k) (Nat.zero_div k) d) (restrictC m f)
      else 0 := by
  rw [coeff_restrictC, coeff_expandPow]
  by_cases h : ∀ i, k ∣ d i
  · rw [if_pos h, if_pos, coeff_restrictC, Finsupp.embDomain_mapRange]
    intro j
    by_cases hj : j ∈ Set.range (Fin.valEmbedding : Fin m ↪ ℕ)
    · obtain ⟨i, rfl⟩ := hj
      rw [Finsupp.embDomain_apply_self]
      exact h i
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hj]
      exact dvd_zero k
  · rw [if_neg h, if_neg, map_zero]
    refine fun h' => h fun i => ?_
    have := h' (Fin.valEmbedding i)
    rwa [Finsupp.embDomain_apply_self] at this

/-- If `f(x_1, …, x_m) = ∑_i x^{a^i}`, then `f(x_1^k, x_2^k, …)(x_1, …, x_m) = ∑_i x^{k a^i}`
for `k ≥ 1`. -/
theorem restrictC_expandPow {ι : Type*} [Fintype ι] {m k : ℕ} (hk : 0 < k)
    {f : MvPowerSeries ℕ ℚ} {a : ι → (Fin m →₀ ℕ)}
    (hf : restrictC m f = ((∑ i, monomial (a i) (1 : ℂ) : MvPolynomial (Fin m) ℂ) :
      MvPowerSeries (Fin m) ℂ)) :
    restrictC m (expandPow k f) =
      ((∑ i, monomial (k • a i) (1 : ℂ) : MvPolynomial (Fin m) ℂ) :
        MvPowerSeries (Fin m) ℂ) := by
  classical
  ext d
  rw [coeff_restrictC_expandPow, hf]
  simp only [MvPolynomial.coeff_coe, coeff_sum, coeff_monomial]
  split_ifs with h
  · refine Finset.sum_congr rfl fun i _ => if_congr ⟨?_, ?_⟩ rfl rfl
    · intro he
      rw [he]
      ext j
      simp [Nat.mul_div_cancel' (h j)]
    · rintro rfl
      ext j
      simp [Nat.mul_div_cancel_left _ hk]
  · refine (Finset.sum_eq_zero fun i _ => if_neg ?_).symm
    rintro rfl
    exact h fun j => by simp

/-- A polynomial as a power series, as a `ℂ`-algebra map. -/
noncomputable abbrev coeToMvPowerSeriesAlgHom (m : ℕ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPowerSeries (Fin m) ℂ :=
  MvPolynomial.coeToMvPowerSeries.algHom ℂ

/-- `coeToMvPowerSeriesAlgHom m p` is the polynomial `p` regarded as a power series. -/
theorem coeToMvPowerSeriesAlgHom_apply (m : ℕ) (p : MvPolynomial (Fin m) ℂ) :
    coeToMvPowerSeriesAlgHom m p = (p : MvPowerSeries (Fin m) ℂ) := by
  rw [MvPolynomial.coeToMvPowerSeries.algHom_apply, Algebra.algebraMap_self,
    MvPowerSeries.map_id, RingHom.id_apply]

/-- The plethysm restricted to `x_1, …, x_n` (p. 447): if `F(x_1, …, x_n) = ∑_i x^{a^i}` (a sum of
`N` monomials) and `G ∈ Λ_ℚ` restricts to `Gp` in `N` variables, then `G[F]` restricts to
`Gp(x^{a^1}, …, x^{a^N})`. -/
theorem restrictC_plethysm_eq_aeval {F G : MvPowerSeries ℕ ℚ} (hGΛ : G ∈ symmetricFunctions ℚ)
    (a : Fin N → (Fin n →₀ ℕ))
    (hF : restrictC n F = ((∑ i, monomial (a i) (1 : ℂ) : MvPolynomial (Fin n) ℂ) :
      MvPowerSeries (Fin n) ℂ))
    (Gp : MvPolynomial (Fin N) ℂ) (hGp : (Gp : MvPowerSeries (Fin N) ℂ) = restrictC N G) :
    restrictC n (plethysm G F) =
      (aeval (fun i => monomial (a i) (1 : ℂ)) Gp : MvPowerSeries (Fin n) ℂ) := by
  obtain ⟨D, hD⟩ := (Algebra.mem_inf.mp hGΛ).2
  have hexp : G = ∑ k ∈ range (D + 1), ∑ lam : k.Partition,
      basisCoord ℚ (psumPartFun ℚ) G lam • psumPartFun ℚ lam := by
    conv_lhs => rw [← sum_homogeneousComponent_eq_of_degreeLE hD]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eq_sum_basisCoord_psumPartFun_smul
      (homogeneousComponent_mem_symmetricFunctionsDeg hGΛ k)]
    simp only [basisCoord_homogeneousComponent]
  have hGp' : Gp = ∑ k ∈ range (D + 1), ∑ lam : k.Partition,
      algebraMap ℚ ℂ (basisCoord ℚ (psumPartFun ℚ) G lam) •
        (lam.parts.map (psum (Fin N) ℂ)).prod := by
    rw [← MvPolynomial.coe_inj, hGp, ← coeToMvPowerSeriesAlgHom_apply]
    conv_lhs => rw [hexp]
    simp only [map_sum, map_smul, restrictC_smul, restrictC_psumPartFun,
      coeToMvPowerSeriesAlgHom_apply]
  rw [hGp', ← coeToMvPowerSeriesAlgHom_apply, plethysm_eq_sum_range hD]
  simp only [map_sum, map_smul, plethysmDeg, restrictC_smul, psumPartPlethysm, map_multiset_prod,
    Multiset.map_map, Function.comp_def]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun lam _ => ?_
  congr 2
  refine Multiset.map_congr rfl fun r hr => ?_
  rw [restrictC_expandPow (lam.parts_pos hr) hF, coeToMvPowerSeriesAlgHom_apply]
  congr 1
  simp only [psum, map_sum, map_pow, aeval_X, monomial_pow, one_pow]

-- The hypothesis `hFΛ` is not needed by the proof; the statement keeps it.
set_option linter.unusedVariables false in
/-- `char(ψφ) = (char ψ)[char φ]` (p. 448), the variables restricted to `x_1, …, x_n`: if `φ` and
`ψ` are polynomial representations, `F, G ∈ Λ_ℚ` restrict to `char φ` in `n` variables and to
`char ψ` in `N` variables, then the plethysm `G[F]` restricts in `n` variables to the character
of the composition `ψφ`. -/
@[enumerative_combinatorics "lem_7A2_p448_char_comp_plethysm"]
theorem charLaurent_comp_eq_plethysm {n N N' : ℕ} (φ : GL (Fin n) ℂ →* GL (Fin N) ℂ)
    (ψ : GL (Fin N) ℂ →* GL (Fin N') ℂ) (hφ : IsPolynomialRep ((stdRep N).comp φ))
    (hψ : IsPolynomialRep ((stdRep N').comp ψ)) {F G : MvPowerSeries ℕ ℚ}
    (hFΛ : F ∈ symmetricFunctions ℚ) (hGΛ : G ∈ symmetricFunctions ℚ)
    (Fp : MvPolynomial (Fin n) ℂ)
    (hFp : (Fp : MvPowerSeries (Fin n) ℂ) =
      restrictVars ℂ n (MvPowerSeries.map (algebraMap ℚ ℂ) F))
    (hF : charLaurent ((stdRep N).comp φ) = toLaurentMv n Fp)
    (Gp : MvPolynomial (Fin N) ℂ)
    (hGp : (Gp : MvPowerSeries (Fin N) ℂ) =
      restrictVars ℂ N (MvPowerSeries.map (algebraMap ℚ ℂ) G))
    (hG : charLaurent ((stdRep N').comp ψ) = toLaurentMv N Gp)
    (Hp : MvPolynomial (Fin n) ℂ)
    (hHp : (Hp : MvPowerSeries (Fin n) ℂ) =
      restrictVars ℂ n (MvPowerSeries.map (algebraMap ℚ ℂ) (plethysm G F))) :
    charLaurent ((stdRep N').comp (ψ.comp φ)) = toLaurentMv n Hp := by
  obtain ⟨a, ha⟩ := exists_charLaurent_eq_sum_monomial φ hφ
  have hFa : Fp = ∑ i, monomial (a i) 1 := toLaurentMv_injective (hF.symm.trans ha)
  rw [charLaurent_comp_eq_aeval φ ψ hφ hψ a ha Gp hG]
  congr 1
  rw [← MvPolynomial.coe_inj, hHp, ← restrictC_apply]
  refine (restrictC_plethysm_eq_aeval hGΛ a ?_ Gp hGp).symm
  rw [restrictC_apply, ← hFp, hFa]

end

end EnumerativeCombinatorics
