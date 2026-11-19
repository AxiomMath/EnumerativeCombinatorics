/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.AlternantLeadingTerm
public import EnumerativeCombinatorics.SymmetricFunction.Bialternant

/-!
# The Schur basis of `Λ_n` and the scalar product `⟨ , ⟩_n`

Section 7.15 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 336: the
Schur polynomials `s_λ(x_1, …, x_n)` with `ℓ(λ) ≤ n` form a basis of the ring
`Λ_n = MvPolynomial.symmetricSubalgebra (Fin n) R` of symmetric polynomials in `n` variables;
a bilinear form on `n`-variable polynomials for which they are orthonormal exists and is unique
on `Λ_n × Λ_n`; it agrees with the scalar product `⟨ , ⟩` of Section 7.9 on symmetric functions
`f` of degree at most `n`; and `⟨f, s_λ⟩_n = [x^{λ+δ}] a_δ f` (Corollary 7.15.2).

The scalar products `⟨ , ⟩_n` are the bilinear forms `B` with `IsSchurScalarProduct n B`
(`EnumerativeCombinatorics.Definitions`). Variables are `0`-indexed: the book's `x_i`
is `X (i - 1)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial

/-- The Schur polynomials `s_λ(x_1, …, x_n)` with `ℓ(λ) ≤ n` form a basis of the ring `Λ_n` of
symmetric polynomials in `n` variables (p. 336). Stated over any commutative ring (the book works
over `ℚ`): the transition matrix to the monomial symmetric polynomials is unitriangular. -/
@[enumerative_combinatorics "lem_7_15_p336_schurPoly_basis"]
theorem exists_basis_schurPoly (R : Type*) [CommRing R] (n : ℕ) :
    ∃ b : Module.Basis {lam : YoungDiagram // lam.colLen 0 ≤ n} R (symmetricSubalgebra (Fin n) R),
      ∀ lam, (b lam : MvPolynomial (Fin n) R) = schurPoly R n lam := by
  classical
  let v : {lam : YoungDiagram // lam.colLen 0 ≤ n} → symmetricSubalgebra (Fin n) R :=
    fun lam => ⟨schurPoly R n lam, schurPoly_mem_symmetricSubalgebra R lam.2⟩
  have hsum : ∀ (s : Finset {lam : YoungDiagram // lam.colLen 0 ≤ n})
      (g : {lam : YoungDiagram // lam.colLen 0 ≤ n} → R),
      ((∑ mu ∈ s, g mu • v mu : symmetricSubalgebra (Fin n) R) : MvPolynomial (Fin n) R) =
        ∑ mu ∈ s, g mu • schurPoly R n mu := by
    intro s g
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, v]
  have hli : LinearIndependent R v := by
    rw [linearIndependent_iff']
    intro s g hs lam hlam
    have h := congrArg (fun x : symmetricSubalgebra (Fin n) R =>
      coeff (Finsupp.equivFunOnFinite.symm (shiftedRows n lam))
        (alternant R (staircase n) * (x : MvPolynomial (Fin n) R))) hs
    simpa only [hsum, coeff_shiftedRows_alternant_staircase_mul_sum, if_pos hlam,
      ZeroMemClass.coe_zero, mul_zero, coeff_zero] using h
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    rintro f -
    let c : {lam : YoungDiagram // lam.colLen 0 ≤ n} → R := fun lam =>
      coeff (Finsupp.equivFunOnFinite.symm (shiftedRows n lam))
        (alternant R (staircase n) * f)
    let S : Finset {lam : YoungDiagram // lam.colLen 0 ≤ n} :=
      (alternant R (staircase n) * (f : MvPolynomial (Fin n) R)).support.preimage
        (fun lam => Finsupp.equivFunOnFinite.symm (shiftedRows n lam))
        fun a _ b _ h => Subtype.ext
          (shiftedRows_injective a.2 b.2 (Finsupp.equivFunOnFinite.symm.injective h))
    have hf : f = ∑ lam ∈ S, c lam • v lam := by
      rw [← sub_eq_zero]
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero]
      apply eq_zero_of_coeff_alternant_staircase_mul
        ((mem_symmetricSubalgebra _).mp (f - ∑ lam ∈ S, c lam • v lam).2)
      intro γ hγ
      obtain ⟨lam, hlam, rfl⟩ := exists_shiftedRows_eq hγ
      rw [Subalgebra.coe_sub, hsum, mul_sub, coeff_sub,
        coeff_shiftedRows_alternant_staircase_mul_sum R S c ⟨lam, hlam⟩]
      by_cases h : (⟨lam, hlam⟩ : {lam : YoungDiagram // lam.colLen 0 ≤ n}) ∈ S
      · rw [if_pos h, sub_self]
      · rw [if_neg h, sub_zero]
        have := mt Finset.mem_preimage.mpr h
        rwa [mem_support_iff, not_not] at this
    rw [hf]
    exact Submodule.sum_mem _ fun lam _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨lam, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun lam => by rw [Module.Basis.mk_apply]⟩

/-- A scalar product `⟨ , ⟩_n` exists (p. 336): some bilinear form on polynomials in `n`
variables makes the Schur polynomials `s_λ(x_1, …, x_n)`, `ℓ(λ) ≤ n`, orthonormal. -/
@[enumerative_combinatorics "lem_7_15_p336_exists_scalar_product_n"]
theorem exists_isSchurScalarProduct (n : ℕ) :
    ∃ B : LinearMap.BilinForm ℚ (MvPolynomial (Fin n) ℚ), IsSchurScalarProduct n B := by
  classical
  -- on `Λ_n` the form for which the Schur basis is orthonormal, extended to all polynomials
  -- through a linear projection onto `Λ_n`
  obtain ⟨b, hb⟩ := exists_basis_schurPoly ℚ n
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective
    (symmetricSubalgebra (Fin n) ℚ).val.toLinearMap
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hπb : ∀ i : {lam : YoungDiagram // lam.colLen 0 ≤ n}, π (schurPoly ℚ n i) = b i := by
    intro i
    rw [← hb]
    exact LinearMap.congr_fun hπ (b i)
  refine ⟨(b.constr ℚ b.coord).compl₁₂ π π, fun lam mu hlam mu_le => ?_⟩
  rw [LinearMap.compl₁₂_apply, hπb ⟨lam, hlam⟩, hπb ⟨mu, mu_le⟩, Module.Basis.constr_basis,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : lam = mu
  · subst h
    simp
  · rw [if_neg fun h' => h (congrArg Subtype.val h').symm, if_neg h]

/-- The scalar product `⟨ , ⟩_n` is unique on `Λ_n` (p. 336): two bilinear forms for which the
Schur polynomials `s_λ(x_1, …, x_n)`, `ℓ(λ) ≤ n`, are orthonormal agree on all pairs of
symmetric polynomials in `n` variables. -/
@[enumerative_combinatorics "lem_7_15_p336_scalar_product_n_unique"]
theorem IsSchurScalarProduct.apply_eq {n : ℕ}
    {B B' : LinearMap.BilinForm ℚ (MvPolynomial (Fin n) ℚ)} (hB : IsSchurScalarProduct n B)
    (hB' : IsSchurScalarProduct n B') {f g : MvPolynomial (Fin n) ℚ}
    (hf : f ∈ symmetricSubalgebra (Fin n) ℚ) (hg : g ∈ symmetricSubalgebra (Fin n) ℚ) :
    B f g = B' f g := by
  obtain ⟨b, hb⟩ := exists_basis_schurPoly ℚ n
  let ι := (symmetricSubalgebra (Fin n) ℚ).val.toLinearMap
  have h : B.compl₁₂ ι ι = B'.compl₁₂ ι ι := LinearMap.ext_basis b b fun i j => by
    simp only [LinearMap.compl₁₂_apply, ι, AlgHom.toLinearMap_apply, Subalgebra.coe_val, hb,
      hB _ _ i.2 j.2, hB' _ _ i.2 j.2]
  exact LinearMap.congr_fun₂ h ⟨f, hf⟩ ⟨g, hg⟩

/-- `⟨f, g⟩ = ⟨f, g⟩_n` for symmetric functions `f, g` with `deg f ≤ n` (p. 336), where
`⟨f, g⟩_n = ⟨f(x_1, …, x_n), g(x_1, …, x_n)⟩_n` and `p`, `q` are the polynomials
`f(x_1, …, x_n)`, `g(x_1, …, x_n)`. The book states this under the weaker hypothesis "every
monomial of `f` involves at most `n` distinct variables", which is false (`n = 1`, `f = m_2`,
`g = s_{11}`: `⟨f, g⟩ = -1` but `g(x_1) = 0`); its example `deg f ≤ n` is the hypothesis here. -/
@[enumerative_combinatorics "lem_7_15_p336_hall_eq_scalar_product_n"]
theorem hallInner_eq_of_degreeLE {n : ℕ} {B : LinearMap.BilinForm ℚ (MvPolynomial (Fin n) ℚ)}
    (hB : IsSchurScalarProduct n B) {f g : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (hg : g ∈ symmetricFunctions ℚ) (hfn : DegreeLE ℚ n f) {p q : MvPolynomial (Fin n) ℚ}
    (hp : (p : MvPowerSeries (Fin n) ℚ) = restrictVars ℚ n f)
    (hq : (q : MvPowerSeries (Fin n) ℚ) = restrictVars ℚ n g) :
    hallInner ℚ f g = B p q := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_schurFun_par ℚ
  obtain ⟨H, hH⟩ := exists_bilinForm_hallInner ℚ
  -- `P` sends `s_λ` to `s_λ(x_1, …, x_n)`, that is, `P x` is the polynomial `r_n(x)`.
  let P : symmetricFunctions ℚ →ₗ[ℚ] MvPolynomial (Fin n) ℚ := b.constr ℚ fun l =>
    if (youngDiagramOf l.2).colLen 0 ≤ n then schurPoly ℚ n (youngDiagramOf l.2) else 0
  have hP : ∀ x : symmetricFunctions ℚ,
      (P x : MvPowerSeries (Fin n) ℚ) = restrictVars ℚ n (x : MvPowerSeries ℕ ℚ) := by
    intro x
    have : (coeToMvPowerSeries.algHom ℚ).toLinearMap ∘ₗ P =
        (restrictVars ℚ n).toLinearMap ∘ₗ (symmetricFunctions ℚ).val.toLinearMap :=
      b.ext fun l => by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Module.Basis.constr_basis, P,
          Subalgebra.coe_val, hb]
        split_ifs with h
        · rw [← coe_schurPoly]
          simp [coeToMvPowerSeries.algHom_apply]
        · rw [map_zero, restrictVars_schurFun_eq_zero ℚ (not_le.mp h)]
    exact LinearMap.congr_fun this x
  have hpP : p = P ⟨f, hf⟩ := coe_injective _ _ (hp.trans (hP ⟨f, hf⟩).symm)
  have hqP : q = P ⟨g, hg⟩ := coe_injective _ _ (hq.trans (hP ⟨g, hg⟩).symm)
  -- The coordinates of `x` in the Schur basis are `⟨x, s_λ⟩`.
  have hcoord : ∀ (x : symmetricFunctions ℚ) (l : Par), H x (b l) = b.coord l x := by
    intro x l
    have : H.flip (b l) = b.coord l := b.ext fun l' => by
      rw [LinearMap.BilinForm.flip_apply, hH, hb, hb, hallInner_schurFun, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
    exact LinearMap.congr_fun this x
  -- They are also `⟨r_n(x), s_λ(x_1, …, x_n)⟩_n` when `ℓ(λ) ≤ n`.
  have hBP : ∀ (x : symmetricFunctions ℚ) (l : Par), (youngDiagramOf l.2).colLen 0 ≤ n →
      B (P x) (schurPoly ℚ n (youngDiagramOf l.2)) = b.coord l x := by
    intro x l hl
    have : B.flip (schurPoly ℚ n (youngDiagramOf l.2)) ∘ₗ P = b.coord l := b.ext fun l' => by
      rw [LinearMap.comp_apply, Module.Basis.constr_basis, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs with h' h''
      · rw [LinearMap.BilinForm.flip_apply, hB _ _ h' hl, h'', if_pos rfl]
      · rw [LinearMap.BilinForm.flip_apply, hB _ _ h' hl,
          if_neg fun h => h'' ((sigma_mk_eq_iff_youngDiagramOf_eq _ _).2 h)]
      · exact absurd hl (by rw [← ‹l' = l›]; exact h')
      · rw [map_zero]
    exact LinearMap.congr_fun this x
  have : H ⟨f, hf⟩ = B (P ⟨f, hf⟩) ∘ₗ P := b.ext fun l => by
    rw [hcoord, LinearMap.comp_apply, Module.Basis.constr_basis]
    split_ifs with hl
    · rw [hBP _ _ hl]
    · rw [map_zero, ← hcoord, hH, hb]
      exact hallInner_eq_zero_of_degreeLE hfn (fun _ => degree_eq_of_coeff_schurFun_ne_zero)
        ((not_le.mp hl).trans_le (colLen_zero_le_card _))
  rw [← hH ⟨f, hf⟩ ⟨g, hg⟩, hpP, hqP, this, LinearMap.comp_apply]

/-- **Corollary 7.15.2** (p. 336). If `f ∈ Λ_n`, `ℓ(λ) ≤ n` and `δ = (n - 1, n - 2, …, 1, 0)`,
then `⟨f, s_λ⟩_n = [x^{λ+δ}] a_δ f`, the coefficient of `x^{λ+δ}` in `a_δ f`. -/
@[enumerative_combinatorics "cor_7_15_2"]
theorem IsSchurScalarProduct.apply_schurPoly {n : ℕ}
    {B : LinearMap.BilinForm ℚ (MvPolynomial (Fin n) ℚ)} (hB : IsSchurScalarProduct n B)
    {f : MvPolynomial (Fin n) ℚ} (hf : f ∈ symmetricSubalgebra (Fin n) ℚ) {lam : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) :
    B f (schurPoly ℚ n lam) =
      coeff (Finsupp.equivFunOnFinite.symm (shiftedRows n lam))
        (alternant ℚ (staircase n) * f) := by
  obtain ⟨b, hb⟩ := exists_basis_schurPoly ℚ n
  let ι := (symmetricSubalgebra (Fin n) ℚ).val.toLinearMap
  have h : B.flip (schurPoly ℚ n lam) ∘ₗ ι =
      lcoeff ℚ (Finsupp.equivFunOnFinite.symm (shiftedRows n lam)) ∘ₗ
        LinearMap.mulLeft ℚ (alternant ℚ (staircase n)) ∘ₗ ι := b.ext fun mu => by
    simp only [LinearMap.comp_apply, LinearMap.BilinForm.flip_apply, ι, AlgHom.toLinearMap_apply,
      Subalgebra.coe_val, hb, LinearMap.mulLeft_apply, lcoeff_apply,
      coeff_shiftedRows_alternant_staircase_mul_schurPoly ℚ hlam mu.2, hB _ _ mu.2 hlam]
  exact LinearMap.congr_fun h ⟨f, hf⟩

end EnumerativeCombinatorics
