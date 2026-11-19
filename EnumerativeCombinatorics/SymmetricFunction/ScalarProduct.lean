/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.Kernel
public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.PowerSum
public import EnumerativeCombinatorics.SymmetricFunction.Omega.PowerSum
public import EnumerativeCombinatorics.SymmetricFunction.Basis.PowerSum
public import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct.Gram
public import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct.DualBases

/-!
# The scalar product on symmetric functions (Section 7.9)

Section 7.9 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 307-308. Over
`ℚ`, the power sums are orthogonal for the scalar product `hallInner`,
`⟨p_λ, p_μ⟩ = z_λ δ_{λμ}` (Proposition 7.9.3, (7.34)); consequently the scalar product is positive
definite (Corollary 7.9.4) and the involution `ω` is an isometry (Proposition 7.9.5).

The proof of (7.34) applies Lemma 7.9.2 to the bases `u_λ = p_λ` and `v_λ = z_λ⁻¹ p_λ`: the
degree-`2n` component of the Cauchy kernel `∑_{λ ∈ Par} z_λ⁻¹ p_λ(x) p_λ(y)` is the sum of its
terms with `λ ⊢ n`. The two corollaries expand `f, g ∈ Λ_ℚ` in the basis `{p_λ : λ ∈ Par}`.

Section 7.9 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 306-308. The
scalar product `hallInner` (`⟨f, g⟩`) is defined in `EnumerativeCombinatorics.Definitions` by
coordinates; this file states its properties:

* `hallInner_monomialSymm_hsymmPartFun`: (7.30), `⟨m_λ, h_μ⟩ = δ_{λμ}` for all `λ, μ ∈ Par`, the
  book's definition of the scalar product;
* `exists_bilinForm_hallInner`: `⟨ , ⟩` is a bilinear form on `Λ_R`;
* `hallInner_eq_zero_of_ne`: `⟨ , ⟩` respects the grading;
* `hallInner_comm`: Proposition 7.9.1, `⟨ , ⟩` is symmetric;
* `areDualFamilies_iff`: Lemma 7.9.2, homogeneous bases `u, v` are dual if and only if
  `∑_{λ ⊢ n} u_λ(x) v_λ(y)` is the degree-`2n` part of the Cauchy kernel for every `n`;
* `hallInner_psumPartFun`: Proposition 7.9.3, `⟨p_λ, p_μ⟩ = z_λ δ_{λμ}`;
* `hallInner_self_nonneg_and_eq_zero_iff`: Corollary 7.9.4, `⟨ , ⟩` is positive definite;
* `hallInner_omegaInvolution`: Proposition 7.9.5, `ω` is an isometry.

The coefficient ring is an arbitrary commutative ring `R`, except in Propositions 7.9.3 and 7.9.5
and Corollary 7.9.4, which are over `ℚ` as in the book.

## Main results

* `sum_xVars_mul_yVars_eq_homogeneousComponent_cauchyKernel`: the
  degree-`2n` part of the Cauchy kernel is `∑_{λ ⊢ n} z_λ⁻¹ p_λ(x) p_λ(y)`.
* `bilinForm_self_eq_sum`: `B(f, f) = ∑_λ c_λ² z_λ` for a bilinear form
  with `B(p_λ, p_μ) = z_λ δ_{λμ}`.

Proposition 7.9.3, Corollary 7.9.4 and Proposition 7.9.5 themselves are stated and proved in
this file.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

section ScalarProductPowerSum

/-- `z_λ` is positive: a product of powers and factorials of the (positive) parts of `λ`. -/
theorem zee_pos {n : ℕ} (lam : n.Partition) : 0 < zee lam := by
  unfold zee
  refine Finset.prod_pos fun i hi => ?_
  have : 0 < i := lam.parts_pos (Multiset.mem_toFinset.mp hi)
  positivity

/-- `z_λ` is nonzero as a rational number. -/
theorem zee_ne_zero {n : ℕ} (lam : n.Partition) : (zee lam : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (zee_pos lam).ne'

/-- `p_λ ∈ Λ_ℚ` for every partition `λ`. -/
theorem psumPartFun_mem_symmetricFunctions {n : ℕ} (lam : n.Partition) :
    psumPartFun ℚ lam ∈ symmetricFunctions ℚ :=
  (psumPartFun_mem_symmetricFunctionsDeg ℚ lam).1

/-- The degree of an exponent of `x, y`-monomials is the sum of its `x`- and `y`-degrees. -/
theorem degree_eq_add_degree (d : ℕ ⊕ ℕ →₀ ℕ) :
    d.degree = (Finsupp.sumFinsuppEquivProdFinsupp d).1.degree +
      (Finsupp.sumFinsuppEquivProdFinsupp d).2.degree := by
  set a := (Finsupp.sumFinsuppEquivProdFinsupp d).1
  set b := (Finsupp.sumFinsuppEquivProdFinsupp d).2
  have hd : d = a.mapDomain Sum.inl + b.mapDomain Sum.inr := by
    conv_lhs => rw [← Equiv.symm_apply_apply Finsupp.sumFinsuppEquivProdFinsupp d]
    rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]
    ext (i | i) <;>
      simp [Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_apply Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range, a, b]
  rw [hd, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

/-- If `f ∈ Λᵐ` and `g ∈ Λᵐ'`, the coefficient of `x^a y^b` in `f(x) g(y)` vanishes unless
`|a| = m` and `|b| = m'`. -/
theorem coeff_xVars_mul_yVars_eq_zero {m m' : ℕ} {f g : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctionsDeg ℚ m) (hg : g ∈ symmetricFunctionsDeg ℚ m')
    {d : ℕ ⊕ ℕ →₀ ℕ}
    (hd : ¬((Finsupp.sumFinsuppEquivProdFinsupp d).1.degree = m ∧
      (Finsupp.sumFinsuppEquivProdFinsupp d).2.degree = m')) :
    coeff d (xVars ℚ f * yVars ℚ g) = 0 := by
  rw [coeff_xVars_mul_yVars]
  rcases not_and_or.mp hd with h | h
  · rw [coeff_eq_zero_of_mem_symmetricFunctionsDeg hf h, zero_mul]
  · rw [coeff_eq_zero_of_mem_symmetricFunctionsDeg hg h, mul_zero]

/-- The degree-`2n` component of the Cauchy kernel is `∑_{λ ⊢ n} p_λ(x) (z_λ⁻¹ p_λ)(y)`. -/
theorem sum_xVars_mul_yVars_eq_homogeneousComponent_cauchyKernel (n : ℕ) :
    ∑ lam : n.Partition,
        xVars ℚ (psumPartFun ℚ lam) * yVars ℚ ((zee lam : ℚ)⁻¹ • psumPartFun ℚ lam) =
      homogeneousComponent (2 * n) (cauchyKernel ℚ) := by
  ext d
  rw [coeff_homogeneousComponent, map_sum]
  simp_rw [map_smul, mul_smul_comm]
  have hterm : ∀ (lam : Par), ¬((Finsupp.sumFinsuppEquivProdFinsupp d).1.degree = lam.1 ∧
      (Finsupp.sumFinsuppEquivProdFinsupp d).2.degree = lam.1) →
      coeff d (((zee lam.2 : ℚ)⁻¹) •
        (xVars ℚ (psumPartFun ℚ lam.2) * yVars ℚ (psumPartFun ℚ lam.2))) = 0 := by
    intro lam h
    rw [map_smul, coeff_xVars_mul_yVars_eq_zero (psumPartFun_mem_symmetricFunctionsDeg ℚ lam.2)
      (psumPartFun_mem_symmetricFunctionsDeg ℚ lam.2) h, smul_zero]
  have hdeg := degree_eq_add_degree d
  split_ifs with hd
  · have hs := hasSum_psumPartFun_cauchyKernel.map (coeff d) (WithPiTopology.continuous_coeff ℚ d)
    have hs' : HasSum ((coeff d) ∘ fun lam : Par =>
        ((zee lam.2 : ℚ)⁻¹) • (xVars ℚ (psumPartFun ℚ lam.2) * yVars ℚ (psumPartFun ℚ lam.2)))
        (∑ lam ∈ Finset.univ.map (Function.Embedding.sigmaMk n), coeff d (((zee lam.2 : ℚ)⁻¹) •
          (xVars ℚ (psumPartFun ℚ lam.2) * yVars ℚ (psumPartFun ℚ lam.2)))) :=
      hasSum_sum_of_ne_finset_zero (fun lam hlam => by
        refine hterm lam fun h => hlam ?_
        obtain ⟨k, mu⟩ := lam
        obtain rfl : k = n := by simp only at h; omega
        exact Finset.mem_map_of_mem _ (Finset.mem_univ mu))
    rw [hs.unique hs', Finset.sum_map]
    simp_rw [map_smul]
    rfl
  · refine Finset.sum_eq_zero fun lam _ => ?_
    have := hterm ⟨n, lam⟩ fun h => hd (by simp only at h; omega)
    simpa only [map_smul] using this

/-- A bilinear form on `Λ_ℚ` with `B(p_λ, p_μ) = z_λ δ_{λμ}`, evaluated on the diagonal in the
power-sum basis: `B(f, f) = ∑_λ c_λ² z_λ`. -/
theorem bilinForm_self_eq_sum {B : LinearMap.BilinForm ℚ (symmetricFunctions ℚ)}
    (b : Module.Basis Par ℚ (symmetricFunctions ℚ))
    (hBb : ∀ i j, B (b i) (b j) = if i = j then (zee i.2 : ℚ) else 0) (x : symmetricFunctions ℚ) :
    B x x = (b.repr x).sum fun i c => c * c * zee i.2 := by
  rw [← LinearMap.BilinForm.sum_repr_mul_repr_mul b x x]
  refine Finsupp.sum_congr fun i hi => ?_
  simp only [hBb, smul_eq_mul, mul_ite, mul_zero]
  rw [Finsupp.sum_ite_eq, if_pos hi, mul_assoc]

end ScalarProductPowerSum

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries

variable (R : Type*) [CommRing R]

/-- **Equation (7.30).** `⟨m_λ, h_μ⟩ = δ_{λμ}` for all `λ, μ ∈ Par` (`0` when `|λ| ≠ |μ|`): the
`m_λ` and the `h_μ` are dual bases. -/
@[enumerative_combinatorics "lem_7_9_p306_eq7_30"]
theorem hallInner_monomialSymm_hsymmPartFun (p q : Par) :
    hallInner R (monomialSymm R p.2) (hsymmPartFun R q.2) = if p = q then 1 else 0 := by
  obtain ⟨a, l⟩ := p
  obtain ⟨b, μ⟩ := q
  rw [hallInner, finsum_eq_single _ a fun k hk => hallInnerDeg_monomialSymm_eq_zero R hk l _]
  by_cases hab : a = b
  · subst hab
    rw [hallInnerDeg_monomialSymm_hsymmPartFun_self]
    simp
  · rw [hallInnerDeg_hsymmPartFun_eq_zero R hab, if_neg fun h => hab (congrArg Sigma.fst h)]

/-- The scalar product is an `R`-bilinear form on `Λ_R` (p. 306). -/
@[enumerative_combinatorics "lem_7_9_p306_bilinear"]
theorem exists_bilinForm_hallInner :
    ∃ B : LinearMap.BilinForm R (symmetricFunctions R),
      ∀ f g : symmetricFunctions R, B f g = hallInner R f g := by
  refine ⟨LinearMap.mk₂ R (fun f g : symmetricFunctions R => hallInner R f g) ?_ ?_ ?_ ?_,
    fun f g => rfl⟩
  · intro f f' g
    obtain ⟨N₁, h₁⟩ := exists_degreeLE R f
    obtain ⟨N₂, h₂⟩ := exists_degreeLE R f'
    obtain ⟨N₃, h₃⟩ := exists_degreeLE R (f + f')
    rw [hallInner_eq_sum_range R (degreeLE_mono R h₁ (by omega : N₁ ≤ max N₁ (max N₂ N₃))),
      hallInner_eq_sum_range R (degreeLE_mono R h₂ (by omega : N₂ ≤ max N₁ (max N₂ N₃))),
      hallInner_eq_sum_range R (degreeLE_mono R h₃ (by omega : N₃ ≤ max N₁ (max N₂ N₃))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Subalgebra.coe_add, map_add, LinearMap.add_apply]
  · intro c f g
    obtain ⟨N₁, h₁⟩ := exists_degreeLE R f
    obtain ⟨N₂, h₂⟩ := exists_degreeLE R (c • f)
    rw [hallInner_eq_sum_range R (degreeLE_mono R h₁ (le_max_left N₁ N₂)),
      hallInner_eq_sum_range R (degreeLE_mono R h₂ (le_max_right N₁ N₂)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Subalgebra.coe_smul, map_smul, LinearMap.smul_apply]
  · intro f g g'
    obtain ⟨N, h⟩ := exists_degreeLE R f
    rw [hallInner_eq_sum_range R h, hallInner_eq_sum_range R h, hallInner_eq_sum_range R h,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Subalgebra.coe_add, map_add]
  · intro c f g
    obtain ⟨N, h⟩ := exists_degreeLE R f
    rw [hallInner_eq_sum_range R h, hallInner_eq_sum_range R h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Subalgebra.coe_smul, map_smul]

/-- The scalar product respects the grading (p. 306): if `f ∈ Λ^m_R`, `g ∈ Λ^n_R` and `m ≠ n`, then
`⟨f, g⟩ = 0`. -/
@[enumerative_combinatorics "lem_7_9_p306_grading"]
theorem hallInner_eq_zero_of_ne {m n : ℕ} {f g : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctionsDeg R m) (hg : g ∈ symmetricFunctionsDeg R n) (hmn : m ≠ n) :
    hallInner R f g = 0 := by
  rw [hallInner]
  refine (finsum_congr fun k => ?_).trans finsum_zero
  obtain rfl | hkm := eq_or_ne k m
  · exact hallInnerDeg_eq_zero_of_right R f fun κ =>
      coeff_eq_zero_of_mem_symmetricFunctionsDeg hg (by rwa [degree_partitionExp])
  · exact hallInnerDeg_eq_zero_of_left R (fun κ =>
      coeff_eq_zero_of_mem_symmetricFunctionsDeg hf (by rwa [degree_partitionExp])) g

/-- **Proposition 7.9.1.** The scalar product is symmetric: `⟨f, g⟩ = ⟨g, f⟩` for all
`f, g ∈ Λ_R`. -/
@[enumerative_combinatorics "prop_7_9_1"]
theorem hallInner_comm {f g : MvPowerSeries ℕ R} (hf : f ∈ symmetricFunctions R)
    (hg : g ∈ symmetricFunctions R) :
    hallInner R f g = hallInner R g f :=
  hallInner_comm_aux R hf hg

/-- **Lemma 7.9.2.** Let `u, v` be families such that, for every `n`, `(u_λ)_{λ ⊢ n}` and
`(v_λ)_{λ ⊢ n}` are bases of `Λ^n_R`. Then `u` and `v` are dual bases if and only if, for every
`n`, `∑_{λ ⊢ n} u_λ(x) v_λ(y)` is the homogeneous component of degree `2n` of
`∏_{i,j} (1 - x_i y_j)⁻¹`. -/
@[enumerative_combinatorics "lem_7_9_2"]
theorem areDualFamilies_iff (u v : ∀ n : ℕ, n.Partition → MvPowerSeries ℕ R)
    (hu : ∀ n, ∃ b : Module.Basis n.Partition R (symmetricFunctionsDeg R n),
      ∀ lam, (b lam : MvPowerSeries ℕ R) = u n lam)
    (hv : ∀ n, ∃ b : Module.Basis n.Partition R (symmetricFunctionsDeg R n),
      ∀ lam, (b lam : MvPowerSeries ℕ R) = v n lam) :
    AreDualFamilies R u v ↔ ∀ n : ℕ,
      ∑ lam : n.Partition, xVars R (u n lam) * yVars R (v n lam) =
        homogeneousComponent (2 * n) (cauchyKernel R) := by
  refine forall_congr' fun n => ?_
  rw [homogeneousComponent_cauchyKernel,
    sum_xVars_mul_yVars_eq_iff R _ _ (mem_symmetricFunctionsDeg_of_basis R hu n)
      (mem_symmetricFunctionsDeg_of_basis R hv n),
    ← mul_transpose_inv_mul_transpose_eq_one_iff R (isUnit_det_hTransition R n), ← Matrix.ext_iff]
  simp only [← hallInner_eq_mul_apply R (u n) (v n) (mem_symmetricFunctionsDeg_of_basis R hu n),
    Matrix.one_apply]

/-- **Proposition 7.9.3**, (7.34). Over `ℚ`, `⟨p_λ, p_μ⟩ = z_λ δ_{λμ}` for all `λ, μ ∈ Par`. -/
@[enumerative_combinatorics "prop_7_9_3"]
theorem hallInner_psumPartFun (p q : Par) :
    hallInner ℚ (psumPartFun ℚ p.2) (psumPartFun ℚ q.2) = if p = q then (zee p.2 : ℚ) else 0 := by
  obtain ⟨m, lam⟩ := p
  obtain ⟨n, mu⟩ := q
  by_cases hmn : m = n
  · subst hmn
    obtain ⟨B, hB⟩ := exists_bilinForm_hallInner ℚ
    have hv : ∀ n, ∃ b : Module.Basis n.Partition ℚ (symmetricFunctionsDeg ℚ n),
        ∀ lam, (b lam : MvPowerSeries ℕ ℚ) = (zee lam : ℚ)⁻¹ • psumPartFun ℚ lam := fun n => by
      obtain ⟨b, hb⟩ := exists_basis_psumPartFun n
      refine ⟨b.unitsSMul fun lam => Units.mk0 ((zee lam : ℚ)⁻¹) (inv_ne_zero (zee_ne_zero lam)),
        fun lam => ?_⟩
      rw [Module.Basis.unitsSMul_apply, Units.smul_def, Submodule.coe_smul, hb, Units.val_mk0]
    have hdual := (areDualFamilies_iff ℚ (fun _ lam => psumPartFun ℚ lam)
      (fun _ lam => (zee lam : ℚ)⁻¹ • psumPartFun ℚ lam) exists_basis_psumPartFun hv).2
      sum_xVars_mul_yVars_eq_homogeneousComponent_cauchyKernel m lam mu
    have hsmul : hallInner ℚ (psumPartFun ℚ lam) ((zee mu : ℚ)⁻¹ • psumPartFun ℚ mu) =
        (zee mu : ℚ)⁻¹ * hallInner ℚ (psumPartFun ℚ lam) (psumPartFun ℚ mu) := by
      have h := hB ⟨_, psumPartFun_mem_symmetricFunctions lam⟩
        ((zee mu : ℚ)⁻¹ • ⟨_, psumPartFun_mem_symmetricFunctions mu⟩)
      rw [map_smul, smul_eq_mul, hB] at h
      exact h.symm
    simp only at hdual
    rw [hsmul] at hdual
    by_cases hlm : lam = mu
    · subst hlm
      rw [if_pos rfl] at hdual ⊢
      field_simp [zee_ne_zero lam] at hdual
      exact hdual
    · rw [if_neg hlm, mul_eq_zero] at hdual
      rw [if_neg fun h => hlm (eq_of_heq (Sigma.mk.inj h).2)]
      exact hdual.resolve_left (inv_ne_zero (zee_ne_zero mu))
  · rw [if_neg fun h => hmn (congrArg Sigma.fst h)]
    exact hallInner_eq_zero_of_ne ℚ (psumPartFun_mem_symmetricFunctionsDeg ℚ lam)
      (psumPartFun_mem_symmetricFunctionsDeg ℚ mu) hmn

/-- **Corollary 7.9.4.** The scalar product on `Λ_ℚ` is positive definite: `⟨f, f⟩ ≥ 0`, with
equality if and only if `f = 0`. -/
@[enumerative_combinatorics "cor_7_9_4"]
theorem hallInner_self_nonneg_and_eq_zero_iff {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctions ℚ) :
    0 ≤ hallInner ℚ f f ∧ (hallInner ℚ f f = 0 ↔ f = 0) := by
  obtain ⟨B, hB⟩ := exists_bilinForm_hallInner ℚ
  obtain ⟨b, hb⟩ := exists_basis_psumPartFun_par
  have hBb : ∀ i j, B (b i) (b j) = if i = j then (zee i.2 : ℚ) else 0 := fun i j => by
    rw [hB, hb, hb, hallInner_psumPartFun]
  set x : symmetricFunctions ℚ := ⟨f, hf⟩
  have hfx : hallInner ℚ f f = (b.repr x).sum fun i c => c * c * zee i.2 := by
    rw [← bilinForm_self_eq_sum b hBb x, hB]
  have hterm : ∀ i, 0 ≤ b.repr x i * b.repr x i * zee i.2 := fun i =>
    mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)
  refine ⟨hfx ▸ Finset.sum_nonneg fun i _ => hterm i, fun h0 => ?_, ?_⟩
  · rw [hfx, Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i] at h0
    have hrepr : b.repr x = 0 := by
      ext i
      by_contra hne
      have := h0 i (Finsupp.mem_support_iff.mpr hne)
      simp only [mul_eq_zero, or_self] at this
      exact this.elim hne (zee_ne_zero i.2)
    exact congrArg Subtype.val (b.repr.map_eq_zero_iff.mp hrepr)
  · rintro rfl
    simp [hallInner]

/-- **Proposition 7.9.5.** The involution `ω` is an isometry: `⟨ωf, ωg⟩ = ⟨f, g⟩` for all
`f, g ∈ Λ_ℚ`. -/
@[enumerative_combinatorics "prop_7_9_5"]
theorem hallInner_omegaInvolution {f g : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (hg : g ∈ symmetricFunctions ℚ) :
    hallInner ℚ (omegaInvolution ℚ f) (omegaInvolution ℚ g) = hallInner ℚ f g := by
  obtain ⟨B, hB⟩ := exists_bilinForm_hallInner ℚ
  obtain ⟨b, hb⟩ := exists_basis_psumPartFun_par
  have hBb : ∀ i j, B (b i) (b j) = if i = j then (zee i.2 : ℚ) else 0 := fun i j => by
    rw [hB, hb, hb, hallInner_psumPartFun]
  let W : symmetricFunctions ℚ →ₗ[ℚ] symmetricFunctions ℚ :=
    b.constr ℚ fun i => (partitionSign i.2 : ℚ) • b i
  have hWb : ∀ i, W (b i) = (partitionSign i.2 : ℚ) • b i := fun i => b.constr_basis ℚ _ i
  have hW : ∀ x : symmetricFunctions ℚ,
      ((W x : symmetricFunctions ℚ) : MvPowerSeries ℕ ℚ) = omegaInvolution ℚ x := by
    have : (symmetricFunctions ℚ).val.toLinearMap ∘ₗ W =
        omegaInvolution ℚ ∘ₗ (symmetricFunctions ℚ).val.toLinearMap := by
      refine b.ext fun i => ?_
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val, hWb,
        Subalgebra.coe_smul, hb, omegaInvolution_psumPartFun]
    exact LinearMap.congr_fun this
  have hsign : ∀ i : Par, (partitionSign i.2 : ℚ) * (partitionSign i.2 : ℚ) = 1 := fun i => by
    simp only [partitionSign, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow, neg_mul_neg,
      mul_one, one_pow]
  have hBW : B.compl₁₂ W W = B := by
    refine LinearMap.BilinForm.ext_basis b fun i j => ?_
    rw [LinearMap.compl₁₂_apply, hWb, hWb, map_smul, map_smul, LinearMap.smul_apply, hBb,
      smul_eq_mul, smul_eq_mul]
    split_ifs with hij
    · subst hij
      rw [← mul_assoc, mul_comm _ (partitionSign i.2 : ℚ), hsign, one_mul]
    · simp
  rw [← hW ⟨f, hf⟩, ← hW ⟨g, hg⟩, ← hB, ← LinearMap.compl₁₂_apply, hBW, hB]

end EnumerativeCombinatorics
