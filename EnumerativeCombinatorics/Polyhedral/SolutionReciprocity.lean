/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.RationalSeries.Basic
public import EnumerativeCombinatorics.Polyhedral.CompletelyFundamental
public import EnumerativeCombinatorics.Polyhedral.SpecializationDegree
public import EnumerativeCombinatorics.Polyhedral.LevelSpecialization

/-!
# Reciprocity and specializations

Section 4.5 of Stanley, *Enumerative Combinatorics* Vol. 1, pp. 557-560: the reciprocity theorem
`Ē(x) = (-1)^d E(1/x)` for linear homogeneous diophantine equations (Theorem 4.5.14), the
characterization of `Ē = γ + E` (Corollary 4.5.16), and the specializations `xᵢ ↦ λ^{aᵢ}`
(Lemma 4.5.17), with the cleared polynomial form and the specialized reciprocity that Section 4.6
applies.

As in Chapter 3, a power series `F` "is" the rational function `N / D` when
`IsPresentation F N D`, and its value at `1/x` is `invVars N / invVars D`; presentations of `E(x)`
and `Ē(x)` exist by Theorem 4.5.11.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Polynomial

variable {ι κ : Type*} [Fintype ι]

omit [Fintype ι] in
/-- An integer multiple of a presented power series is presented by the same multiple of the
numerator over the same denominator. -/
theorem IsPresentation.zsmul {F : MvPowerSeries ι ℤ} {P Q : MvPolynomial ι ℤ}
    (h : IsPresentation F P Q) (c : ℤ) : IsPresentation (c • F) (c • P) Q :=
  ⟨h.1, by
    rw [smul_mul_assoc, h.2]
    exact (MvPolynomial.coe_smul P c).symm⟩

omit [Fintype ι] in
/-- A vector of nonnegative rationals has a positive integer multiple in `ℕ^ι`. -/
theorem exists_nsmul_eq_castQ [Finite ι] {v : ι → ℚ} (hv : ∀ i, 0 ≤ v i) :
    ∃ m : ℕ, 0 < m ∧ ∃ u : ι → ℕ, m • v = castQ u := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨∏ i, (v i).den, Finset.prod_pos fun i _ => (v i).den_pos, ?_⟩
  have hz : ∀ i, ((∏ j, (v j).den : ℕ) : ℚ) * v i =
      (((v i).num * ∏ j ∈ Finset.univ.erase i, ((v j).den : ℤ) : ℤ) : ℚ) := by
    intro i
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨fun i => ((v i).num * ∏ j ∈ Finset.univ.erase i, ((v j).den : ℤ)).toNat, ?_⟩
  funext i
  have h0 : (0 : ℚ) ≤ (((v i).num * ∏ j ∈ Finset.univ.erase i, ((v j).den : ℤ) : ℤ) : ℚ) := by
    rw [← hz i]
    exact mul_nonneg (Nat.cast_nonneg _) (hv i)
  have h0' : 0 ≤ (v i).num * ∏ j ∈ Finset.univ.erase i, ((v j).den : ℤ) := by exact_mod_cast h0
  rw [Pi.smul_apply, nsmul_eq_mul, hz i, castQ, ← Int.cast_natCast, Int.toNat_of_nonneg h0']

/-- For a face `σ` of a triangulation of the solution cone and quasigenerators `α₁, …, α_t` of
`E_σ`, `dim σ = t` and `dim σ ≤ dim C`. -/
theorem coneDim_eq_and_le_of_isQuasigenerators {Φ : Matrix κ ι ℤ}
    {Γ : Finset (PointedCone ℚ (ι → ℚ))} (hΓ : IsTriangulation (solCone Φ) Γ)
    {σ : PointedCone ℚ (ι → ℚ)} (hσ : σ ∈ Γ) {t : ℕ} {α : Fin t → ι → ℕ}
    (hα : IsQuasigenerators (latticePts σ) α) :
    coneDim σ = t ∧ coneDim σ ≤ solDim Φ := by
  classical
  have hσC : (σ : Set (ι → ℚ)) ⊆ solCone Φ := by
    rw [← hΓ.cover]
    exact Set.subset_biUnion_of_mem (u := fun τ : PointedCone ℚ (ι → ℚ) => (τ : Set (ι → ℚ))) hσ
  have hspan : Submodule.span ℚ (σ : Set (ι → ℚ)) =
      Submodule.span ℚ (Set.range fun i => castQ (α i)) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr fun v hv => ?_
      obtain ⟨m, hm, u, hu⟩ := exists_nsmul_eq_castQ (hσC hv).1
      have huσ : u ∈ latticePts σ := by
        change castQ u ∈ σ
        rw [← hu]
        exact σ.nsmul_mem hv m
      rw [hα.2] at huσ
      obtain ⟨n, hn, c, hc⟩ := huσ
      have hsum : ((n * m : ℕ) : ℚ) • v = ∑ i, (c i : ℚ) • castQ (α i) := by
        have := congrArg castQ hc
        rw [Nat.cast_smul_eq_nsmul, mul_nsmul, smul_comm m n v, hu]
        funext j
        simpa [castQ, Finset.sum_apply, Pi.mul_apply] using congrFun this j
      have hnm : ((n * m : ℕ) : ℚ) ≠ 0 := by positivity
      have : v = ((n * m : ℕ) : ℚ)⁻¹ • ∑ i, (c i : ℚ) • castQ (α i) := by
        rw [← hsum, smul_smul, inv_mul_cancel₀ hnm, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span (?_ : α i ∈ latticePts σ)
      rw [hα.2]
      exact ⟨1, one_pos, Pi.single i 1, by simp [Pi.single_apply]⟩
  exact ⟨by rw [coneDim, hspan, finrank_span_eq_card hα.1, Fintype.card_fin],
    Submodule.finrank_mono (Submodule.span_mono hσC)⟩

/-- Each face `σ` of a triangulation of the solution cone has presentations `P / Q` of `E_σ(x)`
and `P' / Q'` of `Ē_σ(x)` with `Ē_σ(x) = (-1)^{dim σ} E_σ(1/x)`, and `dim σ ≤ dim C`. -/
theorem exists_isPresentation_latticePts {Φ : Matrix κ ι ℤ}
    {Γ : Finset (PointedCone ℚ (ι → ℚ))} (hΓ : IsTriangulation (solCone Φ) Γ)
    {σ : PointedCone ℚ (ι → ℚ)} (hσ : σ ∈ Γ) :
    ∃ P Q P' Q' : MvPolynomial ι ℤ, IsPresentation (setGF (latticePts σ)) P Q ∧
      IsPresentation (setGF (latticePtsOpen Γ σ)) P' Q' ∧ coneDim σ ≤ solDim Φ ∧
      algebraMap _ (MvRatFunc ι) P' / algebraMap _ (MvRatFunc ι) Q' =
        (-1) ^ coneDim σ * (invVars P / invVars Q) := by
  obtain ⟨t, α, hα⟩ := (isSimplicialMonoid_latticePts hΓ hσ).1
  obtain ⟨⟨P, Q, hPQ⟩, ⟨P', Q', hPQ'⟩⟩ := exists_isPresentation_setGF_of_isQuasigenerators hα
  obtain ⟨hdim, hle⟩ := coneDim_eq_and_le_of_isQuasigenerators hΓ hσ hα
  refine ⟨P, Q, P', Q', hPQ, ?_, hle, ?_⟩
  · rwa [simplicialInterior_eq_latticePtsOpen hΓ hσ hα] at hPQ'
  · rw [hdim]
    exact simplicialInterior_ratFunc_eq hα hPQ hPQ'

/-- An interior face `σ` of a triangulation of the solution cone with `dim σ ≤ d` satisfies
`(-1)^d (-μ(σ, 1̂)) P(1/x) / Q(1/x) = (-1)^{dim σ} P(1/x) / Q(1/x)`. -/
theorem invVars_neg_mu_smul_div_of_mem_triangInterior {Φ : Matrix κ ι ℤ}
    {Γ : Finset (PointedCone ℚ (ι → ℚ))} (hΓ : IsTriangulation (solCone Φ) Γ)
    {σ : {σ // σ ∈ Γ}} (hσ : σ.1 ∈ triangInterior (solCone Φ) Γ) (hle : coneDim σ.1 ≤ solDim Φ)
    (P Q : MvPolynomial ι ℤ) :
    (-1) ^ solDim Φ * (invVars (-IncidenceAlgebra.mu ℤ (TriangHat.of σ) ⊤ • P) / invVars Q) =
      (-1) ^ coneDim σ.1 * (invVars P / invVars Q) := by
  rw [map_zsmul,
    mu_triangHat_top_of_mem_triangInterior (dualFG_solCone Φ) (salient_solCone Φ) hΓ hσ]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [show coneDim (solCone Φ) = solDim Φ from rfl, hk, Nat.add_sub_cancel_left]
  have hk2 : ((-1 : MvRatFunc ι) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_pow, Int.cast_one]
  linear_combination ((-1) ^ coneDim σ.1 * (invVars P / invVars Q)) * hk2

/-- Theorem 4.5.14 (the reciprocity theorem for linear homogeneous diophantine equations): if `E`
is positive and `d = dim C`, then `Ē(x) = (-1)^d E(1/x)` as rational functions. -/
@[enumerative_combinatorics "thm_4_5_14"]
theorem posSolSet_ratFunc_eq {Φ : Matrix κ ι ℤ} (hE : IsPositiveMonoid Φ)
    {N D N' D' : MvPolynomial ι ℤ} (h : IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N D)
    (h' : IsPresentation (setGF (posSolSet Φ)) N' D') :
    algebraMap _ (MvRatFunc ι) N' / algebraMap _ (MvRatFunc ι) D' =
      (-1) ^ solDim Φ * (invVars N / invVars D) := by
  classical
  obtain ⟨Γ, hΓ, -⟩ := exists_isTriangulation_solCone Φ
  -- Quasigenerators and presentations of `E_σ(x)` and `Ē_σ(x)` for each face `σ`.
  have data : ∀ σ : PointedCone ℚ (ι → ℚ), ∃ (P Q P' Q' : MvPolynomial ι ℤ), σ ∈ Γ →
      IsPresentation (setGF (latticePts σ)) P Q ∧
        IsPresentation (setGF (latticePtsOpen Γ σ)) P' Q' ∧ coneDim σ ≤ solDim Φ ∧
        algebraMap _ (MvRatFunc ι) P' / algebraMap _ (MvRatFunc ι) Q' =
          (-1) ^ coneDim σ * (invVars P / invVars Q) := by
    intro σ
    by_cases hσ : σ ∈ Γ
    · obtain ⟨P, Q, P', Q', hd⟩ := exists_isPresentation_latticePts hΓ hσ
      exact ⟨P, Q, P', Q', fun _ => hd⟩
    · exact ⟨0, 1, 0, 1, fun h => absurd h hσ⟩
  choose P Q P' Q' hdata using data
  have hΓi : ∀ σ ∈ triangInterior (solCone Φ) Γ, σ ∈ Γ := fun σ hσ =>
    (Finset.mem_sdiff.mp hσ).1
  -- The Chapter 3 lemmas on sums of presentations carry an (unused) order on the variables.
  let _ : PartialOrder ι := PartialOrder.lift (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  -- `Ē(x) = ∑_{σ ∈ Γ°} Ē_σ(x)`.
  have hrat := IsPresentation.ratFunc_eq_sum (triangInterior (solCone Φ) Γ)
    (fun σ hσ => (hdata σ (hΓi σ hσ)).2.1) (setGF_posSolSet_eq_sum hE hΓ ▸ h')
  -- `E(x) = ∑_{σ ∈ Γ} (-μ(σ, 1̂)) E_σ(x)`.
  have hEsum : setGF (solMonoid Φ : Set (ι → ℕ)) =
      ∑ σ : {σ // σ ∈ Γ}, (-IncidenceAlgebra.mu ℤ (TriangHat.of σ) ⊤) •
        setGF (latticePts σ.1) := by
    rw [setGF_solMonoid_eq_neg_sum_mu hΓ, ← Finset.sum_neg_distrib]
    simp only [neg_smul]
  have hinv := IsPresentation.invVars_div_eq_sum Finset.univ
    (fun σ _ => ((hdata σ.1 σ.2).1).zsmul
      (-IncidenceAlgebra.mu ℤ (TriangHat.of σ) ⊤)) (hEsum ▸ h)
  rw [hrat, hinv, Finset.mul_sum]
  set g : PointedCone ℚ (ι → ℚ) → MvRatFunc ι :=
    fun σ => (-1) ^ coneDim σ * (invVars (P σ) / invVars (Q σ))
  -- Each face contributes `(-1)^{dim σ} P_σ(1/x) / Q_σ(1/x)` if interior, and `0` otherwise.
  have hpt : ∀ σ : {σ // σ ∈ Γ},
      (-1) ^ solDim Φ * (invVars (-IncidenceAlgebra.mu ℤ (TriangHat.of σ) ⊤ • P σ.1) /
        invVars (Q σ.1)) = if σ.1 ∈ triangInterior (solCone Φ) Γ then g σ.1 else 0 := by
    intro σ
    split_ifs with hσ
    · exact invVars_neg_mu_smul_div_of_mem_triangInterior hΓ hσ (hdata σ.1 σ.2).2.2.1 _ _
    · have hb : σ.1 ∈ triangBoundary (solCone Φ) Γ :=
        Classical.byContradiction fun hb => hσ (Finset.mem_sdiff.mpr ⟨σ.2, hb⟩)
      rw [map_zsmul,
        mu_triangHat_top_of_mem_triangBoundary (dualFG_solCone Φ) (salient_solCone Φ) hΓ hb]
      simp
  rw [Finset.sum_congr rfl fun σ hσ => (hdata σ (hΓi σ hσ)).2.2.2,
    Finset.sum_congr rfl fun σ _ => hpt σ,
    Finset.sum_coe_sort Γ fun σ => if σ ∈ triangInterior (solCone Φ) Γ then g σ else 0,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr fun σ hσ => hΓi σ hσ]

/-- Multiplying a generating function by `x^ν` translates its set by `ν`:
`x^ν G(x) = (ν + G)(x)`. -/
theorem monoVec_mul_setGF_eq_translate (ν : ι → ℕ) (G : Set (ι → ℕ)) :
    (monoVec ν : MvPowerSeries ι ℤ) * setGF G = setGF ((ν + ·) '' G) := by
  classical
  ext d
  rw [monoVec, MvPolynomial.coe_monomial, MvPowerSeries.coeff_monomial_mul, one_mul]
  have key : ⇑d ∈ (ν + ·) '' G ↔ Finsupp.equivFunOnFinite.symm ν ≤ d ∧
      ⇑(d - Finsupp.equivFunOnFinite.symm ν) ∈ G := by
    constructor
    · rintro ⟨x, hx, hxd⟩
      have hd : ∀ i, d i = ν i + x i := fun i => (congrFun hxd i).symm
      refine ⟨fun i => by simp [hd i], ?_⟩
      convert hx using 1
      ext i
      simp [hd i]
    · rintro ⟨hle, hG⟩
      refine ⟨_, hG, funext fun i => ?_⟩
      have := hle i
      simp only [Finsupp.coe_equivFunOnFinite_symm] at this
      simp only [Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_equivFunOnFinite_symm]
      omega
  simp only [setGF, MvPowerSeries.coeff_apply]
  by_cases h1 : Finsupp.equivFunOnFinite.symm ν ≤ d <;>
    by_cases h2 : ⇑(d - Finsupp.equivFunOnFinite.symm ν) ∈ G <;> simp_all

omit [Fintype ι] in
/-- A set `G ⊆ ℕ^ι` is determined by its generating function. -/
theorem eq_of_setGF_eq_translate [Finite ι] {A B : Set (ι → ℕ)} (h : setGF A = setGF B) :
    A = B := by
  classical
  ext x
  have := congrArg (fun F : MvPowerSeries ι ℤ => F (Finsupp.equivFunOnFinite.symm x)) h
  simp only [setGF, Finsupp.coe_equivFunOnFinite_symm] at this
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp_all

/-- The Laurent monomial `x^γ` is `x^{γ⁺} / x^{γ⁻}` with `γ⁺ᵢ = max(γᵢ, 0)` and
`γ⁻ᵢ = max(-γᵢ, 0)`. -/
theorem laurentMono_eq_div_translate (γ : ι → ℤ) :
    laurentMono γ = algebraMap _ (MvRatFunc ι) (monoVec fun i => (γ i).toNat) /
      algebraMap _ (MvRatFunc ι) (monoVec fun i => (-γ i).toNat) := by
  have hX : ∀ i, algebraMap _ (MvRatFunc ι) (MvPolynomial.X (R := ℤ) i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ι ℤ) _)).mpr
      (MvPolynomial.X_ne_zero i)
  have hm : ∀ β : ι → ℕ, algebraMap _ (MvRatFunc ι) (monoVec β) =
      ∏ i, algebraMap _ (MvRatFunc ι) (MvPolynomial.X (R := ℤ) i) ^ β i := by
    intro β
    rw [monoVec, MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype]
    · simp
    · simp
  rw [hm, hm, ← Finset.prod_div_distrib, laurentMono]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hX i), Int.toNat_sub_toNat_neg]

/-- Corollary 4.5.16: for `E` positive and `γ ∈ ℤ^ι`, `E(1/x) = (-1)^d x^γ E(x)` if and only if
`Ē = γ + E` as subsets of `ℤ^ι`. -/
@[enumerative_combinatorics "cor_4_5_16"]
theorem invVars_div_eq_laurentMono_mul_iff {Φ : Matrix κ ι ℤ} (hE : IsPositiveMonoid Φ)
    (γ : ι → ℤ) {N D : MvPolynomial ι ℤ}
    (h : IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N D) :
    invVars N / invVars D =
        (-1) ^ solDim Φ * laurentMono γ *
          (algebraMap _ (MvRatFunc ι) N / algebraMap _ (MvRatFunc ι) D) ↔
      (fun α i => (α i : ℤ)) '' posSolSet Φ =
        (fun α i => γ i + (α i : ℤ)) '' (solMonoid Φ : Set (ι → ℕ)) := by
  obtain ⟨N', h'⟩ := exists_isPresentation_setGF_posSolSet Φ
  have hrec := posSolSet_ratFunc_eq hE h h'
  set D' := cfDenom (solMonoid Φ : Set (ι → ℕ))
  set s : MvRatFunc ι := (-1) ^ solDim Φ
  have hs : s * s = 1 := by rw [← mul_pow]; simp
  have hs0 : s ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  set gp : ι → ℕ := fun i => (γ i).toNat
  set gm : ι → ℕ := fun i => (-γ i).toNat
  have hDK := h.algebraMap_den_ne_zero
  have hD'K := h'.algebraMap_den_ne_zero
  have hgm : algebraMap _ (MvRatFunc ι) (monoVec gm) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ι ℤ) _)).mpr
      (by simp [monoVec, MvPolynomial.monomial_eq_zero])
  have hu : IsUnit ((D : MvPowerSeries ι ℤ) * D') := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_mul, mvPowerSeries_constantCoeff_coe,
      mvPowerSeries_constantCoeff_coe, h.1, h'.1, mul_one]
    exact isUnit_one
  have step1 : invVars N / invVars D = s * laurentMono γ *
        (algebraMap _ (MvRatFunc ι) N / algebraMap _ (MvRatFunc ι) D) ↔
      algebraMap _ (MvRatFunc ι) N' / algebraMap _ (MvRatFunc ι) D' =
        laurentMono γ * (algebraMap _ (MvRatFunc ι) N / algebraMap _ (MvRatFunc ι) D) := by
    have : invVars N / invVars D =
        s * (algebraMap _ (MvRatFunc ι) N' / algebraMap _ (MvRatFunc ι) D') := by
      rw [hrec, ← mul_assoc, hs, one_mul]
    rw [this, mul_assoc s, mul_right_inj' hs0]
  rw [step1, laurentMono_eq_div_translate, div_mul_div_comm,
    div_eq_div_iff hD'K (mul_ne_zero hgm hDK), ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    (IsFractionRing.injective (MvPolynomial ι ℤ) (MvRatFunc ι)).eq_iff, ← MvPolynomial.coe_inj,
    MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul,
    ← h.2, ← h'.2,
    show setGF (posSolSet Φ) * (D' : MvPowerSeries ι ℤ) * ((monoVec gm : MvPowerSeries ι ℤ) * D) =
      (monoVec gm : MvPowerSeries ι ℤ) * setGF (posSolSet Φ) * (D * D') by ring,
    show (monoVec gp : MvPowerSeries ι ℤ) * (setGF (solMonoid Φ : Set (ι → ℕ)) * D) * D' =
      (monoVec gp : MvPowerSeries ι ℤ) * setGF (solMonoid Φ : Set (ι → ℕ)) * (D * D') by ring,
    hu.mul_left_inj, monoVec_mul_setGF_eq_translate, monoVec_mul_setGF_eq_translate]
  rw [show setGF ((gm + ·) '' posSolSet Φ) = setGF ((gp + ·) '' (solMonoid Φ : Set (ι → ℕ))) ↔
      (gm + ·) '' posSolSet Φ = (gp + ·) '' (solMonoid Φ : Set (ι → ℕ)) from
    ⟨eq_of_setGF_eq_translate, congrArg setGF⟩]
  let f : (ι → ℕ) → (ι → ℤ) := fun x i => (x i : ℤ) - gm i
  have hf : Function.Injective f := fun x y hxy => funext fun i => by
    simpa [f] using congrFun hxy i
  rw [← (Set.image_injective.mpr hf).eq_iff, Set.image_image, Set.image_image]
  have e1 : (fun x => f (gm + x)) = fun (α : ι → ℕ) i => (α i : ℤ) := by
    funext x i
    simp [f]
  have e2 : (fun x => f (gp + x)) = fun (α : ι → ℕ) i => γ i + (α i : ℤ) := by
    funext x i
    have := Int.toNat_sub_toNat_neg (γ i)
    simp only [f, gp, gm, Pi.add_apply, Nat.cast_add]
    linarith
  rw [e1, e2]

/-- Under the hypotheses of Lemma 4.5.17 (every level set `{α ∈ E : L(α) = r}`, `r ∈ ℕ`, is finite,
and some `r > 0` has `g(r) > 0`), the specialization `D(λ^{a₁}, …, λ^{a_m})` of the denominator
`D(x) = ∏_{β ∈ CF(E)} (1 - x^β)` is nonzero (p. 559). -/
@[enumerative_combinatorics "lem_4_5_p559_spec_denom_ne_zero"]
theorem specRat_cfDenom_ne_zero {Φ : Matrix κ ι ℤ} {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    (hpos : ∃ r : ℕ, 0 < r ∧ 0 < levelCount Φ a r) :
    specRat a (cfDenom (solMonoid Φ : Set (ι → ℕ))) ≠ 0 := by
  have hpos' := pos_level_of_levelCount_pos (by simpa using hfin 0) hpos
  have hnn : ∀ α ∈ solMonoid Φ, 0 ≤ ∑ i, a i * (α i : ℤ) := fun α hα => by
    by_cases h0 : α = 0
    · simp [h0]
    · exact (hpos' α hα h0).le
  obtain ⟨hsupp, hcc⟩ := cfDenom_levelSpec_supp_and_constantCoeff (cfSet_solMonoid_finite Φ)
  rw [specRat_eq_levelSpecPoly hnn hsupp]
  refine algebraMap_map_ne_zero_of_coeff_zero_levelSpec ?_
  rw [coeff_zero_levelSpecPoly hpos' hsupp, ← MvPolynomial.constantCoeff_eq, hcc]

/-- Lemma 4.5.17 (i): if every level set `{α ∈ E : a₁α₁ + ⋯ + a_mα_m = r}`, `r ∈ ℕ`, is finite and
`g(r) > 0` for some `r > 0`, then `G(λ) = ∑_{r ≥ 0} g(r) λ^r` is the rational function
`E(λ^{a₁}, …, λ^{a_m})`: for every presentation `(N, D)` of `E(x)` with `D(λ^a) ≠ 0`, `G(λ)` is the
expansion of `N(λ^a) / D(λ^a)`. -/
@[enumerative_combinatorics "lem_4_5_17a"]
theorem levelGF_eq_specRat {Φ : Matrix κ ι ℤ} {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    (hpos : ∃ r : ℕ, 0 < r ∧ 0 < levelCount Φ a r) {N D : MvPolynomial ι ℤ}
    (h : IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N D) (hD : specRat a D ≠ 0) :
    ∃ P Q : ℤ[X], Q.coeff 0 = 1 ∧ levelGF Φ a * (Q : PowerSeries ℤ) = (P : PowerSeries ℤ) ∧
      algebraMap ℚ[X] (RatFunc ℚ) (P.map (Int.castRingHom ℚ)) /
          algebraMap ℚ[X] (RatFunc ℚ) (Q.map (Int.castRingHom ℚ)) =
        specRat a N / specRat a D := by
  have hpos' := pos_level_of_levelCount_pos (by simpa using hfin 0) hpos
  obtain ⟨N₀, h₀⟩ := exists_isPresentation_setGF_solMonoid Φ
  exact exists_levelSpec_presentation hfin hpos' subset_rfl h₀
    (cfDenom_levelSpec_supp_and_constantCoeff (cfSet_solMonoid_finite Φ)).1 h hD

/-- The analogue of Lemma 4.5.17 (i) for `Ē`: under the hypotheses of Lemma 4.5.17, the series
`Ḡ(λ) = ∑_{r ≥ 0} ḡ(r) λ^r` with `ḡ(r) = #{α ∈ Ē : L(α) = r}` is the rational function
`Ē(λ^{a₁}, …, λ^{a_m})`: for every presentation `(N, D)` of `Ē(x)` with `D(λ^a) ≠ 0`, `Ḡ(λ)` is the
expansion of `N(λ^a) / D(λ^a)` (p. 559). -/
@[enumerative_combinatorics "lem_4_5_p559_level_pos"]
theorem posSolSet_levelSeries_eq_specRat {Φ : Matrix κ ι ℤ} {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    (hpos : ∃ r : ℕ, 0 < r ∧ 0 < levelCount Φ a r) {N D : MvPolynomial ι ℤ}
    (h : IsPresentation (setGF (posSolSet Φ)) N D) (hD : specRat a D ≠ 0) :
    ∃ P Q : ℤ[X], Q.coeff 0 = 1 ∧
      PowerSeries.mk (fun r : ℕ =>
          ({α : ι → ℕ | α ∈ posSolSet Φ ∧ ∑ i, a i * (α i : ℤ) = r}.ncard : ℤ)) *
          (Q : PowerSeries ℤ) = (P : PowerSeries ℤ) ∧
      algebraMap ℚ[X] (RatFunc ℚ) (P.map (Int.castRingHom ℚ)) /
          algebraMap ℚ[X] (RatFunc ℚ) (Q.map (Int.castRingHom ℚ)) =
        specRat a N / specRat a D := by
  have hpos' := pos_level_of_levelCount_pos (by simpa using hfin 0) hpos
  obtain ⟨N₀, h₀⟩ := exists_isPresentation_setGF_posSolSet Φ
  exact exists_levelSpec_presentation hfin hpos' (fun _ hα => hα.1) h₀
    (cfDenom_levelSpec_supp_and_constantCoeff (cfSet_solMonoid_finite Φ)).1 h hD

/-- The substitution `λ ↦ 1/λ` sends `λ` to `1/λ`. -/
theorem ratFuncInvX_X_specInv {K : Type*} [Field K] :
    ratFuncInvX (RatFunc.X : RatFunc K) = RatFunc.X⁻¹ := by
  refine (RatFunc.liftAlgHom_apply _ _ _).trans ?_
  rw [RatFunc.num_X, RatFunc.denom_X]
  simp

omit [Fintype ι] in
/-- Specializing at `-a` is specializing at `a`, then substituting `λ ↦ 1/λ` (p. 559). -/
@[enumerative_combinatorics "lem_4_5_p559_spec_inv"]
theorem ratFuncInvX_specRat (a : ι → ℤ) (F : MvPolynomial ι ℤ) :
    ratFuncInvX (specRat a F) = specRat (-a) F := by
  have : (ratFuncInvX (K := ℚ) : RatFunc ℚ →+* RatFunc ℚ).comp
      (specRat a : MvPolynomial ι ℤ →+* RatFunc ℚ) =
        (specRat (-a) : MvPolynomial ι ℤ →+* RatFunc ℚ) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp [specRat, map_zpow₀, ratFuncInvX_X_specInv, zpow_neg]
  exact congrArg (fun f => f F) this

open IncidenceAlgebra in
/-- Steps 2 and 4 of Lemma 4.5.17 (ii): for a face `σ` of a triangulation of the solution cone,
if every nonzero element of `E` has positive level, then `E_σ(x)` specializes to
`A_σ / B_σ = (∑_{β ∈ D_σ} λ^{L(β)}) / ∏ᵢ (1 - λ^{L(αᵢ)})`, and either `σ` lies in the boundary
of the (nonzero) solution cone or `v_∞(A_σ / B_σ) < 1`. -/
theorem exists_hasSpecRatValue_latticePts [DecidableEq (RatFunc ℚ)]
    {Φ : Matrix κ ι ℤ} {a : ι → ℤ} {Γ : Finset (PointedCone ℚ (ι → ℚ))}
    (hΓ : IsTriangulation (solCone Φ) Γ)
    (hL : ∀ β ∈ solMonoid Φ, β ≠ 0 → 0 < ∑ i, a i * (β i : ℤ))
    {v₀ : ι → ℚ} (hv₀ : v₀ ∈ solCone Φ) (hv₀0 : v₀ ≠ 0)
    {σ : PointedCone ℚ (ι → ℚ)} (hσ : σ ∈ Γ) :
    ∃ r, HasSpecRatValue a (setGF (latticePts σ)) r ∧
      (σ ∈ triangBoundary (solCone Φ) Γ ∨ RatFunc.inftyValuation ℚ r < 1) := by
  classical
  obtain ⟨t, α, hα⟩ := (isSimplicialMonoid_latticePts hΓ hσ).1
  obtain ⟨M, hM, hME⟩ := exists_addSubmonoid_latticePts hΓ hσ
  have hαE : ∀ i, α i ∈ solMonoid Φ := fun i => hME (by
    rw [← SetLike.mem_coe, hM, hα.2]
    refine ⟨1, one_pos, Pi.single i 1, ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp)
  have hα0 : ∀ i, α i ≠ 0 := fun i h => hα.1.ne_zero i (by
    funext j
    simp [h, castQ])
  have hLα : ∀ i, 0 < ∑ j, a j * (α i j : ℤ) := fun i => hL _ (hαE i) (hα0 i)
  obtain ⟨hDfin, -⟩ := paraSet_finite_and_paraSetBar_finite α
  have hvQ : RatFunc.inftyValuation ℚ (specRat a (∏ i, (1 - monoVec (α i)))) =
      WithZero.exp (∑ i, ∑ j, a j * (α i j : ℤ)) := by
    simp only [map_prod, map_sub, map_one, specRat_monoVec]
    rw [withZeroExp_sum]
    exact Finset.prod_congr rfl fun i _ => inftyValuation_one_sub_X_zpow (hLα i)
  have hQ0 : specRat a (∏ i, (1 - monoVec (α i))) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvQ
    exact WithZero.exp_ne_zero hvQ.symm
  refine ⟨specRat a (∑ β ∈ hDfin.toFinset, monoVec β) / specRat a (∏ i, (1 - monoVec (α i))),
    ⟨_, _, ?_, hQ0, rfl⟩, ?_⟩
  · rw [← setGF_eq_coe_sum_monoVec hDfin, ← setGF_mul_prod_one_sub_monoVec hα]
    congr 1
    exact (map_prod MvPolynomial.coeToMvPowerSeries.ringHom _ _).trans
      (Finset.prod_congr rfl fun i _ =>
        (map_sub MvPolynomial.coeToMvPowerSeries.ringHom _ _).trans (by rw [map_one]; rfl))
  by_cases ht : t = 0
  · left
    refine Finset.mem_filter.mpr ⟨hσ, fun v hv => ?_⟩
    have hvC : v ∈ (solCone Φ : Set (ι → ℚ)) := hΓ.cover ▸ Set.mem_biUnion hσ hv
    obtain ⟨n, hn, γ, hγ⟩ := exists_castQ_eq_nsmul hvC.1
    have hγσ : γ ∈ latticePts σ := by
      change castQ γ ∈ σ
      rw [hγ, Nat.cast_smul_eq_nsmul]
      exact nsmul_mem (SetLike.mem_coe.mp hv) n
    rw [hα.2] at hγσ
    obtain ⟨m, hm, c, hc⟩ := hγσ
    subst ht
    simp only [Finset.univ_eq_empty, Finset.sum_empty, smul_eq_zero] at hc
    have hγ0 : γ = 0 := hc.resolve_left hm.ne'
    have hv0 : v = 0 := by
      subst hγ0
      have h0 : (n : ℚ) • v = 0 := by
        rw [← hγ]
        funext i
        simp [castQ]
      exact (smul_eq_zero.mp h0).resolve_left (by exact_mod_cast hn.ne')
    rw [hv0]
    exact zero_mem_coneBoundary_solCone hv₀ hv₀0
  · right
    have hQpos : 0 < RatFunc.inftyValuation ℚ (specRat a (∏ i, (1 - monoVec (α i)))) := by
      rw [hvQ]
      exact WithZero.exp_pos
    rw [map_div₀, div_lt_one₀ hQpos, hvQ, map_sum]
    refine Valuation.map_sum_lt _ (WithZero.exp_ne_zero) fun β hβ => ?_
    rw [specRat_monoVec, RatFunc.inftyValuation.X_zpow, WithZero.exp_lt_exp]
    obtain ⟨b, hb, hβb⟩ := (Set.Finite.mem_toFinset hDfin).mp hβ
    have hβj : ∀ j, (β j : ℚ) = ∑ i, b i * (α i j : ℚ) := fun j => by
      have := congrFun hβb j
      simpa [castQ, Finset.sum_apply] using this
    have key : ((∑ j, a j * (β j : ℤ) : ℤ) : ℚ) =
        ∑ i, b i * ((∑ j, a j * (α i j : ℤ) : ℤ) : ℚ) := by
      push_cast
      simp_rw [hβj, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero ht⟩, by simp⟩
    have hlt : ((∑ j, a j * (β j : ℤ) : ℤ) : ℚ) < ((∑ i, ∑ j, a j * (α i j : ℤ) : ℤ) : ℚ) := by
      rw [key, Int.cast_sum]
      refine Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_
      exact mul_lt_of_lt_one_left (by exact_mod_cast hLα i) (hb i).2
    exact_mod_cast hlt

/-- An integer polynomial with constant coefficient `1` is nonzero as a power series. -/
theorem coe_ne_zero_of_coeff_zero_eq_one {R : Type*} [CommSemiring R] [Nontrivial R] {Q : R[X]}
    (hQ : Q.coeff 0 = 1) : (Q : PowerSeries R) ≠ 0 := by
  rw [Ne, Polynomial.coe_eq_zero_iff]
  rintro rfl
  simp at hQ

/-- Lemma 4.5.17, step 5: under the hypotheses of Lemma 4.5.17, `G(λ) ≠ 0`. -/
theorem specRat_div_ne_zero_of_isPresentation {Φ : Matrix κ ι ℤ} {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    (hpos : ∃ r : ℕ, 0 < r ∧ 0 < levelCount Φ a r) {N D : MvPolynomial ι ℤ}
    (h : IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N D) (hD : specRat a D ≠ 0) :
    specRat a N / specRat a D ≠ 0 := by
  classical
  obtain ⟨P, Q, hQ0, hGQ, hPQ⟩ := levelGF_eq_specRat hfin hpos h hD
  intro hR
  rw [hR] at hPQ
  have hinj : Function.Injective
      (fun p : ℤ[X] => algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ))) :=
    (RatFunc.algebraMap_injective ℚ).comp
      (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)
  have hQne : Q ≠ 0 := fun h0 => by simp [h0] at hQ0
  have hQne' : algebraMap ℚ[X] (RatFunc ℚ) (Q.map (Int.castRingHom ℚ)) ≠ 0 := fun h0 =>
    hQne (hinj (by simpa using h0))
  have hP : P = 0 := hinj (by simpa [hQne'] using hPQ)
  rw [hP, Polynomial.coe_zero] at hGQ
  have hG : levelGF Φ a = 0 :=
    (mul_eq_zero.mp hGQ).resolve_right (coe_ne_zero_of_coeff_zero_eq_one hQ0)
  have h0 := congrArg (PowerSeries.coeff 0) hG
  simp only [levelGF, PowerSeries.coeff_mk, map_zero, Nat.cast_eq_zero] at h0
  rw [levelCount, Set.ncard_eq_zero (hfin 0)] at h0
  have hmem : (0 : ι → ℕ) ∈
      {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, a i * (α i : ℤ) = ((0 : ℕ) : ℤ)} :=
    ⟨(solMonoid Φ).zero_mem, by simp⟩
  rw [h0] at hmem
  exact hmem

open IncidenceAlgebra in
/-- Lemma 4.5.17 (ii): under the hypotheses of Lemma 4.5.17, `deg G(λ) < 0`. -/
@[enumerative_combinatorics "lem_4_5_17b"]
theorem intDegree_specRat_div_lt_zero {Φ : Matrix κ ι ℤ} {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    (hpos : ∃ r : ℕ, 0 < r ∧ 0 < levelCount Φ a r) {N D : MvPolynomial ι ℤ}
    (h : IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N D) (hD : specRat a D ≠ 0) :
    (specRat a N / specRat a D).intDegree < 0 := by
  classical
  obtain ⟨r₀, hr₀, hg⟩ := hpos
  obtain ⟨α₀, hα₀E, hα₀L⟩ : ∃ α₀ : ι → ℕ, α₀ ∈ solMonoid Φ ∧ ∑ i, a i * (α₀ i : ℤ) = r₀ :=
    Set.nonempty_of_ncard_ne_zero hg.ne'
  have hL : ∀ β ∈ solMonoid Φ, β ≠ 0 → 0 < ∑ i, a i * (β i : ℤ) := fun β hβ hβ0 =>
    level_pos_of_mem_solMonoid (hfin 0) hα₀E (by omega) hβ hβ0
  have hv₀ : castQ α₀ ∈ solCone Φ := mem_solMonoid_iff_castQ_mem_solCone.mp hα₀E
  have hv₀0 : castQ α₀ ≠ 0 := by
    intro h0
    have : α₀ = 0 := funext fun i => by simpa [castQ] using congrFun h0 i
    subst this
    simp only [Pi.zero_apply, Nat.cast_zero, mul_zero, Finset.sum_const_zero] at hα₀L
    omega
  -- Step 5: `R ≠ 0`.
  have hR0 := specRat_div_ne_zero_of_isPresentation hfin ⟨r₀, hr₀, hg⟩ h hD
  -- Steps 2-4: the decomposition `R = -∑_σ μ(σ, 1̂) A_σ / B_σ`.
  obtain ⟨Γ, hΓ, -⟩ := exists_isTriangulation_solCone Φ
  choose rσ hrσ using fun σ : {σ // σ ∈ Γ} =>
    exists_hasSpecRatValue_latticePts hΓ hL hv₀ hv₀0 σ.2
  have hval : HasSpecRatValue a (setGF (solMonoid Φ : Set (ι → ℕ)))
      (-∑ σ, mu ℤ (TriangHat.of σ) ⊤ • rσ σ) := by
    rw [setGF_solMonoid_eq_neg_sum_mu hΓ]
    exact (HasSpecRatValue.sum _ fun σ _ => (hrσ σ).1.zsmul _).neg
  have hR : specRat a N / specRat a D = -∑ σ, mu ℤ (TriangHat.of σ) ⊤ • rσ σ :=
    HasSpecRatValue.eq ⟨N, D, h.2, hD, rfl⟩ hval
  -- Step 6: conclusion.
  apply intDegree_neg_of_inftyValuation_lt_one hR0
  rw [hR, Valuation.map_neg]
  refine Valuation.map_sum_lt _ one_ne_zero fun σ _ => ?_
  rcases (hrσ σ).2 with hb | hlt
  · rw [mu_triangHat_top_of_mem_triangBoundary (dualFG_solCone Φ) (salient_solCone Φ) hΓ hb,
      zero_smul, map_zero]
    exact zero_lt_one
  · rw [zsmul_eq_mul, map_mul]
    calc _ ≤ 1 * RatFunc.inftyValuation ℚ (rσ σ) :=
          mul_le_mul_left (inftyValuation_intCast_le_one _) _
      _ < 1 := by
        rw [one_mul]
        exact hlt

omit [Fintype ι] in
/-- Specializing `xᵢ ↦ λ^{aᵢ}` with `a ∈ ℕ^ι` factors through `xᵢ ↦ X^{aᵢ}` into `ℤ[X]`. -/
theorem specRat_natCast_eq_algebraMap_map_aeval (a : ι → ℕ) (F : MvPolynomial ι ℤ) :
    specRat (fun i => (a i : ℤ)) F = algebraMap ℚ[X] (RatFunc ℚ)
      (((MvPolynomial.aeval fun i => (X : ℤ[X]) ^ a i) F).map (Int.castRingHom ℚ)) := by
  have : (specRat (fun i => (a i : ℤ))).toRingHom =
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))).comp
        (MvPolynomial.aeval fun i => (X : ℤ[X]) ^ a i).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro i
      simp [specRat, RatFunc.algebraMap_X]
  exact RingHom.congr_fun this F

/-- Lemma 4.5.17 with `a ∈ ℕ^ι`, in cleared polynomial form: `G(λ) · Q(λ) = P(λ)` with
`Q(λ) = ∏_{β ∈ CF(E)} (1 - λ^{L(β)})` and `deg P < deg Q` (p. 559). -/
@[enumerative_combinatorics "lem_4_5_p559_level_cleared"]
theorem exists_levelGF_mul_eq_of_degree_lt {Φ : Matrix κ ι ℤ} {a : ι → ℕ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, (a i : ℤ) * (α i : ℤ) = r}.Finite)
    (hpos : ∃ r : ℕ, 0 < r ∧ 0 < levelCount Φ (fun i => (a i : ℤ)) r) :
    ∃ P : ℤ[X],
      P.degree <
          (∏ᶠ β ∈ cfSet (solMonoid Φ : Set (ι → ℕ)), (1 - X ^ ∑ i, a i * β i) : ℤ[X]).degree ∧
        levelGF Φ (fun i => (a i : ℤ)) *
            ((∏ᶠ β ∈ cfSet (solMonoid Φ : Set (ι → ℕ)), (1 - X ^ ∑ i, a i * β i) : ℤ[X]) :
              PowerSeries ℤ) =
          (P : PowerSeries ℤ) := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_isPresentation_setGF_solMonoid Φ
  have hD₀ := specRat_cfDenom_ne_zero hfin hpos
  have hcf := cfSet_solMonoid_finite Φ
  set Q : ℤ[X] := ∏ᶠ β ∈ cfSet (solMonoid Φ : Set (ι → ℕ)), (1 - X ^ ∑ i, a i * β i) with hQdef
  set φ : ℤ[X] →+* RatFunc ℚ :=
    (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) with hφ
  have hφinj : Function.Injective φ :=
    (RatFunc.algebraMap_injective ℚ).comp
      (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)
  set ev : MvPolynomial ι ℤ →ₐ[ℤ] ℤ[X] := MvPolynomial.aeval fun i => (X : ℤ[X]) ^ a i
  have hspφ : ∀ F : MvPolynomial ι ℤ, specRat (fun i => (a i : ℤ)) F = φ (ev F) :=
    specRat_natCast_eq_algebraMap_map_aeval a
  have hQ : ev (cfDenom (solMonoid Φ : Set (ι → ℕ))) = Q := by
    rw [cfDenom, hQdef, finprod_mem_eq_finite_toFinset_prod _ hcf,
      finprod_mem_eq_finite_toFinset_prod _ hcf, map_prod]
    refine Finset.prod_congr rfl fun β _ => ?_
    rw [map_sub, map_one, monoVec, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [← pow_mul, Finset.prod_pow_eq_pow_sum]
  have hφQ : φ Q = specRat (fun i => (a i : ℤ)) (cfDenom (solMonoid Φ : Set (ι → ℕ))) := by
    rw [hspφ, hQ]
  have hφQ0 : φ Q ≠ 0 := hφQ ▸ hD₀
  have hQ0 : Q ≠ 0 := fun h0 => hφQ0 (by rw [h0, map_zero])
  obtain ⟨P', Q', hQ'0, hGQ', hPQ'⟩ := levelGF_eq_specRat hfin hpos hN₀ hD₀
  change φ P' / φ Q' = _ at hPQ'
  rw [hspφ N₀, ← hφQ] at hPQ'
  have hQ'ne : Q' ≠ 0 := fun h0 => by simp [h0] at hQ'0
  have hφQ'0 : φ Q' ≠ 0 := fun h0 => hQ'ne (hφinj (by rw [h0, map_zero]))
  have hcross : P' * Q = ev N₀ * Q' := by
    apply hφinj
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hφQ'0 hφQ0).mp hPQ'
  refine ⟨ev N₀, ?_, ?_⟩
  · by_cases hP : ev N₀ = 0
    · rw [hP, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hQ0)
    · have hdeg := intDegree_specRat_div_lt_zero hfin hpos hN₀ hD₀
      rw [hspφ N₀, ← hφQ] at hdeg
      have hφP0 : φ (ev N₀) ≠ 0 := fun h0 => hP (hφinj (by rw [h0, map_zero]))
      rw [RatFunc.intDegree_div hφP0 hφQ0] at hdeg
      simp only [φ, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        RatFunc.intDegree_polynomial,
        Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int] at hdeg
      exact degree_lt_degree (by omega)
  · apply mul_right_cancel₀ (coe_ne_zero_of_coeff_zero_eq_one hQ'0)
    rw [mul_assoc, mul_comm (Q : PowerSeries ℤ), ← mul_assoc, hGQ', ← Polynomial.coe_mul,
      ← Polynomial.coe_mul, hcross]

omit [Fintype ι] in
/-- A ring homomorphism to a field commutes with integer powers of a unit. -/
theorem map_val_zpow {A L : Type*} [CommRing A] [Field L] (f : A →+* L) (u : Aˣ)
    (n : ℤ) : f ((u ^ n : Aˣ) : A) = f (u : A) ^ n := by
  have := Units.coe_map (f : A →* L) (u ^ n)
  rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map] at this
  exact this.symm

omit [Fintype ι] in
/-- `∏ᵢ x^{fᵢ} = x^{∑ᵢ fᵢ}` for a nonzero `x` in a field. -/
theorem prod_zpow_eq_zpow_sum_of_ne_zero {L : Type*} [Field L] (s : Finset ι) {x : L}
    (hx : x ≠ 0) (f : ι → ℤ) : ∏ i ∈ s, x ^ f i = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hx]

/-- The monomial `∏ᵢ xᵢ` is a unit in the field of rational functions. -/
theorem isUnit_algebraMap_prod_X :
    IsUnit (algebraMap (MvPolynomial ι ℤ) (MvRatFunc ι) (∏ i, MvPolynomial.X i)) := by
  refine isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_)
  exact Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i

/-- The specialization `xᵢ ↦ λ^{aᵢ}` of the monomial `∏ᵢ xᵢ` is a unit. -/
theorem isUnit_specRat_prod_X (a : ι → ℤ) :
    IsUnit ((specRat a : MvPolynomial ι ℤ →+* RatFunc ℚ) (∏ i, MvPolynomial.X i)) := by
  refine isUnit_iff_ne_zero.mpr ?_
  simp only [RingHom.coe_coe, map_prod, specRat, MvPolynomial.aeval_X]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ RatFunc.X_ne_zero

/-- The Laurent polynomials, the localization of `ℤ[x]` at `∏ᵢ xᵢ`, embed in the field of
rational functions. -/
theorem injective_lift_away_prod_X :
    Function.Injective (IsLocalization.Away.lift (∏ i, MvPolynomial.X i) isUnit_algebraMap_prod_X :
      Localization.Away (∏ i, MvPolynomial.X i : MvPolynomial ι ℤ) →+* MvRatFunc ι) := by
  refine (IsLocalization.lift_injective_iff _).mpr fun x y => ?_
  rw [(IsLocalization.injective (Localization.Away (∏ i, MvPolynomial.X i : MvPolynomial ι ℤ))
      (M := Submonoid.powers (∏ i, MvPolynomial.X i : MvPolynomial ι ℤ)) ?_).eq_iff,
    (IsFractionRing.injective (MvPolynomial ι ℤ) (MvRatFunc ι)).eq_iff]
  exact powers_le_nonZeroDivisors_of_noZeroDivisors
    (Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i)

/-- Specializing an identity of Laurent expressions: an identity
`F₁ · G₁(1/x) · x^{γ₁} = F₂ · G₂(1/x) · x^{γ₂}` in the field of rational functions specializes
under `xᵢ ↦ λ^{aᵢ}` to `F₁(λ^a) G₁(λ^{-a}) λ^{L(γ₁)} = F₂(λ^a) G₂(λ^{-a}) λ^{L(γ₂)}`. Both sides
factor through the Laurent polynomials, the localization of `ℤ[x]` at `∏ᵢ xᵢ`, which embeds in
the field of rational functions. -/
theorem specRat_mul_eq_of_algebraMap_mul_invVars_eq (a : ι → ℤ)
    {F₁ G₁ F₂ G₂ : MvPolynomial ι ℤ} {γ₁ γ₂ : ι → ℤ}
    (h : algebraMap _ (MvRatFunc ι) F₁ * invVars G₁ * laurentMono γ₁ =
      algebraMap _ (MvRatFunc ι) F₂ * invVars G₂ * laurentMono γ₂) :
    specRat a F₁ * specRat (-a) G₁ * RatFunc.X ^ (∑ i, a i * γ₁ i) =
      specRat a F₂ * specRat (-a) G₂ * RatFunc.X ^ (∑ i, a i * γ₂ i) := by
  classical
  set p : MvPolynomial ι ℤ := ∏ i, MvPolynomial.X i
  let A := Localization.Away p
  have hu : ∀ i, IsUnit (algebraMap _ A (MvPolynomial.X i)) := fun i =>
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
      (IsLocalization.Away.algebraMap_isUnit p)
  let u : ι → Aˣ := fun i => (hu i).unit
  have hu' : ∀ i, (u i : A) = algebraMap _ A (MvPolynomial.X i) := fun i => (hu i).unit_spec
  let σ : MvPolynomial ι ℤ →+* A := MvPolynomial.eval₂Hom (algebraMap ℤ A)
    fun i => ((u i ^ (-1 : ℤ) : Aˣ) : A)
  let lam : (ι → ℤ) → A := fun γ => ∏ i, ((u i ^ γ i : Aˣ) : A)
  have hpK : IsUnit (algebraMap _ (MvRatFunc ι) p) := isUnit_algebraMap_prod_X
  have hpR : IsUnit ((specRat a : MvPolynomial ι ℤ →+* RatFunc ℚ) p) := isUnit_specRat_prod_X a
  let j : A →+* MvRatFunc ι := IsLocalization.Away.lift p hpK
  let ψ : A →+* RatFunc ℚ := IsLocalization.Away.lift p hpR
  have hj : ∀ F, j (algebraMap _ A F) = algebraMap _ (MvRatFunc ι) F :=
    IsLocalization.Away.lift_eq p hpK
  have hψ : ∀ F, ψ (algebraMap _ A F) = specRat a F :=
    IsLocalization.Away.lift_eq p hpR
  have hjinj : Function.Injective j := injective_lift_away_prod_X
  have hjσ : ∀ G, j (σ G) = invVars G := fun G => by
    change (j.comp σ) G = (invVars : MvPolynomial ι ℤ →ₐ[ℤ] MvRatFunc ι).toRingHom G
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [σ]
    · simp only [RingHom.coe_comp, Function.comp_apply, σ, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X]
      rw [map_val_zpow, hu', hj]
      simp [invVars]
  have hψσ : ∀ G, ψ (σ G) = specRat (-a) G := fun G => by
    change (ψ.comp σ) G = (specRat (-a) : MvPolynomial ι ℤ →ₐ[ℤ] RatFunc ℚ).toRingHom G
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [σ]
    · simp only [RingHom.coe_comp, Function.comp_apply, σ, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X]
      rw [map_val_zpow, hu', hψ]
      simp [specRat, zpow_neg]
  have hjl : ∀ γ, j (lam γ) = laurentMono γ := fun γ => by
    simp only [lam, map_prod, map_val_zpow, hu', hj, laurentMono]
  have hψl : ∀ γ, ψ (lam γ) = RatFunc.X ^ (∑ i, a i * γ i) := by
    intro γ
    simp only [lam, map_prod, map_val_zpow, hu', hψ, specRat, MvPolynomial.aeval_X,
      ← zpow_mul]
    exact prod_zpow_eq_zpow_sum_of_ne_zero _ RatFunc.X_ne_zero _
  have key : algebraMap _ A F₁ * σ G₁ * lam γ₁ = algebraMap _ A F₂ * σ G₂ * lam γ₂ :=
    hjinj (by simpa only [map_mul, hj, hjσ, hjl] using h)
  simpa only [map_mul, hψ, hψσ, hψl] using congrArg ψ key

omit [Fintype ι] in
/-- `F(λ^{-a}) ≠ 0` when `F(λ^a) ≠ 0`: the two differ by the substitution `λ ↦ 1/λ`. -/
theorem specRat_neg_ne_zero {a : ι → ℤ} {F : MvPolynomial ι ℤ}
    (hF : specRat a F ≠ 0) : specRat (-a) F ≠ 0 := by
  rw [← ratFuncInvX_specRat]
  exact (_root_.map_ne_zero _).mpr hF

/-- The specialized reciprocity: for `E` positive and `a ∈ ℤ^ι`, `Ḡ(λ) = (-1)^d G(1/λ)`, where
`Ḡ(λ) = Ē(λ^{a₁}, …, λ^{a_m})` and `G(1/λ) = E(λ^{-a₁}, …, λ^{-a_m})`, for presentations whose
specialized denominators are nonzero (pp. 559, 562). -/
@[enumerative_combinatorics "lem_4_5_p559_specialize_recip"]
theorem specRat_posSolSet_div_eq {Φ : Matrix κ ι ℤ} (hE : IsPositiveMonoid Φ) {a : ι → ℤ}
    {N D N' D' : MvPolynomial ι ℤ}
    (h : IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N D)
    (h' : IsPresentation (setGF (posSolSet Φ)) N' D') (hD : specRat a D ≠ 0)
    (hD' : specRat a D' ≠ 0) :
    specRat a N' / specRat a D' = (-1) ^ solDim Φ * (specRat (-a) N / specRat (-a) D) := by
  have hrec := posSolSet_ratFunc_eq hE h h'
  have hD'K := h'.algebraMap_den_ne_zero
  have hDinv := invVars_ne_zero_of_constantCoeff_eq_one h.1
  have hDn := specRat_neg_ne_zero hD
  have e : algebraMap _ (MvRatFunc ι) N' * invVars D * laurentMono 0 =
      algebraMap _ (MvRatFunc ι) ((-1) ^ solDim Φ * D') * invVars N * laurentMono 0 := by
    rw [map_mul, map_pow, map_neg, map_one]
    field_simp at hrec
    linear_combination laurentMono 0 * hrec
  have hs := specRat_mul_eq_of_algebraMap_mul_invVars_eq a e
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zpow_zero, mul_one, map_mul,
    map_pow, map_neg, map_one] at hs
  field_simp
  linear_combination hs

/-- The specialization of Corollary 4.5.16: if `E` is positive and `Ē = γ + E` with `γ ∈ ℤ^ι`,
then `G(1/λ) = (-1)^d λ^{L(γ)} G(λ)` for `a ∈ ℤ^ι` and a presentation whose specialized
denominator is nonzero (pp. 559, 562). -/
@[enumerative_combinatorics "lem_4_5_p559_specialize_shift"]
theorem specRat_neg_div_eq_of_image_eq {Φ : Matrix κ ι ℤ} (hE : IsPositiveMonoid Φ) {a : ι → ℤ}
    {γ : ι → ℤ}
    (hγ : (fun α i => (α i : ℤ)) '' posSolSet Φ =
      (fun α i => γ i + (α i : ℤ)) '' (solMonoid Φ : Set (ι → ℕ)))
    {N D : MvPolynomial ι ℤ} (h : IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N D)
    (hD : specRat a D ≠ 0) :
    specRat (-a) N / specRat (-a) D =
      (-1) ^ solDim Φ * RatFunc.X ^ (∑ i, a i * γ i) * (specRat a N / specRat a D) := by
  have hcor := (invVars_div_eq_laurentMono_mul_iff hE γ h).mpr hγ
  have hDK := h.algebraMap_den_ne_zero
  have hDinv := invVars_ne_zero_of_constantCoeff_eq_one h.1
  have hDn := specRat_neg_ne_zero hD
  have e : algebraMap _ (MvRatFunc ι) D * invVars N * laurentMono 0 =
      algebraMap _ (MvRatFunc ι) ((-1) ^ solDim Φ * N) * invVars D * laurentMono γ := by
    rw [map_mul, map_pow, map_neg, map_one]
    field_simp at hcor
    rw [show laurentMono (0 : ι → ℤ) = 1 by simp [laurentMono]]
    linear_combination hcor
  have hs := specRat_mul_eq_of_algebraMap_mul_invVars_eq a e
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zpow_zero, mul_one, map_mul,
    map_pow, map_neg, map_one] at hs
  field_simp
  linear_combination hs

/-- The hypotheses of Theorem 4.5.14 and Lemma 4.5.17 can hold together: for the empty system in
one variable, `E = ℕ` is positive, every level set of `L(α) = α₁` is finite, and `g(1) > 0`. -/
@[enumerative_combinatorics "lem_4_5_p559_level_witness"]
theorem isPositiveMonoid_and_level_hyps_witness :
    IsPositiveMonoid (0 : Matrix (Fin 0) (Fin 1) ℤ) ∧
      (∀ r : ℕ, {α : Fin 1 → ℕ | α ∈ solMonoid (0 : Matrix (Fin 0) (Fin 1) ℤ) ∧
        ∑ i, (1 : ℤ) * (α i : ℤ) = r}.Finite) ∧
      ∃ r : ℕ, 0 < r ∧ 0 < levelCount (0 : Matrix (Fin 0) (Fin 1) ℤ) (fun _ => 1) r := by
  have hmem : ∀ α : Fin 1 → ℕ, α ∈ solMonoid (0 : Matrix (Fin 0) (Fin 1) ℤ) := fun α =>
    show (0 : Matrix (Fin 0) (Fin 1) ℤ).mulVec _ = 0 from Matrix.zero_mulVec _
  have hset : ∀ r : ℕ, {α : Fin 1 → ℕ | α ∈ solMonoid (0 : Matrix (Fin 0) (Fin 1) ℤ) ∧
      ∑ i, (1 : ℤ) * (α i : ℤ) = r} = {fun _ => r} := by
    intro r
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.sum_univ_one, one_mul, hmem,
      true_and, Nat.cast_inj]
    constructor
    · intro h
      funext i
      rw [Subsingleton.elim i 0, h]
    · rintro rfl
      rfl
  refine ⟨⟨fun _ => 1, hmem _, fun _ => Nat.one_pos⟩,
    fun r => hset r ▸ Set.finite_singleton _, 1, Nat.one_pos, ?_⟩
  rw [levelCount, hset, Set.ncard_singleton]
  exact Nat.one_pos

end EnumerativeCombinatorics
