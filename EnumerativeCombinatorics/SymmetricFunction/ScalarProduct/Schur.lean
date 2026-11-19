/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Bialternant.StripTableau
public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Elementary
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial
public import EnumerativeCombinatorics.SymmetricFunction.Basis.FundamentalTheorem
public import EnumerativeCombinatorics.SymmetricFunction.Omega.Involution
public import EnumerativeCombinatorics.SymmetricFunction.Omega
public import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity
public import EnumerativeCombinatorics.YoungTableau.DualRSK
public import EnumerativeCombinatorics.SymmetricFunction.DualCauchyIdentity
public import EnumerativeCombinatorics.SymmetricFunction.OmegaSchur

/-!
# Skew Schur functions and the scalar product: auxiliary lemmas

Lemmas for the results of Section 7.15 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge,
1999), pp. 337-338, on the pairing of skew Schur functions with `Λ`, which are in
`EnumerativeCombinatorics.SymmetricFunction.Schur.SkewAdjoint`: linearity of the scalar
product, orthonormality of the Schur functions indexed by Young diagrams, change of coefficient
ring, and the first equality of (7.61), `⟨h_μ s_ν, s_κ⟩ = K_{κ/ν, μ}`.

## Main results

* `EnumerativeCombinatorics.hallInner_hsymmPartFun_mul_schurFun`: the first equality of
  (7.61), given Corollary 7.15.3.
* `EnumerativeCombinatorics.omegaInvolution_map`: `ω` commutes with a change of
  coefficient ring on `Λ`.

## Implementation notes

The scalar product `hallInner` is a sum of degree parts; it is linear in one argument as soon
as the other has bounded degree (`hallInner_eq_sum_of_degreeLE_left`,
`hallInner_eq_sum_of_degreeLE_right`).

`⟨h_μ s_ν, s_κ⟩ = K_{κ/ν, μ}` is proved by applying `ω` to Corollary 7.15.3 for `ν'`, which this
file does not import (its proof uses the bialternant formula): it is the hypothesis `h7153`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries

/-! ### Preliminaries -/

section Lambda

variable {R : Type*} [CommRing R]

/-- An element of `Λ` has bounded degree. -/
theorem exists_degreeLE_of_mem {f : MvPowerSeries ℕ R} (hf : f ∈ symmetricFunctions R) :
    ∃ N, DegreeLE R N f :=
  hf.2

/-- A homogeneous symmetric function of degree `n` lies in `Λ`. -/
theorem mem_symmetricFunctions_of_mem_deg {n : ℕ} {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctionsDeg R n) : f ∈ symmetricFunctions R :=
  (Submodule.mem_inf.1 hf).1

/-- The skew Schur function `s_{λ/ν}` lies in `Λ`. -/
theorem skewSchurFun_mem (lam nu : YoungDiagram) :
    skewSchurFun R lam nu ∈ symmetricFunctions R := by
  by_cases h : nu ≤ lam
  · exact mem_symmetricFunctions_of_mem_deg (skewSchurFun_mem_symmetricFunctionsDeg R h)
  · rw [skewSchurFun_of_not_le R h]
    exact zero_mem _

/-- The Schur function `s_λ` lies in `Λ`. -/
theorem schurFun_mem (lam : YoungDiagram) : schurFun R lam ∈ symmetricFunctions R := by
  rw [← skewSchurFun_bot]
  exact skewSchurFun_mem lam ⊥

end Lambda

/-- `K_{λ/ν, μ} = 0` unless `ν ⊆ λ` and `|λ/ν| = |μ|`. -/
theorem skewKostka_partitionExp_eq_zero {lam nu : YoungDiagram} {m : ℕ} (μ : m.Partition)
    (h : nu ≤ lam → (lam.cells \ nu.cells).card ≠ m) : skewKostka lam nu (partitionExp μ) = 0 := by
  by_cases hle : nu ≤ lam
  · have := coeff_eq_zero_of_mem_symmetricFunctionsDeg
      (skewSchurFun_mem_symmetricFunctionsDeg ℚ hle) (d := partitionExp μ)
      (by rw [degree_partitionExp]; exact (h hle).symm)
    change ((skewKostka lam nu (partitionExp μ) : ℕ) : ℚ) = 0 at this
    exact_mod_cast this
  · have : IsEmpty {T : SkewSemistandardYoungTableau lam nu //
        ∀ k, T.content k = partitionExp μ k} := ⟨fun T => hle T.1.inner_le⟩
    rw [skewKostka, Nat.card_of_isEmpty]

/-! ### Linearity of the scalar product -/

section HallInner

variable {R : Type*} [CommRing R]

/-- The degree-`n` part of `⟨f, g⟩` vanishes when `f` has degree at most `N < n`. -/
theorem hallInnerDeg_eq_zero_of_degreeLE_left {N n : ℕ} {f : MvPowerSeries ℕ R}
    (hf : DegreeLE R N f) (hn : N < n) (g : MvPowerSeries ℕ R) : hallInnerDeg R n f g = 0 := by
  have h (a : n.Partition) : coeff (partitionExp a) f = 0 :=
    hf _ (by rw [degree_partitionExp]; exact hn)
  simp [hallInnerDeg, h]

/-- The degree-`n` part of `⟨f, g⟩` vanishes when `g` has degree at most `N < n`. -/
theorem hallInnerDeg_eq_zero_of_degreeLE_right {N n : ℕ} {g : MvPowerSeries ℕ R}
    (hg : DegreeLE R N g) (hn : N < n) (f : MvPowerSeries ℕ R) : hallInnerDeg R n f g = 0 := by
  have h (a : n.Partition) : coeff (partitionExp a) g = 0 :=
    hg _ (by rw [degree_partitionExp]; exact hn)
  simp [hallInnerDeg, h]

/-- If `f` has degree at most `N`, then `⟨f, g⟩` is the sum of its degree parts up to `N`. -/
theorem hallInner_eq_sum_of_degreeLE_left {N : ℕ} {f : MvPowerSeries ℕ R} (hf : DegreeLE R N f)
    (g : MvPowerSeries ℕ R) :
    hallInner R f g = ∑ n ∈ Finset.range (N + 1), hallInnerDeg R n f g := by
  rw [hallInner, finsum_eq_sum_of_support_subset]
  intro n hn
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hn (hallInnerDeg_eq_zero_of_degreeLE_left hf (by omega) g)

/-- If `g` has degree at most `N`, then `⟨f, g⟩` is the sum of its degree parts up to `N`. -/
theorem hallInner_eq_sum_of_degreeLE_right {N : ℕ} {g : MvPowerSeries ℕ R} (hg : DegreeLE R N g)
    (f : MvPowerSeries ℕ R) :
    hallInner R f g = ∑ n ∈ Finset.range (N + 1), hallInnerDeg R n f g := by
  rw [hallInner, finsum_eq_sum_of_support_subset]
  intro n hn
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hn (hallInnerDeg_eq_zero_of_degreeLE_right hg (by omega) f)

/-- The scalar product is linear in its first argument when the second has bounded degree. -/
theorem hallInner_sum_smul_left_of_degreeLE {ι : Type*} (s : Finset ι) {N : ℕ}
    {g : MvPowerSeries ℕ R} (hg : DegreeLE R N g) (c : ι → R) (f : ι → MvPowerSeries ℕ R) :
    hallInner R (∑ i ∈ s, c i • f i) g = ∑ i ∈ s, c i * hallInner R (f i) g := by
  simp only [hallInner_eq_sum_of_degreeLE_right hg, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The scalar product is linear in its second argument when the first has bounded degree. -/
theorem hallInner_sum_smul_right_of_degreeLE {ι : Type*} (s : Finset ι) {N : ℕ}
    {f : MvPowerSeries ℕ R} (hf : DegreeLE R N f) (c : ι → R) (g : ι → MvPowerSeries ℕ R) :
    hallInner R f (∑ i ∈ s, c i • g i) = ∑ i ∈ s, c i * hallInner R f (g i) := by
  simp only [hallInner_eq_sum_of_degreeLE_left hf, map_sum, map_smul, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

/-- `⟨f, g - g'⟩ = ⟨f, g⟩ - ⟨f, g'⟩` when `f` has bounded degree. -/
theorem hallInner_sub_right {N : ℕ} {f : MvPowerSeries ℕ R} (hf : DegreeLE R N f)
    (g g' : MvPowerSeries ℕ R) : hallInner R f (g - g') = hallInner R f g - hallInner R f g' := by
  simp only [hallInner_eq_sum_of_degreeLE_left hf, map_sub, Finset.sum_sub_distrib]

/-- `⟨f, 0⟩ = 0`. -/
theorem hallInner_zero_right (f : MvPowerSeries ℕ R) : hallInner R f 0 = 0 := by
  simp [hallInner]

end HallInner

/-! ### Young diagrams as partitions; orthonormality of the Schur functions -/

/-- Two partitions are equal in `Par` if and only if their Young diagrams are equal. -/
theorem sigma_mk_eq_iff_youngDiagramOf_eq {n m : ℕ} (a : n.Partition) (b : m.Partition) :
    (⟨n, a⟩ : Par) = ⟨m, b⟩ ↔ youngDiagramOf a = youngDiagramOf b := by
  constructor
  · rintro ⟨⟩
    rfl
  · intro h
    obtain rfl : n = m := by rw [← card_cells_youngDiagramOf a, h, card_cells_youngDiagramOf]
    rw [youngDiagramOf_injective n h]

open scoped Classical in
/-- Corollary 7.12.2 for Young diagrams: `⟨s_D, s_E⟩ = δ_{DE}`. -/
theorem hallInner_schurFun_schurFun (R : Type*) [CommRing R] (D E : YoungDiagram) :
    hallInner R (schurFun R D) (schurFun R E) = if D = E then 1 else 0 := by
  obtain ⟨a, ha⟩ := exists_youngDiagramOf_eq D rfl
  obtain ⟨b, hb⟩ := exists_youngDiagramOf_eq E rfl
  rw [← ha, ← hb, hallInner_schurFun R ⟨_, a⟩ ⟨_, b⟩]
  by_cases h : youngDiagramOf a = youngDiagramOf b
  · rw [if_pos ((sigma_mk_eq_iff_youngDiagramOf_eq a b).2 h), if_pos h]
  · rw [if_neg (mt (sigma_mk_eq_iff_youngDiagramOf_eq a b).1 h), if_neg h]

/-! ### Change of coefficient ring -/

section BaseChange

variable {S R : Type*} [CommRing S] [CommRing R] (φ : S →+* R)

/-- A ring homomorphism `S →+* R` maps `s_{λ/ν}` over `S` to `s_{λ/ν}` over `R`. -/
theorem map_skewSchurFun (lam nu : YoungDiagram) :
    map φ (skewSchurFun S lam nu) = skewSchurFun R lam nu := by
  ext d
  rw [coeff_map]
  exact map_natCast φ _

/-- A ring homomorphism `S →+* R` maps `e_n` over `S` to `e_n` over `R`. -/
theorem map_esymmFun (n : ℕ) : map φ (esymmFun S n) = esymmFun R n := by
  ext d
  rw [coeff_map]
  change φ (esymmFun S n d) = esymmFun R n d
  simp only [esymmFun]
  split_ifs <;> simp

/-- A ring homomorphism `S →+* R` maps `h_n` over `S` to `h_n` over `R`. -/
theorem map_hsymmFun (n : ℕ) : map φ (hsymmFun S n) = hsymmFun R n := by
  ext d
  rw [coeff_map]
  change φ (ite _ _ _) = ite _ _ _
  split_ifs <;> simp

/-- A ring homomorphism `S →+* R` maps `e_μ` over `S` to `e_μ` over `R`. -/
theorem map_esymmPartFun {n : ℕ} (μ : n.Partition) :
    map φ (esymmPartFun S μ) = esymmPartFun R μ := by
  simp [esymmPartFun, map_multiset_prod, Multiset.map_map, map_esymmFun]

/-- A ring homomorphism `S →+* R` maps `h_μ` over `S` to `h_μ` over `R`. -/
theorem map_hsymmPartFun {n : ℕ} (μ : n.Partition) :
    map φ (hsymmPartFun S μ) = hsymmPartFun R μ := by
  simp [hsymmPartFun, map_multiset_prod, Multiset.map_map, map_hsymmFun]

/-- Applying `φ` to the coefficients of `c • f` gives `φ c • map φ f`. -/
theorem map_smul_eq (c : S) (f : MvPowerSeries ℕ S) : map φ (c • f) = φ c • map φ f := by
  ext d
  simp [coeff_map]

/-- `ω` commutes with a change of coefficient ring on `Λ`. -/
theorem omegaInvolution_map {f : MvPowerSeries ℕ S} (hf : f ∈ symmetricFunctions S) :
    omegaInvolution R (map φ f) = map φ (omegaInvolution S f) := by
  obtain ⟨b, hb⟩ := exists_basis_symmetricFunctions_esymmPartFun S
  have key (g : symmetricFunctions S) :
      omegaInvolution R (map φ g) = map φ (omegaInvolution S g) := by
    induction b.mem_span g using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨μ, rfl⟩ := hx
      rw [hb, map_esymmPartFun, omegaInvolution_esymmPartFun, omegaInvolution_esymmPartFun,
        map_hsymmPartFun]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx =>
      rw [SetLike.val_smul, map_smul_eq, map_smul, hx, map_smul, map_smul_eq]
  exact key ⟨f, hf⟩

/-- The map `ℤ⟦x⟧ → ℚ⟦x⟧` induced by `ℤ → ℚ` is injective. -/
theorem map_intCast_injective :
    Function.Injective (map (Int.castRingHom ℚ) : MvPowerSeries ℕ ℤ → MvPowerSeries ℕ ℚ) :=
  fun f g h => by
    ext d
    have := congrArg (coeff d) h
    simpa [coeff_map] using this

end BaseChange

/-! ### Theorem 7.15.4 -/

section Adjoint

variable (h7153 : ∀ (nu : YoungDiagram) {m : ℕ} (μ : m.Partition),
  schurFun ℚ nu * esymmPartFun ℚ μ =
    ∑ lam : (nu.cells.card + m).Partition,
      (skewKostka (youngDiagramOf lam).transpose nu.transpose (partitionExp μ) : ℚ) •
        schurFun ℚ (youngDiagramOf lam))

include h7153

/-- `h_μ s_ν = ∑_{λ ⊢ |ν'| + m} K_{λ'/ν, μ} s_{λ'}`. -/
theorem hsymmPartFun_mul_schurFun_eq_sum (nu : YoungDiagram) {m : ℕ} (μ : m.Partition) :
    hsymmPartFun ℚ μ * schurFun ℚ nu =
      ∑ lam : (nu.transpose.cells.card + m).Partition,
        (skewKostka (youngDiagramOf lam).transpose nu (partitionExp μ) : ℚ) •
          schurFun ℚ (youngDiagramOf lam).transpose := by
  have h := congrArg (omegaInvolution ℚ) (h7153 nu.transpose μ)
  rw [(omega_spec ℚ).2.1 _ (schurFun_mem _) _ (mem_symmetricFunctions_of_mem_deg
      (esymmPartFun_mem_symmetricFunctionsDeg ℚ μ)), omegaInvolution_schurFun,
    omegaInvolution_esymmPartFun, YoungDiagram.transpose_transpose, map_sum] at h
  simp_rw [map_smul, omegaInvolution_schurFun] at h
  rw [mul_comm, h]

/-- The first equality of (7.61): `⟨h_μ s_ν, s_κ⟩ = K_{κ/ν, μ}`. -/
theorem hallInner_hsymmPartFun_mul_schurFun (kappa nu : YoungDiagram) {m : ℕ} (μ : m.Partition) :
    hallInner ℚ (hsymmPartFun ℚ μ * schurFun ℚ nu) (schurFun ℚ kappa) =
      skewKostka kappa nu (partitionExp μ) := by
  classical
  obtain ⟨N, hN⟩ := exists_degreeLE_of_mem (schurFun_mem (R := ℚ) kappa)
  rw [hsymmPartFun_mul_schurFun_eq_sum h7153, hallInner_sum_smul_left_of_degreeLE _ hN]
  simp_rw [hallInner_schurFun_schurFun]
  by_cases hk : kappa.transpose.cells.card = nu.transpose.cells.card + m
  · obtain ⟨a, ha⟩ := exists_youngDiagramOf_eq _ hk
    rw [Finset.sum_eq_single a, ha, YoungDiagram.transpose_transpose, if_pos rfl, mul_one]
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro h
      apply hb
      apply youngDiagramOf_injective
      rw [ha, ← h, YoungDiagram.transpose_transpose]
    · intro h
      exact absurd (Finset.mem_univ a) h
  · rw [skewKostka_partitionExp_eq_zero μ, Nat.cast_zero]
    · refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg, mul_zero]
      intro h
      apply hk
      rw [← h, YoungDiagram.transpose_transpose, card_cells_youngDiagramOf]
    · intro hle h
      apply hk
      rw [card_cells_transpose, card_cells_transpose, ← h,
        Finset.card_sdiff_of_subset hle]
      have : nu.cells.card ≤ kappa.cells.card := Finset.card_le_card hle
      omega

end Adjoint

end EnumerativeCombinatorics
