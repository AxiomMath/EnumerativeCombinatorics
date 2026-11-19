/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Polyhedral.EhrhartQuasipolynomial
public import EnumerativeCombinatorics.Polyhedral.LatticeChart

/-!
# Relative volume and the leading coefficient of the Ehrhart polynomial

## Auxiliary results for the leading coefficient of the Ehrhart polynomial

Two analytic facts used in the proof of Proposition 4.6.13 of Stanley, *Enumerative
Combinatorics* Vol. 1 (p. 569): a nonzero rational polynomial `p` of natural degree `d` satisfies
`p(n) / n^d → lc(p)`, and the preimage of a compact convex set under an injective affine map
`ℝ^d → ℝ^ι` is bounded, measurable and has a null frontier, so that the lattice-point counts of
its dilates are Riemann sums for its volume.

### Main results

* `EnumerativeCombinatorics.tendsto_eval_natCast_div_pow_natDegree`: `p(n) / n^{deg p} → lc(p)`.
* `EnumerativeCombinatorics.isBounded_preimage_of_injective`: the preimage of a bounded set under
  an injective affine map of finite-dimensional real spaces is bounded.

## Relative volume and the leading coefficient of the Ehrhart polynomial

Section 4.6.2 of Stanley, *Enumerative Combinatorics* Vol. 1, pp. 569-570: the relative volume
`ν(P)` of an integral convex polytope `P` through a lattice chart `ψ = φ⁻¹ : ℝ^d → aff(P)` (charts
exist, and every chart gives the same volume, which is the usual volume when `dim P = #ι`), the
count `i(P, n)` read in the chart, Proposition 4.6.13 (the leading coefficient of `i(P, n)` is
`ν(P)`) and Corollary 4.6.14 (any `d` of the numbers `i(P, k)`, `ī(P, k)` determine `ν(P)`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Filter Topology Polynomial

/-- A nonzero rational polynomial `p` satisfies `p(n) / n^{deg p} → lc(p)` as `n → ∞` in `ℕ`,
the values read in `ℝ`. -/
theorem tendsto_eval_natCast_div_pow_natDegree {p : ℚ[X]} (hp : p ≠ 0) :
    Tendsto (fun n : ℕ => ((p.eval (n : ℚ) : ℚ) : ℝ) / (n : ℝ) ^ p.natDegree) atTop
      (𝓝 (p.leadingCoeff : ℝ)) := by
  have h := (p.map (algebraMap ℚ ℝ)).div_tendsto_atTop_leadingCoeff_div_of_degree_eq
    (X ^ p.natDegree) (by rw [degree_map, degree_X_pow, degree_eq_natDegree hp])
  rw [leadingCoeff_X_pow, div_one, leadingCoeff_map] at h
  refine (h.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, eval_pow, eval_X, eval_natCast_map]
  rfl

/-- The preimage of a bounded set under an injective affine map between finite-dimensional real
normed spaces is bounded. -/
theorem isBounded_preimage_of_injective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (ψ : E →ᵃ[ℝ] F) (hψ : Function.Injective ψ) {P : Set F} (hP : Bornology.IsBounded P) :
    Bornology.IsBounded (ψ ⁻¹' P) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective ψ.linear
    (LinearMap.ker_eq_bot.2 ((AffineMap.linear_injective_iff ψ).2 hψ))
  refine ((hP.isCompact_closure.image (f := fun y => g (y - ψ 0))
    ((LinearMap.continuous_of_finiteDimensional g).comp (by fun_prop))).isBounded).subset
    fun x hx => ⟨ψ x, subset_closure hx, ?_⟩
  have h₁ : ψ.linear x = ψ x - ψ 0 := by
    simpa using ψ.linearMap_vsub x 0
  simp only [← h₁]
  exact LinearMap.congr_fun hg x

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial Pointwise

variable {ι : Type*}

/-- The lattice points of the direction of the affine span of an integral polytope have a
`ℤ`-basis `w` whose image in `ℝ^ι` is an `ℝ`-basis of that direction. -/
theorem exists_intBasis_direction_affineSpan [Finite ι] {P : Set (ι → ℝ)}
    {s : Finset (ι → ℤ)} (hs : P = convexHull ℝ (intVec '' (s : Set (ι → ℤ))))
    {v₀ : ι → ℤ} (hv₀ : v₀ ∈ (s : Set (ι → ℤ))) :
    ∃ (r : ℕ) (w : Fin r → ι → ℤ), LinearIndependent ℝ (fun k => intVec (w k)) ∧
      Submodule.span ℝ (Set.range fun k => intVec (w k)) = (affineSpan ℝ P).direction ∧
      ∀ z, intVec z ∈ (affineSpan ℝ P).direction → ∃ c : Fin r → ℤ, z = ∑ k, c k • w k := by
  classical
  set V := (affineSpan ℝ P).direction with hV
  have hv₀P : intVec v₀ ∈ affineSpan ℝ P :=
    subset_affineSpan ℝ P (hs ▸ subset_convexHull ℝ _ ⟨v₀, hv₀, rfl⟩)
  -- the lattice `Λ = V ∩ ℤ^ι` and a `ℤ`-basis `w` of it
  let Λ : Submodule ℤ (ι → ℤ) :=
    { carrier := {z | intVec z ∈ V}
      add_mem' := fun ha hb => by
        simp only [Set.mem_ofPred_eq, intVec_add] at *
        exact V.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, intVec_zsmul] at *
        exact V.smul_mem _ hz }
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ι) Λ
  let w : Fin r → ι → ℤ := fun k => (b k : ι → ℤ)
  have hΛ : ∀ z ∈ Λ, ∃ c : Fin r → ℤ, z = ∑ k, c k • w k := fun z hz =>
    ⟨b.repr ⟨z, hz⟩, by
      have h := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
      rw [Submodule.coe_sum] at h
      simp only [Submodule.coe_smul] at h
      exact h.symm⟩
  refine ⟨r, w, linearIndependent_intVec w (b.linearIndependent.map' Λ.subtype Λ.ker_subtype),
    le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => (b k).2)) ?_, hΛ⟩
  rw [hV, direction_affineSpan, hs, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_image_of_mem intVec hv₀),
    Submodule.span_le]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hzΛ : z - v₀ ∈ Λ := by
    change intVec (z - v₀) ∈ V
    rw [intVec_sub]
    exact AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ P (hs ▸ subset_convexHull ℝ _ ⟨z, hz, rfl⟩)) hv₀P
  obtain ⟨c, hc⟩ := hΛ _ hzΛ
  change intVec z - intVec v₀ ∈ Submodule.span ℝ (Set.range fun k => intVec (w k))
  rw [← intVec_sub, hc, intVec_sum_smul]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- A nonempty integral convex polytope has a lattice chart of dimension `dim P`: the lattice
points of its affine span form a translate of a sublattice `L ≅ ℤ^d` of `ℤ^ι` (p. 569). -/
@[enumerative_combinatorics "lem_4_6_p569_chart_exists"]
theorem exists_isLatticeChart [Finite ι] {P : Set (ι → ℝ)} (hP : IsIntegralPolytope P)
    (hne : P.Nonempty) :
    ∃ ψ : (Fin (polytopeDim P) → ℝ) →ᵃ[ℝ] (ι → ℝ), IsLatticeChart P ψ := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨s, hs⟩ := hP
  obtain ⟨v₀, hv₀⟩ := Set.image_nonempty.1 (convexHull_nonempty_iff.1 (hs ▸ hne))
  have hv₀P : intVec v₀ ∈ affineSpan ℝ P :=
    subset_affineSpan ℝ P (hs ▸ subset_convexHull ℝ _ ⟨v₀, hv₀, rfl⟩)
  obtain ⟨r, w, hW, hspan, hΛ⟩ := exists_intBasis_direction_affineSpan hs hv₀
  set V := (affineSpan ℝ P).direction with hV
  set W : Fin r → ι → ℝ := fun k => intVec (w k)
  rw [show polytopeDim P = r by
    rw [polytopeDim, ← hV, ← hspan, finrank_span_eq_card hW, Fintype.card_fin]]
  -- the chart `ψ(x) = v₀ + ∑ⱼ xⱼ wⱼ`
  let L : (Fin r → ℝ) →ₗ[ℝ] (ι → ℝ) := Fintype.linearCombination ℝ W
  have hL : Function.Injective L := linearIndependent_iff_injective_fintypeLinearCombination.1 hW
  have hLV : ∀ x, L x ∈ V := fun x => by
    rw [← hspan, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨x, (Fintype.linearCombination_apply ℝ W x).symm⟩
  have hLint : ∀ c : Fin r → ℤ, L (intVec c) = intVec (∑ k, c k • w k) := fun c => by
    rw [intVec_sum_smul, Fintype.linearCombination_apply]
    rfl
  let ψ : (Fin r → ℝ) →ᵃ[ℝ] (ι → ℝ) := L.toAffineMap + AffineMap.const ℝ _ (intVec v₀)
  have hψ : ∀ x, ψ x = L x + intVec v₀ := fun x => rfl
  refine ⟨ψ, fun x y hxy => hL (by simpa [hψ] using hxy), ?_, fun x => ?_⟩
  · ext p
    simp only [Set.mem_range, hψ, SetLike.mem_coe]
    constructor
    · rintro ⟨x, rfl⟩
      exact AffineSubspace.vadd_mem_of_mem_direction (hLV x) hv₀P
    · intro hp
      have hpV : p - intVec v₀ ∈ Submodule.span ℝ (Set.range W) := by
        rw [hspan]
        exact AffineSubspace.vsub_mem_direction hp hv₀P
      obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hpV
      exact ⟨x, by rw [Fintype.linearCombination_apply, hx, sub_add_cancel]⟩
  · rw [hψ]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨c, hc⟩ := hΛ (z - v₀) (by
        rw [intVec_sub, ← hz, add_sub_cancel_right]
        exact hLV x)
      refine ⟨c, hL ?_⟩
      rw [hLint, ← hc, intVec_sub, ← hz, add_sub_cancel_right]
    · rintro ⟨y, rfl⟩
      exact ⟨∑ k, y k • w k + v₀, by rw [hLint, intVec_add]⟩

/-- The relative volume `ν(P)` does not depend on the choice of the lattice chart: every lattice
chart `ψ` of `P` gives `ν(P) = vol(ψ⁻¹(P))` (p. 569). -/
@[enumerative_combinatorics "lem_4_6_p569_relvol_indep"]
theorem relVolume_eq_volume_preimage [Finite ι] {P : Set (ι → ℝ)}
    (ψ : (Fin (polytopeDim P) → ℝ) →ᵃ[ℝ] (ι → ℝ)) (hψ : IsLatticeChart P ψ) :
    relVolume P = (MeasureTheory.volume (ψ ⁻¹' P)).toReal := by
  have h : ∃ ψ : (Fin (polytopeDim P) → ℝ) →ᵃ[ℝ] (ι → ℝ), IsLatticeChart P ψ := ⟨ψ, hψ⟩
  rw [relVolume, dif_pos h, h.choose_spec.volume_preimage_eq hψ]

/-- If `P ⊆ ℝ^ι` is nonempty of full dimension `dim P = #ι`, then its relative volume is its
usual volume (p. 569). -/
@[enumerative_combinatorics "lem_4_6_p569_relvol_full_dim"]
theorem relVolume_eq_volume_of_polytopeDim_eq_card [Fintype ι] {P : Set (ι → ℝ)}
    (hne : P.Nonempty)
    (hdim : polytopeDim P = Fintype.card ι) :
    relVolume P = (MeasureTheory.volume P).toReal := by
  let e : Fin (polytopeDim P) ≃ ι := (finCongr hdim).trans (Fintype.equivFin ι).symm
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
  have hΦ : ∀ x : Fin (polytopeDim P) → ℝ, Φ x = x ∘ e.symm := fun x => by
    funext i
    simp [Φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  let ψ : (Fin (polytopeDim P) → ℝ) →ᵃ[ℝ] (ι → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap.toAffineMap
  have hψ_apply : ∀ x, ψ x = Φ x := fun x => by
    rw [hΦ]
    rfl
  have htop : affineSpan ℝ P = ⊤ := by
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).2 hne)]
    apply Submodule.eq_top_of_finrank_eq
    rw [← polytopeDim, hdim, Module.finrank_fintype_fun_eq_card]
  have hψ : IsLatticeChart P ψ := by
    refine ⟨fun x y hxy => Φ.injective (by rwa [hψ_apply, hψ_apply] at hxy), ?_, fun x => ?_⟩
    · rw [htop, AffineSubspace.top_coe, Set.range_eq_univ]
      exact fun y => ⟨Φ.symm y, by rw [hψ_apply, MeasurableEquiv.apply_symm_apply]⟩
    · rw [hψ_apply, hΦ]
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨z ∘ e, funext fun i => ?_⟩
        simpa [intVec] using congrFun hz (e i)
      · rintro ⟨y, rfl⟩
        exact ⟨y ∘ e.symm, rfl⟩
  rw [relVolume_eq_volume_preimage ψ hψ, show ⇑ψ = ⇑Φ from funext hψ_apply,
    (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e).measure_preimage_equiv]

/-- For a lattice chart `ψ : ℝ^d → aff(P)` of `P` and `n ≥ 1`, the lattice points of `nP`
correspond to the points of `ψ⁻¹(P) ∩ (1/n)ℤ^d`, so `i(P, n) = #(ψ⁻¹(P) ∩ (1/n)ℤ^d)`
(proof of Proposition 4.6.13, p. 569). -/
@[enumerative_combinatorics "lem_4_6_p569_count_chart"]
theorem ehrhartCount_eq_natCard_chart_preimage [Finite ι] {P : Set (ι → ℝ)} {d : ℕ}
    (ψ : (Fin d → ℝ) →ᵃ[ℝ] (ι → ℝ)) (hψ : IsLatticeChart P ψ) {n : ℕ} (hn : 0 < n) :
    ehrhartCount P n = Nat.card ↥(ψ ⁻¹' P ∩
      (n : ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d))) : Set (Fin d → ℝ))) := by
  classical
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hPsub : P ⊆ Set.range ψ := hψ.2.1 ▸ subset_affineSpan ℝ P
  have hmem : ∀ x : Fin d → ℝ, x ∈ ψ ⁻¹' P ∩
      (n : ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d))) : Set (Fin d → ℝ)) ↔
      ψ x ∈ P ∧ ∃ y : Fin d → ℤ, (n : ℝ) • x = intVec y := by
    intro x
    rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hn'),
      inv_inv, SetLike.mem_coe, mem_span_int_basisFun_iff]
  have hlat : ∀ z : ι → ℤ, z ∈ latticePoints ((n : ℝ) • P) ↔ (n : ℝ)⁻¹ • intVec z ∈ P := fun z =>
    Set.mem_smul_set_iff_inv_smul_mem₀ hn' _ _
  have hψg : ∀ z : ι → ℤ, z ∈ latticePoints ((n : ℝ) • P) →
      ψ (Function.invFun ψ ((n : ℝ)⁻¹ • intVec z)) = (n : ℝ)⁻¹ • intVec z := fun z hz =>
    Function.invFun_eq (hPsub ((hlat z).1 hz))
  unfold ehrhartCount
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective
    (fun z => ⟨Function.invFun ψ ((n : ℝ)⁻¹ • intVec z.1), ?_⟩) ⟨?_, ?_⟩)
  · rw [hmem, hψg z.1 z.2]
    refine ⟨(hlat z.1).1 z.2, (hψ.exists_smul_eq_intVec_iff n _).1 ⟨z.1, ?_⟩⟩
    rw [hψg z.1 z.2, smul_inv_smul₀ hn']
  · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ h
    have h' := congrArg (fun x => (n : ℝ) • ψ x) (congrArg Subtype.val h)
    simp only [hψg z₁ hz₁, hψg z₂ hz₂, smul_inv_smul₀ hn'] at h'
    exact Subtype.ext (intVec_injective h')
  · rintro ⟨x, hx⟩
    obtain ⟨hxP, hxint⟩ := (hmem x).1 hx
    obtain ⟨z, hz⟩ := (hψ.exists_smul_eq_intVec_iff n x).2 hxint
    have hzP : z ∈ latticePoints ((n : ℝ) • P) := by
      rwa [hlat, ← hz, inv_smul_smul₀ hn']
    exact ⟨⟨z, hzP⟩, Subtype.ext (hψ.1 ((hψg z hzP).trans (by rw [← hz, inv_smul_smul₀ hn'])))⟩

/-- **Proposition 4.6.13.** The leading coefficient of the Ehrhart polynomial `i(P, n)` of a
nonempty integral convex polytope `P` is its relative volume `ν(P)` (p. 569). -/
@[enumerative_combinatorics "prop_4_6_13"]
theorem leadingCoeff_eq_relVolume [Finite ι] {P : Set (ι → ℝ)} (hP : IsIntegralPolytope P)
    (hne : P.Nonempty) (p : ℚ[X]) (hp : ∀ n : ℕ, p.eval (n : ℚ) = ehrhartCount P n) :
    (p.leadingCoeff : ℝ) = relVolume P := by
  -- `p` is the degree-`dim P` polynomial of Corollary 4.6.11.
  obtain ⟨p₀, hdeg, hp₀⟩ := hP.exists_natDegree_eq_ehrhartCount hne
  have hpp : p = p₀ := Polynomial.eq_of_infinite_eval_eq p p₀
    (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective
      fun n => by simp [hp, hp₀])
  subst hpp
  have hp0 : p ≠ 0 := by
    rintro rfl
    simpa [ehrhartCount_zero hne] using hp 0
  -- The chart `ψ` and the set `K = ψ⁻¹(P)`.
  obtain ⟨ψ, hψ⟩ := exists_isLatticeChart hP hne
  rw [relVolume_eq_volume_preimage ψ hψ]
  cases nonempty_fintype ι
  obtain ⟨s, hs⟩ := hP
  have hPc : IsCompact P := hs ▸ (s.finite_toSet.image _).isCompact_convexHull ℝ
  have hKb : Bornology.IsBounded (ψ ⁻¹' P) :=
    isBounded_preimage_of_injective ψ hψ.1 hPc.isBounded
  have hKm : MeasurableSet (ψ ⁻¹' P) :=
    (hPc.isClosed.preimage ψ.continuous_of_finiteDimensional).measurableSet
  have hKf : MeasureTheory.volume (frontier (ψ ⁻¹' P)) = 0 :=
    ((hs ▸ convex_convexHull ℝ _ : Convex ℝ P).affine_preimage ψ).addHaar_frontier _
  have h2 := tendsto_card_div_pow_atTop_volume (ψ ⁻¹' P) hKb hKm hKf
  rw [Fintype.card_fin, MeasureTheory.measureReal_def] at h2
  have h1 := tendsto_eval_natCast_div_pow_natDegree hp0
  rw [hdeg] at h1
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [← ehrhartCount_eq_natCard_chart_preimage ψ hψ hn, hp n]
  simp

/-- **Corollary 4.6.14.** Any `d` of the numbers `i(P, 1), ī(P, 1), i(P, 2), ī(P, 2), …`
determine the relative volume of an integral convex `d`-polytope `P`: if `P` and `Q` are nonempty
integral convex polytopes of the same dimension `d`, `S` is a set of `d` nonzero integers, and
`i(P, k) = i(Q, k)` for the positive `k ∈ S` and `ī(P, -k) = ī(Q, -k)` for the negative `k ∈ S`,
then `ν(P) = ν(Q)` (p. 570). -/
@[enumerative_combinatorics "cor_4_6_14"]
theorem relVolume_eq_of_ehrhartCount_eq [Finite ι] {κ : Type*} [Finite κ] {P : Set (ι → ℝ)}
    {Q : Set (κ → ℝ)} (hP : IsIntegralPolytope P) (hPne : P.Nonempty)
    (hQ : IsIntegralPolytope Q) (hQne : Q.Nonempty) (hdim : polytopeDim P = polytopeDim Q)
    (S : Finset ℤ) (hS0 : (0 : ℤ) ∉ S) (hScard : S.card = polytopeDim P)
    (hpos : ∀ k ∈ S, 0 < k → ehrhartCount P k.toNat = ehrhartCount Q k.toNat)
    (hneg : ∀ k ∈ S, k < 0 →
      interiorEhrhartCount P (-k).toNat = interiorEhrhartCount Q (-k).toNat) :
    relVolume P = relVolume Q := by
  classical
  obtain ⟨p, hpd, hp⟩ := hP.exists_natDegree_eq_ehrhartCount hPne
  obtain ⟨q, hqd, hq⟩ := hQ.exists_natDegree_eq_ehrhartCount hQne
  -- `p` and `q` agree at the `d + 1` points of `S ∪ {0}`, so they are equal.
  have hpq : p = q := by
    let T : Finset ℚ := insert 0 (S.map ⟨Int.cast, Int.cast_injective⟩)
    have hT : T.card = polytopeDim P + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_map, hScard]
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Int.cast_eq_zero, not_exists,
        not_and]
      exact fun k hk hk0 => hS0 (hk0 ▸ hk)
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq T ?_ ?_
    · rw [hT]
      refine (Polynomial.degree_sub_le p q).trans_lt ?_
      refine max_lt ((Polynomial.degree_le_natDegree).trans_lt ?_)
        ((Polynomial.degree_le_natDegree).trans_lt ?_)
      · rw [hpd]
        exact_mod_cast Nat.lt_succ_self _
      · rw [hqd, ← hdim]
        exact_mod_cast Nat.lt_succ_self _
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [← Nat.cast_zero, hp, hq, ehrhartCount_zero hPne, ehrhartCount_zero hQne]
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hx
        simp only [Function.Embedding.coeFn_mk]
        rcases lt_or_gt_of_ne (fun h : k = 0 => hS0 (h ▸ hk)) with hneg' | hpos'
        · have hkn : ((k : ℤ) : ℚ) = -(((-k).toNat : ℕ) : ℚ) := by
            rw [show (((-k).toNat : ℕ) : ℚ) = ((-k : ℤ) : ℚ) by
              exact_mod_cast Int.toNat_of_nonneg (by omega)]
            push_cast
            ring
          have hn : 0 < (-k).toNat := by omega
          have h1 := hP.interiorEhrhartCount_eq_neg_one_pow_mul_eval_neg hPne hp _ hn
          have h2 := hQ.interiorEhrhartCount_eq_neg_one_pow_mul_eval_neg hQne hq _ hn
          rw [hneg k hk hneg', h2, hdim] at h1
          rw [hkn]
          exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h1).symm
        · rw [show ((k : ℤ) : ℚ) = ((k.toNat : ℕ) : ℚ) by
            exact_mod_cast (Int.toNat_of_nonneg hpos'.le).symm, hp, hq, hpos k hk hpos']
  rw [← leadingCoeff_eq_relVolume hP hPne p hp, ← leadingCoeff_eq_relVolume hQ hQne q hq, hpq]

end EnumerativeCombinatorics
