/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Polyhedral.PointedCone
public import EnumerativeCombinatorics.Polyhedral.SolutionMonoid
public import EnumerativeCombinatorics.Polyhedral.TriangulationPoset

/-!
# The decomposition of `E` by a triangulation (Section 4.5, pp. 551-552)

For a triangulation `Γ` of the solution cone of `Φα = 0`, the lattice points `E_σ` of its faces
cover `E`, the sets `Ē_σ` partition `E` (and, for `E` positive, the `Ē_σ` with `σ ∈ Γ°` partition
`Ē`), and Lemma 4.5.4 writes `E(x)` and `Ē(x)` in terms of them.

The book takes `Γ` with the extreme rays of `C` as its `1`-faces (Lemma 4.5.1); the
decompositions hold for every triangulation, and are stated so.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open IncidenceAlgebra Pointwise

section Solutions

variable {ι κ : Type*} [Fintype ι] {Φ : Matrix κ ι ℤ}
  {Γ : Finset (PointedCone ℚ (ι → ℚ))}

section LatticeDecomp

/-- A vector lies in `solCone Φ` if and only if it is nonnegative and lies in the kernel of `Φ`. -/
theorem mem_solCone_iff {v : ι → ℚ} :
    v ∈ solCone Φ ↔ (∀ i, 0 ≤ v i) ∧ (Φ.map (Int.cast : ℤ → ℚ)).mulVec v = 0 :=
  Iff.rfl

omit [Fintype ι] in
/-- `castQ` is additive. -/
@[simp] theorem castQ_add (a b : ι → ℕ) : castQ (a + b) = castQ a + castQ b := by
  ext i
  simp [castQ]

omit [Fintype ι] in
/-- `castQ` sends `0` to `0`. -/
@[simp] theorem castQ_zero : castQ (0 : ι → ℕ) = 0 := by
  ext i
  simp [castQ]

omit [Fintype ι] in
/-- The points of a cone `σ ⊆ ℚ^ι` on which a coordinate, nonnegative on `σ`, vanishes form a
face of `σ`. -/
theorem exists_isFaceOf_coord [Finite ι] (σ : PointedCone ℚ (ι → ℚ)) (i : ι)
    (hσ : ∀ x ∈ σ, 0 ≤ x i) :
    ∃ F : PointedCone ℚ (ι → ℚ), F.IsFaceOf σ ∧
      (F : Set (ι → ℚ)) = {x | x ∈ σ ∧ x i = 0} := by
  have := Fintype.ofFinite ι
  let F : PointedCone ℚ (ι → ℚ) :=
    { carrier := {x | x ∈ σ ∧ x i = 0}
      add_mem' := fun ha hb => ⟨σ.add_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
      zero_mem' := ⟨σ.zero_mem, rfl⟩
      smul_mem' := fun c x hx => ⟨Submodule.smul_mem σ c hx.1, by simp [hx.2]⟩ }
  refine ⟨F, isFaceOf_of_coe_eq_setOf (J := {LinearMap.proj i}) ?_ ?_, rfl⟩
  · simpa using hσ
  · ext x
    simp [F]

/-- A face of `C` containing a point with no vanishing coordinate is `C` itself. -/
theorem eq_solCone_of_isFaceOf {F : PointedCone ℚ (ι → ℚ)} (hF : F.IsFaceOf (solCone Φ))
    {v : ι → ℚ} (hvF : v ∈ F) (hv : ∀ i, v i ≠ 0) : F = solCone Φ := by
  refine le_antisymm hF.le fun c hc => ?_
  have hvC := mem_solCone_iff.1 (hF.le hvF)
  have hcC := mem_solCone_iff.1 hc
  have hpos : ∀ j, 0 < v j := fun j => lt_of_le_of_ne (hvC.1 j) (hv j).symm
  obtain ⟨ε, hεc, hε⟩ : ∃ ε : ℚ, (∀ j, ε * c j ≤ v j) ∧ 0 < ε := by
    have h : ∀ j, Filter.Eventually (fun ε : ℚ => ε * c j ≤ v j)
        (nhdsWithin 0 (Set.Ioi 0)) := fun j =>
      (((continuous_id.mul continuous_const).tendsto' (0 : ℚ) 0 (by simp)).eventually
        (eventually_le_nhds (hpos j))).filter_mono nhdsWithin_le_nhds
    exact ((Filter.eventually_all.2 h).and self_mem_nhdsWithin).exists
  have hy : v - ε • c ∈ solCone Φ := by
    refine mem_solCone_iff.2 ⟨fun j => ?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hεc j]
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hvC.2, hcC.2, smul_zero, sub_zero]
  refine hF.mem_of_smul_add_mem (a := ε) hc hy hε ?_
  convert hvF using 1
  ext j
  simp

/-- For `E` positive, a point of `C` lies in `∂C` iff one of its coordinates vanishes. -/
theorem mem_coneBoundary_iff (hE : IsPositiveMonoid Φ) {v : ι → ℚ} (hv : v ∈ solCone Φ) :
    v ∈ coneBoundary (solCone Φ) ↔ ∃ i, v i = 0 := by
  rw [coneBoundary_eq_biUnion_isFaceOf_ne (dualFG_solCone Φ)]
  simp only [Set.mem_iUnion, SetLike.mem_coe]
  constructor
  · rintro ⟨F, hF, hne, hvF⟩
    by_contra h
    exact hne (eq_solCone_of_isFaceOf hF hvF fun i hi => h ⟨i, hi⟩)
  · rintro ⟨i, hvi⟩
    obtain ⟨α, hαE, hαpos⟩ := hE
    obtain ⟨F, hF, hFc⟩ := exists_isFaceOf_coord (solCone Φ) i
      fun x hx => (mem_solCone_iff.1 hx).1 i
    refine ⟨F, hF, fun hFC => ?_, ?_⟩
    · have hα : castQ α ∈ (F : Set (ι → ℚ)) := by
        rw [hFC]
        exact mem_solMonoid_iff_castQ_mem_solCone.1 hαE
      rw [hFc] at hα
      exact (hαpos i).ne' (by simpa [castQ] using hα.2)
    · rw [← SetLike.mem_coe, hFc]
      exact ⟨hv, hvi⟩

omit [Fintype ι] in
open Classical in
/-- `∑_{σ ∈ Γ, τ ≤ σ} μ(σ, 1̂) = -1` in `Γ̂`, from `∑_{τ ≤ s ≤ 1̂} μ(s, 1̂) = 0`. -/
theorem sum_mu_top_of_le (τ : {σ // σ ∈ Γ}) :
    ∑ σ : {σ // σ ∈ Γ}, (if τ.1 ≤ σ.1 then mu ℤ (TriangHat.of σ) ⊤ else 0) = -1 := by
  classical
  have h := IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ) (TriangHat.of τ) (⊤ : TriangHat Γ)
  rw [if_neg (show TriangHat.of τ ≠ (⊤ : TriangHat Γ) from WithTop.coe_ne_top)] at h
  have hIcc : Finset.Icc (TriangHat.of τ) (⊤ : TriangHat Γ) =
      Finset.univ.filter (TriangHat.of τ ≤ ·) := by
    ext s
    simp
  have hsplit : ∑ s : TriangHat Γ, (if TriangHat.of τ ≤ s then mu ℤ s ⊤ else 0) =
      (if TriangHat.of τ ≤ (⊤ : TriangHat Γ) then mu ℤ (⊤ : TriangHat Γ) ⊤ else 0) +
        ∑ σ : {σ // σ ∈ Γ},
          (if TriangHat.of τ ≤ TriangHat.of σ then mu ℤ (TriangHat.of σ) ⊤ else 0) :=
    Fintype.sum_option _
  rw [hIcc, Finset.sum_filter, hsplit, if_pos le_top, mu_self] at h
  simp only [show ∀ σ : {σ // σ ∈ Γ}, TriangHat.of τ ≤ TriangHat.of σ ↔ τ.1 ≤ σ.1 from
    fun σ => WithTop.coe_le_coe] at h
  linarith

end LatticeDecomp

/-- The solution cone `C` of `Φα = 0` has a triangulation (by Lemma 4.5.1, one whose `1`-faces
are the extreme rays of `C`). -/
@[enumerative_combinatorics "lem_4_5_p551_exists_triangulation"]
theorem exists_isTriangulation_solCone (Φ : Matrix κ ι ℤ) :
    ∃ Γ : Finset (PointedCone ℚ (ι → ℚ)), IsTriangulation (solCone Φ) Γ ∧
      ∀ R : PointedCone ℚ (ι → ℚ), (R ∈ Γ ∧ coneDim R = 1) ↔ IsExtremeRay (solCone Φ) R :=
  exists_isTriangulation (dualFG_solCone Φ) (salient_solCone Φ)

/-- For a triangulation `Γ` of `C` and `σ ∈ Γ`, `E_σ = σ ∩ ℕ^m` is a submonoid of `E`
(p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_lattice_submonoid"]
theorem exists_addSubmonoid_latticePts (hΓ : IsTriangulation (solCone Φ) Γ) {σ}
    (hσ : σ ∈ Γ) :
    ∃ M : AddSubmonoid (ι → ℕ), (M : Set (ι → ℕ)) = latticePts σ ∧ M ≤ solMonoid Φ := by
  refine ⟨{ carrier := latticePts σ
            add_mem' := fun {a b} ha hb => ?_
            zero_mem' := ?_ }, rfl, fun α hα => ?_⟩
  · change castQ (a + b) ∈ σ
    rw [castQ_add]
    exact σ.add_mem ha hb
  · change castQ 0 ∈ σ
    rw [castQ_zero]
    exact σ.zero_mem
  · exact mem_solMonoid_iff_castQ_mem_solCone.2 (le_of_mem_triang hΓ hσ hα)

/-- For a triangulation `Γ` of `C`, `E = ⋃_{σ ∈ Γ} E_σ` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_cover"]
theorem solMonoid_eq_biUnion_latticePts (hΓ : IsTriangulation (solCone Φ) Γ) :
    (solMonoid Φ : Set (ι → ℕ)) = ⋃ σ ∈ Γ, latticePts σ := by
  ext α
  rw [SetLike.mem_coe, mem_solMonoid_iff_castQ_mem_solCone, ← SetLike.mem_coe, ← hΓ.cover]
  simp only [Set.mem_iUnion]
  rfl

/-- For a triangulation `Γ` of `C`, `E` is the disjoint union of the sets `Ē_σ`, `σ ∈ Γ`
(p. 552; the book prints `Ē` for `E`). -/
@[enumerative_combinatorics "lem_4_5_p552_partition"]
theorem solMonoid_eq_biUnion_latticePtsOpen (hΓ : IsTriangulation (solCone Φ) Γ) :
    (solMonoid Φ : Set (ι → ℕ)) = (⋃ σ ∈ Γ, latticePtsOpen Γ σ) ∧
      (Γ : Set (PointedCone ℚ (ι → ℚ))).PairwiseDisjoint (latticePtsOpen Γ) := by
  refine ⟨Set.Subset.antisymm (fun α hα => ?_) ?_, fun σ hσ σ' hσ' hne => ?_⟩
  · obtain ⟨σ, ⟨hσ, hασ, hmin⟩, -⟩ :=
      existsUnique_carrier hΓ (mem_solMonoid_iff_castQ_mem_solCone.1 hα)
    exact Set.mem_iUnion₂.2 ⟨σ, hσ, hασ, hmin⟩
  · simp only [Set.iUnion_subset_iff]
    exact fun σ hσ α hα =>
      mem_solMonoid_iff_castQ_mem_solCone.2 (le_of_mem_triang hΓ hσ hα.1)
  · refine Set.disjoint_left.2 fun α h h' => hne ?_
    obtain ⟨π, -, huniq⟩ := existsUnique_carrier hΓ (le_of_mem_triang hΓ hσ h.1)
    exact (huniq σ ⟨hσ, h.1, h.2⟩).trans (huniq σ' ⟨hσ', h'.1, h'.2⟩).symm

/-- For `E` positive and a triangulation `Γ` of `C`, `Ē` is the disjoint union of the sets
`Ē_σ`, `σ ∈ Γ°` (p. 552). -/
@[enumerative_combinatorics "lem_4_5_p552_partition_pos"]
theorem posSolSet_eq_biUnion_latticePtsOpen (hE : IsPositiveMonoid Φ)
    (hΓ : IsTriangulation (solCone Φ) Γ) :
    posSolSet Φ = (⋃ σ ∈ triangInterior (solCone Φ) Γ, latticePtsOpen Γ σ) ∧
      ((triangInterior (solCone Φ) Γ : Finset _) : Set (PointedCone ℚ (ι → ℚ))).PairwiseDisjoint
        (latticePtsOpen Γ) := by
  have hsub : (triangInterior (solCone Φ) Γ : Set (PointedCone ℚ (ι → ℚ))) ⊆ Γ :=
    Finset.coe_subset.2 Finset.sdiff_subset
  refine ⟨Set.Subset.antisymm (fun α hα => ?_) ?_,
    (solMonoid_eq_biUnion_latticePtsOpen hΓ).2.subset hsub⟩
  · obtain ⟨hαE, hαpos⟩ := hα
    have hαC := mem_solMonoid_iff_castQ_mem_solCone.1 hαE
    obtain ⟨σ, ⟨hσ, hασ, hmin⟩, -⟩ := existsUnique_carrier hΓ hαC
    refine Set.mem_iUnion₂.2 ⟨σ, ?_, hασ, hmin⟩
    simp only [triangInterior, triangBoundary, Finset.mem_sdiff, Finset.mem_filter, hσ, true_and]
    intro hσC
    obtain ⟨i, hi⟩ := (mem_coneBoundary_iff hE hαC).1 (hσC hασ)
    exact (hαpos i).ne' (by simpa [castQ] using hi)
  · simp only [Set.iUnion_subset_iff]
    intro σ hσ α hα
    have hσΓ : σ ∈ Γ := hsub hσ
    have hσC := le_of_mem_triang hΓ hσΓ
    refine ⟨mem_solMonoid_iff_castQ_mem_solCone.2 (hσC hα.1),
      fun i => Nat.pos_of_ne_zero fun hi => ?_⟩
    obtain ⟨F, hF, hFc⟩ := exists_isFaceOf_coord σ i
      fun x hx => (mem_solCone_iff.1 (hσC hx)).1 i
    have hFσ : F = σ := by
      by_contra hne
      refine hα.2 F (hΓ.face_mem σ hσΓ F hF) (lt_of_le_of_ne hF.le hne) ?_
      change castQ α ∈ F
      rw [← SetLike.mem_coe, hFc]
      exact ⟨hα.1, by simp [castQ, hi]⟩
    simp only [triangInterior, triangBoundary, Finset.mem_sdiff, Finset.mem_filter] at hσ
    refine hσ.2 ⟨hσΓ, fun x hx => ?_⟩
    have hxF : x ∈ (F : Set (ι → ℚ)) := hFσ ▸ hx
    rw [hFc] at hxF
    exact (mem_coneBoundary_iff hE (hσC hxF.1)).2 ⟨i, hxF.2⟩

/-- For a triangulation `Γ` of `C` and `σ ∈ Γ`, `E_σ = ⋃_{τ ∈ Γ, τ ⊆ σ} Ē_τ` (p. 552, the fact
behind `H_σ(x) = E_σ(x)` in the proof of Lemma 4.5.4). -/
@[enumerative_combinatorics "lem_4_5_p552_face_partition"]
theorem latticePts_eq_biUnion_latticePtsOpen (hΓ : IsTriangulation (solCone Φ) Γ) {σ}
    (hσ : σ ∈ Γ) :
    latticePts σ = ⋃ τ ∈ Γ, ⋃ (_ : τ ≤ σ), latticePtsOpen Γ τ := by
  refine Set.Subset.antisymm (fun u hu => ?_) ?_
  · obtain ⟨π, ⟨hπ, huπ, hmin⟩, -⟩ := existsUnique_carrier hΓ (le_of_mem_triang hΓ hσ hu)
    exact Set.mem_iUnion₂.2 ⟨π, hπ, Set.mem_iUnion.2
      ⟨hΓ.le_of_mem_of_forall_lt_not_mem hπ huπ hmin hσ hu, huπ, hmin⟩⟩
  · simp only [Set.iUnion_subset_iff]
    exact fun τ _ hτσ u hu => hτσ hu.1

/-- For `E` positive, a point `v` of the solution cone `C` lies in `∂C` iff some coordinate of `v`
vanishes (p. 552). -/
@[enumerative_combinatorics "lem_4_5_p552_boundary_pos"]
theorem mem_coneBoundary_solCone_iff (hE : IsPositiveMonoid Φ) {v : ι → ℚ}
    (hv : v ∈ solCone Φ) : v ∈ coneBoundary (solCone Φ) ↔ ∃ i, v i = 0 :=
  mem_coneBoundary_iff hE hv

omit [Fintype ι] in
/-- The generating function of a finite disjoint union of subsets of `ℕ^ι` is the sum of their
generating functions (p. 552). -/
@[enumerative_combinatorics "lem_4_5_p552_gf_disjoint"]
theorem setGF_biUnion {J : Type*} {s : Finset J} {A : J → Set (ι → ℕ)}
    (h : (s : Set J).PairwiseDisjoint A) :
    setGF (⋃ j ∈ s, A j) = ∑ j ∈ s, setGF (A j) := by
  ext d
  rw [map_sum]
  simp only [MvPowerSeries.coeff_apply, setGF]
  by_cases hd : ⇑d ∈ ⋃ j ∈ s, A j
  · obtain ⟨j, hj, hdj⟩ := Set.mem_iUnion₂.1 hd
    rw [if_pos hd, Finset.sum_eq_single j (fun k hk hkj => if_neg fun hdk =>
      Set.disjoint_left.1 (h hk hj hkj) hdk hdj) (fun hj' => absurd hj hj'), if_pos hdj]
  · rw [if_neg hd]
    exact (Finset.sum_eq_zero fun j hj =>
      if_neg fun hdj => hd (Set.mem_iUnion₂.2 ⟨j, hj, hdj⟩)).symm

/-- **Lemma 4.5.4**, (4.17). For a triangulation `Γ` of `C`,
`E(x) = -∑_{σ ∈ Γ} μ(σ, 1̂) E_σ(x)`, `μ` the Möbius function of `Γ̂` (p. 552). -/
@[enumerative_combinatorics "lem_4_5_4a"]
theorem setGF_solMonoid_eq_neg_sum_mu (hΓ : IsTriangulation (solCone Φ) Γ) :
    setGF (solMonoid Φ : Set (ι → ℕ)) =
      -∑ σ : {σ // σ ∈ Γ}, mu ℤ (TriangHat.of σ) ⊤ • setGF (latticePts σ.1) := by
  classical
  ext d
  simp only [map_neg, map_sum, map_zsmul, smul_eq_mul, MvPowerSeries.coeff_apply, setGF]
  by_cases hu : ⇑d ∈ (solMonoid Φ : Set (ι → ℕ))
  · obtain ⟨τ, ⟨hτ, huτ, hmin⟩, -⟩ :=
      existsUnique_carrier hΓ (mem_solMonoid_iff_castQ_mem_solCone.1 hu)
    have hmem : ∀ σ : {σ // σ ∈ Γ}, ⇑d ∈ latticePts σ.1 ↔ τ ≤ σ.1 := fun σ =>
      ⟨fun h => hΓ.le_of_mem_of_forall_lt_not_mem hτ huτ hmin σ.2 h, fun h => h huτ⟩
    simp only [hmem, mul_ite, mul_one, mul_zero, if_pos hu]
    rw [sum_mu_top_of_le ⟨τ, hτ⟩, neg_neg]
  · rw [if_neg hu, Finset.sum_eq_zero fun σ _ => ?_, neg_zero]
    rw [if_neg (show ⇑d ∉ latticePts σ.1 from fun h => hu (mem_solMonoid_iff_castQ_mem_solCone.2
      (le_of_mem_triang hΓ σ.2 h))), mul_zero]

/-- **Lemma 4.5.4**, (4.18). For `E` positive and a triangulation `Γ` of `C`,
`Ē(x) = ∑_{σ ∈ Γ°} Ē_σ(x)` (p. 552). -/
@[enumerative_combinatorics "lem_4_5_4b"]
theorem setGF_posSolSet_eq_sum (hE : IsPositiveMonoid Φ) (hΓ : IsTriangulation (solCone Φ) Γ) :
    setGF (posSolSet Φ) = ∑ σ ∈ triangInterior (solCone Φ) Γ, setGF (latticePtsOpen Γ σ) := by
  obtain ⟨h, hdisj⟩ := posSolSet_eq_biUnion_latticePtsOpen hE hΓ
  rw [h, setGF_biUnion hdisj]

end Solutions

end EnumerativeCombinatorics
