/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.PPartition.Reciprocity
public import EnumerativeCombinatorics.Polyhedral.TriangulationPoset
public import EnumerativeCombinatorics.Polyhedral.TriangulationDecomposition
public import EnumerativeCombinatorics.Polyhedral.SimplicialCone
public import EnumerativeCombinatorics.Polyhedral.MinimalSupport
public import EnumerativeCombinatorics.Polyhedral.SpecializationDegree

/-!
# Simplicial monoids (Section 4.5, pp. 553-557)

## Simplicial monoids: definitions

Section 4.5 of Stanley, *Enumerative Combinatorics* Vol. 1, pp. 553-559: simplicial monoids and
their quasigenerators, the interior `F̄` of a simplicial monoid, the fundamental parallelepipeds
`D_F` and `D̄_F`, the denominator `D(x) = ∏_{β ∈ CF(E)} (1 - x^β)` and the Laurent monomial `x^γ`
for `γ ∈ ℤ^ι`, are in `EnumerativeCombinatorics.Definitions`.

## Simplicial monoids

Section 4.5 of Stanley, *Enumerative Combinatorics* Vol. 1, pp. 553-557: quasigenerators are
unique up to positive rational rescaling, the interior of a simplicial monoid does not depend on
them, the lattice points of a face of a triangulation of the solution cone form a simplicial
monoid (Lemma 4.5.6), the decompositions of Lemma 4.5.7 and the generating functions (4.24) and
(4.25) of Corollary 4.5.8, the completely fundamental elements of a simplicial monoid,
Lemma 4.5.12 and the reciprocity `F̄(x) = (-1)^t F(1/x)` of Lemma 4.5.13.
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable {ι : Type*}

/-- Two sets of quasigenerators of a simplicial monoid have the same size and, suitably indexed,
`α'ᵢ = qᵢαᵢ` with `qᵢ ∈ ℚ`, `qᵢ > 0` (p. 553). -/
@[enumerative_combinatorics "lem_4_5_p553_quasigen_unique"]
theorem exists_equiv_smul_of_isQuasigenerators {F : Set (ι → ℕ)} {t s : ℕ}
    {α : Fin t → ι → ℕ} {α' : Fin s → ι → ℕ} (h : IsQuasigenerators F α)
    (h' : IsQuasigenerators F α') :
    ∃ e : Fin t ≃ Fin s, ∀ i, ∃ q : ℚ, 0 < q ∧ castQ (α' (e i)) = q • castQ (α i) := by
  have hα' : ∀ j, ∃ b : Fin t → ℚ, (∀ i, 0 ≤ b i) ∧ castQ (α' j) = ∑ i, b i • castQ (α i) :=
    fun j => (mem_simplicialMonoid_iff_castQ α _).1
      (h.2 ▸ h'.2 ▸ mem_simplicialMonoid_self α' j)
  have hα : ∀ i, ∃ b : Fin s → ℚ, (∀ j, 0 ≤ b j) ∧ castQ (α i) = ∑ j, b j • castQ (α' j) :=
    fun i => (mem_simplicialMonoid_iff_castQ α' _).1
      (h'.2 ▸ h.2 ▸ mem_simplicialMonoid_self α i)
  obtain ⟨e, he, hq⟩ := exists_injective_smul_of_mem_cone h.1 hα' hα
  obtain ⟨e', he', -⟩ := exists_injective_smul_of_mem_cone h'.1 hα hα'
  have hts := Fintype.card_le_of_injective e he
  have hst := Fintype.card_le_of_injective e' he'
  simp only [Fintype.card_fin] at hts hst
  have hbij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).2 ⟨he, by simp only [Fintype.card_fin]; omega⟩
  exact ⟨Equiv.ofBijective e hbij, hq⟩

/-- The interior `F̄` of a simplicial monoid depends only on `F`, not on the quasigenerators
(p. 553). -/
@[enumerative_combinatorics "lem_4_5_p553_interior_indep"]
theorem simplicialInterior_eq_of_isQuasigenerators {F : Set (ι → ℕ)} {t s : ℕ}
    {α : Fin t → ι → ℕ} {α' : Fin s → ι → ℕ} (h : IsQuasigenerators F α)
    (h' : IsQuasigenerators F α') : simplicialInterior α = simplicialInterior α' := by
  obtain ⟨e, he⟩ := exists_equiv_smul_of_isQuasigenerators h h'
  obtain ⟨e', he'⟩ := exists_equiv_smul_of_isQuasigenerators h' h
  choose q hq0 hq using he
  choose q' hq0' hq' using he'
  exact (simplicialInterior_subset_of_equiv e q hq0 hq).antisymm
    (simplicialInterior_subset_of_equiv e' q' hq0' hq')

/-- `D_F` and `D̄_F` are finite sets (p. 553). -/
@[enumerative_combinatorics "lem_4_5_p553_para_finite"]
theorem paraSet_finite_and_paraSetBar_finite [Finite ι] {t : ℕ} (α : Fin t → ι → ℕ) :
    (paraSet α).Finite ∧ (paraSetBar α).Finite := by
  classical
  have := Fintype.ofFinite ι
  have hfin : ∀ S : Set (ι → ℕ), (∀ γ ∈ S, γ ≤ ∑ i, α i) → S.Finite := fun S hS =>
    (Set.finite_Iic (∑ i, α i)).subset hS
  refine ⟨hfin _ ?_, hfin _ ?_⟩
  · rintro γ ⟨b, hb, hγ⟩
    exact (le_sum_and_castQ_sum_sub (fun i => (hb i).2.le) hγ).1
  · rintro γ ⟨b, hb, hγ⟩
    exact (le_sum_and_castQ_sum_sub (fun i => (hb i).2) hγ).1

/-- A positive rescaling of an injective enumeration of a linearly independent set `S` is a family
of quasigenerators of the lattice points of the cone spanned by `S`. -/
theorem isQuasigenerators_latticePts_hull_of_smul {S : Set (ι → ℚ)}
    (hli : LinearIndepOn ℚ id S) {t : ℕ} (α : Fin t → ι → ℕ) (π : Fin t → ι → ℚ)
    (r : Fin t → ℚ) (hr : ∀ i, 0 < r i) (hαπ : ∀ i, castQ (α i) = r i • π i)
    (hπ : Function.Injective π) (hrange : Set.range π = S) :
    IsQuasigenerators (latticePts (PointedCone.hull ℚ S)) α := by
  have hw : (fun i => castQ (α i)) = fun i => r i • π i := funext hαπ
  refine isQuasigenerators_of_hull_eq ?_ ?_
  · rw [hw]
    exact linearIndependent_smul_of_pos
      ((linearIndepOn_id_range_iff hπ).mp (hrange ▸ hli)) r hr
  · rw [hw, hull_range_smul_eq π r hr, hrange]

/-- Lemma 4.5.6 (first part): for a face `σ` of a triangulation of the solution cone `C`, the
monoid `E_σ` is simplicial, and any nonzero integer vectors on the extreme rays of `σ`, one on
each ray, are quasigenerators of `E_σ`. -/
@[enumerative_combinatorics "lem_4_5_6a"]
theorem isSimplicialMonoid_latticePts [Fintype ι] {κ : Type*} {Φ : Matrix κ ι ℤ}
    {Γ : Finset (PointedCone ℚ (ι → ℚ))} (hΓ : IsTriangulation (solCone Φ) Γ)
    {σ : PointedCone ℚ (ι → ℚ)} (hσ : σ ∈ Γ) :
    IsSimplicialMonoid (latticePts σ) ∧
      ∀ (t : ℕ) (α : Fin t → ι → ℕ), (∀ i, α i ≠ 0) →
        (∀ i, ∃ R, IsExtremeRay σ R ∧ castQ (α i) ∈ R) →
        (∀ R, IsExtremeRay σ R → ∃! i, castQ (α i) ∈ R) →
        IsQuasigenerators (latticePts σ) α := by
  classical
  obtain ⟨S, hS, hli, hσS⟩ := hΓ.simplicial σ hσ
  have hnn : ∀ v ∈ S, ∀ j, 0 ≤ v j := fun v hv =>
    nonneg_of_mem_of_isTriangulation_solCone hΓ hσ
      (hσS ▸ Submodule.subset_span hv)
  subst hσS
  have hext := fun R => isExtremeRay_hull_iff hS hli (R := R)
  refine ⟨?_, ?_⟩
  · have : Finite S := hS.to_subtype
    let e : Fin (Nat.card S) ≃ S := (Finite.equivFin S).symm
    choose N hN u hu using fun i => exists_castQ_eq_nsmul (v := (e i : ι → ℚ))
      (hnn _ (e i).2)
    refine ⟨_, u, isQuasigenerators_latticePts_hull_of_smul hli u (fun i => e i) (fun i => N i)
      (fun i => by exact_mod_cast hN i) hu (Subtype.val_injective.comp e.injective) ?_⟩
    ext x
    refine ⟨?_, fun hx => ⟨e.symm ⟨x, hx⟩, by simp only [Equiv.apply_symm_apply]⟩⟩
    rintro ⟨i, rfl⟩
    exact (e i).2
  · intro t α hne h2 h3
    have : ∀ i, ∃ v ∈ S, ∃ r : ℚ, 0 < r ∧ castQ (α i) = r • v := by
      intro i
      obtain ⟨R, hR, hiR⟩ := h2 i
      obtain ⟨v, hv, rfl⟩ := (hext R).mp hR
      obtain ⟨r, hr0, hr⟩ := (mem_hull_singleton_iff v _).mp hiR
      refine ⟨v, hv, r, lt_of_le_of_ne hr0 ?_, hr⟩
      rintro rfl
      exact castQ_ne_zero (hne i) (by simpa using hr)
    choose π hπS r hr hαπ using this
    refine isQuasigenerators_latticePts_hull_of_smul hli α π r hr hαπ ?_ ?_
    · intro i j hij
      have hR := (hext _).mpr ⟨π i, hπS i, rfl⟩
      refine (h3 _ hR).unique ((mem_hull_singleton_iff _ _).mpr
        ⟨r i, (hr i).le, hαπ i⟩) ((mem_hull_singleton_iff _ _).mpr
        ⟨r j, (hr j).le, ?_⟩)
      rw [hij]
      exact hαπ j
    · ext v
      refine ⟨?_, fun hv => ?_⟩
      · rintro ⟨i, rfl⟩
        exact hπS i
      obtain ⟨i, hi, -⟩ := h3 _ ((hext _).mpr ⟨v, hv, rfl⟩)
      obtain ⟨s, -, hs⟩ := (mem_hull_singleton_iff _ _).mp hi
      exact ⟨i, eq_of_smul_eq_smul hli (hπS i) hv (hr i).ne'
        ((hαπ i).symm.trans hs)⟩

/-- Quasigenerators of `E_σ` span the face `σ` of the triangulation as a cone. -/
theorem hull_range_castQ_eq_of_isQuasigenerators_latticePts [Fintype ι] {κ : Type*}
    {Φ : Matrix κ ι ℤ} {Γ : Finset (PointedCone ℚ (ι → ℚ))} (hΓ : IsTriangulation (solCone Φ) Γ)
    {σ : PointedCone ℚ (ι → ℚ)} (hσ : σ ∈ Γ) {t : ℕ} {α : Fin t → ι → ℕ}
    (hα : IsQuasigenerators (latticePts σ) α) :
    PointedCone.hull ℚ (Set.range fun i => castQ (α i)) = σ := by
  classical
  obtain ⟨-, hF⟩ := hα
  obtain ⟨S, -, -, hσS⟩ := hΓ.simplicial σ hσ
  apply le_antisymm
  · rw [PointedCone.hull, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change α i ∈ latticePts σ
    rw [hF]
    exact ⟨1, one_pos, Pi.single i 1, by simp [Pi.single_apply, ite_smul]⟩
  · conv_lhs => rw [← hσS]
    rw [PointedCone.hull, Submodule.span_le]
    intro v hv
    have hvσ : v ∈ σ := hσS ▸ Submodule.subset_span hv
    obtain ⟨N, hN, u, hu⟩ := exists_castQ_eq_nsmul (v := v)
      (nonneg_of_mem_of_isTriangulation_solCone hΓ hσ hvσ)
    have huσ : u ∈ simplicialMonoid α := by
      rw [← hF]
      change castQ u ∈ σ
      rw [hu]
      exact σ.smul_mem (by positivity) hvσ
    obtain ⟨m, hm, c, hc⟩ := huσ
    have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    have hv' : v = (N : ℚ)⁻¹ • castQ u := by rw [hu, inv_smul_smul₀ hN']
    rw [SetLike.mem_coe, hv', castQ_eq_sum_of_nsmul_eq hm hc]
    exact PointedCone.smul_mem _ (by positivity)
      ((mem_hull_range_iff _ _).mpr ⟨_, fun i => by positivity, rfl⟩)

/-- Lemma 4.5.6 (second part): the interior (4.21) of `E_σ` is the set `Ē_σ` of (4.16). -/
@[enumerative_combinatorics "lem_4_5_6b"]
theorem simplicialInterior_eq_latticePtsOpen [Fintype ι] {κ : Type*} {Φ : Matrix κ ι ℤ}
    {Γ : Finset (PointedCone ℚ (ι → ℚ))}
    (hΓ : IsTriangulation (solCone Φ) Γ) {σ : PointedCone ℚ (ι → ℚ)} (hσ : σ ∈ Γ) {t : ℕ}
    {α : Fin t → ι → ℕ} (hα : IsQuasigenerators (latticePts σ) α) :
    simplicialInterior α = latticePtsOpen Γ σ := by
  classical
  have hσw := hull_range_castQ_eq_of_isQuasigenerators_latticePts hΓ hσ hα
  have hli := hα.1
  have hwinj : Function.Injective fun i => castQ (α i) := hli.injective
  have hT := Set.finite_range fun i => castQ (α i)
  have key := fun (ρ : Fin t → ℚ) (hρ : ∀ i, 0 ≤ ρ i) =>
    hΓ.forall_lt_not_mem_iff hT ((linearIndepOn_id_range_iff hwinj).mpr hli) (hσw ▸ hσ)
      (Function.extend (fun i => castQ (α i)) ρ 0) (by
        rintro _ ⟨i, rfl⟩
        rw [hwinj.extend_apply]
        exact hρ i)
  ext u
  simp only [latticePtsOpen, latticePts, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, c, hc, h⟩
    have h1 := castQ_eq_sum_of_nsmul_eq hn h
    have hpos : ∀ i, 0 < (c i : ℚ) / n := fun i =>
      div_pos (Nat.cast_pos.mpr (hc i)) (Nat.cast_pos.mpr hn)
    refine ⟨hσw ▸ (mem_hull_range_iff _ _).mpr ⟨_, fun i => (hpos i).le, h1⟩, ?_⟩
    rw [← hσw, h1, ← sum_toFinset_range_extend_smul hwinj hT]
    refine (key _ fun i => (hpos i).le).mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [hwinj.extend_apply]
    exact hpos i
  · rintro ⟨hu, hmin⟩
    rw [← hσw, mem_hull_range_iff] at hu
    obtain ⟨ρ, hρ, hu⟩ := hu
    rw [← hσw, hu, ← sum_toFinset_range_extend_smul hwinj hT] at hmin
    have hpos := (key ρ hρ).mp hmin
    obtain ⟨n, hn, c, hc, h⟩ := exists_nsmul_eq_sum_of_castQ_eq hρ hu
    refine ⟨n, hn, c, fun i => ?_, h⟩
    have h' := hpos _ ⟨i, rfl⟩
    rw [hwinj.extend_apply] at h'
    have : (0 : ℚ) < c i := by
      rw [hc i]
      exact mul_pos (by exact_mod_cast hn) h'
    exact_mod_cast this

/-- Lemma 4.5.7 (i): every `γ ∈ F` is uniquely `β + a₁α₁ + ⋯ + a_tα_t` with `β ∈ D_F` and
`aᵢ ∈ ℕ`, and every such vector lies in `F`. -/
@[enumerative_combinatorics "lem_4_5_7a"]
theorem bijOn_paraSet_add_sum {F : Set (ι → ℕ)} {t : ℕ} {α : Fin t → ι → ℕ}
    (h : IsQuasigenerators F α) :
    Set.BijOn (fun p : (ι → ℕ) × (Fin t → ℕ) => p.1 + ∑ i, p.2 i • α i)
      (paraSet α ×ˢ Set.univ) F := by
  obtain ⟨hli, rfl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨β, a⟩ ⟨⟨b, hb, hβ⟩, -⟩
    obtain ⟨n, hn, c, -, hnc⟩ := exists_nsmul_eq_sum_of_castQ_eq (fun i => (hb i).1) hβ
    refine ⟨n, hn, fun i => c i + n * a i, ?_⟩
    simp only [smul_add, hnc, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
  · rintro ⟨β, a⟩ ⟨⟨b, hb, hβ⟩, -⟩ ⟨β', a'⟩ ⟨⟨b', hb', hβ'⟩, -⟩ heq
    simp only at heq
    have hq := congrArg castQ heq
    rw [castQ_add_sum_nsmul, castQ_add_sum_nsmul, hβ, hβ',
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hq
    simp only [← add_smul] at hq
    have hx := eq_of_sum_smul_eq hli hq
    have ha : a = a' := funext fun i =>
      eq_of_add_natCast_eq_of_sub_lt_one (congrFun hx i) (by linarith [(hb i).1, (hb' i).2])
        (by linarith [(hb i).2, (hb' i).1])
    subst ha
    simp only [Prod.mk.injEq, and_true]
    exact add_right_cancel heq
  · rintro γ ⟨n, hn, c, hγ⟩
    set x : Fin t → ℚ := fun i => (c i : ℚ) / n
    have hq : castQ γ = ∑ i, x i • castQ (α i) := castQ_eq_sum_of_nsmul_eq hn hγ
    have hx : ∀ i, 0 ≤ x i := fun i => by positivity
    obtain ⟨hle, hsub⟩ := sum_nsmul_le_and_castQ_sub_sum_nsmul (fun i => ⌊x i⌋₊)
      (fun i => Nat.floor_le (hx i)) hq
    refine ⟨(γ - ∑ i, ⌊x i⌋₊ • α i, fun i => ⌊x i⌋₊),
      ⟨⟨fun i => x i - ⌊x i⌋₊, fun i => ⟨sub_nonneg.mpr (Nat.floor_le (hx i)),
        by linarith [Nat.lt_floor_add_one (x i)]⟩, hsub⟩, Set.mem_univ _⟩, ?_⟩
    exact tsub_add_cancel_of_le hle

/-- Lemma 4.5.7 (ii): every `γ ∈ F̄` is uniquely `β̄ + a₁α₁ + ⋯ + a_tα_t` with `β̄ ∈ D̄_F` and
`aᵢ ∈ ℕ`, and every such vector lies in `F̄`. -/
@[enumerative_combinatorics "lem_4_5_7b"]
theorem bijOn_paraSetBar_add_sum {F : Set (ι → ℕ)} {t : ℕ} {α : Fin t → ι → ℕ}
    (h : IsQuasigenerators F α) :
    Set.BijOn (fun p : (ι → ℕ) × (Fin t → ℕ) => p.1 + ∑ i, p.2 i • α i)
      (paraSetBar α ×ˢ Set.univ) (simplicialInterior α) := by
  obtain ⟨hli, -⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨β, a⟩ ⟨⟨b, hb, hβ⟩, -⟩
    obtain ⟨n, hn, c, hc, hnc⟩ := exists_nsmul_eq_sum_of_castQ_eq (fun i => (hb i).1.le) hβ
    refine ⟨n, hn, fun i => c i + n * a i, fun i => ?_, ?_⟩
    · have hci : (0 : ℚ) < c i := by
        rw [hc]
        exact mul_pos (by exact_mod_cast hn) (hb i).1
      exact Nat.add_pos_left (by exact_mod_cast hci) _
    · simp only [smul_add, hnc, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
  · rintro ⟨β, a⟩ ⟨⟨b, hb, hβ⟩, -⟩ ⟨β', a'⟩ ⟨⟨b', hb', hβ'⟩, -⟩ heq
    simp only at heq
    have hq := congrArg castQ heq
    rw [castQ_add_sum_nsmul, castQ_add_sum_nsmul, hβ, hβ',
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hq
    simp only [← add_smul] at hq
    have hx := eq_of_sum_smul_eq hli hq
    have ha : a = a' := funext fun i =>
      eq_of_add_natCast_eq_of_sub_lt_one (congrFun hx i) (by linarith [(hb i).1, (hb' i).2])
        (by linarith [(hb i).2, (hb' i).1])
    subst ha
    simp only [Prod.mk.injEq, and_true]
    exact add_right_cancel heq
  · rintro γ ⟨n, hn, c, hcpos, hγ⟩
    set x : Fin t → ℚ := fun i => (c i : ℚ) / n
    have hq : castQ γ = ∑ i, x i • castQ (α i) := castQ_eq_sum_of_nsmul_eq hn hγ
    have hx : ∀ i, 0 < x i := fun i => by
      have := hcpos i
      positivity
    have hcast : ∀ i, ((⌈x i⌉₊ - 1 : ℕ) : ℚ) = ⌈x i⌉₊ - 1 := fun i =>
      Nat.cast_pred (Nat.ceil_pos.mpr (hx i))
    have hlt : ∀ i, ((⌈x i⌉₊ - 1 : ℕ) : ℚ) < x i := fun i => by
      rw [hcast]
      linarith [Nat.ceil_lt_add_one (hx i).le]
    obtain ⟨hle, hsub⟩ := sum_nsmul_le_and_castQ_sub_sum_nsmul (fun i => ⌈x i⌉₊ - 1)
      (fun i => (hlt i).le) hq
    refine ⟨(γ - ∑ i, (⌈x i⌉₊ - 1) • α i, fun i => ⌈x i⌉₊ - 1),
      ⟨⟨fun i => x i - (⌈x i⌉₊ - 1 : ℕ), fun i => ⟨sub_pos.mpr (hlt i),
        by dsimp only; rw [hcast]; linarith [Nat.le_ceil (x i)]⟩, hsub⟩, Set.mem_univ _⟩, ?_⟩
    exact tsub_add_cancel_of_le hle

section ParaDecompGF

/-- The coefficient of `x^d` in `G(x)` is `1` for `d ∈ G`. -/
theorem coeff_setGF_of_mem {G : Set (ι → ℕ)} {d : ι →₀ ℕ} (hd : ⇑d ∈ G) :
    MvPowerSeries.coeff d (setGF G) = 1 := by
  classical
  simp only [setGF, MvPowerSeries.coeff_apply]
  exact if_pos hd

/-- The coefficient of `x^d` in `G(x)` is `0` for `d ∉ G`. -/
theorem coeff_setGF_of_notMem {G : Set (ι → ℕ)} {d : ι →₀ ℕ} (hd : ⇑d ∉ G) :
    MvPowerSeries.coeff d (setGF G) = 0 := by
  classical
  simp only [setGF, MvPowerSeries.coeff_apply]
  exact if_neg hd

/-- `∑_{i ∈ s ∪ {j}} a'ᵢαᵢ = kαⱼ + ∑_{i ∈ s} aᵢαᵢ` for `a'` the vector `a` with `j`-th entry
replaced by `k`, `j ∉ s`. -/
theorem sum_insert_update_smul {κ : Type*} [DecidableEq κ] (α : κ → ι → ℕ)
    {s : Finset κ} {j : κ} (hj : j ∉ s) (a : κ → ℕ) (k : ℕ) :
    ∑ i ∈ insert j s, Function.update a j k i • α i = k • α j + ∑ i ∈ s, a i • α i := by
  rw [Finset.sum_insert hj, Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (by rintro rfl; exact hj hi)]

variable [Fintype ι]

/-- If every `δ ∈ T` is `γ + k v` with `γ ∈ S` and `k ∈ ℕ`, every such vector lies in `T`, and
`k` is determined by `γ + k v`, then `T(x) (1 - x^v) = S(x)`. -/
theorem setGF_mul_one_sub_monoVec {S T : Set (ι → ℕ)} {v : ι → ℕ}
    (hmaps : ∀ γ ∈ S, ∀ k : ℕ, γ + k • v ∈ T)
    (hsurj : ∀ δ ∈ T, ∃ γ ∈ S, ∃ k : ℕ, δ = γ + k • v)
    (hinj : ∀ γ ∈ S, ∀ γ' ∈ S, ∀ k k' : ℕ, γ + k • v = γ' + k' • v → k = k') :
    setGF T * (1 - (monoVec v : MvPowerSeries ι ℤ)) = setGF S := by
  classical
  -- `d - v ∈ T` (with `v ≤ d`) forces `d ∈ T`, and excludes `d ∈ S`.
  have hshift : ∀ d : ι → ℕ, v ≤ d → d - v ∈ T → ∃ γ ∈ S, ∃ k : ℕ, d = γ + (k + 1) • v := by
    intro d hle hT
    obtain ⟨γ, hγ, k, hk⟩ := hsurj _ hT
    refine ⟨γ, hγ, k, ?_⟩
    rw [← tsub_add_cancel_of_le hle, hk, add_smul, one_smul, add_assoc]
  ext d
  rw [mul_sub, mul_one, map_sub, monoVec, MvPolynomial.coe_monomial,
    MvPowerSeries.coeff_mul_monomial, mul_one]
  have hle : Finsupp.equivFunOnFinite.symm v ≤ d ↔ v ≤ ⇑d := by
    rw [Finsupp.le_def, Pi.le_def]
    simp
  have hsub : ⇑(d - Finsupp.equivFunOnFinite.symm v) = ⇑d - v := by
    rw [Finsupp.coe_tsub]
    simp
  by_cases hS : ⇑d ∈ S
  · have hT : ⇑d ∈ T := by simpa using hmaps _ hS 0
    rw [coeff_setGF_of_mem hT, coeff_setGF_of_mem hS]
    split_ifs with h1
    · have hdT : ⇑d - v ∉ T := by
        intro hdT
        obtain ⟨γ, hγ, k, hk⟩ := hshift _ (hle.mp h1) hdT
        have := hinj _ hS _ hγ 0 (k + 1) (by rw [zero_smul, add_zero]; exact hk)
        omega
      rw [coeff_setGF_of_notMem (by rwa [hsub]), sub_zero]
    · simp
  · by_cases hT : ⇑d ∈ T
    · obtain ⟨γ, hγ, k, hk⟩ := hsurj _ hT
      obtain _ | k := k
      · rw [hk, zero_smul, add_zero] at hS
        exact absurd hγ hS
      have h1 : v ≤ ⇑d := by
        rw [hk, add_smul, one_smul]
        exact le_add_left le_add_self
      have hdT : ⇑d - v ∈ T := by
        have : ⇑d - v = γ + k • v := by
          rw [hk, add_smul, one_smul, ← add_assoc, add_tsub_cancel_right]
        rw [this]
        exact hmaps _ hγ k
      rw [coeff_setGF_of_mem hT, coeff_setGF_of_notMem hS,
        if_pos (hle.mpr h1), coeff_setGF_of_mem (by rwa [hsub]), sub_self]
    · rw [coeff_setGF_of_notMem hT, coeff_setGF_of_notMem hS]
      split_ifs with h1
      · have hdT : ⇑d - v ∉ T := by
          intro hdT
          obtain ⟨γ, hγ, k, hk⟩ := hshift _ (hle.mp h1) hdT
          exact hT (hk ▸ hmaps _ hγ (k + 1))
        rw [coeff_setGF_of_notMem (by rwa [hsub]), sub_zero]
      · simp

/-- If `(β, a) ↦ β + ∑_{i ∈ s} aᵢαᵢ` is injective on `S × ℕ^s`, then its image `T` satisfies
`T(x) ∏_{i ∈ s} (1 - x^{αᵢ}) = S(x)`. -/
theorem setGF_image_mul_prod_one_sub_monoVec {κ : Type*}
    (S : Set (ι → ℕ)) (α : κ → ι → ℕ) (s : Finset κ)
    (hinj : Set.InjOn (fun p : (ι → ℕ) × (κ → ℕ) => p.1 + ∑ i ∈ s, p.2 i • α i)
      {p | p.1 ∈ S ∧ ∀ i ∉ s, p.2 i = 0}) :
    setGF ((fun p : (ι → ℕ) × (κ → ℕ) => p.1 + ∑ i ∈ s, p.2 i • α i) ''
        {p | p.1 ∈ S ∧ ∀ i ∉ s, p.2 i = 0}) *
      ∏ i ∈ s, (1 - (monoVec (α i) : MvPowerSeries ι ℤ)) = setGF S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, mul_one]
    congr 1
    ext γ
    simp only [Finset.sum_empty, add_zero, Set.mem_image, Set.mem_ofPred_eq,
      Finset.notMem_empty, not_false_eq_true, forall_const, Prod.exists]
    exact ⟨fun ⟨_, _, ⟨hβ, _⟩, h⟩ => h ▸ hβ, fun hγ => ⟨γ, 0, ⟨hγ, fun _ => rfl⟩, rfl⟩⟩
  | insert j s hj ih =>
    have hinj' : Set.InjOn (fun p : (ι → ℕ) × (κ → ℕ) => p.1 + ∑ i ∈ s, p.2 i • α i)
        {p | p.1 ∈ S ∧ ∀ i ∉ s, p.2 i = 0} := by
      rintro ⟨β, a⟩ ⟨hβ, ha⟩ ⟨β', a'⟩ ⟨hβ', ha'⟩ h
      refine hinj (x₁ := (β, a)) ⟨hβ, fun i hi => ha i fun h => hi (Finset.mem_insert_of_mem h)⟩
        (x₂ := (β', a')) ⟨hβ', fun i hi => ha' i fun h => hi (Finset.mem_insert_of_mem h)⟩ ?_
      have h0 : a j = 0 := ha j hj
      have h0' : a' j = 0 := ha' j hj
      simpa only [Finset.sum_insert hj, h0, h0', zero_smul, zero_add] using h
    rw [Finset.prod_insert hj, ← mul_assoc, setGF_mul_one_sub_monoVec, ih hinj']
    · rintro _ ⟨⟨β, a⟩, ⟨hβ, ha⟩, rfl⟩ k
      refine ⟨(β, Function.update a j k), ⟨hβ, fun i hi => ?_⟩, ?_⟩
      · dsimp only
        rw [Function.update_of_ne (by rintro rfl; exact hi (Finset.mem_insert_self _ _))]
        exact ha i fun h => hi (Finset.mem_insert_of_mem h)
      · simp only
        rw [sum_insert_update_smul α hj]
        abel
    · rintro _ ⟨⟨β, a⟩, ⟨hβ, ha⟩, rfl⟩
      refine ⟨β + ∑ i ∈ s, a i • α i, ⟨(β, Function.update a j 0), ⟨hβ, fun i hi => ?_⟩, ?_⟩,
        a j, ?_⟩
      · dsimp only
        by_cases hij : i = j
        · rw [hij, Function.update_self]
        · rw [Function.update_of_ne hij]
          exact ha i (by simp [hij, hi])
      · simp only
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
      · simp only [Finset.sum_insert hj]
        abel
    · rintro _ ⟨⟨β, a⟩, ⟨hβ, ha⟩, rfl⟩ _ ⟨⟨β', a'⟩, ⟨hβ', ha'⟩, rfl⟩ k k' h
      have hmem : ∀ (b : ι → ℕ) (c : κ → ℕ) (m : ℕ), b ∈ S → (∀ i ∉ s, c i = 0) →
          (b, Function.update c j m) ∈ {p : (ι → ℕ) × (κ → ℕ) | p.1 ∈ S ∧
            ∀ i ∉ insert j s, p.2 i = 0} := by
        intro b c m hb hc
        refine ⟨hb, fun i hi => ?_⟩
        dsimp only
        rw [Function.update_of_ne (by rintro rfl; exact hi (Finset.mem_insert_self _ _))]
        exact hc i fun h => hi (Finset.mem_insert_of_mem h)
      have := hinj (hmem β a k hβ ha) (hmem β' a' k' hβ' ha') (by
        simp only [sum_insert_update_smul α hj]
        simp only at h
        calc _ = β + ∑ i ∈ s, a i • α i + k • α j := by abel
          _ = β' + ∑ i ∈ s, a' i • α i + k' • α j := h
          _ = _ := by abel)
      simpa using congrArg (fun p : (ι → ℕ) × (κ → ℕ) => p.2 j) this

/-- If `(β, a) ↦ β + ∑ᵢ aᵢαᵢ` is a bijection from `S × ℕ^t` onto `T`, then
`T(x) ∏ᵢ (1 - x^{αᵢ}) = S(x)`. -/
theorem setGF_mul_prod_one_sub_monoVec_of_bijOn {S T : Set (ι → ℕ)} {t : ℕ}
    {α : Fin t → ι → ℕ}
    (h : Set.BijOn (fun p : (ι → ℕ) × (Fin t → ℕ) => p.1 + ∑ i, p.2 i • α i)
      (S ×ˢ Set.univ) T) :
    setGF T * ∏ i, (1 - (monoVec (α i) : MvPowerSeries ι ℤ)) = setGF S := by
  have hP : {p : (ι → ℕ) × (Fin t → ℕ) | p.1 ∈ S ∧ ∀ i ∉ (Finset.univ : Finset (Fin t)),
      p.2 i = 0} = S ×ˢ Set.univ := by
    ext p
    simp
  have := setGF_image_mul_prod_one_sub_monoVec S α Finset.univ (hP ▸ h.injOn)
  rwa [hP, h.image_eq] at this

end ParaDecompGF

/-- Corollary 4.5.8, (4.24): `F(x) = (∑_{β ∈ D_F} x^β) ∏_{i=1}^t (1 - x^{αᵢ})⁻¹`, with the
denominator cleared. -/
@[enumerative_combinatorics "cor_4_5_8a"]
theorem setGF_mul_prod_one_sub_monoVec [Fintype ι] {F : Set (ι → ℕ)} {t : ℕ} {α : Fin t → ι → ℕ}
    (h : IsQuasigenerators F α) :
    setGF F * ∏ i, (1 - (monoVec (α i) : MvPowerSeries ι ℤ)) = setGF (paraSet α) :=
  setGF_mul_prod_one_sub_monoVec_of_bijOn (bijOn_paraSet_add_sum h)

/-- Corollary 4.5.8, (4.25): `F̄(x) = (∑_{β ∈ D̄_F} x^β) ∏_{i=1}^t (1 - x^{αᵢ})⁻¹`, with the
denominator cleared. -/
@[enumerative_combinatorics "cor_4_5_8b"]
theorem setGF_simplicialInterior_mul_prod_one_sub_monoVec [Fintype ι] {F : Set (ι → ℕ)}
    {t : ℕ} {α : Fin t → ι → ℕ} (h : IsQuasigenerators F α) :
    setGF (simplicialInterior α) * ∏ i, (1 - (monoVec (α i) : MvPowerSeries ι ℤ)) =
      setGF (paraSetBar α) :=
  setGF_mul_prod_one_sub_monoVec_of_bijOn (bijOn_paraSetBar_add_sum h)

/-- A primitive quasigenerator `βⱼ` of a simplicial monoid is completely fundamental. -/
theorem mem_cfSet_of_isQuasigenerators_of_primitive {F : Set (ι → ℕ)} {t : ℕ}
    {β : Fin t → ι → ℕ} (hqβ : IsQuasigenerators F β) (j : Fin t)
    (hprim : ∀ (γ : ι → ℕ) (s : ℚ), 0 ≤ s → castQ γ = s • castQ (β j) →
      ∃ m : ℕ, (m : ℚ) = s ∧ γ = m • β j) :
    β j ∈ cfSet F := by
  classical
  have hFβ := hqβ.2
  refine ⟨hFβ ▸ mem_simplicialMonoid_self β j,
    ne_zero_of_isQuasigenerators hqβ j, fun n _ a ha a' ha' hsum => ?_⟩
  rw [hFβ] at ha ha'
  obtain ⟨q, hq0, hqa⟩ := (mem_simplicialMonoid_iff_castQ β a).1 ha
  obtain ⟨q', hq0', hqa'⟩ := (mem_simplicialMonoid_iff_castQ β a').1 ha'
  have hcoef : ∀ l, q l + q' l = if l = j then (n : ℚ) else 0 := by
    refine Fintype.linearIndependent_iffₛ.1 hqβ.1 _ _ ?_
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [← hqa, ← hqa', ← castQ_add, ← hsum, castQ_nsmul]
  have hq0l : ∀ l, l ≠ j → q l = 0 := fun l hl => by
    have := hcoef l
    rw [if_neg hl] at this
    linarith [hq0 l, hq0' l]
  have hqj : q j + q' j = n := by simpa using hcoef j
  have ha_eq : castQ a = q j • castQ (β j) := by
    rw [hqa, Finset.sum_eq_single j (fun l _ hl => by rw [hq0l l hl, zero_smul])
      (fun h => absurd (Finset.mem_univ j) h)]
  obtain ⟨m, hm, ham⟩ := hprim a (q j) (hq0 j) ha_eq
  have hmn : (m : ℚ) ≤ n := by rw [hm]; linarith [hq0' j]
  have hmn' : m ≤ n := by exact_mod_cast hmn
  refine ⟨m, hmn', ham, castQ_injective ?_⟩
  have hs := congrArg castQ hsum
  rw [castQ_add, ham, castQ_nsmul, castQ_nsmul] at hs
  rw [castQ_nsmul, Nat.cast_sub hmn', sub_smul, hs]
  abel

/-- Every completely fundamental element of a simplicial monoid is one of its primitive
quasigenerators. -/
theorem exists_eq_of_mem_cfSet_of_isQuasigenerators {F : Set (ι → ℕ)} {t : ℕ}
    {β : Fin t → ι → ℕ} (hqβ : IsQuasigenerators F β)
    (hprim : ∀ j (γ : ι → ℕ) (s : ℚ), 0 ≤ s → castQ γ = s • castQ (β j) →
      ∃ m : ℕ, (m : ℚ) = s ∧ γ = m • β j) {γ : ι → ℕ} (hγ : γ ∈ cfSet F) :
    ∃ j, β j = γ := by
  classical
  have hFβ := hqβ.2
  have hβne := ne_zero_of_isQuasigenerators hqβ
  have hβF : ∀ j, β j ∈ F := fun j => hFβ ▸ mem_simplicialMonoid_self β j
  obtain ⟨hγF, hγ0, hcf⟩ := hγ
  obtain ⟨n, hn, c, hc⟩ : γ ∈ simplicialMonoid β := hFβ ▸ hγF
  obtain ⟨j, hj⟩ : ∃ j, 0 < c j := by
    by_contra! hcon
    apply hγ0
    have hsum0 : n • γ = 0 := by
      rw [hc]
      exact Finset.sum_eq_zero fun l _ => by rw [Nat.le_zero.1 (hcon l), zero_smul]
    funext l
    have := congrFun hsum0 l
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left hn.ne'
  set c' : Fin t → ℕ := c - Pi.single j 1 with hc'
  have hcc' : c = c' + Pi.single j 1 := by
    funext l
    by_cases hl : l = j
    · subst hl
      simp [hc']
      omega
    · simp [hc', hl]
  have hsplit : n • γ = β j + ∑ l, c' l • β l := by
    rw [hc]
    conv_lhs => rw [hcc']
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, add_comm]
  have hα'F : ∑ l, c' l • β l ∈ F := hFβ ▸ ⟨1, one_pos, c', one_smul _ _⟩
  obtain ⟨i, -, hβi, -⟩ := hcf n hn (β j) (hβF j) _ hα'F hsplit
  have hi : i ≠ 0 := by
    rintro rfl
    exact hβne j (by simpa using hβi)
  have hγβ : castQ γ = (1 / (i : ℚ)) • castQ (β j) := by
    rw [hβi, castQ_nsmul, smul_smul, one_div, inv_mul_cancel₀ (by exact_mod_cast hi),
      one_smul]
  obtain ⟨m, hm, -⟩ := hprim j γ _ (by positivity) hγβ
  have hmi : m * i = 1 := by
    have : (m : ℚ) * i = 1 := by
      rw [hm, one_div, inv_mul_cancel₀ (by exact_mod_cast hi)]
    exact_mod_cast this
  rw [Nat.eq_one_of_mul_eq_one_left hmi, one_smul] at hβi
  exact ⟨j, hβi⟩

/-- The completely fundamental elements of a simplicial monoid `F` form a set of quasigenerators
`β₁, …, β_t` of `F`, and every set of quasigenerators of `F` is, suitably indexed,
`c₁β₁, …, c_tβ_t` with `cᵢ ∈ ℙ` (p. 555): the book's definition of `CF(F)` for a simplicial
monoid agrees with the general one. -/
@[enumerative_combinatorics "lem_4_5_p555_cf_simplicial"]
theorem exists_isQuasigenerators_range_eq_cfSet {F : Set (ι → ℕ)} {t : ℕ} {α : Fin t → ι → ℕ}
    (h : IsQuasigenerators F α) :
    ∃ β : Fin t → ι → ℕ, IsQuasigenerators F β ∧ Set.range β = cfSet F ∧
      ∀ (s : ℕ) (α' : Fin s → ι → ℕ), IsQuasigenerators F α' →
        ∃ e : Fin t ≃ Fin s, ∀ i, ∃ c : ℕ, 0 < c ∧ α' (e i) = c • β i := by
  classical
  choose β hβα hprim using fun i => exists_primitive_multiple
    (ne_zero_of_isQuasigenerators h i)
  choose r hr hβr using hβα
  have hαβ : ∀ i, castQ (α i) = (r i)⁻¹ • castQ (β i) := fun i => by
    rw [hβr, inv_smul_smul₀ (hr i).ne']
  -- Step 1: the primitive vectors `βᵢ` are quasigenerators of `F`.
  have hqβ : IsQuasigenerators F β := by
    refine ⟨?_, ?_⟩
    · have hfun : (fun i => castQ (β i)) =
          (fun i => Units.mk0 (r i) (hr i).ne') • fun i => castQ (α i) :=
        funext fun i => by simp [hβr i, Units.smul_def]
      rw [hfun]
      exact h.1.units_smul _
    · rw [h.2]
      exact (simplicialMonoid_subset_of_equiv (Equiv.refl _) r hr hβr).antisymm
        (simplicialMonoid_subset_of_equiv (Equiv.refl _) (fun i => (r i)⁻¹)
          (fun i => inv_pos.2 (hr i)) hαβ)
  refine ⟨β, hqβ, Set.Subset.antisymm ?_
    fun _ hγ => exists_eq_of_mem_cfSet_of_isQuasigenerators hqβ hprim hγ, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact mem_cfSet_of_isQuasigenerators_of_primitive hqβ j (hprim j)
  -- Step 5: any quasigenerators are natural multiples of the `βᵢ`.
  · intro s α' h'
    obtain ⟨e, he⟩ := exists_equiv_smul_of_isQuasigenerators hqβ h'
    refine ⟨e, fun i => ?_⟩
    obtain ⟨q, hq, hqe⟩ := he i
    obtain ⟨m, hm, hme⟩ := hprim i (α' (e i)) q hq.le hqe
    exact ⟨m, by exact_mod_cast hm ▸ hq, hme⟩

/-- Lemma 4.5.12: `D̄_F = {α - β : β ∈ D_F}`, where `α = α₁ + ⋯ + α_t`. -/
@[enumerative_combinatorics "lem_4_5_12"]
theorem paraSetBar_eq_image_sub {t : ℕ} (α : Fin t → ι → ℕ) :
    paraSetBar α = (fun β => (∑ i, α i) - β) '' paraSet α := by
  ext γ
  constructor
  · rintro ⟨b, hb, hγ⟩
    obtain ⟨hle, hc⟩ := le_sum_and_castQ_sum_sub (fun i => (hb i).2) hγ
    refine ⟨(∑ i, α i) - γ, ⟨fun i => 1 - b i,
      fun i => ⟨by linarith [(hb i).2], by linarith [(hb i).1]⟩, hc⟩, ?_⟩
    exact tsub_tsub_cancel_of_le hle
  · rintro ⟨β, ⟨b, hb, hβ⟩, rfl⟩
    obtain ⟨-, hc⟩ := le_sum_and_castQ_sum_sub (fun i => (hb i).2.le) hβ
    exact ⟨fun i => 1 - b i, fun i => ⟨by linarith [(hb i).2], by linarith [(hb i).1]⟩, hc⟩

/-- The monomial `x^β` is the product `∏ⱼ xⱼ^{βⱼ}`. -/
theorem monoVec_eq_prod_X_simplicialRecip [Fintype ι] (β : ι → ℕ) :
    monoVec β = ∏ j, MvPolynomial.X (R := ℤ) j ^ β j := by
  rw [monoVec, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

/-- `x^{α₁ + ⋯ + α_t} = x^{α₁} ⋯ x^{α_t}`. -/
theorem monoVec_sum_simplicialRecip [Fintype ι] {t : ℕ} (α : Fin t → ι → ℕ) :
    monoVec (∑ i, α i) = ∏ i, monoVec (α i) := by
  simp only [monoVec_eq_prod_X_simplicialRecip, Finset.sum_apply]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ => Finset.prod_pow_eq_pow_sum _ _ _ |>.symm

/-- `x^{a + b} = x^a x^b`. -/
theorem monoVec_add_simplicialRecip [Fintype ι] (a b : ι → ℕ) :
    monoVec (a + b) = monoVec a * monoVec b := by
  simp only [monoVec_eq_prod_X_simplicialRecip, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- The substitution `x ↦ 1/x` sends the monomial `x^β` to `(x^β)⁻¹`. -/
theorem invVars_monoVec_simplicialRecip [Fintype ι] (β : ι → ℕ) :
    invVars (monoVec β) = (algebraMap _ (MvRatFunc ι) (monoVec β))⁻¹ := by
  simp only [monoVec_eq_prod_X_simplicialRecip, map_prod, map_pow, invVars, MvPolynomial.aeval_X,
    inv_pow, Finset.prod_inv_distrib]

/-- Every `β ∈ D_F` satisfies `β ≤ α₁ + ⋯ + α_t`. -/
theorem le_sum_of_mem_paraSet_simplicialRecip {t : ℕ} {α : Fin t → ι → ℕ} {β : ι → ℕ}
    (hβ : β ∈ paraSet α) : β ≤ ∑ i, α i := by
  obtain ⟨b, hb, hβ⟩ := hβ
  exact (le_sum_and_castQ_sum_sub (fun i => (hb i).2.le) hβ).1

/-- The substitution `x ↦ 1/x` sends `Q = ∏ᵢ (1 - x^{αᵢ})` to `(-1)^t (x^A)⁻¹ Q`, where
`A = α₁ + ⋯ + α_t`. -/
theorem invVars_prod_one_sub_monoVec_simplicialRecip [Fintype ι] {t : ℕ} (α : Fin t → ι → ℕ) :
    invVars (∏ i, (1 - monoVec (α i))) = (-1) ^ t *
      (algebraMap _ (MvRatFunc ι) (monoVec (∑ i, α i)))⁻¹ *
        algebraMap _ (MvRatFunc ι) (∏ i, (1 - monoVec (α i))) := by
  set m : (ι → ℕ) → MvRatFunc ι := fun β => algebraMap _ (MvRatFunc ι) (monoVec β)
  have hm : ∀ β, algebraMap _ (MvRatFunc ι) (monoVec β) = m β := fun _ => rfl
  have hm0 : ∀ β, m β ≠ 0 := fun β =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by simp [monoVec])
  have key : ∀ i, 1 - (m (α i))⁻¹ = -1 * (m (α i))⁻¹ * (1 - m (α i)) := fun i => by
    field_simp [hm0 (α i)]
    ring
  simp only [map_prod, map_sub, map_one, invVars_monoVec_simplicialRecip, hm,
    monoVec_sum_simplicialRecip]
  rw [Finset.prod_congr rfl fun i _ => key i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_inv_distrib]

/-- Lemma 4.5.12 on polynomials: `P(1/x) = (x^A)⁻¹ P̄`, where `P = ∑_{β ∈ D_F} x^β`,
`P̄ = ∑_{β ∈ D̄_F} x^β` and `A = α₁ + ⋯ + α_t`. -/
theorem invVars_sum_paraSet_monoVec_simplicialRecip [Fintype ι] {t : ℕ} (α : Fin t → ι → ℕ)
    (hD : (paraSet α).Finite) (hDbar : (paraSetBar α).Finite) :
    invVars (∑ β ∈ hD.toFinset, monoVec β) =
      (algebraMap _ (MvRatFunc ι) (monoVec (∑ i, α i)))⁻¹ *
        algebraMap _ (MvRatFunc ι) (∑ β ∈ hDbar.toFinset, monoVec β) := by
  classical
  set m : (ι → ℕ) → MvRatFunc ι := fun β => algebraMap _ (MvRatFunc ι) (monoVec β)
  have hm : ∀ β, algebraMap _ (MvRatFunc ι) (monoVec β) = m β := fun _ => rfl
  have hm0 : ∀ β, m β ≠ 0 := fun β =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by simp [monoVec])
  set A := ∑ i, α i
  have hleA : ∀ β ∈ hD.toFinset, β ≤ A := fun β hβ =>
    le_sum_of_mem_paraSet_simplicialRecip ((Set.Finite.mem_toFinset hD).mp hβ)
  rw [hm, eq_inv_mul_iff_mul_eq₀ (hm0 A)]
  simp only [map_sum, Finset.mul_sum, invVars_monoVec_simplicialRecip, hm]
  have himg : hDbar.toFinset = hD.toFinset.image (fun β => A - β) := by
    ext γ
    simp [A, paraSetBar_eq_image_sub α]
  rw [himg, Finset.sum_image]
  · refine Finset.sum_congr rfl fun β hβ => ?_
    have hA : m A = m (A - β) * m β := by
      simp only [← hm, ← map_mul, ← monoVec_add_simplicialRecip,
        tsub_add_cancel_of_le (hleA β hβ)]
    rw [hA]
    field_simp [hm0 β]
  · intro β hβ β' hβ' hββ'
    rw [← tsub_tsub_cancel_of_le (hleA β hβ), ← tsub_tsub_cancel_of_le (hleA β' hβ')]
    exact congrArg _ hββ'

/-- Lemma 4.5.13: for a simplicial monoid `F` with `t` quasigenerators,
`F̄(x) = (-1)^t F(1/x)` as rational functions. -/
@[enumerative_combinatorics "lem_4_5_13"]
theorem simplicialInterior_ratFunc_eq [Finite ι] {F : Set (ι → ℕ)} {t : ℕ} {α : Fin t → ι → ℕ}
    (h : IsQuasigenerators F α) {N D N' D' : MvPolynomial ι ℤ} (hF : IsPresentation (setGF F) N D)
    (hF' : IsPresentation (setGF (simplicialInterior α)) N' D') :
    algebraMap _ (MvRatFunc ι) N' / algebraMap _ (MvRatFunc ι) D' =
      (-1) ^ t * (invVars N / invVars D) := by
  classical
  have := Fintype.ofFinite ι
  -- `IsPresentation.ratFunc_eq` carries an unused `PartialOrder` hypothesis; any order serves.
  let : PartialOrder ι := PartialOrder.lift _ (Fintype.equivFin ι).injective
  obtain ⟨hD, hDbar⟩ := paraSet_finite_and_paraSetBar_finite α
  set m : (ι → ℕ) → MvRatFunc ι := fun β => algebraMap _ (MvRatFunc ι) (monoVec β)
  have hm0 : ∀ β, m β ≠ 0 := fun β =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by simp [monoVec])
  -- Step 1: the presentations `(P, Q)` of `F(x)` and `(P̄, Q)` of `F̄(x)`.
  set P : MvPolynomial ι ℤ := ∑ β ∈ hD.toFinset, monoVec β
  set Pbar : MvPolynomial ι ℤ := ∑ β ∈ hDbar.toFinset, monoVec β
  set Q : MvPolynomial ι ℤ := ∏ i, (1 - monoVec (α i))
  have hα0 : ∀ i, α i ≠ 0 := fun i hi => h.1.ne_zero i (by simp [hi])
  have hQ : MvPolynomial.constantCoeff Q = 1 := by
    simp only [Q, map_prod, map_sub, map_one, monoVec, MvPolynomial.constantCoeff_monomial]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [if_neg, sub_zero]
    intro h0
    exact hα0 i (by simpa using congrArg (⇑) h0)
  have hcoeQ : (Q : MvPowerSeries ι ℤ) = ∏ i, (1 - (monoVec (α i) : MvPowerSeries ι ℤ)) := by
    change MvPolynomial.coeToMvPowerSeries.ringHom Q = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_one]
    rfl
  have hP : IsPresentation (setGF F) P Q :=
    ⟨hQ, by rw [hcoeQ, setGF_mul_prod_one_sub_monoVec h,
      setGF_eq_coe_sum_monoVec hD]⟩
  have hPbar : IsPresentation (setGF (simplicialInterior α)) Pbar Q :=
    ⟨hQ, by rw [hcoeQ, setGF_simplicialInterior_mul_prod_one_sub_monoVec h,
      setGF_eq_coe_sum_monoVec hDbar]⟩
  rw [hF'.ratFunc_eq hPbar, hF.invVars_div_eq hP]
  set A := ∑ i, α i
  have hQinv : invVars Q = (-1) ^ t * (m A)⁻¹ * algebraMap _ (MvRatFunc ι) Q :=
    invVars_prod_one_sub_monoVec_simplicialRecip α
  have hPinv : invVars P = (m A)⁻¹ * algebraMap _ (MvRatFunc ι) Pbar :=
    invVars_sum_paraSet_monoVec_simplicialRecip α hD hDbar
  -- Step 5: cancel `(-1)^t (x^A)⁻¹`.
  have hQ0 : algebraMap _ (MvRatFunc ι) Q ≠ 0 := hP.algebraMap_den_ne_zero
  have hs0 : ((-1 : MvRatFunc ι) ^ t) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [hQinv, hPinv, eq_comm, mul_div_assoc',
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hs0 (inv_ne_zero (hm0 A))) hQ0) hQ0]
  ring

/-- The generating function of a simplicial monoid is a rational function: it has a
presentation (Corollary 4.5.8 with `D_F` finite). -/
@[enumerative_combinatorics "lem_4_5_p554_presentation_exists"]
theorem exists_isPresentation_setGF_of_isQuasigenerators [Finite ι] {F : Set (ι → ℕ)} {t : ℕ}
    {α : Fin t → ι → ℕ} (h : IsQuasigenerators F α) :
    (∃ N D, IsPresentation (setGF F) N D) ∧
      ∃ N D, IsPresentation (setGF (simplicialInterior α)) N D := by
  classical
  have := Fintype.ofFinite ι
  have hne : ∀ i, Finsupp.equivFunOnFinite.symm (α i) ≠ 0 := by
    intro i h0
    apply h.1.ne_zero i
    funext j
    simpa [castQ] using congrArg (fun f : ι →₀ ℕ => f j) h0
  have hD : MvPolynomial.constantCoeff (∏ i, (1 - monoVec (α i)) : MvPolynomial ι ℤ) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [map_sub, map_one, monoVec, MvPolynomial.constantCoeff_monomial, if_neg (hne i), sub_zero]
  have hcoe : ((∏ i, (1 - monoVec (α i)) : MvPolynomial ι ℤ) : MvPowerSeries ι ℤ) =
      ∏ i, (1 - (monoVec (α i) : MvPowerSeries ι ℤ)) := by
    have hc : ∀ p : MvPolynomial ι ℤ,
        (p : MvPowerSeries ι ℤ) = MvPolynomial.coeToMvPowerSeries.ringHom p := fun _ => rfl
    simp only [hc, map_prod, map_sub, map_one]
  obtain ⟨hfin, hfin'⟩ := paraSet_finite_and_paraSetBar_finite α
  refine ⟨⟨∑ γ ∈ hfin.toFinset, monoVec γ, _, hD, ?_⟩,
    ⟨∑ γ ∈ hfin'.toFinset, monoVec γ, _, hD, ?_⟩⟩
  · rw [hcoe, setGF_mul_prod_one_sub_monoVec h, setGF_eq_coe_sum_monoVec hfin]
  · rw [hcoe, setGF_simplicialInterior_mul_prod_one_sub_monoVec h,
      setGF_eq_coe_sum_monoVec hfin']

/-- A simplicial monoid with quasigenerators exists in every dimension: the unit vectors are
quasigenerators of `ℕ^ι` (a witness for the hypotheses of Lemmas 4.5.7-4.5.13). -/
@[enumerative_combinatorics "lem_4_5_p553_quasigen_witness"]
theorem isQuasigenerators_univ_single [Fintype ι] [DecidableEq ι] :
    IsQuasigenerators (Set.univ : Set (ι → ℕ))
      (fun i : Fin (Fintype.card ι) => Pi.single ((Fintype.equivFin ι).symm i) 1) := by
  set e := Fintype.equivFin ι
  refine ⟨?_, ?_⟩
  · have hv : (fun i : Fin (Fintype.card ι) => castQ (Pi.single (e.symm i) 1 : ι → ℕ)) =
        Pi.basisFun ℚ ι ∘ e.symm := by
      funext i j
      simp [castQ, Pi.single_apply]
    rw [hv]
    exact (Pi.basisFun ℚ ι).linearIndependent.comp _ e.symm.injective
  · ext γ
    simp only [Set.mem_univ, true_iff]
    refine ⟨1, one_pos, fun i => γ (e.symm i), ?_⟩
    rw [one_smul]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Fintype.sum_equiv e.symm _ (fun y => if j = y then γ y else 0) (fun _ => rfl)]
    simp

end EnumerativeCombinatorics
