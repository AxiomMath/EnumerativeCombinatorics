/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Polyhedral.MinimalSupport
public import EnumerativeCombinatorics.Polyhedral.SimplicialMonoid
public import EnumerativeCombinatorics.Polyhedral.DenominatorLowestTerms

/-!
# Completely fundamental elements and rationality

Section 4.5 of Stanley, *Enumerative Combinatorics* Vol. 1, pp. 555-557: the descriptions of the
completely fundamental elements `CF(E)` of the monoid `E` of `ℕ`-solutions of `Φα = 0`
(Proposition 4.5.10), their finiteness and span, the irreducibility of `1 - x^γ` for a primitive
`γ`, and Theorem 4.5.11: `E(x)` and `Ē(x)` are rational functions whose denominator in lowest
terms is `D(x) = ∏_{β ∈ CF(E)} (1 - x^β)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable {ι κ : Type*} [Fintype ι]

/-- An element of `CF(E)` has minimal support among the nonzero elements of `E`. -/
theorem not_vecSupp_ssubset_of_mem_cfSet_solMonoid {Φ : Matrix κ ι ℤ} {β : ι → ℕ}
    (hβ : β ∈ cfSet (solMonoid Φ : Set (ι → ℕ))) :
    ∀ α ∈ solMonoid Φ, α ≠ 0 → ¬vecSupp α ⊂ vecSupp β := by
  obtain ⟨hβE, -, hcf⟩ := hβ
  intro α hα hα0 hss
  have hle : α ≤ (1 + ∑ i, α i) • β := by
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi : α i = 0
    · simp [hi]
    · have hβi : β i ≠ 0 := hss.subset hi
      have : α i ≤ ∑ j, α j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
      nlinarith [Nat.pos_of_ne_zero hβi]
  obtain ⟨k, -, hαk, -⟩ := hcf _ (by omega) α hα _
    (tsub_mem_solMonoid hα (AddSubmonoid.nsmul_mem _ hβE _) hle)
    (add_tsub_cancel_of_le hle).symm
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hα0 (by simpa using hαk)
  exact hss.ne (hαk ▸ vecSupp_nsmul hk0 β)

/-- A nonzero `β ∈ E` of minimal support that is not of the form `nβ'` with `n > 1`, `β' ∈ E`, is
completely fundamental. -/
theorem mem_cfSet_solMonoid_of_minimal {Φ : Matrix κ ι ℤ} {β : ι → ℕ} (hβE : β ∈ solMonoid Φ)
    (hβ0 : β ≠ 0) (hmin : ∀ α ∈ solMonoid Φ, α ≠ 0 → ¬vecSupp α ⊂ vecSupp β)
    (hprim : ∀ n : ℕ, 1 < n → ∀ β' ∈ solMonoid Φ, β ≠ n • β') :
    β ∈ cfSet (solMonoid Φ : Set (ι → ℕ)) := by
  refine ⟨hβE, hβ0, fun n hn α hα α' hα' hsum => ?_⟩
  by_cases hα0 : α = 0
  · subst hα0
    exact ⟨0, Nat.zero_le _, by simp, by simpa using hsum.symm⟩
  have hsub : vecSupp α ⊆ vecSupp β := by
    intro i hi
    rw [← vecSupp_nsmul hn.ne' β, hsum]
    simp only [vecSupp, Set.mem_ofPred_eq, Pi.add_apply] at hi ⊢
    omega
  obtain ⟨q, -, rfl⟩ := eq_nsmul_of_vecSupp_subset hβE hmin hprim hα hα0 hsub
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hβ0
  have hl' := congr_fun hsum l
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply] at hl' hl
  have hqn : q ≤ n := by
    by_contra! h
    have : n * β l < q * β l := Nat.mul_lt_mul_of_pos_right h (Nat.pos_of_ne_zero hl)
    omega
  refine ⟨q, hqn, rfl, ?_⟩
  ext i
  have := congr_fun hsum i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this ⊢
  rw [Nat.sub_mul]
  omega

/-- Proposition 4.5.10, (i) = (iv): `CF(E)` is the set of nonzero `β ∈ E` of minimal support
(among the nonzero elements of `E`) that are not of the form `nβ'` with `n > 1`, `β' ∈ E`. -/
@[enumerative_combinatorics "prop_4_5_10a"]
theorem cfSet_solMonoid_eq_minimal_support (Φ : Matrix κ ι ℤ) :
    cfSet (solMonoid Φ : Set (ι → ℕ)) =
      {β | β ∈ solMonoid Φ ∧ β ≠ 0 ∧ (∀ α ∈ solMonoid Φ, α ≠ 0 → ¬vecSupp α ⊂ vecSupp β) ∧
        ∀ n : ℕ, 1 < n → ∀ β' ∈ solMonoid Φ, β ≠ n • β'} := by
  ext β
  exact ⟨fun hβ => ⟨hβ.1, hβ.2.1, not_vecSupp_ssubset_of_mem_cfSet_solMonoid hβ,
    fun n hn β' _ => ne_smul_of_mem_cfSet_solMonoid hβ n hn β'⟩,
    fun ⟨hβE, hβ0, hmin, hprim⟩ => mem_cfSet_solMonoid_of_minimal hβE hβ0 hmin hprim⟩

/-- A rational form of minimality of support: if `β ∈ E` has minimal support among the nonzero
elements of `E`, then a vector `w ∈ C` supported in `supp β` and vanishing somewhere on `supp β`
is `0`. -/
theorem eq_zero_of_mem_solCone_of_minimal {Φ : Matrix κ ι ℤ} {β : ι → ℕ}
    (hmin : ∀ α ∈ solMonoid Φ, α ≠ 0 → ¬vecSupp α ⊂ vecSupp β) {w : ι → ℚ}
    (hw : w ∈ solCone Φ) (hsub : ∀ i, β i = 0 → w i = 0) {i₀ : ι} (hi₀ : β i₀ ≠ 0)
    (hwi₀ : w i₀ = 0) : w = 0 := by
  obtain ⟨k, hk, α, hα⟩ := exists_castQ_eq_nsmul hw.1
  have hk' : (k : ℚ) ≠ 0 := by positivity
  have hαw : ∀ i, α i = 0 ↔ w i = 0 := by
    intro i
    have := congrFun hα i
    simp only [castQ, Pi.smul_apply, smul_eq_mul] at this
    rw [← Nat.cast_eq_zero (R := ℚ), this, mul_eq_zero, or_iff_right hk']
  have hαE : α ∈ solMonoid Φ := by
    rw [mem_solMonoid_iff_castQ_mem_solCone, hα]
    exact (solCone Φ).smul_mem (by positivity) hw
  by_contra hne
  have hα0 : α ≠ 0 := fun h => hne (funext fun i => (hαw i).1 (by simp [h]))
  apply hmin α hαE hα0
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun i hi hβ => hi ((hαw i).2 (hsub i hβ)), fun h => ?_⟩
  have : i₀ ∈ vecSupp α := by
    rw [h]
    exact hi₀
  exact this ((hαw i₀).2 hwi₀)

/-- The ray spanned by a nonzero vector has dimension `1`. -/
theorem coneDim_hull_singleton {V : Type*} [AddCommGroup V] [Module ℚ V] {u : V}
    (hu : u ≠ 0) : coneDim (PointedCone.hull ℚ {u}) = 1 := by
  rw [coneDim, PointedCone.hull, Submodule.span_span_of_tower]
  exact finrank_span_singleton hu

/-- A nonzero `β ∈ E` of minimal support spans an extreme ray of `C`. -/
theorem isExtremeRay_hull_singleton_castQ {Φ : Matrix κ ι ℤ} {β : ι → ℕ} (hβ : β ∈ solMonoid Φ)
    (hβ0 : β ≠ 0) (hmin : ∀ α ∈ solMonoid Φ, α ≠ 0 → ¬vecSupp α ⊂ vecSupp β) :
    IsExtremeRay (solCone Φ) (PointedCone.hull ℚ {castQ β}) := by
  classical
  have hb : castQ β ∈ solCone Φ := mem_solMonoid_iff_castQ_mem_solCone.1 hβ
  have hb0 : castQ β ≠ 0 := castQ_ne_zero hβ0
  refine ⟨⟨Submodule.span_le.2 (Set.singleton_subset_iff.2 hb), ?_⟩,
    coneDim_hull_singleton hb0⟩
  intro x y a hx hy ha hxy
  obtain ⟨t, -, hty⟩ := (mem_hull_singleton_iff _ _).1 hxy
  have hxS : ∀ i, β i = 0 → x i = 0 := by
    intro i hi
    have h1 := congrFun hty.symm i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, castQ, hi, Nat.cast_zero,
      mul_zero] at h1
    have := hx.1 i
    have := hy.1 i
    nlinarith
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_mem _
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx0
  obtain ⟨i₀, hi₀T, hmin'⟩ := (Finset.univ.filter (fun i => x i ≠ 0)).exists_min_image
    (fun i => castQ β i / x i) ⟨j, by simp [hj]⟩
  have hxi₀ : x i₀ ≠ 0 := (Finset.mem_filter.1 hi₀T).2
  have hβi₀ : β i₀ ≠ 0 := fun h => hxi₀ (hxS i₀ h)
  have hxpos : 0 < x i₀ := lt_of_le_of_ne (hx.1 i₀) (Ne.symm hxi₀)
  set r := castQ β i₀ / x i₀ with hr_def
  have hr : 0 < r := div_pos (by simp only [castQ]; positivity) hxpos
  have hw : castQ β - r • x ∈ solCone Φ := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hxi : x i = 0
      · rw [hxi, mul_zero, sub_zero]
        exact hb.1 i
      · have h1 := hmin' i (by simp [hxi])
        have hxp : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hxi)
        rw [le_div_iff₀ hxp] at h1
        linarith
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hb.2, hx.2, smul_zero, sub_zero]
  have hw0 := eq_zero_of_mem_solCone_of_minimal hmin hw
    (fun i hi => by simp [castQ, hi, hxS i hi]) hβi₀
    (by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hr_def]
      field_simp
      ring)
  rw [sub_eq_zero] at hw0
  exact (mem_hull_singleton_iff _ _).2 ⟨r⁻¹, inv_nonneg.2 hr.le,
    by rw [hw0, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩

/-- A nonzero `β ∈ E` lying on an extreme ray of `C` has minimal support among the nonzero
elements of `E`. -/
theorem not_vecSupp_ssubset_of_isExtremeRay {Φ : Matrix κ ι ℤ} {β : ι → ℕ}
    (hβ : β ∈ solMonoid Φ) (hβ0 : β ≠ 0) {R : PointedCone ℚ (ι → ℚ)}
    (hR : IsExtremeRay (solCone Φ) R) (hbR : castQ β ∈ R) :
    ∀ α ∈ solMonoid Φ, α ≠ 0 → ¬vecSupp α ⊂ vecSupp β := by
  intro α hα hα0 hss
  have hb := mem_solMonoid_iff_castQ_mem_solCone.1 hβ
  have ha := mem_solMonoid_iff_castQ_mem_solCone.1 hα
  set n : ℕ := 1 + ∑ i, α i with hn
  have hle : ∀ i, (α i : ℚ) ≤ n * β i := by
    intro i
    by_cases h : α i = 0
    · rw [h, Nat.cast_zero]
      positivity
    · have hβi : β i ≠ 0 := hss.1 h
      have h1 : α i ≤ ∑ j, α j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
      have h2 : n ≤ n * β i := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hβi)
      have : α i ≤ n * β i := by omega
      exact_mod_cast this
  have hv : (n : ℚ) • castQ β - castQ α ∈ solCone Φ := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, castQ]
      linarith [hle i]
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hb.2, ha.2, smul_zero, sub_zero]
  have haR : castQ α ∈ R := hR.1.mem_of_smul_add_mem ha hv one_pos
    (by rw [one_smul, add_sub_cancel]; exact R.smul_mem (by positivity) hbR)
  have hb0 : castQ β ≠ 0 := castQ_ne_zero hβ0
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨castQ β, Submodule.subset_span hbR⟩ : Submodule.span ℚ (R : Set (ι → ℚ)))
    (by simpa using hb0)).1 hR.2 ⟨castQ α, Submodule.subset_span haR⟩
  have hs' : s • castQ β = castQ α := congrArg Subtype.val hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hs'
    exact castQ_ne_zero hα0 hs'.symm
  apply hss.2
  intro i hi hαi
  have := congrFun hs' i
  simp only [Pi.smul_apply, smul_eq_mul, castQ, hαi, Nat.cast_zero, mul_eq_zero, hs0,
    false_or, Nat.cast_eq_zero] at this
  exact hi this

/-- Proposition 4.5.10, (i) = (iii): `CF(E)` is the set of `β ∈ E` lying on an extreme ray of the
solution cone `C` that are not of the form `nβ'` with `n > 1`, `β' ∈ E`. -/
@[enumerative_combinatorics "prop_4_5_10b"]
theorem cfSet_solMonoid_eq_extremeRay (Φ : Matrix κ ι ℤ) :
    cfSet (solMonoid Φ : Set (ι → ℕ)) =
      {β | β ∈ solMonoid Φ ∧ (∃ R, IsExtremeRay (solCone Φ) R ∧ castQ β ∈ R) ∧
        ∀ n : ℕ, 1 < n → ∀ β' ∈ solMonoid Φ, β ≠ n • β'} := by
  rw [cfSet_solMonoid_eq_minimal_support]
  ext β
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hβ, hβ0, hmin, hmul⟩
    exact ⟨hβ, ⟨_, isExtremeRay_hull_singleton_castQ hβ hβ0 hmin,
      Submodule.subset_span (Set.mem_singleton _)⟩, hmul⟩
  · rintro ⟨hβ, ⟨R, hR, hbR⟩, hmul⟩
    have hβ0 : β ≠ 0 := by
      rintro rfl
      exact hmul 2 one_lt_two 0 (zero_mem _) (by simp)
    exact ⟨hβ, hβ0, not_vecSupp_ssubset_of_isExtremeRay hβ hβ0 hR hbR, hmul⟩

/-- In a simplicial cone `hull S` inside `C`, a completely fundamental lattice point has at most
one nonzero coordinate with respect to the linearly independent generators `S`. -/
theorem eq_zero_of_mem_cfSet_latticePts_hull {Φ : Matrix κ ι ℤ} {S : Set (ι → ℚ)}
    (hS : S.Finite) (hσC : PointedCone.hull ℚ S ≤ solCone Φ)
    (hli : LinearIndepOn ℚ id (hS.toFinset : Set (ι → ℚ))) {β : ι → ℕ}
    (hβ : β ∈ cfSet (latticePts (PointedCone.hull ℚ S))) {c : (ι → ℚ) → {c : ℚ // 0 ≤ c}}
    (hc : ∑ a ∈ hS.toFinset, (c a : ℚ) • a = castQ β) {s₁ : ι → ℚ} (hs₁ : s₁ ∈ hS.toFinset)
    (hc₁ : (0 : ℚ) < c s₁) {s₂ : ι → ℚ} (hs₂ : s₂ ∈ hS.toFinset) (hne : s₂ ≠ s₁) :
    c s₂ = 0 := by
  obtain ⟨-, -, hcf⟩ := hβ
  by_contra hc₂
  have hc₂' : (c s₂ : ℚ) ≠ 0 := fun h => hc₂ (Subtype.ext h)
  have hs₁σ : s₁ ∈ PointedCone.hull ℚ S := Submodule.subset_span (hS.mem_toFinset.1 hs₁)
  obtain ⟨p, hp, ξ, hξ⟩ := exists_castQ_eq_nsmul (hσC hs₁σ).1
  have hξσ : ξ ∈ latticePts (PointedCone.hull ℚ S) := by
    change castQ ξ ∈ PointedCone.hull ℚ S
    rw [hξ]
    exact Submodule.smul_mem _ ⟨(p : ℚ), by positivity⟩ hs₁σ
  set n : ℕ := ⌈(p : ℚ) / c s₁⌉₊ + 1 with hn
  have hpn : (p : ℚ) ≤ n * c s₁ := by
    have h1 : (p : ℚ) / c s₁ ≤ n := by
      rw [hn]
      push_cast
      linarith [Nat.le_ceil ((p : ℚ) / c s₁)]
    rwa [div_le_iff₀ hc₁] at h1
  have hvsum : (n : ℚ) • castQ β - castQ ξ =
      ∑ a ∈ hS.toFinset, ((n : ℚ) * c a - if a = s₁ then (p : ℚ) else 0) • a := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hc, ite_smul,
      zero_smul, Finset.sum_ite_eq', hs₁, if_true, hξ]
  have hvσ : (n : ℚ) • castQ β - castQ ξ ∈ PointedCone.hull ℚ S := by
    rw [hvsum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hcoef : (0 : ℚ) ≤ (n : ℚ) * c a - if a = s₁ then (p : ℚ) else 0 := by
      split_ifs with h
      · subst h
        linarith
      · have := (c a).2
        simp only [sub_zero]
        positivity
    exact (PointedCone.hull ℚ S).smul_mem hcoef (Submodule.subset_span (hS.mem_toFinset.1 ha))
  have hle : ∀ i, ξ i ≤ n * β i := by
    intro i
    have := (hσC hvσ).1 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, castQ, sub_nonneg] at this
    exact_mod_cast this
  set α' : ι → ℕ := fun i => n * β i - ξ i
  have hα' : castQ α' = (n : ℚ) • castQ β - castQ ξ := by
    funext i
    simp [α', castQ, Nat.cast_sub (hle i)]
  have hα'σ : α' ∈ latticePts (PointedCone.hull ℚ S) := by
    change castQ α' ∈ PointedCone.hull ℚ S
    rw [hα']
    exact hvσ
  obtain ⟨k, -, hξk, -⟩ := hcf n (by omega) ξ hξσ α' hα'σ (by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, α']
    have := hle i
    omega)
  have hlin : ∑ a ∈ hS.toFinset, ((if a = s₁ then (p : ℚ) else 0) - k * c a) • a = 0 := by
    have hcast : castQ ξ = (k : ℚ) • castQ β := by rw [hξk, castQ_nsmul]
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hc, ite_smul,
      zero_smul, Finset.sum_ite_eq', hs₁, if_true, ← hξ, hcast, sub_self]
  have h₂ := (linearIndepOn_finset_iff.1 hli) _ hlin s₂ hs₂
  have h₁ := (linearIndepOn_finset_iff.1 hli) _ hlin s₁ hs₁
  simp only [hne, if_false, zero_sub, neg_eq_zero, mul_eq_zero, hc₂', or_false,
    Nat.cast_eq_zero] at h₂
  simp only [if_true, h₂, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_eq_zero] at h₁
  omega

/-- A completely fundamental lattice point of a member `σ` of a triangulation `Γ` of `C`, whose
`1`-dimensional members are the extreme rays of `C`, lies on an extreme ray of `C`. -/
theorem exists_isExtremeRay_of_mem_cfSet_latticePts {Φ : Matrix κ ι ℤ}
    {Γ : Finset (PointedCone ℚ (ι → ℚ))} (hΓ : IsTriangulation (solCone Φ) Γ)
    (hrays : ∀ R, R ∈ Γ ∧ coneDim R = 1 ↔ IsExtremeRay (solCone Φ) R)
    {σ : PointedCone ℚ (ι → ℚ)} (hσ : σ ∈ Γ) {β : ι → ℕ} (hβ : β ∈ cfSet (latticePts σ)) :
    ∃ R, IsExtremeRay (solCone Φ) R ∧ castQ β ∈ R := by
  classical
  have hb0 : castQ β ≠ 0 := castQ_ne_zero hβ.2.1
  have hσC := le_of_mem_triang hΓ hσ
  obtain ⟨S, hS, hli, rfl⟩ := hΓ.simplicial σ hσ
  have hliF : LinearIndepOn ℚ id (hS.toFinset : Set (ι → ℚ)) := by rwa [hS.coe_toFinset]
  have hbS : castQ β ∈ Submodule.span {c : ℚ // 0 ≤ c} (hS.toFinset : Set (ι → ℚ)) := by
    rw [hS.coe_toFinset]
    exact hβ.1
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hbS
  have hc' : ∑ a ∈ hS.toFinset, (c a : ℚ) • a = castQ β := hc
  obtain ⟨s₁, hs₁, hc₁⟩ : ∃ s₁ ∈ hS.toFinset, c s₁ ≠ 0 := by
    by_contra h
    push Not at h
    apply hb0
    rw [← hc']
    exact Finset.sum_eq_zero fun a ha => by simp [h a ha]
  have hc₁pos : (0 : ℚ) < c s₁ := lt_of_le_of_ne (c s₁).2 (fun h => hc₁ (Subtype.ext h.symm))
  have hbeq : castQ β = (c s₁ : ℚ) • s₁ := by
    rw [← hc']
    exact Finset.sum_eq_single_of_mem s₁ hs₁ fun a ha hne => by
      rw [eq_zero_of_mem_cfSet_latticePts_hull hS hσC hliF hβ hc' hs₁ hc₁pos ha hne]
      simp
  have hs₁0 : s₁ ≠ 0 := by
    rintro rfl
    rw [smul_zero] at hbeq
    exact hb0 hbeq
  have hface : (PointedCone.hull ℚ {s₁}).IsFaceOf (PointedCone.hull ℚ S) :=
    (isFaceOf_hull_iff hS hli).2 ⟨{s₁}, Set.singleton_subset_iff.2 (hS.mem_toFinset.1 hs₁), rfl⟩
  exact ⟨_, (hrays _).1 ⟨hΓ.face_mem _ hσ _ hface, coneDim_hull_singleton hs₁0⟩,
    (mem_hull_singleton_iff _ _).2 ⟨c s₁, (c s₁).2, hbeq⟩⟩

omit [Fintype ι] in
/-- A completely fundamental lattice point of a cone `σ` is not of the form `nβ'` with `n > 1`. -/
theorem ne_nsmul_of_mem_cfSet_latticePts {σ : PointedCone ℚ (ι → ℚ)} {β : ι → ℕ}
    (hβ : β ∈ cfSet (latticePts σ)) (n : ℕ) (hn : 1 < n) (β' : ι → ℕ) : β ≠ n • β' := by
  obtain ⟨hβσ, hβ0, hcf⟩ := hβ
  intro hββ'
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have hcast : castQ β = (n : ℚ) • castQ β' := by rw [hββ', castQ_nsmul]
  have hβ'σ : β' ∈ latticePts σ := by
    change castQ β' ∈ σ
    have : castQ β' = ((n : ℚ)⁻¹) • castQ β := by
      rw [hcast, smul_smul, inv_mul_cancel₀ hn', one_smul]
    rw [this]
    exact σ.smul_mem (by positivity) hβσ
  have hβ''σ : (n - 1) • β' ∈ latticePts σ := by
    change castQ ((n - 1) • β') ∈ σ
    rw [castQ_nsmul]
    exact σ.smul_mem (by positivity) hβ'σ
  obtain ⟨i, hi, h1, -⟩ := hcf 1 one_pos β' hβ'σ ((n - 1) • β') hβ''σ (by
    rw [one_smul, hββ']
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    simp only [Nat.add_sub_cancel]
    ring)
  interval_cases i
  · apply hβ0
    rw [hββ', h1, zero_smul, smul_zero]
  · apply hβ0
    rw [one_smul] at h1
    funext j
    have := congrFun hββ' j
    rw [← h1] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [Pi.zero_apply, ← h1]
    nlinarith [Nat.zero_le (β' j)]

/-- Proposition 4.5.10, (i) = (ii): for a triangulation `Γ` of the solution cone `C` whose
extreme rays are those of `C`, `CF(E) = ⋃_{σ ∈ Γ} CF(E_σ)`. -/
@[enumerative_combinatorics "prop_4_5_10c"]
theorem cfSet_solMonoid_eq_iUnion (Φ : Matrix κ ι ℤ) {Γ : Finset (PointedCone ℚ (ι → ℚ))}
    (hΓ : IsTriangulation (solCone Φ) Γ)
    (hrays : ∀ R, R ∈ Γ ∧ coneDim R = 1 ↔ IsExtremeRay (solCone Φ) R) :
    cfSet (solMonoid Φ : Set (ι → ℕ)) = ⋃ σ ∈ Γ, cfSet (latticePts σ) := by
  have hEσ : ∀ σ ∈ Γ, latticePts σ ⊆ solMonoid Φ := fun σ hσ α hα =>
    mem_solMonoid_iff_castQ_mem_solCone.2 (le_of_mem_triang hΓ hσ hα)
  ext β
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨hβ, hβ0, hcf⟩
    have hb : castQ β ∈ (solCone Φ : Set (ι → ℚ)) := mem_solMonoid_iff_castQ_mem_solCone.1 hβ
    rw [← hΓ.cover, Set.mem_iUnion₂] at hb
    obtain ⟨σ, hσ, hbσ⟩ := hb
    exact ⟨σ, hσ, hbσ, hβ0, fun n hn α hα α' hα' h =>
      hcf n hn α (hEσ σ hσ hα) α' (hEσ σ hσ hα') h⟩
  rintro ⟨σ, hσ, hβ⟩
  rw [cfSet_solMonoid_eq_extremeRay]
  exact ⟨hEσ σ hσ hβ.1, exists_isExtremeRay_of_mem_cfSet_latticePts hΓ hrays hσ hβ,
    fun n hn β' _ => ne_nsmul_of_mem_cfSet_latticePts hβ n hn β'⟩

/-- `CF(E)` is finite (p. 556). -/
@[enumerative_combinatorics "lem_4_5_p556_cf_finite"]
theorem cfSet_solMonoid_finite (Φ : Matrix κ ι ℤ) :
    (cfSet (solMonoid Φ : Set (ι → ℕ))).Finite := by
  refine Set.Finite.of_finite_image (f := vecSupp) (Set.toFinite _) ?_
  intro β hβ β' hβ' heq
  rw [cfSet_solMonoid_eq_minimal_support] at hβ hβ'
  obtain ⟨hβE, -, hmin, hprim⟩ := hβ
  obtain ⟨hβ'E, hβ'0, -, hprim'⟩ := hβ'
  obtain ⟨q, hq, rfl⟩ :=
    eq_nsmul_of_vecSupp_subset hβE hmin hprim hβ'E hβ'0 heq.symm.subset
  rcases Nat.lt_or_ge 1 q with h | h
  · exact absurd rfl (hprim' q h β hβE)
  · obtain rfl : q = 1 := by omega
    simp

/-- From a nonzero `v ∈ C` one can subtract a nonnegative multiple of `β̂` for some `β ∈ CF(E)` and
stay in `C` with strictly smaller support. -/
theorem exists_mem_cfSet_sub_smul_mem_solCone {Φ : Matrix κ ι ℤ} {v : ι → ℚ}
    (hv : v ∈ solCone Φ) (hv0 : v ≠ 0) :
    ∃ β ∈ cfSet (solMonoid Φ : Set (ι → ℕ)), ∃ r : ℚ, v - r • castQ β ∈ solCone Φ ∧
      {i | (v - r • castQ β) i ≠ 0} ⊂ {i | v i ≠ 0} := by
  classical
  obtain ⟨m, hm, ξ, hξ⟩ := exists_castQ_eq_nsmul hv.1
  have hξE : ξ ∈ solMonoid Φ := mem_solMonoid_iff_castQ_mem_solCone.mpr <| by
    rw [hξ]
    exact (solCone Φ).smul_mem (by positivity) hv
  have hsuppξ : vecSupp ξ = {i | v i ≠ 0} := by
    ext i
    have := congr_fun hξ i
    simp only [castQ, Pi.smul_apply, smul_eq_mul] at this
    simp only [vecSupp, Set.mem_ofPred_eq]
    rw [← Nat.cast_ne_zero (R := ℚ), this]
    simp [hm.ne']
  have hξ0 : ξ ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    intro h
    have : i ∈ vecSupp ξ := by rwa [hsuppξ]
    simp [vecSupp, h] at this
  obtain ⟨β, ⟨hβE, hβ0, hmin, hprim⟩, hβsub⟩ := exists_minimal_vecSupp_subset hξE hξ0
  have hβC := mem_solMonoid_iff_castQ_mem_solCone.mp hβE
  have hne : (Finset.univ.filter fun l => β l ≠ 0).Nonempty := by
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hβ0
    exact ⟨l, by simpa using hl⟩
  obtain ⟨i₀, hi₀, hmin₀⟩ := Finset.exists_min_image _ (fun l => v l / β l) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hmin₀
  have hvβ : ∀ i, β i ≠ 0 → v i ≠ 0 := fun i hi => by
    have := hβsub hi
    rwa [hsuppξ] at this
  have hr : ∀ i, v i₀ / β i₀ * β i ≤ v i := by
    intro i
    by_cases hi : β i = 0
    · simpa [hi] using hv.1 i
    · exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi))).mp (hmin₀ i hi)
  refine ⟨β, mem_cfSet_solMonoid_of_minimal hβE hβ0 hmin hprim, v i₀ / β i₀,
    ⟨fun i => ?_, ?_⟩, ?_⟩
  · simp only [castQ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hr i]
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv.2, hβC.2, smul_zero, sub_zero]
  rw [Set.ssubset_iff_of_subset]
  · refine ⟨i₀, hvβ i₀ hi₀, ?_⟩
    have : (β i₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi₀
    simp only [Set.mem_ofPred_eq, not_not, castQ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · intro i hi
    simp only [Set.mem_ofPred_eq] at hi ⊢
    intro hvi
    apply hi
    have : β i = 0 := by
      by_contra h
      exact hvβ i h hvi
    simp [castQ, hvi, this]

/-- Every `v ∈ C` lies in the span of `CF(E)`. -/
theorem mem_span_cfSet_solMonoid_of_mem_solCone {Φ : Matrix κ ι ℤ} {v : ι → ℚ}
    (hv : v ∈ solCone Φ) :
    v ∈ Submodule.span ℚ (castQ '' cfSet (solMonoid Φ : Set (ι → ℕ))) := by
  suffices h : ∀ k, ∀ v ∈ solCone Φ, {i | v i ≠ 0}.ncard = k →
      v ∈ Submodule.span ℚ (castQ '' cfSet (solMonoid Φ : Set (ι → ℕ))) from h _ v hv rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro v hv hk
  by_cases hv0 : v = 0
  · simp [hv0]
  obtain ⟨β, hβ, r, hC, hss⟩ := exists_mem_cfSet_sub_smul_mem_solCone hv hv0
  rw [← sub_add_cancel v (r • castQ β)]
  exact add_mem (ih _ (hk ▸ Set.ncard_lt_ncard hss (Set.toFinite _)) _ hC rfl)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, hβ, rfl⟩))

/-- `CF(E)` spans the same space as the solution cone `C`, so `d = dim ⟨CF(E)⟩` (pp. 556,
568). -/
@[enumerative_combinatorics "lem_4_5_p556_dim_span_cf"]
theorem span_cfSet_solMonoid (Φ : Matrix κ ι ℤ) :
    Submodule.span ℚ (castQ '' cfSet (solMonoid Φ : Set (ι → ℕ))) =
      Submodule.span ℚ (solCone Φ : Set (ι → ℚ)) := by
  refine le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_le.2 fun _ hv => mem_span_cfSet_solMonoid_of_mem_solCone hv)
  rintro _ ⟨β, hβ, rfl⟩
  exact Submodule.subset_span (mem_solMonoid_iff_castQ_mem_solCone.mp hβ.1)

/-- If `1 - x^γ = XY` with both factors having a nonzero constant term, then every exponent `e` of
`X` satisfies `γⱼ e = eⱼ γ`, and `γⱼ ∣ eⱼ` when `γ` is not of the form `nγ'` with `n > 1`. -/
theorem mul_apply_eq_and_dvd_of_one_sub_monoVec_eq_mul {γ : ι → ℕ}
    (hγ : ∀ n : ℕ, 1 < n → ∀ γ' : ι → ℕ, γ ≠ n • γ') {j : ι} (hj : γ j ≠ 0)
    {X Y : MvPolynomial ι ℤ} (h : 1 - monoVec γ = X * Y) (hX : (0 : ι →₀ ℕ) ∈ X.support)
    (hY : (0 : ι →₀ ℕ) ∈ Y.support) {e : ι →₀ ℕ} (he : e ∈ X.support) :
    (∀ i, γ j * e i = γ i * e j) ∧ γ j ∣ e j := by
  classical
  let π : ι → (ι →₀ ℕ) →+ ℤ := fun k => (Nat.castAddMonoidHom ℤ).comp (Finsupp.applyAddHom k)
  have hπ : ∀ k e, π k e = (e k : ℤ) := fun k e => rfl
  have hw : ∀ i, γ j * e i = γ i * e j := by
    intro i
    have := weight_eq_zero_of_mem_support_of_mul_eq ((γ j : ℤ) • π i - (γ i : ℤ) • π j)
      (fun e he => by
        rcases eq_zero_or_eq_of_mem_support_one_sub_monoVec
          (show e ∈ (1 - monoVec γ).support by rwa [h]) with rfl | rfl
        · simp
        · simp [hπ, mul_comm]) hX hY he
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, hπ, smul_eq_mul] at this
    exact_mod_cast (by linarith : (γ j : ℤ) * e i = γ i * e j)
  exact ⟨hw, dvd_of_mul_eq_mul_of_forall_ne_smul (e := ⇑e) hγ hj hw⟩

omit [Fintype ι] in
/-- A polynomial whose only exponent is `0` and whose constant term is a unit is a unit. -/
theorem isUnit_of_forall_mem_support_eq_zero {R : Type*} [CommSemiring R]
    {X : MvPolynomial ι R} (hu : IsUnit (MvPolynomial.coeff 0 X))
    (h : ∀ e ∈ X.support, e = 0) : IsUnit X := by
  classical
  have : X = MvPolynomial.C (MvPolynomial.coeff 0 X) := by
    ext m
    rw [MvPolynomial.coeff_C]
    split_ifs with hm
    · rw [hm]
    · by_contra hne
      exact hm (h m (MvPolynomial.mem_support_iff.2 hne)).symm
  rw [this]
  exact hu.map MvPolynomial.C

omit [Fintype ι] in
/-- A polynomial `X` with unit constant term, whose exponents `e` all satisfy `γⱼ e = eⱼ γ` with
`γⱼ ≠ 0`, and whose largest `j`-th exponent coordinate is `0`, is a unit. -/
theorem isUnit_of_sup'_eq_zero_of_mul_eq_mul {γ : ι → ℕ} {j : ι} (hj : γ j ≠ 0)
    {X : MvPolynomial ι ℤ} (hX : X ≠ 0) (ℓ : (ι →₀ ℕ) →+ ℤ) (hℓ : ∀ e, ℓ e = e j)
    (hu : IsUnit (MvPolynomial.coeff 0 X)) (hXγ : ∀ e ∈ X.support, ∀ i, γ j * e i = γ i * e j)
    (hsup : X.support.sup' (MvPolynomial.support_nonempty.2 hX) ℓ = 0) : IsUnit X := by
  refine isUnit_of_forall_mem_support_eq_zero hu fun e he => ?_
  have h1 : ℓ e ≤ 0 := hsup ▸ Finset.le_sup' ℓ he
  rw [hℓ] at h1
  have hej : e j = 0 := by omega
  ext i
  have := hXγ e he i
  rw [hej, mul_zero, mul_eq_zero] at this
  simpa [hj] using this

omit [Fintype ι] in
/-- If every exponent `e` of `X` has `g ∣ eⱼ`, then the largest `j`-th exponent coordinate of `X`
is `0` or at least `g`. -/
theorem sup'_eq_zero_or_le_of_forall_dvd {X : MvPolynomial ι ℤ} (hX : X ≠ 0)
    (ℓ : (ι →₀ ℕ) →+ ℤ) {j : ι} (hℓ : ∀ e, ℓ e = e j) {g : ℕ} (h : ∀ e ∈ X.support, g ∣ e j) :
    X.support.sup' (MvPolynomial.support_nonempty.2 hX) ℓ = 0 ∨
      (g : ℤ) ≤ X.support.sup' (MvPolynomial.support_nonempty.2 hX) ℓ := by
  obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.2 hX) ℓ
  rw [heq, hℓ]
  rcases Nat.eq_zero_or_pos (e j) with h0 | h0
  · left
    simp [h0]
  · right
    exact_mod_cast Nat.le_of_dvd h0 (h e he)

/-- If `γ ∈ ℕ^ι` is not of the form `nγ'` with `n > 1` and `γ' ∈ ℕ^ι`, then `1 - x^γ` is
irreducible (p. 556). -/
@[enumerative_combinatorics "lem_4_5_p556_irreducible"]
theorem irreducible_one_sub_monoVec {γ : ι → ℕ}
    (hγ : ∀ n : ℕ, 1 < n → ∀ γ' : ι → ℕ, γ ≠ n • γ') :
    Irreducible (1 - monoVec γ) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, γ j ≠ 0 := by
    by_contra h
    push Not at h
    exact hγ 2 one_lt_two 0 (funext fun i => by simp [h i])
  have hconst : MvPolynomial.coeff 0 (1 - monoVec γ) = 1 := by
    rw [← MvPolynomial.constantCoeff_eq,
      constantCoeff_one_sub_monoVec fun h => hj (by simp [h])]
  let π : (ι →₀ ℕ) →+ ℤ := (Nat.castAddMonoidHom ℤ).comp (Finsupp.applyAddHom j)
  have hπ : ∀ e, π e = (e j : ℤ) := fun e => rfl
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · have := hu.map (MvPolynomial.eval fun _ : ι => (1 : ℤ))
    simp [monoVec, MvPolynomial.eval_monomial, Finsupp.prod] at this
  have hcAB : MvPolynomial.coeff 0 A * MvPolynomial.coeff 0 B = 1 := by
    rw [← hconst, hAB, ← MvPolynomial.constantCoeff_eq, map_mul]
  have hA0 : (0 : ι →₀ ℕ) ∈ A.support :=
    MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul_eq_one hcAB)
  have hB0 : (0 : ι →₀ ℕ) ∈ B.support :=
    MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul_eq_one hcAB)
  have hA : A ≠ 0 := MvPolynomial.support_nonempty.1 ⟨_, hA0⟩
  have hB : B ≠ 0 := MvPolynomial.support_nonempty.1 ⟨_, hB0⟩
  have fA := fun e (he : e ∈ A.support) =>
    mul_apply_eq_and_dvd_of_one_sub_monoVec_eq_mul hγ hj hAB hA0 hB0 he
  have fB := fun e (he : e ∈ B.support) =>
    mul_apply_eq_and_dvd_of_one_sub_monoVec_eq_mul hγ hj (by rw [hAB, mul_comm]) hB0 hA0 he
  obtain ⟨e, he, hwt⟩ := exists_mem_support_mul_eq_sup'_add_sup' π hA hB
  rw [← hAB] at he
  have hwt' : π e = 0 ∨ π e = γ j := by
    rcases eq_zero_or_eq_of_mem_support_one_sub_monoVec he with rfl | rfl
    · simp
    · simp [hπ]
  have hjpos : (0 : ℤ) < γ j := by exact_mod_cast Nat.pos_of_ne_zero hj
  rcases sup'_eq_zero_or_le_of_forall_dvd hA π hπ fun e he => (fA e he).2 with hMA | hMA
  · exact Or.inl (isUnit_of_sup'_eq_zero_of_mul_eq_mul hj hA π hπ (IsUnit.of_mul_eq_one _ hcAB)
      (fun e he => (fA e he).1) hMA)
  rcases sup'_eq_zero_or_le_of_forall_dvd hB π hπ fun e he => (fB e he).2 with hMB | hMB
  · exact Or.inr (isUnit_of_sup'_eq_zero_of_mul_eq_mul hj hB π hπ
      (IsUnit.of_mul_eq_one_right _ hcAB) (fun e he => (fB e he).1) hMB)
  omega

/-- If `G(x) ∏ᵢ (1 - x^{βᵢ})` is the generating function of a finite set, for pairwise distinct
`βᵢ` all lying in a finite set `S`, then `G(x) ∏_{b ∈ S} (1 - x^b)` is a polynomial. -/
theorem exists_setGF_mul_prod_eq_coe {G P : Set (ι → ℕ)} {t : ℕ}
    {β : Fin t → ι → ℕ} (hinj : Function.Injective β) {S : Finset (ι → ℕ)}
    (hS : Set.range β ⊆ S) (hP : P.Finite)
    (h : setGF G * ∏ i, (1 - (monoVec (β i) : MvPowerSeries ι ℤ)) = setGF P) :
    ∃ N : MvPolynomial ι ℤ,
      setGF G * ((∏ b ∈ S, (1 - monoVec b) : MvPolynomial ι ℤ) : MvPowerSeries ι ℤ) = N := by
  classical
  set T := Finset.univ.image β
  have hT : T ⊆ S := by
    intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
    exact hS ⟨i, rfl⟩
  refine ⟨(∑ γ ∈ hP.toFinset, monoVec γ) * ∏ b ∈ S \ T, (1 - monoVec b), ?_⟩
  rw [← Finset.prod_sdiff hT, Finset.prod_image fun i _ j _ hij => hinj hij,
    MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← setGF_eq_coe_sum_monoVec,
    ← h]
  have hc : ∀ p : MvPolynomial ι ℤ,
      (p : MvPowerSeries ι ℤ) = MvPolynomial.coeToMvPowerSeries.ringHom p := fun _ => rfl
  simp only [hc, map_prod, map_sub, map_one]
  ring

/-- The denominator `D(x)` of a set with finitely many completely fundamental elements is the
finite product `∏_{β ∈ CF(E)} (1 - x^β)`. -/
theorem cfDenom_eq_prod {E : Set (ι → ℕ)} (hE : (cfSet E).Finite) :
    cfDenom E = ∏ b ∈ hE.toFinset, (1 - monoVec b) :=
  finprod_mem_eq_finite_toFinset_prod _ hE

/-- The denominator `D(x)` of a set with finitely many completely fundamental elements has
constant term `1`. -/
theorem constantCoeff_cfDenom {E : Set (ι → ℕ)} (hE : (cfSet E).Finite) :
    MvPolynomial.constantCoeff (cfDenom E) = 1 := by
  classical
  rw [cfDenom_eq_prod hE, map_prod]
  refine Finset.prod_eq_one fun b hb => ?_
  have hb0 : b ≠ 0 := ((Set.Finite.mem_toFinset hE).mp hb).2.1
  have : Finsupp.equivFunOnFinite.symm b ≠ 0 := by
    intro h0
    apply hb0
    simpa using congrArg (fun f : ι →₀ ℕ => (f : ι → ℕ)) h0
  rw [map_sub, map_one, monoVec, MvPolynomial.constantCoeff_monomial, if_neg this, sub_zero]

/-- For a member `σ` of a triangulation of the solution cone whose `1`-dimensional members are
the extreme rays, `E_σ(x) D(x)` and `Ē_σ(x) D(x)` are polynomials. -/
theorem exists_setGF_latticePts_mul_cfDenom_eq_coe (Φ : Matrix κ ι ℤ)
    {Γ : Finset (PointedCone ℚ (ι → ℚ))} (hΓ : IsTriangulation (solCone Φ) Γ)
    (hrays : ∀ R, R ∈ Γ ∧ coneDim R = 1 ↔ IsExtremeRay (solCone Φ) R)
    {σ : PointedCone ℚ (ι → ℚ)} (hσ : σ ∈ Γ) :
    (∃ N : MvPolynomial ι ℤ, setGF (latticePts σ) *
        (cfDenom (solMonoid Φ : Set (ι → ℕ)) : MvPowerSeries ι ℤ) = N) ∧
      ∃ N : MvPolynomial ι ℤ, setGF (latticePtsOpen Γ σ) *
        (cfDenom (solMonoid Φ : Set (ι → ℕ)) : MvPowerSeries ι ℤ) = N := by
  have hfin := cfSet_solMonoid_finite Φ
  rw [cfDenom_eq_prod hfin]
  obtain ⟨t, α, hα⟩ := (isSimplicialMonoid_latticePts hΓ hσ).1
  obtain ⟨β, hβ, hrange, -⟩ := exists_isQuasigenerators_range_eq_cfSet hα
  have hinj : Function.Injective β := fun i j hij =>
    hβ.1.injective (by simp only [hij])
  have hS : Set.range β ⊆ hfin.toFinset := by
    intro b hb
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, cfSet_solMonoid_eq_iUnion Φ hΓ hrays]
    rw [hrange] at hb
    exact Set.mem_biUnion hσ hb
  refine ⟨exists_setGF_mul_prod_eq_coe hinj hS
      (paraSet_finite_and_paraSetBar_finite β).1 (setGF_mul_prod_one_sub_monoVec hβ), ?_⟩
  rw [← simplicialInterior_eq_latticePtsOpen hΓ hσ hβ]
  exact exists_setGF_mul_prod_eq_coe hinj hS
    (paraSet_finite_and_paraSetBar_finite β).2
    (setGF_simplicialInterior_mul_prod_one_sub_monoVec hβ)

/-- Theorem 4.5.11 (`E(x)`): `E(x)` is a rational function with denominator
`D(x) = ∏_{β ∈ CF(E)} (1 - x^β)`. -/
@[enumerative_combinatorics "thm_4_5_11a"]
theorem exists_isPresentation_setGF_solMonoid (Φ : Matrix κ ι ℤ) :
    ∃ N, IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N
      (cfDenom (solMonoid Φ : Set (ι → ℕ))) := by
  obtain ⟨Γ, hΓ, hrays⟩ := exists_isTriangulation_solCone Φ
  have key : ∀ σ : {σ // σ ∈ Γ}, ∃ N : MvPolynomial ι ℤ, setGF (latticePts σ.1) *
      (cfDenom (solMonoid Φ : Set (ι → ℕ)) : MvPowerSeries ι ℤ) = N := fun σ =>
    (exists_setGF_latticePts_mul_cfDenom_eq_coe Φ hΓ hrays σ.2).1
  choose N hN using key
  refine ⟨-∑ σ : {σ // σ ∈ Γ}, IncidenceAlgebra.mu ℤ (TriangHat.of σ) ⊤ • N σ,
    constantCoeff_cfDenom (cfSet_solMonoid_finite Φ), ?_⟩
  rw [setGF_solMonoid_eq_neg_sum_mu hΓ, neg_mul, Finset.sum_mul]
  simp only [smul_mul_assoc, hN]
  have hc : ∀ p : MvPolynomial ι ℤ,
      (p : MvPowerSeries ι ℤ) = MvPolynomial.coeToMvPowerSeries.ringHom p := fun _ => rfl
  simp only [hc, map_neg, map_sum, map_zsmul]

/-- Theorem 4.5.11 (`Ē(x)`): `Ē(x)` is a rational function with denominator
`D(x) = ∏_{β ∈ CF(E)} (1 - x^β)`. -/
@[enumerative_combinatorics "thm_4_5_11b"]
theorem exists_isPresentation_setGF_posSolSet (Φ : Matrix κ ι ℤ) :
    ∃ N, IsPresentation (setGF (posSolSet Φ)) N (cfDenom (solMonoid Φ : Set (ι → ℕ))) := by
  have hc := constantCoeff_cfDenom (cfSet_solMonoid_finite Φ)
  by_cases hE : IsPositiveMonoid Φ
  · obtain ⟨Γ, hΓ, hrays⟩ := exists_isTriangulation_solCone Φ
    have key : ∀ σ : {σ // σ ∈ triangInterior (solCone Φ) Γ}, ∃ N : MvPolynomial ι ℤ,
        setGF (latticePtsOpen Γ σ.1) *
          (cfDenom (solMonoid Φ : Set (ι → ℕ)) : MvPowerSeries ι ℤ) = N := fun σ =>
      (exists_setGF_latticePts_mul_cfDenom_eq_coe Φ hΓ hrays
        (Finset.sdiff_subset σ.2)).2
    choose N hN using key
    refine ⟨∑ σ : {σ // σ ∈ triangInterior (solCone Φ) Γ}, N σ, hc, ?_⟩
    rw [setGF_posSolSet_eq_sum hE hΓ, Finset.sum_mul, ← Finset.sum_coe_sort]
    simp only [hN]
    exact (map_sum MvPolynomial.coeToMvPowerSeries.ringHom N _).symm
  · refine ⟨0, hc, ?_⟩
    have h0 : setGF (posSolSet Φ) = 0 := by
      ext d
      simp [setGF, MvPowerSeries.coeff_apply, Set.not_nonempty_iff_eq_empty.mp hE]
      rfl
    rw [h0, zero_mul, MvPolynomial.coe_zero]

/-- Theorem 4.5.11 (`E(x)` in lowest terms): the denominator `D(x)` divides the denominator of
every presentation of `E(x)`. -/
@[enumerative_combinatorics "thm_4_5_11c"]
theorem cfDenom_dvd_of_isPresentation_setGF_solMonoid (Φ : Matrix κ ι ℤ)
    {N' D' : MvPolynomial ι ℤ} (h : IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N' D') :
    cfDenom (solMonoid Φ : Set (ι → ℕ)) ∣ D' :=
  cfDenom_dvd_of_isPresentation_of_add_smul_mem (cfSet_solMonoid_finite Φ)
    (fun _ hβ => irreducible_one_sub_monoVec (ne_smul_of_mem_cfSet_solMonoid hβ))
    (exists_isPresentation_setGF_solMonoid Φ)
    (fun _ hγ => ⟨0, fun k => by simpa using nsmul_mem hγ.1 k⟩) h

/-- Theorem 4.5.11 (`Ē(x)` in lowest terms): for `E` positive, the denominator `D(x)` divides the
denominator of every presentation of `Ē(x)`. -/
@[enumerative_combinatorics "thm_4_5_11d"]
theorem cfDenom_dvd_of_isPresentation_setGF_posSolSet {Φ : Matrix κ ι ℤ}
    (hE : IsPositiveMonoid Φ) {N' D' : MvPolynomial ι ℤ}
    (h : IsPresentation (setGF (posSolSet Φ)) N' D') :
    cfDenom (solMonoid Φ : Set (ι → ℕ)) ∣ D' := by
  obtain ⟨δ, hδ, hδpos⟩ := hE
  exact cfDenom_dvd_of_isPresentation_of_add_smul_mem (cfSet_solMonoid_finite Φ)
    (fun _ hβ => irreducible_one_sub_monoVec (ne_smul_of_mem_cfSet_solMonoid hβ))
    (exists_isPresentation_setGF_posSolSet Φ)
    (fun γ hγ => ⟨δ, fun k => ⟨add_mem hδ (nsmul_mem hγ.1 k),
      fun i => lt_of_lt_of_le (hδpos i) (Nat.le_add_right _ _)⟩⟩) h

end EnumerativeCombinatorics
