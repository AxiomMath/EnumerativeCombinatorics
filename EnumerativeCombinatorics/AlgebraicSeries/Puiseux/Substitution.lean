/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.Basic

/-!
# The substitution `x ↦ x^{1/N}` on fractional series

The ring endomorphism `∑ a_q x^q ↦ ∑ a_q x^{q/N}` of `HahnSeries ℚ K`, which preserves the
fractional series `K^fra((x))` and turns `K((x))` into `K((x^{1/N}))`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

variable (K : Type*) [Field K]

/-- The additive map `ℚ → ℚ`, `q ↦ q / N`. -/
def ratDivNat (N : ℕ+) : ℚ →+ ℚ :=
  AddMonoidHom.mulRight ((N : ℚ)⁻¹)

/-- The map `q ↦ q / N` on `ℚ` is injective. -/
theorem ratDivNat_injective (N : ℕ+) : Function.Injective (ratDivNat N) := by
  intro a b h
  have hN : ((N : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast N.ne_zero)
  exact mul_right_cancel₀ hN h

/-- The map `q ↦ q / N` on `ℚ` preserves and reflects `≤`. -/
theorem ratDivNat_le_iff (N : ℕ+) (a b : ℚ) : ratDivNat N a ≤ ratDivNat N b ↔ a ≤ b := by
  have hN : (0 : ℚ) < (N : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast N.pos)
  exact mul_le_mul_iff_of_pos_right hN

/-- The substitution `x ↦ x^{1/N}`: `∑ a_q x^q ↦ ∑ a_q x^{q/N}`. -/
noncomputable def rootSubst (N : ℕ+) : HahnSeries ℚ K →+* HahnSeries ℚ K :=
  HahnSeries.embDomainRingHom (ratDivNat N) (ratDivNat_injective N) (ratDivNat_le_iff N)

variable {K}

section embDomain

variable {Γ Γ' Γ'' R : Type*} [PartialOrder Γ] [PartialOrder Γ'] [PartialOrder Γ''] [Zero R]

/-- Extending the domain of a Hahn series along two order embeddings in turn is extending it
along their composite. -/
theorem embDomain_embDomain (f : Γ ↪o Γ') (g : Γ' ↪o Γ'') (x : HahnSeries Γ R) :
    HahnSeries.embDomain g (HahnSeries.embDomain f x) = HahnSeries.embDomain (f.trans g) x := by
  ext b
  by_cases hb : b ∈ Set.range (f.trans g)
  · obtain ⟨a, rfl⟩ := hb
    rw [HahnSeries.embDomain_coeff]
    change (HahnSeries.embDomain g (HahnSeries.embDomain f x)).coeff (g (f a)) = _
    rw [HahnSeries.embDomain_coeff, HahnSeries.embDomain_coeff]
  · rw [HahnSeries.embDomain_of_notMem_range hb]
    by_cases hb' : b ∈ Set.range g
    · obtain ⟨c, rfl⟩ := hb'
      rw [HahnSeries.embDomain_coeff, HahnSeries.embDomain_of_notMem_range]
      rintro ⟨a, rfl⟩
      exact hb ⟨a, rfl⟩
    · exact HahnSeries.embDomain_of_notMem_range hb'

/-- `HahnSeries.embDomain f` depends only on the function underlying `f`. -/
theorem embDomain_congr {f g : Γ ↪o Γ'} (h : ∀ a, f a = g a) (x : HahnSeries Γ R) :
    HahnSeries.embDomain f x = HahnSeries.embDomain g x := by
  rw [show f = g from RelEmbedding.ext h]

end embDomain

/-- `rootSubst K N` is the extension of the domain of a Hahn series along `q ↦ q / N`. -/
theorem rootSubst_apply (N : ℕ+) (x : HahnSeries ℚ K) :
    rootSubst K N x = HahnSeries.embDomain
      ⟨⟨ratDivNat N, ratDivNat_injective N⟩, ratDivNat_le_iff N _ _⟩ x :=
  HahnSeries.embDomainRingHom_apply _ _ _ x

/-- `laurentToRoot K N` is the extension of the domain of a Laurent series along `n ↦ n / N`. -/
theorem laurentToRoot_apply (N : ℕ+) (f : LaurentSeries K) :
    laurentToRoot K N f = HahnSeries.embDomain
      ⟨⟨intDivNat N, intDivNat_injective N⟩, intDivNat_le_iff N _ _⟩ f :=
  HahnSeries.embDomainRingHom_apply _ _ _ f

/-- The substitution `x ↦ x^{1/N}` is injective. -/
theorem rootSubst_injective (N : ℕ+) : Function.Injective (rootSubst K N) :=
  (rootSubst K N).injective

/-- The substitution `x ↦ x^{1/N}` sends the monomial `c x^q` to `c x^{q/N}`. -/
@[simp]
theorem rootSubst_single (N : ℕ+) (q : ℚ) (c : K) :
    rootSubst K N (HahnSeries.single q c) = HahnSeries.single (q / N) c := by
  rw [rootSubst_apply, HahnSeries.embDomain_single]
  simp [ratDivNat, div_eq_mul_inv]

/-- `x ↦ x^{1/N}` sends `K((x^{1/M}))` to `K((x^{1/(NM)}))`. -/
theorem rootSubst_laurentToRoot (N M : ℕ+) (f : LaurentSeries K) :
    rootSubst K N (laurentToRoot K M f) = laurentToRoot K (N * M) f := by
  rw [rootSubst_apply, laurentToRoot_apply, laurentToRoot_apply, embDomain_embDomain]
  refine embDomain_congr (fun n => ?_) f
  simp only [RelEmbedding.coe_trans, Function.comp_apply, RelEmbedding.coe_mk,
    Function.Embedding.coeFn_mk, ratDivNat, intDivNat, AddMonoidHom.coe_comp,
    Int.coe_castAddHom, AddMonoidHom.coe_mulRight, PNat.mul_coe, Nat.cast_mul, mul_inv]
  ring

/-- The substitution `x ↦ x^{1/N}` maps `K^fra((x))` into itself. -/
theorem rootSubst_mem (N : ℕ+) {η : HahnSeries ℚ K} (hη : η ∈ puiseuxSubfield K) :
    rootSubst K N η ∈ puiseuxSubfield K := by
  have hle : puiseuxSubfield K ≤ (puiseuxSubfield K).comap (rootSubst K N) := by
    refine iSup_le fun M => ?_
    rintro _ ⟨f, rfl⟩
    change rootSubst K N (laurentToRoot K M f) ∈ puiseuxSubfield K
    rw [rootSubst_laurentToRoot]
    exact le_iSup (fun N => (laurentToRoot K N).fieldRange) (N * M)
      (RingHom.mem_fieldRange.2 ⟨f, rfl⟩)
  exact hle hη

/-- The order embedding `ℕ → ℕ`, `n ↦ N n`. -/
def natMulOrderEmbedding (N : ℕ+) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun n => (N : ℕ) * n) fun _ _ h =>
    Nat.mul_lt_mul_of_pos_left h N.pos

/-- `natMulOrderEmbedding N` sends `n` to `N n`. -/
@[simp]
theorem natMulOrderEmbedding_apply (N : ℕ+) (n : ℕ) : natMulOrderEmbedding N n = N * n := rfl

/-- `x ↦ x^N` on power series, read as Hahn series over `ℕ`, is the extension of the domain
along `n ↦ N n`. -/
theorem toPowerSeries_symm_expand (N : ℕ+) (f : K⟦X⟧) :
    HahnSeries.toPowerSeries.symm (PowerSeries.expand (N : ℕ) N.ne_zero f) =
      HahnSeries.embDomain (natMulOrderEmbedding N) (HahnSeries.toPowerSeries.symm f) := by
  ext n
  rw [HahnSeries.toPowerSeries_symm_apply_coeff]
  by_cases hn : (N : ℕ) ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [PowerSeries.coeff_expand_mul]
    change _ = (HahnSeries.embDomain (natMulOrderEmbedding N)
      (HahnSeries.toPowerSeries.symm f)).coeff (natMulOrderEmbedding N m)
    rw [HahnSeries.embDomain_coeff, HahnSeries.toPowerSeries_symm_apply_coeff]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hn, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, rfl⟩
    exact hn ⟨m, rfl⟩

/-- `x ↦ x^{1/N}` undoes `x ↦ x^N` on power series. -/
theorem rootSubst_powerSeriesToPuiseux_expand (N : ℕ+) (f : K⟦X⟧) :
    rootSubst K N (powerSeriesToPuiseux K (PowerSeries.expand (N : ℕ) N.ne_zero f)) =
      (powerSeriesToPuiseux K f : HahnSeries ℚ K) := by
  change rootSubst K N (laurentToRoot K 1 (HahnSeries.ofPowerSeries ℤ K
      (PowerSeries.expand (N : ℕ) N.ne_zero f))) =
    laurentToRoot K 1 (HahnSeries.ofPowerSeries ℤ K f)
  rw [rootSubst_laurentToRoot, laurentToRoot_apply, laurentToRoot_apply,
    HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply, toPowerSeries_symm_expand,
    embDomain_embDomain, embDomain_embDomain, embDomain_embDomain]
  refine embDomain_congr (fun n => ?_) _
  simp only [RelEmbedding.coe_trans, Function.comp_apply, RelEmbedding.coe_mk,
    Function.Embedding.coeFn_mk, intDivNat, AddMonoidHom.coe_comp, Int.coe_castAddHom,
    AddMonoidHom.coe_mulRight, natMulOrderEmbedding_apply,
    Nat.castOrderEmbedding_apply, mul_one, PNat.one_coe, Nat.cast_one, inv_one]
  push_cast
  have hN : (N : ℚ) ≠ 0 := by exact_mod_cast N.ne_zero
  field_simp

end EnumerativeCombinatorics
