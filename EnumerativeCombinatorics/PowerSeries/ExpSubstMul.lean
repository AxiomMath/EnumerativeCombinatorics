/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.PowerSeries.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Products of exponentials, and a functional equation over `ℚ⟦q⟧`

`e^g e^h = e^{g + h}` for power series with zero constant coefficient, rescaling of `e^g`, the
fibrewise count `sum_natCard_fiber`, and the functional equation `H(x) = M(x) H(qx)` over
`ℚ⟦q⟧`: its solutions are determined by their constant coefficient, and
`F(q) exp(r x / (1 - q) + r x² / (2 (1 - q²)))` is one.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries

section Exp

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- `e^g e^h = e^{g + h}` for power series `g`, `h` with zero constant coefficient. -/
theorem exp_subst_mul_exp_subst_eq_exp_subst_add {g h : PowerSeries A}
    (hg : constantCoeff g = 0) (hh : constantCoeff h = 0) :
    (exp A).subst g * (exp A).subst h = (exp A).subst (g + h) := by
  have hgh : constantCoeff (g + h) = 0 := by simp [hg, hh]
  refine eq_of_derivative_eq_mul (d⁄dX A g + d⁄dX A h) _ _ ?_ ?_ ?_
  · rw [map_mul, constantCoeff_exp_subst g hg, constantCoeff_exp_subst h hh,
      constantCoeff_exp_subst _ hgh, mul_one]
  · rw [Derivation.leibniz, derivative_exp_subst g hg, derivative_exp_subst h hh, smul_eq_mul,
      smul_eq_mul]
    ring
  · rw [derivative_exp_subst _ hgh, map_add, mul_comm]

/-- Rescaling commutes with exponentiation: `(e^g)(ax) = e^{g(ax)}`. -/
theorem rescale_exp_subst (a : A) {g : PowerSeries A} (hg : constantCoeff g = 0) :
    rescale a ((exp A).subst g) = (exp A).subst (rescale a g) := by
  have ha : HasSubst (a • X : PowerSeries A) :=
    HasSubst.of_constantCoeff_zero (by
      change constantCoeff (a • X : PowerSeries A) = 0
      rw [smul_eq_C_mul, map_mul, constantCoeff_X, mul_zero])
  rw [rescale_eq_subst, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hg) ha]

/-- Rescaling fixes constant power series. -/
theorem rescale_C {R : Type*} [CommSemiring R] (a c : R) : rescale a (C c) = C c := by
  ext n : 1
  rw [coeff_rescale, coeff_C]
  split_ifs with hn <;> simp [hn]

end Exp

/-- Counting the elements of a finite set `{b | f b ∈ S ∧ p b}` fibre by fibre over `S`. -/
theorem sum_natCard_fiber {β γ : Type*} (f : β → γ) (p : β → Prop)
    (S : Finset γ) (hfin : {b | f b ∈ S ∧ p b}.Finite) :
    ∑ t ∈ S, Nat.card {b // f b = t ∧ p b} = Nat.card {b // f b ∈ S ∧ p b} := by
  classical
  have key : ∀ (q : β → Prop) (F : Finset β), (∀ b, q b ↔ b ∈ F) →
      Nat.card {b // q b} = F.card := fun q F hq => by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hq), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  rw [key _ hfin.toFinset fun b => by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq],
    Finset.card_eq_sum_card_fiberwise (f := f) (t := S)
      fun b hb => ((Set.Finite.mem_toFinset _).1 hb).1]
  refine Finset.sum_congr rfl fun t ht => key _ _ fun b => ?_
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨rfl, hb⟩
    exact ⟨⟨ht, hb⟩, rfl⟩
  · rintro ⟨⟨-, hb⟩, rfl⟩
    exact ⟨rfl, hb⟩

section Functional

/-- Over `ℚ⟦q⟧`, a solution `H` of `H(x) = M(x) H(qx)` is determined by its constant
coefficient. -/
theorem eq_of_eq_mul_rescale_X {M H₁ H₂ : PowerSeries (PowerSeries ℚ)}
    (h₁ : H₁ = M * rescale X H₁) (h₂ : H₂ = M * rescale X H₂)
    (h₀ : coeff 0 H₁ = coeff 0 H₂) : H₁ = H₂ := by
  set D := H₁ - H₂ with hDdef
  have hD : D = M * rescale X D := by
    rw [hDdef, map_sub]
    linear_combination h₁ - h₂
  suffices hk : ∀ k, coeff k D = 0 from
    sub_eq_zero.1 (PowerSeries.ext fun k => (hk k).trans (map_zero _).symm)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hDdef, map_sub, h₀, sub_self]
    have hc := congrArg (coeff k) hD
    rw [coeff_mul, Finset.sum_eq_single (0, k), coeff_rescale] at hc
    · have hm : (1 - coeff 0 M * X ^ k) * coeff k D = 0 := by linear_combination hc
      refine (mul_eq_zero.1 hm).resolve_left fun h => ?_
      have := congrArg constantCoeff h
      simp [hk.ne'] at this
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hlt : p.2 < k := by
        rcases p with ⟨i, j⟩
        simp only [ne_eq, Prod.mk.injEq, not_and] at hne hp ⊢
        omega
      rw [coeff_rescale, ih _ hlt, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add k)) h

/-- The series `F(q) exp(r x / (1 - q) + r x² / (2 (1 - q²)))` satisfies the functional equation
`H(x) = e^{rx + rx²/2} H(qx)`. -/
theorem C_mul_exp_subst_eq_map_mul_rescale_X (r : ℕ) (F : PowerSeries ℚ) :
    PowerSeries.C F *
        (exp (PowerSeries ℚ)).subst
          (PowerSeries.C ((r : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹) * PowerSeries.X +
            PowerSeries.C ((r : PowerSeries ℚ) * (2 * (1 - PowerSeries.X ^ 2))⁻¹) *
              PowerSeries.X ^ 2) =
      PowerSeries.map (PowerSeries.C (R := ℚ))
          ((exp ℚ).subst ((r : ℚ) • X + ((r : ℚ) / 2) • X ^ 2)) *
        PowerSeries.rescale (PowerSeries.X : PowerSeries ℚ)
          (PowerSeries.C F *
            (exp (PowerSeries ℚ)).subst
              (PowerSeries.C ((r : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹) * PowerSeries.X +
                PowerSeries.C ((r : PowerSeries ℚ) * (2 * (1 - PowerSeries.X ^ 2))⁻¹) *
                  PowerSeries.X ^ 2)) := by
  set a : PowerSeries ℚ := (r : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹ with ha
  set b : PowerSeries ℚ := (r : PowerSeries ℚ) * (2 * (1 - PowerSeries.X ^ 2))⁻¹ with hb
  have hs : HasSubst ((r : ℚ) • X + ((r : ℚ) / 2) • X ^ 2 : PowerSeries ℚ) :=
    HasSubst.of_constantCoeff_zero (by
      change constantCoeff _ = 0
      simp)
  have hE : PowerSeries.map (PowerSeries.C (R := ℚ))
      ((exp ℚ).subst ((r : ℚ) • X + ((r : ℚ) / 2) • X ^ 2)) =
      (exp (PowerSeries ℚ)).subst (C (r : PowerSeries ℚ) * X +
        C (C ((r : ℚ) / 2)) * X ^ 2) := by
    have := map_subst hs (h := PowerSeries.C (R := ℚ)) (exp ℚ)
    rw [map_exp] at this
    refine this.trans ?_
    congr 1
    change PowerSeries.map (PowerSeries.C (R := ℚ)) _ = _
    simp [smul_eq_C_mul]
  have hg : constantCoeff (C a * X + C b * X ^ 2 : PowerSeries (PowerSeries ℚ)) = 0 := by simp
  have hg' : constantCoeff (C (r : PowerSeries ℚ) * X + C (C ((r : ℚ) / 2)) * X ^ 2 :
      PowerSeries (PowerSeries ℚ)) = 0 := by simp
  have hgq : constantCoeff (rescale X (C a * X + C b * X ^ 2 : PowerSeries (PowerSeries ℚ))) =
      0 := by simp
  rw [hE, map_mul (rescale (X : PowerSeries ℚ)), rescale_C, rescale_exp_subst _ hg,
    mul_left_comm, exp_subst_mul_exp_subst_eq_exp_subst_add hg' hgq]
  congr 2
  have ha' : C a = C (r : PowerSeries ℚ) + C (a * X) := by
    rw [← map_add]
    congr 1
    have h1 : (1 - X : PowerSeries ℚ)⁻¹ * (1 - X) = 1 :=
      PowerSeries.inv_mul_cancel _ (by simp)
    rw [ha]
    linear_combination (r : PowerSeries ℚ) * h1
  have hb' : C b = C (C ((r : ℚ) / 2)) + C (b * X ^ 2) := by
    rw [← map_add]
    congr 1
    have h2 : (2 * (1 - X ^ 2) : PowerSeries ℚ)⁻¹ * (2 * (1 - X ^ 2)) = 1 :=
      PowerSeries.inv_mul_cancel _ (by rw [map_mul, map_ofNat]; simp)
    have hrc : C ((r : ℚ) / 2) * 2 = (r : PowerSeries ℚ) := by
      rw [← map_ofNat (C (R := ℚ)) 2, ← map_mul, div_mul_cancel₀ _ two_ne_zero, map_natCast]
    rw [hb]
    linear_combination C ((r : ℚ) / 2) * h2 -
      (2 * (1 - X ^ 2) : PowerSeries ℚ)⁻¹ * (1 - X ^ 2) * hrc
  have hres : rescale (X : PowerSeries ℚ) (C a * X + C b * X ^ 2) =
      C (a * X) * X + C (b * X ^ 2) * X ^ 2 := by
    simp only [map_add, map_mul, map_pow, rescale_X, rescale_C]
    ring
  rw [hres]
  nth_rewrite 1 [ha', hb']
  ring

end Functional

end EnumerativeCombinatorics
