/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Basic

/-!
# A recognizable series over an infinite alphabet that is not rational

Over an infinite alphabet `X`, the series `∑_{x ∈ X} x` is recognizable but not rational: every
rational series only involves finitely many letters.
-/

@[expose] public section

namespace EnumerativeCombinatorics

namespace NCPowerSeries

open Matrix

variable {X : Type*}

section Restrict

variable {K : Type*} [CommRing K]

/-- A word all of whose letters lie in `F`. -/
def IsWordIn (F : Set X) (w : FreeMonoid X) : Prop := ∀ a ∈ w.toList, a ∈ F

/-- A product `u * v` is a word in `F` if and only if both `u` and `v` are. -/
theorem isWordIn_mul {F : Set X} {u v : FreeMonoid X} :
    IsWordIn F (u * v) ↔ IsWordIn F u ∧ IsWordIn F v := by
  simp only [IsWordIn, FreeMonoid.toList_mul, List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

open Classical in
/-- The restriction `ρ_F S` of a series to the words in the letters `F`. -/
noncomputable def restrict (F : Set X) (S : NCPowerSeries X K) : NCPowerSeries X K :=
  fun w => if IsWordIn F w then coeff w S else 0

open Classical in
/-- The coefficient of `w` in `ρ_F S` is that of `S` when `w` is a word in `F`, and `0`
otherwise. -/
theorem coeff_restrict (F : Set X) (S : NCPowerSeries X K) (w : FreeMonoid X) :
    coeff w (restrict F S) = if IsWordIn F w then coeff w S else 0 := rfl

/-- `ρ_F 1 = 1`. -/
theorem restrict_one (F : Set X) : restrict F (1 : NCPowerSeries X K) = 1 := by
  classical
  ext w
  rw [coeff_restrict, coeff_one]
  by_cases h1 : w = 1
  · subst h1
    rw [if_pos (show IsWordIn F 1 from fun a ha => by simp at ha)]
  · rw [if_neg h1]
    split_ifs <;> rfl

/-- `ρ_F (S * T) = ρ_F S * ρ_F T`. -/
theorem restrict_mul (F : Set X) (S T : NCPowerSeries X K) :
    restrict F (S * T) = restrict F S * restrict F T := by
  classical
  ext w
  rw [coeff_restrict, coeff_mul, coeff_mul]
  split_ifs with hw
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [← mem_splits.mp hp, isWordIn_mul] at hw
    rw [coeff_restrict, coeff_restrict, if_pos hw.1, if_pos hw.2]
  · refine (Finset.sum_eq_zero fun p hp => ?_).symm
    rw [← mem_splits.mp hp, isWordIn_mul, not_and_or] at hw
    rw [coeff_restrict, coeff_restrict]
    rcases hw with h | h
    · rw [if_neg h, zero_mul]
    · rw [if_neg h, mul_zero]

/-- `ρ_F S = S` exactly when every word in the support of `S` uses only letters of `F`. -/
theorem restrict_eq_self_iff {F : Set X} {S : NCPowerSeries X K} :
    restrict F S = S ↔ ∀ w, coeff w S ≠ 0 → IsWordIn F w := by
  classical
  refine ⟨fun h w hw => by_contra fun hF => hw ?_, fun h => ?_⟩
  · rw [← h, coeff_restrict, if_neg hF]
  · ext w
    rw [coeff_restrict]
    split_ifs with hw
    · rfl
    · exact (not_imp_comm.mp (h w) hw).symm

/-- A word in `F` is a word in any `G ⊇ F`. -/
theorem isWordIn_mono {F G : Set X} (hFG : F ⊆ G) {w : FreeMonoid X} (h : IsWordIn F w) :
    IsWordIn G w := fun a ha => hFG (h a ha)

variable (X K) in
/-- The series that only involve finitely many letters, a subalgebra of `K⟨⟨X⟩⟩`. -/
noncomputable def finiteLetters : Subalgebra K (NCPowerSeries X K) where
  carrier := {S | ∃ F : Set X, F.Finite ∧ ∀ w, coeff w S ≠ 0 → IsWordIn F w}
  mul_mem' := by
    rintro S T ⟨F, hF, hS⟩ ⟨G, hG, hT⟩
    refine ⟨F ∪ G, hF.union hG, fun w hw => ?_⟩
    rw [coeff_mul] at hw
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [← mem_splits.mp hp, isWordIn_mul]
    exact ⟨isWordIn_mono Set.subset_union_left (hS _ (left_ne_zero_of_mul hne)),
      isWordIn_mono Set.subset_union_right (hT _ (right_ne_zero_of_mul hne))⟩
  add_mem' := by
    rintro S T ⟨F, hF, hS⟩ ⟨G, hG, hT⟩
    refine ⟨F ∪ G, hF.union hG, fun w hw => ?_⟩
    rw [coeff_add] at hw
    by_cases h : coeff w S = 0
    · rw [h, zero_add] at hw
      exact isWordIn_mono Set.subset_union_right (hT w hw)
    · exact isWordIn_mono Set.subset_union_left (hS w h)
  algebraMap_mem' c := by
    classical
    refine ⟨∅, Set.finite_empty, fun w hw => ?_⟩
    have hw1 : w = 1 := by
      by_contra h
      apply hw
      change c * (if w = 1 then (1 : K) else 0) = 0
      rw [if_neg h, mul_zero]
    subst hw1
    intro a ha
    simp at ha

/-- Every noncommutative polynomial involves only finitely many letters. -/
theorem polynomials_le_finiteLetters : polynomials ≤ finiteLetters X K := by
  intro S hS
  refine ⟨⋃ w ∈ (Function.support S), {a | a ∈ w.toList},
    hS.biUnion fun w _ => w.toList.finite_toSet, fun w hw a ha => ?_⟩
  exact Set.mem_biUnion (x := w) hw ha

/-- The inverse of an invertible series involving finitely many letters again involves finitely
many letters. -/
theorem inv_mem_finiteLetters {S : NCPowerSeries X K} (hS : S ∈ finiteLetters X K)
    (h : IsUnit S) : ((h.unit⁻¹ : (NCPowerSeries X K)ˣ) : NCPowerSeries X K) ∈
      finiteLetters X K := by
  obtain ⟨F, hF, hSF⟩ := hS
  refine ⟨F, hF, restrict_eq_self_iff.mp ?_⟩
  set U := ((h.unit⁻¹ : (NCPowerSeries X K)ˣ) : NCPowerSeries X K)
  calc restrict F U = (U * S) * restrict F U := by rw [h.val_inv_mul, one_mul]
    _ = U := by
      rw [mul_assoc, ← restrict_eq_self_iff.mpr hSF, ← restrict_mul, h.mul_val_inv,
        restrict_one, mul_one]

/-- Every rational series involves only finitely many letters. -/
theorem ratSubalgebra_le_finiteLetters : ratSubalgebra ≤ finiteLetters X K :=
  sInf_le ⟨polynomials_le_finiteLetters, fun _ hS h => inv_mem_finiteLetters hS h⟩

end Restrict

section Recognizable

variable {K : Type*} [CommRing K]

/-- The representation sending every letter to the matrix unit `E₀₁`. -/
noncomputable def letterUnitRep : FreeMonoid X →* Matrix (Fin 2) (Fin 2) K :=
  FreeMonoid.lift fun _ => Matrix.single 0 1 1

/-- `letterUnitRep w` is `1` on the empty word, `E₀₁` on a word of length one, and `0` on
longer words. -/
theorem letterUnitRep_apply (w : FreeMonoid X) :
    (letterUnitRep w : Matrix (Fin 2) (Fin 2) K) =
      if w.length = 0 then 1 else if w.length = 1 then Matrix.single 0 1 1 else 0 := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x w ih =>
    rw [map_mul, ih]
    simp only [letterUnitRep, FreeMonoid.lift_eval_of, FreeMonoid.length_mul,
      FreeMonoid.length_of]
    have hE : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) K) * Matrix.single 0 1 1 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rcases Nat.lt_trichotomy w.length 1 with hw | hw | hw
    · simp [show w.length = 0 by omega]
    · simp [hw, hE]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_zero]

/-- The series `∑_{x ∈ X} x` (coefficient `1` on the words of length one) is recognizable. -/
theorem isRecognizable_sum_letters :
    IsRecognizable (fun w => if w.length = 1 then 1 else 0 : NCPowerSeries X K) := by
  refine ⟨2, by norm_num, letterUnitRep, Pi.single 0 1, Pi.single 1 1, fun w hw => ?_⟩
  rw [letterUnitRep_apply, if_neg (mt FreeMonoid.length_eq_zero.mp hw)]
  change (if w.length = 1 then (1 : K) else 0) = _
  split_ifs <;> simp

/-- Over an infinite alphabet `X` the series `∑_{x ∈ X} x` is not rational. -/
theorem not_isRational_sum_letters_of_infinite [Nontrivial K] [Infinite X] :
    ¬ IsRational (fun w => if w.length = 1 then 1 else 0 : NCPowerSeries X K) := by
  intro h
  obtain ⟨F, hF, hS⟩ := ratSubalgebra_le_finiteLetters h
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset hF.toFinset
  have := hS (FreeMonoid.of x) (by
    change (if (FreeMonoid.of x).length = 1 then (1 : K) else 0) ≠ 0
    simp)
  exact hx (hF.mem_toFinset.mpr (this x (by simp)))

end Recognizable

end NCPowerSeries

end EnumerativeCombinatorics
