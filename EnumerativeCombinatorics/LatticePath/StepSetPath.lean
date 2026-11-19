/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Basic

/-!
# Lattice paths in the plane (Proposition 6.3.7)

The lattice-path objects of Section 6.3 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 184 — the numbers `N_S(m, n; l)` and `N_S(m, n)` of `S`-paths and their
generating functions `F_S(s, t; z)` and `G_S(s, t)` — are in
`EnumerativeCombinatorics.Definitions`. Their generating functions:

* the set of `S`-paths of length `l` from `(0, 0)` to `(m, n)` is finite, and there is none
  longer than `m + n` when `(0, 0) ∉ S`;
* `∑_{m,n} N_S(m, n; l) sᵐ tⁿ = (∑_{(i,j) ∈ S} sⁱ tʲ)ˡ`;
* Proposition 6.3.7: `F_S(s, t; z) = 1 / (1 - z ∑_{(i,j) ∈ S} sⁱ tʲ)`, and, if `(0, 0) ∉ S`,
  `G_S(s, t) = 1 / (1 - ∑_{(i,j) ∈ S} sⁱ tʲ)`.

The series have integer coefficients, so `1 / (1 - A)` is written with the denominator cleared:
`F * (1 - A) = 1`. The step series `∑_{(i,j) ∈ S} sⁱ tʲ` is Chapter 4's `setGF` of the
exponent vectors `(i, j)`, and of `(i, j, 0)` in the three variables `s, t, z`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-- For every `S ⊆ ℕ × ℕ`, the set of `S`-paths of length `l` from `(0, 0)` to `(m, n)` is
finite (p. 184), so that `N_S(m, n; l)` counts it. -/
@[enumerative_combinatorics "lem_6_3_p184_paths_finite"]
theorem setOf_paths_finite (S : Set (ℕ × ℕ)) (m n l : ℕ) :
    {σ : Fin l → ℕ × ℕ | (∀ i, σ i ∈ S) ∧ ∑ i, σ i = (m, n)}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin l => Set.Iic m ×ˢ Set.Iic n)
    (fun _ => (Set.finite_Iic m).prod (Set.finite_Iic n))).subset ?_
  rintro σ ⟨-, hσ⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_prod, Set.mem_Iic, forall_const]
  intro i
  have h1 : ∑ j, (σ j).1 = m := by rw [← Prod.fst_sum, hσ]
  have h2 : ∑ j, (σ j).2 = n := by rw [← Prod.snd_sum, hσ]
  exact ⟨h1 ▸ Finset.single_le_sum (f := fun j => (σ j).1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i),
    h2 ▸ Finset.single_le_sum (f := fun j => (σ j).2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)⟩

/-- If `(0, 0) ∉ S` and `l > m + n`, there is no `S`-path of length `l` from `(0, 0)` to
`(m, n)`: `N_S(m, n; l) = 0` (p. 184). -/
@[enumerative_combinatorics "lem_6_3_p184_numPaths_eq_zero"]
theorem numPaths_eq_zero_of_lt {S : Set (ℕ × ℕ)} (h00 : (0, 0) ∉ S) {m n l : ℕ}
    (hl : m + n < l) : numPaths S m n l = 0 := by
  rw [numPaths, Set.ncard_eq_zero (setOf_paths_finite S m n l)]
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hS hσ
  have h1 : ∑ j, (σ j).1 = m := by rw [← Prod.fst_sum, hσ]
  have h2 : ∑ j, (σ j).2 = n := by rw [← Prod.snd_sum, hσ]
  have key : ∑ _j : Fin l, 1 ≤ ∑ j, ((σ j).1 + (σ j).2) := Finset.sum_le_sum fun j _ => by
    by_contra hlt
    have hj : σ j = (0, 0) := Prod.ext (show (σ j).1 = 0 by omega) (show (σ j).2 = 0 by omega)
    exact h00 (hj ▸ hS j)
  rw [Finset.sum_add_distrib, h1, h2] at key
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at key
  omega

private lemma numPaths_eq_card (S : Set (ℕ × ℕ)) (m n l : ℕ) :
    numPaths S m n l = (setOf_paths_finite S m n l).toFinset.card :=
  Set.ncard_eq_toFinset_card _ _

/-- There is one `S`-path of length `0`, to `(0, 0)`: `N_S(m, n; 0) = [m = n = 0]`. -/
lemma numPaths_zero (S : Set (ℕ × ℕ)) (m n : ℕ) :
    numPaths S m n 0 = if m = 0 ∧ n = 0 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [numPaths, Set.ncard_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext σ
    simp [Subsingleton.elim σ Fin.elim0]
    rfl
  · rw [numPaths, Set.ncard_eq_zero (setOf_paths_finite S m n 0)]
    ext σ
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h'
    exact h ⟨(congrArg Prod.fst h').symm, (congrArg Prod.snd h').symm⟩

/-- Every exponent vector in the two variables `s, t` is `single 0 (e 0) + single 1 (e 1)`. -/
theorem _root_.Finsupp.single_zero_add_single_one (e : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) = e := by
  ext i
  fin_cases i <;> simp

open Classical in
/-- The `S`-paths of length `l + 1` to `e` are the `S`-paths of length `l` to `p.1` followed by
a last step `p.2 ∈ S`, over the antidiagonal pairs `p` of `e`. -/
theorem paths_toFinset_succ_eq_biUnion (S : Set (ℕ × ℕ)) (l : ℕ) (e : Fin 2 →₀ ℕ) :
    (setOf_paths_finite S (e 0) (e 1) (l + 1)).toFinset =
      ((Finset.HasAntidiagonal.antidiagonal e).filter (fun p => (p.2 0, p.2 1) ∈ S)).biUnion
        (fun p => (setOf_paths_finite S (p.1 0) (p.1 1) l).toFinset.image
          (fun τ => (Fin.snoc τ (p.2 0, p.2 1) : Fin (l + 1) → ℕ × ℕ))) := by
  ext σ
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_biUnion,
    Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_image]
  constructor
  · rintro ⟨hS, hσ⟩
    refine ⟨(Finsupp.single 0 (∑ i, Fin.init σ i).1 + Finsupp.single 1 (∑ i, Fin.init σ i).2,
      Finsupp.single 0 (σ (Fin.last l)).1 + Finsupp.single 1 (σ (Fin.last l)).2),
      ⟨?_, by simpa using hS (Fin.last l)⟩, Fin.init σ, ⟨fun i => hS _, by simp⟩, ?_⟩
    · rw [Fin.sum_univ_castSucc] at hσ
      rw [← Finsupp.single_zero_add_single_one e]
      ext i
      fin_cases i
      · simpa [Fin.init] using congrArg Prod.fst hσ
      · simpa [Fin.init] using congrArg Prod.snd hσ
    · simp
  · rintro ⟨p, ⟨hp, hpS⟩, τ, ⟨hτS, hτ⟩, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hpS
      · simpa using hτS j
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hτ, ← hp, Prod.mk_add_mk,
        Finsupp.coe_add, Pi.add_apply]

open Classical in
/-- Peeling off the last step: `N_S(m, n; l + 1) = ∑_{(i,j) ∈ S} N_S(m - i, n - j; l)`, written
as a sum over the antidiagonal of the exponent vector `(m, n)`. -/
theorem numPaths_succ (S : Set (ℕ × ℕ)) (l : ℕ) (e : Fin 2 →₀ ℕ) :
    (numPaths S (e 0) (e 1) (l + 1) : ℤ) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
        (numPaths S (p.1 0) (p.1 1) l : ℤ) * if (p.2 0, p.2 1) ∈ S then 1 else 0 := by
  have hcard := numPaths_eq_card S (e 0) (e 1) (l + 1)
  rw [paths_toFinset_succ_eq_biUnion, Finset.card_biUnion, Finset.sum_filter] at hcard
  · rw [hcard, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [Finset.card_image_of_injective _ (fun a b h => ?_), ← numPaths_eq_card, mul_one]
      simpa using congrArg Fin.init h
    · simp
  · intro p hp p' hp' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ hσ hσ'
    simp only [Finset.mem_image] at hσ hσ'
    obtain ⟨τ, -, rfl⟩ := hσ
    obtain ⟨τ', -, h⟩ := hσ'
    have h2' : (p'.2 0, p'.2 1) = (p.2 0, p.2 1) := by
      simpa using congrArg (· (Fin.last l)) h
    have h2 : p'.2 = p.2 := by
      rw [Prod.mk.injEq] at h2'
      rw [← Finsupp.single_zero_add_single_one p'.2, ← Finsupp.single_zero_add_single_one p.2,
        h2'.1, h2'.2]
    simp only [Finset.coe_filter, Finset.HasAntidiagonal.mem_antidiagonal,
      Set.mem_ofPred_eq] at hp hp'
    apply hne
    have h1 : p.1 = p'.1 := by
      have := hp.1.trans hp'.1.symm
      rw [h2] at this
      exact add_right_cancel this
    exact Prod.ext h1 h2.symm

open Classical in
/-- The coefficient of `x^d` in `setGF G` is `1` if `d ∈ G` and `0` otherwise. -/
lemma coeff_setGF {ι : Type*} (G : Set (ι → ℕ)) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (setGF G) = if ⇑d ∈ G then 1 else 0 :=
  rfl

/-- The coefficient of `s^m t^n x^l` in `pathGF S` is `N_S(m, n; l)`. -/
lemma coeff_pathGF (S : Set (ℕ × ℕ)) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (pathGF S) = numPaths S (d 0) (d 1) (d 2) :=
  rfl

/-- The coefficient of `s^m t^n` in `pathTotalGF S` is `N_S(m, n)`. -/
lemma coeff_pathTotalGF (S : Set (ℕ × ℕ)) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (pathTotalGF S) = numPathsTotal S (d 0) (d 1) :=
  rfl

private lemma numPaths_zero_eq_ite (S : Set (ℕ × ℕ)) (e : Fin 2 →₀ ℕ) :
    (numPaths S (e 0) (e 1) 0 : ℤ) = if e = 0 then 1 else 0 := by
  rw [numPaths_zero]
  have : e = 0 ↔ e 0 = 0 ∧ e 1 = 0 := by
    rw [Finsupp.ext_iff, Fin.forall_fin_two]
    simp
  by_cases h : e 0 = 0 ∧ e 1 = 0 <;> simp [h, this]

/-- For fixed `l`, `∑_{m,n} N_S(m, n; l) sᵐ tⁿ = (∑_{(i,j) ∈ S} sⁱ tʲ)ˡ` (p. 184, proof of
Proposition 6.3.7): the coefficient of `sᵐ tⁿ` in the `l`-th power of the step series is
`N_S(m, n; l)`. -/
@[enumerative_combinatorics "lem_6_3_p184_coeff_step_pow"]
theorem coeff_setGF_pow (S : Set (ℕ × ℕ)) (l : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (setGF {v : Fin 2 → ℕ | (v 0, v 1) ∈ S} ^ l) =
      numPaths S (e 0) (e 1) l := by
  classical
  induction l generalizing e with
  | zero =>
    rw [pow_zero, MvPowerSeries.coeff_one, numPaths_zero_eq_ite]
  | succ l ih =>
    rw [pow_succ, MvPowerSeries.coeff_mul, numPaths_succ]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ih, coeff_setGF]
    simp

/-- When `(0, 0) ∉ S`, the sum `N_S(m, n) = ∑_l N_S(m, n; l)` may be taken over any range
`l < N` with `m + n < N`. -/
theorem numPathsTotal_eq_sum_range {S : Set (ℕ × ℕ)} (h00 : (0, 0) ∉ S) {m n N : ℕ}
    (hN : m + n < N) : numPathsTotal S m n = ∑ l ∈ Finset.range N, numPaths S m n l := by
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Function.mem_support] at hl
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (numPaths_eq_zero_of_lt h00 (by omega))

open Classical in
/-- When `(0, 0) ∉ S`, peeling off the last step gives
`N_S(m, n) = [m = n = 0] + ∑_{(i,j) ∈ S} N_S(m - i, n - j)`. -/
theorem numPathsTotal_eq {S : Set (ℕ × ℕ)} (h00 : (0, 0) ∉ S) (e : Fin 2 →₀ ℕ) :
    (numPathsTotal S (e 0) (e 1) : ℤ) = (if e = 0 then 1 else 0) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
        (numPathsTotal S (p.1 0) (p.1 1) : ℤ) * if (p.2 0, p.2 1) ∈ S then 1 else 0 := by
  rw [numPathsTotal_eq_sum_range h00 (N := e 0 + e 1 + 1) (by omega), Finset.sum_range_succ',
    Nat.cast_add, Nat.cast_sum, add_comm]
  congr 1
  · rw [numPaths_zero_eq_ite]
  · simp_rw [numPaths_succ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_mul]
    split_ifs with hS
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h0 : p.1 0 + p.2 0 = e 0 := by simpa using DFunLike.congr_fun hp 0
      have h1 : p.1 1 + p.2 1 = e 1 := by simpa using DFunLike.congr_fun hp 1
      have hne : ¬(p.2 0 = 0 ∧ p.2 1 = 0) := by
        rintro ⟨ha, hb⟩
        rw [ha, hb] at hS
        exact h00 hS
      rw [numPathsTotal_eq_sum_range h00 (N := e 0 + e 1) (by omega), Nat.cast_sum]
    · simp

open Classical in
/-- The one-step recursion for `F_S(s, t; z)`: the coefficient of `sᵐ tⁿ zˡ` in
`F_S(s, t; z) ∑_{(i,j) ∈ S} sⁱ tʲ` is `N_S(m, n; l + 1)`. -/
theorem numPaths_succ_eq_coeff_pathGF_mul (S : Set (ℕ × ℕ)) (d : Fin 3 →₀ ℕ) :
    (numPaths S (d 0) (d 1) (d 2 + 1) : ℤ) = MvPowerSeries.coeff d
      (pathGF S * setGF {v : Fin 3 → ℕ | v 2 = 0 ∧ (v 0, v 1) ∈ S}) := by
  rw [MvPowerSeries.coeff_mul]
  set f : Fin 2 →₀ ℕ := Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) with hf
  have hf0 : f 0 = d 0 := by simp [hf]
  have hf1 : f 1 = d 1 := by simp [hf]
  rw [← hf0, ← hf1, numPaths_succ]
  have hfilt : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        MvPowerSeries.coeff p.1 (pathGF S) *
          MvPowerSeries.coeff p.2 (setGF {v : Fin 3 → ℕ | v 2 = 0 ∧ (v 0, v 1) ∈ S}) =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).filter (fun p => p.2 2 = 0),
        MvPowerSeries.coeff p.1 (pathGF S) *
          MvPowerSeries.coeff p.2 (setGF {v : Fin 3 → ℕ | v 2 = 0 ∧ (v 0, v 1) ∈ S}) := by
    refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
    by_contra h2
    apply hp
    rw [coeff_setGF, if_neg (by simp [h2]), mul_zero]
  rw [hfilt]
  refine Finset.sum_nbij'
    (fun q => (Finsupp.single 0 (q.1 0) + Finsupp.single 1 (q.1 1) + Finsupp.single 2 (d 2),
      Finsupp.single 0 (q.2 0) + Finsupp.single 1 (q.2 1)))
    (fun p => (Finsupp.single 0 (p.1 0) + Finsupp.single 1 (p.1 1),
      Finsupp.single 0 (p.2 0) + Finsupp.single 1 (p.2 1))) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have h0 : q.1 0 + q.2 0 = d 0 := by simpa [hf] using DFunLike.congr_fun hq 0
    have h1 : q.1 1 + q.2 1 = d 1 := by simpa [hf] using DFunLike.congr_fun hq 1
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    refine ⟨?_, by simp⟩
    ext i
    fin_cases i <;> simp [h0, h1]
  · intro p hp
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h0 : p.1 0 + p.2 0 = d 0 := by simpa using DFunLike.congr_fun hp.1 0
    have h1 : p.1 1 + p.2 1 = d 1 := by simpa using DFunLike.congr_fun hp.1 1
    simp only [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i
    fin_cases i <;> simp [hf, h0, h1]
  · intro q _
    simp [Finsupp.single_zero_add_single_one]
  · intro p hp
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h2 : p.1 2 + p.2 2 = d 2 := by simpa using DFunLike.congr_fun hp.1 2
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [hp.2] at h2 ⊢
      omega
    · ext i
      fin_cases i <;> simp [hp.2]
  · intro q _
    rw [coeff_pathGF, coeff_setGF]
    simp

/-- **Proposition 6.3.7**, first part. For every `S ⊆ ℕ × ℕ`,
`F_S(s, t; z) = 1 / (1 - z ∑_{(i,j) ∈ S} sⁱ tʲ)`. -/
@[enumerative_combinatorics "prop_6_3_7a"]
theorem pathGF_mul_one_sub (S : Set (ℕ × ℕ)) :
    pathGF S * (1 - MvPowerSeries.X 2 * setGF {v : Fin 3 → ℕ | v 2 = 0 ∧ (v 0, v 1) ∈ S}) =
      1 := by
  classical
  have hX : pathGF S * (MvPowerSeries.X 2 * setGF {v : Fin 3 → ℕ | v 2 = 0 ∧ (v 0, v 1) ∈ S}) =
      MvPowerSeries.monomial (Finsupp.single 2 1) 1 *
        (pathGF S * setGF {v : Fin 3 → ℕ | v 2 = 0 ∧ (v 0, v 1) ∈ S}) := by
    rw [mul_left_comm]
    rfl
  ext e
  rw [mul_sub, mul_one, map_sub, hX, MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_one,
    coeff_pathGF]
  rcases hk : e 2 with _ | k
  · rw [if_neg (by rw [Finsupp.single_le_iff]; omega), sub_zero, numPaths_zero]
    by_cases h0 : e 0 = 0 ∧ e 1 = 0
    · have he : e = 0 := by
        ext i
        fin_cases i <;> simp [h0.1, h0.2, hk]
      simp [he]
    · have he : e ≠ 0 := by
        rintro rfl
        simp at h0
      simp [h0, he]
  · have he : e ≠ 0 := by
      rintro rfl
      simp at hk
    rw [if_pos (by rw [Finsupp.single_le_iff]; omega), if_neg he, one_mul, sub_eq_zero]
    convert numPaths_succ_eq_coeff_pathGF_mul S (e - Finsupp.single 2 1) using 3 <;> simp [hk]

/-- **Proposition 6.3.7**, second part. If `S ⊆ ℕ × ℕ` and `(0, 0) ∉ S`, then
`G_S(s, t) = 1 / (1 - ∑_{(i,j) ∈ S} sⁱ tʲ)`. -/
@[enumerative_combinatorics "prop_6_3_7b"]
theorem pathTotalGF_mul_one_sub {S : Set (ℕ × ℕ)} (h00 : (0, 0) ∉ S) :
    pathTotalGF S * (1 - setGF {v : Fin 2 → ℕ | (v 0, v 1) ∈ S}) = 1 := by
  classical
  ext e
  rw [mul_sub, mul_one, map_sub, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_one]
  rw [coeff_pathTotalGF, numPathsTotal_eq h00 e, add_sub_assoc, add_eq_left, sub_eq_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_setGF, coeff_pathTotalGF]
  simp

end EnumerativeCombinatorics
