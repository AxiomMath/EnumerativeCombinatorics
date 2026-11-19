/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.LatticePath.LindstromGesselViennot

/-!
# Crossing lattice paths meet

Two lattice paths in `ℕ²` with steps `(1, 0)`, `(0, -1)`, starting at the same height and
ending at height `0`, whose starting points and end points are in opposite orders, have a
common vertex. Consequently, when `α` and `β` are strictly decreasing, there is no
nonintersecting `n`-path of type `(α ∘ w, β, γ, δ)` with constant `γ`, `δ = 0` and `w ≠ 1`:
this is the hypothesis of the Lindström-Gessel-Viennot theorem
(`EnumerativeCombinatorics.nonintersectingWeight_eq_det`) in the First Proof of the Jacobi-Trudi
identity (Theorem 7.16.1 of Stanley, *Enumerative Combinatorics* Vol. 2).

The argument compares the two paths along the antidiagonals `x - y = const`: each path meets
each antidiagonal of its range in exactly one vertex, and the difference of the abscissas of the
two paths along their common antidiagonals changes by at most one at each step and changes sign,
so it vanishes somewhere (a discrete intermediate value theorem).

## Main results

* `EnumerativeCombinatorics.exists_eq_zero_of_sub_one_le`: the discrete intermediate
  value theorem.
* `EnumerativeCombinatorics.exists_vertex_eq_of_cross`: crossing paths meet.
* `EnumerativeCombinatorics.nonintersectingNPaths_comp_perm_eq_empty`: no
  nonintersecting `n`-path of a permuted type exists.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- A discrete intermediate value theorem: an integer sequence that starts `≥ 0`, is `≤ 0` at
`m`, and decreases by at most one at each step, vanishes at some `j ≤ m`. -/
theorem exists_eq_zero_of_sub_one_le {f : ℕ → ℤ} {m : ℕ} (h0 : 0 ≤ f 0) (hm : f m ≤ 0)
    (hstep : ∀ j < m, f j - 1 ≤ f (j + 1)) : ∃ j ≤ m, f j = 0 := by
  induction m with
  | zero => exact ⟨0, le_rfl, le_antisymm hm h0⟩
  | succ m ih =>
    by_cases h : f m ≤ 0
    · obtain ⟨j, hj, hj'⟩ := ih h fun j hj => hstep j (by omega)
      exact ⟨j, by omega, hj'⟩
    · exact ⟨m + 1, le_rfl, le_antisymm hm (by have := hstep m (by omega); omega)⟩

variable {p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}

/-- Along a right-down path, `x - y` at vertex number `r ≤ k` exceeds its initial value by `r`,
and `y` never exceeds its initial value. -/
theorem clamp_sub_of_isRightDownPath (hp : IsRightDownPath p) {r : ℕ} (hr : r ≤ p.1) :
    pathVertexClamp p r 0 - pathVertexClamp p r 1 = p.2 0 0 - p.2 0 1 + r ∧
      pathVertexClamp p r 1 ≤ p.2 0 1 := by
  rw [pathVertexClamp_of_le hr]
  exact hp.1.sub_eq_and_le_of_rightDown ⟨r, Nat.lt_succ_of_le hr⟩

/-- The vertices of a right-down path have nonnegative coordinates. -/
theorem clamp_nonneg_of_isRightDownPath (hp : IsRightDownPath p) (r : ℕ) (j : Fin 2) :
    0 ≤ pathVertexClamp p r j :=
  hp.2 _ j

/-- One step of a right-down path: its abscissa grows by `0` or `1`. -/
theorem clamp_step_of_isRightDownPath (hp : IsRightDownPath p) (r : ℕ) :
    pathVertexClamp p r 0 ≤ pathVertexClamp p (r + 1) 0 ∧
      pathVertexClamp p (r + 1) 0 ≤ pathVertexClamp p r 0 + 1 := by
  by_cases hr : r < p.1
  · rw [pathVertexClamp_of_le hr.le, pathVertexClamp_of_le (Nat.succ_le_of_lt hr)]
    have h := hp.1 ⟨r, hr⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h
    all_goals
      have h0 := congrFun h 0
      simp only [Pi.sub_apply, Matrix.cons_val_zero, Fin.succ_mk, Fin.castSucc_mk] at h0
      simp only [Nat.succ_eq_add_one]
      constructor <;> omega
  · rw [pathVertexClamp_of_length_le (not_lt.mp hr),
      pathVertexClamp_of_length_le (by omega : p.1 ≤ r + 1)]
    omega

/-- The length of a right-down path from height `c` to height `0` with abscissas `b` and `a`. -/
theorem length_eq_of_isRightDownPath (hp : IsRightDownPath p) {a b c : ℕ}
    (h0 : p.2 0 = ![(b : ℤ), c]) (hl : p.2 (Fin.last p.1) = ![(a : ℤ), 0]) :
    (p.1 : ℤ) = a - b + c := by
  have h := (clamp_sub_of_isRightDownPath hp le_rfl).1
  rw [pathVertexClamp_of_length_le le_rfl, hl, h0] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  linarith

/-- Two right-down paths from height `c` to height `0`, the first starting to the left of the
second and ending to its right, have a common vertex. -/
theorem exists_vertex_eq_of_cross {P Q : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    (hP : IsRightDownPath P) (hQ : IsRightDownPath Q) {a₁ a₂ b₁ b₂ c : ℕ}
    (hP0 : P.2 0 = ![(b₁ : ℤ), c]) (hPl : P.2 (Fin.last P.1) = ![(a₁ : ℤ), 0])
    (hQ0 : Q.2 0 = ![(b₂ : ℤ), c]) (hQl : Q.2 (Fin.last Q.1) = ![(a₂ : ℤ), 0])
    (hb : b₁ < b₂) (ha : a₂ < a₁) : ∃ s t, P.2 s = Q.2 t := by
  have hkP := length_eq_of_isRightDownPath hP hP0 hPl
  have hkQ := length_eq_of_isRightDownPath hQ hQ0 hQl
  set g := b₂ - b₁ with hg
  have hP00 : P.2 0 0 = b₁ := by rw [hP0]; rfl
  have hP01 : P.2 0 1 = c := by rw [hP0]; rfl
  have hQ00 : Q.2 0 0 = b₂ := by rw [hQ0]; rfl
  have hQ01 : Q.2 0 1 = c := by rw [hQ0]; rfl
  set f : ℕ → ℤ := fun j => pathVertexClamp Q j 0 - pathVertexClamp P (j + g) 0 with hf
  obtain ⟨j, hj, hfj⟩ : ∃ j ≤ Q.1, f j = 0 := by
    refine exists_eq_zero_of_sub_one_le ?_ ?_ fun j _ => ?_
    · have h1 := clamp_sub_of_isRightDownPath hP (r := g) (by omega)
      have hQ0' : pathVertexClamp Q 0 0 = b₂ := by
        rw [pathVertexClamp_of_le (Nat.zero_le _)]
        exact hQ00
      simp only [hf, zero_add, hQ0']
      rw [hP00, hP01] at h1
      omega
    · have h1 := clamp_sub_of_isRightDownPath hP (r := Q.1 + g) (by omega)
      have h2 := clamp_nonneg_of_isRightDownPath hP (Q.1 + g) 1
      have hQl' : pathVertexClamp Q Q.1 0 = a₂ := by
        rw [pathVertexClamp_of_length_le le_rfl, hQl]
        rfl
      simp only [hf, hQl']
      rw [hP00, hP01] at h1
      push_cast at h1
      omega
    · have h1 := clamp_step_of_isRightDownPath hQ j
      have h2 := clamp_step_of_isRightDownPath hP (j + g)
      simp only [hf, show j + 1 + g = j + g + 1 by omega]
      omega
  have hPv := clamp_sub_of_isRightDownPath hP (r := j + g) (by omega)
  have hQv := clamp_sub_of_isRightDownPath hQ (r := j) hj
  rw [hP00, hP01] at hPv
  rw [hQ00, hQ01] at hQv
  refine ⟨⟨min (j + g) P.1, Nat.lt_succ_of_le (min_le_right _ _)⟩,
    ⟨min j Q.1, Nat.lt_succ_of_le (min_le_right _ _)⟩, ?_⟩
  change pathVertexClamp P (j + g) = pathVertexClamp Q j
  simp only [hf] at hfj
  funext i
  fin_cases i
  · simp only [Fin.zero_eta]
    omega
  · simp only [Fin.mk_one]
    push_cast at hPv
    omega

/-- If `α` and `β` are strictly decreasing and `w ≠ 1`, there is no nonintersecting `n`-path of
type `(α ∘ w, β, c, 0)`: two of its paths would have to cross. -/
theorem nonintersectingNPaths_comp_perm_eq_empty {n : ℕ} {α β : Fin n → ℕ}
    (hα : StrictAnti α) (hβ : StrictAnti β) (c : ℕ) {w : Equiv.Perm (Fin n)} (hw : w ≠ 1) :
    nonintersectingNPaths (α ∘ w) β (fun _ => c) ((fun _ => 0) ∘ w) = ∅ := by
  obtain ⟨i, k, hik, hw'⟩ : ∃ i k, i < k ∧ w k < w i := by
    by_contra h
    push Not at h
    refine hw (Equiv.ext fun i => ?_)
    have hmono : StrictMono w := fun i k hik =>
      lt_of_le_of_ne (h i k hik) fun he => hik.ne (w.injective he)
    exact congrFun hmono.eq_id i
  ext L
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hL, hni⟩
  obtain ⟨hpk, hk0, hkl⟩ := hL k
  obtain ⟨hpi, hi0, hil⟩ := hL i
  simp only [Function.comp_apply] at hk0 hkl hi0 hil
  obtain ⟨s, t, hst⟩ := exists_vertex_eq_of_cross hpk hpi hk0 hkl hi0 hil (hβ hik) (hα hw')
  exact hni ⟨k, i, hik.ne', s, t, hst⟩

end EnumerativeCombinatorics
