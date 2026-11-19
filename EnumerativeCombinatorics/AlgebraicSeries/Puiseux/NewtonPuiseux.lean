/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.Puiseux.NewtonPolygon
public import EnumerativeCombinatorics.AlgebraicSeries.Puiseux.Substitution

/-!
# Fractional roots of monic polynomials over `K[[x]]`

Every monic polynomial of positive degree over `K[[x]]`, `K` algebraically closed of
characteristic zero, has a root in `K^fra((x))`: the Newton-Puiseux induction on the degree
(Stanley, *Enumerative Combinatorics* Vol. 2, p. 162).

## Main results

* `EnumerativeCombinatorics.exists_eval₂_powerSeriesToHahn_eq_zero`: a monic
  `Q ∈ K[[x]][y]` of positive degree has a root in `K^fra((x)) ⊆ HahnSeries ℚ K`; read in
  `K^fra((x))` this is `EnumerativeCombinatorics.exists_eval₂_powerSeriesToPuiseux_eq_zero`.

## Implementation notes

The induction is carried out in `HahnSeries ℚ K`, with membership in `K^fra((x))` tracked
separately: after the Tschirnhaus shift, either `Q = yⁿ` (root `0`), or the Newton-polygon step
gives `Q(x^N, x^m y) = x^{mn} g h` with `1 ≤ deg g < n`, and a root `ζ` of `g` yields the root
`x^{m/N} ζ(x^{1/N})` of `Q`, obtained by applying `x ↦ x^{1/N}` to `Q(x^N, x^m ζ) = 0`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

variable (K : Type*) [Field K]

/-- The embedding `K[[x]] → HahnSeries ℚ K`, through `K^fra((x))`. -/
noncomputable abbrev powerSeriesToHahn : K⟦X⟧ →+* HahnSeries ℚ K :=
  (puiseuxSubfield K).subtype.comp (powerSeriesToPuiseux K)

variable {K}

/-- The image of a power series in `HahnSeries ℚ K` lies in `K^fra((x))`. -/
theorem powerSeriesToHahn_mem (f : K⟦X⟧) : powerSeriesToHahn K f ∈ puiseuxSubfield K :=
  (powerSeriesToPuiseux K f).2

/-- `x ↦ x^{1/N}` undoes `x ↦ x^N`, as an identity of ring homomorphisms. -/
theorem rootSubst_comp_powerSeriesToHahn_comp_expand (N : ℕ+) :
    ((rootSubst K N).comp (powerSeriesToHahn K)).comp
        (PowerSeries.expand (N : ℕ) N.ne_zero).toRingHom = powerSeriesToHahn K :=
  RingHom.ext fun f => rootSubst_powerSeriesToPuiseux_expand N f

/-- A root of `Q(y - c)` shifted by `c` is a root of `Q`. -/
theorem eval₂_sub_of_eval₂_comp_eq_zero {Q : K⟦X⟧[X]} (c : K⟦X⟧) {η : HahnSeries ℚ K}
    (h : (Q.comp (Polynomial.X - Polynomial.C c)).eval₂ (powerSeriesToHahn K) η = 0) :
    Q.eval₂ (powerSeriesToHahn K) (η - powerSeriesToHahn K c) = 0 := by
  rw [eval₂_comp] at h
  simpa using h

/-- The Newton-polygon step lifts a fractional root: if `Q(x^N, x^m y) = x^{mn} g h` and `ζ` is
a fractional root of `g`, then `x^{m/N} ζ(x^{1/N})` is a fractional root of `Q`. -/
theorem exists_eval₂_eq_zero_of_map_expand_comp_eq_mul {Q g h : K⟦X⟧[X]} {N : ℕ} (hN : N ≠ 0)
    {m : ℕ}
    (hQ : (Q.map (PowerSeries.expand N hN).toRingHom).comp
          (Polynomial.C (PowerSeries.X ^ m) * Polynomial.X) =
        Polynomial.C (PowerSeries.X ^ (m * Q.natDegree)) * (g * h))
    {ζ : HahnSeries ℚ K} (hζ : ζ ∈ puiseuxSubfield K) (hg : g.eval₂ (powerSeriesToHahn K) ζ = 0) :
    ∃ η ∈ puiseuxSubfield K, Q.eval₂ (powerSeriesToHahn K) η = 0 := by
  set N' : ℕ+ := ⟨N, Nat.pos_of_ne_zero hN⟩
  refine ⟨rootSubst K N' (powerSeriesToHahn K (PowerSeries.X ^ m) * ζ),
    rootSubst_mem N' (mul_mem (powerSeriesToHahn_mem _) hζ), ?_⟩
  have h1 := congrArg (fun P => P.eval₂ (powerSeriesToHahn K) ζ) hQ
  simp only [eval₂_comp, eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, hg, zero_mul,
    mul_zero, eval₂_map] at h1
  have h2 := congrArg (rootSubst K N') h1
  have hE : ((rootSubst K N').comp (powerSeriesToHahn K)).comp
      (PowerSeries.expand N hN).toRingHom = powerSeriesToHahn K :=
    rootSubst_comp_powerSeriesToHahn_comp_expand N'
  rw [map_zero, hom_eval₂, ← RingHom.comp_assoc, hE] at h2
  exact h2

/-- The Newton-Puiseux induction on the degree `n`: every monic `Q ∈ K[[x]][y]` of degree
`n ≥ 1` has a root in `K^fra((x)) ⊆ HahnSeries ℚ K`. -/
theorem exists_eval₂_powerSeriesToHahn_eq_zero [IsAlgClosed K] [CharZero K] :
    ∀ (n : ℕ) {Q : K⟦X⟧[X]}, Q.natDegree = n → Q.Monic → 1 ≤ n →
      ∃ η ∈ puiseuxSubfield K, Q.eval₂ (powerSeriesToHahn K) η = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hdeg hQ hn
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · -- degree one: `Q = y + a₀`
    have h1 : Q.natDegree = 1 := by omega
    refine ⟨-powerSeriesToHahn K (Q.coeff 0), neg_mem (powerSeriesToHahn_mem _), ?_⟩
    rw [hQ.eq_X_add_C h1]
    simp
  -- the Tschirnhaus shift
  have hu : IsUnit (Q.natDegree : K⟦X⟧) := by
    have : IsUnit (PowerSeries.C (Q.natDegree : K)) :=
      (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (by omega))).map _
    simpa using this
  set c := ↑hu.unit⁻¹ * Q.coeff (Q.natDegree - 1)
  set Q₁ := Q.comp (Polynomial.X - Polynomial.C c) with hQ₁
  have hlin : (Polynomial.X - Polynomial.C c).Monic := monic_X_sub_C c
  have hQ₁m : Q₁.Monic := hQ.comp hlin (by rw [natDegree_X_sub_C]; exact one_ne_zero)
  have hQ₁d : Q₁.natDegree = n := by
    rw [hQ₁, natDegree_comp, natDegree_X_sub_C, mul_one, hdeg]
  have hQ₁c : Q₁.coeff (Q₁.natDegree - 1) = 0 := by
    rw [hQ₁d, ← hdeg]
    exact coeff_comp_X_sub_C_eq_zero hQ (by omega) hu
  suffices ∃ η ∈ puiseuxSubfield K, Q₁.eval₂ (powerSeriesToHahn K) η = 0 by
    obtain ⟨η, hη, h⟩ := this
    exact ⟨η - powerSeriesToHahn K c, sub_mem hη (powerSeriesToHahn_mem _),
      eval₂_sub_of_eval₂_comp_eq_zero c h⟩
  by_cases hX : Q₁ = Polynomial.X ^ Q₁.natDegree
  · refine ⟨0, zero_mem _, ?_⟩
    rw [hX, hQ₁d]
    simp [zero_pow (by omega : n ≠ 0)]
  obtain ⟨N, hN, m, g, h, hg, hh, hg1, hh1, hfac⟩ :=
    exists_map_expand_comp_eq_mul K hQ₁m (by omega) hQ₁c hX
  have hdeg' : g.natDegree + h.natDegree = n := by
    have := congrArg Polynomial.natDegree hfac
    rwa [natDegree_C_mul (pow_ne_zero _ PowerSeries.X_ne_zero), hg.natDegree_mul hh,
      natDegree_comp, hQ₁m.natDegree_map,
      natDegree_C_mul_X _ (pow_ne_zero _ PowerSeries.X_ne_zero), mul_one, hQ₁d, eq_comm] at this
  obtain ⟨ζ, hζ, hgζ⟩ := ih g.natDegree (by omega) rfl hg hg1
  exact exists_eval₂_eq_zero_of_map_expand_comp_eq_mul hN hfac hζ hgζ

end EnumerativeCombinatorics
