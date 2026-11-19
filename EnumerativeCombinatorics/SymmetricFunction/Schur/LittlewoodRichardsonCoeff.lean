/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Schur.SkewAdjoint
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Kostka
public import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity

/-!
# Littlewood-Richardson coefficients (Section 7.15)

Lemmas for Section 7.15 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
p. 338. Since the Schur functions `s_λ`, `λ ⊢ N`, form an orthonormal basis of `Λᴺ`, every
`f ∈ Λᴺ` is `∑_{λ ⊢ N} ⟨f, s_λ⟩ s_λ`; applied to `s_μ s_ν` and to `s_{λ/ν}` this gives the
three expansions (7.64), which are in
this file.

Section 7.15 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 338: the
Littlewood-Richardson coefficient `c^λ_{μν} = ⟨s_λ, s_μ s_ν⟩` also equals `⟨s_{λ/ν}, s_μ⟩` and
`⟨s_{λ/μ}, s_ν⟩`, it is an integer, and it gives the three expansions (7.64):
`s_μ s_ν = ∑_λ c^λ_{μν} s_λ`, `s_{λ/ν} = ∑_μ c^λ_{μν} s_μ` and `s_{λ/μ} = ∑_ν c^λ_{μν} s_ν`.

The Littlewood-Richardson coefficient `lrCoeff` is in `EnumerativeCombinatorics.Definitions`.
Skew Schur functions `s_{λ/μ}` are `0` unless `μ ⊆ λ`, so every statement holds for all shapes;
the sums over all partitions `λ` are finite sums over the partitions of the one degree that can
contribute.

## Main results

* `EnumerativeCombinatorics.eq_sum_hallInner_smul_schurFun`: the expansion
  `f = ∑_{λ ⊢ N} ⟨f, s_λ⟩ s_λ` of a homogeneous symmetric function of degree `N`.
* `EnumerativeCombinatorics.skewSchurFun_eq_sum_hallInner_smul`: the expansion
  `s_{λ/ν} = ∑_{μ ⊢ |λ| - |ν|} ⟨s_{λ/ν}, s_μ⟩ s_μ`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][Stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries

section General

variable (R : Type*) [CommRing R]

/-- The Schur function `s_λ` lies in `Λ^{|λ|}_R`. -/
theorem schurFun_mem_symmetricFunctionsDeg_card_cells (lam : YoungDiagram) :
    schurFun R lam ∈ symmetricFunctionsDeg R lam.cells.card := by
  have h := skewSchurFun_mem_symmetricFunctionsDeg R (bot_le : ⊥ ≤ lam)
  rwa [skewSchurFun_bot, YoungDiagram.cells_bot, Finset.sdiff_empty] at h

/-- The product `s_μ s_ν` lies in `Λ^{|μ| + |ν|}_R`. -/
theorem schurFun_mul_schurFun_mem_symmetricFunctionsDeg (mu nu : YoungDiagram) :
    schurFun R mu * schurFun R nu ∈
      symmetricFunctionsDeg R (mu.cells.card + nu.cells.card) :=
  (symmetricFunctionsDeg_gradedMonoid R).mul_mem
    (schurFun_mem_symmetricFunctionsDeg_card_cells R mu)
    (schurFun_mem_symmetricFunctionsDeg_card_cells R nu)

/-- `⟨0, g⟩ = 0` for every series `g`. -/
theorem hallInner_zero_left (g : MvPowerSeries ℕ R) : hallInner R 0 g = 0 := by
  simp [hallInner]

/-- The scalar product is linear in its first argument on `Λ_R`. -/
theorem hallInner_sum_smul_left_of_mem {ι : Type*} (s : Finset ι) (c : ι → R)
    {g : ι → MvPowerSeries ℕ R} (hg : ∀ i, g i ∈ symmetricFunctions R)
    {h : MvPowerSeries ℕ R} (hh : h ∈ symmetricFunctions R) :
    hallInner R (∑ i ∈ s, c i • g i) h = ∑ i ∈ s, c i * hallInner R (g i) h := by
  obtain ⟨B, hB⟩ := exists_bilinForm_hallInner R
  have hsum : (∑ i ∈ s, c i • (⟨g i, hg i⟩ : symmetricFunctions R) : symmetricFunctions R) =
      ⟨∑ i ∈ s, c i • g i, Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (hg i) _⟩ := by
    ext1
    simp
  have := hB (∑ i ∈ s, c i • (⟨g i, hg i⟩ : symmetricFunctions R)) ⟨h, hh⟩
  rw [hsum] at this
  rw [← this, ← hsum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hB]

/-- The Schur functions of the partitions of `N` are orthonormal. -/
theorem hallInner_schurFun_youngDiagramOf_of_partition {N : ℕ} (lam mu : N.Partition) :
    hallInner R (schurFun R (youngDiagramOf lam)) (schurFun R (youngDiagramOf mu)) =
      if lam = mu then 1 else 0 := by
  rw [hallInner_schurFun R ⟨N, lam⟩ ⟨N, mu⟩]
  simp

/-- The expansion of an element of `Λᴺ_R` in a basis of Schur functions. -/
theorem coe_eq_sum_repr_smul_schurFun {N : ℕ}
    (b : Module.Basis N.Partition R (symmetricFunctionsDeg R N))
    (hb : ∀ lam, (b lam : MvPowerSeries ℕ R) = schurFun R (youngDiagramOf lam))
    (F : symmetricFunctionsDeg R N) :
    (F : MvPowerSeries ℕ R) =
      ∑ lam : N.Partition, b.repr F lam • schurFun R (youngDiagramOf lam) := by
  conv_lhs => rw [← b.sum_repr F]
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul, hb]

/-- A homogeneous symmetric function of degree `N` is `f = ∑_{λ ⊢ N} ⟨f, s_λ⟩ s_λ`. -/
theorem eq_sum_hallInner_smul_schurFun {N : ℕ} {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctionsDeg R N) :
    f = ∑ lam : N.Partition,
      hallInner R f (schurFun R (youngDiagramOf lam)) • schurFun R (youngDiagramOf lam) := by
  obtain ⟨b, hb⟩ := exists_basis_schurFun R N
  have hrepr : f = ∑ lam : N.Partition, b.repr ⟨f, hf⟩ lam • schurFun R (youngDiagramOf lam) :=
    coe_eq_sum_repr_smul_schurFun R b hb ⟨f, hf⟩
  have hcoeff : ∀ mu : N.Partition,
      hallInner R f (schurFun R (youngDiagramOf mu)) = b.repr ⟨f, hf⟩ mu := by
    intro mu
    conv_lhs => rw [hrepr]
    rw [hallInner_sum_smul_left_of_mem R _ _ (fun _ => schurFun_mem (R := R) _)
      (schurFun_mem (R := R) _)]
    simp [hallInner_schurFun_youngDiagramOf_of_partition]
  conv_lhs => rw [hrepr]
  simp [hcoeff]

end General

/-- The expansion `s_{λ/ν} = ∑_{μ ⊢ |λ| - |ν|} ⟨s_{λ/ν}, s_μ⟩ s_μ`, for all shapes `λ`, `ν`. -/
theorem skewSchurFun_eq_sum_hallInner_smul (lam nu : YoungDiagram) :
    skewSchurFun ℚ lam nu =
      ∑ mu : (lam.cells.card - nu.cells.card).Partition,
        hallInner ℚ (skewSchurFun ℚ lam nu) (schurFun ℚ (youngDiagramOf mu)) •
          schurFun ℚ (youngDiagramOf mu) := by
  by_cases h : nu ≤ lam
  · have hmem := skewSchurFun_mem_symmetricFunctionsDeg ℚ h
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr h)] at hmem
    exact eq_sum_hallInner_smul_schurFun ℚ hmem
  · simp [skewSchurFun_of_not_le ℚ h, hallInner_zero_left]

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

/-- The Littlewood-Richardson coefficient as a scalar product with a skew Schur function (p. 338):
`c^λ_{μν} = ⟨s_λ, s_μ s_ν⟩ = ⟨s_{λ/ν}, s_μ⟩ = ⟨s_{λ/μ}, s_ν⟩`, for all shapes `λ`, `μ`, `ν`. -/
@[enumerative_combinatorics "lem_7_15_p338_lrCoeff_eq"]
theorem lrCoeff_eq_hallInner_skewSchurFun (lam mu nu : YoungDiagram) :
    lrCoeff lam mu nu = hallInner ℚ (skewSchurFun ℚ lam nu) (schurFun ℚ mu) ∧
      lrCoeff lam mu nu = hallInner ℚ (skewSchurFun ℚ lam mu) (schurFun ℚ nu) := by
  have key : ∀ mu nu : YoungDiagram,
      hallInner ℚ (schurFun ℚ lam) (schurFun ℚ mu * schurFun ℚ nu) =
        hallInner ℚ (skewSchurFun ℚ lam nu) (schurFun ℚ mu) := by
    intro mu nu
    rw [hallInner_comm ℚ (schurFun_mem (R := ℚ) lam)
        (Subalgebra.mul_mem _ (schurFun_mem (R := ℚ) mu)
          (schurFun_mem (R := ℚ) nu)),
      hallInner_schurFun_mul_schurFun,
      hallInner_comm ℚ (schurFun_mem (R := ℚ) mu)
        (skewSchurFun_mem (R := ℚ) lam nu)]
  refine ⟨key mu nu, ?_⟩
  rw [lrCoeff, mul_comm, key nu mu]

/-- The Littlewood-Richardson coefficient `c^λ_{μν}` is an integer (p. 338). -/
@[enumerative_combinatorics "lem_7_15_p338_lrCoeff_int"]
theorem exists_lrCoeff_eq_intCast (lam mu nu : YoungDiagram) :
    ∃ c : ℤ, lrCoeff lam mu nu = c := by
  set N := mu.cells.card + nu.cells.card
  obtain ⟨b, hb⟩ := exists_basis_schurFun ℤ N
  set M := lam.cells.card
  obtain ⟨p, -, hp⟩ := (bijOn_youngDiagramOf M).surjOn
    (show lam ∈ {μ : YoungDiagram | μ.cells.card = M} from rfl)
  rw [← hp]
  set F : symmetricFunctionsDeg ℤ N :=
    ⟨_, schurFun_mul_schurFun_mem_symmetricFunctionsDeg ℤ mu nu⟩
  have hmap : ∀ lam : YoungDiagram,
      MvPowerSeries.map (Int.castRingHom ℚ) (schurFun ℤ lam) = schurFun ℚ lam := by
    intro lam
    ext d
    rw [MvPowerSeries.coeff_map]
    exact Int.cast_natCast _
  have hZ : schurFun ℤ mu * schurFun ℤ nu =
      ∑ i : N.Partition, b.repr F i • schurFun ℤ (youngDiagramOf i) :=
    coe_eq_sum_repr_smul_schurFun ℤ b hb F
  have hQ : schurFun ℚ mu * schurFun ℚ nu =
      ∑ i : N.Partition, (b.repr F i : ℚ) • schurFun ℚ (youngDiagramOf i) := by
    have := congrArg (MvPowerSeries.map (Int.castRingHom ℚ)) hZ
    simpa [map_sum, hmap, zsmul_eq_mul, Int.cast_smul_eq_zsmul] using this
  refine ⟨∑ i : N.Partition, b.repr F i * if (⟨N, i⟩ : Par) = ⟨M, p⟩ then 1 else 0, ?_⟩
  rw [lrCoeff, hallInner_comm ℚ (schurFun_mem (R := ℚ) _)
      (Subalgebra.mul_mem _ (schurFun_mem (R := ℚ) mu)
        (schurFun_mem (R := ℚ) nu)), hQ,
    hallInner_sum_smul_left_of_mem ℚ _ _ (fun _ => schurFun_mem (R := ℚ) _)
      (schurFun_mem (R := ℚ) _)]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hallInner_schurFun ℚ ⟨N, i⟩ ⟨M, p⟩]

/-- The first line of (7.64) (p. 338): `s_μ s_ν = ∑_λ c^λ_{μν} s_λ`, the sum over the partitions
`λ ⊢ |μ| + |ν|` (every other `c^λ_{μν}` is `0`). -/
@[enumerative_combinatorics "lem_7_15_p338_eq7_64a"]
theorem schurFun_mul_schurFun_eq_sum_lrCoeff_smul (mu nu : YoungDiagram) :
    schurFun ℚ mu * schurFun ℚ nu =
      ∑ lam : (mu.cells.card + nu.cells.card).Partition,
        lrCoeff (youngDiagramOf lam) mu nu • schurFun ℚ (youngDiagramOf lam) := by
  have hmem := schurFun_mul_schurFun_mem_symmetricFunctionsDeg ℚ mu nu
  conv_lhs => rw [eq_sum_hallInner_smul_schurFun ℚ hmem]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [lrCoeff, hallInner_comm ℚ hmem.1 (schurFun_mem (R := ℚ) _)]

/-- The second line of (7.64) (p. 338): `s_{λ/ν} = ∑_μ c^λ_{μν} s_μ`, the sum over the partitions
`μ ⊢ |λ| - |ν|` (every other `c^λ_{μν}` is `0`). When `|ν| > |λ|` both sides are `0`: the sum
is over `μ = ∅` and `c^λ_{∅ν} = ⟨s_λ, s_ν⟩ = 0`. -/
@[enumerative_combinatorics "lem_7_15_p338_eq7_64b"]
theorem skewSchurFun_eq_sum_lrCoeff_smul (lam nu : YoungDiagram) :
    skewSchurFun ℚ lam nu =
      ∑ mu : (lam.cells.card - nu.cells.card).Partition,
        lrCoeff lam (youngDiagramOf mu) nu • schurFun ℚ (youngDiagramOf mu) := by
  simp only [fun mu : YoungDiagram => (lrCoeff_eq_hallInner_skewSchurFun lam mu nu).1]
  exact skewSchurFun_eq_sum_hallInner_smul lam nu

/-- The third line of (7.64) (p. 338): `s_{λ/μ} = ∑_ν c^λ_{μν} s_ν`, the sum over the partitions
`ν ⊢ |λ| - |μ|` (every other `c^λ_{μν}` is `0`). When `|μ| > |λ|` both sides are `0`: the sum
is over `ν = ∅` and `c^λ_{μ∅} = ⟨s_λ, s_μ⟩ = 0`. -/
@[enumerative_combinatorics "lem_7_15_p338_eq7_64c"]
theorem skewSchurFun_eq_sum_lrCoeff_smul' (lam mu : YoungDiagram) :
    skewSchurFun ℚ lam mu =
      ∑ nu : (lam.cells.card - mu.cells.card).Partition,
        lrCoeff lam mu (youngDiagramOf nu) • schurFun ℚ (youngDiagramOf nu) := by
  simp only [fun nu : YoungDiagram => (lrCoeff_eq_hallInner_skewSchurFun lam mu nu).2]
  exact skewSchurFun_eq_sum_hallInner_smul lam mu

end EnumerativeCombinatorics
