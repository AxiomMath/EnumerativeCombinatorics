/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Lattice charts

Basic facts about the integral vectors `intVec z ∈ ℝ^ι` and about lattice charts
`ψ : ℝ^d → aff(P)` of a set `P ⊆ ℝ^ι` (Section 4.6.2 of Stanley, *Enumerative Combinatorics*
Vol. 1, p. 569): integral vectors linearly independent over `ℤ` are linearly independent over
`ℝ`; the `ℤ`-span of the standard basis of `ℝ^d` is `ℤ^d`; for a lattice chart `ψ` and `n ∈ ℕ`,
the point `n ψ(x)` is integral exactly when `n x` is; and two lattice charts with the same domain
differ by an affine automorphism of `ℝ^d` whose linear part has determinant `±1`, so they give
the same volume to the preimage of any set.

## Main results

* `EnumerativeCombinatorics.linearIndependent_intVec`
* `EnumerativeCombinatorics.IsLatticeChart.exists_smul_eq_intVec_iff`
* `EnumerativeCombinatorics.IsLatticeChart.volume_preimage_eq`
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Pointwise

variable {ι : Type*}

/-- The map `intVec : ℤ^ι → ℝ^ι` is injective. -/
theorem intVec_injective : Function.Injective (intVec : (ι → ℤ) → ι → ℝ) := by
  intro a b h
  funext i
  simpa [intVec] using congrFun h i

/-- `intVec` sends the zero vector to the zero vector. -/
@[simp] theorem intVec_zero : intVec (0 : ι → ℤ) = 0 := by
  funext i
  simp [intVec]

/-- `intVec` is additive. -/
@[simp] theorem intVec_add (a b : ι → ℤ) : intVec (a + b) = intVec a + intVec b := by
  funext i
  simp [intVec]

/-- `intVec` commutes with subtraction. -/
@[simp] theorem intVec_sub (a b : ι → ℤ) : intVec (a - b) = intVec a - intVec b := by
  funext i
  simp [intVec]

/-- `intVec (k • a) = k • intVec a` for a natural number `k`. -/
@[simp] theorem intVec_nsmul (k : ℕ) (a : ι → ℤ) : intVec (k • a) = (k : ℝ) • intVec a := by
  funext i
  simp [intVec]

/-- `intVec (k • a) = k • intVec a` for an integer `k`. -/
@[simp] theorem intVec_zsmul (k : ℤ) (a : ι → ℤ) : intVec (k • a) = (k : ℝ) • intVec a := by
  funext i
  simp [intVec]

/-- `intVec` sends an integer linear combination `∑ k, c k • w k` to the real linear combination
`∑ k, c k • intVec (w k)`. -/
theorem intVec_sum_smul {κ : Type*} [Fintype κ] (c : κ → ℤ) (w : κ → ι → ℤ) :
    intVec (∑ k, c k • w k) = ∑ k, (c k : ℝ) • intVec (w k) := by
  funext i
  simp [intVec, Finset.sum_apply]

/-- If `M` is a matrix over a linearly ordered ring and `Mᵀ M c = 0`, then `M c = 0`. -/
theorem mulVec_eq_zero_of_transpose_mul_self_mulVec_eq_zero {R m n : Type*} [Fintype m]
    [Fintype n] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {M : Matrix m n R}
    {c : n → R} (h : (M.transpose * M).mulVec c = 0) : M.mulVec c = 0 := by
  have : M.mulVec c ⬝ᵥ M.mulVec c = c ⬝ᵥ (M.transpose * M).mulVec c := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec c M.transpose, Matrix.vecMul_transpose]
  rwa [h, dotProduct_zero, dotProduct_self_eq_zero] at this

/-- Integral vectors that are linearly independent over `ℤ` are linearly independent over `ℝ`. -/
theorem linearIndependent_intVec [Finite ι] {r : ℕ} (w : Fin r → ι → ℤ)
    (hw : LinearIndependent ℤ w) : LinearIndependent ℝ (fun k => intVec (w k)) := by
  classical
  have := Fintype.ofFinite ι
  let W : Matrix ι (Fin r) ℤ := Matrix.of fun i k => w k i
  have hWint : ∀ c : Fin r → ℤ, W.mulVec c = ∑ k, c k • w k := fun c => by
    funext i
    simp [W, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hWreal : ∀ c : Fin r → ℝ, (W.map (Int.cast : ℤ → ℝ)).mulVec c =
      ∑ k, c k • intVec (w k) := fun c => by
    funext i
    simp [W, Matrix.mulVec, dotProduct, Finset.sum_apply, intVec, mul_comm]
  have hdet : (W.transpose * W).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := mulVec_eq_zero_of_transpose_mul_self_mulVec_eq_zero hc
    rw [hWint] at this
    exact hc0 (funext (Fintype.linearIndependent_iff.1 hw c this))
  have hdetR : ((W.map (Int.cast : ℤ → ℝ)).transpose * W.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    have hmap : (W.map (Int.cast : ℤ → ℝ)).transpose * W.map (Int.cast : ℤ → ℝ) =
        (Int.castRingHom ℝ).mapMatrix (W.transpose * W) := by
      rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map]
      rfl
    rw [hmap, ← RingHom.map_det]
    exact (Int.cast_ne_zero (α := ℝ)).2 hdet
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ((W.map (Int.cast : ℤ → ℝ)).transpose * W.map (Int.cast : ℤ → ℝ)).mulVec g = 0 := by
    rw [← Matrix.mulVec_mulVec, hWreal, hg, Matrix.mulVec_zero]
  intro k
  by_contra hk
  exact hdetR (Matrix.exists_mulVec_eq_zero_iff.1
    ⟨g, fun h => hk (congrFun h k), hg'⟩)

/-- The `ℤ`-span of the standard basis of `ℝ^ι` is the set `ℤ^ι` of integral vectors. -/
theorem mem_span_int_basisFun_iff [Finite ι] (x : ι → ℝ) :
    x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) ↔ ∃ y : ι → ℤ, x = intVec y := by
  rw [Module.Basis.mem_span_iff_repr_mem ℤ]
  simp only [Pi.basisFun_repr, algebraMap_int_eq, eq_intCast, Set.mem_range]
  constructor
  · intro h
    choose y hy using h
    exact ⟨y, funext fun i => (hy i).symm⟩
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, rfl⟩

/-- An affine map `ℝ^d → ℝ^ι` is its linear part plus its value at `0`. -/
theorem affineMap_apply_eq_linear_add {d : ℕ} (ψ : (Fin d → ℝ) →ᵃ[ℝ] (ι → ℝ))
    (x : Fin d → ℝ) : ψ x = ψ.linear x + ψ 0 := by
  simpa using ψ.map_vadd 0 x

namespace IsLatticeChart

variable {P : Set (ι → ℝ)} {d : ℕ} {ψ : (Fin d → ℝ) →ᵃ[ℝ] (ι → ℝ)}

/-- A lattice chart sends `0` to an integral point. -/
theorem exists_eq_intVec_zero (hψ : IsLatticeChart P ψ) : ∃ q : ι → ℤ, ψ 0 = intVec q :=
  (hψ.2.2 0).2 ⟨0, intVec_zero.symm⟩

/-- For a lattice chart `ψ` and `n ∈ ℕ`, `n ψ(x)` is integral if and only if `n x` is. -/
theorem exists_smul_eq_intVec_iff (hψ : IsLatticeChart P ψ) (n : ℕ) (x : Fin d → ℝ) :
    (∃ z : ι → ℤ, (n : ℝ) • ψ x = intVec z) ↔ ∃ y : Fin d → ℤ, (n : ℝ) • x = intVec y := by
  obtain ⟨q, hq⟩ := hψ.exists_eq_intVec_zero
  have key : (n : ℝ) • ψ x = ψ ((n : ℝ) • x) + intVec (n • q - q) := by
    rw [affineMap_apply_eq_linear_add ψ x, affineMap_apply_eq_linear_add ψ ((n : ℝ) • x),
      map_smul, intVec_sub, intVec_nsmul, ← hq, smul_add]
    abel
  rw [← hψ.2.2]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z - (n • q - q), ?_⟩
    rw [intVec_sub, ← hz, key, add_sub_cancel_right]
  · rintro ⟨w, hw⟩
    exact ⟨w + (n • q - q), by rw [key, hw, intVec_add]⟩

/-- The linear part of a lattice chart of `P` has image the direction of `aff(P)`. -/
theorem range_linear (hψ : IsLatticeChart P ψ) :
    LinearMap.range ψ.linear = (affineSpan ℝ P).direction := by
  have h : (⊤ : AffineSubspace ℝ (Fin d → ℝ)).map ψ = affineSpan ℝ P := by
    ext p
    rw [AffineSubspace.mem_map, ← SetLike.mem_coe (x := p) (p := affineSpan ℝ P), ← hψ.2.1]
    simp
  rw [← h, AffineSubspace.map_direction, AffineSubspace.direction_top, Submodule.map_top]

/-- Two lattice charts `ψ, ψ'` of `P` with the same domain differ by an affine map
`x ↦ A x + b` of `ℝ^d` whose linear part `A` sends the standard basis vectors to integral
vectors. -/
theorem exists_linearMap_eq_comp {ψ' : (Fin d → ℝ) →ᵃ[ℝ] (ι → ℝ)} (hψ : IsLatticeChart P ψ)
    (hψ' : IsLatticeChart P ψ') :
    ∃ (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (b : Fin d → ℝ), (∀ x, ψ x = ψ' (A x + b)) ∧
      ∀ j, ∃ y : Fin d → ℤ, A (Pi.single j 1) = intVec y := by
  classical
  have hinj' : Function.Injective ψ'.linear := (AffineMap.linear_injective_iff ψ').2 hψ'.1
  have hrange : LinearMap.range ψ.linear = LinearMap.range ψ'.linear := by
    rw [hψ.range_linear, hψ'.range_linear]
  let A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.ofInjective ψ'.linear hinj').symm.toLinearMap ∘ₗ
      ψ.linear.codRestrict (LinearMap.range ψ'.linear)
        (fun x => hrange ▸ LinearMap.mem_range_self ψ.linear x)
  have hA : ∀ x, ψ'.linear (A x) = ψ.linear x := fun x => by
    simp only [A, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofInjective_symm_apply,
      LinearMap.codRestrict_apply]
  obtain ⟨b, hb⟩ : ψ 0 ∈ Set.range ψ' := by
    rw [hψ'.2.1, ← hψ.2.1]
    exact Set.mem_range_self 0
  have hcomp : ∀ x, ψ x = ψ' (A x + b) := by
    intro x
    have := ψ'.map_vadd b (A x)
    rw [vadd_eq_add, vadd_eq_add] at this
    rw [this, hA, hb, ← affineMap_apply_eq_linear_add]
  refine ⟨A, b, hcomp, fun j => ?_⟩
  obtain ⟨q, hq⟩ := hψ.exists_eq_intVec_zero
  obtain ⟨c, hc⟩ := (hψ'.2.2 b).1 ⟨q, hb.trans hq⟩
  have hj : ∃ z : ι → ℤ, ψ' (A (Pi.single j 1) + b) = intVec z := by
    rw [← hcomp]
    refine (hψ.2.2 _).2 ⟨Pi.single j 1, ?_⟩
    funext i
    simp [intVec, Pi.single_apply]
  obtain ⟨y, hy⟩ := (hψ'.2.2 _).1 hj
  exact ⟨y - c, by rw [intVec_sub, ← hy, ← hc, add_sub_cancel_right]⟩

end IsLatticeChart

/-- A linear endomorphism of `ℝ^d` sending the standard basis vectors to integral vectors has
integral determinant. -/
theorem exists_det_eq_intCast {d : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hA : ∀ j, ∃ y : Fin d → ℤ, A (Pi.single j 1) = intVec y) :
    ∃ k : ℤ, LinearMap.det A = k := by
  choose M hM using hA
  refine ⟨(Matrix.of fun i j => M j i).det, ?_⟩
  rw [← LinearMap.det_toMatrix', show ((Matrix.of fun i j => M j i).det : ℝ) =
    Int.castRingHom ℝ (Matrix.of fun i j => M j i).det from rfl, RingHom.map_det]
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply, hM]
  simp [intVec]

/-- Two lattice charts of `P` with the same domain `ℝ^d` give the same volume to the preimage
of any set. -/
theorem IsLatticeChart.volume_preimage_eq {P : Set (ι → ℝ)} {d : ℕ}
    {ψ ψ' : (Fin d → ℝ) →ᵃ[ℝ] (ι → ℝ)} (hψ : IsLatticeChart P ψ) (hψ' : IsLatticeChart P ψ')
    (S : Set (ι → ℝ)) :
    MeasureTheory.volume (ψ ⁻¹' S) = MeasureTheory.volume (ψ' ⁻¹' S) := by
  obtain ⟨A, b, hAb, hAint⟩ := hψ.exists_linearMap_eq_comp hψ'
  obtain ⟨A', b', hAb', hA'int⟩ := hψ'.exists_linearMap_eq_comp hψ
  have hcomp : ∀ x, A' (A x + b) + b' = x := fun x => hψ.1 (by rw [← hAb', ← hAb])
  have hb : A' b + b' = 0 := by simpa using hcomp 0
  have hid : A' ∘ₗ A = LinearMap.id :=
    LinearMap.ext fun x => by simpa [add_assoc, hb] using hcomp x
  obtain ⟨k, hk⟩ := exists_det_eq_intCast A hAint
  obtain ⟨k', hk'⟩ := exists_det_eq_intCast A' hA'int
  have hkk : k' * k = 1 := by
    have := congrArg LinearMap.det hid
    rw [LinearMap.det_comp, LinearMap.det_id, hk, hk'] at this
    exact_mod_cast this
  have habs : |LinearMap.det A| = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hkk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [hk]
  have hdet : LinearMap.det A ≠ 0 := abs_pos.mp (habs ▸ one_pos)
  have hpre : ψ ⁻¹' S = A ⁻¹' ((· + b) ⁻¹' (ψ' ⁻¹' S)) := by
    ext x
    simp [hAb x]
  rw [hpre, MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet, abs_inv, habs, inv_one,
    ENNReal.ofReal_one, one_mul, MeasureTheory.measure_preimage_add_right]

end EnumerativeCombinatorics
