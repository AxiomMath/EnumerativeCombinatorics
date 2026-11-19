/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Polyhedral.MagicSquare
public import EnumerativeCombinatorics.RationalSeries.PolynomialFunction
public import EnumerativeCombinatorics.Polyhedral.EhrhartQuasipolynomial

/-!
# The Birkhoff polytope and magic squares

## Auxiliary facts about the Birkhoff polytope

Helper lemmas for the Birkhoff polytope `Ω_n ⊆ ℝ^{[n] × [n]}` of Example 4.6.16 of Stanley,
*Enumerative Combinatorics* Vol. 1: membership in `Ω_n` through line sums, the all-`1/n` matrix
`J ∈ Ω_n`, the subspace of matrices with all line sums zero and its dimension `(n - 1)²`, and the
fact that an affine map constant on a set is constant on its affine span.

## The symmetric Birkhoff polytope

Auxiliary facts about the polytope `Σ_n` of symmetric doubly stochastic `n × n` matrices
(Stanley, *Enumerative Combinatorics* Vol. 1, Example 4.6.16, p. 571).

### Main results

* `mem_symBirkhoffPolytope_iff`: `x ∈ Σ_n` iff `x` is symmetric, nonnegative, with line sums `1`.
* `mem_smul_symBirkhoffPolytope_iff`: the same description of the dilates `rΣ_n`, `r ∈ ℕ`.
* `convex_symBirkhoffPolytope`: `Σ_n` is convex.
* `affineSpan_symBirkhoffPolytope_le`: the affine span of `Σ_n` is contained in the subspace of
  symmetric matrices with line sums `1`.
* `vectorSpan_symBirkhoffPolytope`: for `n ≥ 1`, the direction of the affine span of `Σ_n` is the
  space of symmetric matrices with zero row sums.
* `finrank_symZeroRowSumSubmodule`: that space has dimension `n(n - 1)/2`.
* `ncard_latticePoints_eq_ncard`: the lattice points of a set of nonnegative points of
  `ℝ^{[n] × [n]}` are counted by the `ℕ`-matrices lying in it.

## Magic squares as lattice points of the Birkhoff polytope

Section 4.6 of Stanley, *Enumerative Combinatorics* Vol. 1, pp. 562-565 and p. 571
(Example 4.6.16). The Birkhoff polytope `Ω_n` of doubly stochastic matrices is a nonempty integral
polytope of dimension `(n - 1)²` whose dilates count magic squares, `i(Ω_n, r) = H_n(r)` and
`ī(Ω_n, r) = H̄_n(r)`; the polytope `Σ_n` of symmetric doubly stochastic matrices is a nonempty
rational polytope of dimension `n(n - 1)/2` whose vertices have denominator `1` or `2`, with
`i(Σ_n, r) = S_n(r)` and `ī(Σ_n, r) = S̄_n(r)`. From these follow Proposition 4.6.2 (`H_n(r)` is a
polynomial of degree `(n - 1)²` with `H_n(-1) = ⋯ = H_n(-n + 1) = 0` and
`(-1)^{n-1} H_n(-n - r) = H_n(r)`) and Proposition 4.6.4 (`S_n(r) = P_n(r) + (-1)^r Q_n(r)` with
`deg P_n = n(n - 1)/2`, `S_n(-1) = ⋯ = S_n(-n + 1) = 0` and
`S_n(-n - r) = (-1)^{n(n-1)/2} S_n(r)`). We also record the facts about functions of the form
`P(r) + (-1)^r Q(r)` that the proof of Proposition 4.6.4 uses.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- Membership in the Birkhoff polytope through entries and line sums. -/
theorem mem_birkhoffPolytope_iff {n : ℕ} (x : Fin n × Fin n → ℝ) :
    x ∈ birkhoffPolytope n ↔
      (∀ i j, 0 ≤ x (i, j)) ∧ (∀ i, ∑ j, x (i, j) = 1) ∧ ∀ j, ∑ i, x (i, j) = 1 := by
  simp [birkhoffPolytope, mem_doublyStochastic_iff_sum]

/-- The matrix all of whose entries are `1 / n` lies in `Ω_n` when `n ≥ 1`. -/
theorem const_inv_mem_birkhoffPolytope {n : ℕ} (hn : n ≠ 0) :
    (fun _ => (n : ℝ)⁻¹ : Fin n × Fin n → ℝ) ∈ birkhoffPolytope n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mem_birkhoffPolytope_iff]
  refine ⟨fun _ _ => by positivity, fun _ => ?_, fun _ => ?_⟩ <;>
    simp [Finset.sum_const, hn']

/-- An affine map that is constant on `s` is constant on the affine span of `s`. -/
theorem eq_of_mem_affineSpan_of_forall_eq {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ᵃ[ℝ] W) {s : Set V} {c : W}
    (hf : ∀ x ∈ s, f x = c) {y : V} (hy : y ∈ affineSpan ℝ s) : f y = c := by
  have h1 : f y ∈ (affineSpan ℝ s).map f := AffineSubspace.mem_map.mpr ⟨y, hy, rfl⟩
  rw [AffineSubspace.map_span] at h1
  exact (AffineSubspace.mem_affineSpan_singleton ℝ W).mp
    (affineSpan_mono ℝ (Set.image_subset_iff.mpr hf : f '' s ⊆ {c}) h1)

/-- The linear map sending a point of `ℝ^{[n] × [n]}` to its row sums and column sums. -/
noncomputable def lineSumsMap (n : ℕ) :
    (Fin n × Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) where
  toFun x := (fun i => ∑ j, x (i, j), fun j => ∑ i, x (i, j))
  map_add' x y := by
    ext <;> simp [Finset.sum_add_distrib]
  map_smul' c x := by
    ext <;> simp [Finset.mul_sum]

/-- `lineSumsMap n x` is the pair of the row sums and the column sums of `x`. -/
theorem lineSumsMap_apply (n : ℕ) (x : Fin n × Fin n → ℝ) :
    lineSumsMap n x = (fun i => ∑ j, x (i, j), fun j => ∑ i, x (i, j)) := rfl

/-- Every point of the affine span of `Ω_n` has all line sums equal to `1`. -/
theorem lineSums_eq_one_of_mem_affineSpan {n : ℕ} {y : Fin n × Fin n → ℝ}
    (hy : y ∈ affineSpan ℝ (birkhoffPolytope n)) :
    (∀ i, ∑ j, y (i, j) = 1) ∧ ∀ j, ∑ i, y (i, j) = 1 := by
  have h := eq_of_mem_affineSpan_of_forall_eq (lineSumsMap n).toAffineMap (c := (1, 1))
    (fun x hx => by
      obtain ⟨-, h1, h2⟩ := (mem_birkhoffPolytope_iff x).mp hx
      simp only [LinearMap.coe_toAffineMap, lineSumsMap_apply, Prod.mk.injEq]
      exact ⟨funext h1, funext h2⟩) hy
  simp only [LinearMap.coe_toAffineMap, lineSumsMap_apply, Prod.mk.injEq] at h
  exact ⟨congrFun h.1, congrFun h.2⟩

/-- A point of the affine span of `Ω_n` with nonnegative entries lies in `Ω_n`. -/
theorem mem_birkhoffPolytope_of_mem_affineSpan {n : ℕ} {y : Fin n × Fin n → ℝ}
    (hy : y ∈ affineSpan ℝ (birkhoffPolytope n)) (h0 : ∀ i j, 0 ≤ y (i, j)) :
    y ∈ birkhoffPolytope n :=
  (mem_birkhoffPolytope_iff y).mpr ⟨h0, lineSums_eq_one_of_mem_affineSpan hy⟩

/-- If `U` is open and `x ∈ U`, then `x + t v ∈ U` for some `t > 0`. -/
theorem exists_pos_add_smul_mem {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {U : Set E} (hU : IsOpen U) {x : E}
    (hx : x ∈ U) (v : E) : ∃ t : ℝ, 0 < t ∧ x + t • v ∈ U := by
  have h : ∀ᶠ t in nhds (0 : ℝ), x + t • v ∈ U :=
    (show Continuous fun t : ℝ => x + t • v by fun_prop).continuousAt.preimage_mem_nhds
      (by simpa using hU.mem_nhds hx)
  obtain ⟨t, ht, ht0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0))).exists
  exact ⟨t, ht0, ht⟩

/-- The set of points with all coordinates positive is open. -/
theorem isOpen_setOf_forall_pos {ι : Type*} [Finite ι] :
    IsOpen {y : ι → ℝ | ∀ i, 0 < y i} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- The subspace of `ℝ^{[n] × [n]}` of matrices all of whose line sums are zero. -/
noncomputable def zeroLineSumSubmodule (n : ℕ) : Submodule ℝ (Fin n × Fin n → ℝ) :=
  LinearMap.ker (lineSumsMap n)

/-- A matrix lies in `zeroLineSumSubmodule n` iff all its row sums and column sums are zero. -/
theorem mem_zeroLineSumSubmodule {n : ℕ} {w : Fin n × Fin n → ℝ} :
    w ∈ zeroLineSumSubmodule n ↔ (∀ i, ∑ j, w (i, j) = 0) ∧ ∀ j, ∑ i, w (i, j) = 0 := by
  simp only [zeroLineSumSubmodule, LinearMap.mem_ker, lineSumsMap_apply, Prod.mk_eq_zero,
    funext_iff, Pi.zero_apply]

/-- The direction of the affine span of `Ω_n` (`n ≥ 1`) is the subspace of matrices with all line
sums zero. -/
theorem direction_affineSpan_birkhoffPolytope {n : ℕ} (hn : n ≠ 0) :
    (affineSpan ℝ (birkhoffPolytope n)).direction = zeroLineSumSubmodule n := by
  apply le_antisymm
  · rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨-, hx1, hx2⟩ := (mem_birkhoffPolytope_iff x).mp hx
    obtain ⟨-, hy1, hy2⟩ := (mem_birkhoffPolytope_iff y).mp hy
    rw [SetLike.mem_coe, mem_zeroLineSumSubmodule]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp [Finset.sum_sub_distrib, hx1, hy1]
    · simp [Finset.sum_sub_distrib, hx2, hy2]
  · intro w hw
    set J : Fin n × Fin n → ℝ := fun _ => (n : ℝ)⁻¹
    have hJ : J ∈ birkhoffPolytope n := const_inv_mem_birkhoffPolytope hn
    have hJpos : J ∈ {y : Fin n × Fin n → ℝ | ∀ i, 0 < y i} := fun _ => by positivity
    obtain ⟨t, ht, hmem⟩ := exists_pos_add_smul_mem isOpen_setOf_forall_pos hJpos w
    have hy : J + t • w ∈ birkhoffPolytope n := by
      rw [mem_birkhoffPolytope_iff]
      obtain ⟨-, hJ1, hJ2⟩ := (mem_birkhoffPolytope_iff J).mp hJ
      obtain ⟨hw1, hw2⟩ := mem_zeroLineSumSubmodule.mp hw
      refine ⟨fun i j => (hmem (i, j)).le, fun i => ?_, fun j => ?_⟩
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hJ1, hw1]
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hJ2, hw2]
    have hv : (J + t • w) -ᵥ J ∈ (affineSpan ℝ (birkhoffPolytope n)).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hy) (subset_affineSpan ℝ _ hJ)
    rw [vsub_eq_sub, add_sub_cancel_left] at hv
    exact (Submodule.smul_mem_iff _ ht.ne').mp hv

/-- The vector `e_k - e_last` of `ℝ^{[m + 1]}`. -/
noncomputable def lastDiffVec (m : ℕ) (k : Fin m) : Fin (m + 1) → ℝ :=
  fun i => (if i = k.castSucc then 1 else 0) - (if i = Fin.last m then 1 else 0)

/-- The entries of `lastDiffVec m k` sum to zero. -/
theorem sum_lastDiffVec (m : ℕ) (k : Fin m) : ∑ i, lastDiffVec m k i = 0 := by
  simp [lastDiffVec, Finset.sum_sub_distrib]

/-- On the first `m` coordinates, `lastDiffVec m k` is the indicator of `k`. -/
theorem lastDiffVec_castSucc (m : ℕ) (k i : Fin m) :
    lastDiffVec m k i.castSucc = if i = k then 1 else 0 := by
  simp [lastDiffVec, Fin.castSucc_ne_last, eq_comm]

/-- A matrix with all line sums zero that vanishes on the top-left `m × m` block is zero. -/
theorem eq_zero_of_mem_zeroLineSumSubmodule_of_castSucc {m : ℕ}
    {w : Fin (m + 1) × Fin (m + 1) → ℝ} (hw : w ∈ zeroLineSumSubmodule (m + 1))
    (hcc : ∀ i j : Fin m, w (i.castSucc, j.castSucc) = 0) : w = 0 := by
  obtain ⟨hw1, hw2⟩ := mem_zeroLineSumSubmodule.mp hw
  have hcl : ∀ i : Fin m, w (i.castSucc, Fin.last m) = 0 := fun i => by
    simpa [Fin.sum_univ_castSucc, hcc] using hw1 i.castSucc
  have hlc : ∀ j : Fin m, w (Fin.last m, j.castSucc) = 0 := fun j => by
    simpa [Fin.sum_univ_castSucc, hcc] using hw2 j.castSucc
  have hll : w (Fin.last m, Fin.last m) = 0 := by
    simpa [Fin.sum_univ_castSucc, hlc] using hw1 (Fin.last m)
  ext ⟨i, j⟩
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp_all

/-- The subspace of `(m + 1) × (m + 1)` matrices with all line sums zero has dimension `m²`. -/
theorem finrank_zeroLineSumSubmodule (m : ℕ) :
    Module.finrank ℝ (zeroLineSumSubmodule (m + 1)) = m ^ 2 := by
  set W := zeroLineSumSubmodule (m + 1)
  let ρ : W →ₗ[ℝ] (Fin m × Fin m → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Prod.map Fin.castSucc Fin.castSucc)).comp W.subtype
  have hρ : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨w, hw⟩ h0
    refine Subtype.ext (eq_zero_of_mem_zeroLineSumSubmodule_of_castSucc hw fun i j => ?_)
    simpa [ρ, LinearMap.funLeft] using congrFun (show ρ ⟨w, hw⟩ = 0 from h0) (i, j)
  let E : Fin m × Fin m → W := fun kl =>
    ⟨fun ij => lastDiffVec m kl.1 ij.1 * lastDiffVec m kl.2 ij.2, by
      rw [mem_zeroLineSumSubmodule]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · simp only [← Finset.mul_sum, sum_lastDiffVec, mul_zero]
      · simp only [← Finset.sum_mul, sum_lastDiffVec, zero_mul]⟩
  have hE : LinearIndependent ℝ E := by
    apply LinearIndependent.of_comp ρ
    have : ρ ∘ E = Pi.basisFun ℝ (Fin m × Fin m) := by
      funext ⟨k, l⟩ ⟨i, j⟩
      simp only [Function.comp_apply, ρ, E, LinearMap.coe_comp, Submodule.coe_subtype,
        LinearMap.funLeft_apply, Prod.map_apply, lastDiffVec_castSucc]
      by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl, Pi.basisFun_apply]
    rw [this]
    exact (Pi.basisFun ℝ (Fin m × Fin m)).linearIndependent
  apply le_antisymm
  · simpa [Module.finrank_fintype_fun_eq_card, sq] using
      LinearMap.finrank_le_finrank_of_injective hρ
  · simpa [sq] using hE.fintype_card_le_finrank

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Pointwise

variable {n : ℕ}

/-- A point `x` lies in `Σ_n` iff it is doubly stochastic (nonnegative with all line sums `1`) and
symmetric. -/
theorem mem_symBirkhoffPolytope_iff {x : Fin n × Fin n → ℝ} :
    x ∈ symBirkhoffPolytope n ↔ ((∀ i j, 0 ≤ x (i, j)) ∧ (∀ i, ∑ j, x (i, j) = 1) ∧
      ∀ j, ∑ i, x (i, j) = 1) ∧ ∀ i j, x (i, j) = x (j, i) := by
  simp only [symBirkhoffPolytope, birkhoffPolytope, Set.mem_ofPred_eq,
    mem_doublyStochastic_iff_sum, Matrix.of_apply]

/-- The identity matrix lies in `Σ_n`. -/
theorem one_mem_symBirkhoffPolytope (n : ℕ) :
    (fun ij : Fin n × Fin n => if ij.1 = ij.2 then (1 : ℝ) else 0) ∈ symBirkhoffPolytope n := by
  rw [mem_symBirkhoffPolytope_iff]
  refine ⟨⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, fun i j => ?_⟩
  · split_ifs <;> norm_num
  · simp
  · simp
  · simp [eq_comm]

/-- The matrix `J` with all entries `1/n` lies in `Σ_n` when `n ≥ 1`. -/
theorem const_mem_symBirkhoffPolytope (hn : 0 < n) :
    (fun _ : Fin n × Fin n => (n : ℝ)⁻¹) ∈ symBirkhoffPolytope n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mem_symBirkhoffPolytope_iff]
  refine ⟨⟨fun i j => by positivity, fun i => ?_, fun j => ?_⟩, fun i j => rfl⟩ <;>
    simp [hn']

/-- `Σ_n` is convex. -/
theorem convex_symBirkhoffPolytope (n : ℕ) : Convex ℝ (symBirkhoffPolytope n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_symBirkhoffPolytope_iff] at hx hy ⊢
  refine ⟨⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, fun i j => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1.1 i j)) (mul_nonneg hb (hy.1.1 i j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1.2.1, hy.1.2.1, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1.2.2, hy.1.2.2, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2 i j, hy.2 i j]

/-- A point `x` lies in the dilate `rΣ_n` (`r ∈ ℕ`) iff it is nonnegative and symmetric with all
line sums equal to `r`. -/
theorem mem_smul_symBirkhoffPolytope_iff (n r : ℕ) (x : Fin n × Fin n → ℝ) :
    x ∈ (r : ℝ) • symBirkhoffPolytope n ↔ ((∀ i j, 0 ≤ x (i, j)) ∧ (∀ i, ∑ j, x (i, j) = r) ∧
      ∀ j, ∑ i, x (i, j) = r) ∧ ∀ i j, x (i, j) = x (j, i) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.cast_zero, Set.zero_smul_set ⟨_, one_mem_symBirkhoffPolytope n⟩, Set.mem_zero]
    constructor
    · rintro rfl
      simp
    · rintro ⟨⟨h0, hrow, -⟩, -⟩
      funext ⟨i, j⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h0 i j)).1 (by simpa using hrow i) j
        (Finset.mem_univ j)
  · have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hpos : (0 : ℝ) < (r : ℝ)⁻¹ := by positivity
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr', mem_symBirkhoffPolytope_iff]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_nonneg_iff_of_pos_left hpos,
      inv_mul_eq_one₀ hr', mul_right_inj' (inv_ne_zero hr')]
    simp only [eq_comm]

/-- The affine subspace of symmetric points of `ℝ^{[n] × [n]}` all of whose line sums are `1`. -/
def symLineSumOneSubspace (n : ℕ) : AffineSubspace ℝ (Fin n × Fin n → ℝ) where
  carrier := {y | (∀ i, ∑ j, y (i, j) = 1) ∧ (∀ j, ∑ i, y (i, j) = 1) ∧
    ∀ i j, y (i, j) = y (j, i)}
  smul_vsub_vadd_mem' := by
    intro c p₁ p₂ p₃ h₁ h₂ h₃
    simp only [Set.mem_ofPred_eq] at h₁ h₂ h₃ ⊢
    simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_⟩
    · rw [h₁.1, h₂.1, h₃.1]
      ring
    · rw [h₁.2.1, h₂.2.1, h₃.2.1]
      ring
    · rw [h₁.2.2, h₂.2.2, h₃.2.2]

/-- A point lies in `symLineSumOneSubspace n` iff it is symmetric and all its row and column sums
are `1`. -/
theorem mem_symLineSumOneSubspace_iff {y : Fin n × Fin n → ℝ} :
    y ∈ symLineSumOneSubspace n ↔ (∀ i, ∑ j, y (i, j) = 1) ∧ (∀ j, ∑ i, y (i, j) = 1) ∧
      ∀ i j, y (i, j) = y (j, i) :=
  Iff.rfl

/-- The affine span of `Σ_n` is contained in the affine subspace of symmetric points with all line
sums `1`. -/
theorem affineSpan_symBirkhoffPolytope_le (n : ℕ) :
    affineSpan ℝ (symBirkhoffPolytope n) ≤ symLineSumOneSubspace n := by
  rw [affineSpan_le]
  intro x hx
  rw [mem_symBirkhoffPolytope_iff] at hx
  exact mem_symLineSumOneSubspace_iff.2 ⟨hx.1.2.1, hx.1.2.2, hx.2⟩

/-- The subspace of symmetric points of `ℝ^{[n] × [n]}` all of whose row sums vanish. -/
def symZeroRowSumSubmodule (n : ℕ) : Submodule ℝ (Fin n × Fin n → ℝ) where
  carrier := {w | (∀ i, ∑ j, w (i, j) = 0) ∧ ∀ i j, w (i, j) = w (j, i)}
  add_mem' {a b} ha hb := by
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · simp [Finset.sum_add_distrib, ha.1 i, hb.1 i]
    · simp [ha.2 i j, hb.2 i j]
  zero_mem' := ⟨fun i => by simp, fun i j => rfl⟩
  smul_mem' c a ha := by
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · simp [← Finset.mul_sum, ha.1 i]
    · simp [ha.2 i j]

/-- A point lies in `symZeroRowSumSubmodule n` iff it is symmetric and all its row sums are `0`. -/
theorem mem_symZeroRowSumSubmodule_iff {w : Fin n × Fin n → ℝ} :
    w ∈ symZeroRowSumSubmodule n ↔ (∀ i, ∑ j, w (i, j) = 0) ∧ ∀ i j, w (i, j) = w (j, i) :=
  Iff.rfl

/-- For `n ≥ 1`, the direction of the affine span of `Σ_n` is the space of symmetric points with
zero row sums. -/
theorem vectorSpan_symBirkhoffPolytope (hn : 0 < n) :
    vectorSpan ℝ (symBirkhoffPolytope n) = symZeroRowSumSubmodule n := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [mem_symBirkhoffPolytope_iff] at hx hy
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · simp [Finset.sum_sub_distrib, hx.1.2.1 i, hy.1.2.1 i]
    · simp [hx.2 i j, hy.2 i j]
  · intro w hw
    rw [mem_symZeroRowSumSubmodule_iff] at hw
    set J : Fin n × Fin n → ℝ := fun _ => (n : ℝ)⁻¹ with hJ
    set c : ℝ := ∑ p, |w p| + 1
    have hc0 : 0 < c := by positivity
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set ε : ℝ := (n * c)⁻¹ with hε
    have hε0 : 0 < ε := by positivity
    have hεc : ε * c = (n : ℝ)⁻¹ := by
      rw [hε]
      field_simp
    have hcol : ∀ j, ∑ i, w (i, j) = 0 := fun j => by
      simp only [hw.2 _ j, hw.1 j]
    have hy : J + ε • w ∈ symBirkhoffPolytope n := by
      rw [mem_symBirkhoffPolytope_iff]
      refine ⟨⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, fun i j => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hJ]
        have h1 : |w (i, j)| ≤ ∑ p, |w p| :=
          Finset.single_le_sum (f := fun p => |w p|) (fun p _ => abs_nonneg _)
            (Finset.mem_univ (i, j))
        have h2 : -(ε * c) ≤ ε * w (i, j) := by nlinarith [neg_abs_le (w (i, j))]
        linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hJ, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw.1 i]
        simp [hn'.ne']
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hJ, Finset.sum_add_distrib,
          ← Finset.mul_sum, hcol j]
        simp [hn'.ne']
      · simp [hw.2 i j, hJ]
    have : w = ε⁻¹ • ((J + ε • w) -ᵥ J) := by
      rw [vsub_eq_sub, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε0.ne', one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hy (const_mem_symBirkhoffPolytope hn))

/-- The off-diagonal symmetric extension of a function on the pairs `i < j`. -/
private noncomputable def symOffDiag (b : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (i j : Fin n) :
    ℝ :=
  if h : i < j then b ⟨(i, j), h⟩ else if h' : j < i then b ⟨(j, i), h'⟩ else 0

/-- The space of symmetric `n × n` points with zero row sums has dimension `n(n - 1)/2`: it is
parametrised by the entries above the diagonal. -/
theorem finrank_symZeroRowSumSubmodule (n : ℕ) :
    Module.finrank ℝ (symZeroRowSumSubmodule n) = n.choose 2 := by
  classical
  let D := {p : Fin n × Fin n // p.1 < p.2}
  let ρ : symZeroRowSumSubmodule n →ₗ[ℝ] (D → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Subtype.val : D → Fin n × Fin n)).comp
      (symZeroRowSumSubmodule n).subtype
  have hinj : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, hw⟩ h0
    have hoff : ∀ i j, i ≠ j → w (i, j) = 0 := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact congrFun h0 ⟨(i, j), h⟩
      · exact (hw.2 i j).trans (congrFun h0 ⟨(j, i), h⟩)
    ext ⟨i, j⟩
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    obtain rfl | hij := eq_or_ne i j
    · rw [← hw.1 i, Finset.sum_eq_single i (fun k _ hk => hoff i k (Ne.symm hk))
        (fun h => absurd (Finset.mem_univ i) h)]
    · exact hoff i j hij
  have hsurj : Function.Surjective ρ := by
    intro b
    let w : Fin n × Fin n → ℝ := fun ij =>
      symOffDiag b ij.1 ij.2 - if ij.1 = ij.2 then ∑ k, symOffDiag b ij.1 k else 0
    have hw : w ∈ symZeroRowSumSubmodule n := by
      refine ⟨fun i => ?_, fun i j => ?_⟩
      · simp [w, Finset.sum_sub_distrib]
      · simp only [w]
        have hcomm : symOffDiag b i j = symOffDiag b j i := by
          unfold symOffDiag
          split_ifs <;> first | rfl | (exfalso; order)
        rw [hcomm]
        obtain rfl | hij := eq_or_ne i j
        · rfl
        · simp [hij, Ne.symm hij]
    refine ⟨⟨w, hw⟩, ?_⟩
    funext ⟨⟨i, j⟩, h⟩
    simp [ρ, w, LinearMap.funLeft, symOffDiag, h, h.ne]
  rw [(LinearEquiv.ofBijective ρ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- If `S` consists of nonnegative points and an `ℕ`-matrix `A`, viewed as a real point, lies in
`S` iff `A ∈ T`, then the number of lattice points of `S` is `T.ncard`. -/
theorem ncard_latticePoints_eq_ncard {S : Set (Fin n × Fin n → ℝ)}
    {T : Set (Matrix (Fin n) (Fin n) ℕ)}
    (hnn : ∀ x ∈ S, ∀ ij, 0 ≤ x ij)
    (h : ∀ A : Matrix (Fin n) (Fin n) ℕ, (fun ij => (A ij.1 ij.2 : ℝ)) ∈ S ↔ A ∈ T) :
    (latticePoints S).ncard = T.ncard := by
  let Φ : Matrix (Fin n) (Fin n) ℕ → (Fin n × Fin n → ℤ) := fun A ij => (A ij.1 ij.2 : ℤ)
  have hΦ : Function.Injective Φ := fun A B hAB => by
    ext i j
    simpa [Φ] using congrFun hAB (i, j)
  have hint : ∀ A, intVec (Φ A) = fun ij => (A ij.1 ij.2 : ℝ) := fun A => by
    funext ij
    simp [intVec, Φ]
  have himg : latticePoints S = Φ '' T := by
    ext z
    refine ⟨fun hz => ?_, ?_⟩
    · have hz0 : ∀ ij, 0 ≤ z ij := fun ij => by simpa [intVec] using hnn _ hz ij
      let A : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => (z (i, j)).toNat
      have hzA : Φ A = z := by
        funext ij
        simp [Φ, A, Int.toNat_of_nonneg (hz0 ij)]
      refine ⟨A, (h A).1 ?_, hzA⟩
      rwa [← hint, hzA]
    · rintro ⟨A, hA, rfl⟩
      simpa only [latticePoints, Set.mem_ofPred_eq, hint] using (h A).2 hA
  rw [himg, Set.ncard_image_of_injective _ hΦ]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial Pointwise

/-! ### The Birkhoff polytope `Ω_n` -/

/-- The Birkhoff polytope `Ω_n` is an integral polytope: it is the convex hull of the `n × n`
permutation matrices. -/
@[enumerative_combinatorics "lem_4_6_p571_birkhoff_integral"]
theorem isIntegralPolytope_birkhoffPolytope (n : ℕ) :
    IsIntegralPolytope (birkhoffPolytope n) := by
  classical
  refine ⟨Finset.univ.image fun σ : Equiv.Perm (Fin n) => fun ij => σ.permMatrix ℤ ij.1 ij.2, ?_⟩
  let e : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n × Fin n → ℝ) :=
    { toFun := fun M ij => M ij.1 ij.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hB : birkhoffPolytope n = e '' (doublyStochastic ℝ (Fin n) : Set (Matrix _ _ ℝ)) := by
    ext x
    exact ⟨fun hx => ⟨Matrix.of fun i j => x (i, j), hx, rfl⟩, by rintro ⟨M, hM, rfl⟩; exact hM⟩
  have hperm : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n),
      ((σ.permMatrix ℤ i j : ℤ) : ℝ) = σ.permMatrix ℝ i j := by
    intro σ i j
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    split_ifs <;> simp
  rw [hB, doublyStochastic_eq_convexHull_permMatrix, LinearMap.image_convexHull]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.mem_range]
  constructor <;>
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    refine ⟨_, ⟨σ, rfl⟩, ?_⟩
    funext ij
    simp only [intVec, hperm]
    rfl

/-- The Birkhoff polytope `Ω_n` is nonempty. -/
@[enumerative_combinatorics "lem_4_6_p571_birkhoff_nonempty"]
theorem birkhoffPolytope_nonempty (n : ℕ) : (birkhoffPolytope n).Nonempty := by
  refine ⟨fun ij => if ij.1 = ij.2 then 1 else 0, ?_⟩
  rw [mem_birkhoffPolytope_iff]
  refine ⟨fun i j => by split_ifs <;> norm_num, fun i => ?_, fun j => ?_⟩
  · simp
  · simp [eq_comm]

/-- For `n ≥ 1` the Birkhoff polytope `Ω_n` has dimension `(n - 1)²`. -/
@[enumerative_combinatorics "lem_4_6_p571_birkhoff_dim"]
theorem polytopeDim_birkhoffPolytope {n : ℕ} (hn : 1 ≤ n) :
    polytopeDim (birkhoffPolytope n) = (n - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [polytopeDim, direction_affineSpan_birkhoffPolytope (Nat.succ_ne_zero m),
    finrank_zeroLineSumSubmodule, Nat.add_sub_cancel]

/-- A point `x` of `ℝ^{[n] × [n]}` lies in the dilate `rΩ_n` (`r ∈ ℕ`) exactly when its entries
are nonnegative and all its row and column sums equal `r`. -/
@[enumerative_combinatorics "lem_4_6_p571_dilate_mem"]
theorem mem_smul_birkhoffPolytope_iff (n r : ℕ) (x : Fin n × Fin n → ℝ) :
    x ∈ (r : ℝ) • birkhoffPolytope n ↔
      (∀ i j, 0 ≤ x (i, j)) ∧ (∀ i, ∑ j, x (i, j) = r) ∧ ∀ j, ∑ i, x (i, j) = r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.cast_zero, Set.zero_smul_set (birkhoffPolytope_nonempty n), Set.mem_zero]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, h1, -⟩
      funext ⟨i, j⟩
      exact le_antisymm
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 i j).1 (h1 i) j (mem_univ _)).le
        (h0 i j)
  · have hr' : (r : ℝ) ≠ 0 := by positivity
    have hr'' : (0 : ℝ) < (r : ℝ)⁻¹ := by positivity
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr', mem_birkhoffPolytope_iff]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_eq_one₀ hr',
      mul_nonneg_iff_of_pos_left hr'']
    simp only [eq_comm (a := (r : ℝ))]

/-- The lattice points of the dilate `rΩ_n` are the `n × n` magic squares of line sum `r`:
`i(Ω_n, r) = H_n(r)`. -/
@[enumerative_combinatorics "lem_4_6_p571_birkhoff_count"]
theorem ehrhartCount_birkhoffPolytope (n r : ℕ) :
    ehrhartCount (birkhoffPolytope n) r = magicCount n r := by
  unfold ehrhartCount magicCount
  refine ncard_latticePoints_eq_ncard
    (fun x hx ij => ((mem_smul_birkhoffPolytope_iff n r x).1 hx).1 ij.1 ij.2) fun A => ?_
  rw [mem_smul_birkhoffPolytope_iff]
  simp only [Set.mem_ofPred_eq, IsMagicSquare, Nat.cast_nonneg, implies_true, true_and,
    ← Nat.cast_sum, Nat.cast_inj]

/-- A point `x` lies in the relative interior of `P ⊆ ℝ^ι` exactly when `x ∈ P` and some open
neighbourhood `U` of `x` meets the affine span of `P` inside `P`. -/
@[enumerative_combinatorics "lem_4_6_p571_mem_interior_iff"]
theorem mem_intrinsicInterior_iff_exists_isOpen {ι : Type*} [Finite ι] (P : Set (ι → ℝ))
    (x : ι → ℝ) :
    x ∈ intrinsicInterior ℝ P ↔
      x ∈ P ∧ ∃ U : Set (ι → ℝ), IsOpen U ∧ x ∈ U ∧ U ∩ (affineSpan ℝ P : Set (ι → ℝ)) ⊆ P := by
  rw [mem_intrinsicInterior]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨V, hVsub, hVo, hyV⟩ := mem_interior.mp hy
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hVo
    refine ⟨hVsub hyV, U, hU, hyV, ?_⟩
    rintro z ⟨hzU, hzA⟩
    exact hVsub (show (⟨z, hzA⟩ : affineSpan ℝ P) ∈ Subtype.val ⁻¹' U from hzU)
  · rintro ⟨hx, U, hU, hxU, hsub⟩
    refine ⟨⟨x, subset_affineSpan ℝ P hx⟩, ?_, rfl⟩
    rw [mem_interior]
    exact ⟨Subtype.val ⁻¹' U, fun z hz => hsub ⟨hz, z.2⟩, hU.preimage continuous_subtype_val, hxU⟩

/-- The relative interior of the Birkhoff polytope `Ω_n` consists of the doubly stochastic matrices
all of whose entries are positive. -/
@[enumerative_combinatorics "lem_4_6_p571_birkhoff_interior"]
theorem intrinsicInterior_birkhoffPolytope (n : ℕ) :
    intrinsicInterior ℝ (birkhoffPolytope n) =
      {x | x ∈ birkhoffPolytope n ∧ ∀ i j, 0 < x (i, j)} := by
  ext x
  rw [Set.mem_ofPred_eq, mem_intrinsicInterior_iff_exists_isOpen]
  constructor
  · rintro ⟨hx, U, hU, hxU, hsub⟩
    refine ⟨hx, fun i j => ?_⟩
    obtain ⟨h0, -, -⟩ := (mem_birkhoffPolytope_iff x).mp hx
    refine (h0 i j).lt_of_ne fun hij => ?_
    have hn : n ≠ 0 := by
      rintro rfl
      exact i.elim0
    have hJ := const_inv_mem_birkhoffPolytope hn
    obtain ⟨t, ht, htU⟩ := exists_pos_add_smul_mem hU hxU (x - fun _ => (n : ℝ)⁻¹)
    have hA : x + t • (x - fun _ => (n : ℝ)⁻¹) ∈ affineSpan ℝ (birkhoffPolytope n) := by
      have := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ (birkhoffPolytope n)) t
        (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ hJ) (subset_affineSpan ℝ _ hx)
      rwa [vsub_eq_sub, vadd_eq_add, add_comm] at this
    obtain ⟨h0', -, -⟩ := (mem_birkhoffPolytope_iff _).mp (hsub ⟨htU, hA⟩)
    have h := h0' i j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← hij] at h
    have : 0 < t * (n : ℝ)⁻¹ := by positivity
    linarith
  · rintro ⟨hx, hpos⟩
    refine ⟨hx, {y | ∀ ij, 0 < y ij}, isOpen_setOf_forall_pos, fun ij => hpos ij.1 ij.2, ?_⟩
    rintro y ⟨hy, hyA⟩
    exact mem_birkhoffPolytope_of_mem_affineSpan hyA fun i j => (hy (i, j)).le

/-- For `r ≥ 1`, the lattice points of the dilate of the relative interior of `Ω_n` are the
`n × n` magic squares of line sum `r` with all entries positive: `ī(Ω_n, r) = H̄_n(r)`. -/
@[enumerative_combinatorics "lem_4_6_p571_birkhoff_interior_count"]
theorem interiorEhrhartCount_birkhoffPolytope (n : ℕ) {r : ℕ} (hr : 0 < r) :
    interiorEhrhartCount (birkhoffPolytope n) r = posMagicCount n r := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have hr'' : (0 : ℝ) < (r : ℝ)⁻¹ := by positivity
  have key : ∀ x, x ∈ (r : ℝ) • intrinsicInterior ℝ (birkhoffPolytope n) ↔
      x ∈ (r : ℝ) • birkhoffPolytope n ∧ ∀ i j, 0 < x (i, j) := fun x => by
    rw [intrinsicInterior_birkhoffPolytope, Set.mem_smul_set_iff_inv_smul_mem₀ hr',
      Set.mem_smul_set_iff_inv_smul_mem₀ hr']
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hr'']
  unfold interiorEhrhartCount posMagicCount
  refine ncard_latticePoints_eq_ncard
    (fun x hx ij => ((mem_smul_birkhoffPolytope_iff n r x).1 ((key x).1 hx).1).1 ij.1 ij.2)
    fun A => ?_
  rw [key, mem_smul_birkhoffPolytope_iff]
  simp only [Set.mem_ofPred_eq, IsMagicSquare, Nat.cast_nonneg, implies_true, true_and,
    ← Nat.cast_sum, Nat.cast_inj, Nat.cast_pos]

/-! ### The symmetric Birkhoff polytope `Σ_n` -/

/-- Every point of `Σ_n` is a convex combination of the matrices `(P_σ + P_σᵀ) / 2`. -/
theorem symBirkhoffPolytope_subset_convexHull_halfPerm (n : ℕ) :
    symBirkhoffPolytope n ⊆ convexHull ℝ (Set.range fun (σ : Equiv.Perm (Fin n)) ij =>
      (σ.permMatrix ℝ ij.1 ij.2 + σ.permMatrix ℝ ij.2 ij.1) / 2) := by
  intro x hx
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hx.1
  have hx' : x = ∑ σ, w σ • fun ij : Fin n × Fin n =>
      (σ.permMatrix ℝ ij.1 ij.2 + σ.permMatrix ℝ ij.2 ij.1) / 2 := by
    funext ⟨i, j⟩
    have h1 := congrFun (congrFun hwM i) j
    have h2 := congrFun (congrFun hwM j) i
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at h1 h2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc x (i, j) = (x (i, j) + x (j, i)) / 2 := by rw [hx.2 i j]; ring
      _ = _ := by
        rw [← h1, ← h2, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hx']
  exact (convex_convexHull ℝ _).sum_mem (fun σ _ => hw0 σ) hw1
    (fun σ _ => subset_convexHull ℝ _ (Set.mem_range_self σ))

/-- The polytope `Σ_n` of symmetric doubly stochastic matrices is the convex hull of finitely many
matrices `½(π + πᵗ)`, `π` a permutation matrix; in particular it is a rational polytope all of
whose vertices `M` have `den M ∣ 2`. -/
@[enumerative_combinatorics "lem_4_6_p571_sym_birkhoff_rational"]
theorem exists_finset_halfPerm_symBirkhoffPolytope_eq_convexHull (n : ℕ) :
    ∃ s : Finset (Fin n × Fin n → ℚ),
      (∀ a ∈ s, ∃ σ : Equiv.Perm (Fin n),
        a = fun ij => (σ.permMatrix ℚ ij.1 ij.2 + σ.permMatrix ℚ ij.2 ij.1) / 2) ∧
      (∀ a ∈ s, vecDen a ∣ 2) ∧
      symBirkhoffPolytope n = convexHull ℝ (ratVec '' (s : Set (Fin n × Fin n → ℚ))) := by
  classical
  have hentry : ∀ (R : Type) [Field R] (σ : Equiv.Perm (Fin n)) (i j : Fin n),
      σ.permMatrix R i j = if σ i = j then 1 else 0 := fun R _ σ i j => by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  let a : Equiv.Perm (Fin n) → Fin n × Fin n → ℚ :=
    fun σ ij => (σ.permMatrix ℚ ij.1 ij.2 + σ.permMatrix ℚ ij.2 ij.1) / 2
  let b : Equiv.Perm (Fin n) → Fin n × Fin n → ℝ :=
    fun σ ij => (σ.permMatrix ℝ ij.1 ij.2 + σ.permMatrix ℝ ij.2 ij.1) / 2
  have hab : ∀ σ, ratVec (a σ) = b σ := fun σ => by
    funext ij
    simp only [ratVec, a, b, hentry]
    split_ifs <;> norm_num
  refine ⟨univ.image a, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨σ, -, rfl⟩ := mem_image.1 hx
    exact ⟨σ, rfl⟩
  · intro x hx
    obtain ⟨σ, -, rfl⟩ := mem_image.1 hx
    refine Finset.lcm_dvd fun ij _ => ?_
    simp only [a, hentry]
    split_ifs <;> norm_num
  · have hmem : ∀ σ, b σ ∈ ratVec '' (↑(univ.image a) : Set (Fin n × Fin n → ℚ)) :=
      fun σ => ⟨a σ, by simp, hab σ⟩
    apply Set.Subset.antisymm
    · exact (symBirkhoffPolytope_subset_convexHull_halfPerm n).trans
        (convexHull_mono (Set.range_subset_iff.2 hmem))
    · refine convexHull_min ?_ (convex_symBirkhoffPolytope n)
      rintro _ ⟨_, hq, rfl⟩
      obtain ⟨σ, -, rfl⟩ := mem_image.1 hq
      rw [hab σ]
      have hds := mem_doublyStochastic_iff_sum.1
        (permMatrix_mem_doublyStochastic (σ := σ) (R := ℝ))
      rw [mem_symBirkhoffPolytope_iff]
      refine ⟨⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, fun i j => ?_⟩
      · have := hds.1 i j
        have := hds.1 j i
        simp only [b]
        positivity
      · simp only [b, ← Finset.sum_div, Finset.sum_add_distrib, hds.2.1 i, hds.2.2 i]
        norm_num
      · simp only [b, ← Finset.sum_div, Finset.sum_add_distrib, hds.2.1 j, hds.2.2 j]
        norm_num
      · simp only [b, add_comm]

/-- The polytope `Σ_n` is nonempty. -/
@[enumerative_combinatorics "lem_4_6_p571_sym_birkhoff_nonempty"]
theorem symBirkhoffPolytope_nonempty (n : ℕ) : (symBirkhoffPolytope n).Nonempty :=
  ⟨_, one_mem_symBirkhoffPolytope n⟩

/-- The polytope `Σ_n` has dimension `n(n - 1)/2`. -/
@[enumerative_combinatorics "lem_4_6_p571_sym_birkhoff_dim"]
theorem polytopeDim_symBirkhoffPolytope (n : ℕ) :
    polytopeDim (symBirkhoffPolytope n) = n.choose 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := Submodule.finrank_le (affineSpan ℝ (symBirkhoffPolytope 0)).direction
    rw [Module.finrank_fintype_fun_eq_card] at this
    simpa [polytopeDim] using this
  · rw [polytopeDim, direction_affineSpan, vectorSpan_symBirkhoffPolytope hn,
      finrank_symZeroRowSumSubmodule]

/-- The lattice points of the dilate `rΣ_n` are the symmetric `n × n` magic squares of line sum
`r`: `i(Σ_n, r) = S_n(r)`. -/
@[enumerative_combinatorics "lem_4_6_p571_sym_birkhoff_count"]
theorem ehrhartCount_symBirkhoffPolytope (n r : ℕ) :
    ehrhartCount (symBirkhoffPolytope n) r = symMagicCount n r := by
  unfold ehrhartCount symMagicCount
  refine ncard_latticePoints_eq_ncard
    (fun x hx ij => ((mem_smul_symBirkhoffPolytope_iff n r x).1 hx).1.1 ij.1 ij.2) fun A => ?_
  rw [mem_smul_symBirkhoffPolytope_iff]
  simp only [Set.mem_ofPred_eq, IsMagicSquare, Matrix.IsSymm.ext_iff, Nat.cast_nonneg,
    implies_true, true_and, ← Nat.cast_sum, Nat.cast_inj]
  exact ⟨fun h => ⟨fun i j => (h.2 i j).symm, h.1⟩, fun h => ⟨h.2, fun i j => (h.1 i j).symm⟩⟩

/-- The relative interior of `Σ_n` consists of the symmetric doubly stochastic matrices all of
whose entries are positive. -/
@[enumerative_combinatorics "lem_4_6_p571_sym_birkhoff_interior"]
theorem intrinsicInterior_symBirkhoffPolytope (n : ℕ) :
    intrinsicInterior ℝ (symBirkhoffPolytope n) =
      {x | x ∈ symBirkhoffPolytope n ∧ ∀ i j, 0 < x (i, j)} := by
  ext x
  rw [mem_intrinsicInterior_iff_exists_isOpen]
  constructor
  · rintro ⟨hx, U, hU, hxU, hUP⟩
    refine ⟨hx, fun a b => ?_⟩
    by_contra hab
    replace hab := not_lt.1 hab
    have hn : 0 < n := Fin.pos a
    set J : Fin n × Fin n → ℝ := fun _ => (n : ℝ)⁻¹ with hJdef
    have hJ : J ∈ symBirkhoffPolytope n := const_mem_symBirkhoffPolytope hn
    let f : ℝ → Fin n × Fin n → ℝ := fun t => (1 + t) • x - t • J
    have hf : Continuous f := by fun_prop
    have hf0 : f 0 = x := by simp [f]
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f t ∈ U ∧ t ∈ Set.Ioi 0 :=
      Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (hf.continuousAt.preimage_mem_nhds
        (hU.mem_nhds (hf0.symm ▸ hxU)))) self_mem_nhdsWithin
    obtain ⟨t, htU, ht⟩ := hev.exists
    have hline : AffineMap.lineMap J x (1 + t) = f t := by
      rw [AffineMap.lineMap_apply]
      funext ij
      simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, f]
      ring
    have hspan : f t ∈ affineSpan ℝ (symBirkhoffPolytope n) := by
      rw [← hline]
      exact affineSpan_mono ℝ (Set.insert_subset_iff.2 ⟨hJ, Set.singleton_subset_iff.2 hx⟩)
        (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
    have h0 := (mem_symBirkhoffPolytope_iff.1 (hUP ⟨htU, hspan⟩)).1.1 a b
    simp only [f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hJdef] at h0
    have ht0 : (0 : ℝ) < t := ht
    have : 0 < t * (n : ℝ)⁻¹ := by positivity
    nlinarith
  · rintro ⟨hx, hpos⟩
    refine ⟨hx, {y | ∀ i j, 0 < y (i, j)}, ?_, hpos, ?_⟩
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const (continuous_apply _)
    · rintro y ⟨hy, hyA⟩
      have h := affineSpan_symBirkhoffPolytope_le n hyA
      exact mem_symBirkhoffPolytope_iff.2 ⟨⟨fun i j => (hy i j).le, h.1, h.2.1⟩, h.2.2⟩

/-- For `r ≥ 1`, the lattice points of the dilate of the relative interior of `Σ_n` are the
symmetric `n × n` magic squares of line sum `r` with all entries positive:
`ī(Σ_n, r) = S̄_n(r)`. -/
@[enumerative_combinatorics "lem_4_6_p571_sym_birkhoff_interior_count"]
theorem interiorEhrhartCount_symBirkhoffPolytope (n : ℕ) {r : ℕ} (hr : 0 < r) :
    interiorEhrhartCount (symBirkhoffPolytope n) r = symPosMagicCount n r := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hinv : (0 : ℝ) < (r : ℝ)⁻¹ := by positivity
  have hmem : ∀ x, x ∈ (r : ℝ) • intrinsicInterior ℝ (symBirkhoffPolytope n) ↔
      x ∈ (r : ℝ) • symBirkhoffPolytope n ∧ ∀ i j, 0 < x (i, j) := fun x => by
    rw [intrinsicInterior_symBirkhoffPolytope, Set.mem_smul_set_iff_inv_smul_mem₀ hr',
      Set.mem_smul_set_iff_inv_smul_mem₀ hr']
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hinv]
  unfold interiorEhrhartCount symPosMagicCount
  refine ncard_latticePoints_eq_ncard (fun x hx ij => ?_) fun A => ?_
  · exact ((mem_smul_symBirkhoffPolytope_iff n r x).1 ((hmem x).1 hx).1).1.1 ij.1 ij.2
  rw [hmem, mem_smul_symBirkhoffPolytope_iff]
  simp only [Set.mem_ofPred_eq, IsMagicSquare, Matrix.IsSymm.ext_iff, Nat.cast_nonneg,
    implies_true, true_and, ← Nat.cast_sum, Nat.cast_inj, Nat.cast_pos]
  exact ⟨fun h => ⟨fun i j => (h.1.2 i j).symm, h.1.1, h.2⟩,
    fun h => ⟨⟨h.2.1, fun i j => (h.1 i j).symm⟩, h.2.2⟩⟩

/-! ### Functions of the form `P(r) + (-1)^r Q(r)` -/

/-- A quasipolynomial whose quasiperiod divides `2` has the form `P(r) + (-1)^r Q(r)` for
polynomials `P` and `Q`. -/
@[enumerative_combinatorics "lem_4_6_p565_two_quasi"]
theorem exists_eval_add_neg_one_pow_of_isQuasipolynomial {N : ℕ} (hN : N ∣ 2) {f : ℕ → ℚ}
    (hf : IsQuasipolynomial N f) :
    ∃ P Q : ℚ[X], ∀ r : ℕ, f r = P.eval (r : ℚ) + (-1) ^ r * Q.eval (r : ℚ) := by
  obtain ⟨hNpos, p, hp⟩ := hf
  have hNle : N ≤ 2 := Nat.le_of_dvd (by norm_num) hN
  obtain rfl | rfl : N = 1 ∨ N = 2 := by omega
  · exact ⟨p 0, 0, fun r => by simpa [Nat.mod_one] using hp r⟩
  · refine ⟨(2 : ℚ)⁻¹ • (p 0 + p 1), (2 : ℚ)⁻¹ • (p 0 - p 1), fun r => ?_⟩
    rw [hp]
    rcases Nat.even_or_odd r with hr | hr
    · rw [Nat.even_iff.mp hr, hr.neg_one_pow]
      simp
      ring
    · rw [Nat.odd_iff.mp hr, hr.neg_one_pow]
      simp
      ring

/-- The polynomials `P` and `Q` in `f(r) = P(r) + (-1)^r Q(r)` are determined by the values of `f`
on `ℕ`. -/
@[enumerative_combinatorics "lem_4_6_p565_two_unique"]
theorem eq_and_eq_of_eval_add_neg_one_pow_eq {P Q P' Q' : ℚ[X]}
    (h : ∀ r : ℕ, P.eval (r : ℚ) + (-1) ^ r * Q.eval (r : ℚ) =
      P'.eval (r : ℚ) + (-1) ^ r * Q'.eval (r : ℚ)) :
    P = P' ∧ Q = Q' := by
  have hinj_even : Function.Injective (fun r : ℕ => (2 * r : ℚ)) := by
    intro a b hab
    have hab' : (a : ℚ) = (b : ℚ) := mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) hab
    exact_mod_cast hab'
  have hinj_odd : Function.Injective (fun r : ℕ => (2 * r + 1 : ℚ)) := by
    intro a b hab
    have hab' : (a : ℚ) = (b : ℚ) := by linarith
    exact_mod_cast hab'
  have heven : P + Q = P' + Q' := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem hinj_even
    intro r
    simp only [Set.mem_ofPred_eq, eval_add]
    simpa using h (2 * r)
  have hodd : P - Q = P' - Q' := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem hinj_odd
    intro r
    simp only [Set.mem_ofPred_eq, eval_sub]
    simpa [sub_eq_add_neg, pow_add, pow_mul] using h (2 * r + 1)
  constructor
  · apply mul_left_cancel₀ (by norm_num : (2 : ℚ[X]) ≠ 0)
    linear_combination heven + hodd
  · apply mul_left_cancel₀ (by norm_num : (2 : ℚ[X]) ≠ 0)
    linear_combination heven - hodd

/-- For polynomials `P` and `Q`, the function `r ↦ P(r) + (-1)^r Q(r)` on `ℤ` is a quasipolynomial
of quasiperiod `2`. -/
@[enumerative_combinatorics "lem_4_6_p565_two_quasi_int"]
theorem isQuasipolynomialInt_two_eval_add_neg_one_zpow (P Q : ℚ[X]) :
    IsQuasipolynomialInt 2 fun r : ℤ => P.eval (r : ℚ) + (-1 : ℚ) ^ r * Q.eval (r : ℚ) := by
  refine ⟨by norm_num, fun k => if k = 0 then P + Q else P - Q, fun n => ?_⟩
  change P.eval (n : ℚ) + (-1 : ℚ) ^ n * Q.eval (n : ℚ) = _
  rcases Int.even_or_odd n with hn | hn
  · have hmod' : (n % ((2 : ℕ) : ℤ)).toNat = 0 := by norm_num [Int.even_iff.mp hn]
    rw [hn.neg_one_zpow, hmod']
    simp
  · have hmod' : (n % ((2 : ℕ) : ℤ)).toNat = 1 := by norm_num [Int.odd_iff.mp hn]
    rw [hn.neg_one_zpow, hmod']
    simp
    ring

/-- Rescaling the power series of a polynomial `p` by `a` gives the power series of `p(aX)`. -/
theorem rescale_coe_polynomial (a : ℚ) (p : ℚ[X]) :
    PowerSeries.rescale a (p : PowerSeries ℚ) = ((p.comp (C a * X) : ℚ[X]) : PowerSeries ℚ) := by
  ext n
  rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe, comp_C_mul_X_coeff,
    mul_comm]

/-- If `N · G (X - 1)^k = M · D` with `N` and `D` coprime, `G(1) ≠ 0`, and `M(1) ≠ 0` when
`k ≠ 0`, then `1` is a root of `D` of multiplicity exactly `k`. -/
theorem rootMultiplicity_one_eq_of_isCoprime_of_mul_eq {N D M G : ℚ[X]} {k : ℕ}
    (hND : IsCoprime N D) (hG : G.eval 1 ≠ 0) (hM : k ≠ 0 → M.eval 1 ≠ 0)
    (h : N * (G * (X - C 1) ^ k) = M * D) : D.rootMultiplicity 1 = k := by
  have hG0 : G ≠ 0 := by
    rintro rfl
    simp at hG
  have hE0 : G * (X - C 1) ^ k ≠ 0 := mul_ne_zero hG0 (pow_ne_zero _ (X_sub_C_ne_zero 1))
  by_cases hN : N = 0
  · subst hN
    obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp (isCoprime_zero_left.mp hND)
    have hM0 : M = 0 := by
      rw [zero_mul, eq_comm, mul_eq_zero] at h
      exact h.resolve_right (by simpa using hr.ne_zero)
    have hk : k = 0 := by
      by_contra hk
      exact hM hk (by simp [hM0])
    rw [hk]
    exact rootMultiplicity_eq_zero (by simpa [IsRoot] using hr.ne_zero)
  by_cases hD : D = 0
  · subst hD
    rw [mul_zero, mul_eq_zero] at h
    exact (h.elim hN hE0).elim
  have hM0 : M ≠ 0 := by
    rintro rfl
    rw [zero_mul, mul_eq_zero] at h
    exact h.elim hN hE0
  have hmul := congrArg (rootMultiplicity 1) h
  rw [rootMultiplicity_mul (mul_ne_zero hN hE0), rootMultiplicity_mul_X_sub_C_pow hG0,
    rootMultiplicity_mul (mul_ne_zero hM0 hD),
    rootMultiplicity_eq_zero (show ¬ G.IsRoot 1 from hG)] at hmul
  have hcop : ¬ (0 < N.rootMultiplicity 1 ∧ 0 < D.rootMultiplicity 1) := by
    rintro ⟨h1, h2⟩
    rw [rootMultiplicity_pos hN] at h1
    rw [rootMultiplicity_pos hD] at h2
    exact not_isUnit_X_sub_C (1 : ℚ)
      (hND.isUnit_of_dvd' (dvd_iff_isRoot.mpr h1) (dvd_iff_isRoot.mpr h2))
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    omega
  · have := rootMultiplicity_eq_zero (show ¬ M.IsRoot 1 from hM hk.ne')
    omega

/-- If `f(r) = P(r) + (-1)^r Q(r)` and `∑_{r ≥ 0} f(r) λ^r = N(λ)/D(λ)` with `N` and `D` coprime,
then `λ = 1` is a root of `D` of multiplicity `deg P + 1` when `P ≠ 0`, and is not a root of `D`
when `P = 0`. -/
theorem rootMultiplicity_one_eq_ite_of_eval_add_neg_one_pow {f : ℕ → ℚ} {P Q : ℚ[X]}
    (hf : ∀ r : ℕ, f r = P.eval (r : ℚ) + (-1) ^ r * Q.eval (r : ℚ)) {N D : ℚ[X]}
    (hND : IsCoprime N D) (h : PowerSeries.mk f * (D : PowerSeries ℚ) = (N : PowerSeries ℚ)) :
    D.rootMultiplicity 1 = if P = 0 then 0 else P.natDegree + 1 := by
  set e := Q.natDegree
  have hTQ := (tfae_mk_mul_one_sub_X_pow_sum_choose_shift_polynomial
    (fun r : ℕ => Q.eval (r : ℚ)) e).out 2 0
  obtain ⟨B, -, hB⟩ := hTQ.mp ⟨Q, degree_le_natDegree, fun _ => rfl⟩
  have hB' : PowerSeries.mk (fun r : ℕ => (-1 : ℚ) ^ r * Q.eval (r : ℚ)) *
      (((1 + X) ^ (e + 1) : ℚ[X]) : PowerSeries ℚ) =
        ((B.comp (C (-1) * X) : ℚ[X]) : PowerSeries ℚ) := by
    have := congrArg (PowerSeries.rescale (-1 : ℚ)) hB
    rw [map_mul, map_pow, PowerSeries.rescale_mk, map_sub, map_one, PowerSeries.rescale_X,
      rescale_coe_polynomial] at this
    rw [← this, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
      map_neg, map_one]
    ring
  by_cases hP : P = 0
  · subst hP
    rw [if_pos rfl]
    have hfQ : PowerSeries.mk f = PowerSeries.mk fun r : ℕ => (-1 : ℚ) ^ r * Q.eval (r : ℚ) := by
      ext r
      simp [hf]
    refine rootMultiplicity_one_eq_of_isCoprime_of_mul_eq (M := B.comp (C (-1) * X))
      (G := (1 + X) ^ (e + 1)) (k := 0) hND (by norm_num) (fun h => absurd rfl h) ?_
    rw [pow_zero, mul_one, ← Polynomial.coe_inj, Polynomial.coe_mul, Polynomial.coe_mul, ← h,
      hfQ, ← hB']
    ring
  · rw [if_neg hP]
    set d := P.natDegree
    have hTP := (tfae_mk_mul_one_sub_X_pow_sum_choose_shift_polynomial
      (fun r : ℕ => P.eval (r : ℚ)) d).out 2 0
    obtain ⟨A, hAd, hA⟩ := hTP.mp ⟨P, degree_le_natDegree, fun _ => rfl⟩
    have hA1 : A.eval 1 ≠ 0 := (degree_eq_iff_eval_one_ne_zero_of_mk_mul_one_sub_X_pow hAd hA
      degree_le_natDegree fun _ => rfl).mp (degree_eq_natDegree hP)
    have hA' : PowerSeries.mk (fun r : ℕ => P.eval (r : ℚ)) *
        (((1 - X) ^ (d + 1) : ℚ[X]) : PowerSeries ℚ) = (A : PowerSeries ℚ) := by
      rw [← hA, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    have hfPQ : PowerSeries.mk f = PowerSeries.mk (fun r : ℕ => P.eval (r : ℚ)) +
        PowerSeries.mk fun r : ℕ => (-1 : ℚ) ^ r * Q.eval (r : ℚ) := by
      ext r
      simp [hf]
    have hsign : (1 - X : ℚ[X]) ^ (d + 1) = C ((-1) ^ (d + 1)) * (X - C 1) ^ (d + 1) := by
      rw [C_pow, ← mul_pow]
      congr 1
      simp
    refine rootMultiplicity_one_eq_of_isCoprime_of_mul_eq
      (M := A * (1 + X) ^ (e + 1) + B.comp (C (-1) * X) * (1 - X) ^ (d + 1))
      (G := C ((-1) ^ (d + 1)) * (1 + X) ^ (e + 1)) hND (by simp) (fun _ => by simp [hA1]) ?_
    rw [show C ((-1 : ℚ) ^ (d + 1)) * (1 + X) ^ (e + 1) * (X - C 1) ^ (d + 1) =
        (1 - X) ^ (d + 1) * (1 + X) ^ (e + 1) by rw [hsign]; ring, ← Polynomial.coe_inj]
    simp only [Polynomial.coe_mul, Polynomial.coe_add]
    rw [← h, ← hA', ← hB', hfPQ]
    ring

/-- If `f(r) = P(r) + (-1)^r Q(r)` with `P ≠ 0` and `∑_{r ≥ 0} f(r) λ^r = N(λ)/D(λ)` with `N` and
`D` coprime, then `λ = 1` is a root of `D` of multiplicity `deg P + 1`. -/
@[enumerative_combinatorics "lem_4_6_p565_two_degree"]
theorem rootMultiplicity_one_eq_natDegree_add_one_of_eval_add_neg_one_pow {f : ℕ → ℚ}
    {P Q : ℚ[X]} (hf : ∀ r : ℕ, f r = P.eval (r : ℚ) + (-1) ^ r * Q.eval (r : ℚ)) (hP : P ≠ 0)
    {N D : ℚ[X]} (hND : IsCoprime N D)
    (h : PowerSeries.mk f * (D : PowerSeries ℚ) = (N : PowerSeries ℚ)) :
    D.rootMultiplicity 1 = P.natDegree + 1 := by
  rw [rootMultiplicity_one_eq_ite_of_eval_add_neg_one_pow hf hND h, if_neg hP]

/-! ### Proposition 4.6.2 -/

/-- **Proposition 4.6.2**, polynomiality: for `n ≥ 1`, `H_n(r)` is a polynomial in `r` of degree
`(n - 1)²`. -/
@[enumerative_combinatorics "prop_4_6_2a"]
theorem exists_polynomial_natDegree_eval_eq_magicCount {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : ℚ[X], p.natDegree = (n - 1) ^ 2 ∧ ∀ r : ℕ, p.eval (r : ℚ) = magicCount n r := by
  obtain ⟨p, hpd, hp⟩ := (isIntegralPolytope_birkhoffPolytope n).exists_natDegree_eq_ehrhartCount
    (birkhoffPolytope_nonempty n)
  exact ⟨p, hpd.trans (polytopeDim_birkhoffPolytope hn), fun r => by
    rw [hp, ehrhartCount_birkhoffPolytope]⟩

/-- If `p` gives `H_n(r)` for all `r ∈ ℕ`, then `H̄_n(r) = (-1)^{(n-1)²} p(-r)` for `r ≥ 1`
(Corollary 4.6.11 applied to `Ω_n`). -/
theorem posMagicCount_eq_neg_one_pow_mul_eval_neg {n : ℕ} (hn : 1 ≤ n) {p : ℚ[X]}
    (hp : ∀ r : ℕ, p.eval (r : ℚ) = magicCount n r) {m : ℕ} (hm : 0 < m) :
    (posMagicCount n m : ℚ) = (-1) ^ (n - 1) * p.eval (-(m : ℚ)) := by
  have hp' : ∀ r : ℕ, p.eval (r : ℚ) = ehrhartCount (birkhoffPolytope n) r := fun r => by
    rw [hp, ehrhartCount_birkhoffPolytope]
  have h := (isIntegralPolytope_birkhoffPolytope n).interiorEhrhartCount_eq_neg_one_pow_mul_eval_neg
    (birkhoffPolytope_nonempty n) hp' m hm
  rw [interiorEhrhartCount_birkhoffPolytope n hm, polytopeDim_birkhoffPolytope hn] at h
  rw [h]
  congr 1
  rcases Nat.even_or_odd (n - 1) with h | h
  · rw [h.neg_one_pow, (Nat.even_pow.mpr ⟨h, two_ne_zero⟩).neg_one_pow]
  · rw [h.neg_one_pow, h.pow.neg_one_pow]

/-- **Proposition 4.6.2**, (4.29), first line: for `n ≥ 1` the polynomial `H_n(r)` vanishes at
`r = -1, -2, …, -n + 1`. -/
@[enumerative_combinatorics "prop_4_6_2b"]
theorem eval_neg_eq_zero_of_eval_eq_magicCount {n : ℕ} (hn : 1 ≤ n) (p : ℚ[X])
    (hp : ∀ r : ℕ, p.eval (r : ℚ) = magicCount n r) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) :
    p.eval (-(k : ℚ)) = 0 := by
  have h := posMagicCount_eq_neg_one_pow_mul_eval_neg hn hp (m := k) (by omega)
  rw [posMagicCount_eq, if_neg (by omega), Nat.cast_zero, eq_comm, mul_eq_zero] at h
  exact h.resolve_left (pow_ne_zero _ (by norm_num))

/-- **Proposition 4.6.2**, (4.29), second line: for `n ≥ 1` the polynomial `H_n(r)` satisfies
`(-1)^{n-1} H_n(-n - r) = H_n(r)`, for every `r`. -/
@[enumerative_combinatorics "prop_4_6_2c"]
theorem neg_one_pow_mul_eval_neg_sub_eq_of_eval_eq_magicCount {n : ℕ} (hn : 1 ≤ n) (p : ℚ[X])
    (hp : ∀ r : ℕ, p.eval (r : ℚ) = magicCount n r) (r : ℚ) :
    (-1) ^ (n - 1) * p.eval (-(n : ℚ) - r) = p.eval r := by
  have key : ∀ m : ℕ, (-1) ^ (n - 1) * p.eval (-(n : ℚ) - m) = p.eval (m : ℚ) := by
    intro m
    have h := posMagicCount_eq_neg_one_pow_mul_eval_neg hn hp (m := m + n) (by omega)
    rw [posMagicCount_eq, if_pos (by omega), Nat.add_sub_cancel, ← hp] at h
    rw [h, Nat.cast_add, show -(n : ℚ) - m = -((m : ℚ) + n) by ring]
  have hq : C ((-1 : ℚ) ^ (n - 1)) * p.comp (-C (n : ℚ) - X) = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (Nat.cast_injective (R := ℚ))
    intro m
    simpa [eval_comp] using key m
  simpa [eval_comp] using congrArg (eval r) hq

/-! ### Proposition 4.6.4 -/

/-- **Proposition 4.6.4**, first part: for `n ≥ 1` there are polynomials `P_n` and `Q_n` with
`deg P_n = n(n - 1)/2` and `S_n(r) = P_n(r) + (-1)^r Q_n(r)` for all `r ∈ ℕ`. -/
@[enumerative_combinatorics "prop_4_6_4a"]
theorem exists_natDegree_eq_choose_symMagicCount_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ P Q : ℚ[X], P.natDegree = n.choose 2 ∧
      ∀ r : ℕ, (symMagicCount n r : ℚ) = P.eval (r : ℚ) + (-1) ^ r * Q.eval (r : ℚ) := by
  -- The hypothesis `1 ≤ n` of the statement is not needed (`dim Σ_n = n(n - 1)/2` holds for
  -- every `n`); it is discarded here.
  have _ : 1 ≤ n := hn
  obtain ⟨s, -, hden, hs⟩ := exists_finset_halfPerm_symBirkhoffPolytope_eq_convexHull n
  have hne := symBirkhoffPolytope_nonempty n
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp [hs] at hne
  have hN : (polytopeVertices s).lcm vecDen ∣ 2 := Finset.lcm_dvd fun a ha =>
    hden a (by classical exact Finset.filter_subset _ s ha)
  obtain ⟨P, Q, hPQ⟩ :=
    exists_eval_add_neg_one_pow_of_isQuasipolynomial hN (isQuasipolynomial_ehrhartCount hsne hs)
  refine ⟨P, Q, ?_, fun r => by rw [← ehrhartCount_symBirkhoffPolytope, hPQ]⟩
  obtain ⟨N, D, hND, -, hF⟩ := exists_isCoprime_ehrhartSeries_mul_eq ⟨s, hs⟩
  have h8c := rootMultiplicity_one_eq_polytopeDim_add_one ⟨s, hs⟩ hne hND hF
  rw [polytopeDim_symBirkhoffPolytope] at h8c
  have hser : ehrhartSeries (symBirkhoffPolytope n) =
      PowerSeries.mk fun r => (ehrhartCount (symBirkhoffPolytope n) r : ℚ) := by
    ext r
    rw [ehrhartSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs with hr
    · rw [hr, ehrhartCount_zero hne, Nat.cast_one]
    · rfl
  rw [hser] at hF
  have h := rootMultiplicity_one_eq_ite_of_eval_add_neg_one_pow hPQ hND hF
  split_ifs at h with hP
  · omega
  · omega

/-- With `S_n(r) = P(r) + (-1)^r Q(r)` on `ℕ`, reciprocity for `Σ_n` (Theorem 4.6.9 applied to the
extension of `S_n` to `ℤ`): `S̄_n(m) = (-1)^{n(n-1)/2} (P(-m) + (-1)^m Q(-m))` for `m ≥ 1`. -/
theorem symPosMagicCount_eq_neg_one_pow_mul_eval_neg {n : ℕ} (P Q : ℚ[X])
    (hPQ : ∀ r : ℕ, (symMagicCount n r : ℚ) = P.eval (r : ℚ) + (-1) ^ r * Q.eval (r : ℚ))
    {m : ℕ} (hm : 0 < m) :
    (symPosMagicCount n m : ℚ) =
      (-1) ^ n.choose 2 * (P.eval (-(m : ℚ)) + (-1) ^ m * Q.eval (-(m : ℚ))) := by
  obtain ⟨s, -, -, hs⟩ := exists_finset_halfPerm_symBirkhoffPolytope_eq_convexHull n
  have h := interiorEhrhartCount_eq_neg_one_pow_mul_of_isQuasipolynomialInt ⟨s, hs⟩
    (symBirkhoffPolytope_nonempty n) (isQuasipolynomialInt_two_eval_add_neg_one_zpow P Q)
    (fun r _ => by
      simp only [ehrhartCount_symBirkhoffPolytope, hPQ, Int.cast_natCast, zpow_natCast]) m hm
  rw [interiorEhrhartCount_symBirkhoffPolytope n hm, polytopeDim_symBirkhoffPolytope] at h
  rw [h]
  simp only [Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

/-- **Proposition 4.6.4**, second part: for `n ≥ 1`, with `S_n(r) = P_n(r) + (-1)^r Q_n(r)`
extended to all integers `r`, we have `S_n(-1) = S_n(-2) = ⋯ = S_n(-n + 1) = 0`. -/
@[enumerative_combinatorics "prop_4_6_4b"]
theorem eval_neg_add_neg_one_pow_mul_eval_neg_eq_zero_of_symMagicCount_eq {n : ℕ} (hn : 1 ≤ n)
    (P Q : ℚ[X])
    (hPQ : ∀ r : ℕ, (symMagicCount n r : ℚ) = P.eval (r : ℚ) + (-1) ^ r * Q.eval (r : ℚ))
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) :
    P.eval (-(k : ℚ)) + (-1) ^ k * Q.eval (-(k : ℚ)) = 0 := by
  have h := symPosMagicCount_eq_neg_one_pow_mul_eval_neg P Q hPQ (m := k) (by omega)
  rw [symPosMagicCount_eq, if_neg (by omega), Nat.cast_zero, eq_comm, mul_eq_zero] at h
  exact h.resolve_left (pow_ne_zero _ (by norm_num))

/-- **Proposition 4.6.4**, third part: for `n ≥ 1`, with `S_n(r) = P_n(r) + (-1)^r Q_n(r)`
extended to all integers `r`, we have `S_n(-n - r) = (-1)^{n(n-1)/2} S_n(r)` for every `r ∈ ℤ`. -/
@[enumerative_combinatorics "prop_4_6_4c"]
theorem eval_neg_sub_add_neg_one_zpow_eq_of_symMagicCount_eq {n : ℕ} (hn : 1 ≤ n) (P Q : ℚ[X])
    (hPQ : ∀ r : ℕ, (symMagicCount n r : ℚ) = P.eval (r : ℚ) + (-1) ^ r * Q.eval (r : ℚ))
    (r : ℤ) :
    P.eval ((-(n : ℤ) - r : ℤ) : ℚ) +
        (-1 : ℚ) ^ (-(n : ℤ) - r) * Q.eval ((-(n : ℤ) - r : ℤ) : ℚ) =
      (-1) ^ n.choose 2 * (P.eval (r : ℚ) + (-1 : ℚ) ^ r * Q.eval (r : ℚ)) := by
  set c := n.choose 2
  have key : ∀ m : ℕ, (C ((-1 : ℚ) ^ c) * P.comp (-C (n : ℚ) - X)).eval (m : ℚ) +
      (-1) ^ m * (C ((-1 : ℚ) ^ (c + n)) * Q.comp (-C (n : ℚ) - X)).eval (m : ℚ) =
        P.eval (m : ℚ) + (-1) ^ m * Q.eval (m : ℚ) := by
    intro m
    have h := symPosMagicCount_eq_neg_one_pow_mul_eval_neg P Q hPQ (m := m + n) (by omega)
    rw [symPosMagicCount_eq, if_pos (by omega), Nat.add_sub_cancel, hPQ] at h
    rw [h]
    simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_neg, eval_X, Nat.cast_add,
      show -(n : ℚ) - m = -((m : ℚ) + n) by ring]
    ring
  obtain ⟨hP, hQ⟩ := eq_and_eq_of_eval_add_neg_one_pow_eq key
  have hPr := congrArg (eval (r : ℚ)) hP
  have hQr := congrArg (eval (r : ℚ)) hQ
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_neg, eval_X] at hPr hQr
  have h1 : (-1 : ℚ) ≠ 0 := by norm_num
  have hr2 : (-1 : ℚ) ^ r * (-1) ^ r = 1 := by
    rw [← zpow_add₀ h1, Even.neg_one_zpow ⟨r, rfl⟩]
  have hz : (-1 : ℚ) ^ (-(n : ℤ) - r) = (-1) ^ n * (-1) ^ r := by
    rw [sub_eq_add_neg, zpow_add₀ h1, zpow_neg, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one,
      inv_eq_of_mul_eq_one_right hr2]
  have hc2 : (-1 : ℚ) ^ c * (-1) ^ c = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hcast : (((-(n : ℤ) - r : ℤ)) : ℚ) = -(n : ℚ) - r := by push_cast; ring
  rw [hcast, hz, ← hPr, ← hQr]
  linear_combination (-(P.eval (-(n : ℚ) - r) + (-1) ^ n * (-1) ^ r * Q.eval (-(n : ℚ) - r))) * hc2

end EnumerativeCombinatorics
