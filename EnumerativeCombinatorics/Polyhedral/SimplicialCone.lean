/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.Polyhedral.TriangulationPoset
public import EnumerativeCombinatorics.Polyhedral.TriangulationDecomposition

/-!
# Simplicial cones: lattice points, rational coordinates and the fundamental parallelepiped

## Decompositions over the fundamental parallelepiped

Auxiliary facts for Lemma 4.5.7 of Stanley, *Enumerative Combinatorics* Vol. 1 (p. 553): the
rational embedding `castQ : ℕ^ι → ℚ^ι` commutes with nonnegative integer combinations, a vector
that is a nonnegative rational combination of `α₁, …, α_t` has a positive multiple that is a
nonnegative integer combination of them, and subtracting an integer combination with smaller
coefficients stays in `ℕ^ι`.

### Main results

* `castQ_add_sum_nsmul`: `castQ (β + ∑ aᵢαᵢ) = castQ β + ∑ aᵢ castQ αᵢ`.
* `exists_nsmul_eq_sum_of_castQ_eq`: if `castQ γ = ∑ bᵢ castQ αᵢ` with `bᵢ ≥ 0`, then
  `nγ = ∑ cᵢαᵢ` with `n > 0` and `cᵢ = n bᵢ`.
* `sum_nsmul_le_and_castQ_sub_sum_nsmul`: if `castQ γ = ∑ bᵢ castQ αᵢ` and `aᵢ ≤ bᵢ`, then
  `∑ aᵢαᵢ ≤ γ` and `castQ (γ - ∑ aᵢαᵢ) = ∑ (bᵢ - aᵢ) castQ αᵢ`.

## Rational coordinates for quasigenerators

For vectors `α₁, …, α_t ∈ ℕ^ι`, a vector `γ ∈ ℕ^ι` lies in the simplicial monoid of the `αᵢ`
exactly when `γ̂ = q₁α̂₁ + ⋯ + q_tα̂_t` in `ℚ^ι` with all `qᵢ ≥ 0`, and in its interior exactly
when this holds with all `qᵢ > 0`. Consequently rescaling and reindexing the `αᵢ` by positive
rationals does not change these sets. We also show that a nonzero `α ∈ ℕ^ι` has a primitive
positive rational multiple `β ∈ ℕ^ι`: every `γ ∈ ℕ^ι` that is a nonnegative rational multiple of
`β` is a natural multiple of `β`.

### Main results

* `mem_simplicialMonoid_iff_castQ`, `mem_simplicialInterior_iff_castQ`: rational
  coordinates.
* `simplicialMonoid_subset_of_equiv`, `simplicialInterior_subset_of_equiv`:
  invariance under positive rescaling and reindexing.
* `exists_injective_smul_of_mem_cone`: if two finite families of vectors lie in each
  other's nonnegative cones and the first is linearly independent, each member of the first is a
  positive multiple of a member of the second, injectively.
* `exists_primitive_multiple`: primitive multiples.

### References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 1][stanley2012], Section 4.5, pp. 553-555.

## Lattice points of simplicial cones

The lattice points of the cone spanned by `α̂₁, …, α̂_t` form the monoid `M(α)`, a nonnegative
rational vector has a positive integer multiple in `ℕ^ι`, and the extreme rays of the cone spanned
by a finite linearly independent set `S` are the rays spanned by the elements of `S`
(Stanley, *Enumerative Combinatorics* Vol. 1, Lemma 4.5.6).

### Main results

* `latticePts_hull_range_eq`: The lattice points of the cone spanned by `α̂₁, …, α̂_t` form the
  monoid `M(α)`.
* `isQuasigenerators_of_hull_eq`: Linearly independent `α̂₁, …, α̂_t` spanning a cone `σ` are
  quasigenerators of the lattice points of `σ`.
* `isExtremeRay_hull_iff`: The extreme rays of the cone spanned by a finite linearly independent
  set `S` are the rays spanned by the elements of `S`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable {ι : Type*}

/-- The map `castQ : ℕ^ι → ℚ^ι` is injective. -/
theorem castQ_injective : Function.Injective (castQ : (ι → ℕ) → ι → ℚ) := fun a b h =>
  funext fun i => by simpa [castQ] using congrFun h i

/-- The image under `castQ` of a nonzero vector of `ℕ^ι` is nonzero. -/
theorem castQ_ne_zero {a : ι → ℕ} (ha : a ≠ 0) : castQ a ≠ 0 := fun h =>
  ha (castQ_injective (h.trans (by ext; simp [castQ])))

/-- `castQ (n • a) = n • castQ a`. -/
@[simp] theorem castQ_nsmul (n : ℕ) (a : ι → ℕ) : castQ (n • a) = (n : ℚ) • castQ a := by
  ext
  simp [castQ]

/-- `castQ` sends a `ℕ`-linear combination `∑ cᵢ αᵢ` to the rational combination
`∑ cᵢ castQ αᵢ`. -/
theorem castQ_sum_smul {t : ℕ} (c : Fin t → ℕ) (α : Fin t → ι → ℕ) :
    castQ (∑ i, c i • α i) = ∑ i, (c i : ℚ) • castQ (α i) := by
  ext
  simp [castQ, Finset.sum_apply]

/-- A family of nonnegative rationals has a positive common denominator. -/
theorem exists_nat_mul_eq_nat {κ : Type*} [Finite κ] (v : κ → ℚ) (hv : ∀ i, 0 ≤ v i) :
    ∃ N : ℕ, 0 < N ∧ ∃ u : κ → ℕ, ∀ i, (u i : ℚ) = N * v i := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨∏ i, (v i).den, Finset.prod_pos fun i _ => (v i).den_pos,
    fun i => (∏ j, (v j).den) / (v i).den * (v i).num.toNat, fun i => ?_⟩
  have hd : (v i).den ∣ ∏ j, (v j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hnum : (((v i).num.toNat : ℤ) : ℚ) = (v i).num := by
    rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hv i))]
  have hk : (((∏ j, (v j).den) / (v i).den : ℕ) : ℚ) * (v i).den = ∏ j, ((v j).den : ℚ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hd]
    push_cast
    rfl
  push_cast
  rw [show ((v i).num.toNat : ℚ) = (((v i).num.toNat : ℤ) : ℚ) by norm_cast, hnum]
  conv_rhs => rw [← Rat.num_div_den (v i)]
  have : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).den_ne_zero
  field_simp
  linear_combination ((v i).num : ℚ) * hk

/-- Clearing denominators: if `γ̂ = ∑ ρᵢ α̂ᵢ` with `ρᵢ ≥ 0`, then `nγ = ∑ cᵢ αᵢ` with `n ∈ ℙ`
and `cᵢ = nρᵢ`. -/
theorem exists_nsmul_eq_sum_of_castQ_eq {t : ℕ} {α : Fin t → ι → ℕ} {γ : ι → ℕ}
    {ρ : Fin t → ℚ} (hρ : ∀ i, 0 ≤ ρ i) (h : castQ γ = ∑ i, ρ i • castQ (α i)) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : Fin t → ℕ, (∀ i, (c i : ℚ) = n * ρ i) ∧
      n • γ = ∑ i, c i • α i := by
  obtain ⟨n, hn, c, hc⟩ := exists_nat_mul_eq_nat ρ hρ
  refine ⟨n, hn, c, hc, castQ_injective ?_⟩
  rw [castQ_nsmul, castQ_sum_smul, h, Finset.smul_sum]
  simp_rw [hc, smul_smul]

/-- If `nγ = ∑ cᵢ αᵢ` with `n > 0`, then `γ̂ = ∑ (cᵢ / n) α̂ᵢ`. -/
theorem castQ_eq_sum_of_nsmul_eq {t : ℕ} {α : Fin t → ι → ℕ} {γ : ι → ℕ} {n : ℕ} (hn : 0 < n)
    {c : Fin t → ℕ} (h : n • γ = ∑ i, c i • α i) :
    castQ γ = ∑ i, ((c i : ℚ) / n) • castQ (α i) := by
  have h' := congrArg castQ h
  rw [castQ_nsmul, castQ_sum_smul] at h'
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  calc castQ γ = (n : ℚ)⁻¹ • ((n : ℚ) • castQ γ) := by rw [inv_smul_smul₀ hn']
    _ = _ := by
      rw [h', Finset.smul_sum]
      simp_rw [smul_smul, div_eq_inv_mul]

/-- `castQ (β + ∑ aᵢαᵢ) = castQ β + ∑ aᵢ castQ αᵢ`. -/
theorem castQ_add_sum_nsmul {t : ℕ} (β : ι → ℕ) (a : Fin t → ℕ)
    (α : Fin t → ι → ℕ) :
    castQ (β + ∑ i, a i • α i) = castQ β + ∑ i, (a i : ℚ) • castQ (α i) := by
  funext j
  simp [castQ, Finset.sum_apply]

/-- If `castQ γ = ∑ bᵢ castQ αᵢ` and `aᵢ ≤ bᵢ`, then `∑ aᵢαᵢ ≤ γ` and the difference has
coefficients `bᵢ - aᵢ`. -/
theorem sum_nsmul_le_and_castQ_sub_sum_nsmul {t : ℕ} {α : Fin t → ι → ℕ} {γ : ι → ℕ}
    {b : Fin t → ℚ} (a : Fin t → ℕ) (hab : ∀ i, (a i : ℚ) ≤ b i)
    (hγ : castQ γ = ∑ i, b i • castQ (α i)) :
    ∑ i, a i • α i ≤ γ ∧
      castQ (γ - ∑ i, a i • α i) = ∑ i, (b i - a i) • castQ (α i) := by
  have hle : ∑ i, a i • α i ≤ γ := by
    intro j
    have h := congrFun hγ j
    have h2 := congrFun (castQ_sum_smul a α) j
    simp only [castQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h h2 ⊢
    have key : ((∑ i, a i * α i j : ℕ) : ℚ) ≤ (γ j : ℚ) := by
      rw [h2, h]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hab i) (Nat.cast_nonneg _)
    exact_mod_cast key
  refine ⟨hle, ?_⟩
  funext j
  have h := congrFun hγ j
  have h2 := congrFun (castQ_sum_smul a α) j
  have hj : ∑ i, a i * α i j ≤ γ j := by simpa [Finset.sum_apply] using hle j
  simp only [castQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h h2 ⊢
  rw [Nat.cast_sub hj, h, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- If `castQ γ = ∑ bᵢ castQ αᵢ` with `bᵢ ≤ 1`, then `γ ≤ ∑ αᵢ` and the difference has
coefficients `1 - bᵢ`. -/
theorem le_sum_and_castQ_sum_sub {t : ℕ} {α : Fin t → ι → ℕ} {γ : ι → ℕ}
    {b : Fin t → ℚ} (hb : ∀ i, b i ≤ 1) (hγ : castQ γ = ∑ i, b i • castQ (α i)) :
    γ ≤ ∑ i, α i ∧ castQ ((∑ i, α i) - γ) = ∑ i, (1 - b i) • castQ (α i) := by
  have hle : γ ≤ ∑ i, α i := by
    intro j
    have h := congrFun hγ j
    simp only [castQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    have key : (γ j : ℚ) ≤ ((∑ i, α i j : ℕ) : ℚ) := by
      rw [h]
      push_cast
      exact Finset.sum_le_sum fun i _ =>
        mul_le_of_le_one_left (Nat.cast_nonneg _) (hb i)
    exact_mod_cast key
  refine ⟨hle, ?_⟩
  funext j
  have h := congrFun hγ j
  have hj : γ j ≤ ∑ i, α i j := by simpa [Finset.sum_apply] using hle j
  simp only [castQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h ⊢
  rw [Nat.cast_sub hj, h]
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Linear independence over `ℚ` makes the coefficients of a rational combination unique. -/
theorem eq_of_sum_smul_eq {t : ℕ} {v : Fin t → ι → ℚ} (hv : LinearIndependent ℚ v)
    {x y : Fin t → ℚ} (h : ∑ i, x i • v i = ∑ i, y i • v i) : x = y := by
  funext i
  have := Fintype.linearIndependent_iff.mp hv (x - y) (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  simpa [sub_eq_zero] using this i

/-- Two natural numbers whose difference is a difference of two rationals of distance `< 1` are
equal. -/
theorem eq_of_add_natCast_eq_of_sub_lt_one {a a' : ℕ} {b b' : ℚ} (h : b + a = b' + a')
    (h1 : b' - b < 1) (h2 : b - b' < 1) : a = a' := by
  have h3 : (a : ℚ) < a' + 1 := by linarith
  have h4 : (a' : ℚ) < a + 1 := by linarith
  have h5 : a < a' + 1 := by exact_mod_cast h3
  have h6 : a' < a + 1 := by exact_mod_cast h4
  omega

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

variable {ι : Type*}

/-- `n γ = ∑ᵢ cᵢ αᵢ` in `ℕ^ι` if and only if the same identity holds after casting to `ℚ^ι`. -/
theorem nsmul_eq_sum_nsmul_iff_castQ {t : ℕ} (α : Fin t → ι → ℕ) (γ : ι → ℕ) (n : ℕ)
    (c : Fin t → ℕ) :
    n • γ = ∑ i, c i • α i ↔ (n : ℚ) • castQ γ = ∑ i, (c i : ℚ) • castQ (α i) := by
  rw [← castQ_nsmul, ← castQ_sum_smul]
  exact castQ_injective.eq_iff.symm

/-- Rational coordinates for the simplicial monoid. -/
theorem mem_simplicialMonoid_iff_castQ {t : ℕ} (α : Fin t → ι → ℕ) (γ : ι → ℕ) :
    γ ∈ simplicialMonoid α ↔
      ∃ q : Fin t → ℚ, (∀ i, 0 ≤ q i) ∧ castQ γ = ∑ i, q i • castQ (α i) := by
  constructor
  · rintro ⟨n, hn, c, h⟩
    exact ⟨_, fun i => by positivity, castQ_eq_sum_of_nsmul_eq hn h⟩
  · rintro ⟨q, hq, h⟩
    obtain ⟨n, hn, c, hc⟩ := exists_nat_mul_eq_nat q hq
    refine ⟨n, hn, c, (nsmul_eq_sum_nsmul_iff_castQ α γ n c).2 ?_⟩
    rw [h, Finset.smul_sum]
    simp_rw [hc, smul_smul]

/-- Rational coordinates for the interior of the simplicial monoid. -/
theorem mem_simplicialInterior_iff_castQ {t : ℕ} (α : Fin t → ι → ℕ) (γ : ι → ℕ) :
    γ ∈ simplicialInterior α ↔
      ∃ q : Fin t → ℚ, (∀ i, 0 < q i) ∧ castQ γ = ∑ i, q i • castQ (α i) := by
  constructor
  · rintro ⟨n, hn, c, hc, h⟩
    exact ⟨_, fun i => div_pos (Nat.cast_pos.2 (hc i)) (Nat.cast_pos.2 hn),
      castQ_eq_sum_of_nsmul_eq hn h⟩
  · rintro ⟨q, hq, h⟩
    obtain ⟨n, hn, c, hc⟩ := exists_nat_mul_eq_nat q fun i => (hq i).le
    refine ⟨n, hn, c, fun i => ?_, (nsmul_eq_sum_nsmul_iff_castQ α γ n c).2 ?_⟩
    · rw [← Nat.cast_pos (α := ℚ), hc]
      exact mul_pos (Nat.cast_pos.2 hn) (hq i)
    · rw [h, Finset.smul_sum]
      simp_rw [hc, smul_smul]

/-- If `w'_{e(i)} = rᵢ wᵢ` for a bijection `e` and nonzero `rᵢ`, then
`∑ᵢ qᵢ wᵢ = ∑_j (q_{e⁻¹(j)} / r_{e⁻¹(j)}) w'_j`. -/
theorem sum_smul_eq_sum_smul_of_equiv {M : Type*} [AddCommGroup M] [Module ℚ M] {t s : ℕ}
    {w : Fin t → M} {w' : Fin s → M} (e : Fin t ≃ Fin s) (r : Fin t → ℚ) (hr : ∀ i, r i ≠ 0)
    (h : ∀ i, w' (e i) = r i • w i) (q : Fin t → ℚ) :
    ∑ i, q i • w i = ∑ j, (q (e.symm j) / r (e.symm j)) • w' j := by
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.symm_apply_apply, h, smul_smul, div_mul_cancel₀ _ (hr i)]

/-- If `α̂'_{e(i)} = rᵢ α̂ᵢ` for a bijection `e` and positive rationals `rᵢ`, then the
simplicial monoid of `α` is contained in that of `α'`. -/
theorem simplicialMonoid_subset_of_equiv {t s : ℕ} {α : Fin t → ι → ℕ}
    {α' : Fin s → ι → ℕ} (e : Fin t ≃ Fin s) (r : Fin t → ℚ) (hr : ∀ i, 0 < r i)
    (h : ∀ i, castQ (α' (e i)) = r i • castQ (α i)) :
    simplicialMonoid α ⊆ simplicialMonoid α' := by
  intro γ hγ
  obtain ⟨q, hq, hγ⟩ := (mem_simplicialMonoid_iff_castQ α γ).1 hγ
  exact (mem_simplicialMonoid_iff_castQ α' γ).2 ⟨_, fun j => div_nonneg (hq _) (hr _).le,
    hγ.trans (sum_smul_eq_sum_smul_of_equiv e r (fun i => (hr i).ne') h q)⟩

/-- If `α̂'_{e(i)} = rᵢ α̂ᵢ` for a bijection `e` and positive rationals `rᵢ`, then the
interior of the simplicial monoid of `α` is contained in that of `α'`. -/
theorem simplicialInterior_subset_of_equiv {t s : ℕ} {α : Fin t → ι → ℕ}
    {α' : Fin s → ι → ℕ} (e : Fin t ≃ Fin s) (r : Fin t → ℚ) (hr : ∀ i, 0 < r i)
    (h : ∀ i, castQ (α' (e i)) = r i • castQ (α i)) :
    simplicialInterior α ⊆ simplicialInterior α' := by
  intro γ hγ
  obtain ⟨q, hq, hγ⟩ := (mem_simplicialInterior_iff_castQ α γ).1 hγ
  exact (mem_simplicialInterior_iff_castQ α' γ).2 ⟨_, fun j => div_pos (hq _) (hr _),
    hγ.trans (sum_smul_eq_sum_smul_of_equiv e r (fun i => (hr i).ne') h q)⟩

/-- Each `α_j` lies in the simplicial monoid of `α`. -/
theorem mem_simplicialMonoid_self {t : ℕ} (α : Fin t → ι → ℕ) (j : Fin t) :
    α j ∈ simplicialMonoid α :=
  ⟨1, one_pos, Pi.single j 1, by simp [Pi.single_apply, ite_smul]⟩

/-- Every member of a family of quasigenerators is nonzero. -/
theorem ne_zero_of_isQuasigenerators {F : Set (ι → ℕ)} {t : ℕ} {α : Fin t → ι → ℕ}
    (h : IsQuasigenerators F α) (i : Fin t) : α i ≠ 0 := fun h0 =>
  h.1.ne_zero i (by simp [h0])

/-- If `w'_j = ∑ᵢ b_{ji} wᵢ` and `wᵢ = ∑_j b'_{ij} w'_j` with nonnegative coefficients and the
`wᵢ` are linearly independent, then each `wᵢ` is a positive multiple of some `w'_{e(i)}`, with `e`
injective. -/
theorem exists_injective_smul_of_mem_cone {M : Type*} [AddCommGroup M] [Module ℚ M]
    {t s : ℕ} {w : Fin t → M} {w' : Fin s → M} (hw : LinearIndependent ℚ w)
    (hB : ∀ j, ∃ b : Fin t → ℚ, (∀ i, 0 ≤ b i) ∧ w' j = ∑ i, b i • w i)
    (hB' : ∀ i, ∃ b : Fin s → ℚ, (∀ j, 0 ≤ b j) ∧ w i = ∑ j, b j • w' j) :
    ∃ e : Fin t → Fin s, Function.Injective e ∧ ∀ i, ∃ q : ℚ, 0 < q ∧ w' (e i) = q • w i := by
  classical
  choose B hB0 hB using hB
  choose B' hB'0 hB' using hB'
  have key : ∀ i k, ∑ j, B' i j * B j k = if k = i then 1 else 0 := by
    intro i k
    have h1 : ∑ k, (∑ j, B' i j * B j k) • w k = ∑ k, (if k = i then (1 : ℚ) else 0) • w k := by
      rw [show ∑ k, (if k = i then (1 : ℚ) else 0) • w k = w i by simp [ite_smul]]
      conv_rhs => rw [hB' i]
      simp_rw [hB, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    exact Fintype.linearIndependent_iffₛ.1 hw _ _ h1 k
  have hnn : ∀ i k j, 0 ≤ B' i j * B j k := fun i k j => mul_nonneg (hB'0 i j) (hB0 j k)
  have hex : ∀ i, ∃ j, 0 < B' i j ∧ 0 < B j i := by
    intro i
    by_contra! hcon
    have h0 : ∑ j, B' i j * B j i = 0 := Finset.sum_eq_zero fun j _ => by
      rcases (hB'0 i j).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [le_antisymm (hcon j h) (hB0 j i), mul_zero]
    rw [key, if_pos rfl] at h0
    exact one_ne_zero h0
  choose e he using hex
  have hzero : ∀ i k, k ≠ i → B (e i) k = 0 := by
    intro i k hki
    have h0 := key i k
    rw [if_neg hki, Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i k j] at h0
    exact (mul_eq_zero.1 (h0 (e i) (Finset.mem_univ _))).resolve_left (he i).1.ne'
  refine ⟨e, fun i i' hii' => ?_, fun i => ⟨B (e i) i, (he i).2, ?_⟩⟩
  · by_contra hne
    have := hzero i i' (Ne.symm hne)
    rw [hii'] at this
    exact (he i').2.ne' this
  · rw [hB, Fintype.sum_eq_single i fun k hk => by rw [hzero i k hk, zero_smul]]

/-- A nonzero `α ∈ ℕ^ι` has a primitive positive rational multiple `β ∈ ℕ^ι`. -/
theorem exists_primitive_multiple {α : ι → ℕ} (hα : α ≠ 0) :
    ∃ β : ι → ℕ, (∃ r : ℚ, 0 < r ∧ castQ β = r • castQ α) ∧
      ∀ (γ : ι → ℕ) (s : ℚ), 0 ≤ s → castQ γ = s • castQ β →
        ∃ m : ℕ, (m : ℚ) = s ∧ γ = m • β := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, α l ≠ 0 := Function.ne_iff.1 hα
  let P : ℕ → Prop := fun k => ∃ β : ι → ℕ, β l = k ∧ ∃ r : ℚ, 0 < r ∧ castQ β = r • castQ α
  have hP : ∃ k, P k := ⟨α l, α, rfl, 1, one_pos, (one_smul _ _).symm⟩
  obtain ⟨β, hβl, r, hr, hβ⟩ := Nat.find_spec hP
  have hβi : ∀ i, (β i : ℚ) = r * α i := fun i => by simpa [castQ] using congrFun hβ i
  have hβl0 : (0 : ℚ) < β l := by
    rw [hβi]
    exact mul_pos hr (by exact_mod_cast Nat.pos_of_ne_zero hl)
  refine ⟨β, ⟨r, hr, hβ⟩, fun γ s hs hγ => ?_⟩
  have hγi : ∀ i, (γ i : ℚ) = s * β i := fun i => by simpa [castQ] using congrFun hγ i
  set m := ⌊s⌋₊
  have hm : (m : ℚ) ≤ s := Nat.floor_le hs
  have hlt : s - m < 1 := by linarith [Nat.lt_floor_add_one s]
  have hcoord : ∀ i, ((γ i - m * β i : ℕ) : ℚ) = (s - m) * β i := by
    intro i
    have hle : m * β i ≤ γ i := by
      have : ((m * β i : ℕ) : ℚ) ≤ γ i := by
        rw [hγi, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)
      exact_mod_cast this
    rw [Nat.cast_sub hle, hγi, Nat.cast_mul]
    ring
  rcases (sub_nonneg.2 hm).eq_or_lt with h0 | hpos
  · refine ⟨m, by linarith, castQ_injective ?_⟩
    rw [castQ_nsmul, hγ]
    congr 1
    linarith
  · exfalso
    have hPδ : P (γ l - m * β l) := ⟨fun i => γ i - m * β i, rfl, (s - m) * r, mul_pos hpos hr,
      by
        funext i
        change ((γ i - m * β i : ℕ) : ℚ) = (s - m) * r * α i
        rw [hcoord, hβi]
        ring⟩
    have hmin := Nat.find_min' hP hPδ
    rw [← hβl] at hmin
    have hle : ((β l : ℕ) : ℚ) ≤ ((γ l - m * β l : ℕ) : ℚ) := by exact_mod_cast hmin
    rw [hcoord] at hle
    nlinarith

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

variable {ι : Type*}

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A vector lies in the cone spanned by `w₁, …, w_t` if and only if it is a nonnegative
rational combination of the `wᵢ`. -/
theorem mem_hull_range_iff {t : ℕ} (w : Fin t → V) (x : V) :
    x ∈ PointedCone.hull ℚ (Set.range w) ↔ ∃ ρ : Fin t → ℚ, (∀ i, 0 ≤ ρ i) ∧
      x = ∑ i, ρ i • w i := by
  rw [PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun i => c i, fun i => (c i).2, rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨fun i => ⟨ρ i, hρ i⟩, rfl⟩

/-- A vector lies in the ray spanned by `v` if and only if it is a nonnegative multiple of `v`. -/
theorem mem_hull_singleton_iff (v x : V) :
    x ∈ PointedCone.hull ℚ {v} ↔ ∃ r : ℚ, 0 ≤ r ∧ x = r • v := by
  rw [PointedCone.hull, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

/-- The lattice points of the cone spanned by `α̂₁, …, α̂_t` form the monoid `M(α)`. -/
theorem latticePts_hull_range_eq {t : ℕ} (α : Fin t → ι → ℕ) :
    latticePts (PointedCone.hull ℚ (Set.range fun i => castQ (α i))) = simplicialMonoid α := by
  ext γ
  simp only [latticePts, Set.mem_ofPred_eq, mem_hull_range_iff, simplicialMonoid]
  constructor
  · rintro ⟨ρ, hρ, h⟩
    obtain ⟨n, hn, c, -, hc⟩ := exists_nsmul_eq_sum_of_castQ_eq hρ h
    exact ⟨n, hn, c, hc⟩
  · rintro ⟨n, hn, c, h⟩
    exact ⟨_, fun i => by positivity, castQ_eq_sum_of_nsmul_eq hn h⟩

/-- If `α̂₁, …, α̂_t` are linearly independent and span the cone `σ`, they are quasigenerators of
the lattice points of `σ`. -/
theorem isQuasigenerators_of_hull_eq {t : ℕ} {α : Fin t → ι → ℕ}
    {σ : PointedCone ℚ (ι → ℚ)} (hli : LinearIndependent ℚ fun i => castQ (α i))
    (hσ : PointedCone.hull ℚ (Set.range fun i => castQ (α i)) = σ) :
    IsQuasigenerators (latticePts σ) α :=
  ⟨hli, hσ ▸ latticePts_hull_range_eq α⟩

/-- Positive rescalings of a family span the same cone. -/
theorem hull_range_smul_eq {t : ℕ} (π : Fin t → V) (r : Fin t → ℚ) (hr : ∀ i, 0 < r i) :
    PointedCone.hull ℚ (Set.range fun i => r i • π i) = PointedCone.hull ℚ (Set.range π) := by
  apply le_antisymm
  · rw [PointedCone.hull, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (PointedCone.hull ℚ (Set.range π)).smul_mem (hr i).le
      (Submodule.subset_span ⟨i, rfl⟩)
  · rw [PointedCone.hull, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : π i = (r i)⁻¹ • (r i • π i) := by rw [inv_smul_smul₀ (hr i).ne']
    rw [SetLike.mem_coe, this]
    exact (PointedCone.hull ℚ (Set.range fun i => r i • π i)).smul_mem
      (inv_pos.mpr (hr i)).le (Submodule.subset_span ⟨i, rfl⟩)

/-- Positive rescalings of a linearly independent family are linearly independent. -/
theorem linearIndependent_smul_of_pos {t : ℕ} {π : Fin t → V} (hπ : LinearIndependent ℚ π)
    (r : Fin t → ℚ) (hr : ∀ i, 0 < r i) : LinearIndependent ℚ fun i => r i • π i :=
  hπ.units_smul fun i => Units.mk0 (r i) (hr i).ne'

/-- Two nonzero multiples of elements of a linearly independent set agree only if the elements
do. -/
theorem eq_of_smul_eq_smul {S : Set V} (hli : LinearIndepOn ℚ id S) {v v' : V} (hv : v ∈ S)
    (hv' : v' ∈ S) {r r' : ℚ} (hr : r ≠ 0) (h : r • v = r' • v') : v = v' := by
  by_contra hne
  have hpair : LinearIndepOn ℚ id {v, v'} :=
    hli.mono (Set.insert_subset hv (Set.singleton_subset_iff.mpr hv'))
  rw [LinearIndepOn.pair_iff _ hne] at hpair
  exact hr (hpair r (-r') (by simp [h])).1

/-- The extreme rays of the cone spanned by a finite linearly independent set `S` are the rays
spanned by the elements of `S`. -/
theorem isExtremeRay_hull_iff [FiniteDimensional ℚ V] {S : Set V} (hS : S.Finite)
    (hli : LinearIndepOn ℚ id S) {R : PointedCone ℚ V} :
    IsExtremeRay (PointedCone.hull ℚ S) R ↔ ∃ v ∈ S, R = PointedCone.hull ℚ {v} := by
  constructor
  · rintro ⟨hface, hdim⟩
    obtain ⟨T, hTS, rfl⟩ := (isFaceOf_hull_iff hS hli).mp hface
    have := (hS.subset hTS).fintype
    rw [coneDim, span_hull, finrank_span_set_eq_card (hli.mono hTS)] at hdim
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdim
    obtain rfl : T = {v} := by rw [← Set.coe_toFinset T, hv, Finset.coe_singleton]
    exact ⟨v, hTS rfl, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(isFaceOf_hull_iff hS hli).mpr ⟨{v}, Set.singleton_subset_iff.mpr hv, rfl⟩, ?_⟩
    rw [coneDim, span_hull, finrank_span_singleton]
    exact hli.ne_zero hv

/-- Reindexing a sum over the finite set `range w` along an injective `w`. -/
theorem sum_toFinset_range_extend_smul {t : ℕ} {w : Fin t → V} (hw : Function.Injective w)
    (hT : (Set.range w).Finite) (ρ : Fin t → ℚ) :
    ∑ s ∈ hT.toFinset, Function.extend w ρ 0 s • s = ∑ i, ρ i • w i := by
  classical
  rw [show hT.toFinset = Finset.univ.image w by ext; simp,
    Finset.sum_image fun i _ j _ h => hw h]
  simp [hw.extend_apply]

/-- The members of a triangulation of the solution cone have nonnegative coordinates. -/
theorem nonneg_of_mem_of_isTriangulation_solCone [Fintype ι] {κ : Type*} {Φ : Matrix κ ι ℤ}
    {Γ : Finset (PointedCone ℚ (ι → ℚ))} (hΓ : IsTriangulation (solCone Φ) Γ)
    {σ : PointedCone ℚ (ι → ℚ)} (hσ : σ ∈ Γ) {v : ι → ℚ} (hv : v ∈ σ) (j : ι) : 0 ≤ v j :=
  (le_of_mem_triang hΓ hσ hv).1 j

end EnumerativeCombinatorics
