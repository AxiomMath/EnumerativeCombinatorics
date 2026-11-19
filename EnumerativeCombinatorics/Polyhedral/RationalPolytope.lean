/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.Polyhedral.MinkowskiWeyl

/-!
# Rational polytopes and the monoid `E_P`

## Auxiliary facts on lattice points and the monoid `E_P`

Lattice points of an integral translate, the intrinsic interior of a translate, the passage
between the rational inequalities defining `E_P` and membership of `γ / t` in the polyhedron, and
the arithmetic of denominators of rational numbers used for `den α` (Section 4.6.2 of Stanley,
*Enumerative Combinatorics* Vol. 1).

### Main results

* `EnumerativeCombinatorics.latticePoints_intVec_vadd`: the lattice points of `γ + S` are the
  translates by `γ` of those of `S`.
* `EnumerativeCombinatorics.intrinsicInterior_vadd`: `(v + S)° = v + S°`.
* `EnumerativeCombinatorics.div_mem_hPolyhedron_iff`: `v / s ∈ H(δ, a)` iff `v · δᵢ ≤ aᵢ s`.
* `EnumerativeCombinatorics.den_dvd_of_natCast_mul_eq_intCast`: if `u r ∈ ℤ` then `den r ∣ u`.
* `EnumerativeCombinatorics.exists_int_ne_zero_sum_mul_eq_zero`: a rational matrix with a nonzero
  real kernel vector has a nonzero integral one.
* `EnumerativeCombinatorics.eq_zero_of_mem_ehrhartMonoid_of_snd_eq_zero`: for nonempty bounded
  `P`, the only element `(γ, 0)` of `E_P` is `0`.
* `EnumerativeCombinatorics.isCompletelyFundamental_of_mem_extremePoints`,
  `EnumerativeCombinatorics.mem_extremePoints_of_isCompletelyFundamental`,
  `EnumerativeCombinatorics.snd_eq_vecDen_of_isCompletelyFundamental`: the two directions of
  Lemma 4.6.7.

## Rational polytopes and the monoid `E_P`

Section 4.6.2 of Stanley, *Enumerative Combinatorics* Vol. 1, pp. 566-567: the vertices of a
convex polytope `P = conv S` lie in `S` and span `P`; a rational polytope is the same as a bounded
polyhedron cut out by rational inequalities; the counts `i(P, n)` and `ī(P, n)` are finite, are
unchanged by an integral translation, and `i(P, 0) = 1`; and for `P` cut out by `α · δᵢ ≤ aᵢ`, the
nonzero elements of the monoid `E_P` are the pairs `(γ, t)` with `γ / t ∈ P` (Lemma 4.6.6), its
completely fundamental elements being the pairs `((den α) α, den α)` for the vertices `α` of `P`
(Lemma 4.6.7).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Pointwise

variable {ι : Type*}

/-- The lattice points of an integral translate `γ + S` are the translates of those of `S`. -/
theorem latticePoints_intVec_vadd (γ : ι → ℤ) (S : Set (ι → ℝ)) :
    latticePoints (intVec γ +ᵥ S) = (γ + ·) '' latticePoints S := by
  ext z
  simp only [latticePoints, Set.mem_vadd_set, Set.mem_image, Set.mem_ofPred_eq, vadd_eq_add]
  constructor
  · rintro ⟨y, hy, hyz⟩
    refine ⟨z - γ, ?_, by abel⟩
    convert hy
    funext i
    have := congrFun hyz i
    simp only [intVec, Pi.add_apply, Pi.sub_apply, Int.cast_sub] at this ⊢
    linarith
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, by funext i; simp [intVec]⟩

/-- An integral translation does not change the number of lattice points of a set. -/
theorem ncard_latticePoints_intVec_vadd (γ : ι → ℤ) (S : Set (ι → ℝ)) :
    (latticePoints (intVec γ +ᵥ S)).ncard = (latticePoints S).ncard := by
  rw [latticePoints_intVec_vadd, Set.ncard_image_of_injective _ (add_right_injective γ)]

/-- Dilating a translate: `n (γ + S) = nγ + nS`. -/
theorem natCast_smul_intVec_vadd (n : ℕ) (γ : ι → ℤ) (S : Set (ι → ℝ)) :
    (n : ℝ) • (intVec γ +ᵥ S) = intVec ((n : ℤ) • γ) +ᵥ (n : ℝ) • S := by
  rw [show intVec ((n : ℤ) • γ) = (n : ℝ) • intVec γ by funext i; simp [intVec]]
  ext x
  simp only [Set.mem_smul_set, Set.mem_vadd_set, vadd_eq_add]
  constructor <;> rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩ <;> exact ⟨_, ⟨p, hp, rfl⟩, by rw [smul_add]⟩

/-- The relative interior of a translate is the translate of the relative interior. -/
theorem intrinsicInterior_vadd (v : ι → ℝ) (S : Set (ι → ℝ)) :
    intrinsicInterior ℝ (v +ᵥ S) = v +ᵥ intrinsicInterior ℝ S := by
  have := ContinuousAffineEquiv.intrinsicInterior_image
    (ContinuousAffineEquiv.constVAdd ℝ (ι → ℝ) v) S
  change intrinsicInterior ℝ ((v +ᵥ ·) '' S) = (v +ᵥ ·) '' _ at this
  rwa [Set.image_vadd, Set.image_vadd] at this

/-- If `u r` is an integer, `u ∈ ℕ`, then the denominator of `r` divides `u`. -/
theorem den_dvd_of_natCast_mul_eq_intCast {r : ℚ} {u : ℕ} {m : ℤ} (h : (u : ℚ) * r = m) :
    r.den ∣ u := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · exact dvd_zero _
  have hr : r = Rat.divInt m u := by
    rw [Rat.divInt_eq_div, ← h]
    push_cast
    field_simp
  exact_mod_cast hr ▸ Rat.den_dvd m u

/-- If the denominator of `r` divides `u ∈ ℕ`, then `u r` is an integer. -/
theorem exists_intCast_eq_natCast_mul_of_den_dvd {r : ℚ} {u : ℕ} (h : r.den ∣ u) :
    ∃ m : ℤ, (m : ℚ) = u * r := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨c * r.num, ?_⟩
  push_cast
  rw [mul_comm (r.den : ℚ) c, mul_assoc, Rat.den_mul_eq_num]

variable [Fintype ι]

open Matrix in
/-- A rational matrix with a nonzero real kernel vector has a nonzero rational kernel vector
(through the Gram matrix `MᵀM`, whose determinant vanishes over `ℝ`, hence over `ℚ`). -/
theorem exists_rat_ne_zero_sum_mul_eq_zero {κ : Type*} [Finite κ] (M : Matrix κ ι ℚ)
    {y : ι → ℝ} (hy : y ≠ 0) (hMy : ∀ i, ∑ j, y j * (M i j : ℝ) = 0) :
    ∃ β : ι → ℚ, β ≠ 0 ∧ ∀ i, ∑ j, β j * M i j = 0 := by
  classical
  have := Fintype.ofFinite κ
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  have hR : (M.map f) *ᵥ y = 0 := by
    funext i
    simp only [mulVec, dotProduct, map_apply, Pi.zero_apply]
    rw [← hMy i]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hG : ((Mᵀ * M).map f) *ᵥ y = 0 := by
    rw [Matrix.map_mul, Matrix.transpose_map, ← Matrix.mulVec_mulVec, hR, Matrix.mulVec_zero]
  have hdet : (Mᵀ * M).det = 0 := by
    have h := Matrix.exists_mulVec_eq_zero_iff.1 ⟨y, hy, hG⟩
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
    exact (map_eq_zero_iff f f.injective).1 h
  obtain ⟨β, hβ, hGβ⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨β, hβ, fun i => ?_⟩
  have h0 : (M *ᵥ β) ⬝ᵥ (M *ᵥ β) = 0 := by
    have : β ⬝ᵥ ((Mᵀ * M) *ᵥ β) = 0 := by rw [hGβ, dotProduct_zero]
    rwa [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at this
  have := congrFun (dotProduct_self_eq_zero.1 h0) i
  simp only [mulVec, dotProduct, Pi.zero_apply] at this
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A rational matrix with a nonzero real kernel vector has a nonzero integral kernel vector. -/
theorem exists_int_ne_zero_sum_mul_eq_zero {κ : Type*} [Finite κ] (M : Matrix κ ι ℚ)
    {y : ι → ℝ} (hy : y ≠ 0) (hMy : ∀ i, ∑ j, y j * (M i j : ℝ) = 0) :
    ∃ β : ι → ℤ, β ≠ 0 ∧ ∀ i, ∑ j, (β j : ℚ) * M i j = 0 := by
  classical
  obtain ⟨β, hβ, hMβ⟩ := exists_rat_ne_zero_sum_mul_eq_zero M hy hMy
  set D : ℕ := ∏ j, (β j).den
  have hD : (D : ℚ) ≠ 0 := by
    simp only [D, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => by simp
  have hex : ∀ j, ∃ m : ℤ, (m : ℚ) = D * β j := fun j =>
    exists_intCast_eq_natCast_mul_of_den_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  choose m hm using hex
  refine ⟨m, fun h0 => hβ (funext fun j => ?_), fun i => ?_⟩
  · have := hm j
    rw [h0, Pi.zero_apply, Int.cast_zero, eq_comm, mul_eq_zero] at this
    exact this.resolve_left hD
  · simp only [hm, mul_assoc, ← Finset.mul_sum, hMβ i, mul_zero]

/-- `E_P` is closed under multiplication by natural numbers. -/
theorem nsmul_mem_ehrhartMonoid {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}
    {x : (ι → ℕ) × ℕ} (hx : x ∈ ehrhartMonoid δ a) (m : ℕ) : m • x ∈ ehrhartMonoid δ a := by
  intro i
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc,
    ← Finset.mul_sum, mul_left_comm (a i)]
  exact mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg m)

/-- For `s > 0`, the point `v / s` lies in `H(δ, a)` if and only if `v · δᵢ ≤ aᵢ s` for all `i`. -/
theorem div_mem_hPolyhedron_iff {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ} {v : ι → ℚ} {s : ℚ}
    (hs : 0 < s) :
    (fun j => (v j : ℝ) / s) ∈ hPolyhedron δ a ↔ ∀ i, ∑ j, v j * δ i j ≤ a i * s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  refine forall_congr' fun i => ?_
  have h : ∑ j, (v j : ℝ) / s * (δ i j : ℝ) = (∑ j, (v j : ℝ) * (δ i j : ℝ)) / s := by
    simp only [Finset.sum_div, div_mul_eq_mul_div]
  rw [h, div_le_iff₀ hs']
  exact_mod_cast Iff.rfl

/-- For `t > 0`, `(γ, t) ∈ E_P` if and only if `γ / t ∈ H(δ, a)`. -/
theorem mem_ehrhartMonoid_iff_div_mem {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}
    {x : (ι → ℕ) × ℕ} (ht : 0 < x.2) :
    x ∈ ehrhartMonoid δ a ↔ (fun j => (x.1 j : ℝ) / x.2) ∈ hPolyhedron δ a := by
  have := div_mem_hPolyhedron_iff (δ := δ) (a := a) (v := fun j => (x.1 j : ℚ))
    (s := (x.2 : ℚ)) (by exact_mod_cast ht)
  simp only [Rat.cast_natCast] at this
  exact this.symm

/-- If `H(δ, a)` is nonempty and bounded, then `E_P` has no nonzero element `(γ, 0)`. -/
theorem eq_zero_of_mem_ehrhartMonoid_of_snd_eq_zero {k : ℕ} {δ : Fin k → ι → ℚ}
    {a : Fin k → ℚ} (hne : (hPolyhedron δ a).Nonempty)
    (hb : Bornology.IsBounded (hPolyhedron δ a)) {x : (ι → ℕ) × ℕ}
    (hx : x ∈ ehrhartMonoid δ a) (ht : x.2 = 0) : x = 0 := by
  obtain ⟨γ, t⟩ := x
  obtain rfl : t = 0 := ht
  by_contra hne0
  obtain ⟨j, hj⟩ : ∃ j, γ j ≠ 0 := Function.ne_iff.1 fun h => hne0 (h ▸ rfl)
  obtain ⟨p, hp⟩ := hne
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  have hmem : ∀ s : ℝ, 0 ≤ s → p + s • (fun j => (γ j : ℝ)) ∈ hPolyhedron δ a := by
    intro s hs i
    have h1 := hp i
    have h2 : ∑ j, (γ j : ℝ) * (δ i j : ℝ) ≤ 0 := by
      have := hx i
      simp only [Nat.cast_zero, mul_zero] at this
      exact_mod_cast this
    have : ∑ j, (p + s • fun j => (γ j : ℝ)) j * (δ i j : ℝ) =
        ∑ j, p j * (δ i j : ℝ) + s * ∑ j, (γ j : ℝ) * (δ i j : ℝ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    rw [this]
    nlinarith
  set s : ℝ := C + |p j| + 1
  have hs : 0 ≤ s := by
    have := (norm_nonneg p).trans (hC p hp)
    positivity
  have h1 := (norm_le_pi_norm (p + s • (fun j => (γ j : ℝ))) j).trans (hC _ (hmem s hs))
  have hγj : (1 : ℝ) ≤ γ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] at h1
  nlinarith [le_abs_self (p j + s * (γ j : ℝ)), neg_abs_le (p j)]

omit [Fintype ι] in
/-- If `n γ = γ₁ + γ₂` and `n t = t₁ + t₂` with `n, t, t₁, t₂ > 0`, then `γ / t` lies in the open
segment between `γ₁ / t₁` and `γ₂ / t₂`. -/
theorem div_mem_openSegment_of_nsmul_eq_add {n t t₁ t₂ : ℕ} {γ γ₁ γ₂ : ι → ℕ} (hn : 0 < n)
    (ht : 0 < t) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hγ : ∀ j, n * γ j = γ₁ j + γ₂ j)
    (hnt : n * t = t₁ + t₂) :
    (fun j => (γ j : ℝ) / t) ∈
      openSegment ℝ (fun j => (γ₁ j : ℝ) / t₁) (fun j => (γ₂ j : ℝ) / t₂) := by
  have hnt₀ : (0 : ℝ) < n * t := by positivity
  have hnt' : (n : ℝ) * t = t₁ + t₂ := by exact_mod_cast hnt
  refine ⟨t₁ / (n * t), t₂ / (n * t), by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div, ← hnt', div_self hnt₀.ne']
  · funext j
    have hγ' : (n : ℝ) * γ j = γ₁ j + γ₂ j := by exact_mod_cast hγ j
    have h₁ : (t₁ : ℝ) ≠ 0 := by positivity
    have h₂ : (t₂ : ℝ) ≠ 0 := by positivity
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e₁ : (t₁ : ℝ) / (n * t) * (γ₁ j / t₁) = γ₁ j / (n * t) := by field_simp
    have e₂ : (t₂ : ℝ) / (n * t) * (γ₂ j / t₂) = γ₂ j / (n * t) := by field_simp
    rw [e₁, e₂, ← add_div, ← hγ', mul_div_mul_left _ _ hn']

omit [Fintype ι] in
/-- If `u / s = v / t` coordinatewise with `s, t > 0`, then `u = s (v / t)` over `ℚ`. -/
theorem intCast_eq_mul_div_of_div_eq {u v : ι → ℕ} {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (h : (fun j => (u j : ℝ) / s) = fun j => (v j : ℝ) / t) (j : ι) :
    ((u j : ℤ) : ℚ) = (s : ℚ) * ((v j : ℚ) / t) := by
  have := congrFun h j
  have hs' : (s : ℝ) ≠ 0 := by positivity
  have ht' : (t : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hs' ht'] at this
  have hq : ((u j : ℚ) * t : ℚ) = v j * s := by exact_mod_cast this
  have ht'' : (t : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  linear_combination hq

/-- If `t > 0`, `γ / t` is a vertex of `H(δ, a)` and `t = den (γ / t)`, then `(γ, t)` is a
completely fundamental element of `E_P` (Step 3 of the proof of Lemma 4.6.7). -/
theorem isCompletelyFundamental_of_mem_extremePoints {k : ℕ} {δ : Fin k → ι → ℚ}
    {a : Fin k → ℚ} (hne : (hPolyhedron δ a).Nonempty)
    (hb : Bornology.IsBounded (hPolyhedron δ a)) {x : (ι → ℕ) × ℕ} (ht : 0 < x.2)
    (hv : (fun j => (x.1 j : ℝ) / x.2) ∈ (hPolyhedron δ a).extremePoints ℝ)
    (hden : x.2 = vecDen (fun j => (x.1 j : ℚ) / x.2)) :
    IsCompletelyFundamental (ehrhartMonoid δ a) x := by
  have hxE : x ∈ ehrhartMonoid δ a := (mem_ehrhartMonoid_iff_div_mem ht).2 hv.1
  refine ⟨hxE, fun h0 => by simp [h0] at ht, fun n hn u hu u' hu' hsum => ?_⟩
  have h1 : ∀ j, n * x.1 j = u.1 j + u'.1 j := fun j => by
    simpa using congrArg (fun z => z.1 j) hsum
  have h2 : n * x.2 = u.2 + u'.2 := by simpa using congrArg Prod.snd hsum
  suffices h : ∃ i ≤ n, u = i • x by
    obtain ⟨i, hi, rfl⟩ := h
    refine ⟨i, hi, rfl, ?_⟩
    have : n • x = i • x + (n - i) • x := by rw [← add_nsmul, Nat.add_sub_cancel' hi]
    exact add_left_cancel (hsum.symm.trans this)
  rcases Nat.eq_zero_or_pos u.2 with hu0 | hu0
  · exact ⟨0, Nat.zero_le _, by
      rw [zero_nsmul, eq_zero_of_mem_ehrhartMonoid_of_snd_eq_zero hne hb hu hu0]⟩
  rcases Nat.eq_zero_or_pos u'.2 with hu0' | hu0'
  · refine ⟨n, le_rfl, ?_⟩
    rw [hsum, eq_zero_of_mem_ehrhartMonoid_of_snd_eq_zero hne hb hu' hu0', add_zero]
  have hα1 := (mem_ehrhartMonoid_iff_div_mem hu0).1 hu
  have hα2 := (mem_ehrhartMonoid_iff_div_mem hu0').1 hu'
  have heq := hv.2 hα1 hα2 (div_mem_openSegment_of_nsmul_eq_add hn ht hu0 hu0' h1 h2)
  have hj := intCast_eq_mul_div_of_div_eq hu0 ht heq
  obtain ⟨i, hi⟩ : x.2 ∣ u.2 := by
    rw [hden]
    exact Finset.lcm_dvd_iff.2 fun j _ => den_dvd_of_natCast_mul_eq_intCast (hj j).symm
  refine ⟨i, ?_, ?_⟩
  · have : x.2 * i ≤ x.2 * n := by
      rw [← hi, mul_comm, h2]
      exact Nat.le_add_right _ _
    exact Nat.le_of_mul_le_mul_left this ht
  · ext j
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      have h := hj j
      rw [hi, Int.cast_natCast] at h
      have hx2' : (x.2 : ℚ) ≠ 0 := by positivity
      have : (u.1 j : ℚ) = i * x.1 j := by
        rw [h]
        push_cast
        field_simp
      exact_mod_cast this
    · simp [hi, mul_comm]

/-- If `(γ, t)` is completely fundamental in `E_P`, then `t = den (γ / t)` (Step 2 of the proof
of Lemma 4.6.7). -/
theorem snd_eq_vecDen_of_isCompletelyFundamental {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}
    {x : (ι → ℕ) × ℕ} (hx : IsCompletelyFundamental (ehrhartMonoid δ a) x) (ht : 0 < x.2) :
    x.2 = vecDen (fun j => (x.1 j : ℚ) / x.2) := by
  set q := vecDen (fun j => (x.1 j : ℚ) / x.2)
  have hx2 : (x.2 : ℚ) ≠ 0 := by positivity
  have hqdvd : q ∣ x.2 := Finset.lcm_dvd_iff.2 fun j _ =>
    den_dvd_of_natCast_mul_eq_intCast (m := x.1 j) (by push_cast; field_simp)
  obtain ⟨c, hc⟩ := hqdvd
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hc; omega
  have hex : ∀ j, ∃ m : ℤ, (m : ℚ) = q * ((x.1 j : ℚ) / x.2) := fun j =>
    exists_intCast_eq_natCast_mul_of_den_dvd (Finset.dvd_lcm (Finset.mem_univ j))
  choose m hm using hex
  have hm0 : ∀ j, 0 ≤ m j := fun j => by
    have : (0 : ℚ) ≤ m j := by rw [hm j]; positivity
    exact_mod_cast this
  set y : (ι → ℕ) × ℕ := (fun j => (m j).toNat, q)
  have hxy : x = c • y := by
    ext j
    · simp only [y, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      have h1 : ((x.1 j : ℤ) : ℚ) = c * (((m j).toNat : ℤ) : ℚ) := by
        have hc' : (x.2 : ℚ) = q * c := by exact_mod_cast hc
        have hq' : (q : ℚ) ≠ 0 := by positivity
        have hc'' : (c : ℚ) ≠ 0 := by
          rintro h
          rw [h, mul_zero] at hc'
          exact hx2 hc'
        rw [Int.toNat_of_nonneg (hm0 j), hm j, hc']
        push_cast
        field_simp
      exact_mod_cast h1
    · simp [y, hc, mul_comm]
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at hc; omega
  have hyE : y ∈ ehrhartMonoid δ a := by
    have hxE := (mem_ehrhartMonoid_iff_div_mem ht).1 hx.1
    refine (mem_ehrhartMonoid_iff_div_mem hq).2 ?_
    have hc' : (c : ℝ) ≠ 0 := by positivity
    convert hxE using 2 with j
    rw [hxy]
    simp only [y, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    rw [mul_div_mul_left _ _ hc']
  have hsplit : 1 • x = y + (c - 1) • y := by
    rw [one_nsmul, hxy]
    conv_lhs => rw [← Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.2 hc0.ne')]
    rw [add_nsmul, one_nsmul]
  obtain ⟨i, hi, hyi, -⟩ :=
    hx.2.2 1 one_pos y hyE _ (nsmul_mem_ehrhartMonoid hyE (c - 1)) hsplit
  interval_cases i
  · have := congrArg Prod.snd hyi
    simp [y] at this
    omega
  · rw [one_nsmul] at hyi
    have := congrArg Prod.snd hyi
    simpa [y] using this.symm

/-- If a point of an open segment between two points of `H(δ, a)` meets the `i`-th inequality with
equality, then the difference of the endpoints is orthogonal to `δ i`. -/
theorem sum_sub_mul_eq_zero_of_mem_openSegment {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}
    {x₁ x₂ α : ι → ℝ} (hx₁ : x₁ ∈ hPolyhedron δ a) (hx₂ : x₂ ∈ hPolyhedron δ a)
    (hα : α ∈ openSegment ℝ x₁ x₂) {i : Fin k} (hi : ∑ j, α j * (δ i j : ℝ) = a i) :
    ∑ j, (x₁ - x₂) j * (δ i j : ℝ) = 0 := by
  obtain ⟨s, r, hs, hr, hsr, rfl⟩ := hα
  have h1 := hx₁ i
  have h2 := hx₂ i
  have h3 : ∑ j, (s • x₁ + r • x₂) j * (δ i j : ℝ) =
      s * ∑ j, x₁ j * (δ i j : ℝ) + r * ∑ j, x₂ j * (δ i j : ℝ) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  rw [hi] at h3
  have hsub : ∑ j, (x₁ - x₂) j * (δ i j : ℝ) =
      ∑ j, x₁ j * (δ i j : ℝ) - ∑ j, x₂ j * (δ i j : ℝ) := by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub]
  have key : s * (a i - ∑ j, x₁ j * (δ i j : ℝ)) + r * (a i - ∑ j, x₂ j * (δ i j : ℝ)) = 0 := by
    linear_combination (a i : ℝ) * hsr + h3
  have k1 := mul_nonneg hs.le (sub_nonneg.2 h1)
  have k2 := mul_nonneg hr.le (sub_nonneg.2 h2)
  have e1 : ∑ j, x₁ j * (δ i j : ℝ) = a i := by
    by_contra h
    have := mul_pos hs (sub_pos.2 (lt_of_le_of_ne h1 h))
    linarith
  have e2 : ∑ j, x₂ j * (δ i j : ℝ) = a i := by
    by_contra h
    have := mul_pos hr (sub_pos.2 (lt_of_le_of_ne h2 h))
    linarith
  rw [e1, e2, sub_self]

/-- Given nonnegative slacks `sl`, positive wherever `b` is nonzero, and `t ≥ 0`, some `N > 0`
satisfies `t |bᵢ| ≤ N slᵢ` for every `i`. -/
theorem exists_nat_mul_abs_le_mul {k : ℕ} {b sl : Fin k → ℚ} {t : ℚ} (ht : 0 ≤ t)
    (hsl : ∀ i, 0 ≤ sl i) (hb : ∀ i, sl i = 0 → b i = 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, t * |b i| ≤ N * sl i := by
  refine ⟨⌈∑ i, t * |b i| / sl i⌉₊ + 1, Nat.succ_pos _, fun i => ?_⟩
  rcases (hsl i).eq_or_lt with h | hpos
  · rw [hb i h.symm, abs_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hsl i)
  rw [← div_le_iff₀ hpos]
  calc t * |b i| / sl i ≤ ∑ i, t * |b i| / sl i :=
        Finset.single_le_sum (f := fun i => t * |b i| / sl i)
          (fun i _ => div_nonneg (mul_nonneg ht (abs_nonneg _)) (hsl i)) (Finset.mem_univ i)
    _ ≤ ⌈∑ i, t * |b i| / sl i⌉₊ := Nat.le_ceil _
    _ ≤ _ := by
      push_cast
      linarith

/-- If `γ / t`, `t > 0`, lies in the open segment between two distinct points of `H(δ, a)`, then
some nonzero integral `β` is orthogonal to every `δ i` whose inequality is tight at `γ / t`. -/
theorem exists_int_ne_zero_of_mem_openSegment {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}
    {x : (ι → ℕ) × ℕ} (ht : 0 < x.2) {x₁ x₂ : ι → ℝ} (hx₁ : x₁ ∈ hPolyhedron δ a)
    (hx₂ : x₂ ∈ hPolyhedron δ a) (hseg : (fun j => (x.1 j : ℝ) / x.2) ∈ openSegment ℝ x₁ x₂)
    (h12 : x₁ ≠ x₂) :
    ∃ β : ι → ℤ, β ≠ 0 ∧
      ∀ i, ∑ j, (x.1 j : ℚ) * δ i j = a i * x.2 → ∑ j, (β j : ℚ) * δ i j = 0 := by
  classical
  set α : ι → ℝ := fun j => (x.1 j : ℝ) / x.2
  have hx2 : (0 : ℝ) < x.2 := by exact_mod_cast ht
  set G : Fin k → ℚ := fun i => ∑ j, (x.1 j : ℚ) * δ i j
  have htight : ∀ i, G i = a i * x.2 → ∑ j, (x₁ - x₂) j * (δ i j : ℝ) = 0 := by
    intro i hi
    refine sum_sub_mul_eq_zero_of_mem_openSegment hx₁ hx₂ hseg ?_
    have : ∑ j, α j * (δ i j : ℝ) = (G i : ℝ) / x.2 := by
      simp only [α, G, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => div_mul_eq_mul_div _ _ _
    rw [this, hi]
    push_cast
    field_simp
  set M : Matrix (Fin k) ι ℚ := fun i j => if G i = a i * x.2 then δ i j else 0
  obtain ⟨β, hβ0, hMβ⟩ := exists_int_ne_zero_sum_mul_eq_zero M (sub_ne_zero.2 h12) fun i => by
    by_cases hi : G i = a i * x.2
    · simpa only [M, hi, if_true] using htight i hi
    · simp [M, hi]
  refine ⟨β, hβ0, fun i hi => ?_⟩
  have hi' : G i = a i * x.2 := hi
  simpa only [M, hi', if_true] using hMβ i

/-- If `H(δ, a)` lies in the nonnegative orthant and `v / s ∈ H(δ, a)` for an integral `v` and
`s > 0`, then `v ≥ 0`. -/
theorem nonneg_of_sum_mul_le {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}
    (hnonneg : ∀ α ∈ hPolyhedron δ a, ∀ j, 0 ≤ α j) {v : ι → ℤ} {s : ℕ} (hs : 0 < s)
    (hv : ∀ i, ∑ j, (v j : ℚ) * δ i j ≤ a i * s) (j : ι) : 0 ≤ v j := by
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have hP := (div_mem_hPolyhedron_iff (δ := δ) (a := a) (v := fun j => (v j : ℚ)) hs').2 hv
  have h := hnonneg _ hP j
  have hs'' : (0 : ℝ) < ((s : ℚ) : ℝ) := by exact_mod_cast hs
  have h' := mul_nonneg h hs''.le
  rw [div_mul_cancel₀ _ hs''.ne'] at h'
  exact_mod_cast h'

/-- If `t |β · δᵢ| ≤ N (aᵢ t - γ · δᵢ)` for all `i`, then `(Nγ ± tβ, Nt)` satisfies the
inequalities defining `E_P`. -/
theorem sum_mul_add_zsmul_mul_le {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}
    {x : (ι → ℕ) × ℕ} {β : ι → ℤ} {N : ℕ}
    (hbound : ∀ i, (x.2 : ℚ) * |∑ j, (β j : ℚ) * δ i j| ≤
      N * (a i * x.2 - ∑ j, (x.1 j : ℚ) * δ i j))
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (i : Fin k) :
    ∑ j, ((N * x.1 j + σ * (x.2 * β j) : ℤ) : ℚ) * δ i j ≤ a i * ((N * x.2 : ℕ) : ℚ) := by
  have hsum : ∑ j, ((N * x.1 j + σ * (x.2 * β j) : ℤ) : ℚ) * δ i j =
      N * ∑ j, (x.1 j : ℚ) * δ i j + σ * (x.2 * ∑ j, (β j : ℚ) * δ i j) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have hσb : (σ : ℚ) * (x.2 * ∑ j, (β j : ℚ) * δ i j) ≤ x.2 * |∑ j, (β j : ℚ) * δ i j| := by
    rcases hσ with rfl | rfl
    · simp only [Int.cast_one, one_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg _)
  have := hbound i
  push_cast
  nlinarith

/-- If `(γ, t)`, `t > 0`, is completely fundamental in `E_P ⊆ ℕ^ι × ℕ`, `P ≥ 0`, and both
`(Nγ ± tβ, Nt)` satisfy the inequalities defining `E_P`, then `β = 0`. -/
theorem eq_zero_of_isCompletelyFundamental_of_sum_mul_le {k : ℕ} {δ : Fin k → ι → ℚ}
    {a : Fin k → ℚ} (hnonneg : ∀ α ∈ hPolyhedron δ a, ∀ j, 0 ≤ α j) {x : (ι → ℕ) × ℕ}
    (hx : IsCompletelyFundamental (ehrhartMonoid δ a) x) (ht : 0 < x.2) {β : ι → ℤ} {N : ℕ}
    (hN : 0 < N) (hwE : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ∀ i, ∑ j, ((N * x.1 j + σ * (x.2 * β j) : ℤ) : ℚ) * δ i j ≤ a i * ((N * x.2 : ℕ) : ℚ)) :
    β = 0 := by
  set w : ℤ → ι → ℤ := fun σ j => N * x.1 j + σ * (x.2 * β j)
  have hw0 : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ j, 0 ≤ w σ j := fun σ hσ =>
    nonneg_of_sum_mul_le hnonneg (by positivity) (hwE σ hσ)
  set u : ℤ → (ι → ℕ) × ℕ := fun σ => (fun j => (w σ j).toNat, N * x.2)
  have huE : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → u σ ∈ ehrhartMonoid δ a := by
    intro σ hσ i
    have := hwE σ hσ i
    simp only [u]
    convert this using 3 with j
    exact_mod_cast Int.toNat_of_nonneg (hw0 σ hσ j)
  have hsplit : (2 * N) • x = u 1 + u (-1) := by
    ext j
    · simp only [u, w, Prod.smul_fst, Prod.fst_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have h1 := Int.toNat_of_nonneg (hw0 1 (Or.inl rfl) j)
      have h2 := Int.toNat_of_nonneg (hw0 (-1) (Or.inr rfl) j)
      simp only [w] at h1 h2
      zify
      rw [h1, h2]
      ring
    · simp only [u, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      ring
  obtain ⟨i, -, hi, -⟩ := hx.2.2 (2 * N) (by omega) (u 1) (huE 1 (Or.inl rfl)) (u (-1))
    (huE (-1) (Or.inr rfl)) hsplit
  obtain rfl : i = N := by
    have := congrArg Prod.snd hi
    simp only [u, Prod.smul_snd, smul_eq_mul] at this
    exact (Nat.eq_of_mul_eq_mul_right ht this).symm
  funext j
  have := congrFun (congrArg Prod.fst hi) j
  simp only [u, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at this
  have h1 := Int.toNat_of_nonneg (hw0 1 (Or.inl rfl) j)
  rw [this] at h1
  simp only [w, one_mul] at h1
  push_cast at h1
  have : (x.2 : ℤ) * β j = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast ht.ne')

/-- If `(γ, t)`, `t > 0`, is completely fundamental in `E_P` and `P ≥ 0`, then `γ / t` is a vertex
of `P` (Steps 1 and 2 of the proof of Lemma 4.6.7): otherwise a rational direction `β ≠ 0` along
which `γ / t` can be moved both ways inside `P` splits a multiple of `(γ, t)` nontrivially. -/
theorem mem_extremePoints_of_isCompletelyFundamental {k : ℕ} {δ : Fin k → ι → ℚ}
    {a : Fin k → ℚ} (hnonneg : ∀ α ∈ hPolyhedron δ a, ∀ j, 0 ≤ α j) {x : (ι → ℕ) × ℕ}
    (hx : IsCompletelyFundamental (ehrhartMonoid δ a) x) (ht : 0 < x.2) :
    (fun j => (x.1 j : ℝ) / x.2) ∈ (hPolyhedron δ a).extremePoints ℝ := by
  refine ⟨(mem_ehrhartMonoid_iff_div_mem ht).1 hx.1, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  by_contra hne
  have h12 : x₁ ≠ x₂ := by
    rintro rfl
    rw [openSegment_same] at hseg
    exact hne hseg.symm
  obtain ⟨β, hβ0, hβ⟩ := exists_int_ne_zero_of_mem_openSegment ht hx₁ hx₂ hseg h12
  obtain ⟨N, hN, hbound⟩ := exists_nat_mul_abs_le_mul
    (b := fun i => ∑ j, (β j : ℚ) * δ i j) (sl := fun i => a i * x.2 - ∑ j, (x.1 j : ℚ) * δ i j)
    (t := x.2) (Nat.cast_nonneg _) (fun i => sub_nonneg.2 (hx.1 i))
    fun i hi => hβ i (sub_eq_zero.1 hi).symm
  exact hβ0 (eq_zero_of_isCompletelyFundamental_of_sum_mul_le hnonneg hx ht hN
    fun σ hσ => sum_mul_add_zsmul_mul_le hbound hσ)

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial Pointwise

variable {ι : Type*}

/-- If `P = conv S` for any set `S ⊆ ℝ^ι`, then every vertex of `P` lies in `S`; in particular the
vertex set of a convex polytope is finite. -/
@[enumerative_combinatorics "lem_4_6_p566_vertices"]
theorem extremePoints_subset_of_eq_convexHull {s P : Set (ι → ℝ)} (hP : P = convexHull ℝ s) :
    P.extremePoints ℝ ⊆ s := hP ▸ extremePoints_convexHull_subset

/-- A convex polytope `P = conv S`, `S` finite, is the convex hull of its vertices. -/
@[enumerative_combinatorics "lem_4_6_p566_conv_vertices"]
theorem convexHull_extremePoints_of_eq_convexHull {s P : Set (ι → ℝ)} (hs : s.Finite)
    (hP : P = convexHull ℝ s) :
    convexHull ℝ (P.extremePoints ℝ) = P := by
  have hfin := hs.subset (extremePoints_subset_of_eq_convexHull hP)
  rw [← (hfin.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact closure_convexHull_extremePoints (hP ▸ hs.isCompact_convexHull ℝ)
    (hP ▸ convex_convexHull ℝ s)

/-- Fourier–Motzkin elimination: the projection `ℝ^{ν ⊕ μ} → ℝ^ν` of a polyhedron cut out by
finitely many rational linear inequalities is again cut out by finitely many rational linear
inequalities. -/
@[enumerative_combinatorics "lem_4_6_p566_fourier_motzkin"]
theorem exists_hPolyhedron_eq_image_restrict {ν μ : Type*} [Fintype ν] [Fintype μ] {k : ℕ}
    (c : Fin k → ν ⊕ μ → ℚ) (b : Fin k → ℚ) :
    ∃ (k' : ℕ) (c' : Fin k' → ν → ℚ) (b' : Fin k' → ℚ),
      (fun x j => x (Sum.inl j)) '' hPolyhedron c b = hPolyhedron c' b' :=
  (isRatHSet_hPolyhedron c b).image_inl

/-- A bounded polyhedron cut out by finitely many rational linear inequalities is the convex hull
of finitely many points with rational coordinates. -/
@[enumerative_combinatorics "lem_4_6_p566_bounded_h_conv"]
theorem exists_finset_hPolyhedron_eq_convexHull [Fintype ι] {k : ℕ} (δ : Fin k → ι → ℚ)
    (a : Fin k → ℚ) (hb : Bornology.IsBounded (hPolyhedron δ a)) :
    ∃ s : Finset (ι → ℚ), hPolyhedron δ a = convexHull ℝ (ratVec '' (s : Set (ι → ℚ))) :=
  exists_finset_eq_convexHull_of_isBounded δ a hb

/-- A set `P ⊆ ℝ^ι` is a rational convex polytope if and only if it is the bounded set of real
solutions of finitely many linear inequalities `α · δᵢ ≤ aᵢ` with `δᵢ ∈ ℚ^ι` and `aᵢ ∈ ℚ`. -/
@[enumerative_combinatorics "lem_4_6_p566_h_description"]
theorem isRationalPolytope_iff_exists_hPolyhedron [Fintype ι] (P : Set (ι → ℝ)) :
    IsRationalPolytope P ↔ ∃ (k : ℕ) (δ : Fin k → ι → ℚ) (a : Fin k → ℚ),
      P = hPolyhedron δ a ∧ Bornology.IsBounded P := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨k, δ, a, h⟩ := isRatHSet_convexHull s
    exact ⟨k, δ, a, h, ((s.finite_toSet.image _).isCompact_convexHull ℝ).isBounded⟩
  · rintro ⟨k, δ, a, rfl, hb⟩
    exact exists_finset_hPolyhedron_eq_convexHull δ a hb

/-- Translating `P` by an integral vector `γ ∈ ℤ^ι` does not change `i(P, n)`. -/
@[enumerative_combinatorics "lem_4_6_p566_translate"]
theorem ehrhartCount_intVec_vadd (γ : ι → ℤ) (P : Set (ι → ℝ)) (n : ℕ) :
    ehrhartCount (intVec γ +ᵥ P) n = ehrhartCount P n := by
  rw [ehrhartCount, ehrhartCount, natCast_smul_intVec_vadd, ncard_latticePoints_intVec_vadd]

/-- Translating `P` by an integral vector `γ ∈ ℤ^ι` does not change `ī(P, n)`. -/
@[enumerative_combinatorics "lem_4_6_p566_translate_interior"]
theorem interiorEhrhartCount_intVec_vadd (γ : ι → ℤ) (P : Set (ι → ℝ)) (n : ℕ) :
    interiorEhrhartCount (intVec γ +ᵥ P) n = interiorEhrhartCount P n := by
  rw [interiorEhrhartCount, interiorEhrhartCount, intrinsicInterior_vadd,
    natCast_smul_intVec_vadd, ncard_latticePoints_intVec_vadd]

/-- If `P ⊆ ℝ^ι` is bounded, then the dilate `nP` contains only finitely many lattice points. -/
@[enumerative_combinatorics "lem_4_6_p566_count_finite"]
theorem finite_latticePoints_smul [Finite ι] {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P)
    (n : ℕ) :
    (latticePoints ((n : ℝ) • P)).Finite := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hP.smul₀ (n : ℝ))
  refine (Set.finite_Icc (-fun _ => ⌈C⌉) (fun _ => ⌈C⌉)).subset fun z hz => ?_
  have h : ∀ j, |z j| ≤ ⌈C⌉ := fun j => by
    have := (norm_le_pi_norm (intVec z) j).trans (hC _ hz)
    simp only [intVec, Real.norm_eq_abs] at this
    exact_mod_cast this.trans (Int.le_ceil C)
  exact ⟨fun j => (abs_le.1 (h j)).1, fun j => (abs_le.1 (h j)).2⟩

/-- For nonempty `P`, `i(P, 0) = 1`, since `0P = {0}`. -/
@[enumerative_combinatorics "lem_4_6_p567_count_zero"]
theorem ehrhartCount_zero {P : Set (ι → ℝ)} (hP : P.Nonempty) : ehrhartCount P 0 = 1 := by
  unfold ehrhartCount
  rw [Nat.cast_zero, Set.zero_smul_set hP]
  have : latticePoints (0 : Set (ι → ℝ)) = {0} := by
    ext z
    simp [latticePoints, intVec, funext_iff]
  rw [this, Set.ncard_singleton]

/-- For every finite index type there is a nonempty bounded polyhedron cut out by rational
inequalities all of whose points have nonnegative coordinates: the point `0`, cut out by
`-αⱼ ≤ 0` for every `j` and `∑ⱼ αⱼ ≤ 0`. -/
@[enumerative_combinatorics "lem_4_6_p566_hpoly_witness"]
theorem exists_hPolyhedron_nonempty_isBounded_nonneg [Fintype ι] :
    ∃ (k : ℕ) (δ : Fin k → ι → ℚ) (a : Fin k → ℚ), (hPolyhedron δ a).Nonempty ∧
      Bornology.IsBounded (hPolyhedron δ a) ∧ ∀ α ∈ hPolyhedron δ a, ∀ j, 0 ≤ α j := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι + 1, Fin.cons (fun _ => 1) (fun i j => if e j = i then -1 else 0), 0, ?_⟩
  have key : ∀ α ∈ hPolyhedron (Fin.cons (fun _ => 1) (fun i j => if e j = i then -1 else 0) :
      Fin (Fintype.card ι + 1) → ι → ℚ) 0, α = 0 := by
    intro α hα
    have hnn : ∀ j, 0 ≤ α j := by
      intro j
      have := hα (Fin.succ (e j))
      simp only [Fin.cons_succ, Pi.zero_apply, Rat.cast_zero] at this
      rw [Finset.sum_eq_single j] at this
      · simpa using this
      · intro b _ hb
        simp [e.injective.ne hb]
      · simp
    have hs := hα 0
    simp only [Fin.cons_zero, Rat.cast_one, mul_one, Pi.zero_apply, Rat.cast_zero] at hs
    funext j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).1
      (le_antisymm hs (Finset.sum_nonneg fun j _ => hnn j)) j (Finset.mem_univ j)
  refine ⟨⟨0, fun i => ?_⟩, ?_, fun α hα j => ?_⟩
  · simp
  · exact (Bornology.isBounded_singleton (x := (0 : ι → ℝ))).subset fun α hα => key α hα
  · simp [key α hα]

/-- **Lemma 4.6.6.** Let `P` be a nonempty bounded polyhedron cut out by `α · δᵢ ≤ aᵢ`. A nonzero
vector `(γ, t) ∈ ℕ^ι × ℕ` belongs to `E_P` if and only if `t > 0` and `γ / t ∈ P`. -/
@[enumerative_combinatorics "lem_4_6_6"]
theorem mem_ehrhartMonoid_iff [Fintype ι] {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}
    {P : Set (ι → ℝ)} (hPδ : P = hPolyhedron δ a) (hne : P.Nonempty) (hb : Bornology.IsBounded P)
    {x : (ι → ℕ) × ℕ} (hx : x ≠ 0) :
    x ∈ ehrhartMonoid δ a ↔ 0 < x.2 ∧ (fun j => (x.1 j : ℝ) / x.2) ∈ P := by
  subst hPδ
  refine ⟨fun hmem => ?_, fun ⟨ht, h⟩ => (mem_ehrhartMonoid_iff_div_mem ht).2 h⟩
  have ht : 0 < x.2 := Nat.pos_of_ne_zero fun h0 =>
    hx (eq_zero_of_mem_ehrhartMonoid_of_snd_eq_zero hne hb hmem h0)
  exact ⟨ht, (mem_ehrhartMonoid_iff_div_mem ht).1 hmem⟩

/-- **Lemma 4.6.7.** Let `P ≥ 0` be a nonempty bounded polyhedron cut out by `α · δᵢ ≤ aᵢ`, with
vertex set `V`. Then `CF(E_P) = {((den α) α, den α) : α ∈ V}`: an element `(γ, t)` of
`ℕ^ι × ℕ` is completely fundamental in `E_P` if and only if `t > 0`, `γ / t` is a vertex of `P`,
and `t = den (γ / t)`. -/
@[enumerative_combinatorics "lem_4_6_7"]
theorem isCompletelyFundamental_ehrhartMonoid_iff [Fintype ι] {k : ℕ} {δ : Fin k → ι → ℚ}
    {a : Fin k → ℚ} {P : Set (ι → ℝ)} (hPδ : P = hPolyhedron δ a) (hne : P.Nonempty)
    (hb : Bornology.IsBounded P) (hnonneg : ∀ α ∈ P, ∀ j, 0 ≤ α j) (x : (ι → ℕ) × ℕ) :
    IsCompletelyFundamental (ehrhartMonoid δ a) x ↔
      0 < x.2 ∧ (fun j => (x.1 j : ℝ) / x.2) ∈ P.extremePoints ℝ ∧
        x.2 = vecDen (fun j => (x.1 j : ℚ) / x.2) := by
  subst hPδ
  refine ⟨fun hx => ?_, fun ⟨ht, hv, hden⟩ =>
    isCompletelyFundamental_of_mem_extremePoints hne hb ht hv hden⟩
  have ht : 0 < x.2 := ((mem_ehrhartMonoid_iff rfl hne hb hx.2.1).1 hx.1).1
  exact ⟨ht, mem_extremePoints_of_isCompletelyFundamental hnonneg hx ht,
    snd_eq_vecDen_of_isCompletelyFundamental hx ht⟩

end EnumerativeCombinatorics
