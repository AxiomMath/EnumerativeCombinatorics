/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.Basic

/-!
# Rotating a fractional series

The tools for the rotation `x^{1/N} ↦ ξ x^{1/N}`, `ξ^N = 1`, of `K((x^{1/N}))` (Stanley,
*Enumerative Combinatorics* Vol. 2, p. 163, the sketch of the proof of Proposition 6.1.6): the
rescaling `f(x) ↦ f(cx)` as a ring automorphism of `K((x))`, the substitution `x ↦ x^N`, and the
distinctness of the rotations of a series with least denominator `N`. From them,
`EnumerativeCombinatorics.exists_ringEquiv_eq_laurentRescale` (the rotation fixes `K((x))`) and
`EnumerativeCombinatorics.map_range_laurentRescale_le_conjugates` (the rotations of a root are
`N` distinct roots) are proved.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

open scoped RatFunc

variable {K : Type*} [Field K]

/-! ### The rescaling `f(x) ↦ f(cx)` -/

/-- The `n`-th coefficient of `f(cx)` is `cⁿ fₙ`. -/
theorem coeff_laurentRescale (c : K) (f : LaurentSeries K) (n : ℤ) :
    (laurentRescale c f).coeff n = c ^ n * f.coeff n :=
  rfl

/-- For `c ≠ 0`, `f(cx)` has the same support as `f`. -/
theorem support_laurentRescale {c : K} (hc : c ≠ 0) (f : LaurentSeries K) :
    (laurentRescale c f).support = f.support := by
  ext n
  simp [HahnSeries.mem_support, coeff_laurentRescale, zpow_ne_zero n hc]

/-- For `c ≠ 0`, `f ↦ f(cx)` is multiplicative. -/
theorem laurentRescale_mul {c : K} (hc : c ≠ 0) (f g : LaurentSeries K) :
    laurentRescale c (f * g) = laurentRescale c f * laurentRescale c g := by
  ext n
  rw [coeff_laurentRescale, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
  have hA : Finset.antidiagonal (laurentRescale c f).isPWO_support
      (laurentRescale c g).isPWO_support n =
      Finset.antidiagonal f.isPWO_support g.isPWO_support n := by
    ext ij
    simp only [Finset.mem_antidiagonal, support_laurentRescale hc]
  rw [hA]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  simp only [coeff_laurentRescale]
  rw [← hij.2.2, zpow_add₀ hc]
  ring

/-- `f ↦ f(cx)` is additive. -/
theorem laurentRescale_add (c : K) (f g : LaurentSeries K) :
    laurentRescale c (f + g) = laurentRescale c f + laurentRescale c g := by
  ext n
  simp [coeff_laurentRescale, mul_add]

/-- For `c ≠ 0`, `f ↦ f(c⁻¹x)` inverts `f ↦ f(cx)`. -/
theorem laurentRescale_inv_laurentRescale {c : K} (hc : c ≠ 0) (f : LaurentSeries K) :
    laurentRescale c⁻¹ (laurentRescale c f) = f := by
  ext n
  rw [coeff_laurentRescale, coeff_laurentRescale, inv_zpow,
    inv_mul_cancel_left₀ (zpow_ne_zero n hc)]

/-- The rescaling `f(x) ↦ f(cx)`, `c ≠ 0`, as a ring automorphism of `K((x))`. -/
noncomputable def laurentRescaleRingEquiv {c : K} (hc : c ≠ 0) :
    LaurentSeries K ≃+* LaurentSeries K where
  toFun := laurentRescale c
  invFun := laurentRescale c⁻¹
  left_inv := laurentRescale_inv_laurentRescale hc
  right_inv f := by
    simpa using laurentRescale_inv_laurentRescale (inv_ne_zero hc) f
  map_mul' := laurentRescale_mul hc
  map_add' := laurentRescale_add c

/-- The ring automorphism `laurentRescaleRingEquiv hc` sends `f` to `laurentRescale c f`. -/
@[simp]
theorem laurentRescaleRingEquiv_apply {c : K} (hc : c ≠ 0) (f : LaurentSeries K) :
    laurentRescaleRingEquiv hc f = laurentRescale c f :=
  rfl

/-- If `cⁿ = 1` for every `n` in the support of `f`, then `f(cx) = f`. -/
theorem laurentRescale_eq_self {c : K} {f : LaurentSeries K}
    (h : ∀ n, f.coeff n ≠ 0 → c ^ n = 1) : laurentRescale c f = f := by
  ext n
  rw [coeff_laurentRescale]
  by_cases hn : f.coeff n = 0
  · rw [hn, mul_zero]
  · rw [h n hn, one_mul]

/-! ### Coefficients of `laurentToRoot` -/

/-- The coefficient of `x^{n/N}` in `f(x^{1/N})` is `fₙ`. -/
theorem coeff_laurentToRoot_intDivNat (N : ℕ+) (f : LaurentSeries K) (n : ℤ) :
    (laurentToRoot K N f).coeff (intDivNat N n) = f.coeff n := by
  simp only [laurentToRoot, HahnSeries.embDomainRingHom_apply]
  exact HahnSeries.embDomain_coeff

/-- `f(x^{1/N})` has no exponent outside `(1/N)ℤ`. -/
theorem coeff_laurentToRoot_of_notMem {N : ℕ+} (f : LaurentSeries K) {q : ℚ}
    (hq : q ∉ Set.range (intDivNat N)) : (laurentToRoot K N f).coeff q = 0 := by
  simp only [laurentToRoot, HahnSeries.embDomainRingHom_apply]
  exact HahnSeries.embDomain_of_notMem_range hq

/-- `intDivNat N n = n / N`. -/
theorem intDivNat_apply (N : ℕ+) (n : ℤ) : intDivNat N n = (n : ℚ) * (N : ℚ)⁻¹ :=
  rfl

/-- `n / (d M) = m / M` when `n = d m`. -/
theorem intDivNat_mul {N M : ℕ+} {d : ℕ} (hNM : (N : ℕ) = d * M) (m : ℤ) :
    intDivNat N (d * m) = intDivNat M m := by
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr <| by
    rintro rfl
    simp at hNM
  have hN : (N : ℚ) = d * M := by exact_mod_cast hNM
  rw [intDivNat_apply, intDivNat_apply, hN]
  push_cast
  field_simp

/-- If `f ∈ K((x))` is supported on `dℤ` and `h(x^d) = f`, then `f(x^{1/(dM)}) = h(x^{1/M})`. -/
theorem laurentToRoot_eq_of_coeff {N M : ℕ+} {d : ℕ} (hNM : (N : ℕ) = d * M)
    {f h : LaurentSeries K} (h1 : ∀ m : ℤ, f.coeff (d * m) = h.coeff m)
    (h2 : ∀ n, f.coeff n ≠ 0 → (d : ℤ) ∣ n) : laurentToRoot K N f = laurentToRoot K M h := by
  ext q
  by_cases hq : q ∈ Set.range (intDivNat M)
  · obtain ⟨m, rfl⟩ := hq
    rw [← intDivNat_mul hNM, coeff_laurentToRoot_intDivNat, intDivNat_mul hNM,
      coeff_laurentToRoot_intDivNat, h1]
  · rw [coeff_laurentToRoot_of_notMem h hq]
    by_cases hq' : q ∈ Set.range (intDivNat N)
    · obtain ⟨n, rfl⟩ := hq'
      rw [coeff_laurentToRoot_intDivNat]
      by_contra hn
      obtain ⟨m, rfl⟩ := h2 n hn
      exact hq ⟨m, (intDivNat_mul hNM m).symm⟩
    · exact coeff_laurentToRoot_of_notMem f hq'

/-- If `f(x^{1/N})` lies in `K((x))`, then `f` is supported on `Nℤ`. -/
theorem dvd_of_laurentToRoot_eq {N : ℕ+} {f g : LaurentSeries K}
    (h : laurentToRoot K N f = laurentToRoot K 1 g) {n : ℤ} (hn : f.coeff n ≠ 0) :
    (N : ℤ) ∣ n := by
  by_contra hdvd
  apply hn
  rw [← coeff_laurentToRoot_intDivNat N f n, h]
  refine coeff_laurentToRoot_of_notMem g ?_
  rintro ⟨m, hm⟩
  apply hdvd
  refine ⟨m, ?_⟩
  rw [← intDivNat_mul (N := N) (M := 1) (d := N) (by simp) m] at hm
  exact_mod_cast (intDivNat_injective N hm).symm

/-! ### The substitution `x ↦ x^N` -/

variable (K) in
/-- The substitution `x ↦ x^N` on `K((x))`. -/
noncomputable def laurentExpand (N : ℕ+) : LaurentSeries K →+* LaurentSeries K :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (N : ℤ))
    (fun a b h => by simpa using h) (fun a b => by simp)

/-- The coefficient of `x^{Nm}` in `p(x^N)` is `pₘ`. -/
theorem coeff_laurentExpand_mul (N : ℕ+) (p : LaurentSeries K) (m : ℤ) :
    (laurentExpand K N p).coeff (N * m) = p.coeff m := by
  simp only [laurentExpand]
  exact HahnSeries.embDomain_coeff (a := m)

/-- `p(x^N)` is supported on `Nℤ`. -/
theorem dvd_of_coeff_laurentExpand_ne_zero (N : ℕ+) (p : LaurentSeries K) {n : ℤ}
    (hn : (laurentExpand K N p).coeff n ≠ 0) : (N : ℤ) ∣ n := by
  by_contra hdvd
  apply hn
  simp only [laurentExpand]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨m, rfl⟩
  exact hdvd ⟨m, rfl⟩

/-- `p(x^N)` read in `K((x^{1/N}))` is `p ∈ K((x))`. -/
theorem laurentToPuiseux_laurentExpand (N : ℕ+) (p : LaurentSeries K) :
    laurentToPuiseux K N (laurentExpand K N p) = algebraMap (LaurentSeries K) (PuiseuxSeries K) p :=
  Subtype.ext <| laurentToRoot_eq_of_coeff (d := N) (M := 1) (by simp)
    (coeff_laurentExpand_mul N p) fun _ hn => dvd_of_coeff_laurentExpand_ne_zero N p hn

/-- A series of `K((x^{1/N}))`, `N = dM`, supported on exponents `n/N` with `d ∣ n`, lies in
`K((x^{1/M}))`. -/
theorem laurentToPuiseux_mem_range_of_dvd {N M : ℕ+} {d : ℕ} (hNM : (N : ℕ) = d * M)
    {f : LaurentSeries K} (hf : ∀ n, f.coeff n ≠ 0 → (d : ℤ) ∣ n) :
    laurentToPuiseux K N f ∈ Set.range (laurentToPuiseux K M) := by
  have hd : (0 : ℤ) < d := by
    have : d ≠ 0 := by
      rintro rfl
      simp at hNM
    omega
  let h : LaurentSeries K :=
    { coeff := fun m => f.coeff (d * m)
      isPWO_support' := (f.isPWO_support.image_of_monotone (f := fun n : ℤ => n / (d : ℤ))
        fun _ _ hab => Int.ediv_le_ediv hd hab).mono fun m hm =>
          ⟨d * m, hm, by rw [mul_comm]; exact Int.mul_ediv_cancel m hd.ne'⟩ }
  exact ⟨h, Subtype.ext (laurentToRoot_eq_of_coeff hNM (fun _ => rfl) hf).symm⟩

/-! ### Rotated roots -/

/-- If `f(x^{1/N})` lies in no `K((x^{1/M}))` with `M < N` and `ξ` is a primitive `N`-th root
of unity, then the rescalings `f(ξ^j x)` and `f(ξ^k x)`, `j, k < N`, agree only when `j = k`. -/
theorem eq_of_laurentRescale_pow_eq {N : ℕ+} {f : LaurentSeries K}
    (hmin : ∀ M : ℕ+, M < N → laurentToPuiseux K N f ∉ Set.range (laurentToPuiseux K M))
    {ξ : K} (hξ : IsPrimitiveRoot ξ N) {j k : ℕ} (hj : j < N) (hk : k < N)
    (h : laurentRescale (ξ ^ j) f = laurentRescale (ξ ^ k) f) : j = k := by
  have hξ0 : ξ ≠ 0 := hξ.ne_zero N.ne_zero
  by_contra hjk
  set e : ℤ := (j : ℤ) - k with he_def
  have he : e ≠ 0 := by omega
  have hdiv : ∀ n, f.coeff n ≠ 0 → (N : ℤ) ∣ e * n := fun n hn => by
    have h1 := congrArg (fun g => g.coeff n) h
    simp only [coeff_laurentRescale] at h1
    have h2 : (ξ ^ j) ^ n = (ξ ^ k) ^ n := mul_right_cancel₀ hn h1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h2
    rw [← hξ.zpow_eq_one_iff_dvd, he_def, sub_mul, zpow_sub₀ hξ0, h2, div_self (zpow_ne_zero _ hξ0)]
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast N.ne_zero
  have hg : 0 < Int.gcd N e := Int.gcd_pos_of_ne_zero_left e hN0
  have hgN : Int.gcd N e ∣ (N : ℕ) := by exact_mod_cast Int.gcd_dvd_left (N : ℤ) e
  obtain ⟨d, hd⟩ := hgN
  have hgle : Int.gcd N e < N := by
    have := Int.gcd_le_natAbs_right (N : ℤ) he
    omega
  let M : ℕ+ := ⟨Int.gcd N e, hg⟩
  have hNM : (N : ℕ) = d * M := hd.trans (mul_comm _ _)
  refine hmin M (PNat.coe_lt_coe _ _ |>.mp hgle) (laurentToPuiseux_mem_range_of_dvd hNM
    fun n hn => ?_)
  have hdvd : (N : ℤ) ∣ Int.gcd N e * n := by
    rw [Int.gcd_eq_gcd_ab, add_mul]
    exact dvd_add (Dvd.dvd.mul_right (dvd_mul_right _ _) _)
      (by rw [mul_assoc, mul_comm _ n, ← mul_assoc]; exact Dvd.dvd.mul_right (hdiv n hn) _)
  have hNd : (N : ℤ) = d * Int.gcd N e := by exact_mod_cast hd.trans (mul_comm _ _)
  have hdvd' : (d : ℤ) * Int.gcd N e ∣ n * Int.gcd N e := by
    rwa [mul_comm n, ← hNd]
  exact Int.dvd_of_mul_dvd_mul_right (by omega) hdvd'

end EnumerativeCombinatorics
