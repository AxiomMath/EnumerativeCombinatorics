/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Omega.PowerSum
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic

/-!
# The series `f(x_1^n, x_2^n, …)` (Appendix 2 to Chapter 7)

The basic properties of the series `expandPow n f = f(x_1^n, x_2^n, …)` used in Appendix 2 to
Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 447-449.

The coefficient of `x^{n d}` in `expandPow n f` is the coefficient of `x^d` in `f`, and every
other coefficient vanishes. For `n ≥ 1` the map `d ↦ n d` is injective, and comparing the
antidiagonals of `d` and of `n d` shows that `expandPow n` is multiplicative; for `n = 0`,
`expandPow 0 f` is the constant term of `f`. So `expandPow n` is a ring endomorphism
(`expandPowRingHom`) for every `n`, and it is continuous for the product topology.

* `expandPow_*`: `expandPow` is multiplicative, additive and `ℚ`-linear,
  `expandPow 1` is the identity, `expandPow a ∘ expandPow b = expandPow (a b)`,
  `expandPow n p_j = p_{n j}`, and `expandPow n` maps `Λ` to `Λ` and `Λᵏ`-homogeneous series to
  homogeneous series of degree `n k`.

* `expandPow_hasSum_monomial`: `f(x_1^n, x_2^n, …) = ∑_i x^{a^i n}` when `f = ∑_i x^{a^i}`
  (the middle equality of (A2.160), p. 447).

## Main definitions

* `expandPowRingHom n`: `expandPow n` as a ring endomorphism of `ℚ⟦x_1, x_2, …⟧`.

## Main results

* `expandPow_mul`, `expandPow_add`, `expandPow_smul`: `expandPow n` is a `ℚ`-algebra map;
* `expandPow_expandPow`: `expandPow a ∘ expandPow b = expandPow (a b)`;
* `expandPow_psumFun`: `p_j(x_1^n, x_2^n, …) = p_{n j}` for `n ≥ 1`;
* `expandPow_mem_symmetricFunctions`, `expandPow_mem_homogeneousSeries`: `expandPow n` maps
  `Λ` to `Λ` and homogeneous series of degree `k` to homogeneous series of degree `n k`;
* `expandPow_hasSum_monomial`: `f(x_1^n, x_2^n, …) = ∑_i x^{n a^i}` when `f = ∑_i x^{a^i}`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Appendix 2 to Chapter 7.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section ExpandPow

open MvPowerSeries Finset
open scoped MvPowerSeries.WithPiTopology

/-- The exponent vector `d / n`, divided coordinatewise. -/
noncomputable abbrev divExp (n : ℕ) (d : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.mapRange (· / n) (Nat.zero_div n) d

/-- The `i`-th coordinate of `divExp n d` is `d i / n`. -/
@[simp]
theorem divExp_apply (n : ℕ) (d : ℕ →₀ ℕ) (i : ℕ) : divExp n d i = d i / n := rfl

open Classical in
/-- The coefficients of `expandPow n f`. -/
theorem coeff_expandPow (n : ℕ) (f : MvPowerSeries ℕ ℚ) (d : ℕ →₀ ℕ) :
    coeff d (expandPow n f) = if ∀ i, n ∣ d i then coeff (divExp n d) f else 0 :=
  rfl

/-- If `n` divides every coordinate of `d`, then `n • (d / n) = d`. -/
theorem nsmul_divExp {n : ℕ} {d : ℕ →₀ ℕ} (h : ∀ i, n ∣ d i) : n • divExp n d = d := by
  ext i
  simp [Nat.mul_div_cancel' (h i)]

/-- For `n ≥ 1`, dividing `n • d` coordinatewise by `n` gives back `d`. -/
theorem divExp_nsmul {n : ℕ} (hn : 0 < n) (d : ℕ →₀ ℕ) : divExp n (n • d) = d := by
  ext i
  simp [Nat.mul_div_cancel_left _ hn]

/-- For `n ≥ 1`, the coefficient of `x^{n d}` in `expandPow n f` is the coefficient of `x^d` in
`f`. -/
theorem coeff_nsmul_expandPow {n : ℕ} (hn : 0 < n) (f : MvPowerSeries ℕ ℚ) (d : ℕ →₀ ℕ) :
    coeff (n • d) (expandPow n f) = coeff d f := by
  rw [coeff_expandPow, if_pos (fun i => by simp), divExp_nsmul hn]

/-- The coefficient of `x^d` in `expandPow n f` vanishes unless `n` divides every coordinate of
`d`. -/
theorem coeff_expandPow_of_not_dvd {n : ℕ} (f : MvPowerSeries ℕ ℚ) {d : ℕ →₀ ℕ}
    (h : ¬ ∀ i, n ∣ d i) : coeff d (expandPow n f) = 0 := by
  rw [coeff_expandPow, if_neg h]

/-- `expandPow n` is additive. -/
theorem expandPow_add (n : ℕ) (f g : MvPowerSeries ℕ ℚ) :
    expandPow n (f + g) = expandPow n f + expandPow n g := by
  ext d
  simp only [coeff_expandPow, map_add]
  split_ifs <;> simp

/-- `expandPow n` commutes with scalar multiplication by `ℚ`. -/
theorem expandPow_smul (n : ℕ) (a : ℚ) (f : MvPowerSeries ℕ ℚ) :
    expandPow n (a • f) = a • expandPow n f := by
  ext d
  simp only [coeff_expandPow, map_smul]
  split_ifs <;> simp

/-- `expandPow n 0 = 0`. -/
theorem expandPow_zero_right (n : ℕ) : expandPow n (0 : MvPowerSeries ℕ ℚ) = 0 := by
  simpa using expandPow_smul n 0 0

/-- `expandPow n` fixes the constant series. -/
theorem expandPow_C (n : ℕ) (a : ℚ) :
    expandPow n (MvPowerSeries.C a) = MvPowerSeries.C a := by
  classical
  ext d
  rw [coeff_expandPow, coeff_C, coeff_C]
  by_cases hd : d = 0
  · subst hd
    simp
  · rw [if_neg hd]
    split_ifs with h h'
    · exact absurd (by rw [← nsmul_divExp h, h', smul_zero]) hd
    · rfl
    · rfl

/-- `expandPow n 1 = 1`. -/
theorem expandPow_one (n : ℕ) : expandPow n (1 : MvPowerSeries ℕ ℚ) = 1 := by
  simpa using expandPow_C n 1

/-- `expandPow 0 f` is the constant series with value the constant term of `f`. -/
theorem expandPow_zero_left (f : MvPowerSeries ℕ ℚ) :
    expandPow 0 f = MvPowerSeries.C (constantCoeff f) := by
  classical
  ext d
  rw [coeff_expandPow, coeff_C]
  by_cases hd : d = 0
  · subst hd
    simp
  · rw [if_neg hd, if_neg]
    intro h
    exact hd (Finsupp.ext fun i => Nat.eq_zero_of_zero_dvd (h i))

/-- The product of coefficients vanishes unless `n` divides both exponent vectors. -/
theorem coeff_mul_expandPow_of_not_dvd {n : ℕ} (f g : MvPowerSeries ℕ ℚ)
    (p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) (h : ¬ ((∀ i, n ∣ p.1 i) ∧ ∀ i, n ∣ p.2 i)) :
    coeff p.1 (expandPow n f) * coeff p.2 (expandPow n g) = 0 := by
  rcases not_and_or.1 h with h | h
  · rw [coeff_expandPow_of_not_dvd _ h, zero_mul]
  · rw [coeff_expandPow_of_not_dvd _ h, mul_zero]

/-- For `n ≥ 1`, `expandPow n` is multiplicative. -/
theorem expandPow_mul_of_pos {n : ℕ} (hn : 0 < n) (f g : MvPowerSeries ℕ ℚ) :
    expandPow n (f * g) = expandPow n f * expandPow n g := by
  classical
  ext d
  rw [coeff_mul]
  by_cases h : ∀ i, n ∣ d i
  · obtain ⟨m, rfl⟩ : ∃ m, n • m = d := ⟨_, nsmul_divExp h⟩
    rw [coeff_nsmul_expandPow hn, coeff_mul]
    have hinj : Set.InjOn (fun q : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) => (n • q.1, n • q.2))
        (antidiagonal m : Set _) := by
      rintro ⟨a, b⟩ - ⟨c, e⟩ - hq
      simp only [Prod.mk.injEq] at hq
      rw [← divExp_nsmul hn a, hq.1, divExp_nsmul hn, ← divExp_nsmul hn b, hq.2, divExp_nsmul hn]
    calc ∑ q ∈ antidiagonal m, coeff q.1 f * coeff q.2 g
        = ∑ q ∈ antidiagonal m, coeff (n • q.1) (expandPow n f) *
            coeff (n • q.2) (expandPow n g) := by simp only [coeff_nsmul_expandPow hn]
      _ = ∑ p ∈ (antidiagonal m).image fun q => (n • q.1, n • q.2),
            coeff p.1 (expandPow n f) * coeff p.2 (expandPow n g) :=
          (sum_image (f := fun p => coeff p.1 (expandPow n f) * coeff p.2 (expandPow n g))
            hinj).symm
      _ = _ := by
        refine sum_subset (fun p hp => ?_) fun p hp hpi => ?_
        · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
          rw [HasAntidiagonal.mem_antidiagonal] at hq ⊢
          rw [← smul_add, hq]
        · rw [HasAntidiagonal.mem_antidiagonal] at hp
          refine coeff_mul_expandPow_of_not_dvd f g p fun ⟨h1, h2⟩ =>
            hpi (mem_image.2 ⟨(divExp n p.1, divExp n p.2), ?_, ?_⟩)
          · rw [HasAntidiagonal.mem_antidiagonal,
              ← divExp_nsmul hn (divExp n p.1 + divExp n p.2), smul_add, nsmul_divExp h1,
              nsmul_divExp h2, hp, divExp_nsmul hn]
          · simp only [nsmul_divExp h1, nsmul_divExp h2]
  · rw [coeff_expandPow_of_not_dvd _ h]
    refine (Finset.sum_eq_zero fun p hp => ?_).symm
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    exact coeff_mul_expandPow_of_not_dvd f g p fun ⟨h1, h2⟩ =>
      h fun i => hp ▸ dvd_add (h1 i) (h2 i)

/-- `expandPow n` is multiplicative. -/
theorem expandPow_mul (n : ℕ) (f g : MvPowerSeries ℕ ℚ) :
    expandPow n (f * g) = expandPow n f * expandPow n g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [expandPow_zero_left, map_mul]
  · exact expandPow_mul_of_pos hn f g

/-- `expandPow n`, the substitution `x_i ↦ x_i^n`, as a ring endomorphism. -/
noncomputable def expandPowRingHom (n : ℕ) : MvPowerSeries ℕ ℚ →+* MvPowerSeries ℕ ℚ where
  toFun := expandPow n
  map_one' := expandPow_one n
  map_mul' := expandPow_mul n
  map_zero' := expandPow_zero_right n
  map_add' := expandPow_add n

/-- `expandPowRingHom n` acts as `expandPow n`. -/
@[simp]
theorem expandPowRingHom_apply (n : ℕ) (f : MvPowerSeries ℕ ℚ) :
    expandPowRingHom n f = expandPow n f := rfl

/-- `expandPow n` commutes with negation. -/
theorem expandPow_neg (n : ℕ) (f : MvPowerSeries ℕ ℚ) :
    expandPow n (-f) = -expandPow n f :=
  map_neg (expandPowRingHom n) f

/-- `expandPow 1` is the identity. -/
theorem expandPow_one_left (f : MvPowerSeries ℕ ℚ) : expandPow 1 f = f := by
  ext d
  rw [coeff_expandPow, if_pos fun i => one_dvd _,
    show divExp 1 d = d from Finsupp.ext fun i => Nat.div_one _]

/-- `f(x_1^b, x_2^b, …)(x_1^a, x_2^a, …) = f(x_1^{a b}, x_2^{a b}, …)`. -/
theorem expandPow_expandPow (a b : ℕ) (f : MvPowerSeries ℕ ℚ) :
    expandPow a (expandPow b f) = expandPow (a * b) f := by
  classical
  ext d
  rw [coeff_expandPow a, coeff_expandPow (a * b)]
  by_cases ha : ∀ i, a ∣ d i
  · rw [if_pos ha, coeff_expandPow]
    have hiff : (∀ i, b ∣ divExp a d i) ↔ ∀ i, a * b ∣ d i :=
      forall_congr' fun i => by rw [divExp_apply, Nat.dvd_div_iff_mul_dvd (ha i)]
    have hdiv : divExp b (divExp a d) = divExp (a * b) d := by
      ext i
      simp [Nat.div_div_eq_div_mul]
    rw [hdiv]
    exact if_congr hiff rfl rfl
  · rw [if_neg ha, if_neg fun h => ha fun i => dvd_trans (dvd_mul_right a b) (h i)]

/-- `expandPow n` maps the product of a list to the product of the images. -/
theorem expandPow_list_prod (n : ℕ) (l : List (MvPowerSeries ℕ ℚ)) :
    expandPow n l.prod = (l.map (expandPow n)).prod :=
  map_list_prod (expandPowRingHom n) l

/-- `expandPow n` maps the product of a multiset to the product of the images. -/
theorem expandPow_multiset_prod (n : ℕ) (s : Multiset (MvPowerSeries ℕ ℚ)) :
    expandPow n s.prod = (s.map (expandPow n)).prod :=
  map_multiset_prod (expandPowRingHom n) s

/-- `expandPow n` maps a finite sum to the sum of the images. -/
theorem expandPow_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → MvPowerSeries ℕ ℚ) :
    expandPow n (∑ i ∈ s, f i) = ∑ i ∈ s, expandPow n (f i) :=
  map_sum (expandPowRingHom n) f s

open Classical in
/-- For `j ≥ 1`, the coefficient of `x^d` in `p_j` is `1` if `d = j e_i` for some `i`, and `0`
otherwise. -/
theorem coeff_psumFun_of_pos {j : ℕ} (hj : 0 < j) (d : ℕ →₀ ℕ) :
    coeff d (psumFun ℚ j) = if ∃ i, d = Finsupp.single i j then 1 else 0 := by
  change (if j = 0 then (if d = 0 then (1 : ℚ) else 0) else
    (if ∃ i, d = Finsupp.single i j then 1 else 0)) = _
  rw [if_neg hj.ne']

/-- `p_j(x_1^n, x_2^n, …) = p_{n j}` for `n ≥ 1`. -/
theorem expandPow_psumFun {n : ℕ} (hn : 0 < n) (j : ℕ) :
    expandPow n (psumFun ℚ j) = psumFun ℚ (n * j) := by
  classical
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [mul_zero, psumFun_zero, expandPow_one]
  ext d
  rw [coeff_psumFun_of_pos (Nat.mul_pos hn hj), coeff_expandPow]
  by_cases h : ∀ i, n ∣ d i
  · rw [if_pos h, coeff_psumFun_of_pos hj]
    obtain ⟨m, rfl⟩ : ∃ m, n • m = d := ⟨_, nsmul_divExp h⟩
    rw [divExp_nsmul hn]
    refine if_congr (exists_congr fun i => ⟨fun h => by rw [h, Finsupp.smul_single, smul_eq_mul],
      fun h => ?_⟩) rfl rfl
    rw [← divExp_nsmul hn m, h, ← smul_eq_mul, ← Finsupp.smul_single, divExp_nsmul hn]
  · rw [if_neg h, if_neg]
    rintro ⟨i, rfl⟩
    refine h fun k => ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact dvd_mul_right n j
    · exact dvd_zero n

/-- Expanding a power sum: `p_μ(x_1^r, x_2^r, …) = ∏_{a ∈ μ} p_{r a}` for `r ≥ 1`. -/
@[enumerative_combinatorics "lem_7A2_p449_expandPow_psumPart"]
theorem expandPow_psumPartFun {r : ℕ} (hr : 0 < r) {j : ℕ} (μ : j.Partition) :
    expandPow r (psumPartFun ℚ μ) = (μ.parts.map fun a => psumFun ℚ (r * a)).prod := by
  rw [psumPartFun, expandPow_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun a _ => expandPow_psumFun hr a

/-- Permuting the variables commutes with `expandPow n`. -/
theorem renameEquiv_expandPow (n : ℕ) (σ : Equiv.Perm ℕ) (f : MvPowerSeries ℕ ℚ) :
    renameEquiv ℚ σ (expandPow n f) = expandPow n (renameEquiv ℚ σ f) := by
  classical
  ext d
  rw [coeff_renameEquiv_perm ℚ, coeff_expandPow, coeff_expandPow, coeff_renameEquiv_perm ℚ]
  have hdiv : divExp n (d.equivMapDomain σ.symm) = (divExp n d).equivMapDomain σ.symm := by
    ext i
    simp
  rw [hdiv]
  refine if_congr ⟨fun h i => ?_, fun h i => ?_⟩ rfl rfl
  · simpa using h (σ.symm i)
  · simpa using h (σ i)

/-- `expandPow n` preserves the series invariant under permutations of the variables. -/
theorem expandPow_mem_permInvariant (n : ℕ) {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ permInvariant ℚ) : expandPow n f ∈ permInvariant ℚ := by
  refine Algebra.mem_iInf.2 fun σ => (AlgHom.mem_equalizer _ _ _).2 ?_
  have hσ : renameEquiv ℚ σ f = f := (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 hf σ)
  change renameEquiv ℚ σ (expandPow n f) = expandPow n f
  rw [renameEquiv_expandPow, hσ]

/-- If `n` divides every coordinate of `d`, then `n` times the degree of `d / n` is the degree
of `d`. -/
theorem degree_divExp {n : ℕ} {d : ℕ →₀ ℕ} (h : ∀ i, n ∣ d i) :
    n * (divExp n d).degree = d.degree := by
  rw [← smul_eq_mul, ← map_nsmul, nsmul_divExp h]

/-- `expandPow n` multiplies degrees by `n`. -/
theorem degreeLE_expandPow (n : ℕ) {N : ℕ} {f : MvPowerSeries ℕ ℚ} (hf : DegreeLE ℚ N f) :
    DegreeLE ℚ (n * N) (expandPow n f) := by
  intro d hd
  by_cases h : ∀ i, n ∣ d i
  · rw [coeff_expandPow, if_pos h]
    refine hf _ (lt_of_not_ge fun hle => hd.not_ge ?_)
    rw [← degree_divExp h]
    exact Nat.mul_le_mul_left n hle
  · exact coeff_expandPow_of_not_dvd f h

/-- `expandPow n` maps symmetric functions to symmetric functions. -/
theorem expandPow_mem_symmetricFunctions (n : ℕ) {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctions ℚ) : expandPow n f ∈ symmetricFunctions ℚ := by
  obtain ⟨hp, N, hN⟩ := hf
  exact ⟨expandPow_mem_permInvariant n hp, n * N, degreeLE_expandPow n hN⟩

/-- `expandPow n` maps homogeneous series of degree `k` to homogeneous series of degree `n k`. -/
theorem expandPow_mem_homogeneousSeries (n : ℕ) {k : ℕ} {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ homogeneousSeries ℚ k) : expandPow n f ∈ homogeneousSeries ℚ (n * k) := by
  refine mem_homogeneousSeries_iff.2 fun d hd => ?_
  by_cases h : ∀ i, n ∣ d i
  · rw [coeff_expandPow, if_pos h]
    refine mem_homogeneousSeries_iff.1 hf _ fun hk => hd ?_
    rw [← degree_divExp h, hk]
  · exact coeff_expandPow_of_not_dvd f h

/-- `expandPow n` is continuous for the product topology: each coefficient of `expandPow n f`
is a coefficient of `f` or `0`. -/
theorem continuous_expandPow (n : ℕ) : Continuous (expandPow n) := by
  classical
  refine continuous_pi fun d => ?_
  change Continuous fun f => coeff d (expandPow n f)
  simp only [coeff_expandPow]
  split_ifs
  · exact WithPiTopology.continuous_coeff ℚ _
  · exact continuous_const

/-- For `n ≥ 1`, `expandPow n` sends the monomial `c x^a` to `c x^{n a}`. -/
theorem expandPow_monomial {n : ℕ} (hn : 0 < n) (a : ℕ →₀ ℕ) (c : ℚ) :
    expandPow n (monomial a c) = monomial (n • a) c := by
  classical
  ext d
  rw [coeff_monomial]
  by_cases h : ∀ i, n ∣ d i
  · obtain ⟨m, rfl⟩ : ∃ m, n • m = d := ⟨_, nsmul_divExp h⟩
    rw [coeff_nsmul_expandPow hn, coeff_monomial]
    refine if_congr ⟨fun h => by rw [h], fun h => ?_⟩ rfl rfl
    rw [← divExp_nsmul hn m, h, divExp_nsmul hn]
  · rw [coeff_expandPow_of_not_dvd _ h, if_neg]
    rintro rfl
    exact h fun i => by simp

/-- The middle equality of (A2.160) (p. 447): if `f = ∑_{i ≥ 1} x^{a^i}` is a sum of monomials
and `n ≥ 1`, then `f(x_1^n, x_2^n, …) = ∑_{i ≥ 1} x^{a^i n}`, where `x^{a^i n} = (x^{a^i})^n`. As
in `plethysm_eq_subst`, the monomials are the nonzero terms of the family `u` (a padding term
`u i = 0` contributes `0^n = 0`). -/
@[enumerative_combinatorics "lem_7A2_p447_expandPow_monomials"]
theorem expandPow_hasSum_monomial {n : ℕ} (hn : 0 < n) {f : MvPowerSeries ℕ ℚ}
    (a : ℕ → (ℕ →₀ ℕ)) (u : ℕ → MvPowerSeries ℕ ℚ)
    (hu : ∀ i, u i = 0 ∨ (a i ≠ 0 ∧ u i = MvPowerSeries.monomial (a i) 1))
    (hsum : HasSum u f) :
    HasSum (fun i => u i ^ n) (expandPow n f) := by
  have hfun : (fun i => u i ^ n) = expandPowRingHom n ∘ u := by
    funext i
    simp only [Function.comp_apply, expandPowRingHom_apply]
    rcases hu i with h0 | ⟨-, h1⟩
    · rw [h0, expandPow_zero_right, zero_pow hn.ne']
    · rw [h1, expandPow_monomial hn, monomial_pow, one_pow]
  rw [hfun]
  exact hsum.map (expandPowRingHom n) (continuous_expandPow n)

end ExpandPow

end EnumerativeCombinatorics
