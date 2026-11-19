/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.RationalSeries.Reciprocity

/-!
# The first nonzero values of a recurrence sequence, and symmetry of `P/Q`

Corollary 4.2.4 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 541-542). Let `f : ℤ → K`
satisfy the recurrence (4.2) of `Q = 1 + α₁ x + ⋯ + α_d x^d` for all `n ∈ ℤ`, and let
`∑_{n ≥ 0} f(n) xⁿ = P(x)/Q(x)`, written in the cleared form `PowerSeries.mk f * Q = P`. Then:

* (i) for `f ≠ 0`, the least `n ∈ ℕ` with `f(n) ≠ 0` is `r = min {j : βⱼ ≠ 0}`, the trailing degree
  of `P`, and `f(r) = β_r`;
* (ii) for `f ≠ 0`, the least `n ≥ 1` with `f(-n) ≠ 0` is `s = deg Q - deg P`, which is also the
  least `j ≥ 1` with `β_{d-j} ≠ 0`, and `f(-s) = -α_d⁻¹ β_{d-s}` (the book prints `β_s`);
* (iii) for `ε = ±1`, `F(x) = ε x^{r-s} F(1/x)` as rational functions, `F = P/Q`, if and only if
  `f(n) = -ε f(-n + r - s)` for all `n ∈ ℤ`.

The field is arbitrary (the book uses `ℂ`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {K : Type*} [Field K] {P Q : K[X]} {f : ℤ → K}

/-- If the first `m` coefficients of `φ` vanish, the `m`-th coefficient of `φ * ψ` is
`[xᵐ] φ · ψ(0)`. -/
private theorem symm_coeff_mul_of_forall_lt (φ ψ : PowerSeries K) {m : ℕ}
    (h : ∀ i < m, PowerSeries.coeff i φ = 0) :
    PowerSeries.coeff m (φ * ψ) = PowerSeries.coeff m φ * PowerSeries.coeff 0 ψ := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (m, 0)]
  · rintro ⟨i, j⟩ hb hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have hi : i < m := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact absurd (by simpa using hb) hne
      · omega
    simp [h i hi]
  · exact fun h' => absurd (by simp) h'

/-- `Q(0) = 1` forces `Q ≠ 0`. -/
private theorem symm_ne_zero_of_coeff_zero (hQ0 : Q.coeff 0 = 1) : Q ≠ 0 := by
  rintro rfl
  simp at hQ0

/-- If `f(i) = 0` for `i < m` (`i ∈ ℕ`), then `f(m) = [xᵐ] P`. -/
private theorem symm_apply_eq_coeff_of_forall_lt (hQ0 : Q.coeff 0 = 1)
    (hF : PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries K) = (P : PowerSeries K))
    {m : ℕ} (h : ∀ i < m, f i = 0) : f m = P.coeff m := by
  rw [← Polynomial.coeff_coe, ← hF, symm_coeff_mul_of_forall_lt _ _ (by simpa using h)]
  simp [hQ0]

/-- The coefficients of `P` of index at least `deg Q` vanish, by the recurrence. -/
private theorem symm_coeff_eq_zero_of_natDegree_le (hf : SatisfiesRecurrenceInt Q f)
    (hF : PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries K) = (P : PowerSeries K))
    {m : ℕ} (hm : Q.natDegree ≤ m) : P.coeff m = 0 := by
  rw [← Polynomial.coeff_coe, ← hF, mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (Q : PowerSeries K) *
        PowerSeries.coeff j (PowerSeries.mk (fun n : ℕ => f n)))]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hm))]
  · rw [← hf ((m : ℤ) - Q.natDegree)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := by
      rw [Finset.mem_range] at hi
      omega
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
    congr 2
    push_cast [hi']
    ring
  · intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i)]

/-- A solution of the recurrence on `ℤ` vanishing on `ℕ` vanishes everywhere: run the
recurrence backwards, using that the leading coefficient of `Q` is nonzero. -/
private theorem symm_eq_zero_of_forall_natCast (hQ0 : Q.coeff 0 = 1)
    (hf : SatisfiesRecurrenceInt Q f) (h : ∀ n : ℕ, f n = 0) : f = 0 := by
  have hlc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (symm_ne_zero_of_coeff_zero hQ0)
  have key : ∀ k : ℕ, ∀ m : ℤ, -(k : ℤ) ≤ m → f m = 0 := by
    intro k
    induction k with
    | zero =>
      intro m hm
      lift m to ℕ using (by simpa using hm)
      exact h m
    | succ k ih =>
      intro m hm
      rcases lt_or_ge m (-(k : ℤ)) with hlt | hge
      · have hm' : m = -((k : ℤ) + 1) := by
          push_cast at hm
          omega
        have hrec := hf m
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at hrec
        · rw [show m + (Q.natDegree : ℤ) - Q.natDegree = m by ring] at hrec
          exact (mul_eq_zero.mp hrec).resolve_left hlc
        · intro i hi
          rw [Finset.mem_range] at hi
          rw [ih _ (by omega), mul_zero]
      · exact ih m hge
  funext m
  exact key m.natAbs m (by omega)

/-- A nonzero solution gives a nonzero numerator `P`. -/
private theorem symm_ne_zero_of_ne_zero (hQ0 : Q.coeff 0 = 1) (hf : SatisfiesRecurrenceInt Q f)
    (hF : PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries K) = (P : PowerSeries K))
    (hf0 : f ≠ 0) : P ≠ 0 := by
  rintro rfl
  refine hf0 (symm_eq_zero_of_forall_natCast hQ0 hf fun n => ?_)
  induction n using Nat.strong_induction_on with
  | _ n ih => rw [symm_apply_eq_coeff_of_forall_lt hQ0 hF ih, coeff_zero]

/-- Corollary 4.2.4(i). Let `f : ℤ → K` be nonzero and satisfy the recurrence (4.2) of `Q` on
`ℤ`, where `Q(0) = 1`, and let `∑_{n ≥ 0} f(n) xⁿ · Q(x) = P(x)`. Then the least `n ∈ ℕ` with
`f(n) ≠ 0` is `r`, the least `j` with `[xʲ] P ≠ 0` (the trailing degree of `P`), and
`f(r) = [x^r] P`. -/
@[enumerative_combinatorics "cor_4_2_4a"]
theorem isLeast_apply_ne_zero_natTrailingDegree (hQ0 : Q.coeff 0 = 1)
    (hf : SatisfiesRecurrenceInt Q f)
    (hF : PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries K) = (P : PowerSeries K))
    (hf0 : f ≠ 0) :
    IsLeast {n : ℕ | f n ≠ 0} P.natTrailingDegree ∧
      f P.natTrailingDegree = P.coeff P.natTrailingDegree := by
  have hP := symm_ne_zero_of_ne_zero hQ0 hf hF hf0
  have hlt : ∀ m < P.natTrailingDegree, f m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rw [symm_apply_eq_coeff_of_forall_lt hQ0 hF fun i hi => ih i hi (hi.trans hm)]
      exact coeff_eq_zero_of_lt_natTrailingDegree hm
  have hr : f P.natTrailingDegree = P.coeff P.natTrailingDegree :=
    symm_apply_eq_coeff_of_forall_lt hQ0 hF hlt
  refine ⟨⟨?_, fun n hn => ?_⟩, hr⟩
  · change f P.natTrailingDegree ≠ 0
    rw [hr]
    exact mt trailingCoeff_eq_zero.mp hP
  · exact not_lt.mp fun h => hn (hlt n h)

/-- Corollary 4.2.4(ii), with the misprint `β_s` corrected to `β_{d-s}`. Let `f : ℤ → K` be
nonzero and satisfy the recurrence (4.2) of `Q` on `ℤ`, where `Q(0) = 1`, `d = deg Q`, and let
`∑_{n ≥ 0} f(n) xⁿ · Q(x) = P(x)`. Then `s = deg Q - deg P` is the least `n ≥ 1` with
`f(-n) ≠ 0`, it is also the least `j ≥ 1` with `[x^{d-j}] P ≠ 0`, and
`f(-s) = -α_d⁻¹ β_{d-s}`, where `α_d` is the leading coefficient of `Q` and
`β_{d-s} = [x^{d-s}] P` is the leading coefficient of `P`. -/
@[enumerative_combinatorics "cor_4_2_4b"]
theorem isLeast_apply_neg_ne_zero_natDegree_sub (hQ0 : Q.coeff 0 = 1)
    (hf : SatisfiesRecurrenceInt Q f)
    (hF : PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries K) = (P : PowerSeries K))
    (hf0 : f ≠ 0) :
    IsLeast {n : ℕ | 1 ≤ n ∧ f (-(n : ℤ)) ≠ 0} (Q.natDegree - P.natDegree) ∧
      IsLeast {j : ℕ | 1 ≤ j ∧ P.coeff (Q.natDegree - j) ≠ 0} (Q.natDegree - P.natDegree) ∧
      f (-((Q.natDegree - P.natDegree : ℕ) : ℤ)) =
        -(Q.leadingCoeff)⁻¹ * P.coeff (Q.natDegree - (Q.natDegree - P.natDegree)) := by
  have hP := symm_ne_zero_of_ne_zero hQ0 hf hF hf0
  have hde : P.natDegree < Q.natDegree := by
    by_contra hle
    exact leadingCoeff_ne_zero.mpr hP (symm_coeff_eq_zero_of_natDegree_le hf hF (not_lt.mp hle))
  have hlc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (symm_ne_zero_of_coeff_zero hQ0)
  have hlcP : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP
  set d := Q.natDegree with hd
  set e := P.natDegree with he
  have hrec := negSeries_mul_reflect_natDegree_eq_neg_reflect hf hF
  rw [← hd] at hrec
  have hR0 : PowerSeries.coeff 0 (reflect d Q : PowerSeries K) = Q.leadingCoeff := by
    rw [Polynomial.coeff_coe, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
    rfl
  -- the coefficient identity `[xᵐ] F̄ · α_d = -β_{d-m}`, once the lower coefficients vanish
  have hcoeff : ∀ m ≤ d, (∀ i < m, PowerSeries.coeff i (negSeries f) = 0) →
      PowerSeries.coeff m (negSeries f) * Q.leadingCoeff = -P.coeff (d - m) := by
    intro m hm h
    rw [← hR0, ← symm_coeff_mul_of_forall_lt _ _ h, hrec, map_neg, Polynomial.coeff_coe,
      coeff_reflect, revAt_le hm]
  have hneg : ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff m (negSeries f) = f (-(m : ℤ)) := by
    intro m hm
    simp [negSeries, PowerSeries.coeff_mk, Nat.one_le_iff_ne_zero.mp hm]
  have hlt : ∀ m < d - e, PowerSeries.coeff m (negSeries f) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have h := hcoeff m (by omega) fun i hi => ih i hi (hi.trans hm)
      rw [coeff_eq_zero_of_natDegree_lt (by omega : e < d - m), neg_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hlc
  have hs := hcoeff (d - e) (Nat.sub_le _ _) hlt
  rw [hneg _ (by omega)] at hs
  have hde' : d - (d - e) = e := by omega
  refine ⟨⟨⟨by omega, ?_⟩, fun n ⟨hn1, hn⟩ => ?_⟩, ⟨⟨by omega, ?_⟩, fun j ⟨hj1, hj⟩ => ?_⟩, ?_⟩
  · intro h0
    rw [h0, zero_mul, hde'] at hs
    exact hlcP (neg_eq_zero.mp hs.symm)
  · exact not_lt.mp fun h => hn ((hneg n hn1).symm.trans (hlt n h))
  · rwa [hde']
  · exact not_lt.mp fun h => hj (coeff_eq_zero_of_natDegree_lt (by omega))
  · rw [neg_mul, ← mul_neg, ← hs]
    field_simp

/-- The Laurent expansion of `P/Q` is `∑_{n ≥ 0} f(n) xⁿ`. -/
private theorem symm_coe_div_eq_ofPowerSeries (hQ : Q ≠ 0)
    (hF : PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries K) = (P : PowerSeries K)) :
    ((algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q : RatFunc K) :
      LaurentSeries K) = HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk fun n : ℕ => f n) := by
  have hQ' : HahnSeries.ofPowerSeries ℤ K (Q : PowerSeries K) ≠ 0 := by
    rwa [Ne, ← map_zero (HahnSeries.ofPowerSeries ℤ K),
      (HahnSeries.ofPowerSeries_injective).eq_iff, Polynomial.coe_eq_zero_iff]
  have hc : ∀ p : K[X], ((algebraMap K[X] (RatFunc K) p : RatFunc K) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K p := fun p => (RatFunc.coe_coe p).symm
  rw [map_div₀, hc, hc, ← hF, map_mul, mul_div_cancel_right₀ _ hQ']

/-- The Laurent expansion of `(P/Q)(1/x)` is `-F̄(x) = -∑_{n ≥ 1} f(-n) xⁿ`. -/
private theorem symm_coe_ratFuncInvX_div_eq_neg (hQ0 : Q.coeff 0 = 1)
    (hf : SatisfiesRecurrenceInt Q f)
    (hF : PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries K) = (P : PowerSeries K)) :
    ((ratFuncInvX (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) : RatFunc K) :
      LaurentSeries K) = -HahnSeries.ofPowerSeries ℤ K (negSeries f) := by
  obtain ⟨R, h1, h2⟩ :=
    exists_isExpansion_mk_and_isExpansion_negSeries_neg_ratFuncInvX (by simp [hQ0]) hf
  have h : (R : LaurentSeries K) =
      ((algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q : RatFunc K) :
        LaurentSeries K) := by
    rw [symm_coe_div_eq_ofPowerSeries (symm_ne_zero_of_coeff_zero hQ0) hF]
    exact h1.symm
  have hR : R = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q := by
    exact_mod_cast h
  unfold IsExpansion at h2
  rw [hR, map_neg] at h2
  rw [h2, neg_neg]

/-- For `f ≠ 0`, `f` vanishes on the integers of `(-s, r)`, where `r` is the trailing degree of
`P` and `s = deg Q - deg P`. -/
private theorem symm_apply_eq_zero_of_neg_lt_of_lt (hQ0 : Q.coeff 0 = 1)
    (hf : SatisfiesRecurrenceInt Q f)
    (hF : PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries K) = (P : PowerSeries K))
    (hf0 : f ≠ 0) (m : ℤ) (hm1 : -((Q.natDegree - P.natDegree : ℕ) : ℤ) < m)
    (hm2 : m < P.natTrailingDegree) : f m = 0 := by
  obtain ⟨ha, -⟩ := isLeast_apply_ne_zero_natTrailingDegree hQ0 hf hF hf0
  obtain ⟨hb, -, -⟩ := isLeast_apply_neg_ne_zero_natDegree_sub hQ0 hf hF hf0
  by_contra hm
  rcases le_or_gt 0 m with h0 | h0
  · lift m to ℕ using h0
    have := ha.2 hm
    omega
  · have hk : m = -((m.natAbs : ℕ) : ℤ) := by omega
    rw [hk] at hm
    have := hb.2 ⟨by omega, hm⟩
    omega

/-- If `f` vanishes on the integers of `(-s, r)` with `s ≥ 1` and `ε² = 1`, the coefficient form
of `F(x) = ε x^{r-s} F(1/x)` is equivalent to `f(n) = -ε f(r - s - n)` for all `n`. -/
private theorem symm_ite_iff_of_forall_eq_zero {ε : K} (hε2 : ε * ε = 1) {r s : ℕ} (hs1 : 1 ≤ s)
    (hV : ∀ m : ℤ, -(s : ℤ) < m → m < r → f m = 0) :
    (∀ n : ℤ, (if 0 ≤ n then f n else 0) =
        ε * -(if 1 ≤ n - ((r : ℤ) - s) then f ((r : ℤ) - s - n) else 0)) ↔
      ∀ n : ℤ, f n = -ε * f ((r : ℤ) - s - n) := by
  set t : ℤ := (r : ℤ) - s with ht
  constructor
  · -- the coefficient identity implies the symmetry
    intro H n
    by_cases hn : 0 ≤ n ∧ 1 ≤ n - t
    · have h := H n
      rw [if_pos hn.1, if_pos hn.2] at h
      rw [h]
      ring
    by_cases hI : -(s : ℤ) < n ∧ n < r
    · rw [hV n hI.1 hI.2, hV (t - n) (by omega) (by omega), mul_zero]
    · have hm := H (t - n)
      rw [if_pos (by omega), if_pos (by omega), show t - (t - n) = n by ring] at hm
      rw [hm]
      linear_combination (-(f n)) * hε2
  · -- the symmetry implies the coefficient identity
    intro H n
    split_ifs with h1 h2 h2
    · rw [H n]
      ring
    · rw [hV n (by omega) (by omega)]
      ring
    · rw [hV (t - n) (by omega) (by omega)]
      ring
    · ring

/-- Corollary 4.2.4(iii). Let `f : ℤ → K` satisfy the recurrence (4.2) of `Q` on `ℤ`, where
`Q(0) = 1`, let `∑_{n ≥ 0} f(n) xⁿ · Q(x) = P(x)`, and let `F = P/Q ∈ K(x)`,
`r = min {j : [xʲ] P ≠ 0}` and `s = deg Q - deg P`. For `ε ∈ {1, -1}`,
`F(x) = ε x^{r-s} F(1/x)` as rational functions if and only if `f(n) = -ε f(-n + r - s)` for all
`n ∈ ℤ`. -/
@[enumerative_combinatorics "cor_4_2_4c"]
theorem algebraMap_div_eq_mul_zpow_mul_ratFuncInvX_iff (hQ0 : Q.coeff 0 = 1)
    (hf : SatisfiesRecurrenceInt Q f)
    (hF : PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries K) = (P : PowerSeries K))
    (ε : K) (hε : ε = 1 ∨ ε = -1) :
    algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q =
        algebraMap K (RatFunc K) ε *
          RatFunc.X ^ ((P.natTrailingDegree : ℤ) - (Q.natDegree - P.natDegree : ℕ)) *
          ratFuncInvX (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) ↔
      ∀ n : ℤ, f n = -ε * f (-n + P.natTrailingDegree - (Q.natDegree - P.natDegree : ℕ)) := by
  have hQ := symm_ne_zero_of_coeff_zero hQ0
  -- Step 1: `F` expands to `G`, and `F(1/x)` to `-F̄`
  have hG := symm_coe_div_eq_ofPowerSeries hQ hF
  have hB := symm_coe_ratFuncInvX_div_eq_neg hQ0 hf hF
  set F := algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q
  have hinj : ∀ x y : RatFunc K, (x : LaurentSeries K) = y → x = y := fun _ _ h => by
    exact_mod_cast h
  -- Step 2: the coefficient form of the identity
  set r := P.natTrailingDegree
  set s := Q.natDegree - P.natDegree
  set t : ℤ := (r : ℤ) - (s : ℕ) with ht
  have hiff : F = algebraMap K (RatFunc K) ε * RatFunc.X ^ t * ratFuncInvX F ↔
      ∀ n : ℤ, (if 0 ≤ n then f n else 0) =
        ε * -(if 1 ≤ n - t then f (-(n - t)) else 0) := by
    have hC : ((algebraMap K (RatFunc K) ε : RatFunc K) : LaurentSeries K) =
        HahnSeries.single 0 ε := by
      rcases hε with rfl | rfl
      · simp
      · simp [map_neg, HahnSeries.single_neg]
    refine Iff.trans ⟨fun h => by rw [← h], hinj _ _⟩ ?_
    rw [hG, map_mul, map_mul, map_zpow₀, RatFunc.coe_X, hB, ← RatFunc.single_zpow,
      hC, HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.ext_iff, funext_iff]
    refine forall_congr' fun n => ?_
    -- the coefficients of `∑_{n ≥ 0} f(n) xⁿ` and of `F̄(x)` as Laurent series
    have hmk : ∀ m : ℤ, (HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk fun n : ℕ => f n)).coeff m =
        if 0 ≤ m then f m else 0 := fun m => by
      rw [PowerSeries.coeff_coe, PowerSeries.coeff_mk]
      split_ifs with h1 h2 h2
      · omega
      · rfl
      · rw [Int.natAbs_of_nonneg h2]
      · omega
    have hneg : ∀ m : ℤ, (HahnSeries.ofPowerSeries ℤ K (negSeries f)).coeff m =
        if 1 ≤ m then f (-m) else 0 := fun m => by
      rw [PowerSeries.coeff_coe, negSeries, PowerSeries.coeff_mk]
      split_ifs <;> first | omega | rfl | rw [Int.natAbs_of_nonneg (by omega)]
    have hn : n = (n - t) + t := by ring
    rw [hn, HahnSeries.coeff_single_mul_add, ← hn, HahnSeries.coeff_neg, hmk, hneg]
  rw [hiff]
  have harg : ∀ n : ℤ, -n + (r : ℤ) - (s : ℕ) = t - n := fun n => by omega
  have harg' : ∀ n : ℤ, -(n - t) = t - n := fun n => by ring
  simp only [harg, harg']
  -- Step 3: the case `f = 0`
  by_cases hf0 : f = 0
  · subst hf0
    simp
  exact symm_ite_iff_of_forall_eq_zero (by rcases hε with rfl | rfl <;> norm_num)
    (isLeast_apply_neg_ne_zero_natDegree_sub hQ0 hf hF hf0).1.1.1
    (symm_apply_eq_zero_of_neg_lt_of_lt hQ0 hf hF hf0)

end EnumerativeCombinatorics
