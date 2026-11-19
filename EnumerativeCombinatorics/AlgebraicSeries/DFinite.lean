/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.Basic

/-!
# D-finite series and P-recursive functions

Section 6.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 187-193:

* `tfae_isDFinite`: Proposition 6.4.1, the three equivalent conditions defining D-finiteness;
* `isDFinite_mk_iff_isPRecursive`: Proposition 6.4.3, `∑ f(n)xⁿ` is D-finite iff `f` is
  P-recursive;
* `IsPRecursive.of_eventuallyEq`: Proposition 6.4.5;
* `IsDFinite.smul_add_smul`, `IsDFinite.mul`: Theorem 6.4.9, the D-finite series form a
  `K`-subalgebra of `K[[x]]`;
* `IsPRecursive.add`: the sum of P-recursive functions is P-recursive (p. 193);

together with the Leibniz rule for the iterated derivative of a product of power series and the
two facts that settle characteristic `p`: `u⁽ᵖ⁾ = 0` for every `u ∈ K[[x]]`, and every
`f : ℕ → K` is P-recursive. The field `K` is arbitrary, as in the book.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries Polynomial Filter
open scoped RatFunc

variable {K : Type*} [Field K]

/-- The Leibniz rule for the iterated derivative of a product of power series:
`(uv)⁽ⁿ⁾ = ∑_{k=0}^{n} C(n, k) u⁽ᵏ⁾ v⁽ⁿ⁻ᵏ⁾` (used in the proofs of Proposition 6.4.1 and
Theorems 6.4.9, 6.4.10). -/
@[enumerative_combinatorics "lem_6_4_p187_iterate_derivative_mul"]
theorem iterate_derivative_mul_powerSeries {R : Type*} [CommSemiring R] (n : ℕ) (u v : R⟦X⟧) :
    (d⁄dX R)^[n] (u * v) =
      ∑ k ∈ Finset.range (n + 1), n.choose k • ((d⁄dX R)^[k] u * (d⁄dX R)^[n - k] v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_choose_succ_nsmul (fun i j => (d⁄dX R)^[i] u * (d⁄dX R)^[j] v),
      Function.iterate_succ_apply', ih, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_nsmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← smul_add]
    congr 1
    rw [Nat.sub_add_comm hk, Function.iterate_succ_apply', Function.iterate_succ_apply']
    ac_rfl

/-- In characteristic `p`, the `p`-th derivative of every power series vanishes:
`u⁽ᵖ⁾ = 0`. -/
@[enumerative_combinatorics "lem_6_4_p187_iterate_derivative_charP_eq_zero"]
theorem iterate_derivative_charP_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p] (u : K⟦X⟧) :
    (d⁄dX K)^[p] u = 0 := by
  ext k
  rw [PowerSeries.coeff_iterate_derivative, map_zero]
  have hdvd : p ∣ (k + 1).ascFactorial p :=
    (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl).trans
      (Nat.factorial_dvd_ascFactorial _ _)
  rw [(CharP.cast_eq_zero_iff K p _).mpr hdvd, zero_mul]

/-- A finite family `r : Fin (N + 1) → K[X]` with some `r i ≠ 0` can be cut down to a family
`s : Fin (m + 1) → K[X]` with `s (Fin.last m) ≠ 0` and the same sum `∑ F (rᵢ) i` for every
`F` with `F 0 i = 0`. -/
theorem exists_fin_last_ne_zero_sum_eq {M : Type*} [AddCommMonoid M] {N : ℕ}
    (r : Fin (N + 1) → K[X]) (hr : ∃ i, r i ≠ 0) (F : K[X] → ℕ → M)
    (hF : ∀ i, F 0 i = 0) :
    ∃ (m : ℕ) (s : Fin (m + 1) → K[X]), s (Fin.last m) ≠ 0 ∧
      ∑ i, F (s i) i = ∑ i, F (r i) i := by
  classical
  set r' : ℕ → K[X] := fun i => if h : i < N + 1 then r ⟨i, h⟩ else 0 with hr'
  have hrr' : ∀ i : Fin (N + 1), r i = r' i := fun i => by
    simp only [hr', dif_pos i.2, Fin.eta]
  set S := (Finset.range (N + 1)).filter fun i => r' i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hr
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, by rwa [← hrr']⟩⟩
  set m := S.max' hS
  have hmS : m ∈ S := S.max'_mem hS
  have hmN : m < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hmS).1
  refine ⟨m, fun j => r' j, (Finset.mem_filter.mp hmS).2, ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => F (r' j) j)]
  simp_rw [hrr']
  rw [Fin.sum_univ_eq_sum_range (fun j => F (r' j) j)]
  refine Finset.sum_subset (Finset.range_subset_range.mpr hmN) fun i hi hni => ?_
  have hri : r' i = 0 := by
    by_contra hne
    have : i ≤ m := S.le_max' i (Finset.mem_filter.mpr ⟨hi, hne⟩)
    exact hni (Finset.mem_range.mpr (Nat.lt_succ_of_le this))
  rw [hri, hF]

/-- A relation `r₀u + r₁u' + ⋯ + r_N u⁽ᴺ⁾ = r` with polynomial coefficients, not all `rᵢ = 0`,
can be cut down to one whose top coefficient is nonzero (used in the proofs of
Propositions 6.4.1 and 6.4.3). -/
@[enumerative_combinatorics "lem_6_4_p187_trim_relation"]
theorem exists_sum_iterate_derivative_eq_of_exists_ne_zero (u : K⟦X⟧) {N : ℕ}
    (r : Fin (N + 1) → K[X]) (q : K[X]) (hr : ∃ i, r i ≠ 0)
    (h : ∑ i, (r i : K⟦X⟧) * (d⁄dX K)^[i] u = q) :
    ∃ (m : ℕ) (s : Fin (m + 1) → K[X]), s (Fin.last m) ≠ 0 ∧
      ∑ i, (s i : K⟦X⟧) * (d⁄dX K)^[i] u = q := by
  obtain ⟨m, s, hs, hsum⟩ := exists_fin_last_ne_zero_sum_eq r hr
    (fun (a : K[X]) (i : ℕ) => (a : K⟦X⟧) * (d⁄dX K)^[i] u) fun i => by simp
  exact ⟨m, s, hs, hsum.trans h⟩

/-- The iterated derivative of a polynomial, viewed as a power series, is the iterated
derivative of the polynomial. -/
theorem iterate_derivative_coe_polynomial (k : ℕ) (q : K[X]) :
    (d⁄dX K)^[k] (q : K⟦X⟧) = ((derivative^[k] q : K[X]) : K⟦X⟧) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_coe, Function.iterate_succ_apply']

/-- Differentiating `∑_{i < N} cᵢ u⁽ⁱ⁾` when `c_N = 0`: the result is
`∑_{i < N + 1} (cᵢ' + c_{i-1}) u⁽ⁱ⁾` (with `c_{-1} = 0`). -/
theorem derivative_sum_range_mul_iterate_derivative (u : K⟦X⟧) (c : ℕ → K[X]) (N : ℕ)
    (hc : c N = 0) :
    d⁄dX K (∑ i ∈ Finset.range N, (c i : K⟦X⟧) * (d⁄dX K)^[i] u) =
      ∑ i ∈ Finset.range (N + 1),
        ((derivative (c i) + if i = 0 then 0 else c (i - 1) : K[X]) : K⟦X⟧) *
          (d⁄dX K)^[i] u := by
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, derivative_coe, Polynomial.coe_add,
    add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun i => ((derivative (c i) : K[X]) : K⟦X⟧) * _), hc,
    Polynomial.derivative_zero, Polynomial.coe_zero, zero_mul, add_zero,
    Finset.sum_range_succ' (fun i => ((if i = 0 then 0 else c (i - 1) : K[X]) : K⟦X⟧) * _)]
  simp only [Polynomial.coe_zero, zero_mul, add_zero, Nat.add_one_ne_zero, ↓reduceIte,
    Nat.add_sub_cancel, Function.iterate_succ_apply']
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Iterated differentiation of a relation `∑_{i ≤ m} cᵢ u⁽ⁱ⁾ = q` with `cᵢ = 0` for `i > m`:
after `k` derivatives one has a relation `∑_{i ≤ m + k} cᵢ' u⁽ⁱ⁾ = q⁽ᵏ⁾` of order `m + k`
whose leading coefficient is still `c_m`. -/
theorem exists_sum_range_iterate_derivative_eq_iterate (u : K⟦X⟧) (c : ℕ → K[X]) (m : ℕ)
    (hc : ∀ i, m < i → c i = 0) (q : K⟦X⟧)
    (h : ∑ i ∈ Finset.range (m + 1), (c i : K⟦X⟧) * (d⁄dX K)^[i] u = q) (k : ℕ) :
    ∃ c' : ℕ → K[X], (∀ i, m + k < i → c' i = 0) ∧ c' (m + k) = c m ∧
      ∑ i ∈ Finset.range (m + k + 1), (c' i : K⟦X⟧) * (d⁄dX K)^[i] u = (d⁄dX K)^[k] q := by
  induction k with
  | zero => exact ⟨c, hc, rfl, h⟩
  | succ k ih =>
    obtain ⟨c', hc'0, hc'top, hc'sum⟩ := ih
    refine ⟨fun i => derivative (c' i) + if i = 0 then 0 else c' (i - 1), fun i hi => ?_, ?_, ?_⟩
    · simp only
      rw [hc'0 i (by omega), hc'0 (i - 1) (by omega), Polynomial.derivative_zero]
      simp
    · simp only
      rw [hc'0 (m + (k + 1)) (by omega), Polynomial.derivative_zero, zero_add,
        if_neg (by omega), show m + (k + 1) - 1 = m + k by omega, hc'top]
    · rw [Function.iterate_succ_apply', ← hc'sum, show m + (k + 1) + 1 = m + k + 1 + 1 by omega,
        derivative_sum_range_mul_iterate_derivative u c' _ (hc'0 _ (by omega))]

/-- A relation `∑_{i ≤ n} pᵢ u⁽ⁱ⁾ = q` with `p ≠ 0`, rewritten as `∑_{i ≤ m} cᵢ u⁽ⁱ⁾ = q`
with `m ≤ n`, `c_m ≠ 0` and `cᵢ = 0` for `i > m`. -/
theorem exists_sum_range_of_sum_fin (u : K⟦X⟧) (n : ℕ) (p : Fin (n + 1) → K[X]) (hp : p ≠ 0)
    (q : K⟦X⟧) (h : ∑ i, (p i : K⟦X⟧) * (d⁄dX K)^[i] u = q) :
    ∃ m ≤ n, ∃ c : ℕ → K[X], (∀ i, m < i → c i = 0) ∧ c m ≠ 0 ∧
      ∑ i ∈ Finset.range (m + 1), (c i : K⟦X⟧) * (d⁄dX K)^[i] u = q := by
  classical
  set c : ℕ → K[X] := fun i => if hi : i < n + 1 then p ⟨i, hi⟩ else 0 with hc_def
  have hS : ((Finset.range (n + 1)).filter fun i => c i ≠ 0).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, ?_⟩⟩
    simp only [c, dif_pos j.isLt, Fin.eta]
    exact hj
  set m := ((Finset.range (n + 1)).filter fun i => c i ≠ 0).max' hS with hm_def
  have hm_mem := Finset.max'_mem _ hS
  rw [← hm_def, Finset.mem_filter, Finset.mem_range] at hm_mem
  have hc0 : ∀ i, m < i → c i = 0 := by
    intro i hi
    by_contra hne
    by_cases hin : i < n + 1
    · have hmem : i ∈ (Finset.range (n + 1)).filter fun i => c i ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hne⟩
      have := Finset.le_max' _ i hmem
      rw [← hm_def] at this
      omega
    · exact hne (by simp only [c, dif_neg hin])
  refine ⟨m, by omega, c, hc0, hm_mem.2, ?_⟩
  have hfin : ∑ i, (p i : K⟦X⟧) * (d⁄dX K)^[i] u =
      ∑ i ∈ Finset.range (n + 1), (c i : K⟦X⟧) * (d⁄dX K)^[i] u := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (c i : K⟦X⟧) * (d⁄dX K)^[i] u) (n + 1)]
    exact Finset.sum_congr rfl fun i _ => by simp only [c, dif_pos i.isLt, Fin.eta]
  rw [← h, hfin]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun i hi hi' => ?_
  rw [Finset.mem_range] at hi'
  rw [hc0 i (by omega), Polynomial.coe_zero, zero_mul]

/-- A relation `∑_{i ≤ m} cᵢ u⁽ⁱ⁾ = q` with `c_m ≠ 0`, rewritten with coefficients indexed by
`Fin (m + 1)`. -/
theorem exists_sum_fin_of_sum_range (u : K⟦X⟧) (m : ℕ) (c : ℕ → K[X]) (hc : c m ≠ 0)
    (q : K⟦X⟧) (h : ∑ i ∈ Finset.range (m + 1), (c i : K⟦X⟧) * (d⁄dX K)^[i] u = q) :
    ∃ s : Fin (m + 1) → K[X], s (Fin.last m) ≠ 0 ∧
      ∑ i, (s i : K⟦X⟧) * (d⁄dX K)^[i] u = q :=
  ⟨fun i => c i, hc, by
    rw [← h, Fin.sum_univ_eq_sum_range (fun i => (c i : K⟦X⟧) * (d⁄dX K)^[i] u) (m + 1)]⟩

/-- The embedding `K[[x]] → K((x))` turns multiplication by a polynomial into the action of
`K(x)` on `K((x))`. -/
theorem ofPowerSeries_coe_mul (p : K[X]) (v : K⟦X⟧) :
    HahnSeries.ofPowerSeries ℤ K ((p : K⟦X⟧) * v) =
      (algebraMap K[X] (RatFunc K) p) • HahnSeries.ofPowerSeries ℤ K v := by
  rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, map_mul]
  congr 1

/-- The embedding `K[[x]] → K((x))` of a polynomial combination of power series. -/
theorem ofPowerSeries_sum_coe_mul {ι : Type*} (s : Finset ι) (p : ι → K[X]) (v : ι → K⟦X⟧) :
    HahnSeries.ofPowerSeries ℤ K (∑ i ∈ s, (p i : K⟦X⟧) * v i) =
      ∑ i ∈ s, (algebraMap K[X] (RatFunc K) (p i)) • HahnSeries.ofPowerSeries ℤ K (v i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => ofPowerSeries_coe_mul _ _

/-- **Proposition 6.4.1.** For `u ∈ K[[x]]` the following are equivalent:
(i) `dim_{K(x)} (K(x)u + K(x)u' + K(x)u'' + ⋯) < ∞`;
(ii) there are `p₀, …, p_d ∈ K[x]`, `p_d ≠ 0`, with `p_d u⁽ᵈ⁾ + ⋯ + p₁u' + p₀u = 0` (6.31);
(iii) there are `q₀, …, q_m, q ∈ K[x]`, `q_m ≠ 0`, with `q_m u⁽ᵐ⁾ + ⋯ + q₁u' + q₀u = q` (6.32). -/
@[enumerative_combinatorics "prop_6_4_1"]
theorem tfae_isDFinite (u : K⟦X⟧) : List.TFAE
    [ FiniteDimensional (RatFunc K) (derivSpan u),
      ∃ (d : ℕ) (p : Fin (d + 1) → K[X]), p (Fin.last d) ≠ 0 ∧
        ∑ i, (p i : K⟦X⟧) * (d⁄dX K)^[i] u = 0,
      ∃ (m : ℕ) (q : Fin (m + 1) → K[X]) (r : K[X]), q (Fin.last m) ≠ 0 ∧
        ∑ i, (q i : K⟦X⟧) * (d⁄dX K)^[i] u = (r : K⟦X⟧) ] := by
  tfae_have 1 → 2 := by
    intro hfin
    classical
    set d := Module.finrank (RatFunc K) (derivSpan u)
    let v : Fin (d + 1) → derivSpan u := fun i =>
      ⟨HahnSeries.ofPowerSeries ℤ K ((d⁄dX K)^[i] u), Submodule.subset_span ⟨i, rfl⟩⟩
    have hv : ¬LinearIndependent (RatFunc K) v := fun hli => by
      have := hli.fintype_card_le_finrank
      simp at this
      omega
    obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hv
    have hg' : ∑ i, g i • HahnSeries.ofPowerSeries ℤ K ((d⁄dX K)^[i] u) = 0 := by
      have := congrArg Subtype.val hg
      simpa [v] using this
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors K[X])
      (Finset.univ : Finset (Fin (d + 1))) g
    choose a ha using fun i => hb i (Finset.mem_univ i)
    have hbne : algebraMap K[X] (RatFunc K) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr
        (nonZeroDivisors.coe_ne_zero b)
    have ha' : ∀ i, algebraMap K[X] (RatFunc K) (a i) = algebraMap K[X] (RatFunc K) b * g i :=
      fun i => by rw [ha i, Algebra.smul_def]
    have hrel : ∑ i, (a i : K⟦X⟧) * (d⁄dX K)^[i] u = 0 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [ofPowerSeries_sum_coe_mul, map_zero]
      simp only [ha', mul_smul, ← Finset.smul_sum, hg', smul_zero]
    have hai₀ : a i₀ ≠ 0 := fun h0 => by
      have := ha' i₀
      rw [h0, map_zero] at this
      exact hi₀ ((mul_eq_zero.mp this.symm).resolve_left hbne)
    obtain ⟨m, -, c, -, hcm, hsum⟩ :=
      exists_sum_range_of_sum_fin u d a (Function.ne_iff.mpr ⟨i₀, hai₀⟩) _ hrel
    obtain ⟨s, hs, hssum⟩ := exists_sum_fin_of_sum_range u m c hcm _ hsum
    exact ⟨m, s, hs, hssum⟩
  tfae_have 2 → 3 := fun ⟨d, p, hp, h⟩ => ⟨d, p, 0, hp, by rw [h, Polynomial.coe_zero]⟩
  tfae_have 3 → 2 := by
    rintro ⟨m, q, r, hq, h⟩
    obtain ⟨m', -, c, hc0, hcm, hsum⟩ :=
      exists_sum_range_of_sum_fin u m q (Function.ne_iff.mpr ⟨_, hq⟩) _ h
    obtain ⟨c', -, hc'top, hc'sum⟩ :=
      exists_sum_range_iterate_derivative_eq_iterate u c m' hc0 _ hsum (r.natDegree + 1)
    rw [iterate_derivative_coe_polynomial,
      Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _), Polynomial.coe_zero]
      at hc'sum
    obtain ⟨s, hs, hssum⟩ :=
      exists_sum_fin_of_sum_range u _ c' (hc'top ▸ hcm) _ hc'sum
    exact ⟨_, s, hs, hssum⟩
  tfae_have 2 → 1 := by
    rintro ⟨d, p, hp, h⟩
    obtain ⟨m, -, c, hc0, hcm, hsum⟩ :=
      exists_sum_range_of_sum_fin u d p (Function.ne_iff.mpr ⟨_, hp⟩) _ h
    set W : Submodule (RatFunc K) (LaurentSeries K) :=
      Submodule.span (RatFunc K)
        (Set.range fun i : Fin m => HahnSeries.ofPowerSeries ℤ K ((d⁄dX K)^[i] u))
    have hmem : ∀ j, HahnSeries.ofPowerSeries ℤ K ((d⁄dX K)^[j] u) ∈ W := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        by_cases hj : j < m
        · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
        obtain ⟨c', -, hc'top, hc'sum⟩ :=
          exists_sum_range_iterate_derivative_eq_iterate u c m hc0 _ hsum k
        rw [iterate_map_zero, Finset.sum_range_succ] at hc'sum
        have hL := congrArg (HahnSeries.ofPowerSeries ℤ K) hc'sum
        rw [map_add, ofPowerSeries_sum_coe_mul, ofPowerSeries_coe_mul, map_zero,
          add_eq_zero_iff_neg_eq, hc'top] at hL
        have hne : algebraMap K[X] (RatFunc K) (c m) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hcm
        rw [← W.smul_mem_iff hne, ← hL]
        exact W.neg_mem (W.sum_mem fun i hi => W.smul_mem _ (ih i (Finset.mem_range.mp hi)))
    have hle : derivSpan u ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
    have : FiniteDimensional (RatFunc K) W := FiniteDimensional.span_of_finite _
      (Set.finite_range _)
    exact Submodule.finiteDimensional_of_le hle
  tfae_finish

/-- In characteristic `p`, every function `f : ℕ → K` is P-recursive (`P₀(n) = nᵖ - n` vanishes
at every `n ∈ ℕ`). -/
@[enumerative_combinatorics "lem_6_4_p188_isPRecursive_charP"]
theorem isPRecursive_of_charP (p : ℕ) [Fact p.Prime] [CharP K p] (f : ℕ → K) :
    IsPRecursive f :=
  ⟨0, fun _ => Polynomial.X ^ p - Polynomial.X,
    FiniteField.X_pow_card_sub_X_ne_zero K (Fact.out : p.Prime).one_lt,
    fun n => by simp [← frobenius_def (R := K) p (n : K), map_natCast]⟩

/-- A recurrence `∑_{i ≤ N} Pᵢ(n) f(n + i) = 0` for all `n ∈ ℕ` with polynomial coefficients,
not all `Pᵢ = 0`, makes `f` P-recursive (used in the proof of Proposition 6.4.3). -/
@[enumerative_combinatorics "lem_6_4_p188_isPRecursive_of_relation"]
theorem IsPRecursive.of_exists_ne_zero (f : ℕ → K) {N : ℕ} (P : Fin (N + 1) → K[X])
    (hP : ∃ i, P i ≠ 0) (h : ∀ n : ℕ, ∑ i, (P i).eval (n : K) * f (n + i) = 0) :
    IsPRecursive f := by
  obtain ⟨m, s, hs, hsum⟩ := exists_fin_last_ne_zero_sum_eq P hP
    (fun (a : K[X]) (i : ℕ) (n : ℕ) => a.eval (n : K) * f (n + i)) fun i => by
      funext n; simp
  refine ⟨m, s, hs, fun n => ?_⟩
  have := congrFun hsum n
  simp only [Finset.sum_apply] at this
  rw [this, h]

/-- The coefficient of `xⁿ` in `(∑ f(m)xᵐ)⁽ʲ⁾` is `(n + j)_j f(n + j)`. -/
theorem coeff_iterate_derivative_mk (f : ℕ → K) (j n : ℕ) :
    PowerSeries.coeff n ((d⁄dX K)^[j] (PowerSeries.mk f)) =
      ((n + j).descFactorial j : K) * f (n + j) := by
  rw [PowerSeries.coeff_iterate_derivative, PowerSeries.coeff_mk,
    ← Nat.add_descFactorial_eq_ascFactorial', Nat.add_right_comm, Nat.add_sub_cancel]

/-- The value at `n ∈ ℕ` of the shifted falling factorial `(x + c)_j` is `(n + c)_j`. -/
theorem eval_descPochhammer_comp_X_add_C (j c n : ℕ) :
    ((descPochhammer K j).comp (Polynomial.X + Polynomial.C (c : K))).eval (n : K) =
      ((n + c).descFactorial j : K) := by
  rw [eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add, descPochhammer_eval_eq_descFactorial]

/-- The shifted falling factorial `(x + a)_j` has degree `j`. -/
theorem natDegree_descPochhammer_comp_X_add_C (j : ℕ) (a : K) :
    ((descPochhammer K j).comp (Polynomial.X + Polynomial.C a)).natDegree = j := by
  rw [natDegree_comp, descPochhammer_natDegree, natDegree_X_add_C, mul_one]

/-- A polynomial of degree at most `s` is a linear combination of the shifted falling
factorials `(x + a)_j`, `j ≤ s`. -/
theorem exists_eq_sum_C_mul_descPochhammer_comp (a : K) (s : ℕ) (P : K[X])
    (hP : P.natDegree ≤ s) :
    ∃ b : ℕ → K, P = ∑ j ∈ Finset.range (s + 1),
      Polynomial.C (b j) * (descPochhammer K j).comp (Polynomial.X + Polynomial.C a) := by
  induction s generalizing P with
  | zero =>
    refine ⟨fun _ => P.coeff 0, ?_⟩
    rw [Finset.sum_range_one, descPochhammer_zero, one_comp, mul_one]
    exact eq_C_of_natDegree_le_zero hP
  | succ s ih =>
    set M := (descPochhammer K (s + 1)).comp (Polynomial.X + Polynomial.C a)
    have hM := (monic_descPochhammer K (s + 1)).comp_X_add_C a
    have hMd := natDegree_descPochhammer_comp_X_add_C (s + 1) a
    obtain ⟨b, hb⟩ := ih (P - Polynomial.C (P.coeff (s + 1)) * M) (by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_sub, Polynomial.coeff_C_mul]
      rcases (Nat.succ_le_of_lt hN).eq_or_lt with h | h
      · subst h
        have : M.coeff (s + 1) = 1 := by rw [← hMd]; exact hM
        rw [this, mul_one, sub_self]
      · have h1 : P.coeff N = 0 := coeff_eq_zero_of_natDegree_lt (hP.trans_lt h)
        have h2 : M.coeff N = 0 := coeff_eq_zero_of_natDegree_lt (hMd ▸ h)
        rw [h1, h2, mul_zero, sub_zero])
    refine ⟨Function.update b (s + 1) (P.coeff (s + 1)), ?_⟩
    rw [Finset.sum_range_succ, Function.update_self]
    rw [Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (by simp at hj; omega)]]
    rw [← hb]
    ring

/-- The coefficient of `x^{n + s}` in `φ v`, for a polynomial `φ` of degree at most `s`. -/
theorem coeff_add_coe_mul_eq_sum (φ : K[X]) {s : ℕ} (hφ : φ.natDegree ≤ s) (v : K⟦X⟧)
    (n : ℕ) :
    PowerSeries.coeff (n + s) ((φ : K⟦X⟧) * v) =
      ∑ j ∈ Finset.range (s + 1), φ.coeff j * PowerSeries.coeff (n + (s - j)) v := by
  conv_lhs => rw [as_sum_range' φ (s + 1) (by omega)]
  rw [← coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ s := by simp at hj; omega
  rw [coeToPowerSeries.ringHom_apply, ← C_mul_X_pow_eq_monomial, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
    mul_assoc, PowerSeries.coeff_C_mul, show n + s = n + (s - j) + j by omega,
    PowerSeries.coeff_X_pow_mul]

/-- The coefficient of `x^N` in `(∑ᵢ cᵢ x^{kᵢ}) v` is `∑ᵢ cᵢ [x^N](x^{kᵢ} v)`. -/
theorem coeff_coe_sum_C_mul_X_pow_mul {ι : Type*} (t : Finset ι) (c : ι → K) (k : ι → ℕ)
    (v : K⟦X⟧) (N : ℕ) :
    PowerSeries.coeff N
        (((∑ i ∈ t, Polynomial.C (c i) * Polynomial.X ^ k i : K[X]) : K⟦X⟧) * v) =
      ∑ i ∈ t, c i * PowerSeries.coeff N (PowerSeries.X ^ k i * v) := by
  rw [← coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
    Polynomial.coe_X, mul_assoc, PowerSeries.coeff_C_mul]

/-- **Proposition 6.4.3** (`⇒`). If `∑ f(n)xⁿ` is D-finite, then `f` is P-recursive. -/
theorem isPRecursive_of_isDFinite_mk {f : ℕ → K} (hf : IsDFinite (PowerSeries.mk f)) :
    IsPRecursive f := by
  obtain ⟨d, p, hpd, hsum⟩ := hf
  obtain ⟨s, hs⟩ := Finite.exists_le fun i => (p i).natDegree
  let R : ℕ → K[X] := fun r => ∑ i : Fin (d + 1), ∑ j ∈ Finset.range (s + 1),
    if s - j + i = r then
      Polynomial.C ((p i).coeff j) *
        (descPochhammer K i).comp (Polynomial.X + Polynomial.C (r : K))
    else 0
  refine IsPRecursive.of_exists_ne_zero f (N := s + d) (fun r => R r) ?_ ?_
  · set j₀ := (p (Fin.last d)).natDegree
    have hj₀ : j₀ ≤ s := hs _
    have hc : (p (Fin.last d)).coeff j₀ ≠ 0 := by
      rw [← leadingCoeff]; exact leadingCoeff_ne_zero.mpr hpd
    refine ⟨⟨s - j₀ + d, by omega⟩, fun h => hc ?_⟩
    have h' := congrArg (Polynomial.coeff · d) h
    simp only [R, finsetSum_coeff, apply_ite (Polynomial.coeff · d), Polynomial.coeff_C_mul,
      coeff_zero] at h'
    rw [← h', Finset.sum_eq_single (Fin.last d)]
    · rw [Finset.sum_eq_single j₀, if_pos (by simp)]
      · have : ((descPochhammer K d).comp
            (Polynomial.X + Polynomial.C (((s - j₀ + d : ℕ)) : K))).coeff d = 1 := by
          have h1 := (monic_descPochhammer K d).comp_X_add_C (((s - j₀ + d : ℕ)) : K)
          rwa [Monic, leadingCoeff, natDegree_descPochhammer_comp_X_add_C] at h1
        simp only [Fin.val_last]
        rw [this, mul_one]
      · intro j hj hne
        rw [if_neg]
        simp only [Fin.val_last]
        simp at hj
        omega
      · intro h; simp at h; omega
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs
      · refine mul_eq_zero_of_right _ (coeff_eq_zero_of_natDegree_lt ?_)
        rw [natDegree_descPochhammer_comp_X_add_C]
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
          (fun h => hi (Fin.ext (by simpa using h)))
      · rfl
    · simp
  · intro n
    have h0 := congrArg (PowerSeries.coeff (n + s)) hsum
    rw [map_zero, map_sum] at h0
    rw [← h0, Fin.sum_univ_eq_sum_range (fun r => (R r).eval (n : K) * f (n + r))]
    simp only [R, eval_finsetSum, apply_ite (Polynomial.eval (n : K)), eval_mul, eval_C,
      eval_zero, eval_descPochhammer_comp_X_add_C, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, coeff_add_coe_mul_eq_sum _ (hs i)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_ite_eq, if_pos (by simp at hj ⊢; omega), coeff_iterate_derivative_mk,
      ← add_assoc, mul_assoc]

/-- **Proposition 6.4.3** (`⇐`). If `f` is P-recursive, then `∑ f(n)xⁿ` is D-finite. -/
theorem isDFinite_mk_of_isPRecursive {f : ℕ → K} (hf : IsPRecursive f) :
    IsDFinite (PowerSeries.mk f) := by
  obtain ⟨e, P, hPe, hrec⟩ := hf
  obtain ⟨s, hs⟩ := Finite.exists_le fun i => (P i).natDegree
  choose a ha using fun i : Fin (e + 1) =>
    exists_eq_sum_C_mul_descPochhammer_comp (((i : ℕ)) : K) s (P i) (hs i)
  obtain ⟨j₁, hj₁, haj₁⟩ : ∃ j ∈ Finset.range (s + 1), a (Fin.last e) j ≠ 0 := by
    by_contra! h
    refine hPe ?_
    rw [ha]
    exact Finset.sum_eq_zero fun j hj => by rw [h j hj, map_zero, zero_mul]
  let Q : Fin (s + 1) → K[X] := fun j =>
    ∑ i : Fin (e + 1), Polynomial.C (a i j) * Polynomial.X ^ (e - i + j)
  set w : K⟦X⟧ := ∑ j, (Q j : K⟦X⟧) * (d⁄dX K)^[j] (PowerSeries.mk f) with hw_def
  have key : ∀ (n : ℕ) (i : Fin (e + 1)) (j : ℕ),
      PowerSeries.coeff (n + e)
          (PowerSeries.X ^ (e - i + j) * (d⁄dX K)^[j] (PowerSeries.mk f)) =
        ((n + i).descFactorial j : K) * f (n + i) := by
    intro n i j
    have hi : (i : ℕ) ≤ e := Nat.lt_succ_iff.mp i.isLt
    rcases le_or_gt j (n + i) with h | h
    · rw [show n + e = (n + i - j) + (e - i + j) by omega, PowerSeries.coeff_X_pow_mul,
        coeff_iterate_derivative_mk, Nat.sub_add_cancel h]
    · rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega),
        Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero, zero_mul]
  have hw : ∀ n, PowerSeries.coeff (n + e) w = 0 := by
    intro n
    rw [← hrec n, hw_def, map_sum]
    simp only [Q, coeff_coe_sum_C_mul_X_pow_mul, key]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [ha i]
    rw [eval_finsetSum, Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun j => (Polynomial.C (a i j) *
        (descPochhammer K j).comp (Polynomial.X + Polynomial.C (((i : ℕ)) : K))).eval (n : K) *
          f (n + i))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_descPochhammer_comp_X_add_C, mul_assoc]
  have hwq : ∑ j, (Q j : K⟦X⟧) * (d⁄dX K)^[j] (PowerSeries.mk f) =
      ((PowerSeries.trunc e w : K[X]) : K⟦X⟧) := by
    rw [← hw_def]
    ext N
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with h
    · rfl
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + e := ⟨N - e, by omega⟩
      exact hw n
  have hQ : ∃ j, Q j ≠ 0 := by
    refine ⟨⟨j₁, Finset.mem_range.mp hj₁⟩, fun h => haj₁ ?_⟩
    have h' := congrArg (Polynomial.coeff · j₁) h
    simp only [Q, finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      coeff_zero] at h'
    rw [← h', Finset.sum_eq_single (Fin.last e)]
    · simp
    · intro i _ hi
      rw [if_neg, mul_zero]
      have : (i : ℕ) < e := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
        (fun h => hi (Fin.ext (by simpa using h)))
      omega
    · simp
  obtain ⟨m, q, hq, hsum⟩ :=
    exists_sum_iterate_derivative_eq_of_exists_ne_zero (PowerSeries.mk f) Q _ hQ hwq
  have h21 := (tfae_isDFinite (PowerSeries.mk f)).out 2 1
  exact h21.mp ⟨m, q, PowerSeries.trunc e w, hq, hsum⟩

/-- **Proposition 6.4.3.** The power series `u = ∑_{n ≥ 0} f(n)xⁿ ∈ K[[x]]` is D-finite if and
only if `f` is P-recursive. -/
@[enumerative_combinatorics "prop_6_4_3"]
theorem isDFinite_mk_iff_isPRecursive (f : ℕ → K) :
    IsDFinite (PowerSeries.mk f) ↔ IsPRecursive f :=
  ⟨isPRecursive_of_isDFinite_mk, isDFinite_mk_of_isPRecursive⟩

/-- A relation `∑_{i ≤ e} Pᵢ(n) f(n + i) = 0` with some `Pᵢ ≠ 0` that holds for all `n ≥ N`
makes `f` P-recursive: multiplying it by `n(n - 1)⋯(n - N + 1)` gives one that holds for all
`n`. -/
theorem isPRecursive_of_forall_ge_of_exists_ne_zero (f : ℕ → K) {e N : ℕ}
    (P : Fin (e + 1) → K[X]) (hP : ∃ i, P i ≠ 0)
    (hrec : ∀ n ≥ N, ∑ i, (P i).eval (n : K) * f (n + i) = 0) : IsPRecursive f := by
  set Q : K[X] := ∏ j ∈ Finset.range N, (Polynomial.X - Polynomial.C (j : K))
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => X_sub_C_ne_zero _
  refine IsPRecursive.of_exists_ne_zero f (fun i => Q * P i) (hP.imp fun _ => mul_ne_zero hQ)
    fun n => ?_
  simp only [eval_mul, mul_assoc, ← Finset.mul_sum]
  rcases lt_or_ge n N with hn | hn
  · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp), zero_mul]
  · rw [hrec n hn, mul_zero]

/-- **Proposition 6.4.5.** If `f : ℕ → K` is P-recursive and `g : ℕ → K` satisfies
`f(n) = g(n)` for all `n` sufficiently large, then `g` is P-recursive. -/
@[enumerative_combinatorics "prop_6_4_5"]
theorem IsPRecursive.of_eventuallyEq {f g : ℕ → K} (hf : IsPRecursive f)
    (hfg : ∀ᶠ n in atTop, f n = g n) : IsPRecursive g := by
  obtain ⟨e, P, hP, hrec⟩ := hf
  obtain ⟨M, hM⟩ := eventually_atTop.mp hfg
  refine isPRecursive_of_forall_ge_of_exists_ne_zero g P ⟨_, hP⟩ (N := M) fun n hn => ?_
  rw [← hrec n]
  exact Finset.sum_congr rfl fun i _ => by rw [hM (n + i) (by omega)]

/-- A power series is D-finite iff its derivative span is finite-dimensional over `K(x)`. -/
theorem isDFinite_iff_finiteDimensional_derivSpan (u : K⟦X⟧) :
    IsDFinite u ↔ FiniteDimensional (RatFunc K) (derivSpan u) :=
  ((tfae_isDFinite u).out 0 1).symm

/-- The iterated derivative of a power series is `K`-linear in the series. -/
theorem iterate_derivative_smul_add_smul (i : ℕ) (u v : K⟦X⟧) (α β : K) :
    (d⁄dX K)^[i] (α • u + β • v) = α • (d⁄dX K)^[i] u + β • (d⁄dX K)^[i] v := by
  induction i generalizing u v with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply]
    rw [map_add, Derivation.map_smul, Derivation.map_smul, ih]

/-- The image of `α • w` in `K((x))` is the constant rational function `α` acting on the image
of `w`. -/
theorem ofPowerSeries_smul_eq_algebraMap_smul (α : K) (w : K⟦X⟧) :
    (HahnSeries.ofPowerSeries ℤ K (α • w) : LaurentSeries K) =
      (algebraMap K (RatFunc K) α) • (HahnSeries.ofPowerSeries ℤ K w : LaurentSeries K) := by
  rw [Algebra.smul_def (algebraMap K (RatFunc K) α), PowerSeries.smul_eq_C_mul, map_mul]
  congr 1
  rw [← Polynomial.coe_C, RatFunc.coe_coe, IsScalarTower.algebraMap_apply K K[X] (RatFunc K),
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

/-- **Theorem 6.4.9** (linear combinations). If `u, v ∈ K[[x]]` are D-finite and `α, β ∈ K`,
then `αu + βv` is D-finite. -/
@[enumerative_combinatorics "thm_6_4_9a"]
theorem IsDFinite.smul_add_smul {u v : K⟦X⟧} (hu : IsDFinite u) (hv : IsDFinite v) (α β : K) :
    IsDFinite (α • u + β • v) := by
  rw [isDFinite_iff_finiteDimensional_derivSpan] at hu hv ⊢
  refine Submodule.finiteDimensional_of_le (S₂ := derivSpan u ⊔ derivSpan v) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe]
  rw [iterate_derivative_smul_add_smul, map_add, ofPowerSeries_smul_eq_algebraMap_smul,
    ofPowerSeries_smul_eq_algebraMap_smul]
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- **Theorem 6.4.9** (products). If `u, v ∈ K[[x]]` are D-finite, then `uv` is D-finite. -/
@[enumerative_combinatorics "thm_6_4_9b"]
theorem IsDFinite.mul {u v : K⟦X⟧} (hu : IsDFinite u) (hv : IsDFinite v) : IsDFinite (u * v) := by
  rw [isDFinite_iff_finiteDimensional_derivSpan] at hu hv ⊢
  have hfg : (derivSpan u * derivSpan v).FG :=
    (Submodule.fg_iff_finiteDimensional _).mpr hu |>.mul
      ((Submodule.fg_iff_finiteDimensional _).mpr hv)
  have : FiniteDimensional (RatFunc K) (derivSpan u * derivSpan v) :=
    (Submodule.fg_iff_finiteDimensional _).mp hfg
  refine Submodule.finiteDimensional_of_le (S₂ := derivSpan u * derivSpan v) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨n, rfl⟩
  simp only [SetLike.mem_coe]
  rw [iterate_derivative_mul_powerSeries, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_nsmul, map_mul]
  exact nsmul_mem
    (Submodule.mul_mem_mul (M := derivSpan u) (N := derivSpan v)
      (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨n - k, rfl⟩)) _

/-- If `f, g : ℕ → K` are P-recursive, then so is `f + g` (p. 193, from Proposition 6.4.3 and
Theorem 6.4.9). -/
@[enumerative_combinatorics "lem_6_4_p193_add_isPRecursive"]
theorem IsPRecursive.add {f g : ℕ → K} (hf : IsPRecursive f) (hg : IsPRecursive g) :
    IsPRecursive (f + g) := by
  rw [← isDFinite_mk_iff_isPRecursive] at hf hg ⊢
  have h : PowerSeries.mk (f + g) = (1 : K) • PowerSeries.mk f + (1 : K) • PowerSeries.mk g := by
    ext n
    simp
  rw [h]
  exact hf.smul_add_smul hg 1 1

/-! ### Witnesses: the hypotheses of these results can hold -/

/-- The series `0` is D-finite (`p₀ = 1`). -/
@[enumerative_combinatorics "lem_6_4_p187_dfinite_witness"]
theorem isDFinite_zero : IsDFinite (0 : K⟦X⟧) :=
  ⟨0, fun _ => 1, one_ne_zero, by simp⟩

/-- The function `0` is P-recursive (`P₀ = 1`). -/
@[enumerative_combinatorics "lem_6_4_p188_precursive_witness"]
theorem isPRecursive_zero : IsPRecursive (0 : ℕ → K) :=
  ⟨0, fun _ => 1, one_ne_zero, fun n => by simp⟩

end EnumerativeCombinatorics
