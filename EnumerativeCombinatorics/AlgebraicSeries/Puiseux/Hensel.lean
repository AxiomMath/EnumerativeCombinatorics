/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.Basic

/-!
# Hensel's lemma for factorizations over `K[[x]]`

A monic polynomial over `K[[x]]` whose reduction modulo `x` factors into coprime monic factors
factors over `K[[x]]` with the same reductions (the first step of the Newton-Puiseux proof of
Theorem 6.1.5 of Stanley, *Enumerative Combinatorics* Vol. 2, p. 162).

Writing `P = ∑ₖ xᵏ Pₖ` with `Pₖ ∈ K[y]`, we look for `g = ∑ₖ xᵏ gₖ` and `h = ∑ₖ xᵏ hₖ` with
`g₀`, `h₀` the given factors and `deg gₖ < deg g₀`, `deg hₖ < deg h₀` for `k ≥ 1`. Comparing
coefficients of `xᵏ` in `g h = P` gives `g₀ hₖ + h₀ gₖ = Pₖ - ∑_{0 < i < k} gᵢ h_{k-i}`, whose
right side has degree `< deg g₀ + deg h₀`; coprimality of `g₀`, `h₀` solves this equation with
the degree bounds, and the `gₖ`, `hₖ` are defined by recursion on `k`.

## Main definitions

* `EnumerativeCombinatorics.coeffSlice`: the polynomial `Pₖ ∈ R[y]` of coefficients of
  `xᵏ` of `P ∈ R[[x]][y]`.
* `EnumerativeCombinatorics.ofSlices`: the polynomial of `R[[x]][y]` with given slices.

## Main results

* `EnumerativeCombinatorics.coeffSlice_mul`: the slices of a product are the
  convolution of the slices.
* `EnumerativeCombinatorics.exists_monic_mul_eq_of_map_constantCoeff_eq_mul`: Hensel's
  lemma for coprime monic factorizations over `K[[x]]`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

/-! ### Slices of polynomials over power series -/

section Slice

variable {R : Type*} [CommSemiring R]

/-- The `m`-th slice of `f ∈ R[[x]][y]`: the polynomial `∑ᵢ [xᵐ] (fᵢ) yⁱ ∈ R[y]` collecting the
coefficients of `xᵐ` in the coefficients `fᵢ` of `f`. -/
noncomputable def coeffSlice (m : ℕ) (f : R⟦X⟧[X]) : R[X] :=
  ∑ i ∈ f.support, monomial i (PowerSeries.coeff m (f.coeff i))

/-- The `i`-th coefficient of the `m`-th slice of `f` is `[xᵐ] fᵢ`. -/
@[simp]
theorem coeff_coeffSlice (m i : ℕ) (f : R⟦X⟧[X]) :
    (coeffSlice m f).coeff i = PowerSeries.coeff m (f.coeff i) := by
  simp only [coeffSlice, finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff, ne_eq]
  split_ifs with h
  · simp
  · rw [mem_support_iff, not_not] at h
    simp [h]

/-- The `0`-th slice is the reduction modulo `x`. -/
theorem coeffSlice_zero (f : R⟦X⟧[X]) :
    coeffSlice 0 f = f.map (PowerSeries.constantCoeff (R := R)) := by
  ext i
  simp [Polynomial.coeff_map]

/-- The slices of a product are the convolution of the slices. -/
theorem coeffSlice_mul (m : ℕ) (f g : R⟦X⟧[X]) :
    coeffSlice m (f * g) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, coeffSlice p.1 f * coeffSlice p.2 g := by
  ext i
  simp only [coeff_coeffSlice, Polynomial.coeff_mul, map_sum, PowerSeries.coeff_mul,
    finsetSum_coeff]
  exact Finset.sum_comm

/-- An element of `R[[x]][y]` is determined by its slices. -/
theorem eq_of_coeffSlice_eq {f g : R⟦X⟧[X]} (h : ∀ m, coeffSlice m f = coeffSlice m g) :
    f = g := by
  ext i m
  simpa using congrArg (fun p => p.coeff i) (h m)

/-- The polynomial of `R[[x]][y]` whose `m`-th slice is `s m`, for slices of degree `≤ d`. -/
noncomputable def ofSlices (d : ℕ) (s : ℕ → R[X]) : R⟦X⟧[X] :=
  ∑ i ∈ Finset.range (d + 1), monomial i (PowerSeries.mk fun m => (s m).coeff i)

/-- For slices of degree `≤ d`, the `i`-th coefficient of `ofSlices d s` is the power series
`∑ₘ ((s m).coeff i) xᵐ`. -/
theorem coeff_ofSlices {d : ℕ} {s : ℕ → R[X]} (hs : ∀ m, (s m).natDegree ≤ d) (i : ℕ) :
    (ofSlices d s).coeff i = PowerSeries.mk fun m => (s m).coeff i := by
  simp only [ofSlices, finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with h
  · rfl
  · ext m
    simp only [map_zero, PowerSeries.coeff_mk]
    exact (coeff_eq_zero_of_natDegree_lt (by have := hs m; omega)).symm

/-- For slices of degree `≤ d`, the `m`-th slice of `ofSlices d s` is `s m`. -/
@[simp]
theorem coeffSlice_ofSlices {d : ℕ} {s : ℕ → R[X]} (hs : ∀ m, (s m).natDegree ≤ d) (m : ℕ) :
    coeffSlice m (ofSlices d s) = s m := by
  ext i
  simp [coeff_ofSlices hs]

/-- For slices of degree `≤ d` whose coefficient of `yᵈ` is `1` for the `0`-th slice and `0` for
the others, `ofSlices d s` is monic. -/
theorem monic_ofSlices {d : ℕ} {s : ℕ → R[X]} (hs : ∀ m, (s m).natDegree ≤ d)
    (h0 : (s 0).coeff d = 1) (hpos : ∀ m, 0 < m → (s m).coeff d = 0) : (ofSlices d s).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one d ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_ofSlices hs]
    ext m
    simp only [PowerSeries.coeff_mk, map_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hs m) (by exact_mod_cast hN))
  · rw [coeff_ofSlices hs]
    ext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [h0]
    · simp [hpos m hm, PowerSeries.coeff_one, hm.ne']

end Slice

/-! ### The lifting step -/

section Field

variable {K : Type*} [Field K]

/-- The explicit solution `(u, v)` of `g₀ v + h₀ u = R` from a Bézout identity
`a g₀ + b h₀ = 1`, with `v` reduced modulo `h₀`. -/
noncomputable def henselSolve (a b g₀ h₀ R : K[X]) : K[X] × K[X] :=
  (b * R + g₀ * ((a * R) /ₘ h₀), (a * R) %ₘ h₀)

/-- If `g₀` is monic and `deg v < e`, then `deg (g₀ v) < deg g₀ + e`. -/
theorem degree_lt_add_of_monic_mul {g₀ v : K[X]} {e : ℕ} (hg₀ : g₀.Monic) (hv : v.degree < e) :
    (g₀ * v).degree < (g₀.natDegree + e : ℕ) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  rw [degree_mul, degree_eq_natDegree hg₀.ne_zero, degree_eq_natDegree hv0] at *
  norm_cast at *
  omega

/-- If `g₀`, `h₀` are monic, `a g₀ + b h₀ = 1` and `deg R < deg g₀ + deg h₀`, then
`(u, v) = henselSolve a b g₀ h₀ R` satisfies `deg u < deg g₀`, `deg v < deg h₀` and
`g₀ v + h₀ u = R`. -/
theorem henselSolve_spec {a b g₀ h₀ R : K[X]} (hg₀ : g₀.Monic) (hh₀ : h₀.Monic)
    (hab : a * g₀ + b * h₀ = 1) (hR : R.degree < (g₀.natDegree + h₀.natDegree : ℕ)) :
    (henselSolve a b g₀ h₀ R).1.degree < g₀.natDegree ∧
      (henselSolve a b g₀ h₀ R).2.degree < h₀.natDegree ∧
        g₀ * (henselSolve a b g₀ h₀ R).2 + h₀ * (henselSolve a b g₀ h₀ R).1 = R := by
  simp only [henselSolve]
  set q := (a * R) /ₘ h₀
  set v := (a * R) %ₘ h₀
  have hdiv : v + h₀ * q = a * R := modByMonic_add_div _ h₀
  have heq : g₀ * v + h₀ * (b * R + g₀ * q) = R := by
    linear_combination g₀ * hdiv + R * hab
  have hv : v.degree < h₀.natDegree :=
    (degree_modByMonic_lt _ hh₀).trans_eq (degree_eq_natDegree hh₀.ne_zero)
  refine ⟨?_, hv, heq⟩
  have h1 : (h₀ * (b * R + g₀ * q)).degree < (g₀.natDegree + h₀.natDegree : ℕ) := by
    have : h₀ * (b * R + g₀ * q) = R - g₀ * v := by linear_combination heq
    rw [this]
    exact (degree_sub_le _ _).trans_lt (max_lt hR (degree_lt_add_of_monic_mul hg₀ hv))
  set u := b * R + g₀ * q
  rcases eq_or_ne u 0 with hu0 | hu0
  · rw [hu0]; simp
  rw [degree_mul, degree_eq_natDegree hh₀.ne_zero, degree_eq_natDegree hu0] at h1
  rw [degree_eq_natDegree hu0]
  norm_cast at *
  omega

variable (a b g₀ h₀ : K[X]) (S : ℕ → K[X])

/-- The right side `S (k + 1) - ∑_{0 < i ≤ k} gᵢ h_{k + 1 - i}` of the `(k + 1)`-st lifting
equation, for a sequence `F i = (gᵢ, hᵢ)`. -/
noncomputable def henselRest (F : ℕ → K[X] × K[X]) (k : ℕ) : K[X] :=
  S (k + 1) - ∑ i ∈ Finset.range k, (F (i + 1)).1 * (F (k - i)).2

/-- The first `k + 1` terms of the lifting sequence (and `0` beyond). -/
noncomputable def henselSeq : ℕ → ℕ → K[X] × K[X]
  | 0 => Pi.single 0 (g₀, h₀)
  | k + 1 => Function.update (henselSeq k) (k + 1)
      (henselSolve a b g₀ h₀ (henselRest S (henselSeq k) k))

/-- The lifting sequence `(gₖ, hₖ)`. -/
noncomputable def henselLift (m : ℕ) : K[X] × K[X] := henselSeq a b g₀ h₀ S m m

/-- For `i ≤ k`, the `i`-th term of `henselSeq a b g₀ h₀ S k` is `henselLift a b g₀ h₀ S i`. -/
theorem henselSeq_of_le {i k : ℕ} (h : i ≤ k) :
    henselSeq a b g₀ h₀ S k i = henselLift a b g₀ h₀ S i := by
  induction k with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rfl
    · rw [henselSeq, Function.update_of_ne (by omega), ih (by omega)]

/-- The `0`-th term of the lifting sequence is `(g₀, h₀)`. -/
@[simp]
theorem henselLift_zero : henselLift a b g₀ h₀ S 0 = (g₀, h₀) := by
  rw [henselLift, henselSeq]
  exact Pi.single_eq_same _ _

/-- The `(k + 1)`-st term of the lifting sequence is the solution `henselSolve a b g₀ h₀` of the
lifting equation with right side `henselRest S (henselLift a b g₀ h₀ S) k`. -/
theorem henselLift_succ (k : ℕ) :
    henselLift a b g₀ h₀ S (k + 1) =
      henselSolve a b g₀ h₀ (henselRest S (henselLift a b g₀ h₀ S) k) := by
  rw [henselLift, henselSeq, Function.update_self]
  congr 1
  unfold henselRest
  refine congrArg (S (k + 1) - ·) (Finset.sum_congr rfl fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [henselSeq_of_le _ _ _ _ _ (by omega), henselSeq_of_le _ _ _ _ _ (by omega)]

/-- If `g₀`, `h₀` are monic, `a g₀ + b h₀ = 1` and `deg S (k + 1) < deg g₀ + deg h₀` for all
`k`, then `(gₖ₊₁, hₖ₊₁) = henselLift a b g₀ h₀ S (k + 1)` satisfies `deg gₖ₊₁ < deg g₀`,
`deg hₖ₊₁ < deg h₀` and `g₀ hₖ₊₁ + h₀ gₖ₊₁ = henselRest S (henselLift a b g₀ h₀ S) k`. -/
theorem henselLift_spec (hg₀ : g₀.Monic) (hh₀ : h₀.Monic) (hab : a * g₀ + b * h₀ = 1)
    (hS : ∀ k, (S (k + 1)).degree < (g₀.natDegree + h₀.natDegree : ℕ)) (k : ℕ) :
    (henselLift a b g₀ h₀ S (k + 1)).1.degree < g₀.natDegree ∧
      (henselLift a b g₀ h₀ S (k + 1)).2.degree < h₀.natDegree ∧
        g₀ * (henselLift a b g₀ h₀ S (k + 1)).2 + h₀ * (henselLift a b g₀ h₀ S (k + 1)).1 =
          henselRest S (henselLift a b g₀ h₀ S) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [henselLift_succ]
    refine henselSolve_spec hg₀ hh₀ hab ?_
    rw [← mem_degreeLT]
    refine Submodule.sub_mem _ (mem_degreeLT.mpr (hS k)) (Submodule.sum_mem _ fun i hi => ?_)
    rw [Finset.mem_range] at hi
    obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
    rw [mem_degreeLT, hj]
    calc ((henselLift a b g₀ h₀ S (i + 1)).1 * (henselLift a b g₀ h₀ S (j + 1)).2).degree
        ≤ (henselLift a b g₀ h₀ S (i + 1)).1.degree +
            (henselLift a b g₀ h₀ S (j + 1)).2.degree := degree_mul_le _ _
      _ < (g₀.natDegree + h₀.natDegree : ℕ) := by
        have h1 := (ih i hi).1
        have h2 := (ih j (by omega)).2.1
        rcases eq_or_ne (henselLift a b g₀ h₀ S (i + 1)).1 0 with h | h
        · rw [h]; simp
        rcases eq_or_ne (henselLift a b g₀ h₀ S (j + 1)).2 0 with h' | h'
        · rw [h']; simp
        rw [degree_eq_natDegree h, degree_eq_natDegree h'] at *
        norm_cast at *
        omega

end Field

variable (K : Type*) [Field K]

/-- Hensel's lemma for factorizations over `K[[x]]`: if a monic `P ∈ K[[x]][y]` reduces modulo
`x` to a product `g₀ h₀` of coprime monic polynomials of `K[y]`, then `P = g h` with `g`, `h`
monic in `K[[x]][y]` reducing to `g₀`, `h₀`. -/
@[enumerative_combinatorics "lem_6_1_p162_hensel_factorization"]
theorem exists_monic_mul_eq_of_map_constantCoeff_eq_mul {P : K⟦X⟧[X]} (hP : P.Monic)
    {g₀ h₀ : K[X]} (hg₀ : g₀.Monic) (hh₀ : h₀.Monic) (hcop : IsCoprime g₀ h₀)
    (hfac : P.map (PowerSeries.constantCoeff (R := K)) = g₀ * h₀) :
    ∃ g h : K⟦X⟧[X], g.Monic ∧ h.Monic ∧ P = g * h ∧
      g.map (PowerSeries.constantCoeff (R := K)) = g₀ ∧
        h.map (PowerSeries.constantCoeff (R := K)) = h₀ := by
  obtain ⟨a, b, hab⟩ := hcop
  set S : ℕ → K[X] := fun m => coeffSlice m P with hSdef
  have hdeg : P.natDegree = g₀.natDegree + h₀.natDegree := by
    rw [← hP.natDegree_map (PowerSeries.constantCoeff (R := K)), hfac, hg₀.natDegree_mul hh₀]
  have hS : ∀ k, (S (k + 1)).degree < (g₀.natDegree + h₀.natDegree : ℕ) := by
    intro k
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    simp only [hSdef, coeff_coeffSlice]
    rcases eq_or_lt_of_le hm with h | h
    · rw [← h, ← hdeg, hP.coeff_natDegree, PowerSeries.coeff_one]
      simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have spec := henselLift_spec a b g₀ h₀ S hg₀ hh₀ hab hS
  set L := henselLift a b g₀ h₀ S with hL
  have hgs : ∀ m, (L m).1.natDegree ≤ g₀.natDegree := by
    rintro (_ | k)
    · simp [hL]
    · exact natDegree_le_iff_degree_le.mpr (spec k).1.le
  have hhs : ∀ m, (L m).2.natDegree ≤ h₀.natDegree := by
    rintro (_ | k)
    · simp [hL]
    · exact natDegree_le_iff_degree_le.mpr (spec k).2.1.le
  refine ⟨ofSlices g₀.natDegree fun m => (L m).1, ofSlices h₀.natDegree fun m => (L m).2,
    monic_ofSlices hgs (by simp [hL, hg₀.coeff_natDegree]) ?_,
    monic_ofSlices hhs (by simp [hL, hh₀.coeff_natDegree]) ?_, ?_, ?_, ?_⟩
  · rintro (_ | k) hk
    · omega
    · exact coeff_eq_zero_of_degree_lt (spec k).1
  · rintro (_ | k) hk
    · omega
    · exact coeff_eq_zero_of_degree_lt (spec k).2.1
  · refine eq_of_coeffSlice_eq fun m => ?_
    rw [coeffSlice_mul]
    simp only [coeffSlice_ofSlices hgs, coeffSlice_ofSlices hhs]
    rcases m with _ | k
    · simp [hL, coeffSlice_zero, hfac]
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_succ']
      have e := (spec k).2.2
      simp only [henselRest] at e
      simp only [Nat.sub_self, Nat.sub_zero, Nat.add_sub_add_right, hL, henselLift_zero]
      change S (k + 1) = _
      linear_combination -e
  · rw [← coeffSlice_zero, coeffSlice_ofSlices hgs]
    simp [hL]
  · rw [← coeffSlice_zero, coeffSlice_ofSlices hhs]
    simp [hL]

end EnumerativeCombinatorics

/-!
## Linear factors over `K[[x]]` of a polynomial with unramified reduction

The factorization step of the proof of Proposition 6.1.9 of Stanley, *Enumerative Combinatorics*
Vol. 2 (p. 165, `EnumerativeCombinatorics.exists_eq_powerSeriesToPuiseux_of_mem_roots`): let `K`
be algebraically closed and `P ∈ K[[x]][y]` monic, with reduction `P(0, y)` having `d` distinct
roots `a₁, …, a_d` in `K`. Hensel's lemma, applied repeatedly to the coprime factorizations
`(y - a₁) ∏_{i ≥ 2} (y - aᵢ)`, factors `P` over `K[[x]]` as `∏ᵢ (y - fᵢ)` with `fᵢ(0) = aᵢ`.

## Main results

* `EnumerativeCombinatorics.exists_eq_prod_X_sub_C_of_nodup_roots`: a monic
  polynomial over `K[[x]]` whose reduction modulo `x` has distinct roots is a product of linear
  factors `y - f` with `f ∈ K[[x]]`.

## References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][stanley1999]
-/

namespace EnumerativeCombinatorics

open Polynomial

open scoped PowerSeries

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- A monic polynomial over `K[[x]]` (`K` algebraically closed) whose reduction modulo `x` has
distinct roots in `K` is a product of linear factors `y - f` with `f ∈ K[[x]]`. -/
theorem exists_eq_prod_X_sub_C_of_nodup_roots {P : K⟦X⟧[X]} (hP : P.Monic)
    (hroots : (P.map (PowerSeries.constantCoeff (R := K))).roots.Nodup) :
    ∃ s : Multiset K⟦X⟧, P = (s.map fun f => X - C f).prod := by
  induction hn : P.natDegree generalizing P with
  | zero =>
    refine ⟨0, ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero]
    exact Polynomial.eq_one_of_monic_natDegree_zero hP hn
  | succ n ih =>
    set Q := P.map (PowerSeries.constantCoeff (R := K)) with hQ
    have hQdeg : Q.natDegree = n + 1 := by rw [hQ, hP.natDegree_map, hn]
    have hQmonic : Q.Monic := hP.map _
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root Q <| by
      rw [degree_eq_natDegree hQmonic.ne_zero, hQdeg]
      exact_mod_cast n.succ_ne_zero
    set h₀ := Q /ₘ (X - C a) with hh₀
    have hfac : (X - C a) * h₀ = Q := mul_divByMonic_eq_iff_isRoot.2 ha
    have hh₀monic : h₀.Monic := (monic_X_sub_C a).of_mul_monic_left (hfac ▸ hQmonic)
    have hQroots : Q.roots = a ::ₘ h₀.roots := by
      rw [← hfac, roots_mul (hfac.symm ▸ hQmonic.ne_zero), roots_X_sub_C, Multiset.singleton_add]
    rw [hQroots, Multiset.nodup_cons] at hroots
    have hnotroot : ¬ h₀.IsRoot a := fun h =>
      hroots.1 ((mem_roots hh₀monic.ne_zero).2 h)
    have hcop : IsCoprime (X - C a) h₀ :=
      (Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C a)).2
        (fun h => hnotroot (dvd_iff_isRoot.1 h))
    obtain ⟨g, h, hg, hh, hPgh, hgmap, hhmap⟩ :=
      exists_monic_mul_eq_of_map_constantCoeff_eq_mul K hP (monic_X_sub_C a) hh₀monic
        hcop hfac.symm
    have hgdeg : g.natDegree = 1 := by
      rw [← hg.natDegree_map (PowerSeries.constantCoeff (R := K)), hgmap, natDegree_X_sub_C]
    have hhdeg : h.natDegree = n := by
      have := hg.natDegree_mul hh
      rw [← hPgh, hn, hgdeg] at this
      omega
    obtain ⟨s, hs⟩ := ih hh (hhmap ▸ hroots.2) hhdeg
    refine ⟨(-g.coeff 0) ::ₘ s, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, ← hs, hPgh, map_neg, sub_neg_eq_add,
      ← hg.eq_X_add_C hgdeg]

end EnumerativeCombinatorics
