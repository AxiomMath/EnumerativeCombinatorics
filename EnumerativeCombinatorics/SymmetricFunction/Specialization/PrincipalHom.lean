/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Specialization.Basic

/-!
# `ps` is an algebra homomorphism on bounded-degree series

The stable principal specialization `ps(f) = f(1, q, q², …)` (`principalSpecialization`) is
additive, unital and multiplicative on the series of bounded degree (each coefficient is a finite
sum there), so it is an algebra homomorphism `boundedDegree R →ₐ[R] R[[q]]`
(`principalSpecializationHom`).

For `f` of degree at most `N`, an exponent vector `d` of weight `∑ᵢ i dᵢ = k` with `[x^d] f ≠ 0`
has every index of its support at most `k` and every entry at most `N`, so it lies in the box
`∑_{i ≤ k} N • eᵢ`; hence `[q^k] ps(f)` is a sum over a finite set
(`coeff_principalSpecialization_eq_sum`).

## Main results

* `coeff_principalSpecialization_eq_sum`: the coefficients of `ps(f)` as finite sums.
* `principalSpecialization_add`, `principalSpecialization_mul`,
  `principalSpecialization_algebraMap`: `ps` is additive, multiplicative and `R`-linear on
  bounded-degree series.
* `principalSpecializationHom`: `ps` as an algebra homomorphism.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries

variable (R : Type*) [CommRing R]

/-! ### Finiteness of the coefficient sums -/

section Finiteness

variable {R}

/-- An index `i` in the support of `d` is at most the weight `∑ᵢ i dᵢ` of `d`. -/
theorem le_sum_mul_of_mem_support {d : ℕ →₀ ℕ} {i : ℕ} (hi : i ∈ d.support) :
    i ≤ d.sum fun j e => j * e :=
  calc i ≤ i * d i :=
        Nat.le_mul_of_pos_right i (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    _ ≤ ∑ j ∈ d.support, j * d j :=
      Finset.single_le_sum (f := fun j => j * d j) (fun _ _ => Nat.zero_le _) hi

/-- The weight `∑ᵢ i dᵢ` is additive in `d`. -/
theorem sum_mul_add (d e : ℕ →₀ ℕ) :
    ((d + e).sum fun i k => i * k) = (d.sum fun i k => i * k) + e.sum fun i k => i * k :=
  Finsupp.sum_add_index' (fun _ => mul_zero _) fun _ _ _ => mul_add _ _ _

/-- An exponent vector supported below `m`, of degree at most `N`, lies below the box
`∑_{i < m} N • eᵢ`. -/
theorem le_sum_single_of_degree_le {d : ℕ →₀ ℕ} {m N : ℕ} (hs : ∀ i ∈ d.support, i < m)
    (hd : d.degree ≤ N) : d ≤ ∑ i ∈ Finset.range m, Finsupp.single i N := by
  rw [Finsupp.le_def]
  intro i
  rw [Finsupp.finsetSum_apply]
  by_cases hi : i ∈ d.support
  · simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, if_pos (hs i hi)]
    exact (Finsupp.le_degree i d).trans hd
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

/-- On a series of degree at most `N`, the `k`-th coefficient of `ps(f)` is the finite sum of
`[x^d] f` over any finite set of exponent vectors containing those of weight `k` and degree at
most `N`. -/
theorem coeff_principalSpecialization_eq_sum {N : ℕ} {f : MvPowerSeries ℕ R}
    (hf : DegreeLE R N f) (k : ℕ) {s : Finset (ℕ →₀ ℕ)}
    (hs : ∀ d : ℕ →₀ ℕ, (d.sum fun i e => i * e) = k → d.degree ≤ N → d ∈ s) :
    PowerSeries.coeff k (principalSpecialization R f) =
      ∑ d ∈ s, if (d.sum fun i e => i * e) = k then coeff d f else 0 := by
  rw [principalSpecialization, PowerSeries.coeff_mk]
  refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
  rw [Function.mem_support] at hd
  split_ifs at hd with h
  · exact hs d h (not_lt.mp fun h' => hd (hf d h'))
  · exact absurd rfl hd

/-- The box `∑_{i ≤ k} N • eᵢ` contains every exponent vector of weight `k` and degree at
most `N`. -/
theorem mem_Iic_sum_single_of_sum_mul_eq {d : ℕ →₀ ℕ} {k N : ℕ}
    (hk : (d.sum fun i e => i * e) = k) (hd : d.degree ≤ N) :
    d ∈ Finset.Iic (∑ i ∈ Finset.range (k + 1), Finsupp.single i N) :=
  Finset.mem_Iic.mpr <| le_sum_single_of_degree_le
    (fun _ hi => Nat.lt_succ_of_le (hk ▸ le_sum_mul_of_mem_support hi)) hd

/-- A product of series of degrees at most `N` and `M` has degree at most `N + M`. -/
theorem DegreeLE.mul {N M : ℕ} {f g : MvPowerSeries ℕ R} (hf : DegreeLE R N f)
    (hg : DegreeLE R M g) : DegreeLE R (N + M) (f * g) := by
  classical
  intro d hd
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hdeg : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
  by_cases h1 : N < p.1.degree
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

/-- The pairs in `Iic D ×ˢ Iic D` summing to `d ≤ D` form the antidiagonal of `d`. -/
theorem filter_product_Iic_add_eq_antidiagonal {D d : ℕ →₀ ℕ} (hd : d ≤ D) :
    (Finset.Iic D ×ˢ Finset.Iic D).filter (fun p => p.1 + p.2 = d) =
      Finset.HasAntidiagonal.antidiagonal d := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
    Finset.mem_Iic]
  exact ⟨fun h => h.2, fun h => ⟨⟨le_self_add.trans (h ▸ hd), le_add_self.trans (h ▸ hd)⟩, h⟩⟩

end Finiteness

/-- `ps` sends the constant series `r` to the constant power series `r`. -/
theorem principalSpecialization_algebraMap (r : R) :
    principalSpecialization R (algebraMap R (MvPowerSeries ℕ R) r) = PowerSeries.C r := by
  ext k
  rw [principalSpecialization, PowerSeries.coeff_mk, PowerSeries.coeff_C,
    finsum_eq_single _ 0]
  · simp only [Finsupp.sum_zero_index, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, coeff_zero_C]
    split_ifs with h1 h2 h2 <;> first | rfl | omega
  · intro d hd
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_C,
      if_neg hd, ite_self]

/-- `ps(1) = 1`. -/
theorem principalSpecialization_one : principalSpecialization R 1 = 1 := by
  simpa using principalSpecialization_algebraMap R 1

/-- `ps(f + g) = ps(f) + ps(g)` for series `f` and `g` of bounded degree. -/
theorem principalSpecialization_add {f g : MvPowerSeries ℕ R}
    (hf : f ∈ boundedDegree R) (hg : g ∈ boundedDegree R) :
    principalSpecialization R (f + g) =
      principalSpecialization R f + principalSpecialization R g := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  ext k
  have hs : ∀ d : ℕ →₀ ℕ, (d.sum fun i e => i * e) = k → d.degree ≤ max N M →
      d ∈ Finset.Iic (∑ i ∈ Finset.range (k + 1), Finsupp.single i (max N M)) :=
    fun _ => mem_Iic_sum_single_of_sum_mul_eq
  rw [map_add, coeff_principalSpecialization_eq_sum (hN.mono (le_max_left N M)) k hs,
    coeff_principalSpecialization_eq_sum (hM.mono (le_max_right N M)) k hs,
    coeff_principalSpecialization_eq_sum (N := max N M) ?_ k hs, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_add]
    split_ifs <;> simp
  · intro d hd
    rw [map_add, hN.mono (le_max_left N M) d hd, hM.mono (le_max_right N M) d hd, add_zero]

/-- On series of degrees at most `N` and `M`, the `k`-th coefficient of `ps(f g)` is a sum over
pairs in any box `Iic D` containing the exponent vectors of weight at most `k` and degree at most
`N + M`. -/
theorem coeff_principalSpecialization_mul_eq_sum {N M : ℕ} {f g : MvPowerSeries ℕ R}
    (hf : DegreeLE R N f) (hg : DegreeLE R M g) (k : ℕ) {D : ℕ →₀ ℕ}
    (hD : ∀ d : ℕ →₀ ℕ, (d.sum fun i e => i * e) ≤ k → d.degree ≤ N + M → d ≤ D) :
    PowerSeries.coeff k (principalSpecialization R (f * g)) =
      ∑ p ∈ Finset.Iic D ×ˢ Finset.Iic D,
        if ((p.1.sum fun i e => i * e) + p.2.sum fun i e => i * e) = k then
          coeff p.1 f * coeff p.2 g else 0 := by
  classical
  set w : (ℕ →₀ ℕ) → ℕ := fun d => d.sum fun i e => i * e
  have hwadd : ∀ u v : ℕ →₀ ℕ, w (u + v) = w u + w v := sum_mul_add
  let G : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) → R := fun p =>
    if w p.1 + w p.2 = k then coeff p.1 f * coeff p.2 g else 0
  change _ = ∑ p ∈ Finset.Iic D ×ˢ Finset.Iic D, G p
  have hG : ∀ p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ), G p ≠ 0 → p.1 + p.2 ∈ Finset.Iic D := by
    intro p hp
    simp only [G] at hp
    split_ifs at hp with hk
    · have h1 : p.1.degree ≤ N := not_lt.mp fun h => hp (by rw [hf _ h, zero_mul])
      have h2 : p.2.degree ≤ M := not_lt.mp fun h => hp (by rw [hg _ h, mul_zero])
      exact Finset.mem_Iic.mpr (hD _ ((hwadd _ _).trans hk).le
        ((map_add _ _ _).trans_le (add_le_add h1 h2)))
    · exact absurd rfl hp
  rw [coeff_principalSpecialization_eq_sum (hf.mul hg) k
    fun d hk hd => Finset.mem_Iic.mpr (hD d hk.le hd)]
  have h1 : ∀ d ∈ Finset.Iic D, (if w d = k then coeff d (f * g) else 0) =
      ∑ p ∈ Finset.Iic D ×ˢ Finset.Iic D, if p.1 + p.2 = d then G p else 0 := by
    intro d hd
    rw [← Finset.sum_filter, filter_product_Iic_add_eq_antidiagonal (Finset.mem_Iic.mp hd),
      coeff_mul]
    split_ifs with hk
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [G]
      rw [if_pos (by rw [← hk, ← hp, hwadd])]
    · refine (Finset.sum_eq_zero fun p hp => ?_).symm
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [G]
      rw [if_neg (by rwa [← hp, hwadd] at hk)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_ite_eq]
  exact ite_eq_left_iff.mpr fun h => (not_imp_comm.mp (hG p) h).symm

/-- On series of degrees at most `N` and `M`, the `k`-th coefficient of `ps(f) ps(g)` is a sum
over pairs in any finite set containing the exponent vectors of weight at most `k` and degree at
most `N + M`. -/
theorem coeff_mul_principalSpecialization_eq_sum {N M : ℕ} {f g : MvPowerSeries ℕ R}
    (hf : DegreeLE R N f) (hg : DegreeLE R M g) (k : ℕ) {S : Finset (ℕ →₀ ℕ)}
    (hS : ∀ d : ℕ →₀ ℕ, (d.sum fun i e => i * e) ≤ k → d.degree ≤ N + M → d ∈ S) :
    PowerSeries.coeff k (principalSpecialization R f * principalSpecialization R g) =
      ∑ p ∈ S ×ˢ S,
        if ((p.1.sum fun i e => i * e) + p.2.sum fun i e => i * e) = k then
          coeff p.1 f * coeff p.2 g else 0 := by
  classical
  rw [PowerSeries.coeff_mul]
  have h1 : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal k,
      PowerSeries.coeff q.1 (principalSpecialization R f) *
        PowerSeries.coeff q.2 (principalSpecialization R g) =
      ∑ p ∈ S ×ˢ S, if ((p.1.sum fun i e => i * e), p.2.sum fun i e => i * e) = q then
        coeff p.1 f * coeff p.2 g else 0 := by
    intro q hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [coeff_principalSpecialization_eq_sum hf q.1
        fun d hd hd' => hS d (hd.trans_le (by omega)) (hd'.trans (Nat.le_add_right _ _)),
      coeff_principalSpecialization_eq_sum hg q.2
        fun d hd hd' => hS d (hd.trans_le (by omega)) (hd'.trans (Nat.le_add_left _ _)),
      Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [ite_zero_mul_ite_zero]
    exact if_congr (by rw [Prod.ext_iff]) rfl rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.HasAntidiagonal.mem_antidiagonal]

/-- `ps(f g) = ps(f) ps(g)` for series `f` and `g` of bounded degree. -/
theorem principalSpecialization_mul {f g : MvPowerSeries ℕ R}
    (hf : f ∈ boundedDegree R) (hg : g ∈ boundedDegree R) :
    principalSpecialization R (f * g) =
      principalSpecialization R f * principalSpecialization R g := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  ext k
  have hD : ∀ d : ℕ →₀ ℕ, (d.sum fun i e => i * e) ≤ k → d.degree ≤ N + M →
      d ≤ ∑ i ∈ Finset.range (k + 1), Finsupp.single i (N + M) := fun _ hk =>
    le_sum_single_of_degree_le fun _ hi =>
      Nat.lt_succ_of_le ((le_sum_mul_of_mem_support hi).trans hk)
  rw [coeff_principalSpecialization_mul_eq_sum R hN hM k hD,
    coeff_mul_principalSpecialization_eq_sum R hN hM k
      fun d hk hd => Finset.mem_Iic.mpr (hD d hk hd)]

/-- `ps(0) = 0`. -/
theorem principalSpecialization_zero : principalSpecialization R 0 = 0 := by
  simpa using principalSpecialization_algebraMap R 0

/-- `ps` as an algebra homomorphism on the series of bounded degree. -/
noncomputable def principalSpecializationHom : boundedDegree R →ₐ[R] PowerSeries R where
  toFun f := principalSpecialization R f
  map_one' := principalSpecialization_one R
  map_mul' f g := principalSpecialization_mul R f.2 g.2
  map_zero' := principalSpecialization_zero R
  map_add' f g := principalSpecialization_add R f.2 g.2
  commutes' r := principalSpecialization_algebraMap R r

/-- `principalSpecializationHom` evaluates to `ps(f)` on a bounded-degree series `f`. -/
@[simp]
theorem principalSpecializationHom_apply (f : boundedDegree R) :
    principalSpecializationHom R f = principalSpecialization R f :=
  rfl

end EnumerativeCombinatorics
