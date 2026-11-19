/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.ExponentialFormula.PermutationFormula
public import EnumerativeCombinatorics.Permutation.CycleTypeCard

/-!
# The Cauchy kernels as sums over partitions, from their exponential forms

Section 7.7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 300, the proof
of (7.20) and (7.21) in Proposition 7.7.4: if a kernel `G ∈ K = ℚ[[x, y]]` is `exp S` with
`S = ∑_{n ≥ 1} (c(n)/n) p_n(x) p_n(y)`, then `G = ∑_λ z_λ⁻¹ c_λ p_λ(x) p_λ(y)`, where
`c_λ = ∏ c(λ_i)`. Taking `c = 1` gives (7.20) and `c(n) = (-1)^{n-1}` gives (7.21), since
`∏ (-1)^{λ_i - 1} = ε_λ`.

The proof grades `K` by `x`-degree: `Ψ(G) = ∑_d G_{(d)} t^d ∈ K[[t]]` is a ring homomorphism
with `Ψ(S) = ∑_{n ≥ 1} f(n) tⁿ/n`, `f(n) = c(n) p_n(x) p_n(y)`, and `Ψ(exp S) = exp Ψ(S)`
coefficientwise. The exponential formula (Corollary 5.1.9) over `K` computes `exp Ψ(S)` as a sum
over permutations, which grouping by cycle type with (7.18) turns into
`∑_d (∑_{λ ⊢ d} z_λ⁻¹ c_λ p_λ(x) p_λ(y)) t^d`.

## Main results

* `EnumerativeCombinatorics.hasSum_psumPartFun_of_eq_exp`: the general statement.
* `EnumerativeCombinatorics.prod_map_neg_one_pow_succ`: `∏ (-1)^{λ_i - 1} = ε_λ`, in the form
  used for (7.21).

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

/-- The `x`-degree `|α|` of the monomial `x^α y^β`, given by its exponent in `(ℕ ⊕ ℕ) →₀ ℕ`. -/
noncomputable def xDegree : ((ℕ ⊕ ℕ) →₀ ℕ) →+ ℕ := Finsupp.weight (Sum.elim 1 0)

/-- A monomial in the `x`-alphabet alone has `x`-degree its degree. -/
theorem xDegree_mapDomain_inl (y : ℕ →₀ ℕ) : xDegree (y.mapDomain Sum.inl) = y.degree := by
  rw [xDegree, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp),
    Finsupp.degree]
  simp only [Sum.elim_inl, Pi.one_apply, smul_eq_mul, mul_one]
  rfl

/-- A monomial in the `y`-alphabet alone has `x`-degree `0`. -/
theorem xDegree_mapDomain_inr (y : ℕ →₀ ℕ) : xDegree (y.mapDomain Sum.inr) = 0 := by
  rw [xDegree, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp)]
  simp

/-- A product of two series supported in weights `a` and `b` is supported in weight `a + b`. -/
theorem weight_eq_add_of_coeff_mul_ne_zero {σ R : Type*} [CommSemiring R]
    (φ : (σ →₀ ℕ) →+ ℕ) {G H : MvPowerSeries σ R} {a b : ℕ}
    (hG : ∀ e, coeff e G ≠ 0 → φ e = a) (hH : ∀ e, coeff e H ≠ 0 → φ e = b) {e : σ →₀ ℕ}
    (he : coeff e (G * H) ≠ 0) : φ e = a + b := by
  classical
  rw [coeff_mul] at he
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, map_add, hG _ (left_ne_zero_of_mul hne), hH _ (right_ne_zero_of_mul hne)]

/-- `p_n` is homogeneous of degree `n`. -/
theorem degree_eq_of_coeff_psumFun_ne_zero {n : ℕ} {e : ℕ →₀ ℕ} (he : coeff e (psumFun ℚ n) ≠ 0) :
    e.degree = n := by
  classical
  change (if n = 0 then (if e = 0 then (1 : ℚ) else 0) else
    if ∃ i, e = Finsupp.single i n then 1 else 0) ≠ 0 at he
  split_ifs at he with h1 h2 h3
  · simp [h1, h2]
  · exact absurd rfl he
  · obtain ⟨i, rfl⟩ := h3
    simp
  · exact absurd rfl he

/-- `p_λ` is homogeneous of degree `|λ|`. -/
theorem degree_eq_of_coeff_psumPartFun_ne_zero {n : ℕ} (lam : n.Partition) {e : ℕ →₀ ℕ}
    (he : coeff e (psumPartFun ℚ lam) ≠ 0) : e.degree = n := by
  classical
  rw [← lam.parts_sum]
  unfold psumPartFun at he
  revert e
  induction lam.parts using Multiset.induction_on with
  | empty =>
    intro e he
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one] at he
    split_ifs at he with h
    · simp [h]
    · exact absurd rfl he
  | cons a m ih =>
    intro e he
    rw [Multiset.map_cons, Multiset.prod_cons] at he
    rw [Multiset.sum_cons]
    exact weight_eq_add_of_coeff_mul_ne_zero Finsupp.degree
      (fun _ h => degree_eq_of_coeff_psumFun_ne_zero h) (fun _ h => ih h) he

/-- A monomial in the support of a renamed series is the rename of one in the support of the
series. -/
theorem exists_mapDomain_eq_of_coeff_rename_ne_zero (f : ℕ → ℕ ⊕ ℕ) [Filter.TendstoCofinite f]
    {G : MvPowerSeries ℕ ℚ} {e : (ℕ ⊕ ℕ) →₀ ℕ} (he : coeff e (rename f G) ≠ 0) :
    ∃ y, y.mapDomain f = e ∧ coeff y G ≠ 0 := by
  rw [coeff_rename] at he
  obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [Set.Finite.mem_toFinset] at hy
  exact ⟨y, hy, hne⟩

/-- If `G` is homogeneous of degree `d`, then `G(x) H(y)` has `x`-degree `d`. -/
theorem xDegree_eq_of_coeff_xVars_mul_yVars_ne_zero {G H : MvPowerSeries ℕ ℚ} {d : ℕ}
    (hG : ∀ e, coeff e G ≠ 0 → e.degree = d) {e : (ℕ ⊕ ℕ) →₀ ℕ}
    (he : coeff e (xVars ℚ G * yVars ℚ H) ≠ 0) : xDegree e = d := by
  classical
  have := weight_eq_add_of_coeff_mul_ne_zero xDegree (a := d) (b := 0)
    (fun e he => by
      obtain ⟨y, rfl, hy⟩ := exists_mapDomain_eq_of_coeff_rename_ne_zero Sum.inl he
      rw [xDegree_mapDomain_inl, hG y hy])
    (fun e he => by
      obtain ⟨y, rfl, -⟩ := exists_mapDomain_eq_of_coeff_rename_ne_zero Sum.inr he
      rw [xDegree_mapDomain_inr]) he
  simpa using this

/-- The part `G_{(d)}` of `G` of `x`-degree `d`. -/
noncomputable def xPart (d : ℕ) (G : MvPowerSeries (ℕ ⊕ ℕ) ℚ) : MvPowerSeries (ℕ ⊕ ℕ) ℚ :=
  fun e => if xDegree e = d then coeff e G else 0

/-- The coefficients of `G_{(d)}`. -/
theorem coeff_xPart (d : ℕ) (G : MvPowerSeries (ℕ ⊕ ℕ) ℚ) (e : (ℕ ⊕ ℕ) →₀ ℕ) :
    coeff e (xPart d G) = if xDegree e = d then coeff e G else 0 := rfl

/-- The `x`-degree grading `Ψ(G) = ∑_d G_{(d)} t^d`, a ring homomorphism into `K[[t]]`. -/
noncomputable def xGrade :
    MvPowerSeries (ℕ ⊕ ℕ) ℚ →+* PowerSeries (MvPowerSeries (ℕ ⊕ ℕ) ℚ) where
  toFun G := PowerSeries.mk fun d => xPart d G
  map_one' := by
    ext d e
    rw [PowerSeries.coeff_mk, coeff_xPart, PowerSeries.coeff_one]
    by_cases he : e = 0
    · subst he
      simp [eq_comm]
    · have : coeff e (1 : MvPowerSeries (ℕ ⊕ ℕ) ℚ) = 0 := by simp [coeff_one, he]
      split_ifs <;> simp [this]
  map_mul' G H := by
    classical
    ext d e
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, coeff_xPart, coeff_mul]
    simp only [coeff_mul, coeff_xPart, PowerSeries.coeff_mk]
    rw [Finset.sum_comm]
    split_ifs with hd
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [Finset.sum_eq_single (xDegree q.1, xDegree q.2)]
      · simp
      · intro p hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        split_ifs with h1 h2 <;> simp_all [Prod.ext_iff]
      · intro hn
        exact absurd (by rw [Finset.HasAntidiagonal.mem_antidiagonal, ← map_add, hq, hd]) hn
    · refine (Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p hp => ?_).symm
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
      split_ifs with h1 h2
      · exact absurd (by rw [← hq, map_add, h1, h2, hp]) hd
      all_goals simp
  map_zero' := by
    ext d e
    simp [coeff_xPart]
  map_add' G H := by
    ext d e
    simp only [PowerSeries.coeff_mk, map_add, coeff_xPart]
    split_ifs <;> simp

/-- The coefficient of `x^α y^β t^d` in `Ψ(G)`. -/
theorem coeff_coeff_xGrade (G : MvPowerSeries (ℕ ⊕ ℕ) ℚ) (d : ℕ) (e : (ℕ ⊕ ℕ) →₀ ℕ) :
    coeff e (PowerSeries.coeff d (xGrade G)) = if xDegree e = d then coeff e G else 0 := by
  simp [xGrade, coeff_xPart]

open scoped MvPowerSeries.WithPiTopology

/-- `p_n(x) p_n(y)` has `x`-degree `n`. -/
theorem xDegree_eq_of_coeff_psumFun_ne_zero {n : ℕ} {e : (ℕ ⊕ ℕ) →₀ ℕ}
    (he : coeff e (xVars ℚ (psumFun ℚ n) * yVars ℚ (psumFun ℚ n)) ≠ 0) : xDegree e = n :=
  xDegree_eq_of_coeff_xVars_mul_yVars_ne_zero (fun _ h => degree_eq_of_coeff_psumFun_ne_zero h)
    he

/-- `p_λ(x) p_λ(y)` has `x`-degree `|λ|`. -/
theorem xDegree_eq_of_coeff_psumPartFun_ne_zero {n : ℕ} (lam : n.Partition) {e : (ℕ ⊕ ℕ) →₀ ℕ}
    (he : coeff e (xVars ℚ (psumPartFun ℚ lam) * yVars ℚ (psumPartFun ℚ lam)) ≠ 0) :
    xDegree e = n :=
  xDegree_eq_of_coeff_xVars_mul_yVars_ne_zero
    (fun _ h => degree_eq_of_coeff_psumPartFun_ne_zero lam h) he

/-- The coefficients of `S = ∑_{n ≥ 1} (c(n)/n) p_n(x) p_n(y)`. -/
theorem coeff_eq_of_hasSum_psumFun (c : ℕ → ℚ) {S : MvPowerSeries (ℕ ⊕ ℕ) ℚ}
    (hS : HasSum (fun n : ℕ => (c (n + 1) * (n + 1 : ℚ)⁻¹) •
      (xVars ℚ (psumFun ℚ (n + 1)) * yVars ℚ (psumFun ℚ (n + 1)))) S)
    (e : (ℕ ⊕ ℕ) →₀ ℕ) :
    coeff e S = c (xDegree e) * (xDegree e : ℚ)⁻¹ *
      coeff e (xVars ℚ (psumFun ℚ (xDegree e)) * yVars ℚ (psumFun ℚ (xDegree e))) := by
  have h := (MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp hS) e
  simp only [coeff_smul] at h
  rcases hd : xDegree e with _ | m
  · refine h.unique ?_
    simp only [Nat.cast_zero, inv_zero, mul_zero, zero_mul]
    convert hasSum_zero with n
    by_contra hne
    have := xDegree_eq_of_coeff_psumFun_ne_zero (right_ne_zero_of_mul hne)
    omega
  · refine h.unique ?_
    have hz : ∀ n ≠ m, c (n + 1) * (n + 1 : ℚ)⁻¹ *
        coeff e (xVars ℚ (psumFun ℚ (n + 1)) * yVars ℚ (psumFun ℚ (n + 1))) = 0 := by
      intro n hn
      by_contra hne
      have := xDegree_eq_of_coeff_psumFun_ne_zero (right_ne_zero_of_mul hne)
      omega
    rw [Nat.cast_succ]
    exact hasSum_single m hz

/-- `Ψ(S) = ∑_{n ≥ 1} f(n) tⁿ / n` for `f(n) = c(n) p_n(x) p_n(y)`. -/
theorem xGrade_eq_cycleSeries (c : ℕ → ℚ) {S : MvPowerSeries (ℕ ⊕ ℕ) ℚ}
    (hS : HasSum (fun n : ℕ => (c (n + 1) * (n + 1 : ℚ)⁻¹) •
      (xVars ℚ (psumFun ℚ (n + 1)) * yVars ℚ (psumFun ℚ (n + 1)))) S) :
    xGrade S = cycleSeries fun n => algebraMap ℚ (MvPowerSeries (ℕ ⊕ ℕ) ℚ) (c n) *
      (xVars ℚ (psumFun ℚ n) * yVars ℚ (psumFun ℚ n)) := by
  ext d e
  rw [coeff_coeff_xGrade, cycleSeries, PowerSeries.coeff_mk, ← Algebra.smul_def,
    ← Algebra.smul_def, coeff_smul, coeff_smul]
  split_ifs with h
  · subst h
    rw [coeff_eq_of_hasSum_psumFun c hS e]
    ring
  · by_cases hne : coeff e (xVars ℚ (psumFun ℚ d) * yVars ℚ (psumFun ℚ d)) = 0
    · simp [hne]
    · exact absurd (xDegree_eq_of_coeff_psumFun_ne_zero hne) h

/-- `∑_{w ∈ 𝔖_d} ∏_{cycles} c(n) p_n(x) p_n(y) = ∑_{λ ⊢ d} (d!/z_λ) c_λ p_λ(x) p_λ(y)`. -/
theorem permutationSum_psumFun_eq (c : ℕ → ℚ) (d : ℕ) :
    permutationSum (α := Fin d) (fun n => algebraMap ℚ (MvPowerSeries (ℕ ⊕ ℕ) ℚ) (c n) *
      (xVars ℚ (psumFun ℚ n) * yVars ℚ (psumFun ℚ n))) 1 =
      ∑ lam : d.Partition, ((d.factorial : ℚ) / zee lam * (lam.parts.map c).prod) •
        (xVars ℚ (psumPartFun ℚ lam) * yVars ℚ (psumPartFun ℚ lam)) := by
  classical
  have hprod : ∀ m : Multiset ℕ,
      (m.map fun n => algebraMap ℚ (MvPowerSeries (ℕ ⊕ ℕ) ℚ) (c n) *
        (xVars ℚ (psumFun ℚ n) * yVars ℚ (psumFun ℚ n))).prod =
      algebraMap ℚ (MvPowerSeries (ℕ ⊕ ℕ) ℚ) (m.map c).prod *
        (xVars ℚ (m.map (psumFun ℚ)).prod * yVars ℚ (m.map (psumFun ℚ)).prod) := by
    intro m
    simp [Multiset.prod_map_mul, map_multiset_prod, Multiset.map_map]
  let g : Equiv.Perm (Fin d) → d.Partition := fun w =>
    ⟨w.partition.parts, w.partition.parts_pos, by simpa using w.partition.parts_sum⟩
  rw [permutationSum, ← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun lam _ => ?_
  have hfib : ∀ w ∈ Finset.univ.filter (fun w => g w = lam),
      (w.partition.parts.map fun n => algebraMap ℚ (MvPowerSeries (ℕ ⊕ ℕ) ℚ) (c n) *
        (xVars ℚ (psumFun ℚ n) * yVars ℚ (psumFun ℚ n))).prod * (1 : ℕ → _) (numCycles w) =
      (lam.parts.map fun n => algebraMap ℚ (MvPowerSeries (ℕ ⊕ ℕ) ℚ) (c n) *
        (xVars ℚ (psumFun ℚ n) * yVars ℚ (psumFun ℚ n))).prod := by
    intro w hw
    rw [Pi.one_apply, mul_one]
    rw [Finset.mem_filter] at hw
    rw [← hw.2]
  have hcard : (Finset.univ.filter fun w => g w = lam) =
      Finset.univ.filter fun w : Equiv.Perm (Fin d) => w.partition.parts = lam.parts :=
    Finset.filter_congr fun w _ => ⟨fun h => h ▸ rfl, fun h => Nat.Partition.ext h⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℚ,
    card_partition_eq_div_zee, hprod, ← Algebra.smul_def, smul_smul]
  rfl

/-- The `d`-th coefficient of the egf of the permutation sums is
`∑_{λ ⊢ d} z_λ⁻¹ c_λ p_λ(x) p_λ(y)`. -/
theorem coeff_egf_permutationSum_psumFun (c : ℕ → ℚ) (d : ℕ) :
    PowerSeries.coeff d (egf fun n => permutationSum (α := Fin n)
      (fun n => algebraMap ℚ (MvPowerSeries (ℕ ⊕ ℕ) ℚ) (c n) *
        (xVars ℚ (psumFun ℚ n) * yVars ℚ (psumFun ℚ n))) 1) =
      ∑ lam : d.Partition, ((zee lam : ℚ)⁻¹ * (lam.parts.map c).prod) •
        (xVars ℚ (psumPartFun ℚ lam) * yVars ℚ (psumPartFun ℚ lam)) := by
  rw [egf, PowerSeries.coeff_mk, permutationSum_psumFun_eq, ← Algebra.smul_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [smul_smul]
  congr 1
  have : (d.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- If `G = exp S` with `S = ∑_{n ≥ 1} (c(n)/n) p_n(x) p_n(y)`, then
`G = ∑_λ z_λ⁻¹ c_λ p_λ(x) p_λ(y)`, `c_λ = ∏ c(λ_i)`. -/
theorem hasSum_psumPartFun_of_eq_exp (c : ℕ → ℚ) {S G : MvPowerSeries (ℕ ⊕ ℕ) ℚ}
    (hS : HasSum (fun n : ℕ => (c (n + 1) * (n + 1 : ℚ)⁻¹) •
      (xVars ℚ (psumFun ℚ (n + 1)) * yVars ℚ (psumFun ℚ (n + 1)))) S)
    (hG : G = (PowerSeries.exp ℚ).subst S) :
    HasSum (fun lam : Par => ((zee lam.2 : ℚ)⁻¹ * (lam.2.parts.map c).prod) •
      (xVars ℚ (psumPartFun ℚ lam.2) * yVars ℚ (psumPartFun ℚ lam.2))) G := by
  set f : ℕ → MvPowerSeries (ℕ ⊕ ℕ) ℚ := fun n =>
    algebraMap ℚ (MvPowerSeries (ℕ ⊕ ℕ) ℚ) (c n) *
      (xVars ℚ (psumFun ℚ n) * yVars ℚ (psumFun ℚ n))
  have hS0 : constantCoeff S = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_eq_of_hasSum_psumFun c hS]
    simp
  have hΦ : xGrade S = cycleSeries f := xGrade_eq_cycleSeries c hS
  have hΦ0 : PowerSeries.constantCoeff (cycleSeries f) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, cycleSeries, PowerSeries.coeff_mk]
    simp
  have hexp := egf_eq_exp_cycleSeries_of_permutationSum f
    (fun n => permutationSum (α := Fin n) f 1) (fun _ _ => rfl)
    (by rw [permutationSum_fin_zero, Pi.one_apply])
  obtain ⟨Φ', hΦ'⟩ := PowerSeries.X_dvd_iff.mpr hΦ0
  have key : ∀ e, coeff e G =
      coeff e (PowerSeries.coeff (xDegree e) (egf fun n => permutationSum (α := Fin n) f 1)) := by
    intro e
    rw [hexp, hG, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hS0),
      PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hΦ0),
      map_finsum (coeff e)]
    · refine finsum_congr fun k => ?_
      have hc : ∀ (q : ℚ) (H : MvPowerSeries (ℕ ⊕ ℕ) ℚ),
          coeff e (algebraMap ℚ (MvPowerSeries (ℕ ⊕ ℕ) ℚ) q * H) = q * coeff e H := by
        intro q H
        rw [← Algebra.smul_def, coeff_smul]
      rw [← hΦ, ← map_pow, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
      simp only [smul_eq_mul, hc, coeff_coeff_xGrade, if_pos, Algebra.algebraMap_self,
        RingHom.id_apply]
    · refine (Finset.range (xDegree e + 1)).finite_toSet.subset fun k hk => ?_
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hlt
      apply hk
      dsimp only
      rw [hΦ', mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_zero]
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro e
  rw [key e, coeff_egf_permutationSum_psumFun, map_sum]
  have hz : ∀ lam ∉ (Finset.univ : Finset (xDegree e).Partition).map
      ⟨Sigma.mk (xDegree e), sigma_mk_injective⟩,
      coeff e (((zee lam.2 : ℚ)⁻¹ * (lam.2.parts.map c).prod) •
        (xVars ℚ (psumPartFun ℚ lam.2) * yVars ℚ (psumPartFun ℚ lam.2))) = 0 := by
    rintro ⟨n, μ⟩ hlam
    rw [coeff_smul]
    by_contra hne
    have hn := xDegree_eq_of_coeff_psumPartFun_ne_zero μ (right_ne_zero_of_mul hne)
    subst hn
    exact hlam (Finset.mem_map_of_mem _ (Finset.mem_univ μ))
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional Par) hz
  rw [Finset.sum_map] at h
  exact h

/-- `∏_{k ∈ m} (-1)^{k+1}` is `(-1)` to the number of even elements of `m`. -/
theorem prod_map_neg_one_pow_succ (m : Multiset ℕ) :
    (m.map fun k => (-1 : ℚ) ^ (k + 1)).prod = (-1) ^ (m.filter Even).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.filter_cons]
    split_ifs with ha
    · rw [Multiset.singleton_add, Multiset.card_cons, pow_succ, pow_succ, ha.neg_one_pow]
      ring
    · rw [zero_add, (Nat.not_even_iff_odd.mp ha).add_one.neg_one_pow, one_mul]

end EnumerativeCombinatorics

