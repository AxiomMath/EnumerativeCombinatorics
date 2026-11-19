/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.Kernel
public import EnumerativeCombinatorics.PowerSeries.ExpSubst

/-!
# The Cauchy kernels as exponentials

Proposition 7.7.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 299, first
equalities of (7.20) and (7.21):
`∏_{i,j} (1 - x_i y_j)⁻¹ = exp ∑_{n ≥ 1} p_n(x) p_n(y) / n` and
`∏_{i,j} (1 + x_i y_j) = exp ∑_{n ≥ 1} (-1)^{n-1} p_n(x) p_n(y) / n`.

The exponential of a series `S` with zero constant coefficient is `(PowerSeries.exp ℚ).subst S`,
and infinite sums and products converge coefficientwise (`MvPowerSeries.WithPiTopology`).

The proof does not take logarithms. In one variable, `exp (∑_{n ≥ 1} t^n / n) = (1 - t)⁻¹` and
`exp (∑_{n ≥ 1} (-1)^{n-1} t^n / n) = 1 + t`. Substituting `x_i y_j` for `t` and multiplying over
a finite set of pairs `(i, j)` gives the finite partial products of the kernel, because `exp`
turns sums into products. The partial sums of `S` agree with `S` at every monomial dividing a
given one as soon as they contain the finitely many pairs `(i, j)` that this monomial sees, and
the coefficient of a monomial in `exp S` only depends on those coefficients of `S`; so the
partial products converge to `exp S`. They also converge to the kernel (Propositions 7.4.3 and
7.5.3), and limits are unique. The one-variable identities and the facts about `exp` of a
substituted series are in `EnumerativeCombinatorics.PowerSeries.ExpSubst`.

## Main results

* `EnumerativeCombinatorics.exists_hasSum_and_hasProd_exp_subst`: the series
  `∑_{n ≥ 0} c_n p_{n+1}(x) p_{n+1}(y)` has a sum `S`, and the products of the
  `exp (ℓ(x_i y_j))`, `ℓ = ∑_{n ≥ 0} c_n t^{n+1}`, converge to `exp S`.
* `EnumerativeCombinatorics.exp_subst_subst_X_inl_mul_X_inr`:
  `exp (ℓ(x_i y_j)) = (exp ℓ)(x_i y_j)`.

The first equalities of (7.20) and (7.21) themselves are
`EnumerativeCombinatorics.cauchyKernel_eq_exp` and
`EnumerativeCombinatorics.dualCauchyKernel_eq_exp`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp Filter
open scoped MvPowerSeries.WithPiTopology

/-! ### Power sums in the two alphabets -/

section TwoAlphabets

/-- `rename` is continuous for the coefficientwise topology. -/
theorem continuous_rename {σ τ R : Type*} [CommSemiring R] [TopologicalSpace R]
    [ContinuousAdd R] (f : σ → τ)
    [TendstoCofinite f] : Continuous (rename f : MvPowerSeries σ R → MvPowerSeries τ R) := by
  refine continuous_pi fun x => ?_
  change Continuous fun p => coeff x (rename f p)
  simp_rw [coeff_rename]
  exact continuous_finsetSum _ fun y _ => WithPiTopology.continuous_coeff R y

/-- `(x_i y_j)^k` is the monomial with exponent `k` at `x_i` and at `y_j`. -/
theorem X_inl_mul_X_inr_pow (i j k : ℕ) :
    (X (Sum.inl i) * X (Sum.inr j) : MvPowerSeries (ℕ ⊕ ℕ) ℚ) ^ k =
      monomial (single (Sum.inl i) k + single (Sum.inr j) k) 1 := by
  rw [mul_pow, X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]

/-- The exponent of `(x_i y_j)^k`, `k ≠ 0`, determines `i`, `j` and `k`. -/
theorem eq_of_single_inl_add_single_inr_eq {i j i' j' k k' : ℕ} (hk : k ≠ 0)
    (h : single (Sum.inl i) k + single (Sum.inr j) k =
      (single (Sum.inl i') k' + single (Sum.inr j') k' : ℕ ⊕ ℕ →₀ ℕ)) :
    i = i' ∧ j = j' ∧ k = k' := by
  have h1 := DFunLike.congr_fun h (Sum.inl i)
  have h2 := DFunLike.congr_fun h (Sum.inr j)
  simp only [Finsupp.add_apply, single_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    if_false, if_true, add_zero, zero_add] at h1 h2
  by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp_all

/-- The coefficients of the family `(c_q • (x_i y_j)^k)_q`, `k ≠ 0` and `(i, j, k)` read off
injectively from `q`, are nonzero for at most one index each. -/
theorem finite_coeff_smul_X_inl_mul_X_inr_pow_ne_zero {ι : Type*} (c : ι → ℚ)
    (i j k : ι → ℕ) (hk : ∀ q, k q ≠ 0)
    (hinj : ∀ q q', i q = i q' → j q = j q' → k q = k q' → q = q') (d : ℕ ⊕ ℕ →₀ ℕ) :
    {q | coeff d (c q • (X (Sum.inl (i q)) * X (Sum.inr (j q)) :
      MvPowerSeries (ℕ ⊕ ℕ) ℚ) ^ k q) ≠ 0}.Finite := by
  classical
  refine Set.Subsingleton.finite fun q hq q' hq' => ?_
  simp only [X_inl_mul_X_inr_pow, map_smul, coeff_monomial, smul_eq_mul, Set.mem_ofPred_eq,
    ne_eq, mul_eq_zero, ite_eq_right_iff, not_or, not_forall] at hq hq'
  obtain ⟨-, hd, -⟩ := hq
  obtain ⟨-, hd', -⟩ := hq'
  obtain ⟨h1, h2, h3⟩ := eq_of_single_inl_add_single_inr_eq (hk q) (hd.symm.trans hd')
  exact hinj q q' h1 h2 h3

/-- `p_k = ∑_i x_i^k` coefficientwise, for `k ≠ 0`. -/
theorem hasSum_X_pow_psumFun {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun i => (X i : MvPowerSeries ℕ ℚ) ^ k) (psumFun ℚ k) := by
  classical
  refine hasSum_iff_hasSum_coeff.2 fun d => ?_
  change HasSum _ (psumFun ℚ k d)
  simp only [psumFun, hk, if_false, coeff_X_pow]
  by_cases h : ∃ i, d = single i k
  · obtain ⟨i, rfl⟩ := h
    rw [if_pos ⟨i, rfl⟩]
    convert hasSum_ite_eq i (1 : ℚ) using 2 with i'
    simp [single_left_inj hk, eq_comm]
  · rw [if_neg h]
    convert hasSum_zero with i'
    exact if_neg fun h' => h ⟨i', h'⟩

/-- `p_k(x) p_k(y) = ∑_{i,j} (x_i y_j)^k` coefficientwise, for `k ≠ 0`. -/
theorem hasSum_X_inl_mul_X_inr_pow {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun p : ℕ × ℕ => (X (Sum.inl p.1) * X (Sum.inr p.2) : MvPowerSeries (ℕ ⊕ ℕ) ℚ) ^ k)
      (xVars ℚ (psumFun ℚ k) * yVars ℚ (psumFun ℚ k)) := by
  have hx : HasSum (fun i => (X (Sum.inl i) : MvPowerSeries (ℕ ⊕ ℕ) ℚ) ^ k)
      (xVars ℚ (psumFun ℚ k)) := by
    simpa only [Function.comp_def, map_pow, xVars, rename_X] using
      (hasSum_X_pow_psumFun hk).map (xVars ℚ) (continuous_rename (R := ℚ) Sum.inl)
  have hy : HasSum (fun j => (X (Sum.inr j) : MvPowerSeries (ℕ ⊕ ℕ) ℚ) ^ k)
      (yVars ℚ (psumFun ℚ k)) := by
    simpa only [Function.comp_def, map_pow, yVars, rename_X] using
      (hasSum_X_pow_psumFun hk).map (yVars ℚ) (continuous_rename (R := ℚ) Sum.inr)
  have hsum : Summable fun p : ℕ × ℕ =>
      (X (Sum.inl p.1) : MvPowerSeries (ℕ ⊕ ℕ) ℚ) ^ k * X (Sum.inr p.2) ^ k :=
    summable_of_finite_coeff_ne_zero fun d => by
      simpa [mul_pow] using finite_coeff_smul_X_inl_mul_X_inr_pow_ne_zero (fun _ => 1)
        Prod.fst Prod.snd (fun _ => k) (fun _ => hk) (fun q q' h1 h2 _ => Prod.ext h1 h2) d
  simpa only [mul_pow] using hx.mul hy hsum

/-- The series `∑_{n ≥ 0} c_n p_{n+1}(x) p_{n+1}(y)` converges, to a series `S`, and the
products `∏_{(i,j)} exp (ℓ(x_i y_j))`, `ℓ = ∑_{n ≥ 0} c_n t^{n+1}`, converge to `exp S`. -/
theorem exists_hasSum_and_hasProd_exp_subst (c : ℕ → ℚ) :
    ∃ S : MvPowerSeries (ℕ ⊕ ℕ) ℚ,
      HasSum (fun n : ℕ => c n •
        (xVars ℚ (psumFun ℚ (n + 1)) * yVars ℚ (psumFun ℚ (n + 1)))) S ∧
      HasProd (fun p : ℕ × ℕ => (PowerSeries.exp ℚ).subst
          ((PowerSeries.mk fun n => if n = 0 then 0 else c (n - 1)).subst
            (X (Sum.inl p.1) * X (Sum.inr p.2) : MvPowerSeries (ℕ ⊕ ℕ) ℚ)))
        ((PowerSeries.exp ℚ).subst S) := by
  -- the family `(c_n (x_i y_j)^{n+1})_{n, (i, j)}`, summed in both orders
  let g : ℕ × (ℕ × ℕ) → MvPowerSeries (ℕ ⊕ ℕ) ℚ := fun q =>
    c q.1 • (X (Sum.inl q.2.1) * X (Sum.inr q.2.2)) ^ (q.1 + 1)
  let ℓ : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 0 else c (n - 1)
  let u : ℕ × ℕ → MvPowerSeries (ℕ ⊕ ℕ) ℚ := fun p => X (Sum.inl p.1) * X (Sum.inr p.2)
  have hgfin : ∀ d, {q | coeff d (g q) ≠ 0}.Finite := fun d =>
    finite_coeff_smul_X_inl_mul_X_inr_pow_ne_zero (fun q => c q.1) (fun q => q.2.1)
      (fun q => q.2.2) (fun q => q.1 + 1) (fun _ => Nat.succ_ne_zero _)
      (fun q q' h1 h2 h3 => Prod.ext (by simpa using h3) (Prod.ext h1 h2)) d
  obtain ⟨S, hS⟩ := summable_of_finite_coeff_ne_zero hgfin
  have hu : ∀ p, constantCoeff (u p) = 0 := fun p => by simp [u]
  have hrow : ∀ n : ℕ, HasSum (fun p => g (n, p))
      (c n • (xVars ℚ (psumFun ℚ (n + 1)) * yVars ℚ (psumFun ℚ (n + 1)))) := fun n =>
    (hasSum_X_inl_mul_X_inr_pow n.succ_ne_zero).const_smul (c n)
  have hcol : ∀ p : ℕ × ℕ, HasSum (fun n => g (n, p)) (ℓ.subst (u p)) := fun p =>
    hasSum_smul_pow_subst (σ := ℕ ⊕ ℕ) c (w := u p) (hu p)
  have hS' : HasSum (fun q : (ℕ × ℕ) × ℕ => g (q.2, q.1)) S :=
    (Equiv.prodComm (ℕ × ℕ) ℕ).hasSum_iff.2 hS
  have hfin : ∀ d, {p | coeff d (ℓ.subst (u p)) ≠ 0}.Finite := fun d =>
    ((hgfin d).image Prod.snd).subset fun p hp => by
      by_contra hp'
      refine hp ?_
      rw [← (hasSum_iff_hasSum_coeff.1 (hcol p) d).tsum_eq]
      refine (tsum_congr fun n => ?_).trans tsum_zero
      by_contra hn
      exact hp' ⟨(n, p), hn, rfl⟩
  exact ⟨S, hS.prod_fiberwise hrow, hasProd_exp_subst_of_hasSum
    (fun p => PowerSeries.constantCoeff_subst_eq_zero (hu p) _ (by simp)) hfin
    (hS'.prod_fiberwise hcol)⟩

/-- `exp (ℓ(x_i y_j)) = (exp ℓ)(x_i y_j)` for `ℓ` with zero constant coefficient. -/
theorem exp_subst_subst_X_inl_mul_X_inr {ℓ : PowerSeries ℚ} (hℓ : PowerSeries.constantCoeff ℓ = 0)
    (i j : ℕ) :
    (PowerSeries.exp ℚ).subst
        (ℓ.subst (X (Sum.inl i) * X (Sum.inr j) : MvPowerSeries (ℕ ⊕ ℕ) ℚ)) =
      PowerSeries.subst (X (Sum.inl i) * X (Sum.inr j) : MvPowerSeries (ℕ ⊕ ℕ) ℚ)
        ((PowerSeries.exp ℚ).subst ℓ : PowerSeries ℚ) :=
  (PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hℓ)
    (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)) _).symm

end TwoAlphabets

end EnumerativeCombinatorics
