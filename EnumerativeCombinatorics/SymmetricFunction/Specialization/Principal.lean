/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalFinHom
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalElementary
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalComplete
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalHom
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.EvalOnesMonomial

/-!
# The principal specialization (Section 7.8)

The principal specializations of Section 7.8 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), pp. 302-303, and the column `ps¹_n` of Proposition 7.8.3:

* on `Λ_R`, `ps_n(f) = f(1, q, …, q^{n-1})` (`principalSpecializationFin`) is the finite sum
  `∑_d [x^d] f · q^{∑ (i-1) dᵢ}` over the monomials `x^d` in `x_1, …, x_n`, so a polynomial in
  `q` (p. 302);
* `ps_n` is unital and multiplicative on `Λ_R` (p. 303, "an algebra homomorphism");
* `ps_n(f) → ps(f)` as `n → ∞`, coefficientwise ((7.24), p. 302);
* `ps¹_n(f) = f(1ⁿ)` (`evalOnes`) is `ps_n(f)` at `q = 1` (p. 303);
* `ps¹_n(m_λ)`, `ps¹_n(p_λ)`, `ps¹_n(e_λ)`, `ps¹_n(h_λ)` (Proposition 7.8.3, p. 303).

Every symmetric function has bounded degree, so the facts about `ps_n` on series of bounded degree
apply to it: it is a finite sum over the monomials of `f` in `x_1, …, x_n`, unital and
multiplicative. The specialization `f ↦ f(1ⁿ)` is `ps_n` followed by evaluation at `q = 1`, so it
is multiplicative on series of bounded degree; hence its values on `p_λ`, `e_λ`, `h_λ` are the
products of its values on the factors: `p_k(1ⁿ) = n` for `k ≥ 1`, `e_k(1ⁿ) = (n choose k)` and
`h_k(1ⁿ) = ((n multichoose k))`.

For a series `f` of bounded degree, the `k`-th coefficient of `ps_n(f)` equals the `k`-th
coefficient of the stable principal specialization `ps(f) = f(1, q, q², …)`
(`principalSpecialization`) as soon as `k < n`: a monomial `x^d` contributing to `q^k` only
involves the variables `x_i` with `i ≤ k`. Hence `ps_n(f) → ps(f)` coefficientwise, for every
topology on the coefficients.

Variables are `0`-indexed: the book's `x_i` is `X (i - 1)`, so the exponent vectors `d` of the
monomials in `x_1, …, x_n` are those with every index of `d.support` below `n`, and `x^d` becomes
`q^{∑ᵢ i dᵢ}` under `ps_n` and `ps`.

## Main results

* `symmetricFunctions_le_boundedDegree`: `Λ_R` lies in the series of bounded degree.
* `EnumerativeCombinatorics.evalOnes_multiset_prod`: `f ↦ f(1ⁿ)` takes a finite product of
  bounded-degree series to the product of the values.
* `EnumerativeCombinatorics.evalOnes_psumFun`: `p_k(1ⁿ) = n` for `k ≥ 1`.
* `EnumerativeCombinatorics.evalOnes_esymmFun_eq_choose`: `e_k(1ⁿ) = (n choose k)`.
* `EnumerativeCombinatorics.evalOnes_hsymmFun_eq_multichoose`: `h_k(1ⁿ) = ((n multichoose k))`.
* `coeff_principalSpecializationFin_eq`: `[q^k] ps_n(f) = [q^k] ps(f)` for `k < n`.

## Implementation notes

The values on `e_k` and `h_k` are read off from `ps_n(e_k) = q^(k choose 2) (n choose k)_q` and
`ps_n(h_k) = (n + k - 1 choose k)_q` at `q = 1`, using that the `q`-binomial coefficient
`(n choose k)_q` takes the value `n choose k` at `q = 1`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Section 7.8, pp. 302-303.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries

variable (R : Type*) [CommRing R]

/-- Every symmetric function has bounded degree. -/
theorem symmetricFunctions_le_boundedDegree : symmetricFunctions R ≤ boundedDegree R :=
  inf_le_right

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp

variable (R : Type*) [CommRing R]

/-- `f ↦ f(1ⁿ)` is multiplicative on finite products of bounded-degree series. -/
theorem evalOnes_multiset_prod (n : ℕ) (s : Multiset ℕ) (g : ℕ → MvPowerSeries ℕ R)
    (hg : ∀ i ∈ s, g i ∈ boundedDegree R) :
    evalOnes R n (s.map g).prod = (s.map fun i => evalOnes R n (g i)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [evalOnes, principalSpecializationFin_one]
  | cons a s ih =>
    have ha : g a ∈ boundedDegree R := hg a (Multiset.mem_cons_self a s)
    have hs : ∀ i ∈ s, g i ∈ boundedDegree R := fun i hi => hg i (Multiset.mem_cons_of_mem hi)
    have hprod : (s.map g).prod ∈ boundedDegree R :=
      Subalgebra.multiset_prod_mem _ fun x hx => by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
        exact hs i hi
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, ← ih hs]
    simp only [evalOnes, principalSpecializationFin_mul R n ha hprod, Polynomial.eval_mul]

/-- `p_k(1ⁿ) = n` for `k ≥ 1`. -/
theorem evalOnes_psumFun (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    evalOnes R n (psumFun R k) = n := by
  classical
  have hcoeff : ∀ d : ℕ →₀ ℕ, coeff d (psumFun R k) =
      if ∃ i, d = single i k then 1 else 0 := fun d => by
    change (if k = 0 then (if d = 0 then (1 : R) else 0)
      else if ∃ i, d = single i k then 1 else 0) = _
    rw [if_neg hk]
  have hsupp : (Function.support fun d : ℕ →₀ ℕ =>
      if ∀ i ∈ d.support, i < n then
        Polynomial.monomial (d.sum fun i e => i * e) (coeff d (psumFun R k))
      else 0) ⊆ ((Finset.range n).map ⟨fun i => single i k, single_left_injective hk⟩ :
        Finset (ℕ →₀ ℕ)) := by
    intro d hd
    rw [Function.mem_support] at hd
    split_ifs at hd with hlt
    · rw [hcoeff] at hd
      split_ifs at hd with hex
      · obtain ⟨i, rfl⟩ := hex
        have : i < n := hlt i (by simp [hk])
        simpa using ⟨i, this, rfl⟩
      · simp at hd
    · exact absurd rfl hd
  unfold evalOnes principalSpecializationFin
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_map, Polynomial.eval_finsetSum]
  have : ∀ i ∈ Finset.range n, Polynomial.eval 1
      (if ∀ j ∈ (single i k).support, j < n then
        Polynomial.monomial ((single i k).sum fun i e => i * e) (coeff (single i k) (psumFun R k))
      else 0) = (1 : R) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_pos (fun j hj => ((Finsupp.mem_support_single _ _ _).1 hj).1 ▸ hi), hcoeff,
      if_pos ⟨i, rfl⟩]
    simp
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_congr rfl this]
  simp

/-- The `q`-binomial coefficient `(n choose k)_q` takes the value `n choose k` at `q = 1`. -/
theorem qBinom_eval_one (n k : ℕ) : (qBinom R n k).eval 1 = (n.choose k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp [qBinom]
  | succ n ih =>
    cases k with
    | zero => simp [qBinom]
    | succ k => simp [qBinom, ih, Nat.choose_succ_succ', add_comm]

/-- `e_k(1ⁿ) = (n choose k)`. -/
theorem evalOnes_esymmFun_eq_choose (n k : ℕ) :
    evalOnes R n (esymmFun R k) = (n.choose k : R) := by
  change (principalSpecializationFin R n (esymmFun R k)).eval 1 = _
  rw [principalSpecializationFin_esymmFun, Polynomial.eval_mul, qBinom_eval_one]
  simp

/-- `h_k(1ⁿ) = ((n multichoose k))`. -/
theorem evalOnes_hsymmFun_eq_multichoose (n k : ℕ) :
    evalOnes R n (hsymmFun R k) = (n.multichoose k : R) := by
  change (principalSpecializationFin R n (hsymmFun R k)).eval 1 = _
  rw [principalSpecializationFin_hsymmFun, qBinom_eval_one, Nat.multichoose_eq]

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries Filter Topology

open scoped PowerSeries.WithPiTopology

variable {R : Type*} [CommRing R]

/-- For `f` of degree at most `N`, `ps_n(f)` is the finite sum over the box `∑_{i < n} N • eᵢ`. -/
theorem principalSpecializationFin_eq_sum {N : ℕ} {f : MvPowerSeries ℕ R} (hf : DegreeLE R N f)
    (n : ℕ) :
    principalSpecializationFin R n f =
      ∑ d ∈ Finset.Iic (∑ i ∈ Finset.range n, Finsupp.single i N),
        if ∀ i ∈ d.support, i < n then
          Polynomial.monomial (d.sum fun i e => i * e) (coeff d f) else 0 := by
  rw [principalSpecializationFin]
  apply finsum_eq_sum_of_support_subset
  intro d hd
  rw [Function.mem_support] at hd
  split_ifs at hd with h
  · refine Finset.mem_Iic.mpr (le_sum_single_of_degree_le h (not_lt.mp fun h' => hd ?_))
    rw [hf d h', map_zero]
  · exact absurd rfl hd

/-- For `f` of bounded degree and `k < n`, `[q^k] ps_n(f) = [q^k] ps(f)`. -/
theorem coeff_principalSpecializationFin_eq {f : MvPowerSeries ℕ R} (hf : f ∈ boundedDegree R)
    {k n : ℕ} (hkn : k < n) :
    (principalSpecializationFin R n f).coeff k =
      PowerSeries.coeff k (principalSpecialization R f) := by
  obtain ⟨N, hN⟩ := hf
  rw [principalSpecializationFin_eq_sum hN n, Polynomial.finsetSum_coeff,
    coeff_principalSpecialization_eq_sum hN k (s := Finset.Iic (∑ i ∈ Finset.range n,
      Finsupp.single i N)) fun d hd hdeg => Finset.mem_Iic.mpr (le_sum_single_of_degree_le
        (fun i hi => lt_of_le_of_lt (hd ▸ le_sum_mul_of_mem_support hi) hkn) hdeg)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [apply_ite (fun p : Polynomial R => p.coeff k), Polynomial.coeff_monomial,
    Polynomial.coeff_zero]
  by_cases hd : (d.sum fun i e => i * e) = k
  · rw [if_pos hd,
      if_pos fun i hi => lt_of_le_of_lt (hd ▸ le_sum_mul_of_mem_support hi) hkn]
  · rw [if_neg hd, ite_self]

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries Filter Topology

open scoped PowerSeries.WithPiTopology

variable (R : Type*) [CommRing R]

/-- On `Λ_R`, `ps_n(f) = f(1, q, …, q^{n-1})` is a genuine finite sum (p. 302): there is a
finite set `s` of monomials in `x_1, …, x_n` containing every such monomial `x^d` with
`[x^d] f ≠ 0`, and `ps_n(f) = ∑_{d ∈ s} [x^d] f · q^{∑ᵢ i dᵢ}` (`0`-indexed variables: `x_{i+1}`
becomes `q^i`). In particular `ps_n(f) ∈ R[q]` is the polynomial obtained by the substitution. -/
@[enumerative_combinatorics "lem_7_8_p302_ps_n_polynomial"]
theorem exists_finset_principalSpecializationFin_eq_sum (n : ℕ) {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctions R) :
    ∃ s : Finset (ℕ →₀ ℕ), (∀ d ∈ s, ∀ i ∈ d.support, i < n) ∧
      (∀ d : ℕ →₀ ℕ, (∀ i ∈ d.support, i < n) → coeff d f ≠ 0 → d ∈ s) ∧
      principalSpecializationFin R n f =
        ∑ d ∈ s, Polynomial.monomial (d.sum fun i e => i * e) (coeff d f) := by
  obtain ⟨N, hN⟩ := symmetricFunctions_le_boundedDegree R hf
  exact ⟨boundedExponents n N, fun d hd => (mem_boundedExponents.1 hd).1,
    fun d hs hc => mem_boundedExponents.2 ⟨hs, not_lt.1 fun h => hc (hN d h)⟩,
    principalSpecializationFin_eq_sum_boundedExponents R n hN⟩

/-- `ps_n` is an algebra homomorphism on `Λ_R` (p. 303): `ps_n(1) = 1`, and
`ps_n(fg) = ps_n(f) ps_n(g)` for `f, g ∈ Λ_R`. -/
@[enumerative_combinatorics "lem_7_8_p302_ps_n_mul"]
theorem principalSpecializationFin_one_and_mul (n : ℕ) {f g : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctions R) (hg : g ∈ symmetricFunctions R) :
    principalSpecializationFin R n 1 = 1 ∧
      principalSpecializationFin R n (f * g) =
        principalSpecializationFin R n f * principalSpecializationFin R n g :=
  ⟨principalSpecializationFin_one R n,
    principalSpecializationFin_mul R n (symmetricFunctions_le_boundedDegree R hf)
      (symmetricFunctions_le_boundedDegree R hg)⟩

/-- The stable principal specialization is the limit of the principal specializations ((7.24),
p. 302): for `f ∈ Λ_R`, `ps_n(f) → ps(f)` as `n → ∞` in `R[[q]]` with the coefficientwise
topology, for every topology on `R` (in particular the discrete one, the sense of Section 1.1:
every coefficient is eventually constant). -/
@[enumerative_combinatorics "lem_7_8_p302_tendsto_ps"]
theorem tendsto_principalSpecializationFin [TopologicalSpace R] {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctions R) :
    Tendsto (fun n => (principalSpecializationFin R n f : PowerSeries R)) atTop
      (𝓝 (principalSpecialization R f)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro k
  refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn => ?_
  rw [Polynomial.coeff_coe]
  exact coeff_principalSpecializationFin_eq hf.2 (Nat.lt_of_succ_le hn)

/-- `ps¹_n(f) = f(1ⁿ)` is the principal specialization `ps_n(f)` at `q = 1` (p. 303). -/
@[enumerative_combinatorics "lem_7_8_p303_evalOnes_eq_eval_one"]
theorem evalOnes_eq_eval_one (n : ℕ) (f : MvPowerSeries ℕ R) :
    evalOnes R n f = (principalSpecializationFin R n f).eval 1 :=
  rfl

/-- Proposition 7.8.3, row `m_λ`, column `ps¹_n` (p. 303):
`ps¹_n(m_λ) = (n choose ℓ(λ)) · (ℓ(λ); m_1(λ), m_2(λ), …)`, the multinomial coefficient
`ℓ(λ)! / (m_1(λ)! m_2(λ)! ⋯)`, `m_i(λ)` the multiplicity of `i` in `λ`. -/
@[enumerative_combinatorics "prop_7_8_3a"]
theorem evalOnes_monomialSymm (n : ℕ) {k : ℕ} (lam : k.Partition) :
    evalOnes R n (monomialSymm R lam) =
      ((n.choose lam.parts.card * Nat.multinomial lam.parts.toFinset lam.parts.count : ℕ) :
        R) := by
  rw [evalOnes_monomialSymm_eq_card, card_expMultisetFiber n fun h => (lam.parts_pos h).false]

/-- Proposition 7.8.3, row `p_λ`, column `ps¹_n` (p. 303): `ps¹_n(p_λ) = n^{ℓ(λ)}`. -/
@[enumerative_combinatorics "prop_7_8_3d"]
theorem evalOnes_psumPart (n : ℕ) {k : ℕ} (lam : k.Partition) :
    evalOnes R n (psumPartFun R lam) = (n : R) ^ lam.parts.card := by
  rw [psumPartFun, evalOnes_multiset_prod R n _ _ fun i _ => psumFun_mem_boundedDegree R i,
    Multiset.map_congr rfl fun i hi => evalOnes_psumFun R n (lam.parts_pos hi).ne',
    Multiset.map_const', Multiset.prod_replicate]

/-- Proposition 7.8.3, row `e_λ`, column `ps¹_n` (p. 303): `ps¹_n(e_λ) = ∏_i (n choose λ_i)`,
the product over the parts `λ_i` of `λ` (ordinary binomial coefficients). -/
@[enumerative_combinatorics "prop_7_8_3g"]
theorem evalOnes_esymmPart (n : ℕ) {k : ℕ} (lam : k.Partition) :
    evalOnes R n (esymmPartFun R lam) = (lam.parts.map fun i => ((n.choose i : ℕ) : R)).prod := by
  rw [esymmPartFun, evalOnes_multiset_prod R n _ _ fun i _ => esymmFun_mem_boundedDegree R i]
  simp only [evalOnes_esymmFun_eq_choose]

/-- Proposition 7.8.3, row `h_λ`, column `ps¹_n` (p. 303):
`ps¹_n(h_λ) = ∏_i ((n multichoose λ_i))`, the product over the parts `λ_i` of `λ`,
`((n multichoose j)) = (n + j - 1 choose j)`. -/
@[enumerative_combinatorics "prop_7_8_3j"]
theorem evalOnes_hsymmPart (n : ℕ) {k : ℕ} (lam : k.Partition) :
    evalOnes R n (hsymmPartFun R lam) =
      (lam.parts.map fun i => ((n.multichoose i : ℕ) : R)).prod := by
  rw [hsymmPartFun, evalOnes_multiset_prod R n _ _ fun i _ => hsymmFun_mem_boundedDegree R i]
  simp only [evalOnes_hsymmFun_eq_multichoose]

end EnumerativeCombinatorics
