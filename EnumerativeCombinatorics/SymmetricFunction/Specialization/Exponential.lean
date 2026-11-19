/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Specialization.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.ExponentialCoeff
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.QExponential

/-!
# The exponential specialization and its `q`-analogue

The exponential specialization `ex` of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge,
1999), pp. 304-306, and its `q`-analogue `ex_q`:

* `ex` (`expSpecialization`, p. 304) is the homomorphism with `ex(p_1) = t` and `ex(p_n) = 0` for
  `n ≥ 2`, on `Λ̂` as well as on `Λ`, with values in `ℚ[t]` on `Λ`;
* Proposition 7.8.4: `ex(f) = ∑_n [x_1 ⋯ x_n] f · tⁿ/n!` (7.25), and the values of `ex` on
  `m_λ`, `p_λ` (7.26), `h_λ` and `e_λ` (7.27);
* `ex_q` (`qExpSpecialization`, p. 305) is the homomorphism of `Λ` with `ex_q(h_n) = tⁿ/(n)!`;
  it is the substitution `x_i = (1 - q) q^{i-1} t` (7.28), and on `Λⁿ` it is
  `(1 - q)ⁿ tⁿ ps(f)` (7.29).

Both maps are defined in `EnumerativeCombinatorics.Definitions` by coordinates (`p`-coordinates
for `ex`, `h`-coordinates for `ex_q`); the first and the fourth theorems below say that they are
the homomorphisms the book defines. `Λ̂` (p. 291) is `permInvariant ℚ`, the series invariant under
every permutation of the variables, with no bound on the degree. The values of `ex` are in `ℚ[[t]]`
(`PowerSeries ℚ`), those of `ex_q` in `ℚ[[q]][[t]]` (`PowerSeries (PowerSeries ℚ)`, outer variable
`t`, inner variable `q`). The variables are `0`-indexed: the book's `x_i` is `X (i - 1)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries

/-- The exponential specialization (p. 304) is the homomorphism the book defines: `ex` is additive,
multiplicative and unital on `Λ̂` (the series invariant under every permutation of the
variables, `permInvariant ℚ`), `ex(p_1) = t`, `ex(p_n) = 0` for `n ≥ 2`, and on `Λ` it takes
values in `ℚ[t]`. -/
@[enumerative_combinatorics "lem_7_8_p304_ex_spec"]
theorem expSpecialization_spec :
    (∀ f ∈ permInvariant ℚ, ∀ g ∈ permInvariant ℚ,
        expSpecialization (f + g) = expSpecialization f + expSpecialization g ∧
          expSpecialization (f * g) = expSpecialization f * expSpecialization g) ∧
      expSpecialization 1 = 1 ∧
      expSpecialization (psumFun ℚ 1) = PowerSeries.X ∧
      (∀ n, 2 ≤ n → expSpecialization (psumFun ℚ n) = 0) ∧
      ∀ f ∈ symmetricFunctions ℚ, ∃ P : Polynomial ℚ, expSpecialization f = P := by
  refine ⟨fun f hf g hg => ⟨?_, ?_⟩, ?_, ?_, fun n hn => ?_, fun f hf => ?_⟩
  · simp only [expSpecialization_eq_mk]
    ext k
    simp [add_div]
  · simp only [expSpecialization_eq_mk]
    exact mk_coeff_onesExp_mul hf hg
  · rw [expSpecialization_eq_mk]
    exact mk_coeff_onesExp_one
  · rw [expSpecialization_eq_mk, mk_coeff_onesExp_psumFun one_ne_zero, if_pos rfl]
  · rw [expSpecialization_eq_mk, mk_coeff_onesExp_psumFun (by omega), if_neg (by omega)]
  · obtain ⟨N, hN⟩ := (Algebra.mem_inf.mp hf).2
    refine ⟨PowerSeries.trunc (N + 1) (expSpecialization f), ?_⟩
    ext k
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hk
    · rfl
    · rw [expSpecialization_eq_mk, PowerSeries.coeff_mk,
        hN _ (by rw [degree_onesExp]; omega), zero_div]

/-- Proposition 7.8.4(a), (7.25) (p. 304): for `f ∈ Λ̂` (a series invariant under every
permutation of the variables), `ex(f) = ∑_{n ≥ 0} [x_1 x_2 ⋯ x_n] f · tⁿ/n!`, where
`[x_1 ⋯ x_n] f` is the coefficient of the squarefree monomial `x_1 ⋯ x_n = X 0 ⋯ X (n - 1)`.
If `f = ∑_λ c_λ m_λ` this coefficient is `c_{⟨1ⁿ⟩}`, which is the book's "equivalently". -/
@[enumerative_combinatorics "prop_7_8_4a"]
theorem expSpecialization_eq {f : MvPowerSeries ℕ ℚ} (hf : f ∈ permInvariant ℚ) :
    expSpecialization f =
      PowerSeries.mk fun n => coeff (onesExp n) f / (n.factorial : ℚ) :=
  -- (7.25) holds for every series: the invariance hypothesis `hf` is not needed.
  (fun _ => expSpecialization_eq_mk f) hf

/-- Proposition 7.8.4(b) (p. 304): for `λ ⊢ n`, `ex(m_λ) = tⁿ/n!` if `λ = ⟨1ⁿ⟩`, and `0`
otherwise. -/
@[enumerative_combinatorics "prop_7_8_4b1"]
theorem expSpecialization_monomialSymm (n : ℕ) (lam : n.Partition) :
    expSpecialization (monomialSymm ℚ lam) =
      if lam = onesPartition n then
        PowerSeries.C ((n.factorial : ℚ)⁻¹) * PowerSeries.X ^ n
      else 0 := by
  rw [expSpecialization_eq_mk]
  ext k
  rw [PowerSeries.coeff_mk, coeff_onesExp_monomialSymm]
  by_cases h : lam = onesPartition n <;> by_cases hk : k = n <;> simp [h, hk, div_eq_mul_inv]

/-- Proposition 7.8.4(b), (7.26) (p. 304): for `λ ⊢ n`, `ex(p_λ) = tⁿ` if `λ = ⟨1ⁿ⟩`, and `0`
otherwise. -/
@[enumerative_combinatorics "prop_7_8_4b2"]
theorem expSpecialization_psumPart (n : ℕ) (lam : n.Partition) :
    expSpecialization (psumPartFun ℚ lam) =
      if lam = onesPartition n then PowerSeries.X ^ n else 0 := by
  rw [expSpecialization_eq_mk, mk_coeff_onesExp_psumPartFun]

/-- Proposition 7.8.4(b), (7.27) (p. 304): for `λ ⊢ n`,
`ex(h_λ) = ex(e_λ) = t^{|λ|}/(λ_1! λ_2! ⋯)`, the product over the parts of `λ`. -/
@[enumerative_combinatorics "prop_7_8_4b3"]
theorem expSpecialization_hsymmPart_and_esymmPart (n : ℕ) (lam : n.Partition) :
    expSpecialization (hsymmPartFun ℚ lam) =
        PowerSeries.C ((lam.parts.map fun i => (i.factorial : ℚ)).prod⁻¹) * PowerSeries.X ^ n ∧
      expSpecialization (esymmPartFun ℚ lam) =
        PowerSeries.C ((lam.parts.map fun i => (i.factorial : ℚ)).prod⁻¹) *
          PowerSeries.X ^ n := by
  rw [expSpecialization_eq_mk, expSpecialization_eq_mk]
  constructor
  · rw [hsymmPartFun, mk_coeff_onesExp_multiset_prod _ _ fun a _ =>
      mem_permInvariant_of_mem_symmetricFunctionsDeg (hsymmFun_mem_symmetricFunctionsDeg ℚ a)]
    simp only [mk_coeff_onesExp_hsymmFun]
    rw [multiset_prod_map_C_mul_X_pow, lam.parts_sum]
  · rw [esymmPartFun, mk_coeff_onesExp_multiset_prod _ _ fun a _ =>
      mem_permInvariant_of_mem_symmetricFunctionsDeg (esymmFun_mem_symmetricFunctionsDeg ℚ a)]
    simp only [mk_coeff_onesExp_esymmFun]
    rw [multiset_prod_map_C_mul_X_pow, lam.parts_sum]

/-- The `q`-exponential specialization (p. 305) is the homomorphism the book defines: `ex_q` is
additive, multiplicative and unital on `Λ`, and `ex_q(h_n) = tⁿ/(n)!` for every `n`, where
`(n)! = (1)(2) ⋯ (n)` is the `q`-factorial (`(n)!` has constant term `1`, so it is invertible in
`ℚ[[q]]`). -/
@[enumerative_combinatorics "lem_7_8_p305_ex_q_spec"]
theorem qExpSpecialization_spec :
    (∀ f ∈ symmetricFunctions ℚ, ∀ g ∈ symmetricFunctions ℚ,
        qExpSpecialization (f + g) = qExpSpecialization f + qExpSpecialization g ∧
          qExpSpecialization (f * g) = qExpSpecialization f * qExpSpecialization g) ∧
      qExpSpecialization 1 = 1 ∧
      ∀ n, qExpSpecialization (hsymmFun ℚ n) =
        PowerSeries.C ((qFactorial ℚ n : PowerSeries ℚ)⁻¹) * PowerSeries.X ^ n :=
  ⟨fun _ hf _ hg => ⟨qExpSpecialization_add _ _, qExpSpecialization_mul_of_mem hf hg⟩,
    qExpSpecialization_one, qExpSpecialization_hsymmFun⟩

/-- (7.28) (p. 305): for `f ∈ Λ`, `ex_q(f) = f((1 - q)t, (1 - q)qt, (1 - q)q²t, …)`, the
substitution `x_i = (1 - q) q^{i-1} t` (`geomSubst`; the variable `X i` becomes
`(1 - q) qⁱ t`). -/
@[enumerative_combinatorics "lem_7_8_p305_eq7_28"]
theorem qExpSpecialization_eq_geomSubst {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctions ℚ) :
    qExpSpecialization f = geomSubst f :=
  qExpSpecialization_eq_geomSubst_of_mem hf

/-- (7.29) (p. 306): for `f ∈ Λⁿ`, `ex_q(f) = (1 - q)ⁿ tⁿ ps(f)` in `ℚ[[q]][[t]]`, where
`ps(f) = f(1, q, q², …)` is the stable principal specialization. -/
@[enumerative_combinatorics "lem_7_8_p306_eq7_29"]
theorem qExpSpecialization_eq_principalSpecialization {n : ℕ} {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctionsDeg ℚ n) :
    qExpSpecialization f =
      PowerSeries.C ((1 - PowerSeries.X : PowerSeries ℚ) ^ n * principalSpecialization ℚ f) *
        PowerSeries.X ^ n :=
  qExpSpecialization_eq_principalSpecialization_of_mem hf

end EnumerativeCombinatorics
