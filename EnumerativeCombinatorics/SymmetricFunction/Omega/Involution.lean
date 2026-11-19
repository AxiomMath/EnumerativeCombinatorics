/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Elementary
public import EnumerativeCombinatorics.SymmetricFunction.Basis.FundamentalTheorem
public import EnumerativeCombinatorics.SymmetricFunction.Basis.ElementaryComplete
public import EnumerativeCombinatorics.SymmetricFunction.Omega

/-!
# `ω` is an involution; the bases `h_λ`

Section 7.6 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 296-297.
The endomorphism `ω` of `Λ` with `ω(e_n) = h_n` is an involution, equivalently `ω(h_n) = e_n`,
so `ω(h_λ) = e_λ` (Theorem 7.6.1). Hence the `h_λ` form bases of `Λⁿ` and of `Λ`, and
`Λ = R[h_1, h_2, …]` (Corollary 7.6.2). Everything holds over any commutative ring `R`.

`ω` is `EnumerativeCombinatorics.omegaInvolution`, defined on every series by coordinates;
`ω ∘ ω` is the identity only on `Λ_R` (it sends the non-symmetric `x_1` to `e_1`), so
Theorem 7.6.1 is stated for `f ∈ Λ_R`.

## Main results

* `EnumerativeCombinatorics.omegaInvolution_omegaInvolution`: `ω(ω f) = f` for `f ∈ Λ_R`.
* `EnumerativeCombinatorics.omegaInvolution_hsymmFun`: `ω(h_n) = e_n`.
* `EnumerativeCombinatorics.omegaInvolution_hsymmPartFun`: `ω(h_λ) = e_λ`.
* `EnumerativeCombinatorics.exists_basis_hsymmPartFun`: `{h_λ : λ ⊢ n}` is a basis of `Λⁿ_R`.
* `EnumerativeCombinatorics.exists_basis_hsymmPartFun_par`: `{h_λ : λ ∈ Par}` is a basis of
  `Λ_R`.
* `EnumerativeCombinatorics.exists_algEquiv_hsymmFun`: `MvPolynomial ℕ+ R ≃ₐ[R] Λ_R` with
  `X n ↦ h_n`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable (R : Type*) [CommRing R]

open Finset

/-- `h_n ∈ Λ_R`. -/
theorem hsymmFun_mem_symmetricFunctions (n : ℕ) : hsymmFun R n ∈ symmetricFunctions R :=
  (hsymmFun_mem_symmetricFunctionsDeg R n).1

/-- `ω(e_n) = h_n` for every `n` (for `n = 0`, `ω 1 = 1`). -/
theorem omegaInvolution_esymmFun (n : ℕ) :
    omegaInvolution R (esymmFun R n) = hsymmFun R n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [esymmFun_zero, hsymmFun_zero, (omega_spec R).2.2.1]
  · exact (omega_spec R).2.2.2 n hn

/-- `ω` restricted to `Λ_R`, as an `R`-algebra endomorphism. -/
noncomputable def omegaAlgHom : symmetricFunctions R →ₐ[R] symmetricFunctions R where
  toFun f := ⟨omegaInvolution R f, (omega_spec R).1 f f.2⟩
  map_one' := Subtype.ext (omega_spec R).2.2.1
  map_mul' f g := Subtype.ext ((omega_spec R).2.1 f f.2 g g.2)
  map_zero' := Subtype.ext (map_zero _)
  map_add' f g := Subtype.ext (map_add _ _ _)
  commutes' r := by
    apply Subtype.ext
    change omegaInvolution R (algebraMap R (MvPowerSeries ℕ R) r) = algebraMap R _ r
    rw [Algebra.algebraMap_eq_smul_one, map_smul, (omega_spec R).2.2.1]

/-- The underlying series of `omegaAlgHom R f` is `ω f`. -/
@[simp]
theorem coe_omegaAlgHom (f : symmetricFunctions R) :
    (omegaAlgHom R f : MvPowerSeries ℕ R) = omegaInvolution R f := rfl

/-- Theorem 7.6.1, p. 296: `ω(h_n) = e_n` for every `n` (for `n = 0`, `ω 1 = 1`). -/
@[enumerative_combinatorics "thm_7_6_1b"]
theorem omegaInvolution_hsymmFun (n : ℕ) :
    omegaInvolution R (hsymmFun R n) = esymmFun R n := by
  refine eq_esymmFun_of_sum_eq_zero (fun j => omegaInvolution R (hsymmFun R j)) ?_ ?_ n
  · rw [hsymmFun_zero, (omega_spec R).2.2.1]
  · intro m hm
    have h1 := congrArg (omegaInvolution R)
      (sum_neg_one_pow_mul_esymmFun_mul_hsymmFun (R := R) hm)
    rw [map_sum, map_zero] at h1
    have h2 : ∀ i ∈ range (m + 1),
        omegaInvolution R ((-1) ^ i * esymmFun R i * hsymmFun R (m - i)) =
          (-1) ^ i * hsymmFun R i * omegaInvolution R (hsymmFun R (m - i)) := by
      intro i _
      have hneg : ∀ x : MvPowerSeries ℕ R,
          omegaInvolution R ((-1) ^ i * x) = (-1) ^ i * omegaInvolution R x := fun x => by
        rcases neg_one_pow_eq_or (MvPowerSeries ℕ R) i with h | h <;> simp [h]
      rw [mul_assoc, hneg,
        (omega_spec R).2.1 _ (esymmFun_mem_symmetricFunctionsDeg R i).1 _
          (hsymmFun_mem_symmetricFunctions R _),
        omegaInvolution_esymmFun, mul_assoc]
    rw [sum_congr rfl h2, ← sum_range_reflect] at h1
    have h3 : ∑ i ∈ range (m + 1),
        (-1) ^ i * omegaInvolution R (hsymmFun R i) * hsymmFun R (m - i) =
        (-1) ^ m * ∑ j ∈ range (m + 1), (-1) ^ (m + 1 - 1 - j) * hsymmFun R (m + 1 - 1 - j) *
          omegaInvolution R (hsymmFun R (m - (m + 1 - 1 - j))) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))
      have hk : j + k + 1 - 1 - j = k := by omega
      have hk' : j + k - k = j := by omega
      rw [hk, hk', Nat.add_sub_cancel_left, pow_add]
      have hs : ((-1 : MvPowerSeries ℕ R) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      linear_combination (-(-1) ^ j * omegaInvolution R (hsymmFun R j) * hsymmFun R k) * hs
    rw [h3, h1, mul_zero]

/-- `omegaAlgHom R` composed with itself is the identity of `Λ_R`. -/
theorem omegaAlgHom_comp_omegaAlgHom :
    (omegaAlgHom R).comp (omegaAlgHom R) = AlgHom.id R (symmetricFunctions R) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_mvPolynomial_symmetricFunctions R
  have key : ((omegaAlgHom R).comp (omegaAlgHom R)).comp φ.toAlgHom = φ.toAlgHom := by
    refine MvPolynomial.algHom_ext fun n => Subtype.ext ?_
    change omegaInvolution R (omegaInvolution R (φ (MvPolynomial.X n))) = φ (MvPolynomial.X n)
    rw [hφ, omegaInvolution_esymmFun, omegaInvolution_hsymmFun]
  refine AlgHom.ext fun f => ?_
  have := AlgHom.congr_fun key (φ.symm f)
  simpa using this

/-- Theorem 7.6.1, p. 296: `ω` is an involution of `Λ_R`, `ω(ω f) = f` for every `f ∈ Λ_R`. -/
@[enumerative_combinatorics "thm_7_6_1a"]
theorem omegaInvolution_omegaInvolution {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctions R) :
    omegaInvolution R (omegaInvolution R f) = f :=
  congrArg Subtype.val (AlgHom.congr_fun (omegaAlgHom_comp_omegaAlgHom R) ⟨f, hf⟩)

/-- Theorem 7.6.1, p. 296: `ω(h_λ) = e_λ` for every partition `λ`. -/
@[enumerative_combinatorics "thm_7_6_1c"]
theorem omegaInvolution_hsymmPartFun {n : ℕ} (μ : n.Partition) :
    omegaInvolution R (hsymmPartFun R μ) = esymmPartFun R μ := by
  change omegaInvolution R (μ.parts.map (hsymmFun R)).prod = (μ.parts.map (esymmFun R)).prod
  induction μ.parts using Multiset.induction_on with
  | empty => simpa using (omega_spec R).2.2.1
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      (omega_spec R).2.1 _ (hsymmFun_mem_symmetricFunctions R a) _
        (Subalgebra.multiset_prod_mem _ fun x hx => by
          obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hx
          exact hsymmFun_mem_symmetricFunctions R b),
      ih, omegaInvolution_hsymmFun]

/-- `ω` as an `R`-algebra automorphism of `Λ_R`. -/
noncomputable def omegaAlgEquiv : symmetricFunctions R ≃ₐ[R] symmetricFunctions R :=
  AlgEquiv.ofAlgHom (omegaAlgHom R) (omegaAlgHom R) (omegaAlgHom_comp_omegaAlgHom R)
    (omegaAlgHom_comp_omegaAlgHom R)

/-- The underlying series of `omegaAlgEquiv R f` is `ω f`. -/
@[simp]
theorem coe_omegaAlgEquiv (f : symmetricFunctions R) :
    (omegaAlgEquiv R f : MvPowerSeries ℕ R) = omegaInvolution R f := rfl

/-- `ω` maps `Λⁿ_R` into `Λⁿ_R`. -/
theorem omegaInvolution_mem_symmetricFunctionsDeg {n : ℕ} {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctionsDeg R n) :
    omegaInvolution R f ∈ symmetricFunctionsDeg R n := by
  obtain ⟨b, hb⟩ := exists_basis_symmetricFunctionsDeg_esymmPartFun R n
  have hf' : f = ∑ μ, b.repr ⟨f, hf⟩ μ • esymmPartFun R μ := by
    have := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul, hb] at this
    exact this.symm
  rw [hf', map_sum]
  refine Submodule.sum_mem _ fun μ _ => ?_
  rw [map_smul, omegaInvolution_esymmPartFun]
  exact Submodule.smul_mem _ _ (hsymmPartFun_mem_symmetricFunctionsDeg R μ)

/-- Corollary 7.6.2, p. 297: `{h_λ : λ ⊢ n}` is a basis of `Λⁿ_R`. -/
@[enumerative_combinatorics "cor_7_6_2a"]
theorem exists_basis_hsymmPartFun (n : ℕ) :
    ∃ b : Module.Basis n.Partition R (symmetricFunctionsDeg R n),
      ∀ μ, (b μ : MvPowerSeries ℕ R) = hsymmPartFun R μ := by
  obtain ⟨b, hb⟩ := exists_basis_symmetricFunctionsDeg_esymmPartFun R n
  let L : symmetricFunctionsDeg R n →ₗ[R] symmetricFunctionsDeg R n :=
    (omegaInvolution R).restrict fun _ hf => omegaInvolution_mem_symmetricFunctionsDeg R hf
  have hL : Function.Involutive L := fun f =>
    Subtype.ext (omegaInvolution_omegaInvolution R f.2.1)
  refine ⟨b.map (LinearEquiv.ofInvolutive L hL), fun μ => ?_⟩
  change omegaInvolution R (b μ) = _
  rw [hb, omegaInvolution_esymmPartFun]

/-- Corollary 7.6.2, p. 297: `{h_λ : λ ∈ Par}` is a basis of `Λ_R`. -/
@[enumerative_combinatorics "cor_7_6_2b"]
theorem exists_basis_hsymmPartFun_par :
    ∃ b : Module.Basis Par R (symmetricFunctions R),
      ∀ μ : Par, (b μ : MvPowerSeries ℕ R) = hsymmPartFun R μ.2 := by
  obtain ⟨b, hb⟩ := exists_basis_symmetricFunctions_esymmPartFun R
  refine ⟨b.map (omegaAlgEquiv R).toLinearEquiv, fun μ => ?_⟩
  change omegaInvolution R (b μ) = _
  rw [hb, omegaInvolution_esymmPartFun]

/-- Corollary 7.6.2, p. 297: `h_1, h_2, …` are algebraically independent and generate `Λ_R`,
`Λ_R = R[h_1, h_2, …]`: an `R`-algebra isomorphism `MvPolynomial ℕ+ R ≃ₐ[R] Λ_R` sending `X n`
to `h_n`. -/
@[enumerative_combinatorics "cor_7_6_2c"]
theorem exists_algEquiv_hsymmFun :
    ∃ e : MvPolynomial ℕ+ R ≃ₐ[R] symmetricFunctions R,
      ∀ n : ℕ+, (e (MvPolynomial.X n) : MvPowerSeries ℕ R) = hsymmFun R n := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_mvPolynomial_symmetricFunctions R
  refine ⟨φ.trans (omegaAlgEquiv R), fun n => ?_⟩
  change omegaInvolution R (φ (MvPolynomial.X n)) = _
  rw [hφ, omegaInvolution_esymmFun]

end EnumerativeCombinatorics
