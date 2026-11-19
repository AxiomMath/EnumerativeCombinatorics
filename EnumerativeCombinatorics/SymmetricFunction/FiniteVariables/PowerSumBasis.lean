/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.RestrictVars
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.ElementaryBasis
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# The power sums in `n` variables

Over `ℚ`, the power sums `p_1, …, p_n` in `n` variables are algebraically independent and
generate the symmetric polynomials `Λ_n`: the `ℚ`-algebra map `ℚ[y_1, …, y_n] → Λ_n` sending
`y_i ↦ p_i` is bijective. It is surjective because Newton's identities
`k e_k = ∑_{i=1}^{k} (-1)^{i-1} e_{k-i} p_i` express every `e_k`, `k ≤ n`, through
`p_1, …, p_k` once `k` is invertible, and the `e_k` generate `Λ_n`; it is injective because a
surjective endomorphism of the Noetherian ring `ℚ[y_1, …, y_n]` (here the map followed by the
inverse of `y_i ↦ e_i`) is injective.

Transporting the monomial basis along this map, the products `p_λ` over the partitions `λ`
whose parts are at most `n` form a basis of `Λ_n`, and these are the restrictions
`r_n(p_λ)` of the symmetric functions `p_λ`.

## Main definitions

* `EnumerativeCombinatorics.psumAlgHom`: the `ℚ`-algebra map `ℚ[y_1, …, y_n] → Λ_n`,
  `y_i ↦ p_i`.

## Main results

* `EnumerativeCombinatorics.psumAlgHom_bijective`: it is bijective.
* `EnumerativeCombinatorics.restrictVars_psumPartFun`: `r_n(p_λ) = p_λ(x_1, …, x_n)`.
* `EnumerativeCombinatorics.coe_psumAlgHom_monomial`: the image of the monomial `y^d` is `p_λ`
  for the partition `λ` with `d` as its multiplicities.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Proposition 7.8.2(a).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Finsupp

/-- A surjective endomorphism of a Noetherian commutative ring is injective. -/
theorem injective_of_surjective_of_isNoetherianRing {A : Type*} [CommRing A]
    [IsNoetherianRing A] (f : A →+* A) (hf : Function.Surjective f) : Function.Injective f := by
  let I : ℕ →o Ideal A := ⟨fun k => RingHom.ker (f ^ k), fun i j hij x hx => by
    rw [RingHom.mem_ker, RingHom.coe_pow] at hx ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [Nat.add_comm, Function.iterate_add_apply, hx, Function.iterate_fixed (map_zero f)]⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian A A) I
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := hf.iterate N x
  have hy : y ∈ I (N + 1) := by
    change y ∈ RingHom.ker (f ^ (N + 1))
    rw [RingHom.mem_ker, RingHom.coe_pow, Function.iterate_succ_apply']
    exact hx
  rw [← hN (N + 1) (Nat.le_succ N)] at hy
  change y ∈ RingHom.ker (f ^ N) at hy
  rwa [RingHom.mem_ker, RingHom.coe_pow] at hy

/-! ### The power sums generate the symmetric polynomials over `ℚ` -/

section Generation

variable (n : ℕ)

/-- Over `ℚ`, the elementary symmetric polynomial `e_k`, `k ≤ n`, is a polynomial in the power
sums `p_1, …, p_n` (Newton's identities). -/
theorem esymm_mem_range_aeval_psum {k : ℕ} (hk : k ≤ n) :
    esymm (Fin n) ℚ k ∈ (aeval (R := ℚ) fun i : Fin n => psum (Fin n) ℚ (i + 1)).range := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    set S := (aeval (R := ℚ) fun i : Fin n => psum (Fin n) ℚ (i + 1)).range
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [esymm_zero]
      exact S.one_mem
    have hpsum : ∀ j, 1 ≤ j → j ≤ n → psum (Fin n) ℚ j ∈ S := fun j hj1 hjn =>
      (AlgHom.mem_range _).2 ⟨X ⟨j - 1, by omega⟩, by rw [aeval_X]; congr 1; simp only; omega⟩
    have : esymm (Fin n) ℚ k =
        C (k : ℚ)⁻¹ * ((k : MvPolynomial (Fin n) ℚ) * esymm (Fin n) ℚ k) := by
      rw [← map_natCast C k, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (by exact_mod_cast hk0.ne'),
        C_1, one_mul]
    rw [this, mul_esymm_eq_sum]
    refine S.mul_mem (S.algebraMap_mem _) (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
      (S.sum_mem fun a ha => ?_))
    rw [Finset.mem_filter] at ha
    have ha' : a.1 + a.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 ha.1
    exact S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (ih _ ha.2 (by omega)))
      (hpsum _ (by omega) (by omega))

/-- Over `ℚ`, every symmetric polynomial in `n` variables is a polynomial in the power sums
`p_1, …, p_n`. -/
theorem mem_range_aeval_psum_of_mem_symmetricSubalgebra {p : MvPolynomial (Fin n) ℚ}
    (hp : p ∈ symmetricSubalgebra (Fin n) ℚ) :
    p ∈ (aeval (R := ℚ) fun i : Fin n => psum (Fin n) ℚ (i + 1)).range := by
  obtain ⟨q, hq⟩ := (esymmAlgHom_fin_bijective ℚ n).2 ⟨p, hp⟩
  have hq' : aeval (fun i : Fin n => esymm (Fin n) ℚ (i + 1)) q = p := by
    rw [← esymmAlgHom_apply, hq]
  rw [← hq']
  clear hq hq'
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C]
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact Subalgebra.mul_mem _ hp (esymm_mem_range_aeval_psum n (by omega))

end Generation

/-! ### The algebra map `y_i ↦ p_i` -/

/-- The `ℚ`-algebra map `ℚ[y_1, …, y_n] → Λ_n` sending `y_i` to the power sum `p_i` (the
variable `X i` to `p_{i+1}`). -/
noncomputable def psumAlgHom (n : ℕ) :
    MvPolynomial (Fin n) ℚ →ₐ[ℚ] symmetricSubalgebra (Fin n) ℚ :=
  aeval fun i => ⟨psum (Fin n) ℚ (i + 1), psum_isSymmetric _ _ _⟩

/-- The underlying polynomial of `psumAlgHom n p` is `p` evaluated at the power sums
`p_1, …, p_n`. -/
theorem coe_psumAlgHom_apply (n : ℕ) (p : MvPolynomial (Fin n) ℚ) :
    (psumAlgHom n p : MvPolynomial (Fin n) ℚ) =
      aeval (fun i : Fin n => psum (Fin n) ℚ (i + 1)) p :=
  (Subalgebra.mvPolynomial_aeval_coe _ _ _).symm

/-- The map `psumAlgHom n` is surjective. -/
theorem psumAlgHom_surjective (n : ℕ) : Function.Surjective (psumAlgHom n) := by
  rintro ⟨p, hp⟩
  obtain ⟨q, hq⟩ := mem_range_aeval_psum_of_mem_symmetricSubalgebra n hp
  exact ⟨q, Subtype.ext <| (coe_psumAlgHom_apply n q).trans hq⟩

/-- The map `psumAlgHom n` is bijective: the power sums `p_1, …, p_n` are algebraically
independent generators of `Λ_n` over `ℚ`. -/
theorem psumAlgHom_bijective (n : ℕ) : Function.Bijective (psumAlgHom n) := by
  refine ⟨?_, psumAlgHom_surjective n⟩
  let e := AlgEquiv.ofBijective (esymmAlgHom (Fin n) ℚ n) (esymmAlgHom_fin_bijective ℚ n)
  exact Function.Injective.of_comp (f := e.symm) <| injective_of_surjective_of_isNoetherianRing
    (e.symm.toAlgHom.comp (psumAlgHom n)).toRingHom
    (e.symm.surjective.comp (psumAlgHom_surjective n))

/-! ### Restricting the power sums -/

/-- `r_n(p_λ) = p_λ(x_1, …, x_n)`. -/
theorem restrictVars_psumPartFun (R : Type*) [CommRing R] (n : ℕ) {m : ℕ} (μ : m.Partition) :
    restrictVars R n (psumPartFun R μ) =
      (((μ.parts.map (psum (Fin n) R)).prod : MvPolynomial (Fin n) R) :
        MvPowerSeries (Fin n) R) := by
  rw [psumPartFun, map_multiset_prod, Multiset.map_map]
  change _ = MvPolynomial.coeToMvPowerSeries.ringHom _
  rw [map_multiset_prod, Multiset.map_map]
  exact congrArg _ <| Multiset.map_congr rfl fun k hk =>
    restrictVars_psumFun R n (μ.parts_pos hk).ne'

/-! ### The power-sum basis -/

/-- The image under `y_i ↦ p_i` of the monomial `y^d` is `p_λ` for the partition `λ` with `d_i`
parts equal to `i + 1`. -/
theorem coe_psumAlgHom_monomial (n : ℕ)
    (lam : {lam : Par // (partitionConjugate lam.2).parts.card ≤ n}) :
    (psumAlgHom n (monomial ((finsuppEquivParConjugateCardLE n).symm lam) 1) :
        MvPolynomial (Fin n) ℚ) =
      (lam.1.2.parts.map (psum (Fin n) ℚ)).prod := by
  classical
  obtain ⟨lam, hlam⟩ := lam
  have hle : ∀ i ∈ lam.2.parts, i ≤ n := by
    rwa [card_parts_le_iff_partitionConjugate, partitionConjugate_partitionConjugate] at hlam
  rw [coe_psumAlgHom_apply, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_multiset_map_count]
  simp only [finsuppEquivParConjugateCardLE_symm_apply]
  rw [Fin.prod_univ_eq_prod_range (fun i => psum (Fin n) ℚ (i + 1) ^ lam.2.parts.count (i + 1)),
    Finset.range_eq_Ico, Finset.prod_Ico_add' (fun i => psum (Fin n) ℚ i ^ lam.2.parts.count i),
    zero_add]
  refine (Finset.prod_subset (fun m hm => ?_) fun m _ hm => ?_).symm
  · rw [Multiset.mem_toFinset] at hm
    exact Finset.mem_Ico.2 ⟨lam.2.parts_pos hm, Nat.lt_succ_of_le (hle m hm)⟩
  · rw [Multiset.count_eq_zero_of_notMem (Multiset.mem_toFinset.not.1 hm), pow_zero]

end EnumerativeCombinatorics
