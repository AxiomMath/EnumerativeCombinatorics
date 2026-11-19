/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Elementary
public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.Basis.FundamentalTheorem

/-!
# The endomorphism `ω` of `Λ`

Section 7.6 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 296.
The book defines `ω` as the algebra endomorphism of `Λ = ℚ[e_1, e_2, …]` with `ω(e_n) = h_n`
for `n ≥ 1`. The map `EnumerativeCombinatorics.omegaInvolution` is defined by coordinates
(on each degree, the coordinates in the family `e_λ` sent to `h_λ`); the results here say that
it is that endomorphism, and the only one.

## Main results

* `EnumerativeCombinatorics.omega_spec`: `ω` maps `Λ_R` into `Λ_R`, is multiplicative and
  unital on `Λ_R`, and `ω(e_n) = h_n` for `n ≥ 1`.
* `EnumerativeCombinatorics.eq_omega_of_algHom`: every `R`-algebra endomorphism of `Λ_R` sending
  each `e_n` (`n ≥ 1`) to `h_n` agrees with `ω` on `Λ_R`.
* `EnumerativeCombinatorics.omegaInvolution_esymmPartFun`: `ω(e_λ) = h_λ` for every partition `λ`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

variable (R : Type*) [CommRing R]

/-- A series homogeneous of degree `n` has no monomial of degree other than `n`. -/
theorem coeff_eq_zero_of_mem_homogeneousSeries {n : ℕ} {f : MvPowerSeries ℕ R}
    (hf : f ∈ homogeneousSeries R n) {d : ℕ →₀ ℕ} (hd : d.degree ≠ n) : coeff d f = 0 := by
  have hf' : f = homogeneousComponent n f := hf
  rw [hf', coeff_homogeneousComponent, if_neg hd]

/-- The coefficient of `x^ν` in `m_μ` is `1` if `μ = ν` and `0` otherwise. -/
theorem coeff_partitionExp_monomialSymm_eq_ite_eq {n : ℕ} (μ ν : n.Partition) :
    coeff (partitionExp ν) (monomialSymm R μ) = if μ = ν then 1 else 0 := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_symmetricFunctionsDeg_monomialSymm R n
  have h' : b μ = b.equivFun.symm (fun ν => coeff (partitionExp ν) (monomialSymm R μ)) := by
    rw [Module.Basis.equivFun_symm_apply]
    apply Subtype.ext
    rw [hb, Submodule.coe_sum]
    simp only [Submodule.coe_smul, hb]
    exact eq_sum_coeff_partitionExp_smul_monomialSymm R
      (monomialSymm_mem_symmetricFunctionsDeg R μ)
  have := congrFun (congrArg b.equivFun h') ν
  rw [LinearEquiv.apply_symm_apply, Module.Basis.equivFun_self] at this
  exact this.symm

/-- The transition matrix from the `e_λ` to the `m_μ` (`λ, μ ⊢ n`) times its inverse is the
identity: the matrix is invertible, since both families are bases of `Λⁿ_R`. -/
theorem monomialTransition_esymmPartFun_mul_inv (n : ℕ) :
    monomialTransition R (esymmPartFun R (n := n)) *
      (monomialTransition R (esymmPartFun R (n := n)))⁻¹ = 1 := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_symmetricFunctionsDeg_esymmPartFun R n
  let P : Matrix n.Partition n.Partition R := fun μ l =>
    b.repr ⟨monomialSymm R μ, monomialSymm_mem_symmetricFunctionsDeg R μ⟩ l
  have hPM : P * monomialTransition R (esymmPartFun R) = 1 := by
    ext μ ν
    have h := congrArg (fun g : symmetricFunctionsDeg R n =>
      coeff (partitionExp ν) (g : MvPowerSeries ℕ R))
      (b.sum_repr ⟨monomialSymm R μ, monomialSymm_mem_symmetricFunctionsDeg R μ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hb, map_sum, map_smul, smul_eq_mul,
      coeff_partitionExp_monomialSymm_eq_ite_eq] at h
    rwa [Matrix.mul_apply, Matrix.one_apply]
  rw [Matrix.inv_eq_left_inv hPM]
  exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hPM

/-- The coordinates of `e_λ` in the family `(e_κ)_{κ ⊢ n}` are those of a basis vector. -/
theorem basisCoord_esymmPartFun_esymmPartFun {n : ℕ} (l κ : n.Partition) :
    basisCoord R (esymmPartFun R) (esymmPartFun R l) κ = if l = κ then 1 else 0 := by
  have := congrFun (congrFun (monomialTransition_esymmPartFun_mul_inv R n) l) κ
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  exact this

/-- The coordinates in degree `m` of a series homogeneous of degree `n ≠ m` vanish. -/
theorem basisCoord_eq_zero_of_mem_homogeneousSeries {m n : ℕ} (hmn : m ≠ n)
    {f : MvPowerSeries ℕ R} (hf : f ∈ homogeneousSeries R n) (b : m.Partition → MvPowerSeries ℕ R)
    (κ : m.Partition) : basisCoord R b f κ = 0 := by
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [coeff_eq_zero_of_mem_homogeneousSeries R hf (by rwa [degree_partitionExp]), zero_mul]

/-- `ω(e_λ) = h_λ` for every partition `λ` (p. 296). -/
@[enumerative_combinatorics "lem_7_6_p296_omega_esymmPart"]
theorem omegaInvolution_esymmPartFun {n : ℕ} (μ : n.Partition) :
    omegaInvolution R (esymmPartFun R μ) = hsymmPartFun R μ := by
  ext d
  change ∑ κ : d.degree.Partition,
    basisCoord R (esymmPartFun R) (esymmPartFun R μ) κ * coeff d (hsymmPartFun R κ) =
      coeff d (hsymmPartFun R μ)
  by_cases hd : d.degree = n
  · generalize d.degree = m at hd ⊢
    subst hd
    rw [Finset.sum_eq_single μ (fun κ _ hκ => by
      rw [basisCoord_esymmPartFun_esymmPartFun, if_neg (Ne.symm hκ), zero_mul])
      (fun h => absurd (Finset.mem_univ μ) h),
      basisCoord_esymmPartFun_esymmPartFun, if_pos rfl, one_mul]
  · rw [coeff_eq_zero_of_mem_homogeneousSeries R
      (Submodule.mem_inf.mp (hsymmPartFun_mem_symmetricFunctionsDeg R μ)).2 hd]
    generalize d.degree = m at hd ⊢
    refine Finset.sum_eq_zero fun κ _ => ?_
    rw [basisCoord_eq_zero_of_mem_homogeneousSeries R hd
      (Submodule.mem_inf.mp (esymmPartFun_mem_symmetricFunctionsDeg R μ)).2, zero_mul]

/-- Induction over `Λ_R` along its spanning family `e_λ`, `λ ∈ Par`. -/
theorem symmetricFunctions_induction_esymmPartFun {P : MvPowerSeries ℕ R → Prop}
    (h0 : P 0) (hadd : ∀ f g, P f → P g → P (f + g)) (hsmul : ∀ (r : R) f, P f → P (r • f))
    (he : ∀ l : Par, P (esymmPartFun R l.2)) {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctions R) : P f := by
  obtain ⟨b, hb⟩ := exists_basis_symmetricFunctions_esymmPartFun R
  have hmem : (⟨f, hf⟩ : symmetricFunctions R) ∈ Submodule.span R (Set.range b) := by
    rw [b.span_eq]
    trivial
  change P (⟨f, hf⟩ : symmetricFunctions R).1
  refine Submodule.span_induction (p := fun x _ => P x.1) ?_ h0
    (fun x y _ _ hx hy => hadd _ _ hx hy) (fun r x _ hx => hsmul r _ hx) hmem
  rintro x ⟨l, rfl⟩
  rw [hb]
  exact he l

/-- `e_λ e_μ = e_{λ ∪ μ}` and `h_λ h_μ = h_{λ ∪ μ}`, where `λ ∪ μ` has the parts of `λ` and of
`μ`. -/
theorem exists_esymmPartFun_mul_and_hsymmPartFun_mul {m n : ℕ} (l : m.Partition)
    (μ : n.Partition) : ∃ ν : (m + n).Partition,
      esymmPartFun R l * esymmPartFun R μ = esymmPartFun R ν ∧
      hsymmPartFun R l * hsymmPartFun R μ = hsymmPartFun R ν := by
  refine ⟨⟨l.parts + μ.parts, fun hi => (Multiset.mem_add.mp hi).elim l.parts_pos μ.parts_pos,
    by rw [Multiset.sum_add, l.parts_sum, μ.parts_sum]⟩, ?_, ?_⟩ <;>
  simp only [esymmPartFun, hsymmPartFun, Multiset.map_add, Multiset.prod_add]

/-- `ω(e_λ g) = h_λ ω(g)` for `g ∈ Λ_R`. -/
theorem omegaInvolution_esymmPartFun_mul {m : ℕ} (l : m.Partition) {g : MvPowerSeries ℕ R}
    (hg : g ∈ symmetricFunctions R) :
    omegaInvolution R (esymmPartFun R l * g) = hsymmPartFun R l * omegaInvolution R g := by
  refine symmetricFunctions_induction_esymmPartFun R
    (P := fun g => omegaInvolution R (esymmPartFun R l * g) =
      hsymmPartFun R l * omegaInvolution R g) (by simp) ?_ ?_ ?_ hg
  · intro f g hf hg
    rw [mul_add, map_add, map_add, hf, hg, mul_add]
  · intro r f hf
    rw [mul_smul_comm, map_smul, map_smul, hf, mul_smul_comm]
  · intro k
    obtain ⟨ν, he, hh⟩ := exists_esymmPartFun_mul_and_hsymmPartFun_mul R l k.2
    rw [he, omegaInvolution_esymmPartFun, omegaInvolution_esymmPartFun, hh]

/-- `ω` maps `Λ_R` into `Λ_R`, is multiplicative and unital on `Λ_R`, and `ω(e_n) = h_n` for
every `n ≥ 1` (p. 296): it is the book's algebra endomorphism of `Λ`. -/
@[enumerative_combinatorics "lem_7_6_p296_omega_spec"]
theorem omega_spec :
    (∀ f ∈ symmetricFunctions R, omegaInvolution R f ∈ symmetricFunctions R) ∧
    (∀ f ∈ symmetricFunctions R, ∀ g ∈ symmetricFunctions R,
      omegaInvolution R (f * g) = omegaInvolution R f * omegaInvolution R g) ∧
    omegaInvolution R 1 = 1 ∧
    ∀ n, 1 ≤ n → omegaInvolution R (esymmFun R n) = hsymmFun R n := by
  refine ⟨fun f hf => ?_, fun f hf g hg => ?_, ?_, fun n hn => ?_⟩
  · refine symmetricFunctions_induction_esymmPartFun R
      (P := fun f => omegaInvolution R f ∈ symmetricFunctions R) (by simp) ?_ ?_ ?_ hf
    · intro f g hf hg
      rw [map_add]
      exact add_mem hf hg
    · intro r f hf
      rw [map_smul]
      exact Subalgebra.smul_mem _ hf r
    · intro l
      rw [omegaInvolution_esymmPartFun]
      exact (Submodule.mem_inf.mp (hsymmPartFun_mem_symmetricFunctionsDeg R l.2)).1
  · refine symmetricFunctions_induction_esymmPartFun R
      (P := fun f => omegaInvolution R (f * g) = omegaInvolution R f * omegaInvolution R g)
      (by simp) ?_ ?_ ?_ hf
    · intro f f' hf hf'
      rw [add_mul, map_add, map_add, hf, hf', add_mul]
    · intro r f hf
      rw [smul_mul_assoc, map_smul, map_smul, hf, smul_mul_assoc]
    · intro l
      rw [omegaInvolution_esymmPartFun_mul R l.2 hg, omegaInvolution_esymmPartFun]
  · have h1 : esymmPartFun R (⟨0, by simp, by simp⟩ : (0 : ℕ).Partition) = 1 := by
      simp [esymmPartFun]
    conv_lhs => rw [← h1]
    rw [omegaInvolution_esymmPartFun]
    simp [hsymmPartFun]
  · have hn0 : n ≠ 0 := by omega
    have he : esymmPartFun R (Nat.Partition.indiscrete n) = esymmFun R n := by
      simp [esymmPartFun, Nat.Partition.indiscrete_parts hn0]
    rw [← he, omegaInvolution_esymmPartFun]
    simp [hsymmPartFun, Nat.Partition.indiscrete_parts hn0]

/-- An `R`-algebra endomorphism `φ` of `Λ_R` with `φ(e_n) = h_n` for every `n ≥ 1` agrees with `ω`
on `Λ_R` (p. 296: an algebra endomorphism of `Λ` is determined by its values on the `e_n`). -/
@[enumerative_combinatorics "lem_7_6_p296_omega_unique"]
theorem eq_omega_of_algHom (φ : symmetricFunctions R →ₐ[R] symmetricFunctions R)
    (hφ : ∀ n, 1 ≤ n → ∀ he : esymmFun R n ∈ symmetricFunctions R,
      (φ ⟨esymmFun R n, he⟩ : MvPowerSeries ℕ R) = hsymmFun R n)
    (f : symmetricFunctions R) :
    (φ f : MvPowerSeries ℕ R) = omegaInvolution R f := by
  obtain ⟨h1, h2, h3, h4⟩ := omega_spec R
  let ω' : symmetricFunctions R →ₐ[R] symmetricFunctions R :=
    { toFun := fun f => ⟨omegaInvolution R f, h1 f f.2⟩
      map_one' := Subtype.ext h3
      map_mul' := fun f g => Subtype.ext (h2 f f.2 g g.2)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun f g => Subtype.ext (map_add _ _ _)
      commutes' := fun r => Subtype.ext (by
        change omegaInvolution R (algebraMap R (MvPowerSeries ℕ R) r) =
          algebraMap R (MvPowerSeries ℕ R) r
        rw [Algebra.algebraMap_eq_smul_one, map_smul, h3]) }
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_mvPolynomial_symmetricFunctions R
  have hcomp : φ.comp ψ.toAlgHom = ω'.comp ψ.toAlgHom := by
    refine MvPolynomial.algHom_ext fun n => Subtype.ext ?_
    have hX : ψ (MvPolynomial.X n) = ⟨esymmFun R n, hψ n ▸ (ψ (MvPolynomial.X n)).2⟩ :=
      Subtype.ext (hψ n)
    change (φ (ψ (MvPolynomial.X n)) : MvPowerSeries ℕ R) =
      omegaInvolution R (ψ (MvPolynomial.X n))
    rw [hX, hφ n n.pos]
    exact (h4 n n.pos).symm
  have := AlgHom.congr_fun hcomp (ψ.symm f)
  rw [AlgHom.comp_apply, AlgHom.comp_apply,
    show ψ.toAlgHom (ψ.symm f) = f from ψ.apply_symm_apply f] at this
  exact congrArg Subtype.val this

end EnumerativeCombinatorics
