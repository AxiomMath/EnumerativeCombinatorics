/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalHom
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalTable
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial
public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.Omega.Involution
public import EnumerativeCombinatorics.Partition.QExponential

/-!
# The `q`-exponential specialization

The `q`-exponential specialization `ex_q` of Stanley, *Enumerative Combinatorics* Vol. 2, p. 305,
is defined (`qExpSpecialization`) by the `h`-coordinates of each graded piece:
`ex_q(f) = ∑_n ∑_{λ ⊢ n} c_λ tⁿ / ((λ_1)! (λ_2)! ⋯)`, where
`c_λ = basisCoord ℚ (hsymmPartFun ℚ) f λ`.
This file proves that it is the substitution `x_i = (1 - q) q^{i-1} t` on `Λ` (7.28), that on `Λⁿ`
it is `(1 - q)ⁿ tⁿ ps(f)` (7.29), and that it is a unital ring homomorphism on `Λ` with
`ex_q(h_n) = tⁿ/(n)!`.

The substitution (`geomSubst`) is handled through the principal specialization: the coefficient of
`tⁿ` in `geomSubst f` is `ps(fₙ) (1 - q)ⁿ`, `fₙ` the degree-`n` part of `f`
(`coeff_geomSubst`). Since `ps` is multiplicative on series of bounded degree, so is `geomSubst`.
The transition matrix from the `h_λ` to the `m_μ` is invertible over `ℚ`, as the `h_λ` form a basis
of `Λⁿ_ℚ`, so `basisCoord` gives the true `h`-coordinates on `Λⁿ_ℚ`; with
`ps(h_λ) (1 - q)ⁿ = 1 / ((λ_1)! (λ_2)! ⋯)` this identifies `ex_q` with `geomSubst` on `Λ`.

## Main results

* `EnumerativeCombinatorics.coeff_geomSubst`: `[tⁿ] geomSubst f = ps(fₙ) (1 - q)ⁿ`.
* `EnumerativeCombinatorics.geomSubst_mul`: `geomSubst` is multiplicative.
* `EnumerativeCombinatorics.eq_sum_basisCoord_hsymmPartFun_smul`: on `Λⁿ_ℚ`,
  `f = ∑_λ c_λ h_λ` with the coordinates `basisCoord`.
* `EnumerativeCombinatorics.qExpSpecialization_eq_geomSubst_of_mem`: (7.28).
* `EnumerativeCombinatorics.qExpSpecialization_eq_principalSpecialization_of_mem`: (7.29).
* `EnumerativeCombinatorics.qExpSpecialization_add`, `qExpSpecialization_mul_of_mem`,
  `qExpSpecialization_one`, `qExpSpecialization_hsymmFun`: `ex_q` is a unital ring homomorphism
  on `Λ` with `ex_q(h_n) = tⁿ/(n)!`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

section GeomSubst

/-- A monomial `x^d` with `∑ i dᵢ ≤ k` involves only the variables `x_0, …, x_k`. -/
theorem support_subset_range_of_sum_mul_le {d : ℕ →₀ ℕ} {k : ℕ}
    (h : (d.sum fun i e => i * e) ≤ k) : d.support ⊆ range (k + 1) := by
  intro i hi
  rw [mem_range, Nat.lt_succ_iff]
  calc i ≤ i * d i :=
        Nat.le_mul_of_pos_right i (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    _ ≤ d.sum fun i e => i * e :=
      Finset.single_le_sum (f := fun i => i * d i) (fun _ _ => Nat.zero_le _) hi
    _ ≤ k := h

/-- `d` lies in `(range (k + 1)).finsuppAntidiag n` iff `d` has degree `n` and is supported on
`range (k + 1)`. -/
theorem mem_finsuppAntidiag_range_iff {d : ℕ →₀ ℕ} {n k : ℕ} :
    d ∈ (range (k + 1)).finsuppAntidiag n ↔ d.degree = n ∧ d.support ⊆ range (k + 1) := by
  rw [mem_finsuppAntidiag]
  have key : d.support ⊆ range (k + 1) → (range (k + 1)).sum d = d.degree := fun h => by
    rw [Finsupp.degree_apply]
    exact (Finset.sum_subset h fun i _ hi => by simpa using hi).symm
  exact ⟨fun ⟨h1, h2⟩ => ⟨(key h2).symm.trans h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(key h2).trans h1, h2⟩⟩

/-- The coefficient of `tⁿ` in `geomSubst f` is `ps(fₙ) (1 - q)ⁿ`, `fₙ` the degree-`n` part of
`f`. -/
theorem coeff_geomSubst (f : MvPowerSeries ℕ ℚ) (n : ℕ) :
    PowerSeries.coeff n (geomSubst f) =
      principalSpecialization ℚ (homogeneousComponent n f) * (1 - PowerSeries.X) ^ n := by
  classical
  ext k
  set T := (range (k + 1)).finsuppAntidiag n with hT
  rw [geomSubst, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
  swap
  · intro d hd
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hd
    obtain ⟨⟨h1, h2⟩, -⟩ := hd
    exact mem_finsuppAntidiag_range_iff.mpr ⟨h1, support_subset_range_of_sum_mul_le h2⟩
  have hps : ∀ j ∈ range (k + 1), PowerSeries.coeff j
      (principalSpecialization ℚ (homogeneousComponent n f)) =
        ∑ d ∈ T, if (d.sum fun i e => i * e) = j then coeff d f else 0 := by
    intro j hj
    rw [principalSpecialization, PowerSeries.coeff_mk,
      finsum_eq_sum_of_support_subset _ (s := T) ?_]
    · refine Finset.sum_congr rfl fun d hd => ?_
      rw [coeff_homogeneousComponent, if_pos (mem_finsuppAntidiag_range_iff.mp hd).1]
    · intro d hd
      rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hd
      obtain ⟨h1, h2⟩ := hd
      rw [coeff_homogeneousComponent, ite_eq_right_iff, not_forall] at h2
      obtain ⟨h3, -⟩ := h2
      refine mem_finsuppAntidiag_range_iff.mpr ⟨h3, support_subset_range_of_sum_mul_le ?_⟩
      rw [h1]
      exact Nat.lt_succ_iff.mp (mem_range.mp hj)
  symm
  rw [Finset.sum_congr rfl fun j hj => by rw [hps j hj]]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff, (mem_finsuppAntidiag_range_iff.mp hd).1, true_and]

end GeomSubst

section Coordinates

/-- Summing the entries `l.getD i 0` over `i < l.length` gives the sum of the list `l`. -/
theorem sum_range_length_getD (l : List ℕ) : ∑ i ∈ range l.length, l.getD i 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ← ih]
    simp [add_comm]

variable {R : Type*} [CommRing R]

/-- The coordinates `basisCoord` of `f` only see the degree-`n` part of `f`. -/
theorem basisCoord_homogeneousComponent {n : ℕ} (b : n.Partition → MvPowerSeries ℕ R)
    (f : MvPowerSeries ℕ R) (lam : n.Partition) :
    basisCoord R b (homogeneousComponent n f) lam = basisCoord R b f lam := by
  simp only [basisCoord, coeff_homogeneousComponent, degree_partitionExp, if_true]

/-- The transition matrix from the `h_λ` to the `m_μ` is invertible over `ℚ`. -/
theorem isUnit_det_monomialTransition_hsymmPartFun (n : ℕ) :
    IsUnit (monomialTransition ℚ (hsymmPartFun ℚ : n.Partition → MvPowerSeries ℕ ℚ)).det := by
  classical
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  obtain ⟨b, hb⟩ := exists_basis_hsymmPartFun ℚ n
  let c : symmetricFunctionsDeg ℚ n →ₗ[ℚ] (n.Partition → ℚ) :=
    LinearMap.pi fun μ => (coeff (partitionExp μ)).comp (Submodule.subtype _)
  have hc : LinearMap.ker c = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    rw [eq_sum_coeff_partitionExp_smul_monomialSymm ℚ x.2]
    refine Finset.sum_eq_zero fun μ _ => ?_
    have := congrFun hx μ
    simp only [c, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      Pi.zero_apply] at this
    simp [this]
  have hrow : (monomialTransition ℚ (hsymmPartFun ℚ : n.Partition → MvPowerSeries ℕ ℚ)).row =
      c ∘ b := by
    funext lam μ
    simp [c, monomialTransition, Matrix.row, hb]
  rw [hrow]
  exact b.linearIndependent.map' c hc

/-- On `Λⁿ_ℚ`, `basisCoord` gives the coordinates in the basis `h_λ`:
`f = ∑_{λ ⊢ n} c_λ h_λ` with `c_λ = basisCoord ℚ (hsymmPartFun ℚ) f λ`. -/
theorem eq_sum_basisCoord_hsymmPartFun_smul {n : ℕ} {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctionsDeg ℚ n) :
    f = ∑ lam : n.Partition, basisCoord ℚ (hsymmPartFun ℚ) f lam • hsymmPartFun ℚ lam := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_hsymmPartFun ℚ n
  set M := monomialTransition ℚ (hsymmPartFun ℚ : n.Partition → MvPowerSeries ℕ ℚ)
  set a := b.repr ⟨f, hf⟩
  have hfa : f = ∑ lam, a lam • hsymmPartFun ℚ lam := by
    have := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    rw [Submodule.coe_sum] at this
    simpa [hb] using this.symm
  have hcoeff : (fun μ => coeff (partitionExp μ) f) = Matrix.vecMul a M := by
    funext μ
    conv_lhs => rw [hfa]
    simp [map_sum, Matrix.vecMul, dotProduct, M, monomialTransition]
  have hc : ∀ lam, basisCoord ℚ (hsymmPartFun ℚ) f lam = a lam := by
    intro lam
    have : basisCoord ℚ (hsymmPartFun ℚ) f lam =
        Matrix.vecMul (fun μ => coeff (partitionExp μ) f) M⁻¹ lam := rfl
    rw [this, hcoeff, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ (isUnit_det_monomialTransition_hsymmPartFun n), Matrix.vecMul_one]
  conv_lhs => rw [hfa]
  simp only [hc]

end Coordinates

section Values

/-- For a multiset `s` of naturals, `(1 - q)^{∑ s} ∏_{i ∈ s} 1 / ∏_{j=1}^{i} (1 - q^j)` equals
`1 / ∏_{i ∈ s} (i)!`, with `(i)!` the `q`-factorial. -/
theorem prod_inv_prod_Icc_mul_one_sub_X_pow_sum (s : Multiset ℕ) :
    (s.map fun i => (∏ j ∈ Icc 1 i, (1 - PowerSeries.X ^ j : PowerSeries ℚ))⁻¹).prod *
        (1 - PowerSeries.X) ^ s.sum =
      ((s.map fun i => ((qFactorial ℚ i : Polynomial ℚ) : PowerSeries ℚ)).prod)⁻¹ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add, Multiset.map_cons,
      Multiset.prod_cons, PowerSeries.mul_inv_rev, ← ih,
      ← (one_sub_X_pow_mul_inv_eq_inv_qFactorial a).2,
      prod_Icc_one_eq_prod_range (fun j => (1 - PowerSeries.X ^ j : PowerSeries ℚ))]
    ring

/-- `ps(h_λ) (1 - q)ⁿ = 1 / ((λ_1)! (λ_2)! ⋯)` for `λ ⊢ n`. -/
theorem principalSpecialization_hsymmPartFun_mul_one_sub_X_pow {n : ℕ} (lam : n.Partition) :
    principalSpecialization ℚ (hsymmPartFun ℚ lam) * (1 - PowerSeries.X) ^ n =
      ((lam.parts.map fun i => ((qFactorial ℚ i : Polynomial ℚ) : PowerSeries ℚ)).prod)⁻¹ := by
  rw [principalSpecialization_hsymmPart, ← prod_inv_prod_Icc_mul_one_sub_X_pow_sum, lam.parts_sum]

/-- For the one-part partition `(n)`, `h_{(n)} = h_n`. -/
theorem hsymmPartFun_indiscrete (R : Type*) [CommRing R] (n : ℕ) :
    hsymmPartFun R (Nat.Partition.indiscrete n) = hsymmFun R n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [hsymmFun_zero, hsymmPartFun]
    simp
  · rw [hsymmPartFun, Nat.Partition.indiscrete_parts hn]
    simp

/-- `ps(h_n) (1 - q)ⁿ = 1 / (n)!`. -/
theorem principalSpecialization_hsymmFun_mul_one_sub_X_pow (n : ℕ) :
    principalSpecialization ℚ (hsymmFun ℚ n) * (1 - PowerSeries.X) ^ n =
      ((qFactorial ℚ n : Polynomial ℚ) : PowerSeries ℚ)⁻¹ := by
  rw [← hsymmPartFun_indiscrete, principalSpecialization_hsymmPartFun_mul_one_sub_X_pow]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [qFactorial]
  · rw [Nat.Partition.indiscrete_parts hn]
    simp

end Values

section Main

/-- The degree-`n` part of a product. -/
theorem homogeneousComponent_mul_eq_sum {R : Type*} [CommRing R] (f g : MvPowerSeries ℕ R)
    (n : ℕ) : homogeneousComponent n (f * g) =
      ∑ p ∈ antidiagonal n, homogeneousComponent p.1 f * homogeneousComponent p.2 g := by
  classical
  ext d
  rw [coeff_homogeneousComponent, map_sum]
  simp only [coeff_mul, coeff_homogeneousComponent]
  rw [Finset.sum_comm]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun q hq => ?_
    have hq' : q.1.degree + q.2.degree = d.degree := by
      rw [← map_add, (Finset.HasAntidiagonal.mem_antidiagonal.mp hq)]
    rw [Finset.sum_eq_single (q.1.degree, q.2.degree)]
    · simp
    · rintro p - hp
      by_cases h1 : q.1.degree = p.1
      · by_cases h2 : q.2.degree = p.2
        · exact absurd (Prod.ext h1 h2).symm hp
        · simp [h2]
      · simp [h1]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (hq'.trans hd)) h
  · symm
    refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p hp => ?_
    have hq' : q.1.degree + q.2.degree = d.degree := by
      rw [← map_add, (Finset.HasAntidiagonal.mem_antidiagonal.mp hq)]
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : q.1.degree = p.1
    · by_cases h2 : q.2.degree = p.2
      · exact absurd (by rw [← hq', h1, h2, hp']) hd
      · simp [h2]
    · simp [h1]

/-- The degree-`n` part of a power series has bounded degree. -/
theorem homogeneousComponent_mem_boundedDegree {R : Type*} [CommRing R]
    (f : MvPowerSeries ℕ R) (n : ℕ) : homogeneousComponent n f ∈ boundedDegree R :=
  ⟨n, fun d hd => by rw [coeff_homogeneousComponent, if_neg hd.ne']⟩

/-- `ps` commutes with finite sums of series of bounded degree. -/
theorem principalSpecialization_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    {F : ι → MvPowerSeries ℕ R} (hF : ∀ i ∈ s, F i ∈ boundedDegree R) :
    principalSpecialization R (∑ i ∈ s, F i) = ∑ i ∈ s, principalSpecialization R (F i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using principalSpecialization_zero R
  | cons a s ha ih =>
    rw [sum_cons, sum_cons, principalSpecialization_add _ (hF a (mem_cons_self a s))
      (sum_mem fun i hi => hF i (mem_cons_of_mem hi)), ih fun i hi => hF i (mem_cons_of_mem hi)]

/-- The substitution `x_i = (1 - q) qⁱ t` is multiplicative. -/
theorem geomSubst_mul (f g : MvPowerSeries ℕ ℚ) :
    geomSubst (f * g) = geomSubst f * geomSubst g := by
  ext n : 1
  rw [coeff_geomSubst, PowerSeries.coeff_mul, homogeneousComponent_mul_eq_sum]
  rw [principalSpecialization_sum _ fun p _ => mul_mem
      (homogeneousComponent_mem_boundedDegree _ _) (homogeneousComponent_mem_boundedDegree _ _),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [principalSpecialization_mul _ (homogeneousComponent_mem_boundedDegree _ _)
      (homogeneousComponent_mem_boundedDegree _ _), coeff_geomSubst, coeff_geomSubst,
    ← (Finset.HasAntidiagonal.mem_antidiagonal.mp hp), pow_add]
  ring

/-- On `Λ`, `ex_q` is the substitution `geomSubst`, `x_i = (1 - q) qⁱ t` (7.28). -/
theorem qExpSpecialization_eq_geomSubst_of_mem {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctions ℚ) : qExpSpecialization f = geomSubst f := by
  ext n : 1
  rw [coeff_geomSubst, qExpSpecialization, PowerSeries.coeff_mk]
  have hmem := homogeneousComponent_mem_symmetricFunctionsDeg hf n
  have hb : ∀ lam : n.Partition, hsymmPartFun ℚ lam ∈ boundedDegree ℚ := fun lam =>
    (hsymmPartFun_mem_symmetricFunctionsDeg ℚ lam).1.2
  rw [eq_sum_basisCoord_hsymmPartFun_smul hmem,
    principalSpecialization_sum _ fun lam _ => Subalgebra.smul_mem _ (hb lam) _,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Algebra.smul_def, principalSpecialization_mul _ (Subalgebra.algebraMap_mem _ _) (hb lam),
    principalSpecialization_algebraMap, mul_assoc,
    principalSpecialization_hsymmPartFun_mul_one_sub_X_pow, basisCoord_homogeneousComponent]

/-- On `Λⁿ`, `ex_q(f) = (1 - q)ⁿ ps(f) tⁿ` (7.29). -/
theorem qExpSpecialization_eq_principalSpecialization_of_mem {n : ℕ} {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctionsDeg ℚ n) :
    qExpSpecialization f =
      PowerSeries.C ((1 - PowerSeries.X : PowerSeries ℚ) ^ n * principalSpecialization ℚ f) *
        PowerSeries.X ^ n := by
  have hhom : homogeneousComponent n f = f := (LinearMap.mem_eqLocus.mp hf.2).symm
  rw [qExpSpecialization_eq_geomSubst_of_mem hf.1]
  ext m : 1
  rw [coeff_geomSubst, PowerSeries.coeff_C_mul_X_pow]
  split_ifs with hm
  · rw [hm, hhom, mul_comm]
  · have h0 : homogeneousComponent m f = 0 := by
      ext d
      rw [coeff_homogeneousComponent, ← hhom, coeff_homogeneousComponent, map_zero]
      split_ifs with h1 h2 <;> first | rfl | exact absurd (h1.symm.trans h2) hm
    rw [h0, principalSpecialization_zero, zero_mul]

/-- `ex_q` is additive. -/
theorem qExpSpecialization_add (f g : MvPowerSeries ℕ ℚ) :
    qExpSpecialization (f + g) = qExpSpecialization f + qExpSpecialization g := by
  ext n : 1
  simp only [qExpSpecialization, PowerSeries.coeff_mk, map_add, basisCoord, add_mul,
    Finset.sum_add_distrib]

/-- `ex_q` is multiplicative on symmetric functions. -/
theorem qExpSpecialization_mul_of_mem {f g : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (hg : g ∈ symmetricFunctions ℚ) :
    qExpSpecialization (f * g) = qExpSpecialization f * qExpSpecialization g := by
  rw [qExpSpecialization_eq_geomSubst_of_mem hf, qExpSpecialization_eq_geomSubst_of_mem hg,
    qExpSpecialization_eq_geomSubst_of_mem (mul_mem hf hg), geomSubst_mul]

/-- `1` is a homogeneous symmetric function of degree `0`. -/
theorem one_mem_symmetricFunctionsDeg_zero (R : Type*) [CommRing R] :
    (1 : MvPowerSeries ℕ R) ∈ symmetricFunctionsDeg R 0 := by
  refine ⟨one_mem (symmetricFunctions R), ?_⟩
  change (1 : MvPowerSeries ℕ R) = homogeneousComponent 0 1
  ext d
  rw [coeff_homogeneousComponent, coeff_one]
  by_cases hd : d = 0
  · simp [hd]
  · simp [hd, Finsupp.degree_eq_zero_iff]

/-- `ex_q(1) = 1`. -/
theorem qExpSpecialization_one : qExpSpecialization 1 = 1 := by
  rw [qExpSpecialization_eq_principalSpecialization_of_mem (one_mem_symmetricFunctionsDeg_zero ℚ),
    principalSpecialization_one]
  simp

/-- `ex_q(h_n) = tⁿ / (n)!`, with `(n)!` the `q`-factorial. -/
theorem qExpSpecialization_hsymmFun (n : ℕ) :
    qExpSpecialization (hsymmFun ℚ n) =
      PowerSeries.C ((qFactorial ℚ n : PowerSeries ℚ)⁻¹) * PowerSeries.X ^ n := by
  rw [qExpSpecialization_eq_principalSpecialization_of_mem
      (hsymmFun_mem_symmetricFunctionsDeg ℚ n), mul_comm ((1 - PowerSeries.X) ^ n),
    principalSpecialization_hsymmFun_mul_one_sub_X_pow]

end Main

end EnumerativeCombinatorics
