/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.DetDenominator
public import EnumerativeCombinatorics.GLRepresentation.Character.LaurentMonomial
public import EnumerativeCombinatorics.GLRepresentation.Character.TorusWeightSpace

/-!
# The torus weight decomposition of a rational representation

A rational representation `φ` of `GL(n, ℂ)` on a finite-dimensional space `V` is the internal
direct sum of its torus weight spaces `V_a`, `a ∈ ℤ^n` (used on p. 442 of Stanley, *Enumerative
Combinatorics* Vol. 2, Appendix 2 to Chapter 7).

The proof: by the determinant denominator of the matrix coefficients, every matrix coefficient
`θ ↦ f(φ(diag θ) v)` is a Laurent polynomial in `θ ∈ (ℂ*)^n`, so
`φ(diag θ) v = ∑_{a ∈ S} θ^a w_a` for finitely many `a` and vectors `w_a`. Expanding
`φ(diag θ) φ(diag θ') v = φ(diag (θ θ')) v` in `θ'` and comparing coefficients of the
independent Laurent monomials gives `φ(diag θ) w_a = θ^a w_a`, that is `w_a ∈ V_a`; and `θ = 1`
gives `v = ∑_a w_a`. Independence of the `V_a` is a separate lemma.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Module

noncomputable section

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

variable [FiniteDimensional ℂ V]

section

/-- `diag(θ θ') = diag(θ) diag(θ')`. -/
theorem diagGL_mul (θ θ' : Fin n → ℂˣ) : diagGL (θ * θ') = diagGL θ * diagGL θ' := by
  simp [diagGL, map_mul]

/-- The diagonal matrix with all entries `1` is the identity. -/
theorem diagGL_one : diagGL (1 : Fin n → ℂˣ) = 1 := by
  simp [diagGL]

/-- The monomial `θ^a` is multiplicative in `θ`: `(θ θ')^a = θ^a θ'^a`. -/
theorem monoEval_mul (θ θ' : Fin n → ℂˣ) (a : Fin n →₀ ℤ) :
    monoEval (θ * θ') a = monoEval θ a * monoEval θ' a := by
  simp only [monoEval, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, Units.val_mul]

/-- Every monomial evaluates to `1` at `θ = (1, …, 1)`. -/
theorem monoEval_one (a : Fin n →₀ ℤ) : monoEval (1 : Fin n → ℂˣ) a = 1 := by
  simp [monoEval]

/-- `θ^(a + b) = θ^a θ^b`. -/
theorem monoEval_add (θ : Fin n → ℂˣ) (a b : Fin n →₀ ℤ) :
    monoEval θ (a + b) = monoEval θ a * monoEval θ b := by
  simp only [monoEval, Finsupp.coe_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib,
    Units.val_mul]

/-- On a monomial with exponents in `ℕ`, `monoEval` is the usual monomial evaluation. -/
theorem monoEval_mapRange_natCast (θ : Fin n → ℂˣ) (s : Fin n →₀ ℕ) :
    monoEval θ (s.mapRange (↑) Nat.cast_zero) = ∏ i, (θ i : ℂ) ^ s i := by
  simp [monoEval, Units.coe_prod]

/-- On the constant exponent vector `(N, …, N)`, `monoEval` is `(θ_1 ⋯ θ_n)^N`. -/
theorem monoEval_const (θ : Fin n → ℂˣ) (N : ℕ) :
    monoEval θ (Finsupp.equivFunOnFinite.symm fun _ => (N : ℤ)) = (∏ i, (θ i : ℂ)) ^ N := by
  simp [monoEval, Units.coe_prod, Finset.prod_pow]

/-- The entries of `diag(θ_1, …, θ_n)` are `θ_i` on the diagonal and `0` off it. -/
theorem eval_glEntries_diagGL (θ : Fin n → ℂˣ) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    eval (glEntries (diagGL θ)) p =
      eval (fun i => (θ i : ℂ))
        (bind₁ (fun ij : Fin n × Fin n => if ij.1 = ij.2 then X ij.1 else 0) p) := by
  have h : ∀ (x : Fin n → ℂ) (F : Fin n × Fin n → MvPolynomial (Fin n) ℂ),
      eval x (bind₁ F p) = eval (fun ij => eval x (F ij)) p := fun x F => by
    simpa [coe_aeval_eq_eval] using aeval_bind₁ x F p
  rw [h]
  refine congrArg (fun x => eval x p) (funext fun ij => ?_)
  obtain ⟨i, j⟩ := ij
  by_cases hij : i = j <;> simp [glEntries, coe_diagGL, hij]

/-- On the diagonal torus, every matrix coefficient `θ ↦ f(φ(diag θ) v)` of a rational
representation is a Laurent polynomial in `θ`. -/
theorem exists_laurent_matrixCoeff {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) (v : V) (f : Dual ℂ V) :
    ∃ L : (Fin n →₀ ℤ) →₀ ℂ, ∀ θ : Fin n → ℂˣ,
      f (ρ (diagGL θ) v) = L.sum fun a c => c * monoEval θ a := by
  obtain ⟨N, hN⟩ := exists_det_pow_mul_eq_eval_of_isRationalRep hρ
  obtain ⟨p, hp⟩ := hN v f
  set q : MvPolynomial (Fin n) ℂ :=
    bind₁ (fun ij : Fin n × Fin n => if ij.1 = ij.2 then X ij.1 else 0) p
  set c : Fin n →₀ ℤ := Finsupp.equivFunOnFinite.symm fun _ => (N : ℤ)
  refine ⟨∑ s ∈ q.support, Finsupp.single (s.mapRange (↑) Nat.cast_zero - c) (coeff s q),
    fun θ => ?_⟩
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp only [Finsupp.sum_single_index, zero_mul]
  have hP : (∏ i, (θ i : ℂ)) ^ N ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (θ i).ne_zero)
  apply mul_left_cancel₀ hP
  have h1 := hp (diagGL θ)
  rw [coe_diagGL, Matrix.det_diagonal, eval_glEntries_diagGL] at h1
  rw [h1, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h2 := monoEval_add θ (s.mapRange (↑) Nat.cast_zero - c) c
  rw [sub_add_cancel, monoEval_mapRange_natCast, monoEval_const] at h2
  rw [h2]
  ring

/-- The torus expansion of a vector: `φ(diag θ) v = ∑_{a ∈ S} θ^a w_a` for a finite set `S` of
weights and vectors `w_a`. -/
theorem exists_torus_expansion {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) (v : V) :
    ∃ (S : Finset (Fin n →₀ ℤ)) (w : (Fin n →₀ ℤ) → V),
      ∀ θ : Fin n → ℂˣ, ρ (diagGL θ) v = ∑ a ∈ S, monoEval θ a • w a := by
  classical
  let b := Module.finBasis ℂ V
  choose L hL using fun i => exists_laurent_matrixCoeff hρ v (b.coord i)
  refine ⟨Finset.univ.biUnion fun i => (L i).support, fun a => ∑ i, L i a • b i, fun θ => ?_⟩
  conv_lhs => rw [← b.sum_repr (ρ (diagGL θ) v)]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [← b.coord_apply, hL i θ, Finsupp.sum_of_support_subset (L i)
    (Finset.subset_biUnion_of_mem (fun i => (L i).support) (Finset.mem_univ i))
    (fun a c => c * monoEval θ a) (fun _ _ => zero_mul _)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Vector-valued independence of Laurent monomials on the torus: if
`∑_{a ∈ S} θ^a D_a = 0` for every `θ ∈ (ℂ*)^n`, then every `D_a = 0`. -/
theorem eq_zero_of_sum_monoEval_smul_eq_zero {S : Finset (Fin n →₀ ℤ)}
    {D : (Fin n →₀ ℤ) → V} (h : ∀ θ : Fin n → ℂˣ, ∑ a ∈ S, monoEval θ a • D a = 0) :
    ∀ a ∈ S, D a = 0 := by
  intro a ha
  refine (Module.forall_dual_apply_eq_zero_iff ℂ (D a)).1 fun f => ?_
  refine eq_zero_of_sum_mul_monoEval_eq_zero (c := fun a => f (D a)) (fun θ => ?_) a ha
  simpa [map_sum, mul_comm] using congrArg f (h θ)

end

/-- A rational representation is the internal direct sum of its torus weight spaces `V_a`,
`a ∈ ℤ^n`: every `v ∈ V` is in exactly one way a finite sum `∑_a v_a` with `v_a ∈ V_a`
(Mathlib: `DirectSum.IsInternal`). -/
@[enumerative_combinatorics "lem_7A2_p442_torus_weight_decomposition"]
theorem isInternal_torusWeightSpace {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) : DirectSum.IsInternal (torusWeightSpace ρ) := by
  classical
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_torusWeightSpace ρ, eq_top_iff.2 fun v _ => ?_⟩
  obtain ⟨S, w, hw⟩ := exists_torus_expansion hρ v
  have key : ∀ θ, ∀ a ∈ S, ρ (diagGL θ) (w a) - monoEval θ a • w a = 0 := by
    intro θ
    refine eq_zero_of_sum_monoEval_smul_eq_zero fun θ' => ?_
    have h1 : ρ (diagGL (θ * θ')) v = ∑ a ∈ S, monoEval θ' a • ρ (diagGL θ) (w a) := by
      rw [diagGL_mul, map_mul, Module.End.mul_apply, hw θ', map_sum]
      simp only [map_smul]
    have h2 := hw (θ * θ')
    simp only [smul_sub, Finset.sum_sub_distrib, ← h1, h2, sub_eq_zero, monoEval_mul,
      smul_smul]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have hmem : ∀ a ∈ S, w a ∈ torusWeightSpace ρ a := fun a ha =>
    Submodule.mem_iInf _ |>.2 fun θ =>
      Module.End.mem_eigenspace_iff.2 (sub_eq_zero.1 (key θ a ha))
  have hv := hw 1
  simp only [diagGL_one, map_one, Module.End.one_apply, monoEval_one, one_smul] at hv
  rw [hv]
  exact Submodule.sum_mem _ fun a ha => Submodule.mem_iSup_of_mem a (hmem a ha)

end

end EnumerativeCombinatorics
