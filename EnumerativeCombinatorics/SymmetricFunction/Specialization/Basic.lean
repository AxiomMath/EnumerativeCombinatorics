/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Specializations of symmetric functions (Section 7.8)

The objects of Section 7.8 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999) that
are not shared with other sections: specializations of `Λ` (Definition 7.8.1, p. 301), the
involution `ω_n` of the symmetric polynomials in `n` variables (Proposition 7.8.2(b), p. 302) and
the substitution `x_i = (1 - q) q^{i-1} t` of (7.28) (p. 305).

The shared objects of Section 7.8 — `r_n` (`restrictVars`), `ps_n` (`principalSpecializationFin`),
`ps` (`principalSpecialization`), `f(1ⁿ)` (`evalOnes`), `ex` (`expSpecialization`) and `ex_q`
(`qExpSpecialization`) — and the specializations and `ω_n` are in
`EnumerativeCombinatorics.Definitions`.

`Λ_n` (p. 302) is Mathlib's `MvPolynomial.symmetricSubalgebra (Fin n) R`; the book's variables
`x_1, …, x_n` are `X 0, …, X (n - 1)`.

The series `e_k`, `h_k`, `p_k` and their products `e_λ`, `h_λ`, `p_λ` lie in the subalgebra
`boundedDegree R` of power series of bounded degree.

## Main results

* `psumFun_mem_boundedDegree`, `esymmFun_mem_boundedDegree`, `hsymmFun_mem_boundedDegree`:
  `p_k`, `e_k` and `h_k` have bounded degree.
* `psumPartFun_mem_boundedDegree`, `esymmPartFun_mem_boundedDegree`,
  `hsymmPartFun_mem_boundedDegree`: `p_λ`, `e_λ` and `h_λ` have bounded degree.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial

noncomputable section

variable (R : Type*) [CommRing R]

/-- The substitution `x_i = (1 - q) q^{i-1} t` of (7.28) (p. 305), coefficientwise, in
`ℚ[[q]][[t]]` (outer variable `t`): the coefficient of `tⁿ qᵏ` is the sum over the monomials
`x^d` of degree `n` with `∑ i dᵢ ≤ k` (`0`-indexed variables) of `[x^d] f` times the coefficient
of `q^{k - ∑ i dᵢ}` in `(1 - q)ⁿ`. -/
def geomSubst (f : MvPowerSeries ℕ ℚ) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun n => PowerSeries.mk fun k => ∑ᶠ d : ℕ →₀ ℕ,
    if d.degree = n ∧ (d.sum fun i e => i * e) ≤ k then
      MvPowerSeries.coeff d f *
        PowerSeries.coeff (k - d.sum fun i e => i * e) ((1 - PowerSeries.X : PowerSeries ℚ) ^ n)
    else 0

end

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp

variable (R : Type*) [CommRing R]

/-- A series of degree at most `N` has degree at most `M` for every `M ≥ N`. -/
theorem DegreeLE.mono {R : Type*} [CommRing R] {N M : ℕ} {f : MvPowerSeries ℕ R}
    (hf : DegreeLE R N f) (h : N ≤ M) : DegreeLE R M f :=
  fun d hd => hf d (lt_of_le_of_lt h hd)

/-- The power sum `p_k` has bounded degree. -/
theorem psumFun_mem_boundedDegree (k : ℕ) : psumFun R k ∈ boundedDegree R := by
  classical
  refine ⟨k, fun d hd => ?_⟩
  change (if k = 0 then (if d = 0 then (1 : R) else 0)
    else if ∃ i, d = single i k then 1 else 0) = 0
  split_ifs with h0 h1 h2
  · subst h1; simp at hd
  · rfl
  · obtain ⟨i, rfl⟩ := h2; simp at hd
  · rfl

/-- The elementary symmetric function `e_k` has bounded degree. -/
theorem esymmFun_mem_boundedDegree (k : ℕ) : esymmFun R k ∈ boundedDegree R := by
  classical
  refine ⟨k, fun d hd => ?_⟩
  change (if d.degree = k ∧ ∀ i, d i ≤ 1 then (1 : R) else 0) = 0
  rw [if_neg]
  rintro ⟨h, -⟩
  omega

/-- The complete homogeneous symmetric function `h_k` has bounded degree. -/
theorem hsymmFun_mem_boundedDegree (k : ℕ) : hsymmFun R k ∈ boundedDegree R := by
  refine ⟨k, fun d hd => ?_⟩
  change (if d.degree = k then (1 : R) else 0) = 0
  rw [if_neg]
  omega

/-- The power sum `p_λ` of a partition `λ` has bounded degree. -/
theorem psumPartFun_mem_boundedDegree {n : ℕ} (μ : n.Partition) :
    psumPartFun R μ ∈ boundedDegree R :=
  Subalgebra.multiset_prod_mem _ fun _ hf => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hf
    exact psumFun_mem_boundedDegree R i

/-- The elementary symmetric function `e_λ` of a partition `λ` has bounded degree. -/
theorem esymmPartFun_mem_boundedDegree {n : ℕ} (μ : n.Partition) :
    esymmPartFun R μ ∈ boundedDegree R :=
  Subalgebra.multiset_prod_mem _ fun _ hf => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hf
    exact esymmFun_mem_boundedDegree R i

/-- The complete homogeneous symmetric function `h_λ` of a partition `λ` has bounded degree. -/
theorem hsymmPartFun_mem_boundedDegree {n : ℕ} (μ : n.Partition) :
    hsymmPartFun R μ ∈ boundedDegree R :=
  Subalgebra.multiset_prod_mem _ fun _ hf => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hf
    exact hsymmFun_mem_boundedDegree R i

end EnumerativeCombinatorics
