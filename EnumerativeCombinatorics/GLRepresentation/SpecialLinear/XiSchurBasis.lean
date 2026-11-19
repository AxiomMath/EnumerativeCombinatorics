/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Basic
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.SchurPolyBasis

/-!
# The Schur basis of `Ξ_n = Λ_n / (e_n - 1)`

Appendix 2 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 445:
the classes of the Schur polynomials `s_λ(x_1, …, x_n)` with `ℓ(λ) ≤ n - 1` form a `ℂ`-basis of
the ring `Ξ_n = Λ_n / (e_n - 1)`.

Write `a_α` for the alternant and `δ = (n - 1, …, 1, 0)`. Since `e_n = x_1 ⋯ x_n`, multiplying an
alternant by `e_n^k` adds `k` to every exponent, and the bialternant formula
`a_{λ+δ} = a_δ s_λ` gives `s_ρ = e_n^k s_κ` whenever `ρ + δ = (κ + δ) + (k, …, k)`. Every
`ρ` with `ℓ(ρ) ≤ n` is of this form with `ℓ(κ) ≤ n - 1` (take `k = ρ_n`), and `[e_n] = 1` in
`Ξ_n`, so the classes `[s_κ]` span `Ξ_n`. For linear independence, the linear forms
`p ↦ ∑_{k ≤ m} [x^{κ + δ + (k, …, k)}] p` (for `m` large) kill `a_δ (e_n - 1) h` for every
`h ∈ Λ_n`, while on `a_δ s_μ = a_{μ+δ}`, `ℓ(μ) ≤ n - 1`, they take the value `δ_{κμ}`.

## Main results

* `EnumerativeCombinatorics.schurPoly_eq_esymm_pow_mul`: `s_ρ = e_n^k s_κ` when
  `ρ + δ = (κ + δ) + (k, …, k)`.
* `EnumerativeCombinatorics.exists_basis_xiSchur`: the classes `[s_λ]`, `ℓ(λ) ≤ n - 1`,
  form a basis of `Ξ_n`.

## Implementation notes

Linear independence is proved by the linear forms above instead of by comparing the
coefficients of `s_{ρ^+}` for a `ρ` with maximal `ρ_n`; both arguments use only the Schur basis
of `Λ_n` and the identity `e_n s_ρ = s_{ρ^+}`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section


namespace EnumerativeCombinatorics

section

open MvPolynomial Module

variable {n : ℕ}

/-! ### The monomial `x_1 ⋯ x_n` -/

/-- The exponent vector `(1, …, 1)` of the monomial `x_1 ⋯ x_n`. -/
noncomputable def finOnesExp (n : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm 1

/-- Every entry of `finOnesExp n` equals `1`. -/
@[simp]
theorem finOnesExp_apply (i : Fin n) : finOnesExp n i = 1 := by
  simp [finOnesExp]

/-- `e_n(x_1, …, x_n) = x_1 ⋯ x_n`. -/
theorem esymm_eq_monomial_finOnesExp (R : Type*) [CommSemiring R] (n : ℕ) :
    esymm (Fin n) R n = monomial (finOnesExp n) 1 := by
  rw [esymm_eq_sum_monomial]
  have h : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  have h' : ∑ i : Fin n, Finsupp.single i 1 = finOnesExp n :=
    Finsupp.ext fun i => by simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [h, Finset.sum_singleton, h']

/-- Adding `k` to every exponent multiplies an alternant by `(x_1 ⋯ x_n)^k`. -/
theorem alternant_add_const (R : Type*) [CommRing R] (α : Fin n → ℕ) (k : ℕ) :
    alternant R (α + fun _ => k) = monomial (k • finOnesExp n) 1 * alternant R α := by
  rw [alternant, alternant, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h : k • finOnesExp n + Finsupp.equivFunOnFinite.symm (α ∘ w) =
      Finsupp.equivFunOnFinite.symm ((α + fun _ => k) ∘ w) :=
    Finsupp.ext fun i => by simp [add_comm]
  rw [mul_smul_comm, monomial_mul, one_mul, h]

/-- The Vandermonde determinant `a_δ` is nonzero. -/
theorem alternant_staircase_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    alternant R (staircase n) ≠ 0 := by
  intro h
  have := coeff_alternant_of_strictAnti R (strictAnti_staircase (n := n))
    strictAnti_staircase
  rw [h, coeff_zero, if_pos rfl] at this
  exact zero_ne_one this

/-! ### Adding full columns -/

/-- If `ρ + δ = (κ + δ) + (k, …, k)`, then `s_ρ = e_n^k s_κ`: the diagram of `ρ` is that of `κ`
with `k` columns of length `n` added. -/
theorem schurPoly_eq_esymm_pow_mul {rho kappa : YoungDiagram} (hrho : rho.colLen 0 ≤ n)
    (hkappa : kappa.colLen 0 ≤ n) {k : ℕ}
    (h : shiftedRows n rho = shiftedRows n kappa + fun _ => k) :
    schurPoly ℂ n rho = esymm (Fin n) ℂ n ^ k * schurPoly ℂ n kappa := by
  apply mul_left_cancel₀ (alternant_staircase_ne_zero ℂ (n := n))
  rw [← alternant_shiftedRows_eq_mul_schurPoly ℂ hrho, h, alternant_add_const,
    alternant_shiftedRows_eq_mul_schurPoly ℂ hkappa, esymm_eq_monomial_finOnesExp, monomial_pow,
    one_pow]
  ring

/-- For `n ≥ 1` and every shape `ρ`, the first `n` rows of `ρ` are those of a shape `κ` with at
most `n - 1` rows plus `k` full columns of length `n`. -/
theorem exists_shiftedRows_eq_add_const (hn : 1 ≤ n) (rho : YoungDiagram) :
    ∃ (kappa : YoungDiagram) (k : ℕ), kappa.colLen 0 ≤ n - 1 ∧
      shiftedRows n rho = shiftedRows n kappa + fun _ => k := by
  set k := rho.rowLen (n - 1)
  have hge : ∀ i : Fin n, k ≤ shiftedRows n rho i := fun i =>
    (rho.rowLen_anti i (n - 1) (by have := i.isLt; omega)).trans (Nat.le_add_right _ _)
  have hγ : StrictAnti fun i => shiftedRows n rho i - k := by
    intro i j hij
    have := strictAnti_shiftedRows (n := n) rho hij
    have := hge j
    simp only
    omega
  obtain ⟨kappa, -, hk⟩ := exists_shiftedRows_eq hγ
  refine ⟨kappa, k, ?_, funext fun i => ?_⟩
  · by_contra hlt
    have hmem : (n - 1, 0) ∈ kappa := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
    have hpos := YoungDiagram.mem_iff_lt_rowLen.1 hmem
    have := congrFun hk ⟨n - 1, by omega⟩
    simp only [shiftedRows, staircase] at this
    omega
  · have := congrFun hk i
    have := hge i
    simp only [Pi.add_apply]
    omega

/-! ### Diagonal coefficient sums -/

/-- The linear form `p ↦ ∑_{k < m} [x^{γ + (k, …, k)}] p`. -/
noncomputable def diagCoeffSum (γ : Fin n →₀ ℕ) (m : ℕ) : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ :=
  ∑ k ∈ Finset.range m, lcoeff ℂ (γ + k • finOnesExp n)

/-- `diagCoeffSum γ m p` is the sum of the coefficients of `x^{γ + (k, …, k)}` in `p` over
`k < m`. -/
theorem diagCoeffSum_apply (γ : Fin n →₀ ℕ) (m : ℕ) (p : MvPolynomial (Fin n) ℂ) :
    diagCoeffSum γ m p = ∑ k ∈ Finset.range m, coeff (γ + k • finOnesExp n) p := by
  simp [diagCoeffSum]

/-- If `x^γ` is not divisible by `x_1 ⋯ x_n`, the diagonal coefficient sum of `(e_n - 1) q` over
`k ≤ m` telescopes to `-[x^{γ + (m, …, m)}] q`. -/
theorem diagCoeffSum_esymm_sub_one_mul {γ : Fin n →₀ ℕ} (hγ : ¬ finOnesExp n ≤ γ) (m : ℕ)
    (q : MvPolynomial (Fin n) ℂ) :
    diagCoeffSum γ (m + 1) ((esymm (Fin n) ℂ n - 1) * q) = -coeff (γ + m • finOnesExp n) q := by
  rw [sub_mul, one_mul, map_sub, diagCoeffSum_apply, diagCoeffSum_apply,
    Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m, esymm_eq_monomial_finOnesExp, zero_smul,
    add_zero, coeff_monomial_mul', if_neg hγ, add_zero]
  have h : ∀ k ∈ Finset.range m,
      coeff (γ + (k + 1) • finOnesExp n) (monomial (finOnesExp n) 1 * q) =
        coeff (γ + k • finOnesExp n) q := fun k _ => by
    rw [show γ + (k + 1) • finOnesExp n = finOnesExp n + (γ + k • finOnesExp n) by
      rw [succ_nsmul]; abel, coeff_monomial_mul, one_mul]
  rw [Finset.sum_congr rfl h]
  ring

/-- If `γ` has last entry `0`, then for `m` large the diagonal coefficient sum kills every
multiple of `e_n - 1`. -/
theorem exists_diagCoeffSum_esymm_sub_one_mul {γ : Fin n →₀ ℕ}
    (hγ : ∀ i : Fin n, (i : ℕ) = n - 1 → γ i = 0) (q : MvPolynomial (Fin n) ℂ) :
    ∃ m : ℕ, (n = 0 → m = 0) ∧
      diagCoeffSum γ (m + 1) ((esymm (Fin n) ℂ n - 1) * q) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun _ => rfl, by simp [esymm_zero]⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  refine ⟨q.support.sup (fun d => d last) + 1, fun h => by omega, ?_⟩
  have hnot : ¬ finOnesExp n ≤ γ := fun h => by
    have := h last
    rw [finOnesExp_apply, hγ last rfl] at this
    omega
  rw [diagCoeffSum_esymm_sub_one_mul hnot, neg_eq_zero, ← MvPolynomial.notMem_support_iff]
  intro hmem
  have := Finset.le_sup (f := fun d : Fin n →₀ ℕ => d last) hmem
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, finOnesExp_apply,
    smul_eq_mul, mul_one] at this
  omega

open Classical in
/-- On `a_δ s_μ = a_{μ+δ}`, `ℓ(μ) ≤ n - 1`, the diagonal coefficient sum at `κ + δ` is
`δ_{κμ}`. -/
theorem diagCoeffSum_alternant_staircase_mul_schurPoly {mu kappa : YoungDiagram}
    (hmu : mu.colLen 0 ≤ n - 1) (hkappa : kappa.colLen 0 ≤ n - 1) {m : ℕ} (hm : n = 0 → m = 0) :
    diagCoeffSum (Finsupp.equivFunOnFinite.symm (shiftedRows n kappa)) (m + 1)
        (alternant ℂ (staircase n) * schurPoly ℂ n mu) = if mu = kappa then 1 else 0 := by
  rw [← alternant_shiftedRows_eq_mul_schurPoly ℂ (hmu.trans (Nat.sub_le n 1))]
  have hsa : ∀ k : ℕ, StrictAnti (shiftedRows n kappa + fun _ => k) := fun k i j hij => by
    have := strictAnti_shiftedRows (n := n) kappa hij
    simp only [Pi.add_apply]
    omega
  have hterm : ∀ k : ℕ, coeff (Finsupp.equivFunOnFinite.symm (shiftedRows n kappa) +
      k • finOnesExp n) (alternant ℂ (shiftedRows n mu)) =
        if shiftedRows n mu = shiftedRows n kappa + fun _ => k then 1 else 0 := fun k => by
    rw [← coeff_alternant_of_strictAnti ℂ (strictAnti_shiftedRows mu) (hsa k)]
    congr 1
    ext i
    simp [add_comm]
  rw [diagCoeffSum_apply, Finset.sum_eq_single 0]
  · have h0 : (shiftedRows n kappa + fun _ => (0 : ℕ)) = shiftedRows n kappa := by
      funext i
      simp
    rw [hterm, h0]
    by_cases h : mu = kappa
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro h'
      refine h (shiftedRows_injective (hmu.trans (Nat.sub_le n 1))
        (hkappa.trans (Nat.sub_le n 1)) ?_)
      simpa using h'
  · intro k hk hk0
    rw [hterm, if_neg]
    intro h'
    have hn : 1 ≤ n := by
      by_contra hn
      have := hm (by omega)
      simp only [Finset.mem_range] at hk
      omega
    have := congrFun h' ⟨n - 1, by omega⟩
    simp only [shiftedRows, staircase, Pi.add_apply,
      rowLen_eq_zero_of_le hmu le_rfl, rowLen_eq_zero_of_le hkappa le_rfl] at this
    omega
  · simp

/-! ### The basis of `Ξ_n` -/

/-- For `ℓ(λ) ≤ n`, `xiSchur λ` is the class of `s_λ` in `Ξ_n`. -/
theorem xiSchur_eq_mkₐ {lam : YoungDiagram} (h : lam.colLen 0 ≤ n) :
    xiSchur (n := n) lam = Ideal.Quotient.mkₐ ℂ (Ideal.span {esymmSubOne n})
      ⟨schurPoly ℂ n lam, schurPoly_mem_symmetricSubalgebra ℂ h⟩ := by
  rw [xiSchur_of_colLen_le h, Ideal.Quotient.mkₐ_eq_mk]

/-- The class of `e_n` in `Ξ_n` is `1`. -/
theorem mkₐ_esymm_eq_one :
    Ideal.Quotient.mkₐ ℂ (Ideal.span {esymmSubOne n})
      ⟨esymm (Fin n) ℂ n, (mem_symmetricSubalgebra _).2 (esymm_isSymmetric (Fin n) ℂ n)⟩ = 1 := by
  rw [← map_one (Ideal.Quotient.mkₐ ℂ _), Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
  exact Ideal.subset_span (Set.mem_singleton_iff.2 (Subtype.ext (by simp [esymmSubOne])))

/-- The classes in `Ξ_n` of the Schur polynomials `s_λ` with `ℓ(λ) ≤ n - 1` span `Ξ_n`. -/
theorem top_le_span_range_xiSchur :
    ⊤ ≤ Submodule.span ℂ (Set.range fun lam : {lam : YoungDiagram // lam.colLen 0 ≤ n - 1} =>
      xiSchur (n := n) lam.1) := by
  classical
  obtain ⟨B, hB⟩ := exists_basis_schurPoly ℂ n
  set I : Ideal (symmetricSubalgebra (Fin n) ℂ) := Ideal.span {esymmSubOne n}
  let sc : ∀ lam : YoungDiagram, lam.colLen 0 ≤ n → symmetricSubalgebra (Fin n) ℂ :=
    fun lam h => ⟨schurPoly ℂ n lam, schurPoly_mem_symmetricSubalgebra ℂ h⟩
  let v : {lam : YoungDiagram // lam.colLen 0 ≤ n - 1} → XiRing n := fun lam => xiSchur lam.1
  have hv : ∀ lam : {lam : YoungDiagram // lam.colLen 0 ≤ n - 1},
      v lam = Ideal.Quotient.mkₐ ℂ I (sc lam.1 (lam.2.trans (Nat.sub_le n 1))) := fun lam =>
    xiSchur_eq_mkₐ (lam.2.trans (Nat.sub_le n 1))
  let eS : symmetricSubalgebra (Fin n) ℂ :=
    ⟨esymm (Fin n) ℂ n, (mem_symmetricSubalgebra _).2 (esymm_isSymmetric (Fin n) ℂ n)⟩
  have heS : Ideal.Quotient.mkₐ ℂ I eS = 1 := mkₐ_esymm_eq_one
  have hB' : ∀ rho, Ideal.Quotient.mkₐ ℂ I (B rho) ∈ Set.range v := by
    intro rho
    rw [show B rho = sc rho.1 rho.2 from Subtype.ext (hB rho)]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact ⟨⟨rho.1, by have := rho.2; omega⟩, hv _⟩
    obtain ⟨kappa, k, hkappa, hk⟩ := exists_shiftedRows_eq_add_const hn rho.1
    have hsc : sc rho.1 rho.2 = eS ^ k * sc kappa (hkappa.trans (Nat.sub_le n 1)) :=
      Subtype.ext (by
        simpa [sc, eS] using schurPoly_eq_esymm_pow_mul rho.2 (hkappa.trans (Nat.sub_le n 1)) hk)
    refine ⟨⟨kappa, hkappa⟩, ?_⟩
    rw [hv, hsc, map_mul, map_pow, heS, one_pow, one_mul]
  rintro x -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hf : (Ideal.Quotient.mkₐ ℂ I).toLinearMap f ∈
      (Submodule.span ℂ (Set.range B)).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap :=
    Submodule.mem_map_of_mem (B.mem_span f)
  rw [Submodule.map_span, ← Set.range_comp] at hf
  refine Submodule.span_mono ?_ hf
  rintro _ ⟨rho, rfl⟩
  exact hB' rho

/-- The classes in `Ξ_n` of the Schur polynomials `s_λ` with `ℓ(λ) ≤ n - 1` are linearly
independent. -/
theorem linearIndependent_xiSchur :
    LinearIndependent ℂ fun lam : {lam : YoungDiagram // lam.colLen 0 ≤ n - 1} =>
      xiSchur (n := n) lam.1 := by
  classical
  set I : Ideal (symmetricSubalgebra (Fin n) ℂ) := Ideal.span {esymmSubOne n}
  let sc : ∀ lam : YoungDiagram, lam.colLen 0 ≤ n → symmetricSubalgebra (Fin n) ℂ :=
    fun lam h => ⟨schurPoly ℂ n lam, schurPoly_mem_symmetricSubalgebra ℂ h⟩
  let v : {lam : YoungDiagram // lam.colLen 0 ≤ n - 1} → XiRing n := fun lam => xiSchur lam.1
  have hv : ∀ lam : {lam : YoungDiagram // lam.colLen 0 ≤ n - 1},
      v lam = Ideal.Quotient.mkₐ ℂ I (sc lam.1 (lam.2.trans (Nat.sub_le n 1))) := fun lam =>
    xiSchur_eq_mkₐ (lam.2.trans (Nat.sub_le n 1))
  change LinearIndependent ℂ v
  rw [linearIndependent_iff']
  intro s g hs kappa hkappa
  simp_rw [hv, ← map_smul, ← map_sum, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, I, Ideal.mem_span_singleton'] at hs
  obtain ⟨h, hh⟩ := hs
  have hpoly := congrArg
    (fun x : symmetricSubalgebra (Fin n) ℂ => alternant ℂ (staircase n) * (x : MvPolynomial _ ℂ))
    hh
  simp only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, sc,
    esymmSubOne, Finset.mul_sum, mul_smul_comm] at hpoly
  have hlast : ∀ i : Fin n, (i : ℕ) = n - 1 →
      Finsupp.equivFunOnFinite.symm (shiftedRows n kappa.1) i = 0 := fun i hi => by
    simp only [Finsupp.coe_equivFunOnFinite_symm, shiftedRows, staircase,
      rowLen_eq_zero_of_le kappa.2 hi.ge]
    omega
  obtain ⟨m, hm0, hm⟩ := exists_diagCoeffSum_esymm_sub_one_mul hlast
    (alternant ℂ (staircase n) * (h : MvPolynomial _ ℂ))
  have := congrArg (diagCoeffSum (Finsupp.equivFunOnFinite.symm (shiftedRows n kappa.1)) (m + 1))
    hpoly
  rw [show alternant ℂ (staircase n) * ((h : MvPolynomial _ ℂ) * (esymm (Fin n) ℂ n - 1)) =
    (esymm (Fin n) ℂ n - 1) * (alternant ℂ (staircase n) * (h : MvPolynomial _ ℂ)) by ring,
    hm, map_sum, Finset.sum_congr rfl fun i _ => by
      rw [map_smul, diagCoeffSum_alternant_staircase_mul_schurPoly i.2 kappa.2 hm0]] at this
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ← Subtype.ext_iff, Finset.sum_ite_eq',
    if_pos hkappa] at this
  exact this.symm

/-- The classes in `Ξ_n` of the Schur polynomials `s_λ(x_1, …, x_n)` with `ℓ(λ) ≤ n - 1` form a
`ℂ`-basis of `Ξ_n` (p. 445). (The book takes `n ≥ 1` implicitly; for `n = 0`, `e_0 - 1 = 0`,
`Ξ_0 = ℂ` and the only index is `λ = ∅` with `s_∅ = 1`, so the statement holds as written.) -/
@[enumerative_combinatorics "lem_7A2_p445_xi_basis"]
theorem exists_basis_xiSchur :
    ∃ b : Module.Basis {lam : YoungDiagram // lam.colLen 0 ≤ n - 1} ℂ (XiRing n),
      ∀ lam, b lam = xiSchur (n := n) lam.1 :=
  ⟨Basis.mk linearIndependent_xiSchur top_le_span_range_xiSchur, fun lam =>
    Basis.mk_apply linearIndependent_xiSchur top_le_span_range_xiSchur lam⟩

end

end EnumerativeCombinatorics

/-!
## Multiplying a Schur polynomial by `x_1 ⋯ x_n`

Appendix 2 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 445:
if `ℓ(λ) ≤ n` and `λ⁺ = (λ_1 + 1, …, λ_n + 1)`, then `x_1 ⋯ x_n · s_λ = s_{λ⁺}` in
`ℂ[x_1, …, x_n]`. This is the case `k = 1` of `schurPoly_eq_esymm_pow_mul`, which follows
from the bialternant formula `a_{λ+δ} = a_δ s_λ`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/


namespace EnumerativeCombinatorics

section

open MvPolynomial

variable {n : ℕ}

/-- Multiplying a Schur polynomial by `x_1 ⋯ x_n = e_n(x_1, …, x_n)` adds a full column (used on
p. 445 for the basis of `Ξ_n` and for Theorem A2.5): if `ℓ(λ) ≤ n` and `λ⁺` is the partition
`(λ_1 + 1, …, λ_n + 1)` (at most `n` parts, rows `0`-indexed), then
`x_1 ⋯ x_n · s_λ(x_1, …, x_n) = s_{λ⁺}(x_1, …, x_n)` in `ℂ[x_1, …, x_n]`. The partition `λ⁺` is
given by the hypotheses `hplus` and `hplus'`, which determine it. No Chapter 7 declaration states
this; the nearest is `alternant_mul_esymm`
(in `EnumerativeCombinatorics.SymmetricFunction.Bialternant.StrictChains`). -/
@[enumerative_combinatorics "lem_7A2_p445_esymm_mul_schur"]
theorem esymm_mul_schurPoly_eq_schurPoly_of_rowLen_eq_add_one (lam lamPlus : YoungDiagram)
    (hlam : lam.colLen 0 ≤ n) (hplus : ∀ i < n, lamPlus.rowLen i = lam.rowLen i + 1)
    (hplus' : lamPlus.colLen 0 ≤ n) :
    esymm (Fin n) ℂ n * schurPoly ℂ n lam = schurPoly ℂ n lamPlus := by
  have h : shiftedRows n lamPlus = shiftedRows n lam + fun _ => 1 := by
    funext i
    simp only [shiftedRows, Pi.add_apply, hplus i i.isLt]
    ring
  rw [schurPoly_eq_esymm_pow_mul hplus' hlam h, pow_one]

end

end EnumerativeCombinatorics
