/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.RationalRepBasis
public import EnumerativeCombinatorics.GLRepresentation.Character.WeightMultiset
public import EnumerativeCombinatorics.GLRepresentation.SpecialLinear.VanishProdOne
public import EnumerativeCombinatorics.GLRepresentation.SpecialLinear.XiSchurBasis

/-!
# Theorem A2.5, second sentence: the restrictions of `φ^λ`, `ℓ(λ) ≤ n - 1`, are inequivalent

Appendix 2 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 445.
An equivalence of the restrictions to `SL(n, ℂ)` of `X` and `Y` gives `tr X(g) = tr Y(g)` for
every `g ∈ SL(n, ℂ)`. For `t ∈ (ℂ*)^n` with `t_1 ⋯ t_n = 1`, the diagonal matrix `diag(t)` lies in
`SL(n, ℂ)` and has eigenvalues `t`, so `s_λ(t) = s_μ(t)`. Hence `s_λ - s_μ` vanishes on the
hypersurface `x_1 ⋯ x_n = 1`, its class in `Ξ_n` is `0`, and since the classes of the `s_κ`,
`ℓ(κ) ≤ n - 1`, form a basis of `Ξ_n`, `λ = μ`.

## Main results

* `EnumerativeCombinatorics.laurentEval_toLaurentMv`: evaluating `p` as a Laurent
  polynomial at `θ ∈ (ℂ*)^n` is evaluating `p` at `θ`.
* `EnumerativeCombinatorics.areEigenvalues_diagonal`: the eigenvalues of `diag(t)` are
  the `t_i`.
* `EnumerativeCombinatorics.eq_of_nonempty_equiv_restrictSL`: Theorem A2.5, second
  sentence.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open MvPolynomial Module

variable {n : ℕ}

/-- Equivalent representations have the same trace at every group element. -/
theorem trace_eq_of_equiv {G V W : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) (g : G) :
    LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ W (σ g) := by
  rw [← LinearMap.trace_conj' (ρ g) e.toLinearEquiv]
  congr 1
  ext w
  exact (LinearMap.congr_fun (e.isIntertwining' g) (e.toLinearEquiv.symm w)).trans
    (congrArg (σ g) (e.toLinearEquiv.apply_symm_apply w))

/-- Polynomial representations of `GL(n, ℂ)` with characters `p` and `q` whose restrictions to
`SL(n, ℂ)` are equivalent satisfy `p(t) = q(t)` whenever `t_1 ⋯ t_n = 1`. -/
theorem eval_eq_of_equiv_restrictSL {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {X : Representation ℂ (GL (Fin n) ℂ) V} {Y : Representation ℂ (GL (Fin n) ℂ) W}
    (hX : IsPolynomialRep X) (hY : IsPolynomialRep Y) {p q : MvPolynomial (Fin n) ℂ}
    (hXchar : charLaurent X = toLaurentMv n p) (hYchar : charLaurent Y = toLaurentMv n q)
    (e : (restrictSL X).Equiv (restrictSL Y)) {t : Fin n → ℂ} (ht : ∏ i, t i = 1) :
    MvPolynomial.eval t p = MvPolynomial.eval t q := by
  have ht0 : ∀ i, t i ≠ 0 := fun i hi =>
    one_ne_zero (ht ▸ Finset.prod_eq_zero (Finset.mem_univ i) hi)
  let u : Fin n → ℂˣ := fun i => Units.mk0 (t i) (ht0 i)
  let g : Matrix.SpecialLinearGroup (Fin n) ℂ :=
    ⟨Matrix.diagonal t, by rw [Matrix.det_diagonal, ht]⟩
  have hg : AreEigenvalues ((Matrix.SpecialLinearGroup.toGL g : GL (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) u := by
    have hcoe : ((Matrix.SpecialLinearGroup.toGL g : GL (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) = (g : Matrix (Fin n) (Fin n) ℂ) := by simp
    rw [hcoe]
    exact areEigenvalues_diagonal u
  have hu : (fun i => (u i : ℂ)) = t := rfl
  have hXg := laurentEval_charLaurent_eq_trace (isRationalRep_of_isPolynomialRep hX) hg
  have hYg := laurentEval_charLaurent_eq_trace (isRationalRep_of_isPolynomialRep hY) hg
  rw [hXchar, laurentEval_toLaurentMv, hu] at hXg
  rw [hYchar, laurentEval_toLaurentMv, hu] at hYg
  rw [hXg, hYg]
  exact trace_eq_of_equiv e g

/-- Theorem A2.5, second sentence (p. 445): the representations `φ^λ`, `ℓ(λ) ≤ n - 1`, are
pairwise inequivalent as representations of `SL(n, ℂ)`: if `X` and `Y` are polynomial
representations of `GL(n, ℂ)` with characters `s_λ(x_1, …, x_n)` and `s_μ(x_1, …, x_n)`,
`ℓ(λ), ℓ(μ) ≤ n - 1`, whose restrictions to `SL(n, ℂ)` are equivalent, then `λ = μ`.
(The book takes `n ≥ 1` implicitly; for `n = 0` both `λ` and `μ` are empty, so the statement
holds as written.) -/
@[enumerative_combinatorics "thm_7A2_5b"]
theorem eq_of_nonempty_equiv_restrictSL {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (lam mu : YoungDiagram) (hlam : lam.colLen 0 ≤ n - 1) (hmu : mu.colLen 0 ≤ n - 1)
    (X : Representation ℂ (GL (Fin n) ℂ) V) (Y : Representation ℂ (GL (Fin n) ℂ) W)
    (hX : IsPolynomialRep X) (hY : IsPolynomialRep Y)
    (hXchar : charLaurent X = toLaurentMv n (schurPoly ℂ n lam))
    (hYchar : charLaurent Y = toLaurentMv n (schurPoly ℂ n mu))
    (h : Nonempty ((restrictSL X).Equiv (restrictSL Y))) :
    lam = mu := by
  obtain ⟨e⟩ := h
  have hlam' : lam.colLen 0 ≤ n := hlam.trans (Nat.sub_le n 1)
  have hmu' : mu.colLen 0 ≤ n := hmu.trans (Nat.sub_le n 1)
  let sl : symmetricSubalgebra (Fin n) ℂ :=
    ⟨schurPoly ℂ n lam, schurPoly_mem_symmetricSubalgebra ℂ hlam'⟩
  let sm : symmetricSubalgebra (Fin n) ℂ :=
    ⟨schurPoly ℂ n mu, schurPoly_mem_symmetricSubalgebra ℂ hmu'⟩
  have hmk := (mk_eq_zero_of_eval_eq_zero_of_prod_eq_one (sl - sm) fun t ht => by
    rw [AddSubgroupClass.coe_sub, map_sub, sub_eq_zero]
    exact eval_eq_of_equiv_restrictSL hX hY hXchar hYchar e ht).1
  have hxi : xiSchur (n := n) lam = xiSchur (n := n) mu := by
    rw [map_sub, sub_eq_zero] at hmk
    rw [xiSchur_of_colLen_le hlam', xiSchur_of_colLen_le hmu']
    exact hmk
  obtain ⟨b, hb⟩ := exists_basis_xiSchur (n := n)
  exact congrArg Subtype.val
    (b.injective (a₁ := ⟨lam, hlam⟩) (a₂ := ⟨mu, hmu⟩) (by rwa [hb, hb]))

end

end EnumerativeCombinatorics
