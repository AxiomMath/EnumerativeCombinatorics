/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.SpecialLinear.CompleteReducibilitySL
public import EnumerativeCombinatorics.GLRepresentation.SpecialLinear.RestrictSL
public import EnumerativeCombinatorics.GLRepresentation.SpecialLinear.VanishProdOne
public import EnumerativeCombinatorics.GLRepresentation.SpecialLinear.XiSchurBasis
public import EnumerativeCombinatorics.GLRepresentation.SpecialLinear.CharacterSL

/-!
# Polynomial representations of `SL(n, ℂ)` with a common character are equivalent

Two polynomial representations of `SL(n, ℂ)` with a common character in `Ξ_n` are equivalent
(Stanley, *Enumerative Combinatorics* Vol. 2, p. 445). Each is equivalent to the restriction of a
direct sum of representations `φ^λ`, `ℓ(λ) ≤ n - 1` (Theorem A2.5, fourth sentence); the
characters of the two direct sums agree on the hypersurface `x_1 ⋯ x_n = 1`, hence in `Ξ_n`, hence
(the classes of the `s_λ`, `ℓ(λ) ≤ n - 1`, being a basis of `Ξ_n`) in `Λ_n`, and Theorem A2.4 (II)
applies.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Module

noncomputable section

variable {n : ℕ}

section


/-- A finite direct sum of polynomial representations of `GL(n, ℂ)` is polynomial. -/
theorem isPolynomialRep_directSum {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    {ρ : ∀ i, Representation ℂ (GL (Fin n) ℂ) (M i)}
    (h : ∀ i, IsPolynomialRep (ρ i)) : IsPolynomialRep (Representation.directSum ρ) := by
  classical
  have := Fintype.ofFinite ι
  intro v f
  choose p hp using fun i => h i (v i) (f ∘ₗ DirectSum.lof ℂ ι M i)
  refine ⟨∑ i, p i, fun g => ?_⟩
  conv_lhs => rw [← DirectSum.sum_univ_of v]
  simp only [map_sum, ← hp, LinearMap.coe_comp,
    Function.comp_apply, Representation.directSum, MonoidHom.coe_mk, OneHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← DirectSum.lof_eq_of ℂ, DirectSum.lmap_lof]

/-! ## Evaluations and eigenvalues -/

/-! ## Polynomial representations of `SL(n, ℂ)` as restrictions of direct sums -/

/-- A polynomial representation of `SL(n, ℂ)` is equivalent to the restriction to `SL(n, ℂ)` of a
finite direct sum of polynomial representations `X_i` of `GL(n, ℂ)` with characters
`s_{λ_i}(x_1, …, x_n)`, `ℓ(λ_i) ≤ n - 1` (Theorem A2.5, fourth sentence). -/
theorem exists_equiv_restrictSL_directSum {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V)
    (hσ : IsPolynomialRepSL σ) :
    ∃ (m : ℕ) (lam : Fin m → YoungDiagram) (X : Fin m → FDRep ℂ (GL (Fin n) ℂ)),
      (∀ i, (lam i).colLen 0 ≤ n - 1 ∧ IsPolynomialRep (X i).ρ ∧
        charLaurent (X i).ρ = toLaurentMv n (schurPoly ℂ n (lam i))) ∧
      Nonempty (σ.Equiv (restrictSL (Representation.directSum fun i => (X i).ρ))) := by
  obtain ⟨m, U, hU, hUi⟩ :=
    exists_isInternal_restrictSL σ (isRationalRepSL_of_isPolynomialRepSL hσ)
  choose _ lam X hlam hXpoly _ hXchar he using hUi
  exact ⟨m, lam, X, fun i => ⟨hlam i, hXpoly i, hXchar i⟩,
    ⟨(directSumEquivOfIsInternal U hU).symm.trans (directSumCongr fun i => (he i).some)⟩⟩

/-- If `σ` is equivalent to the restriction to `SL(n, ℂ)` of a rational representation `ρ` of
`GL(n, ℂ)` and `θ` lists the eigenvalues of `g ∈ SL(n, ℂ)`, then `tr σ(g) = (char ρ)(θ)`. -/
theorem trace_eq_laurentEval_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V}
    {ρ : Representation ℂ (GL (Fin n) ℂ) W} (hρ : IsRationalRep ρ)
    (e : σ.Equiv (restrictSL ρ)) (g : Matrix.SpecialLinearGroup (Fin n) ℂ) {θ : Fin n → ℂˣ}
    (hθ : AreEigenvalues (g : Matrix (Fin n) (Fin n) ℂ) θ) :
    LinearMap.trace ℂ V (σ g) = laurentEval θ (charLaurent ρ) := by
  rw [EnumerativeCombinatorics.laurentEval_charLaurent_eq_trace hρ
      (g := Matrix.SpecialLinearGroup.toGL g) hθ,
    ← LinearMap.trace_conj' (σ g) e.toLinearEquiv]
  congr 1
  refine LinearMap.ext fun w => ?_
  have h := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g
    (e.toLinearEquiv.symm w)
  simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply]
  convert h using 2 <;> first | rfl | exact (e.toLinearEquiv.apply_symm_apply w).symm

/-- The character of a finite direct sum of representations with polynomial characters `p i` is
the image of `∑ i, p i`. -/
theorem charLaurent_directSum_eq_toLaurentMv_sum {m : ℕ} {X : Fin m → FDRep ℂ (GL (Fin n) ℂ)}
    {p : Fin m → MvPolynomial (Fin n) ℂ} (h : ∀ i, charLaurent (X i).ρ = toLaurentMv n (p i)) :
    charLaurent (Representation.directSum fun i => (X i).ρ) = toLaurentMv n (∑ i, p i) := by
  rw [EnumerativeCombinatorics.charLaurent_directSum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i

/-- If `σ ≅ ρ|_{SL(n, ℂ)}` with `char ρ = P` and `tr σ(g) = f(θ)` on eigenvalues, then `P` and `f`
agree on the hypersurface `t_1 ⋯ t_n = 1`. -/
theorem eval_eq_eval_of_equiv_restrictSL {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V}
    {ρ : Representation ℂ (GL (Fin n) ℂ) W} (hρ : IsRationalRep ρ) (e : σ.Equiv (restrictSL ρ))
    {P : MvPolynomial (Fin n) ℂ} (hP : charLaurent ρ = toLaurentMv n P)
    {f : MvPolynomial.symmetricSubalgebra (Fin n) ℂ}
    (hf : ∀ (g : Matrix.SpecialLinearGroup (Fin n) ℂ) (θ : Fin n → ℂˣ),
      AreEigenvalues (g : Matrix (Fin n) (Fin n) ℂ) θ →
        LinearMap.trace ℂ V (σ g) = MvPolynomial.eval (fun i => (θ i : ℂ)) (f : MvPolynomial _ ℂ))
    {t : Fin n → ℂ} (ht : ∏ i, t i = 1) :
    MvPolynomial.eval t P = MvPolynomial.eval t (f : MvPolynomial (Fin n) ℂ) := by
  have ht0 : ∀ i, t i ≠ 0 := fun i hi =>
    one_ne_zero (ht ▸ Finset.prod_eq_zero (Finset.mem_univ i) hi)
  set θ : Fin n → ℂˣ := fun i => Units.mk0 (t i) (ht0 i)
  have hθt : (fun i => (θ i : ℂ)) = t := funext fun i => Units.val_mk0 _
  let g : Matrix.SpecialLinearGroup (Fin n) ℂ :=
    ⟨Matrix.diagonal t, by rw [Matrix.det_diagonal, ht]⟩
  have hθ : AreEigenvalues (g : Matrix (Fin n) (Fin n) ℂ) θ := by
    have := areEigenvalues_diagonal θ
    rwa [hθt] at this
  have h := trace_eq_laurentEval_of_equiv hρ e g hθ
  rw [hf g θ hθ, hP, laurentEval_toLaurentMv, hθt] at h
  exact h.symm

end

section


/-- Two polynomial representations of `SL(n, ℂ)` with a common character in `Ξ_n` are equivalent
(p. 445, the "if" half of "two polynomial representations of `SL(n, ℂ)` are equivalent if and
only if they have the same character (regarded as lying in `Ξ_n`)"). -/
theorem nonempty_equiv_iff_exists_isCharacterSL_mpr {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V)
    (τ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) W)
    (hσ : IsPolynomialRepSL σ) (hτ : IsPolynomialRepSL τ)
    (h : ∃ ξ : XiRing n, IsCharacterSL σ ξ ∧ IsCharacterSL τ ξ) :
    Nonempty (σ.Equiv τ) := by
  obtain ⟨ξ, ⟨f, hf, hfσ⟩, ⟨f', hf', hfτ⟩⟩ := h
  obtain ⟨m, lam, X, hX, ⟨e⟩⟩ := exists_equiv_restrictSL_directSum σ hσ
  obtain ⟨m', lam', X', hX', ⟨e'⟩⟩ := exists_equiv_restrictSL_directSum τ hτ
  have hmem : ∀ κ : YoungDiagram, κ.colLen 0 ≤ n - 1 →
      schurPoly ℂ n κ ∈ MvPolynomial.symmetricSubalgebra (Fin n) ℂ := fun κ hκ =>
    schurPoly_mem_symmetricSubalgebra ℂ (hκ.trans (Nat.sub_le n 1))
  have hρ := isRationalRep_of_isPolynomialRep
    (isPolynomialRep_directSum fun i => (hX i).2.1)
  have hρ' := isRationalRep_of_isPolynomialRep
    (isPolynomialRep_directSum fun i => (hX' i).2.1)
  have hchar := charLaurent_directSum_eq_toLaurentMv_sum fun i => (hX i).2.2
  have hchar' := charLaurent_directSum_eq_toLaurentMv_sum fun i => (hX' i).2.2
  set hs : MvPolynomial.symmetricSubalgebra (Fin n) ℂ :=
    ∑ i, ⟨schurPoly ℂ n (lam i), hmem _ (hX i).1⟩ -
      ∑ i, ⟨schurPoly ℂ n (lam' i), hmem _ (hX' i).1⟩ with hs_def
  have hs_coe : (hs : MvPolynomial (Fin n) ℂ) =
      ∑ i, schurPoly ℂ n (lam i) - ∑ i, schurPoly ℂ n (lam' i) := by
    simp [hs_def]
  have hvan : ∀ t : Fin n → ℂ, ∏ i, t i = 1 →
      MvPolynomial.eval t (hs : MvPolynomial (Fin n) ℂ) = 0 := by
    intro t ht
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (hf.trans hf'.symm))
    rw [hs_coe, map_sub, eval_eq_eval_of_equiv_restrictSL hρ e hchar hfσ ht,
      eval_eq_eval_of_equiv_restrictSL hρ' e' hchar' hfτ ht, ← map_sub, ← Subalgebra.coe_sub, ← ha]
    simp [esymmSubOne, esymm_self_eq_prod_X, ht]
  have h0 := (mk_eq_zero_of_eval_eq_zero_of_prod_eq_one hs hvan).1
  obtain ⟨b, hb⟩ := exists_basis_xiSchur (n := n)
  let L : XiRing n →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
    b.constr ℂ fun κ => schurPoly ℂ n κ.1
  have hL : ∀ (κ : YoungDiagram) (hκ : κ.colLen 0 ≤ n - 1),
      L (Ideal.Quotient.mk _ ⟨schurPoly ℂ n κ, hmem κ hκ⟩) = schurPoly ℂ n κ := by
    intro κ hκ
    rw [show Ideal.Quotient.mk (Ideal.span {esymmSubOne n}) ⟨schurPoly ℂ n κ, hmem κ hκ⟩ =
      b ⟨κ, hκ⟩ by rw [hb, xiSchur_of_colLen_le (hκ.trans (Nat.sub_le n 1))]]
    exact b.constr_basis ℂ _ _
  have hsum : ∑ i, schurPoly ℂ n (lam i) = ∑ i, schurPoly ℂ n (lam' i) := by
    have := congrArg L h0
    rw [hs_def, map_sub, map_sum, map_sum, map_sub, map_sum, map_sum, map_zero,
      Finset.sum_congr rfl fun i _ => hL (lam i) (hX i).1,
      Finset.sum_congr rfl fun i _ => hL (lam' i) (hX' i).1] at this
    exact sub_eq_zero.1 this
  obtain ⟨E⟩ := (nonempty_equiv_iff_charLaurent_eq hρ hρ').2
    (by rw [hchar, hchar', hsum])
  exact ⟨e.trans ((restrictSLEquiv E).trans e'.symm)⟩

end

end

section

variable {n : ℕ}

/-- Two polynomial representations of `SL(n, ℂ)` are equivalent if and only if they have the same
character, regarded as lying in `Ξ_n` (p. 445): some `ξ ∈ Ξ_n` is the character of both. -/
@[enumerative_combinatorics "lem_7A2_p445_sl_equiv_iff_char"]
theorem nonempty_equiv_iff_exists_isCharacterSL {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V)
    (τ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) W)
    (hσ : IsPolynomialRepSL σ) (hτ : IsPolynomialRepSL τ) :
    Nonempty (σ.Equiv τ) ↔ ∃ ξ : XiRing n, IsCharacterSL σ ξ ∧ IsCharacterSL τ ξ :=
  ⟨exists_isCharacterSL_of_nonempty_equiv σ τ hσ hτ,
    nonempty_equiv_iff_exists_isCharacterSL_mpr σ τ hσ hτ⟩

end

end EnumerativeCombinatorics
