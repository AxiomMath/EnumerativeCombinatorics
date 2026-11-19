/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.RationalRepBasis
public import EnumerativeCombinatorics.GLRepresentation.Character.WeightMultiset
public import EnumerativeCombinatorics.GLRepresentation.SpecialLinear.VanishProdOne

/-!
# Existence of the `Ξ_n`-character of a polynomial representation of `SL(n, ℂ)`

Appendix 2 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 445:
if `σ` is a polynomial representation of `SL(n, ℂ)`, there is a symmetric polynomial `f` with
`tr σ(A) = f(θ_1, …, θ_n)` whenever `θ_1, …, θ_n` are the eigenvalues of `A ∈ SL(n, ℂ)`.

The function `A ↦ tr σ(A)` is a polynomial `P` in the entries of `A`, invariant under conjugation
by `GL(n, ℂ)` (rescale the conjugating matrix into `SL(n, ℂ)`). For an upper triangular `T`, the
conjugates `D_λ⁻¹ T D_λ`, `D_λ = diag(1, λ, …, λ^{n-1})`, have entries `T_{ij} λ^{j-i}`, so
`λ ↦ tr σ(D_λ⁻¹ T D_λ)` is a polynomial in `λ`, constant on `λ ≠ 0`; its value at `λ = 0` shows
that `tr σ(T) = p(T_{11}, …, T_{nn})`, `p` the restriction of `P` to the diagonal matrices.
Triangularizing `A` with its eigenvalues on the diagonal in every order, `tr σ(A) = p(θ ∘ w)`
for every permutation `w`, so the symmetrization `f = (1/n!) ∑_w p ∘ w` works.

## Main results

* `EnumerativeCombinatorics.trace_eq_of_mul_eq`: `tr σ` is invariant under conjugation
  by an invertible matrix.
* `EnumerativeCombinatorics.trace_eq_eval_diag`: `tr σ(T)` depends only on the diagonal
  of an upper triangular `T ∈ SL(n, ℂ)`.
* `EnumerativeCombinatorics.exists_isCharacterSL`: a polynomial representation of
  `SL(n, ℂ)` has a character in `Ξ_n`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section


namespace EnumerativeCombinatorics

section

open MvPolynomial Module Matrix

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The trace of a polynomial representation of `SL(n, ℂ)` is a polynomial in the matrix
entries. -/
theorem exists_trace_eq_eval [FiniteDimensional ℂ V]
    {σ : Representation ℂ (SpecialLinearGroup (Fin n) ℂ) V} (hσ : IsPolynomialRepSL σ) :
    ∃ P : MvPolynomial (Fin n × Fin n) ℂ,
      ∀ g, LinearMap.trace ℂ V (σ g) = eval (slEntries g) P := by
  let b := Module.finBasis ℂ V
  choose p hp using fun i => hσ (b i) (b.coord i)
  refine ⟨∑ i, p i, fun g => ?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← hp i g]
  rfl

/-- The trace of a representation of `SL(n, ℂ)` is invariant under conjugation by an invertible
matrix `M` (with inverse `N`), not necessarily of determinant `1`. -/
theorem trace_eq_of_mul_eq (σ : Representation ℂ (SpecialLinearGroup (Fin n) ℂ) V)
    {g g' : SpecialLinearGroup (Fin n) ℂ} {M N : Matrix (Fin n) (Fin n) ℂ} (hNM : N * M = 1)
    (hg : (g' : Matrix (Fin n) (Fin n) ℂ) = N * g * M) :
    LinearMap.trace ℂ V (σ g') = LinearMap.trace ℂ V (σ g) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ n * M.det = 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, by simp [Matrix.det_isEmpty]⟩
    · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (M.det)⁻¹ hn
      exact ⟨c, by rw [hc, inv_mul_cancel₀ (Matrix.det_ne_zero_of_left_inverse hNM)]⟩
  let h : SpecialLinearGroup (Fin n) ℂ :=
    ⟨c • M, by rw [Matrix.det_smul, Fintype.card_fin, hc]⟩
  have hh : h * g' = g * h := by
    refine Subtype.ext ?_
    change c • M * (g' : Matrix (Fin n) (Fin n) ℂ) = (g : Matrix (Fin n) (Fin n) ℂ) * (c • M)
    rw [hg, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_eq_one_comm.mp hNM,
      Matrix.one_mul, Matrix.mul_smul]
  have hconj : g' = h⁻¹ * g * h := by rw [mul_assoc, ← hh, inv_mul_cancel_left]
  rw [hconj, map_mul σ, map_mul σ, LinearMap.trace_mul_comm ℂ (σ h⁻¹ * σ g), ← mul_assoc,
    ← map_mul σ h h⁻¹, mul_inv_cancel, map_one, one_mul]

/-- The restriction `t ↦ P(diag t)` of a polynomial in the matrix entries to the diagonal
matrices. -/
noncomputable def diagRestrict (P : MvPolynomial (Fin n × Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  aeval (fun ij : Fin n × Fin n => if ij.1 = ij.2 then X ij.1 else 0) P

/-- Evaluating `diagRestrict P` at `t` evaluates `P` at the diagonal matrix `diag t`. -/
theorem eval_diagRestrict (P : MvPolynomial (Fin n × Fin n) ℂ) (t : Fin n → ℂ) :
    eval t (diagRestrict P) =
      eval (fun ij : Fin n × Fin n => if ij.1 = ij.2 then t ij.1 else 0) P := by
  change aeval t (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun x => eval x P) (funext fun ij => ?_)
  split_ifs <;> simp

/-- For an upper triangular `T ∈ SL(n, ℂ)`, `tr σ(T)` is the value of `P` at the diagonal part
of `T`, when `P` computes `tr σ` from the matrix entries. -/
theorem trace_eq_eval_diag (σ : Representation ℂ (SpecialLinearGroup (Fin n) ℂ) V)
    {P : MvPolynomial (Fin n × Fin n) ℂ}
    (hP : ∀ g, LinearMap.trace ℂ V (σ g) = eval (slEntries g) P)
    (T : SpecialLinearGroup (Fin n) ℂ) (hT : (T : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular) :
    LinearMap.trace ℂ V (σ T) =
      eval (fun i => (T : Matrix (Fin n) (Fin n) ℂ) i i) (diagRestrict P) := by
  set A : Matrix (Fin n) (Fin n) ℂ := (T : Matrix (Fin n) (Fin n) ℂ)
  let F : Fin n × Fin n → Polynomial ℂ := fun ij =>
    if ij.1 ≤ ij.2 then Polynomial.C (A ij.1 ij.2) * Polynomial.X ^ ((ij.2 : ℕ) - ij.1) else 0
  let Q : Polynomial ℂ := aeval F P
  have hQ : ∀ x : ℂ, Q.eval x = eval (fun ij => (F ij).eval x) P := by
    intro x
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
    rfl
  have key : ∀ x : ℂ, x ≠ 0 → Q.eval x = LinearMap.trace ℂ V (σ T) := by
    intro x hx
    let M := diagonal fun i : Fin n => x ^ (i : ℕ)
    let N := diagonal fun i : Fin n => (x ^ (i : ℕ))⁻¹
    have hNM : N * M = 1 := by
      simp [M, N, diagonal_mul_diagonal, hx]
    have hdet : (N * A * M).det = 1 := by
      rw [det_mul, det_mul, T.prop, mul_one, ← det_mul, hNM, det_one]
    let T' : SpecialLinearGroup (Fin n) ℂ := ⟨N * A * M, hdet⟩
    rw [← trace_eq_of_mul_eq σ hNM (g' := T') rfl, hP, hQ]
    refine congrArg (fun y => eval y P) (funext fun ij => ?_)
    obtain ⟨i, j⟩ := ij
    change _ = (N * A * M) i j
    simp only [F, N, M, diagonal_mul, mul_diagonal]
    split_ifs with hij
    · have hpow : x ^ (j : ℕ) = x ^ (i : ℕ) * x ^ ((j : ℕ) - i) := by
        rw [← pow_add, Nat.add_sub_cancel' (Fin.le_iff_val_le_val.mp hij)]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hpow]
      field_simp
    · simp [hT (show j < i from not_le.mp hij)]
  have hconst : Q = Polynomial.C (LinearMap.trace ℂ V (σ T)) :=
    Polynomial.eq_of_infinite_eval_eq _ _ (((Set.finite_singleton (0 : ℂ)).infinite_compl).mono
      fun x hx => by simpa using key x hx)
  have h0 := congrArg (Polynomial.eval 0) hconst
  rw [Polynomial.eval_C, hQ] at h0
  rw [← h0, eval_diagRestrict]
  refine congrArg (fun y => eval y P) (funext fun ij => ?_)
  obtain ⟨i, j⟩ := ij
  rcases lt_trichotomy i j with h | rfl | h
  · simp [F, h.le, h.ne, Nat.sub_ne_zero_of_lt (Fin.lt_def.mp h)]
  · simp [F]
  · simp [F, not_le.mpr h, h.ne']

/-- A polynomial representation of `SL(n, ℂ)` has a character in `Ξ_n` (the existence half of
p. 445, "the character of a polynomial representation of `SL(n, ℂ)` is a well-defined element of
`Ξ_n`"). -/
theorem exists_isCharacterSL {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V)
    (hσ : IsPolynomialRepSL σ) : ∃ ξ : XiRing n, IsCharacterSL σ ξ := by
  obtain ⟨P, hP⟩ := exists_trace_eq_eval hσ
  let f : MvPolynomial (Fin n) ℂ :=
    (n.factorial : ℂ)⁻¹ • ∑ w : Equiv.Perm (Fin n), rename w (diagRestrict P)
  have hf : f ∈ symmetricSubalgebra (Fin n) ℂ := by
    rw [mem_symmetricSubalgebra]
    intro e
    simp only [f, map_smul, map_sum, rename_rename]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun w => rfl
  refine ⟨Ideal.Quotient.mk _ ⟨f, hf⟩, ⟨f, hf⟩, rfl, fun g θ hθ => ?_⟩
  have hperm : ∀ w : Equiv.Perm (Fin n),
      LinearMap.trace ℂ V (σ g) = eval (fun i => (θ (w i) : ℂ)) (diagRestrict P) := by
    intro w
    have hθw : (Finset.univ.val.map fun i => (θ (w i) : ℂ)) =
        (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots := by
      rw [← hθ]
      change Multiset.map ((fun i => (θ i : ℂ)) ∘ w) _ = _
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv w]
    obtain ⟨R, hRt, hRd⟩ := exists_isUpperTriangular_conj_diag_eq hθw
    have hdet : (((R⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * g * R).det = 1 := by
      rw [det_mul, det_mul, g.prop, mul_one, ← det_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, det_one]
    let T : SpecialLinearGroup (Fin n) ℂ := ⟨_, hdet⟩
    rw [← trace_eq_of_mul_eq σ (M := R) (N := ((R⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))
      (by simp) (g' := T) rfl, trace_eq_eval_diag σ hP T hRt]
    exact congrArg (eval · _) (funext hRd)
  have hsum : ∑ w : Equiv.Perm (Fin n), eval (fun i => (θ (w i) : ℂ)) (diagRestrict P) =
      n.factorial * LinearMap.trace ℂ V (σ g) := by
    rw [Finset.sum_congr rfl fun w _ => (hperm w).symm, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  change _ = eval (fun i => (θ i : ℂ)) f
  rw [smul_eval, map_sum]
  simp only [eval_rename, Function.comp_def]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_mul]

end

end EnumerativeCombinatorics

/-!
## Characters of polynomial representations of `SL(n, ℂ)` in `Ξ_n`

Appendix 2 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 445:
the character of a polynomial representation of `SL(n, ℂ)` is a well-defined element of
`Ξ_n = Λ_n / (e_n - 1)`, and equivalent representations have the same character.

Uniqueness of the character: if `f` and `f'` are symmetric polynomials both computing the traces
of `σ`, then for every `t ∈ ℂⁿ` with `t_1 ⋯ t_n = 1` the diagonal matrix `diag t` lies in
`SL(n, ℂ)` and has eigenvalues `t_1, …, t_n`, so `f(t) = tr σ(diag t) = f'(t)`. Hence `f - f'`
vanishes on the hypersurface `t_1 ⋯ t_n = 1` and its class in `Ξ_n` is `0`.

## Main results

* `EnumerativeCombinatorics.existsUnique_isCharacterSL`: the character in `Ξ_n` of a
  polynomial representation of `SL(n, ℂ)` exists and is unique.
* `EnumerativeCombinatorics.exists_isCharacterSL_of_nonempty_equiv`: equivalent polynomial
  representations of `SL(n, ℂ)` have a common character in `Ξ_n`.
-/


namespace EnumerativeCombinatorics

open MvPolynomial Module

variable {n : ℕ}

section

/-- The diagonal matrix `diag t`, for `t_1 ⋯ t_n = 1`, as an element of `SL(n, ℂ)`. -/
def diagSL (t : Fin n → ℂ) (ht : ∏ i, t i = 1) : Matrix.SpecialLinearGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal t, by rw [Matrix.det_diagonal, ht]⟩

/-- The entries of `t` with `t_1 ⋯ t_n = 1`, as units. -/
noncomputable def unitsOfProdEqOne (t : Fin n → ℂ) (ht : ∏ i, t i = 1) (i : Fin n) : ℂˣ :=
  Units.mk0 (t i) fun h0 => by
    simp [Finset.prod_eq_zero (Finset.mem_univ i) h0] at ht

/-- The eigenvalues of `diag t` are `t_1, …, t_n`. -/
theorem areEigenvalues_diagSL (t : Fin n → ℂ) (ht : ∏ i, t i = 1) :
    AreEigenvalues ((diagSL t ht : Matrix.SpecialLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) (unitsOfProdEqOne t ht) := by
  have hc : (Matrix.diagonal t).charpoly =
      ((Finset.univ.val.map t).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Matrix.charpoly_diagonal, Multiset.map_map]
    rfl
  simp only [AreEigenvalues, diagSL, unitsOfProdEqOne, Units.val_mk0]
  rw [hc, Polynomial.roots_multiset_prod_X_sub_C]

/-- Two symmetric polynomials computing the traces of the same representation of `SL(n, ℂ)` have
the same class in `Ξ_n`. -/
theorem mk_eq_of_isCharacterSL {V : Type*} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V} {ξ ξ' : XiRing n}
    (h : IsCharacterSL σ ξ) (h' : IsCharacterSL σ ξ') : ξ = ξ' := by
  obtain ⟨f, rfl, hf⟩ := h
  obtain ⟨f', rfl, hf'⟩ := h'
  rw [← sub_eq_zero, ← map_sub]
  refine (mk_eq_zero_of_eval_eq_zero_of_prod_eq_one (f - f') fun t ht => ?_).1
  have e := (hf _ _ (areEigenvalues_diagSL t ht)).symm.trans (hf' _ _ (areEigenvalues_diagSL t ht))
  simpa [unitsOfProdEqOne, sub_eq_zero] using e

/-- The character of a polynomial representation `σ` of `SL(n, ℂ)` is a well-defined element of
`Ξ_n` (p. 445): there is exactly one `ξ ∈ Ξ_n` that is the class of a symmetric polynomial `f`
with `tr σ(A) = f(θ_1, …, θ_n)` whenever `θ_1, …, θ_n` are the eigenvalues of `A ∈ SL(n, ℂ)`. -/
@[enumerative_combinatorics "lem_7A2_p445_sl_character_exists_unique"]
theorem existsUnique_isCharacterSL {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V)
    (hσ : IsPolynomialRepSL σ) :
    ∃! ξ : XiRing n, IsCharacterSL σ ξ := by
  obtain ⟨ξ, hξ⟩ := exists_isCharacterSL σ hσ
  exact ⟨ξ, hξ, fun ξ' hξ' => mk_eq_of_isCharacterSL hξ' hξ⟩

end

/-- Equivalent polynomial representations of `SL(n, ℂ)` have the same character in `Ξ_n`
(the forward direction of `nonempty_equiv_iff_exists_isCharacterSL`, p. 445): their traces agree,
so any character of `σ` is one of `τ`. -/
theorem exists_isCharacterSL_of_nonempty_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V)
    (τ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) W)
    (hσ : IsPolynomialRepSL σ) (_hτ : IsPolynomialRepSL τ) (h : Nonempty (σ.Equiv τ)) :
    ∃ ξ : XiRing n, IsCharacterSL σ ξ ∧ IsCharacterSL τ ξ := by
  obtain ⟨e⟩ := h
  obtain ⟨ξ, f, hfξ, hf⟩ := exists_isCharacterSL σ hσ
  refine ⟨ξ, ⟨f, hfξ, hf⟩, f, hfξ, fun g θ hθ => ?_⟩
  have hconj : τ g = (e.toLinearEquiv : V ≃ₗ[ℂ] W).conj (σ g) := by
    ext w
    have := LinearMap.congr_fun (e.isIntertwining' g) (e.symm w)
    have hw : e.toLinearEquiv (e.toLinearEquiv.symm w) = w := LinearEquiv.apply_symm_apply _ w
    simp only [LinearMap.comp_apply] at this
    rw [LinearEquiv.conj_apply_apply]
    exact (congrArg (τ g) hw).symm.trans this.symm
  rw [hconj, LinearMap.trace_conj', hf g θ hθ]

end EnumerativeCombinatorics
