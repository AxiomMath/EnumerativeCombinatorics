/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Basic

/-!
# The determinant polynomial is irreducible; polynomials without zeros on `GL(n, ℂ)`

The determinant `det = ∑_σ sgn(σ) ∏_k x_{σ(k) k}` of the matrix of indeterminates
`(x_{kl})` is an irreducible element of `ℂ[x_{kl}]` for `n ≥ 1`, and a polynomial with no zero on
`GL(n, ℂ)` is a nonzero constant times a power of `det`. These are the two facts behind the
determinant denominator of a rational representation of `GL(n, ℂ)` (Stanley, *Enumerative
Combinatorics* Vol. 2, Appendix 2 to Chapter 7, p. 442).

The irreducibility is proved by a grading argument. Marking the variables of one row (or one
column) by a polynomial variable `T` sends `det` to `T · det`, so in a factorization `det = f g`
exactly one factor involves that row (or column). A factor involving row `r` and the other
involving column `c` is impossible: setting the single variable `x_{rc}` to zero would then fix
both factors, hence `det`, which it does not (evaluate at the permutation matrix of the
transposition `(r c)`). So one factor involves every row, and the other is a constant.

## Main results

* `irreducible_det_mvPolynomialX`: the determinant polynomial is irreducible for `n ≥ 1`.
* `exists_eq_C_mul_det_pow_of_eval_ne_zero`: a polynomial with no zero on `GL(n, ℂ)` is a
  nonzero constant times a power of the determinant polynomial.
-/

@[expose] public section


namespace EnumerativeCombinatorics

open MvPolynomial Module

noncomputable section

section

variable {σ : Type*}

/-- The substitution setting the variables `x_s` with `S s` to zero, and fixing the others. -/
def killVars (S : σ → Prop) [DecidablePred S] : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun s => if S s then 0 else X s

/-- Killing the variables of `T` and then those of `S` kills exactly the variables of `U`, where
`U = S ∪ T`. -/
lemma killVars_killVars (S T U : σ → Prop) [DecidablePred S] [DecidablePred T]
    [DecidablePred U] (h : ∀ s, S s ∨ T s ↔ U s) (p : MvPolynomial σ ℂ) :
    killVars S (killVars T p) = killVars U p := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun s => ?_
  simp only [killVars, AlgHom.comp_apply, aeval_X]
  by_cases hT : T s
  · simp [hT, (h s).1 (Or.inr hT)]
  · by_cases hS : S s
    · simp [hT, hS, (h s).1 (Or.inl hS)]
    · have hU : ¬ U s := fun hU => ((h s).2 hU).elim hS hT
      simp [hT, hS, hU]

/-- Evaluating `killVars S p` at `x` is evaluating `p` at `x` with the coordinates in `S` set to
zero. -/
lemma eval_killVars (S : σ → Prop) [DecidablePred S] (x : σ → ℂ) (p : MvPolynomial σ ℂ) :
    eval x (killVars S p) = eval (fun s => if S s then 0 else x s) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [killVars]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p s hp =>
    rw [map_mul, map_mul, hp, map_mul]
    simp only [killVars, aeval_X, eval_X]
    split_ifs <;> simp

/-- Killing every variable leaves the constant coefficient. -/
lemma killVars_true (p : MvPolynomial σ ℂ) :
    killVars (fun _ : σ => True) p = C (constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [killVars]
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
  | mul_X p s hp => simp [killVars] at hp ⊢

/-- The substitution `x_s ↦ x_s T` for the variables with `S s`, into polynomials in one more
variable `T` with coefficients in `ℂ[x_s]`. -/
def markVars (S : σ → Prop) [DecidablePred S] :
    MvPolynomial σ ℂ →ₐ[ℂ] Polynomial (MvPolynomial σ ℂ) :=
  aeval fun s => if S s then Polynomial.C (X s) * Polynomial.X else Polynomial.C (X s)

/-- Evaluating `markVars S p` at `T = t` is the substitution `x_s ↦ x_s t` for `S s`, applied to
`p`. -/
lemma eval_markVars (S : σ → Prop) [DecidablePred S] (t : MvPolynomial σ ℂ)
    (p : MvPolynomial σ ℂ) :
    (markVars S p).eval t = aeval (fun s => if S s then X s * t else X s) p := by
  have key : ((Polynomial.aeval t).restrictScalars ℂ).comp (markVars S) =
      aeval (fun s => if S s then X s * t else X s) := by
    refine algHom_ext fun s => ?_
    simp only [markVars, AlgHom.comp_apply, aeval_X, AlgHom.coe_restrictScalars']
    split_ifs <;> simp
  rw [← key, AlgHom.comp_apply, AlgHom.coe_restrictScalars', Polynomial.coe_aeval_eq_eval]

/-- Evaluating `markVars S p` at `T = 0` is `killVars S p`. -/
lemma eval_zero_markVars (S : σ → Prop) [DecidablePred S] (p : MvPolynomial σ ℂ) :
    (markVars S p).eval 0 = killVars S p := by
  rw [eval_markVars]
  simp only [mul_zero]
  rfl

/-- Evaluating `markVars S p` at `T = 1` recovers `p`. -/
lemma eval_one_markVars (S : σ → Prop) [DecidablePred S] (p : MvPolynomial σ ℂ) :
    (markVars S p).eval 1 = p := by
  rw [eval_markVars]
  simp only [mul_one, ite_self]
  exact aeval_X_left_apply p

/-- If marking the variables `S` multiplies `f g ≠ 0` by `T`, then one of `f`, `g` involves no
variable of `S`. -/
lemma killVars_eq_or (S : σ → Prop) [DecidablePred S] {f g : MvPolynomial σ ℂ} (hfg : f * g ≠ 0)
    (h : markVars S (f * g) = Polynomial.C (f * g) * Polynomial.X) :
    killVars S f = f ∨ killVars S g = g := by
  have hne : ∀ p : MvPolynomial σ ℂ, p ≠ 0 → markVars S p ≠ 0 := fun p hp h0 =>
    hp (by rw [← eval_one_markVars S p, h0, Polynomial.eval_zero])
  have hdeg := Polynomial.natDegree_mul (hne f (left_ne_zero_of_mul hfg))
    (hne g (right_ne_zero_of_mul hfg))
  rw [← map_mul, h, Polynomial.natDegree_C_mul_X _ hfg] at hdeg
  have const : ∀ p : MvPolynomial σ ℂ, (markVars S p).natDegree = 0 → killVars S p = p := by
    intro p hp
    rw [← eval_zero_markVars, Polynomial.eq_C_of_natDegree_eq_zero hp, Polynomial.eval_C]
    conv_rhs => rw [← eval_one_markVars S p, Polynomial.eq_C_of_natDegree_eq_zero hp]
    rw [Polynomial.eval_C]
  rcases Nat.eq_zero_or_pos (markVars S f).natDegree with hf | hf
  · exact Or.inl (const f hf)
  · exact Or.inr (const g (by omega))

variable {n : ℕ}

/-- The evaluation of the determinant polynomial at the entries of a matrix is its
determinant. -/
lemma eval_det_mvPolynomialX_eq_det (A : Matrix (Fin n) (Fin n) ℂ) :
    eval (fun p => A p.1 p.2) (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det = A.det := by
  rw [RingHom.map_det, Matrix.mvPolynomialX_mapMatrix_eval]

/-- Marking the variables of row `r` sends the determinant polynomial `det` to `det · T`. -/
lemma markVars_row_det (r : Fin n) :
    markVars (fun s : Fin n × Fin n => s.1 = r) (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det =
      Polynomial.C (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det * Polynomial.X := by
  rw [AlgHom.map_det]
  have hM : (markVars (fun s : Fin n × Fin n => s.1 = r)).mapMatrix
      (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun a => if a = r then Polynomial.X else 1) *
        (Polynomial.C : MvPolynomial (Fin n × Fin n) ℂ →+* _).mapMatrix
          (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ) := by
    refine Matrix.ext fun a b => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply, markVars,
      aeval_X, Matrix.diagonal_mul, RingHom.mapMatrix_apply]
    split_ifs <;> ring
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
    ← RingHom.map_det, mul_comm]

/-- Marking the variables of column `c` sends the determinant polynomial `det` to `det · T`. -/
lemma markVars_col_det (c : Fin n) :
    markVars (fun s : Fin n × Fin n => s.2 = c) (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det =
      Polynomial.C (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det * Polynomial.X := by
  rw [AlgHom.map_det]
  have hM : (markVars (fun s : Fin n × Fin n => s.2 = c)).mapMatrix
      (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ) =
      (Polynomial.C : MvPolynomial (Fin n × Fin n) ℂ →+* _).mapMatrix
          (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun b => if b = c then Polynomial.X else 1) := by
    refine Matrix.ext fun a b => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply, markVars,
      aeval_X, Matrix.mul_diagonal, RingHom.mapMatrix_apply]
    split_ifs <;> ring
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
    ← RingHom.map_det]

/-- In a factorization `det = f g`, it is impossible that `g` involves no variable of row `r`
while `f` involves no variable of column `c`: setting `x_{rc} = 0` would then fix `det`. -/
lemma false_of_killVars {f g : MvPolynomial (Fin n × Fin n) ℂ}
    (hfg : f * g = (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det) (r c : Fin n)
    (hg : killVars (fun s : Fin n × Fin n => s.1 = r) g = g)
    (hf : killVars (fun s : Fin n × Fin n => s.2 = c) f = f) : False := by
  have hg' : killVars (fun s : Fin n × Fin n => s = (r, c)) g = g := by
    have := killVars_killVars (fun s : Fin n × Fin n => s = (r, c))
      (fun s : Fin n × Fin n => s.1 = r) (fun s : Fin n × Fin n => s.1 = r)
      (fun s => ⟨fun h => h.elim (fun h => by rw [h]) id, Or.inr⟩) g
    rwa [hg] at this
  have hf' : killVars (fun s : Fin n × Fin n => s = (r, c)) f = f := by
    have := killVars_killVars (fun s : Fin n × Fin n => s = (r, c))
      (fun s : Fin n × Fin n => s.2 = c) (fun s : Fin n × Fin n => s.2 = c)
      (fun s => ⟨fun h => h.elim (fun h => by rw [h]) id, Or.inr⟩) f
    rwa [hf] at this
  have hD : killVars (fun s : Fin n × Fin n => s = (r, c))
      (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det =
        (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det := by
    rw [← hfg, map_mul, hf', hg']
  set P : Matrix (Fin n) (Fin n) ℂ := (Equiv.swap r c).permMatrix ℂ
  have hP : P.det ≠ 0 := by
    rw [Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap r c)) with h | h <;> simp [h]
  have h0 := congrArg (eval fun p => P p.1 p.2) hD
  rw [eval_killVars, eval_det_mvPolynomialX_eq_det] at h0
  refine hP (h0.symm.trans ?_)
  have : (fun s : Fin n × Fin n => if s = (r, c) then (0 : ℂ) else P s.1 s.2) =
      fun p => (Matrix.of fun a b => if (a, b) = (r, c) then (0 : ℂ) else P a b) p.1 p.2 := rfl
  rw [this, eval_det_mvPolynomialX_eq_det]
  refine Matrix.det_eq_zero_of_row_eq_zero r fun b => ?_
  by_cases hb : b = c
  · simp [hb]
  · simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hb, Ne.symm hb]

/-- In a factorization `det = f g` in which `g` involves no variable of column `c`, the factor `g`
is a unit. -/
lemma isUnit_of_killVars_col {f g : MvPolynomial (Fin n × Fin n) ℂ}
    (hfg : f * g = (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det) (c : Fin n)
    (hg : killVars (fun s : Fin n × Fin n => s.2 = c) g = g) : IsUnit g := by
  have hD : (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det ≠ 0 :=
    Matrix.det_mvPolynomialX_ne_zero (Fin n) ℂ
  have hrow : ∀ r : Fin n, killVars (fun s : Fin n × Fin n => s.1 = r) g = g := by
    intro r
    rcases killVars_eq_or (fun s : Fin n × Fin n => s.1 = r) (hfg ▸ hD)
      (by rw [hfg, markVars_row_det]) with h | h
    · exact (false_of_killVars (by rw [mul_comm, hfg]) r c h hg).elim
    · exact h
  have hall : ∀ T : Finset (Fin n), killVars (fun s : Fin n × Fin n => s.1 ∈ T) g = g := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [killVars]
    | insert r T _ ih =>
      have := killVars_killVars (fun s : Fin n × Fin n => s.1 = r)
        (fun s : Fin n × Fin n => s.1 ∈ T) (fun s : Fin n × Fin n => s.1 ∈ insert r T)
        (fun s => by simp) g
      rw [← this, ih, hrow]
  have hc := hall Finset.univ
  have htrue : killVars (fun s : Fin n × Fin n => s.1 ∈ Finset.univ) g =
      killVars (fun _ : Fin n × Fin n => True) g := by
    simp only [killVars, Finset.mem_univ]
  rw [htrue, killVars_true] at hc
  rw [← hc]
  refine (IsUnit.mk0 _ fun h0 => ?_).map C
  rw [h0, map_zero] at hc
  exact hD (by rw [← hfg, ← hc, mul_zero])

end

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

variable [FiniteDimensional ℂ V]

/-- The determinant polynomial `det = ∑_σ sgn(σ) ∏_k x_{k σ(k)}` (Mathlib:
`(Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det`) is irreducible in `ℂ[x_{kl}]` for `n ≥ 1`.
(Mathlib has `Matrix.det_mvPolynomialX_ne_zero` but no irreducibility.) -/
@[enumerative_combinatorics "lem_7A2_p442_det_irreducible"]
theorem irreducible_det_mvPolynomialX (hn : 1 ≤ n) :
    Irreducible (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det := by
  have r0 : Fin n := ⟨0, hn⟩
  refine ⟨fun hu => ?_, fun f g hfg => ?_⟩
  · have h := hu.map (killVars (fun s : Fin n × Fin n => s.1 = r0))
    have h0 : killVars (fun s : Fin n × Fin n => s.1 = r0)
        (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det = 0 := by
      rw [AlgHom.map_det]
      refine Matrix.det_eq_zero_of_row_eq_zero r0 fun b => ?_
      simp [killVars]
    rw [h0] at h
    exact not_isUnit_zero h
  · have hD := Matrix.det_mvPolynomialX_ne_zero (Fin n) ℂ
    rcases killVars_eq_or (fun s : Fin n × Fin n => s.2 = r0) (hfg ▸ hD)
      (by rw [← hfg]; exact markVars_col_det r0) with h | h
    · exact Or.inl (isUnit_of_killVars_col (f := g) (by rw [mul_comm]; exact hfg.symm) r0 h)
    · exact Or.inr (isUnit_of_killVars_col hfg.symm r0 h)

/-- A polynomial `q ∈ ℂ[x_{kl}]` with no zero on `GL(n, ℂ)` is a nonzero constant times a power of
the determinant polynomial: `q = c det^j` with `c ∈ ℂ*` and `j ∈ ℕ`. (Proof: Hilbert's
Nullstellensatz, Mathlib's `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`, and the
irreducibility of `det`.) -/
@[enumerative_combinatorics "lem_7A2_p442_nonvanishing_poly_det_power"]
theorem exists_eq_C_mul_det_pow_of_eval_ne_zero {q : MvPolynomial (Fin n × Fin n) ℂ}
    (hq : ∀ g : GL (Fin n) ℂ, eval (glEntries g) q ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ j : ℕ, q = C c * (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det ^ j := by
  set D := (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det
  have hmem : D ∈ (Ideal.span {q}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have hqx : eval x q = 0 := by
      simpa [coe_aeval_eq_eval] using hx q (Ideal.mem_span_singleton_self q)
    change eval x D = 0
    by_contra hx0
    have hA : (Matrix.of fun a b => x (a, b)).det ≠ 0 := by
      rwa [← eval_det_mvPolynomialX_eq_det]
    exact hq (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hA) hqx
  obtain ⟨k, hk⟩ := hmem
  have hdvd : q ∣ D ^ k := Ideal.mem_span_singleton.mp hk
  have hunit : ∀ u : MvPolynomial (Fin n × Fin n) ℂ, IsUnit u → ∃ c : ℂ, c ≠ 0 ∧ u = C c := by
    intro u hu
    obtain ⟨c, hc, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    exact ⟨c, hc.ne_zero, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hD : D = 1 := Matrix.det_isEmpty
    rw [hD, one_pow] at hdvd
    obtain ⟨c, hc, hqc⟩ := hunit q (isUnit_of_dvd_one hdvd)
    exact ⟨c, hc, 0, by rw [pow_zero, mul_one, hqc]⟩
  · have hp : Prime D := (irreducible_det_mvPolynomialX hn).prime
    obtain ⟨j, -, u, hu⟩ := (dvd_prime_pow hp k).mp hdvd
    obtain ⟨c, hc, hcu⟩ := hunit _ (u⁻¹).isUnit
    refine ⟨c, hc, j, ?_⟩
    rw [← hu, ← hcu, mul_comm, mul_assoc, Units.mul_inv, mul_one]

end

end EnumerativeCombinatorics

/-!
## The determinant denominator of a rational representation

The matrix coefficients of a rational representation `φ` of `GL(n, ℂ)` on a finite-dimensional
space have a common denominator `det(A)^{N₀}`, and the twist `det^{N₀} ⊗ φ` is polynomial
(Stanley, *Enumerative Combinatorics* Vol. 2, Appendix 2 to Chapter 7, p. 442).
-/


namespace EnumerativeCombinatorics

open MvPolynomial Module

noncomputable section

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

section

section

/-- Evaluating the determinant polynomial at the entries of `g` gives `det g`. -/
theorem eval_glEntries_det_mvPolynomialX (g : GL (Fin n) ℂ) :
    eval (glEntries g) (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det =
      (g : Matrix (Fin n) (Fin n) ℂ).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [glEntries]

/-- A single matrix coefficient of a rational representation has a power of `det` as
denominator. -/
theorem exists_det_pow_mul_eq_eval {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) (v : V) (f : Dual ℂ V) :
    ∃ k : ℕ, ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
      ∀ g : GL (Fin n) ℂ, (g : Matrix (Fin n) (Fin n) ℂ).det ^ k * f (ρ g v) =
        eval (glEntries g) p := by
  obtain ⟨p, q, hpq⟩ := hρ v f
  obtain ⟨c, hc, k, rfl⟩ := exists_eq_C_mul_det_pow_of_eval_ne_zero fun g => (hpq g).1
  refine ⟨k, C c⁻¹ * p, fun g => ?_⟩
  have h := (hpq g).2
  rw [map_mul, map_pow, eval_C, eval_glEntries_det_mvPolynomialX] at h
  rw [map_mul, eval_C, ← h]
  field_simp

end

/-- The matrix coefficients of a rational representation have a power of the determinant as a
common denominator: there is `N₀ ∈ ℕ` such that for every `v ∈ V` and `f ∈ V*` there is a
polynomial `p` with `det(A)^{N₀} f(φ(A) v) = p(A)` for all `A ∈ GL(n, ℂ)`. -/
@[enumerative_combinatorics "lem_7A2_p442_rational_rep_det_denominator"]
theorem exists_det_pow_mul_eq_eval_of_isRationalRep [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) :
    ∃ N₀ : ℕ, ∀ (v : V) (f : Dual ℂ V), ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
      ∀ g : GL (Fin n) ℂ, (g : Matrix (Fin n) (Fin n) ℂ).det ^ N₀ * f (ρ g v) =
        eval (glEntries g) p := by
  let b := Module.finBasis ℂ V
  choose k P hP using fun ij : Fin (finrank ℂ V) × Fin (finrank ℂ V) =>
    exists_det_pow_mul_eq_eval hρ (b ij.2) (b.coord ij.1)
  refine ⟨Finset.univ.sup k, fun v f => ?_⟩
  set D := (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det
  refine ⟨∑ ij : Fin (finrank ℂ V) × Fin (finrank ℂ V),
    C (b.repr v ij.2 * f (b ij.1)) * (D ^ (Finset.univ.sup k - k ij) * P ij), fun g => ?_⟩
  have hv : f (ρ g v) = ∑ ij : Fin (finrank ℂ V) × Fin (finrank ℂ V),
      b.repr v ij.2 * f (b ij.1) * b.coord ij.1 (ρ g (b ij.2)) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← b.sum_repr (ρ g (b j))]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Basis.coord_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hv, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  have hk : k ij ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ ij)
  rw [eval_mul, eval_mul, eval_pow, eval_C, eval_glEntries_det_mvPolynomialX, ← hP ij,
    ← Nat.sub_add_cancel hk, pow_add, Nat.add_sub_cancel]
  ring

/-- A rational representation `φ` of `GL(n, ℂ)` becomes polynomial after a twist by a power of the
determinant: there is `N ∈ ℕ` with `det^N ⊗ φ` polynomial. -/
@[enumerative_combinatorics "lem_7A2_p442_rational_det_twist"]
theorem exists_isPolynomialRep_detTwist_of_isRationalRep
    [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsRationalRep ρ) :
    ∃ N : ℕ, IsPolynomialRep (detTwist ρ N) := by
  obtain ⟨N₀, hN₀⟩ := exists_det_pow_mul_eq_eval_of_isRationalRep hρ
  refine ⟨N₀, fun v f => ?_⟩
  obtain ⟨p, hp⟩ := hN₀ v f
  refine ⟨p, fun g => ?_⟩
  rw [← hp g]
  simp [detTwist, Matrix.GeneralLinearGroup.val_det_apply]

end

end

end EnumerativeCombinatorics
