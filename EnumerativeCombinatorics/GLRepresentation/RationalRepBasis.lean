/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Basic

/-!
# Independence of the bases; homogeneity of polynomial representations

Polynomiality and rationality of a representation `φ` of `GL(n, ℂ)` do not depend on the ordered
bases chosen, and a polynomial representation is homogeneous of degree `m` exactly when its matrix
entries are homogeneous polynomials of degree `m` (Stanley, *Enumerative Combinatorics* Vol. 2,
Appendix 2 to Chapter 7, p. 440).

The proofs rest on two facts: a matrix coefficient `A ↦ f(φ(A) v)` is a fixed linear combination
of the entries of the matrix of `φ(A)` in a basis, and the entries of `A` and of `P A P⁻¹` are
linear functions of one another, so a polynomial in one is a polynomial in the other.

## Main results

* `EnumerativeCombinatorics.isPolynomialRep_iff_basis`: polynomiality of `φ` may be tested on
  the matrix entries of `φ(A)` in any basis, as polynomials in the entries of `P A P⁻¹`.
* `EnumerativeCombinatorics.isRationalRep_iff_basis`: the same for rationality.
* `EnumerativeCombinatorics.isHomogeneousRep_iff_isHomogeneous`: a polynomial `φ` is
  homogeneous of degree `m` if and only if its matrix entries are homogeneous of degree `m`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Module

noncomputable section

section

variable {n : ℕ}

/-- `F` is a polynomial function of the point `e g ∈ ℂ^{n × n}`. -/
def IsPolyAt (e : GL (Fin n) ℂ → Fin n × Fin n → ℂ) (F : GL (Fin n) ℂ → ℂ) : Prop :=
  ∃ p : MvPolynomial (Fin n × Fin n) ℂ, ∀ g, F g = eval (e g) p

/-- `F` is a rational function `p / q` of the point `e g ∈ ℂ^{n × n}`, with `q` nonvanishing at
every `e g`. -/
def IsRatAt (e : GL (Fin n) ℂ → Fin n × Fin n → ℂ) (F : GL (Fin n) ℂ → ℂ) : Prop :=
  ∃ p q : MvPolynomial (Fin n × Fin n) ℂ, ∀ g, eval (e g) q ≠ 0 ∧ F g * eval (e g) q = eval (e g) p

variable {e e₁ e₂ : GL (Fin n) ℂ → Fin n × Fin n → ℂ} {F : GL (Fin n) ℂ → ℂ}

/-- If every polynomial in `e₂ g` is a polynomial in `e₁ g`, then a polynomial function of `e₂ g`
is a polynomial function of `e₁ g`. -/
theorem IsPolyAt.of_transfer (h : ∀ p, ∃ p', ∀ g, eval (e₁ g) p' = eval (e₂ g) p)
    (hF : IsPolyAt e₂ F) : IsPolyAt e₁ F := by
  obtain ⟨p, hp⟩ := hF
  obtain ⟨p', hp'⟩ := h p
  exact ⟨p', fun g => (hp g).trans (hp' g).symm⟩

/-- If every polynomial in `e₂ g` is a polynomial in `e₁ g`, then a rational function of `e₂ g`
is a rational function of `e₁ g`. -/
theorem IsRatAt.of_transfer (h : ∀ p, ∃ p', ∀ g, eval (e₁ g) p' = eval (e₂ g) p)
    (hF : IsRatAt e₂ F) : IsRatAt e₁ F := by
  obtain ⟨p, q, hpq⟩ := hF
  obtain ⟨p', hp'⟩ := h p
  obtain ⟨q', hq'⟩ := h q
  exact ⟨p', q', fun g => by rw [hp', hq']; exact hpq g⟩

/-- A finite linear combination of polynomial functions of `e g` is a polynomial function of
`e g`. -/
theorem IsPolyAt.sum_mul {κ : Type*} (s : Finset κ) (c : κ → ℂ) {F : κ → GL (Fin n) ℂ → ℂ}
    (hF : ∀ k ∈ s, IsPolyAt e (F k)) : IsPolyAt e fun g => ∑ k ∈ s, c k * F k g := by
  choose! p hp using hF
  refine ⟨∑ k ∈ s, C (c k) * p k, fun g => ?_⟩
  simp only [map_sum, map_mul, eval_C]
  exact Finset.sum_congr rfl fun k hk => by rw [hp k hk g]

/-- The zero function is a rational function of `e g`. -/
theorem IsRatAt.zero : IsRatAt e fun _ => 0 :=
  ⟨0, 1, fun _ => by simp⟩

/-- The sum of two rational functions of `e g` is a rational function of `e g`. -/
theorem IsRatAt.add {F₁ F₂ : GL (Fin n) ℂ → ℂ} (h₁ : IsRatAt e F₁) (h₂ : IsRatAt e F₂) :
    IsRatAt e fun g => F₁ g + F₂ g := by
  obtain ⟨p₁, q₁, h₁⟩ := h₁
  obtain ⟨p₂, q₂, h₂⟩ := h₂
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, fun g => ⟨?_, ?_⟩⟩
  · rw [map_mul]
    exact mul_ne_zero (h₁ g).1 (h₂ g).1
  · simp only [map_add, map_mul]
    linear_combination eval (e g) q₂ * (h₁ g).2 + eval (e g) q₁ * (h₂ g).2

/-- A constant multiple of a rational function of `e g` is a rational function of `e g`. -/
theorem IsRatAt.const_mul (c : ℂ) (hF : IsRatAt e F) : IsRatAt e fun g => c * F g := by
  obtain ⟨p, q, h⟩ := hF
  refine ⟨C c * p, q, fun g => ⟨(h g).1, ?_⟩⟩
  simp only [map_mul, eval_C]
  linear_combination c * (h g).2

/-- A finite linear combination of rational functions of `e g` is a rational function of `e g`. -/
theorem IsRatAt.sum_mul {κ : Type*} (s : Finset κ) (c : κ → ℂ) {F : κ → GL (Fin n) ℂ → ℂ}
    (hF : ∀ k ∈ s, IsRatAt e (F k)) : IsRatAt e fun g => ∑ k ∈ s, c k * F k g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsRatAt.zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact ((hF k (Finset.mem_insert_self k s)).const_mul (c k)).add
      (ih fun k' hk' => hF k' (Finset.mem_insert_of_mem hk'))

/-- Substituting the entries of `A M B` into a polynomial gives a polynomial in the entries
of `M`. -/
theorem exists_eval_mul_mul (A B : Matrix (Fin n) (Fin n) ℂ) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    ∃ p' : MvPolynomial (Fin n × Fin n) ℂ, ∀ M : Matrix (Fin n) (Fin n) ℂ,
      eval (fun ij => M ij.1 ij.2) p' = eval (fun ij => (A * M * B) ij.1 ij.2) p := by
  refine ⟨bind₁ (fun ij => ∑ k, ∑ l, C (A ij.1 k * B l ij.2) * X (k, l)) p, fun M => ?_⟩
  change eval₂Hom (RingHom.id ℂ) _ (bind₁ _ p) = eval₂Hom (RingHom.id ℂ) _ p
  rw [eval₂Hom_bind₁]
  congr 2
  funext ij
  simp only [map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', RingHom.id_apply, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

/-- Every polynomial in the entries of `g` is a polynomial in the entries of `P g P⁻¹`. -/
theorem exists_eval_glEntries_conj_eq (P : GL (Fin n) ℂ) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    ∃ p', ∀ g : GL (Fin n) ℂ, eval (glEntries (P * g * P⁻¹)) p' = eval (glEntries g) p := by
  obtain ⟨p', hp'⟩ := exists_eval_mul_mul ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) P p
  refine ⟨p', fun g => ?_⟩
  have hg : ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * ((P * g * P⁻¹ : GL (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) * (P : Matrix (Fin n) (Fin n) ℂ) = g := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  have := hp' ((P * g * P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  rw [hg] at this
  exact this

/-- Every polynomial in the entries of `P g P⁻¹` is a polynomial in the entries of `g`. -/
theorem exists_eval_glEntries_eq_conj (P : GL (Fin n) ℂ) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    ∃ p', ∀ g : GL (Fin n) ℂ, eval (glEntries g) p' = eval (glEntries (P * g * P⁻¹)) p := by
  obtain ⟨p', hp'⟩ := exists_eval_mul_mul (P : Matrix (Fin n) (Fin n) ℂ)
    ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p
  refine ⟨p', fun g => ?_⟩
  have := hp' (g : Matrix (Fin n) (Fin n) ℂ)
  rw [← Units.val_mul, ← Units.val_mul] at this
  exact this

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The `(i, j)` entry of the matrix of `T` in the basis `b` is the `i`-th coordinate of
`T (b j)`. -/
theorem toMatrix_apply_eq_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V)
    (T : V →ₗ[ℂ] V) (i j : ι) : LinearMap.toMatrix b b T i j = b.coord i (T (b j)) := by
  rw [LinearMap.toMatrix_apply, Basis.coord_apply]

/-- A matrix coefficient `f (T v)` is a fixed linear combination of the entries of the matrix of
`T` in the basis `b`. -/
theorem apply_eq_sum_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V)
    (T : V →ₗ[ℂ] V) (v : V) (f : Dual ℂ V) :
    f (T v) = ∑ k : ι × ι, f (b k.1) * b.repr v k.2 * LinearMap.toMatrix b b T k.1 k.2 := by
  conv_lhs => rw [← b.sum_repr (T v)]
  rw [Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, ← LinearMap.toMatrix_mulVec_repr b b T v, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The entries of `α g` are the entries of `g` multiplied by `α`. -/
theorem glEntries_scalarGL_mul (α : ℂˣ) (g : GL (Fin n) ℂ) :
    glEntries (scalarGL α * g) = fun ij => (α : ℂ) * glEntries g ij := by
  funext ij
  simp [glEntries, scalarGL, Matrix.scalar_apply, Matrix.diagonal_mul]

/-- Scaling the point of evaluation of a polynomial all of whose monomials have degree `d`. -/
theorem eval_mul_of_degree {σ : Type*} {p : MvPolynomial σ ℂ} {d : ℕ}
    (hp : ∀ s, coeff s p ≠ 0 → s.degree = d) (c : ℂ) (x : σ → ℂ) :
    eval (fun i => c * x i) p = c ^ d * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := hp s (mem_support_iff.mp hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hd, Finsupp.degree_apply]
  ring

/-- A polynomial agreeing with `α ↦ α ^ k * c` at every `α ≠ 0` has `k`-th coefficient `c`. -/
theorem coeff_eq_of_eval_eq_pow_mul {R : Polynomial ℂ} {c : ℂ} {k : ℕ}
    (h : ∀ α : ℂ, α ≠ 0 → R.eval α = α ^ k * c) : R.coeff k = c := by
  have hinf : {α : ℂ | α ≠ 0}.Infinite := (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hz : R - Polynomial.C c * Polynomial.X ^ k = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun α hα => ?_)
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [h α hα]
    ring
  have := congrArg (fun r => Polynomial.coeff r k) hz
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, ↓reduceIte,
    Polynomial.coeff_zero] at this
  linear_combination this

/-- If `R(α) α ^ k = c` for every `α ≠ 0` with `0 < k`, then `c = 0`. -/
theorem eq_zero_of_eval_mul_pow_eq {R : Polynomial ℂ} {c : ℂ} {k : ℕ} (hk : 0 < k)
    (h : ∀ α : ℂ, α ≠ 0 → R.eval α * α ^ k = c) : c = 0 := by
  have hinf : {α : ℂ | α ≠ 0}.Infinite := (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hz : R * Polynomial.X ^ k - Polynomial.C c = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun α hα => ?_)
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [h α hα, sub_self]
  have := congrArg (fun r => Polynomial.coeff r 0) hz
  simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow', Polynomial.coeff_C_zero,
    Polynomial.coeff_zero] at this
  rw [if_neg (by omega)] at this
  linear_combination -this

/-- If `p(α x) = α^m p(x)` for every `α ≠ 0`, then `p(x)` is the value at `x` of the degree-`m`
homogeneous component of `p` (and `0` if `m < 0`). -/
theorem eval_eq_eval_homogeneousComponent {σ : Type*} (p : MvPolynomial σ ℂ) (x : σ → ℂ) (m : ℤ)
    (h : ∀ α : ℂ, α ≠ 0 → eval (fun i => α * x i) p = α ^ m * eval x p) :
    eval x p = eval x (if 0 ≤ m then homogeneousComponent m.toNat p else 0) := by
  set N := p.totalDegree + 1
  set R : Polynomial ℂ := ∑ d ∈ Finset.range N,
    Polynomial.C (eval x (homogeneousComponent d p)) * Polynomial.X ^ d with hRdef
  have hR : ∀ α, R.eval α = eval (fun i => α * x i) p := by
    intro α
    conv_rhs => rw [← sum_homogeneousComponent p]
    simp only [hRdef, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [eval_mul_of_degree (d := d) (fun s hs => ?_), mul_comm]
    rw [coeff_homogeneousComponent] at hs
    by_contra hsd
    exact hs (if_neg hsd)
  have hcoeff : ∀ k, R.coeff k = eval x (homogeneousComponent k p) := by
    intro k
    simp only [hRdef, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [homogeneousComponent_eq_zero k p (by simp [N] at hk; omega), map_zero]
  split_ifs with hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [Int.toNat_natCast, ← hcoeff]
    exact (coeff_eq_of_eval_eq_pow_mul fun α hα => by rw [hR, h α hα, zpow_natCast]).symm
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat (le_of_lt (not_le.mp hm))
    rw [map_zero]
    refine eq_zero_of_eval_mul_pow_eq (R := R) (k := k) (by omega) fun α hα => ?_
    rw [hR, h α hα, hk, zpow_neg, zpow_natCast]
    linear_combination eval x p * inv_mul_cancel₀ (pow_ne_zero k hα)

end

section


variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The matrix entries of a polynomial representation in a basis `b` are polynomials in the
entries of `g`. -/
theorem IsPolynomialRep.exists_toMatrix_eq_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ V) {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsPolynomialRep ρ)
    (i j : ι) : ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
      ∀ g : GL (Fin n) ℂ, LinearMap.toMatrix b b (ρ g) i j = eval (glEntries g) p := by
  obtain ⟨p, hp⟩ := hρ (b j) (b.coord i)
  exact ⟨p, fun g => (toMatrix_apply_eq_coord b (ρ g) i j).trans (hp g)⟩

/-- Polynomiality does not depend on the ordered bases (p. 440, "it is clear that the notion of
polynomial … representation is independent of the choice of ordered bases of `V` and `W`"): for
any ordered basis `b` of the representation space and any change of basis `P` of `ℂ^n`, `φ` is
polynomial if and only if every entry of the matrix of `φ(A)` in `b` is a fixed polynomial in the
entries of `P A P⁻¹` (the matrix of `A` in the basis given by `P`; `P = 1` is the standard
basis). -/
@[enumerative_combinatorics "lem_7A2_p440_basis_independent"]
theorem isPolynomialRep_iff_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V)
    (P : GL (Fin n) ℂ) (ρ : Representation ℂ (GL (Fin n) ℂ) V) :
    IsPolynomialRep ρ ↔ ∀ i j : ι, ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
      ∀ g : GL (Fin n) ℂ, LinearMap.toMatrix b b (ρ g) i j = eval (glEntries (P * g * P⁻¹)) p := by
  constructor
  · intro hρ i j
    exact IsPolyAt.of_transfer (e₂ := glEntries) (exists_eval_glEntries_conj_eq P)
      (IsPolynomialRep.exists_toMatrix_eq_eval b hρ i j)
  · intro h v f
    have h' : ∀ k ∈ (Finset.univ : Finset (ι × ι)),
        IsPolyAt glEntries fun g => LinearMap.toMatrix b b (ρ g) k.1 k.2 :=
      fun k _ => IsPolyAt.of_transfer (exists_eval_glEntries_eq_conj P) (h k.1 k.2)
    obtain ⟨p, hp⟩ := IsPolyAt.sum_mul _ (fun k => f (b k.1) * b.repr v k.2) h'
    exact ⟨p, fun g => by rw [apply_eq_sum_toMatrix b]; exact hp g⟩

/-- Rationality does not depend on the ordered bases (p. 440, the rational half of the same
remark): for any ordered basis `b` of the representation space and any change of basis `P` of
`ℂ^n`, `φ` is rational if and only if every entry of the matrix of `φ(A)` in `b` is a fixed
rational function `p/q` of the entries of `P A P⁻¹`, with `q` nonvanishing on `GL(n, ℂ)`. -/
@[enumerative_combinatorics "lem_7A2_p440_basis_independent_rational"]
theorem isRationalRep_iff_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V)
    (P : GL (Fin n) ℂ) (ρ : Representation ℂ (GL (Fin n) ℂ) V) :
    IsRationalRep ρ ↔ ∀ i j : ι, ∃ p q : MvPolynomial (Fin n × Fin n) ℂ,
      ∀ g : GL (Fin n) ℂ, eval (glEntries (P * g * P⁻¹)) q ≠ 0 ∧
        LinearMap.toMatrix b b (ρ g) i j * eval (glEntries (P * g * P⁻¹)) q =
          eval (glEntries (P * g * P⁻¹)) p := by
  constructor
  · intro hρ i j
    refine IsRatAt.of_transfer (e₂ := glEntries) (exists_eval_glEntries_conj_eq P) ?_
    obtain ⟨p, q, hpq⟩ := hρ (b j) (b.coord i)
    exact ⟨p, q, fun g => ⟨(hpq g).1,
      (congrArg (· * _) (toMatrix_apply_eq_coord b (ρ g) i j)).trans (hpq g).2⟩⟩
  · intro h v f
    have h' : ∀ k ∈ (Finset.univ : Finset (ι × ι)),
        IsRatAt glEntries fun g => LinearMap.toMatrix b b (ρ g) k.1 k.2 :=
      fun k _ => IsRatAt.of_transfer (exists_eval_glEntries_eq_conj P) (h k.1 k.2)
    obtain ⟨p, q, hpq⟩ := IsRatAt.sum_mul _ (fun k => f (b k.1) * b.repr v k.2) h'
    exact ⟨p, q, fun g => by rw [apply_eq_sum_toMatrix b]; exact hpq g⟩

/-- Homogeneity of a polynomial representation (p. 440): if `φ` is polynomial, then `φ` is
homogeneous of degree `m ∈ ℤ` if and only if, in an ordered basis `b`, each entry of `φ(A)` is a
homogeneous polynomial of degree `m` in the entries of `A`: a polynomial every monomial of which
has total degree `m` (so the polynomial is `0` when `m < 0`). The book states the same for
rational representations and homogeneous rational functions; that half is not stated here. -/
@[enumerative_combinatorics "lem_7A2_p440_homogeneous_iff"]
theorem isHomogeneousRep_iff_isHomogeneous {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ V) {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsPolynomialRep ρ) (m : ℤ) :
    IsHomogeneousRep ρ m ↔ ∀ i j : ι, ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
      (∀ s, coeff s p ≠ 0 → (s.degree : ℤ) = m) ∧
        ∀ g : GL (Fin n) ℂ, LinearMap.toMatrix b b (ρ g) i j = eval (glEntries g) p := by
  constructor
  · intro hm i j
    obtain ⟨p, hp⟩ := IsPolynomialRep.exists_toMatrix_eq_eval b hρ i j
    refine ⟨if 0 ≤ m then homogeneousComponent m.toNat p else 0, fun s hs => ?_, fun g => ?_⟩
    · split_ifs at hs with h0
      · rw [coeff_homogeneousComponent] at hs
        split_ifs at hs with hd
        · omega
        · exact (hs rfl).elim
      · exact absurd (coeff_zero s) hs
    · rw [hp g]
      refine eval_eq_eval_homogeneousComponent p _ m fun α hα => ?_
      have hscale := congrArg (fun T => LinearMap.toMatrix b b T i j) (hm (Units.mk0 α hα) g)
      rwa [map_smul, Matrix.smul_apply, smul_eq_mul, hp, hp, glEntries_scalarGL_mul,
        Units.val_zpow_eq_zpow_val, Units.val_mk0] at hscale
  · intro h α g
    apply (LinearMap.toMatrix b b).injective
    ext i j
    obtain ⟨p, hpdeg, hp⟩ := h i j
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, hp, hp, glEntries_scalarGL_mul,
      Units.val_zpow_eq_zpow_val]
    rcases le_or_gt 0 m with hm0 | hm0
    · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
      rw [eval_mul_of_degree (d := d) (fun s hs => by exact_mod_cast hpdeg s hs), zpow_natCast]
    · have hp0 : p = 0 := by
        ext s
        by_contra hs
        have := hpdeg s hs
        omega
      simp [hp0]

end

end

end EnumerativeCombinatorics
