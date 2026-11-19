/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.GLRepresentation.RationalRepBasis
public import EnumerativeCombinatorics.GLRepresentation.Character.WeightMultiset

/-!
# Composition of polynomial representations of `GL(n, ℂ)`

Appendix 2 of Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
pp. 446-447:

* `isPolynomialRep_comp`: the composition `ψφ` of polynomial representations
  `φ : GL(V) → GL(W)` and `ψ : GL(W) → GL(Y)` is a polynomial representation of `GL(V)`;
* `isWeightMultiset_comp`: the eigenvalues of `ψφ(A)` are the monomials `x^b` evaluated at
  `x_i = θ^{a^i}`, `x^b ∈ M_ψ`, where `θ^{a^1}, …, θ^{a^N}` are the eigenvalues of `φ(A)`;
* `charLaurent_comp_eq_aeval`: (A2.159), `char(ψφ) = g(x^{a^1}, …, x^{a^N})` when
  `char φ = x^{a^1} + ⋯ + x^{a^N}` and `g = char ψ`.

After choosing bases of `V`, `W` and `Y` (of dimensions `n`, `N` and `N'`), a representation
`φ : GL(V) → GL(W)` is a group homomorphism `GL(n, ℂ) →* GL(N, ℂ)`, which acts on `ℂ^N` as the
representation `(stdRep N).comp φ`.
-/

@[expose] public section

/-!
## The composition of polynomial representations is polynomial

Appendix 2 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 446:
if `φ : GL(n, ℂ) → GL(N, ℂ)` and `ψ : GL(N, ℂ) → GL(N', ℂ)` are polynomial matrix
representations, then so is `ψφ`.

Each entry `φ(A)_{ij}` is a polynomial `p_{ij}` in the entries of `A`, and each matrix
coefficient of `ψ(B)` is a polynomial `q` in the entries of `B`; the matrix coefficient of
`ψ(φ(A))` is then `q(p_{ij}(A))`, the polynomial `bind₁ p q` evaluated at the entries of `A`.

## Main results

* `EnumerativeCombinatorics.exists_glEntries_eq_eval`: the entries of `φ(A)` are
  polynomials in the entries of `A`.
* `EnumerativeCombinatorics.isPolynomialRep_comp`: the composition of polynomial
  representations is polynomial.
-/

namespace EnumerativeCombinatorics

section

open MvPolynomial

variable {n N N' : ℕ}

/-- If `φ` is a polynomial matrix representation, then there are polynomials `p_{ij}` with
`φ(A)_{ij} = p_{ij}(A)` for every `A ∈ GL(n, ℂ)`. -/
theorem exists_glEntries_eq_eval (φ : GL (Fin n) ℂ →* GL (Fin N) ℂ)
    (hφ : IsPolynomialRep ((stdRep N).comp φ)) :
    ∃ p : Fin N × Fin N → MvPolynomial (Fin n × Fin n) ℂ,
      ∀ g : GL (Fin n) ℂ, glEntries (φ g) = fun ij => eval (glEntries g) (p ij) := by
  choose p hp using fun ij : Fin N × Fin N =>
    hφ (Pi.single ij.2 1) (LinearMap.proj ij.1)
  refine ⟨p, fun g => funext fun ij => ?_⟩
  rw [← hp ij g]
  simp [glEntries, stdRep]

/-- The composition of polynomial representations is polynomial (p. 446): if
`φ : GL(V) → GL(W)` and `ψ : GL(W) → GL(Y)` are polynomial representations, then
`ψφ : GL(V) → GL(Y)` is a polynomial representation of `GL(V)`. Here `V`, `W`, `Y` are
`ℂ^n`, `ℂ^N`, `ℂ^{N'}` (the book's finite-dimensional spaces after choosing bases), and `φ`,
`ψ` are matrix representations, acting on `ℂ^N` and `ℂ^{N'}` by matrix multiplication. -/
@[enumerative_combinatorics "lem_7A2_p446_comp_polynomial"]
theorem isPolynomialRep_comp (φ : GL (Fin n) ℂ →* GL (Fin N) ℂ)
    (ψ : GL (Fin N) ℂ →* GL (Fin N') ℂ) (hφ : IsPolynomialRep ((stdRep N).comp φ))
    (hψ : IsPolynomialRep ((stdRep N').comp ψ)) :
    IsPolynomialRep ((stdRep N').comp (ψ.comp φ)) := by
  obtain ⟨p, hp⟩ := exists_glEntries_eq_eval φ hφ
  intro v f
  obtain ⟨q, hq⟩ := hψ v f
  refine ⟨bind₁ p q, fun g => ?_⟩
  simp only [MonoidHom.coe_comp, Function.comp_apply] at hq ⊢
  rw [hq, hp g]
  exact (eval₂Hom_bind₁ _ _ _ _).symm

end

end EnumerativeCombinatorics

/-!
## The eigenvalues of a composition of representations

Appendix 2 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 447,
the first half of (A2.159): if the eigenvalues of `φ(A)` are the `θ^{a^j}` whenever those of `A`
are `θ_1, …, θ_n`, and the eigenvalues of `ψ(B)` are the `ζ^b`, `x^b ∈ M_ψ`, whenever those of
`B` are `ζ_1, …, ζ_N`, then the eigenvalues of `ψφ(A)` are the `θ^{b_1 a^1 + ⋯ + b_N a^N}`.

## Main results

* `EnumerativeCombinatorics.monoEval_monoUnits`: `ζ^b = θ^{∑ b_j a^j}` for
  `ζ_j = θ^{a^j}`.
* `EnumerativeCombinatorics.isWeightMultiset_comp`: the weight multiset of `ψφ`.
-/

namespace EnumerativeCombinatorics

section

variable {n N N' : ℕ}

/-- The point `ζ ∈ (ℂ*)^N` with `ζ_j = θ^{a^j}`. -/
def monoUnits (θ : Fin n → ℂˣ) (a : Fin N → (Fin n →₀ ℤ)) : Fin N → ℂˣ :=
  fun j => ∏ i, θ i ^ a j i

/-- The `j`-th coordinate of `monoUnits θ a`, as a complex number, is `θ^{a^j}`. -/
@[simp]
lemma coe_monoUnits (θ : Fin n → ℂˣ) (a : Fin N → (Fin n →₀ ℤ)) (j : Fin N) :
    (monoUnits θ a j : ℂ) = monoEval θ (a j) :=
  rfl

/-- The characteristic polynomial of `g` acting on `ℂ^N` is that of the matrix `g`. -/
lemma charpoly_stdRep (g : GL (Fin N) ℂ) :
    (stdRep N g).charpoly = (g : Matrix (Fin N) (Fin N) ℂ).charpoly :=
  Matrix.charpoly_toLin' _

/-- Evaluating `x^b` at `x_j = θ^{a^j}` gives `θ^{b_1 a^1 + ⋯ + b_N a^N}`. -/
lemma monoEval_monoUnits (θ : Fin n → ℂˣ) (a : Fin N → (Fin n →₀ ℤ)) (b : Fin N →₀ ℤ) :
    monoEval (monoUnits θ a) b = monoEval θ (∑ j, b j • a j) := by
  have zpow_finset_sum : ∀ (x : ℂˣ) (s : Finset (Fin N)) (f : Fin N → ℤ),
      x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
    intro x s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add, ih]
  unfold monoEval monoUnits
  congr 1
  simp_rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    zpow_finset_sum, ← Finset.prod_zpow, mul_comm (b _), zpow_mul]
  exact Finset.prod_comm

/-- The eigenvalues of `ψφ(A)` (p. 447, the first half of (A2.159)): if the eigenvalues of
`φ(A)` are the monomials `θ^{a^1}, …, θ^{a^N}` (`x^a ∈ M_φ`, listed in some order) whenever
`θ_1, …, θ_n` are the eigenvalues of `A`, and the eigenvalues of `ψ(B)` are the `ζ^b`,
`x^b ∈ M_ψ`, whenever `ζ_1, …, ζ_N` are those of `B`, then the eigenvalues of `ψφ(A)` are the
monomials `x^b` evaluated at `x_j = θ^{a^j}`, i.e. `θ^{b_1 a^1 + ⋯ + b_N a^N}`, `x^b ∈ M_ψ`. -/
@[enumerative_combinatorics "lem_7A2_p447_eqA2_159_eigen"]
theorem isWeightMultiset_comp (φ : GL (Fin n) ℂ →* GL (Fin N) ℂ)
    (ψ : GL (Fin N) ℂ →* GL (Fin N') ℂ) (a : Fin N → (Fin n →₀ ℤ))
    (Mψ : Multiset (Fin N →₀ ℤ))
    (hφ : IsWeightMultiset ((stdRep N).comp φ) (Finset.univ.val.map a))
    (hψ : IsWeightMultiset ((stdRep N').comp ψ) Mψ) :
    IsWeightMultiset ((stdRep N').comp (ψ.comp φ)) (Mψ.map fun b => ∑ j, b j • a j) := by
  intro g θ hθ
  have hζ : AreEigenvalues ((φ g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)
      (monoUnits θ a) := by
    have h := hφ g θ hθ
    rw [MonoidHom.comp_apply, charpoly_stdRep] at h
    rw [AreEigenvalues, h, Multiset.map_map]
    rfl
  have h := hψ (φ g) (monoUnits θ a) hζ
  rw [MonoidHom.comp_apply] at h
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h, Multiset.map_map]
  exact Multiset.map_congr rfl fun b _ => monoEval_monoUnits θ a b

end

end EnumerativeCombinatorics

/-!
## The character of a composition of polynomial representations

Appendix 2 of Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
p. 447, (A2.159): if `char φ = x^{a^1} + ⋯ + x^{a^N}` and `char ψ = g`, then
`char(ψφ) = g(x^{a^1}, …, x^{a^N})`.

The weight multiset of `φ` is `{a^1, …, a^N}`, since a character determines its weight multiset.
If `M_ψ` is the weight multiset of `ψ`, the weight multiset of `ψφ` is the image of `M_ψ` under
the additive map `L : b ↦ ∑_j b_j a^j`. The algebra map of Laurent polynomials induced by `L`
sends `char ψ = ∑_{b ∈ M_ψ} x^b` to `char(ψφ)`, and it sends `x_j` to `x^{a^j}`, so it agrees
with substituting `x_j ↦ x^{a^j}` on polynomials.
-/

namespace EnumerativeCombinatorics

section

open MvPolynomial

variable {n N N' : ℕ}

/-- The coefficient of `x^b` in `∑_{x^a ∈ M} x^a` is the multiplicity of `b` in `M`. -/
theorem coeff_multiset_sum_single {ι : Type*} [AddMonoid ι] [DecidableEq ι] (M : Multiset ι)
    (b : ι) : (M.map fun a => AddMonoidAlgebra.single a (1 : ℂ)).sum.coeff b = M.count b := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      Multiset.count_cons, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hab : a = b
    · subst hab
      simp [add_comm]
    · simp [hab, Ne.symm hab]

/-- A multiset of Laurent monomials is determined by their sum. -/
theorem multiset_eq_of_sum_single_eq {ι : Type*} [AddMonoid ι] {M M' : Multiset ι}
    (h : (M.map fun a => AddMonoidAlgebra.single a (1 : ℂ)).sum =
      (M'.map fun a => AddMonoidAlgebra.single a (1 : ℂ)).sum) : M = M' := by
  classical
  ext b
  have := congrArg (·.coeff b) h
  simp only [coeff_multiset_sum_single] at this
  exact_mod_cast this

/-- The additive map `b ↦ ∑_j b_j a^j` from `ℤ^N` to `ℤ^n`. -/
noncomputable def weightSubst (a : Fin N → (Fin n →₀ ℤ)) : (Fin N →₀ ℤ) →+ (Fin n →₀ ℤ) :=
  AddMonoidHom.mk' (fun b => ∑ j, b j • a j) fun b c => by
    simp [add_smul, Finset.sum_add_distrib]

/-- `toLaurentMv` sends the monomial `c x^s` to the Laurent monomial `c x^s`. -/
theorem toLaurentMv_monomial_eq_single_mapRange (s : Fin n →₀ ℕ) (c : ℂ) :
    toLaurentMv n (monomial s c) =
      AddMonoidAlgebra.single (Finsupp.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero s) c := by
  simp [toLaurentMv, monomial]

/-- The algebra map of Laurent polynomials induced by `b ↦ ∑_j b_j a^j`, after `toLaurentMv`, is
the substitution `x_j ↦ x^{a^j}` followed by `toLaurentMv`. -/
theorem mapDomainAlgHom_weightSubst_toLaurentMv (a : Fin N → (Fin n →₀ ℕ))
    (g : MvPolynomial (Fin N) ℂ) :
    AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
        (weightSubst fun i => Finsupp.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero (a i))
        (toLaurentMv N g) =
      toLaurentMv n (aeval (fun i => monomial (a i) 1) g) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, X, toLaurentMv_monomial_eq_single_mapRange,
    toLaurentMv_monomial_eq_single_mapRange, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single]
  congr 1
  simp [weightSubst, Finsupp.single_apply]

/-- The character of a composition ((A2.159), p. 447): if `φ : GL(V) → GL(W)` and
`ψ : GL(W) → GL(Y)` are polynomial representations with `char φ = x^{a^1} + ⋯ + x^{a^N}` and
`char ψ = g`, then `char(ψφ) = g(x^{a^1}, …, x^{a^N})`. A monomial `x^{a^i} = 1` (`a^i = 0`, a
trivial summand of `φ`) is allowed. -/
@[enumerative_combinatorics "lem_7A2_p447_eqA2_159"]
theorem charLaurent_comp_eq_aeval (φ : GL (Fin n) ℂ →* GL (Fin N) ℂ)
    (ψ : GL (Fin N) ℂ →* GL (Fin N') ℂ) (hφ : IsPolynomialRep ((stdRep N).comp φ))
    (hψ : IsPolynomialRep ((stdRep N').comp ψ)) (a : Fin N → (Fin n →₀ ℕ))
    (ha : charLaurent ((stdRep N).comp φ) =
      toLaurentMv n (∑ i, MvPolynomial.monomial (a i) 1))
    (g : MvPolynomial (Fin N) ℂ) (hg : charLaurent ((stdRep N').comp ψ) = toLaurentMv N g) :
    charLaurent ((stdRep N').comp (ψ.comp φ)) =
      toLaurentMv n (MvPolynomial.aeval (fun i => MvPolynomial.monomial (a i) 1) g) := by
  set a' : Fin N → (Fin n →₀ ℤ) :=
    fun i => Finsupp.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero (a i)
  obtain ⟨Mφ, hMφ, hcφ⟩ :=
    exists_isWeightMultiset_charLaurent_eq (isRationalRep_of_isPolynomialRep hφ)
  obtain ⟨Mψ, hMψ, hcψ⟩ :=
    exists_isWeightMultiset_charLaurent_eq (isRationalRep_of_isPolynomialRep hψ)
  have hMφ' : Mφ = Finset.univ.val.map a' := by
    refine multiset_eq_of_sum_single_eq ?_
    rw [← hcφ, ha, map_sum, Multiset.map_map]
    simp [toLaurentMv_monomial_eq_single_mapRange, a', Finset.sum_eq_multiset_sum]
  obtain ⟨M, hM, hc⟩ := exists_isWeightMultiset_charLaurent_eq
    (isRationalRep_of_isPolynomialRep (isPolynomialRep_comp φ ψ hφ hψ))
  rw [isWeightMultiset_unique hM (isWeightMultiset_comp φ ψ a' Mψ (hMφ' ▸ hMφ) hMψ)] at hc
  rw [hc, ← mapDomainAlgHom_weightSubst_toLaurentMv, ← hg, hcψ, map_multiset_sum,
    Multiset.map_map, Multiset.map_map]
  simp [AddMonoidAlgebra.mapDomain_single, weightSubst, a']

end

end EnumerativeCombinatorics
