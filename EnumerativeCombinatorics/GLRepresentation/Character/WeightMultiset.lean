/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Character.TorusWeightDecomposition
public import EnumerativeCombinatorics.GLRepresentation.UpperTriangularConj
public import EnumerativeCombinatorics.GLRepresentation.Character.TorusWeightSpace

/-!
# The weight multiset of a rational representation from its torus weights

For a rational representation `φ` of `GL(n, ℂ)` on a finite-dimensional space `V`, the torus
weights `a ∈ ℤ^n`, each counted `dim V_a` times, form a weight multiset of `φ` (Stanley,
*Enumerative Combinatorics* Vol. 2, Appendix 2 to Chapter 7, p. 442).

The proof: triangularize `A = P T P⁻¹` with the eigenvalues `θ` on the diagonal of `T` in order,
and deform `T` along `s ↦ M(s)`, `M(s)_{ij} = T_{ij} s^{j - i}`. For `s ≠ 0` the matrix `M(s)` is
conjugate to `T`, `M(0) = diag θ`, and `det M(s) = ∏ θ_i` for every `s`. Since the matrix
coefficients of `φ` have a power of `det` as common denominator, the characteristic polynomial of
`φ(M(s))` depends polynomially on `s`; being constant for `s ≠ 0`, it equals that of
`φ(diag θ)`, which acts on each `V_a` by `θ^a`.
-/

@[expose] public section


namespace EnumerativeCombinatorics

open MvPolynomial Module

noncomputable section

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

variable [FiniteDimensional ℂ V]

section

/-- Conjugate elements of `GL(n, ℂ)` have the same characteristic polynomial under `ρ`: if
`g Q = Q h` then `charpoly (ρ g) = charpoly (ρ h)`. -/
theorem charpoly_eq_of_mul_eq_mul (ρ : Representation ℂ (GL (Fin n) ℂ) V)
    {g h Q : GL (Fin n) ℂ} (hgh : g * Q = Q * h) :
    LinearMap.charpoly (ρ g) = LinearMap.charpoly (ρ h) := by
  have hinv : ∀ x y : GL (Fin n) ℂ, x * y = 1 → ρ x ∘ₗ ρ y = LinearMap.id := fun x y hxy => by
    rw [← Module.End.mul_eq_comp, ← map_mul, hxy, map_one, Module.End.one_eq_id]
  let e : V ≃ₗ[ℂ] V := LinearEquiv.ofLinearMap (ρ Q) (ρ Q⁻¹) (hinv _ _ (mul_inv_cancel Q))
    (hinv _ _ (inv_mul_cancel Q))
  have hg : g = Q * h * Q⁻¹ := by rw [← hgh, mul_inv_cancel_right]
  have : e.conj (ρ h) = ρ g := by
    rw [LinearEquiv.conj_apply, hg, map_mul, map_mul]
    rfl
  rw [← this, LinearEquiv.charpoly_conj]

/-- A polynomial family in `GL(n, ℂ)` of constant determinant: if `ρ(M(s))` has a fixed
characteristic polynomial for every `s ≠ 0`, then so does `ρ(M(0))`, for any `ρ` whose matrix
coefficients have a power of the determinant as common denominator. -/
theorem charpoly_eq_of_forall_ne_zero {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hF : ∃ N₀ : ℕ, ∀ (v : V) (f : Dual ℂ V), ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
      ∀ g : GL (Fin n) ℂ, (g : Matrix (Fin n) (Fin n) ℂ).det ^ N₀ * f (ρ g v) =
        eval (glEntries g) p)
    {M : ℂ → GL (Fin n) ℂ} (σ : Fin n × Fin n → Polynomial ℂ)
    (hM : ∀ s i j, (M s : Matrix (Fin n) (Fin n) ℂ) i j = (σ (i, j)).eval s) {c : ℂ}
    (hdet : ∀ s, (M s : Matrix (Fin n) (Fin n) ℂ).det = c) {χ : Polynomial ℂ}
    (h : ∀ s, s ≠ 0 → LinearMap.charpoly (ρ (M s)) = χ) :
    LinearMap.charpoly (ρ (M 0)) = χ := by
  have hc : c ≠ 0 := by
    rw [← hdet 0]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (M 0).isUnit).ne_zero
  obtain ⟨N₀, hN⟩ := hF
  let b := Module.finBasis ℂ V
  choose p hp using fun i j : Fin (finrank ℂ V) => hN (b j) (b.coord i)
  have hev : ∀ s (q : MvPolynomial (Fin n × Fin n) ℂ),
      eval (glEntries (M s)) q = (eval₂Hom Polynomial.C σ q).eval s := by
    intro s q
    change eval (glEntries (M s)) q = (Polynomial.evalRingHom s).comp (eval₂Hom Polynomial.C σ) q
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) (fun ij => ?_)
    simp [glEntries, hM]
  let Q : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) (Polynomial ℂ) := Matrix.of fun i j =>
    Polynomial.C (c⁻¹ ^ N₀) * eval₂Hom Polynomial.C σ (p i j)
  have hQ : ∀ s, LinearMap.toMatrix b b (ρ (M s)) = Q.map (Polynomial.evalRingHom s) := by
    intro s
    ext i j
    have h := hp i j (M s)
    rw [hdet, hev] at h
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, ← Basis.coord_apply]
    simp only [Q, Matrix.of_apply, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
      Polynomial.eval_C, ← h, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc), one_mul]
  have hchar : ∀ s, LinearMap.charpoly (ρ (M s)) = Q.charpoly.map (Polynomial.evalRingHom s) := by
    intro s
    rw [← LinearMap.charpoly_toMatrix _ b, hQ, Matrix.charpoly_map]
  rw [hchar 0]
  ext k
  rw [Polynomial.coeff_map]
  have hk : Q.charpoly.coeff k = Polynomial.C (χ.coeff k) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      (Set.Infinite.mono (fun s hs => ?_) (Set.finite_singleton (0 : ℂ)).infinite_compl)
    simp only [Set.mem_ofPred_eq, Polynomial.eval_C]
    rw [← h s hs, hchar, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
  rw [hk, Polynomial.coe_evalRingHom, Polynomial.eval_C]

/-- Conjugating an upper triangular `T` by `diag(s^i)` scales its entries: `T diag(s^i) =
diag(s^i) M(s)` with `M(s)_{ij} = T_{ij} s^{j - i}`. -/
theorem mul_diagonal_pow_eq_diagonal_pow_mul {R : Type*} [CommSemiring R]
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) (s : R) :
    T * Matrix.diagonal (fun i : Fin n => s ^ (i : ℕ)) =
      Matrix.diagonal (fun i : Fin n => s ^ (i : ℕ)) *
        Matrix.of fun i j : Fin n => T i j * s ^ ((j : ℕ) - i) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  rcases lt_or_ge j i with hij | hij
  · rw [hT hij, zero_mul, zero_mul, mul_zero]
  · rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (by exact_mod_cast hij)]

/-- The deformation argument: if `P⁻¹ g P` is upper triangular with diagonal `θ`, then `ρ(g)` and
`ρ(diag θ)` have the same characteristic polynomial, for any `ρ` whose matrix coefficients have a
power of the determinant as common denominator. -/
theorem charpoly_eq_charpoly_diagGL {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hF : ∃ N₀ : ℕ, ∀ (v : V) (f : Dual ℂ V), ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
      ∀ g : GL (Fin n) ℂ, (g : Matrix (Fin n) (Fin n) ℂ).det ^ N₀ * f (ρ g v) =
        eval (glEntries g) p)
    {g P : GL (Fin n) ℂ} {θ : Fin n → ℂˣ}
    (hT : (((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * g *
      (P : Matrix (Fin n) (Fin n) ℂ)).IsUpperTriangular)
    (hd : ∀ i, (((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * g *
      (P : Matrix (Fin n) (Fin n) ℂ)) i i = θ i) :
    LinearMap.charpoly (ρ g) = LinearMap.charpoly (ρ (diagGL θ)) := by
  set T : Matrix (Fin n) (Fin n) ℂ :=
    ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * g * (P : Matrix (Fin n) (Fin n) ℂ)
    with hTdef
  -- The deformation `M(s)_{ij} = T_{ij} s^{j - i}`.
  let Ms : ℂ → Matrix (Fin n) (Fin n) ℂ := fun s => Matrix.of fun i j => T i j * s ^ ((j : ℕ) - i)
  have hMsU : ∀ s, (Ms s).IsUpperTriangular := fun s i j hij => by
    simp [Ms, hT hij]
  set c : ℂ := ∏ i, (θ i : ℂ) with hcdef
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (θ i).ne_zero
  have hdet : ∀ s, (Ms s).det = c := fun s => by
    rw [Matrix.det_of_isUpperTriangular (hMsU s)]
    simp [Ms, hd, hcdef]
  let Mg : ℂ → GL (Fin n) ℂ := fun s =>
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Ms s) (by rwa [hdet])
  have hMg : ∀ s, ((Mg s : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = Ms s := fun _ => rfl
  -- `M(0) = diag θ`.
  have h0 : Mg 0 = diagGL θ := by
    ext i j
    rw [hMg, coe_diagGL]
    simp only [Ms, Matrix.of_apply, Matrix.diagonal_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [if_neg hij.ne, zero_pow (Nat.sub_ne_zero_of_lt hij), mul_zero]
    · simp [hd]
    · rw [if_neg hij.ne', hT hij, zero_mul]
  -- For `s ≠ 0`, `M(s)` is conjugate to `g`.
  have hconj : ∀ s, s ≠ 0 → LinearMap.charpoly (ρ g) = LinearMap.charpoly (ρ (Mg s)) := by
    intro s hs
    let Dm : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => s ^ (i : ℕ)
    have hDm : Dm.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ hs
    let D : GL (Fin n) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero Dm hDm
    have hTD : T * Dm = Dm * Ms s := mul_diagonal_pow_eq_diagonal_pow_mul hT s
    apply charpoly_eq_of_mul_eq_mul ρ (Q := P * D)
    ext1
    simp only [Units.val_mul, hMg]
    have hPP : (P : Matrix (Fin n) (Fin n) ℂ) * ((P⁻¹ : GL (Fin n) ℂ) : Matrix _ _ ℂ) = 1 :=
      Units.mul_inv P
    change (g : Matrix (Fin n) (Fin n) ℂ) * (P * Dm) = P * Dm * Ms s
    rw [Matrix.mul_assoc, ← hTD, hTdef]
    simp only [← Matrix.mul_assoc, hPP, Matrix.one_mul]
  rw [← h0]
  exact (charpoly_eq_of_forall_ne_zero hF
    (fun ij => Polynomial.C (T ij.1 ij.2) * Polynomial.X ^ ((ij.2 : ℕ) - ij.1))
    (fun s i j => by simp [hMg, Ms]) hdet fun s hs => (hconj s hs).symm).symm

end

/-- The torus weights, each counted with the dimension of its weight space, form a weight
multiset: a rational representation `φ` has a weight multiset `M` with
`count_M(a) = dim V_a` for every `a ∈ ℤ^n`. -/
@[enumerative_combinatorics "lem_7A2_p442_weight_multiset_of_torus_weights"]
theorem exists_isWeightMultiset_count_eq_finrank {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) :
    ∃ M : Multiset (Fin n →₀ ℤ), IsWeightMultiset ρ M ∧
      ∀ a, M.count a = finrank ℂ (torusWeightSpace ρ a) := by
  have hint := isInternal_torusWeightSpace hρ
  -- A basis of `V` adapted to the weight decomposition.
  let B := hint.collectedBasis fun a => Module.finBasis ℂ (torusWeightSpace ρ a)
  have : Finite (Σ a : Fin n →₀ ℤ, Fin (finrank ℂ (torusWeightSpace ρ a))) :=
    Module.Finite.finite_basis B
  let := Fintype.ofFinite (Σ a : Fin n →₀ ℤ, Fin (finrank ℂ (torusWeightSpace ρ a)))
  refine ⟨(Finset.univ : Finset (Σ a : Fin n →₀ ℤ, Fin (finrank ℂ (torusWeightSpace ρ a)))).val.map
    Sigma.fst, fun g θ hθ => ?_, fun a => ?_⟩
  · obtain ⟨P, hT, hd⟩ := exists_isUpperTriangular_conj_diag_eq hθ
    rw [charpoly_eq_charpoly_diagGL (exists_det_pow_mul_eq_eval_of_isRationalRep hρ) hT hd]
    -- `ρ(diag θ)` is diagonal in the adapted basis.
    have hB : ∀ x, ρ (diagGL θ) (B x) = monoEval θ x.1 • B x := fun x =>
      (Module.End.mem_eigenspace_iff).mp
        ((Submodule.mem_iInf _).mp (hint.collectedBasis_mem _ x) θ)
    have hmat : LinearMap.toMatrix B B (ρ (diagGL θ)) =
        Matrix.diagonal fun x => monoEval θ x.1 := by
      ext x y
      rw [LinearMap.toMatrix_apply, hB, map_smul, Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, Matrix.diagonal_apply]
      split_ifs with h₁ h₂ h₂ <;> simp_all
    rw [← LinearMap.charpoly_toMatrix _ B, hmat, Matrix.charpoly_diagonal,
      Finset.prod_eq_multiset_prod, Multiset.map_map]
    have := Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun x : Σ a : Fin n →₀ ℤ, Fin (finrank ℂ (torusWeightSpace ρ a)) =>
        monoEval θ x.1)
    rwa [Multiset.map_map] at this
  · rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, ← Fintype.card_subtype,
      Fintype.card_congr ((Equiv.subtypeEquivRight fun x => eq_comm).trans
        (Equiv.sigmaSubtype a)), Fintype.card_fin]

end

end EnumerativeCombinatorics

/-!
## Uniqueness of the weight multiset

The weight multiset `M_φ` of a representation `φ` of `GL(n, ℂ)` is unique (implicit in (A2.153),
p. 442, of Stanley, *Enumerative Combinatorics* Vol. 2). Evaluating at the diagonal matrix whose
entries are the first `n` primes, the map `a ↦ θ^a = ∏ p_i ^ a_i` is injective on `ℤ^n` by
unique factorization, so the multiset of eigenvalues of `φ(diag θ)` determines `M_φ`.
-/


namespace EnumerativeCombinatorics

open Module

noncomputable section

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

section

/-- The `i`-th prime number, `i < n`. -/
def primeAt (i : Fin n) : ℕ := Nat.nth Nat.Prime i

/-- `primeAt i` is prime. -/
theorem primeAt_prime (i : Fin n) : (primeAt i).Prime := Nat.prime_nth_prime _

/-- Distinct indices give distinct primes: `primeAt` is injective. -/
theorem primeAt_injective : Function.Injective (primeAt (n := n)) :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp Fin.val_injective

/-- The `i`-th prime as a unit of `ℂ`. -/
def primeUnit (i : Fin n) : ℂˣ :=
  Units.mk0 (primeAt i : ℂ) (Nat.cast_ne_zero.2 (primeAt_prime i).ne_zero)

/-- The `p_j`-adic valuation of `∏_{i ∈ s} p_i ^ a_i` is `a_j` if `j ∈ s`, else `0`. -/
theorem padicValRat_prod_zpow (a : Fin n → ℤ) (j : Fin n) (s : Finset (Fin n)) :
    padicValRat (primeAt j) (∏ i ∈ s, ((primeAt i : ℚ)) ^ a i) = if j ∈ s then a j else 0 := by
  have : Fact (primeAt j).Prime := ⟨primeAt_prime j⟩
  have hne : ∀ i, ((primeAt i : ℚ)) ^ a i ≠ 0 := fun i =>
    zpow_ne_zero _ (Nat.cast_ne_zero.2 (primeAt_prime i).ne_zero)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, padicValRat.mul (hne i) (Finset.prod_ne_zero_iff.2 fun k _ => hne k),
      ih, padicValRat.zpow, padicValRat.of_nat]
    by_cases hij : j = i
    · subst hij
      simp [hi, padicValNat_self]
    · have : Fact (primeAt i).Prime := ⟨primeAt_prime i⟩
      rw [padicValNat_primes (primeAt_injective.ne hij)]
      simp [hij]

/-- `a ↦ θ^a` is injective on `ℤ^n` when `θ_i` is the `i`-th prime. -/
theorem monoEval_primeUnit_injective :
    Function.Injective (monoEval (primeUnit (n := n))) := by
  intro a b h
  have hq : ∀ c : Fin n →₀ ℤ,
      monoEval primeUnit c = ((∏ i, ((primeAt i : ℚ)) ^ c i : ℚ) : ℂ) := by
    intro c
    simp [monoEval, primeUnit, Units.val_zpow_eq_zpow_val]
  rw [hq, hq, Rat.cast_inj] at h
  ext j
  have := congrArg (padicValRat (primeAt j)) h
  simpa [padicValRat_prod_zpow] using this

end

variable [FiniteDimensional ℂ V]

/-- The weight multiset `M_φ` is unique (implicit in (A2.153), p. 442, which defines `char φ`
from it). -/
@[enumerative_combinatorics "lem_7A2_p442_weight_multiset_unique"]
theorem isWeightMultiset_unique {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    {M M' : Multiset (Fin n →₀ ℤ)} (hM : IsWeightMultiset ρ M) (hM' : IsWeightMultiset ρ M') :
    M = M' := by
  have hθ := areEigenvalues_diagGL (primeUnit (n := n))
  exact Multiset.map_injective monoEval_primeUnit_injective
    ((hM _ _ hθ).symm.trans (hM' _ _ hθ))

end

end EnumerativeCombinatorics

/-!
## Proposition A2.3 and the character of a rational representation

Proofs of Proposition A2.3 (p. 442) of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge,
1999), Appendix 2 to Chapter 7, and of the basic properties of the character (A2.153):

* every weight multiset of `φ` has `dim φ` elements, and a rational `φ` has one;
* for a homogeneous `φ` of degree `m`, every weight has total degree `m`;
* for a polynomial `φ`, every weight is a monomial with nonnegative exponents;
* `charLaurent φ = ∑_{x^a ∈ M_φ} x^a`, and its value at the eigenvalues of `A` is `tr φ(A)`.
-/


namespace EnumerativeCombinatorics

open MvPolynomial Module

noncomputable section

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

section

/-- The scalar matrix `αI` is the diagonal matrix `diag(α, …, α)`. -/
theorem scalarGL_eq_diagGL (α : ℂˣ) : (scalarGL α : GL (Fin n) ℂ) = diagGL fun _ => α := by
  ext : 1
  simp [scalarGL, coe_diagGL, Matrix.scalar_apply]

/-- A product of integer powers of one unit is the power with the summed exponent. -/
theorem prod_units_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) (α : ℂˣ) (a : ι → ℤ) :
    ∏ i ∈ s, α ^ a i = α ^ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]

/-- `θ^a` at the constant point `(α, …, α)` is `α^{a_1 + ⋯ + a_n}`. -/
theorem monoEval_fun_const (α : ℂˣ) (a : Fin n →₀ ℤ) :
    monoEval (fun _ => α) a = ((α ^ ∑ i, a i : ℂˣ) : ℂ) := by
  rw [monoEval, prod_units_zpow_eq_zpow_sum]

/-- Every weight multiset of `φ` has `dim φ` elements (take `A = 1`). -/
theorem card_eq_finrank_of_isWeightMultiset [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} {M : Multiset (Fin n →₀ ℤ)}
    (hM : IsWeightMultiset ρ M) : Multiset.card M = finrank ℂ V := by
  have hX : (Polynomial.X - 1 : Polynomial ℂ).roots = {1} := by
    rw [← map_one Polynomial.C, Polynomial.roots_X_sub_C]
  have h1 : AreEigenvalues ((1 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) fun _ => 1 := by
    simp [AreEigenvalues, Matrix.charpoly_one, Polynomial.roots_pow, hX, Multiset.nsmul_singleton]
  have := congrArg Multiset.card (hM 1 _ h1)
  simp only [map_one, Multiset.card_map] at this
  rw [← this, LinearMap.charpoly_one, Polynomial.roots_pow, hX]
  simp

/-- A nonzero vector of the weight space `V_a`, for a weight `a` of the torus multiset. -/
theorem exists_ne_zero_mem_of_mem [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} {M : Multiset (Fin n →₀ ℤ)}
    (hM : ∀ a, M.count a = finrank ℂ (torusWeightSpace ρ a)) {a : Fin n →₀ ℤ} (ha : a ∈ M) :
    ∃ v ∈ torusWeightSpace ρ a, v ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro hbot
  have := hM a
  rw [hbot, finrank_bot] at this
  exact Multiset.count_ne_zero.2 ha this

/-- A vector of `V_a` is an eigenvector of `φ(diag θ)` with eigenvalue `θ^a`. -/
theorem apply_diagGL_of_mem {ρ : Representation ℂ (GL (Fin n) ℂ) V} {a : Fin n →₀ ℤ} {v : V}
    (hv : v ∈ torusWeightSpace ρ a) (θ : Fin n → ℂˣ) : ρ (diagGL θ) v = monoEval θ a • v :=
  Module.End.mem_eigenspace_iff.1 (Submodule.mem_iInf _ |>.1 hv θ)

/-- Evaluating a Laurent polynomial that comes from a polynomial `q` is evaluating `q`. -/
theorem laurentEval_toLaurentMv (θ : Fin n → ℂˣ) (q : MvPolynomial (Fin n) ℂ) :
    laurentEval θ (toLaurentMv n q) = eval (fun i => (θ i : ℂ)) q := by
  change ((laurentEval θ).comp (toLaurentMv n)) q = aeval (fun i => (θ i : ℂ)) q
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, aeval_X,
    show (X i : MvPolynomial (Fin n) ℂ) = AddMonoidAlgebra.single (Finsupp.single i 1) 1 from rfl]
  simp [toLaurentMv, laurentEval, AddMonoidAlgebra.lift_single, monoEvalHom, monoEval,
    Finsupp.single_apply]

/-- The value of a Laurent polynomial at `θ` is `∑_a c_a θ^a`. -/
theorem laurentEval_eq_sum (θ : Fin n → ℂˣ) (χ : LaurentMv n) :
    laurentEval θ χ = ∑ a ∈ χ.coeff.support, χ.coeff a * monoEval θ a := by
  simp [laurentEval, AddMonoidAlgebra.lift_apply, Finsupp.sum, monoEvalHom]

/-- `x^a` evaluates to `θ^a`. -/
theorem laurentEval_single (θ : Fin n → ℂˣ) (a : Fin n →₀ ℤ) (c : ℂ) :
    laurentEval θ (AddMonoidAlgebra.single a c) = c * monoEval θ a := by
  simp [laurentEval, AddMonoidAlgebra.lift_single, monoEvalHom]

/-- The substitution `x_{ij} ↦ δ_{ij} x_i` of the diagonal into polynomials in the entries. -/
def diagSubst (n : ℕ) (ij : Fin n × Fin n) : MvPolynomial (Fin n) ℂ :=
  if ij.1 = ij.2 then X ij.1 else 0

/-- A polynomial in the entries, evaluated at `diag(θ)`, is the substituted polynomial at `θ`. -/
theorem eval_glEntries_diagGL_eq_bind₁_diagSubst (θ : Fin n → ℂˣ)
    (p : MvPolynomial (Fin n × Fin n) ℂ) :
    eval (glEntries (diagGL θ)) p = eval (fun i => (θ i : ℂ)) (bind₁ (diagSubst n) p) := by
  change aeval _ p = aeval (fun i => (θ i : ℂ)) (bind₁ (diagSubst n) p)
  rw [aeval_bind₁]
  refine congrArg (fun x => aeval x p) (funext fun ij => ?_)
  simp only [glEntries, coe_diagGL, Matrix.diagonal_apply, diagSubst]
  split_ifs <;> simp

end


/-- Proposition A2.3, first part (p. 442): a homogeneous rational representation `φ` of dimension
`N` and degree `m` has a multiset `M_φ` of `N` Laurent monomials `x^a` of degree `m`
(`∑ a_i = m`) such that, whenever `A ∈ GL(n, ℂ)` has eigenvalues `θ_1, …, θ_n`, the eigenvalues of
`φ(A)` are the `θ^a`, `x^a ∈ M_φ`. -/
@[enumerative_combinatorics "prop_7A2_3a"]
theorem exists_isWeightMultiset_of_isHomogeneousRep [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) {m : ℤ} (hm : IsHomogeneousRep ρ m) :
    ∃ M : Multiset (Fin n →₀ ℤ), Multiset.card M = finrank ℂ V ∧
      (∀ a ∈ M, ∑ i, a i = m) ∧ IsWeightMultiset ρ M := by
  obtain ⟨M, hMw, hMc⟩ := exists_isWeightMultiset_count_eq_finrank hρ
  refine ⟨M, card_eq_finrank_of_isWeightMultiset hMw, fun a ha => ?_, hMw⟩
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero_mem_of_mem hMc ha
  set two : ℂˣ := Units.mk0 2 two_ne_zero
  have h2 := apply_diagGL_of_mem hv fun _ => two
  have hs := hm two 1
  rw [mul_one, map_one, scalarGL_eq_diagGL] at hs
  rw [hs, monoEval_fun_const] at h2
  have h3 : (two ^ m : ℂˣ) = two ^ ∑ i, a i := by
    apply Units.ext
    simpa using smul_left_injective ℂ hv0 h2
  have h4 := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) h3
  simp only [two, Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_mk0, Complex.norm_ofNat] at h4
  exact (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h4).symm

/-- Proposition A2.3, "Moreover" (p. 442): if `φ` is polynomial, the Laurent monomials `x^a` of
its weight multiset are actual monomials, `a_i ≥ 0`. The book assumes `φ` homogeneous as well;
that hypothesis is dropped here (a polynomial representation is the direct sum of its homogeneous
parts, each polynomial). -/
@[enumerative_combinatorics "prop_7A2_3b"]
theorem nonneg_of_mem_of_isWeightMultiset [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsPolynomialRep ρ) {M : Multiset (Fin n →₀ ℤ)} (hM : IsWeightMultiset ρ M) :
    ∀ a ∈ M, ∀ i, 0 ≤ a i := by
  intro a ha i
  obtain ⟨M', hM'w, hM'c⟩ :=
    exists_isWeightMultiset_count_eq_finrank (isRationalRep_of_isPolynomialRep hρ)
  rw [isWeightMultiset_unique hM hM'w] at ha
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero_mem_of_mem hM'c ha
  obtain ⟨f, hf⟩ : ∃ f : Dual ℂ V, f v ≠ 0 := by
    by_contra! h
    exact hv0 ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h)
  obtain ⟨p, hp⟩ := hρ v f
  set q := toLaurentMv n (bind₁ (diagSubst n) p)
  -- `θ ↦ f(v) θ^a` and `θ ↦ q(θ)` agree on the torus.
  have hagree (θ : Fin n → ℂˣ) :
      laurentEval θ (AddMonoidAlgebra.single a (f v) - q) = 0 := by
    rw [map_sub, laurentEval_single, laurentEval_toLaurentMv,
      ← eval_glEntries_diagGL_eq_bind₁_diagSubst, ← hp, apply_diagGL_of_mem hv, map_smul,
      smul_eq_mul, mul_comm, sub_self]
  have hcoeff : q.coeff a ≠ 0 := by
    intro hq
    set χ := AddMonoidAlgebra.single a (f v) - q
    have hχa : χ.coeff a = f v := by
      simp [χ, AddMonoidAlgebra.coeff_sub, hq]
    have hmem : a ∈ χ.coeff.support := by
      rw [Finsupp.mem_support_iff, hχa]
      exact hf
    have := eq_zero_of_sum_mul_monoEval_eq_zero
      (fun θ => (laurentEval_eq_sum θ χ).symm.trans (hagree θ)) a hmem
    exact hf (hχa ▸ this)
  have hsupp : a ∈ q.coeff.support := Finsupp.mem_support_iff.2 hcoeff
  simp only [q, toLaurentMv, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.coeff_mapDomain] at hsupp
  classical
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hsupp)
  simp

/-- Every rational representation `φ`, homogeneous or not, has a weight multiset of cardinality
`dim φ` (p. 442: (A2.153) defines `char φ` through `M_φ` for every rational `φ`, while
Proposition A2.3 provides `M_φ` only for homogeneous `φ`; this fills the gap). -/
@[enumerative_combinatorics "lem_7A2_p442_exists_weight_multiset"]
theorem exists_isWeightMultiset [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsRationalRep ρ) :
    ∃ M : Multiset (Fin n →₀ ℤ), Multiset.card M = finrank ℂ V ∧ IsWeightMultiset ρ M := by
  obtain ⟨M, hMw, -⟩ := exists_isWeightMultiset_count_eq_finrank hρ
  exact ⟨M, card_eq_finrank_of_isWeightMultiset hMw, hMw⟩

/-- The character `charLaurent φ` is the book's `char φ = ∑_{x^a ∈ M_φ} x^a` ((A2.153), p. 442)
for a rational `φ`: it is the sum of the monomials of a weight multiset of `φ`. Rationality is
needed: the continuous representation `A ↦ [[1, log |det A|], [0, 1]]` of p. 441 has weight
multiset `{0, 0}`, while its only torus weight space is the line spanned by the first basis
vector, so `charLaurent` is `1`. -/
@[enumerative_combinatorics "lem_7A2_p442_charLaurent_spec"]
theorem exists_isWeightMultiset_charLaurent_eq [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) :
    ∃ M : Multiset (Fin n →₀ ℤ), IsWeightMultiset ρ M ∧
      charLaurent ρ = (M.map fun a => AddMonoidAlgebra.single a (1 : ℂ)).sum := by
  obtain ⟨M, hMw, hMc⟩ := exists_isWeightMultiset_count_eq_finrank hρ
  refine ⟨M, hMw, ?_⟩
  have hsum (N : Multiset (Fin n →₀ ℤ)) (a : Fin n →₀ ℤ) :
      (N.map fun a => AddMonoidAlgebra.single a (1 : ℂ)).sum.coeff a = (N.count a : ℂ) := by
    induction N using Multiset.induction_on with
    | empty => simp
    | cons b N ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih, Multiset.count_cons, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      by_cases h : b = a
      · subst h
        simp [add_comm]
      · simp [h, Ne.symm h]
  ext a
  rw [coeff_charLaurent, hsum, hMc]

/-- The value of the character at the eigenvalues is the trace (p. 442, "Thus"): if `φ` is
rational and `A ∈ GL(n, ℂ)` has eigenvalues `θ_1, …, θ_n`, then `(char φ)(θ) = tr φ(A)`. -/
@[enumerative_combinatorics "lem_7A2_p442_char_eval_trace"]
theorem laurentEval_charLaurent_eq_trace [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) {g : GL (Fin n) ℂ} {θ : Fin n → ℂˣ}
    (hθ : AreEigenvalues (g : Matrix (Fin n) (Fin n) ℂ) θ) :
    laurentEval θ (charLaurent ρ) = LinearMap.trace ℂ V (ρ g) := by
  obtain ⟨M, hMw, hMc⟩ := exists_isWeightMultiset_charLaurent_eq hρ
  let b := Module.finBasis ℂ V
  rw [hMc, map_multiset_sum, Multiset.map_map, LinearMap.trace_eq_matrix_trace ℂ b,
    Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),
    LinearMap.charpoly_toMatrix, hMw g θ hθ]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp [laurentEval_single]

end

end EnumerativeCombinatorics
