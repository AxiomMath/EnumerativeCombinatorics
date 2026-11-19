/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.Basic
public import EnumerativeCombinatorics.RationalSeries.ExpPolySum
public import EnumerativeCombinatorics.RationalSeries.QuasipolynomialDenominator

/-!
# Hadamard products and derivatives of algebraic power series

Proposition 6.1.11 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 167: over
a field of characteristic `0`, the Hadamard product `u ∗ v = ∑ f(n) g(n) xⁿ` (Chapter 4's
`EnumerativeCombinatorics.hadamardProd`) of an algebraic series `u = ∑ f(n) xⁿ` and a rational
series `v = ∑ g(n) xⁿ` is algebraic. With the facts its proof uses:

* algebraicity of `u ∈ K[[x]]` is the same over `K` and over any extension field `L` of `K`;
* changing finitely many coefficients of an algebraic series keeps it algebraic;
* `u(γx) = ∑ γⁿ f(n) xⁿ` is algebraic when `u` is;
* in characteristic `0`, `u' ∈ K(x, u)` inside `K((x))` ((6.11), (6.12)), so `u'`, `xu'` and,
  for a polynomial `P`, `∑ P(n) f(n) xⁿ` are algebraic.
-/

@[expose] public section

/-!
## Tools for Hadamard products of algebraic and rational power series

The lemmas behind Proposition 6.1.11 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge,
1999), p. 167 (`EnumerativeCombinatorics.IsAlgebraicSeries.hadamardProd`): the descent of
algebraicity from an extension field, and the coefficients of a rational series over an
algebraically closed field.

## Main results

* `isAlgebraicSeries_of_map`: if the image of `u ∈ K[[x]]` in `L[[x]]` is algebraic over `L`,
  then `u` is algebraic over `K`.
* `isAlgebraicSeries_coe`, `isAlgebraicSeries_sum`: polynomials and finite sums of algebraic
  series are algebraic.
* `exists_eq_prod_one_sub_C_mul_X_pow`: over an algebraically closed field, `Q` with `Q(0) = 1`
  is `∏ᵢ (1 - γᵢ x)^{mᵢ}`.
* `exists_eventually_coeff_eq_sum`: the coefficients of a rational series over an algebraically
  closed field of characteristic `0` are eventually `∑ᵢ Rᵢ(n) γᵢⁿ`.

## Implementation notes

For the descent from `L` to `K` we apply a `K`-linear functional `φ : L → K` to the coefficients
of a polynomial `P ∈ L[x][y]` with `P(x, u) = 0`, chosen nonzero on one of its coefficients; since
`u` has coefficients in `K`, the coefficientwise image of `P(x, u)` is `P^φ(x, u)`. For
Proposition 6.1.11 the denominator of `v` is factored over an algebraic closure of `K` and
Theorem 4.1.1 gives the coefficients of `v` as an exponential polynomial from some index on.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

variable {K : Type*} [Field K]

/-! ### Changing the base field -/

section Descent

variable {L : Type*} [Field L] [Algebra K L]

/-- A `K`-linear functional `φ : L → K` applied to the coefficients of a polynomial. -/
noncomputable def polyMapLinear (φ : L →ₗ[K] K) (p : L[X]) : K[X] :=
  p.sum fun n a => monomial n (φ a)

/-- The `k`-th coefficient of `polyMapLinear φ p` is `φ` of the `k`-th coefficient of `p`. -/
@[simp]
theorem coeff_polyMapLinear (φ : L →ₗ[K] K) (p : L[X]) (k : ℕ) :
    (polyMapLinear φ p).coeff k = φ (p.coeff k) := by
  simp only [polyMapLinear, Polynomial.sum_def, finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

/-- A `K`-linear functional `φ : L → K` applied to the coefficients of a power series. -/
noncomputable def seriesMapLinear (φ : L →ₗ[K] K) : L⟦X⟧ →+ K⟦X⟧ where
  toFun w := PowerSeries.mk fun n => φ (coeff n w)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- The `n`-th coefficient of `seriesMapLinear φ w` is `φ` of the `n`-th coefficient of `w`. -/
@[simp]
theorem coeff_seriesMapLinear (φ : L →ₗ[K] K) (w : L⟦X⟧) (n : ℕ) :
    coeff n (seriesMapLinear φ w) = φ (coeff n w) := by
  simp [seriesMapLinear]

/-- `seriesMapLinear φ` is `K⟦X⟧`-linear: for `w ∈ L[[x]]` and `a ∈ K[[x]]`, applying `φ` to the
coefficients of `w a` gives `seriesMapLinear φ w * a`. -/
theorem seriesMapLinear_mul_map (φ : L →ₗ[K] K) (w : L⟦X⟧) (a : K⟦X⟧) :
    seriesMapLinear φ (w * PowerSeries.map (algebraMap K L) a) = seriesMapLinear φ w * a := by
  ext n
  simp only [coeff_seriesMapLinear, PowerSeries.coeff_mul, map_sum, PowerSeries.coeff_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm, ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]

/-- On polynomials, `seriesMapLinear φ` agrees with `polyMapLinear φ`. -/
theorem seriesMapLinear_coe (φ : L →ₗ[K] K) (q : L[X]) :
    seriesMapLinear φ (q : L⟦X⟧) = (polyMapLinear φ q : K⟦X⟧) := by
  ext n
  simp [coeff_seriesMapLinear, coeff_polyMapLinear]

/-- Descent of algebraicity: if the image of `u ∈ K[[x]]` in `L[[x]]` is algebraic over `L`, then
`u` is algebraic over `K`. -/
theorem isAlgebraicSeries_of_map {u : K⟦X⟧}
    (h : IsAlgebraicSeries (PowerSeries.map (algebraMap K L) u)) : IsAlgebraicSeries u := by
  obtain ⟨P, hP0, hP⟩ := h
  obtain ⟨j, hj⟩ : ∃ j, P.coeff j ≠ 0 := by
    by_contra! h
    exact hP0 (Polynomial.ext fun j => by simp [h j])
  obtain ⟨i, hi⟩ : ∃ i, (P.coeff j).coeff i ≠ 0 := by
    by_contra! h
    exact hj (Polynomial.ext fun i => by simp [h i])
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K L, φ ((P.coeff j).coeff i) ≠ 0 := by
    by_contra! h
    exact hi ((Module.forall_dual_apply_eq_zero_iff K _).1 h)
  let P' : K[X][X] := P.sum fun j q => monomial j (polyMapLinear φ q)
  have hcoeff : ∀ k, P'.coeff k = polyMapLinear φ (P.coeff k) := fun k => by
    simp only [P', Polynomial.sum_def, finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h]
      ext m
      simp [coeff_polyMapLinear]
  refine ⟨P', fun h => hφ ?_, ?_⟩
  · simpa [hcoeff, coeff_polyMapLinear] using congrArg (fun p => (p.coeff j).coeff i) h
  have key := congrArg (seriesMapLinear φ) hP
  have hdeg : P'.natDegree < P.natDegree + 1 := Nat.lt_succ_of_le <|
    natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
      rw [hcoeff, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hk)]
      ext m
      simp [coeff_polyMapLinear]
  rw [map_zero, aeval_eq_sum_range, map_sum] at key
  rw [aeval_eq_sum_range' hdeg, ← key]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Algebra.smul_def, ← map_pow]
  rw [seriesMapLinear_mul_map, hcoeff]
  exact congrArg (· * u ^ k) (seriesMapLinear_coe φ _).symm

end Descent

/-! ### Polynomials and finite sums -/

/-- A polynomial is an algebraic series. -/
theorem isAlgebraicSeries_coe (q : K[X]) : IsAlgebraicSeries (q : K⟦X⟧) :=
  isAlgebraic_algebraMap (A := K⟦X⟧) q

/-- A finite sum of algebraic series is algebraic. -/
theorem isAlgebraicSeries_sum {ι : Type*} (s : Finset ι) {u : ι → K⟦X⟧}
    (hu : ∀ i ∈ s, IsAlgebraicSeries (u i)) : IsAlgebraicSeries (∑ i ∈ s, u i) :=
  (mem_algebraicSeries_iff _).1 <| sum_mem fun i hi => (mem_algebraicSeries_iff _).2 (hu i hi)

/-! ### Rational series over an algebraically closed field -/

/-- Over an algebraically closed field, a polynomial `Q` with `Q(0) = 1` factors as
`∏ᵢ (1 - γᵢ x)^{mᵢ}` with `γ₁, …, γ_k` distinct and nonzero and `mᵢ ≥ 1`. -/
theorem exists_eq_prod_one_sub_C_mul_X_pow {L : Type*} [Field L] [IsAlgClosed L] (Q : L[X])
    (hQ0 : Q.coeff 0 = 1) :
    ∃ (k : ℕ) (γ : Fin k → L) (m : Fin k → ℕ), Function.Injective γ ∧ (∀ i, γ i ≠ 0) ∧
      (∀ i, 1 ≤ m i) ∧ Q = ∏ i, (1 - Polynomial.C (γ i) * Polynomial.X) ^ m i := by
  classical
  have hQ : Q ≠ 0 := fun h => by simp [h] at hQ0
  have h := C_inv_coeff_zero_mul_eq_prod (Q := Q) (by rw [hQ0]; exact one_ne_zero)
  rw [hQ0, inv_one, Polynomial.C_1, one_mul] at h
  set A := Q.roots.toFinset
  have hroot : ∀ a ∈ A, Q.IsRoot a := fun a ha => (mem_roots hQ).1 (Multiset.mem_toFinset.1 ha)
  have h0 : ∀ a ∈ A, a ≠ 0 := by
    rintro a ha rfl
    have := hroot 0 ha
    rw [IsRoot, ← coeff_zero_eq_eval_zero, hQ0] at this
    exact one_ne_zero this
  let e := A.equivFin
  refine ⟨A.card, fun i => ((e.symm i : L))⁻¹, fun i => Q.rootMultiplicity (e.symm i : L),
    fun i j hij => e.symm.injective (Subtype.ext (inv_injective hij)),
    fun i => inv_ne_zero (h0 _ (e.symm i).2),
    fun i => (rootMultiplicity_pos hQ).2 (hroot _ (e.symm i).2), ?_⟩
  conv_lhs => rw [h, ← Finset.prod_coe_sort A, ← e.symm.prod_comp]

/-- Over an algebraically closed field of characteristic `0`, the coefficients of a rational power
series `v` are, from some index on, an exponential polynomial `∑ᵢ Rᵢ(n) γᵢⁿ` (Theorem 4.1.1). -/
theorem exists_eventually_coeff_eq_sum {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    {v : L⟦X⟧} (hv : IsRationalSeries v) :
    ∃ (N k : ℕ) (γ : Fin k → L) (R : Fin k → L[X]),
      ∀ n ≥ N, coeff n v = ∑ i, (R i).eval (n : L) * γ i ^ n := by
  obtain ⟨P₀, Q₀, hQ₀, hPQ₀⟩ := hv
  set Q := Polynomial.C (Q₀.coeff 0)⁻¹ * Q₀ with hQdef
  set P := Polynomial.C (Q₀.coeff 0)⁻¹ * P₀
  have hQ0 : Q.coeff 0 = 1 := by
    rw [hQdef, Polynomial.coeff_C_mul, inv_mul_cancel₀ hQ₀]
  have hPQ : v * (Q : L⟦X⟧) = P := by
    simp only [Q, P, Polynomial.coe_mul, ← hPQ₀]
    ring
  have hQne : Q ≠ 0 := fun h => by simp [h] at hQ0
  set q := P / Q
  set r := P % Q
  have hs : (v - (q : L⟦X⟧)) * (Q : L⟦X⟧) = r := by
    rw [sub_mul, hPQ, ← EuclideanDomain.div_add_mod P Q, Polynomial.coe_add, Polynomial.coe_mul]
    ring
  have hr : r.degree < Q.natDegree := by
    rw [← degree_eq_natDegree hQne]
    exact degree_mod_lt P hQne
  have hev : ∀ n > q.natDegree, coeff n v = coeff n (v - (q : L⟦X⟧)) := fun n hn => by
    rw [map_sub, Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt hn, sub_zero]
  by_cases hd : Q.natDegree = 0
  · refine ⟨q.natDegree + 1, 0, Fin.elim0, Fin.elim0, fun n hn => ?_⟩
    have hQ1 : Q = 1 := by
      rw [eq_C_of_natDegree_eq_zero hd, hQ0, Polynomial.C_1]
    rw [hd] at hr
    have hr0 : r = 0 := by simpa using hr
    rw [hQ1, Polynomial.coe_one, mul_one, hr0, Polynomial.coe_zero] at hs
    rw [hev n (by omega), hs]
    simp
  obtain ⟨k, γ, m, hγ, hγ0, hm, hQf⟩ := exists_eq_prod_one_sub_C_mul_X_pow Q hQ0
  have htfae := tfae_mk_mul_eq_satisfiesRecurrence_expPolySum Q hQ0 (by omega) γ m hγ hγ0 hm
    hQf (fun n => coeff n (v - (q : L⟦X⟧)))
  have h1 : ∃ P : L[X], P.degree < Q.natDegree ∧
      PowerSeries.mk (fun n => coeff n (v - (q : L⟦X⟧))) * (Q : L⟦X⟧) = P :=
    ⟨r, hr, by
      rwa [show (PowerSeries.mk fun n => coeff n (v - (q : L⟦X⟧))) = v - q from
        PowerSeries.ext fun n => by simp]⟩
  obtain ⟨R, -, hR⟩ := (htfae.out 0 2).1 h1
  refine ⟨q.natDegree + 1, k, γ, R, fun n hn => ?_⟩
  rw [hev n (by omega), hR n]
  simp [expPolySum]

end EnumerativeCombinatorics

/-!
## Derivatives of polynomial expressions in a power series

The tools for (6.11), (6.12) of Stanley, *Enumerative Combinatorics* Vol. 2, p. 167: the chain
rule for `P(x, u)`, `P ∈ K[x][y]`, and the fact that `Q(x, u)` lies in every intermediate field
of `K((x)) / K(x)` containing `u`. From them, `u' ∈ K(x, u)` for an algebraic series `u`
(`EnumerativeCombinatorics.IsAlgebraicSeries.derivative_mem_adjoin`) is proved.

## Main results

* `exists_derivative_aeval_eq` (in `EnumerativeCombinatorics.AlgebraicSeries.Basic`):
  `(Q(x, u))' = R(x, u) + Q_y(x, u) u'` for some `R ∈ K[x][y]`.
* `ofPowerSeries_aeval_mem` (in `EnumerativeCombinatorics.AlgebraicSeries.Basic`):
  `Q(x, u) ∈ S` when `u ∈ S`.
* `X_mem_algebraicSeries`: the series `x` is algebraic.
* `X_mul_derivative_mk`: `x (∑ g(n) xⁿ)' = ∑ n g(n) xⁿ`.

## Implementation notes

Rather than extending `d/dx` to a derivation of `K((x))`, we clear denominators: if
`P ∈ K[x][y]` is a nonzero polynomial of least `y`-degree with `P(x, u) = 0`, differentiating
gives `Q(x, u) + P_y(x, u) u' = 0` in `K[[x]]` for some `Q ∈ K[x][y]`, and `P_y(x, u) ≠ 0` by
minimality since `P_y ≠ 0` in characteristic `0`. Hence `u' = -Q(x, u) / P_y(x, u)` in `K((x))`.

## References

* R. P. Stanley, *Enumerative Combinatorics* Vol. 2, Cambridge University Press, 1999, p. 167.
-/

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

open scoped RatFunc

variable {K : Type*} [Field K]

/-- The series `x` is algebraic. -/
theorem X_mem_algebraicSeries : (PowerSeries.X : K⟦X⟧) ∈ algebraicSeries K := by
  have h : ((PowerSeries.X : K⟦X⟧) : LaurentSeries K) =
      algebraMap (RatFunc K) (LaurentSeries K) (algebraMap K[X] (RatFunc K) Polynomial.X) := by
    rw [← ofPowerSeries_algebraMap]
    simp [show (algebraMap K[X] K⟦X⟧) = Polynomial.coeToPowerSeries.ringHom from rfl]
  change ((PowerSeries.X : K⟦X⟧) : LaurentSeries K) ∈
    algebraicClosure (RatFunc K) (LaurentSeries K)
  rw [h]
  exact IntermediateField.algebraMap_mem _ _

/-- `x (∑ g(n) xⁿ)' = ∑ n g(n) xⁿ`. -/
theorem X_mul_derivative_mk (g : ℕ → K) :
    PowerSeries.X * d⁄dX K (PowerSeries.mk g) = PowerSeries.mk fun n => (n : K) * g n := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

open scoped RatFunc

variable {K : Type*} [Field K]

/-- Algebraicity does not depend on the base field (p. 167, "we could just as easily let `K` be
any field of characteristic 0 and work over an algebraic closure of `K`"): for a field extension
`L` of `K` and `u ∈ K[[x]]`, the image of `u` in `L[[x]]` is algebraic over `L` if and only if `u`
is algebraic over `K`. (The book needs it for `L` an algebraic closure of `K`; it holds for every
extension.) -/
@[enumerative_combinatorics "lem_6_1_p167_map_iff"]
theorem isAlgebraicSeries_map_iff (L : Type*) [Field L] [Algebra K L] (u : K⟦X⟧) :
    IsAlgebraicSeries (PowerSeries.map (algebraMap K L) u) ↔ IsAlgebraicSeries u :=
  ⟨isAlgebraicSeries_of_map, fun hu =>
    IsAlgebraic.ringHom_of_comp_eq (Polynomial.mapRingHom (algebraMap K L))
      (PowerSeries.map (algebraMap K L)) hu
      (Polynomial.map_injective _ (algebraMap K L).injective)
      (RingHom.ext fun _ => polynomial_map_coe)⟩

/-- Changing finitely many coefficients of an algebraic series gives an algebraic series (p. 167,
the "[why?]" in the proof of Proposition 6.1.11): if `u` is algebraic and `[xⁿ] u = [xⁿ] w` for
all `n ≥ N`, then `w` is algebraic. -/
@[enumerative_combinatorics "lem_6_1_p167_eventually_eq"]
theorem IsAlgebraicSeries.of_eventually_eq {u w : K⟦X⟧} (hu : IsAlgebraicSeries u)
    (h : ∃ N : ℕ, ∀ n ≥ N, coeff n u = coeff n w) : IsAlgebraicSeries w := by
  obtain ⟨N, hN⟩ := h
  have hw : w = u + (trunc N (w - u) : K⟦X⟧) := by
    ext n
    rw [map_add, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hn
    · simp
    · rw [hN n (not_lt.1 hn), add_zero]
  rw [hw]
  exact hu.add (isAlgebraicSeries_coe _)

/-- If `u = ∑ f(n) xⁿ` is algebraic and `γ ∈ K`, then `u(γx) = ∑ γⁿ f(n) xⁿ` is algebraic
(p. 167, proof of Proposition 6.1.11: `P(γx, u(γx)) = 0`). -/
@[enumerative_combinatorics "lem_6_1_p167_rescale"]
theorem IsAlgebraicSeries.rescale {u : K⟦X⟧} (hu : IsAlgebraicSeries u) (γ : K) :
    IsAlgebraicSeries (PowerSeries.rescale γ u) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [rescale_zero_apply, ← Polynomial.coe_C]
    exact isAlgebraicSeries_coe (Polynomial.C (constantCoeff u))
  refine IsAlgebraic.ringHom_of_comp_eq
    (Polynomial.compRingHom (Polynomial.C γ * Polynomial.X)) (PowerSeries.rescale γ) hu ?_ ?_
  · intro p q hpq
    have key : ∀ r : K[X], (r.comp (Polynomial.C γ * Polynomial.X)).comp
        (Polynomial.C γ⁻¹ * Polynomial.X) = r := fun r => by
      rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← Polynomial.C_mul,
        mul_inv_cancel₀ hγ, Polynomial.C_1, one_mul, comp_X]
    rw [← key p, ← key q]
    exact congrArg (fun r => r.comp (Polynomial.C γ⁻¹ * Polynomial.X)) hpq
  · refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · change (((Polynomial.C a).comp (Polynomial.C γ * Polynomial.X) : K[X]) : K⟦X⟧) =
        PowerSeries.rescale γ ((Polynomial.C a : K[X]) : K⟦X⟧)
      ext n
      rcases n with _ | n <;> simp [coeff_rescale, PowerSeries.coeff_C]
    · change (((Polynomial.X).comp (Polynomial.C γ * Polynomial.X) : K[X]) : K⟦X⟧) =
        PowerSeries.rescale γ ((Polynomial.X : K[X]) : K⟦X⟧)
      simp [rescale_X]

/-- (6.11)-(6.12), p. 167: over a field of characteristic `0`, the derivative `u'` of an algebraic
series `u` lies in the field `K(x, u)` generated by `u` over `K(x)` inside `K((x))`. -/
@[enumerative_combinatorics "lem_6_1_p167_derivative_mem_adjoin"]
theorem IsAlgebraicSeries.derivative_mem_adjoin [CharZero K] {u : K⟦X⟧}
    (hu : IsAlgebraicSeries u) :
    ((d⁄dX K u : K⟦X⟧) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K) {(u : LaurentSeries K)} := by
  classical
  have hex : ∃ n, ∃ P : K[X][X], P ≠ 0 ∧ P.natDegree = n ∧ aeval u P = 0 := by
    obtain ⟨P, hP, h⟩ := hu
    exact ⟨_, P, hP, rfl, h⟩
  obtain ⟨P, hP0, hPn, hP⟩ := Nat.find_spec hex
  have hmin : ∀ R : K[X][X], R ≠ 0 → aeval u R = 0 → Nat.find hex ≤ R.natDegree :=
    fun R hR h => Nat.find_min' hex ⟨R, hR, rfl, h⟩
  have hdeg : P.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, aeval_C] at hP
    have : P.coeff 0 = 0 := by
      have hinj : Function.Injective (algebraMap K[X] K⟦X⟧) := Polynomial.coe_injective K
      exact hinj (by rw [hP, map_zero])
    exact hP0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, this, map_zero])
  have hD0 : aeval u (Polynomial.derivative P) ≠ 0 := by
    intro h
    have hne : Polynomial.derivative P ≠ 0 := by
      rw [Ne, Polynomial.derivative_eq_zero]; exact hdeg
    have := hmin _ hne h
    have := Polynomial.natDegree_derivative_lt hdeg
    omega
  obtain ⟨Q, hQ⟩ := exists_derivative_aeval_eq u P
  rw [hP, map_zero] at hQ
  have huS : (u : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K) {(u : LaurentSeries K)} :=
    IntermediateField.mem_adjoin_simple_self _ _
  have hDne : ((aeval u (Polynomial.derivative P) : K⟦X⟧) : LaurentSeries K) ≠ 0 := by
    rw [Ne, ← map_zero (HahnSeries.ofPowerSeries ℤ K)]
    exact fun h => hD0 (HahnSeries.ofPowerSeries_injective h)
  have key : ((d⁄dX K u : K⟦X⟧) : LaurentSeries K) =
      -((aeval u Q : K⟦X⟧) : LaurentSeries K) /
        ((aeval u (Polynomial.derivative P) : K⟦X⟧) : LaurentSeries K) := by
    rw [eq_div_iff hDne, ← map_mul, mul_comm, ← map_neg, eq_neg_iff_add_eq_zero.mpr hQ.symm,
      neg_neg]
  rw [key]
  exact div_mem (neg_mem (ofPowerSeries_aeval_mem huS Q))
    (ofPowerSeries_aeval_mem huS _)

/-- Over a field of characteristic `0`, the derivative `u'` of an algebraic series `u` is
algebraic (p. 167, proof of Proposition 6.1.11: "`u'` is a rational function of `x` and `u`, so
`u'` is algebraic"). -/
@[enumerative_combinatorics "lem_6_1_p167_derivative"]
theorem IsAlgebraicSeries.derivative [CharZero K] {u : K⟦X⟧} (hu : IsAlgebraicSeries u) :
    IsAlgebraicSeries (d⁄dX K u) := by
  have hu' : (u : LaurentSeries K) ∈ algebraicClosure (RatFunc K) (LaurentSeries K) :=
    (mem_algebraicSeries_iff u).2 hu
  have hle : IntermediateField.adjoin (RatFunc K) {(u : LaurentSeries K)} ≤
      algebraicClosure (RatFunc K) (LaurentSeries K) :=
    IntermediateField.adjoin_simple_le_iff.2 hu'
  exact (mem_algebraicSeries_iff _).1 (hle hu.derivative_mem_adjoin)

/-- Over a field of characteristic `0`, if `u` is algebraic then so is `xu'`, which is
`∑ n f(n) xⁿ` for `u = ∑ f(n) xⁿ` (p. 167, proof of Proposition 6.1.11: "Hence `u₂ = xu'` is
algebraic"). -/
@[enumerative_combinatorics "lem_6_1_p167_X_mul_derivative"]
theorem IsAlgebraicSeries.X_mul_derivative [CharZero K] {u : K⟦X⟧} (hu : IsAlgebraicSeries u) :
    IsAlgebraicSeries (PowerSeries.X * d⁄dX K u) :=
  (mem_algebraicSeries_iff _).1
    (mul_mem X_mem_algebraicSeries
      ((mem_algebraicSeries_iff _).2 hu.derivative))

/-- Over a field of characteristic `0`, if `u = ∑ f(n) xⁿ` is algebraic then so is
`∑ nᵏ f(n) xⁿ`. -/
theorem IsAlgebraicSeries.mk_pow_mul_coeff [CharZero K] {u : K⟦X⟧} (hu : IsAlgebraicSeries u)
    (k : ℕ) : IsAlgebraicSeries (PowerSeries.mk fun n => (n : K) ^ k * coeff n u) := by
  induction k with
  | zero =>
    convert hu
    ext n
    simp
  | succ k ih =>
    have h := ih.X_mul_derivative
    rw [X_mul_derivative_mk] at h
    convert h using 2
    ext n
    ring

/-- Over a field of characteristic `0`, if `u = ∑ f(n) xⁿ` is algebraic and `P ∈ K[x]`, then
`∑ P(n) f(n) xⁿ` is algebraic (p. 167, the step of the proof of Proposition 6.1.11 reducing
`∑ Pᵢ(n) γᵢⁿ f(n) xⁿ` to `u₁` and `u₂`, iterated). -/
@[enumerative_combinatorics "lem_6_1_p167_eval_mul_coeff"]
theorem IsAlgebraicSeries.mk_eval_mul_coeff [CharZero K] {u : K⟦X⟧} (hu : IsAlgebraicSeries u)
    (P : K[X]) : IsAlgebraicSeries (PowerSeries.mk fun n => P.eval (n : K) * coeff n u) := by
  rw [← mem_algebraicSeries_iff]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    convert add_mem hp hq using 1
    ext n
    simp [add_mul]
  | monomial k a =>
    have h : (PowerSeries.mk fun n => (Polynomial.monomial k a).eval (n : K) * coeff n u) =
        algebraMap K K⟦X⟧ a * PowerSeries.mk fun n => (n : K) ^ k * coeff n u := by
      ext n
      simp [mul_assoc]
    rw [h]
    exact mul_mem (algebraMap_mem_algebraicSeries a)
      ((mem_algebraicSeries_iff _).2 (hu.mk_pow_mul_coeff k))

/-- Proposition 6.1.11 over an algebraically closed field of characteristic `0`. -/
theorem IsAlgebraicSeries.hadamardProd_of_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L]
    [CharZero L] {u v : L⟦X⟧} (hu : IsAlgebraicSeries u) (hv : IsRationalSeries v) :
    IsAlgebraicSeries (EnumerativeCombinatorics.hadamardProd u v) := by
  obtain ⟨N, k, γ, R, hN⟩ := exists_eventually_coeff_eq_sum hv
  refine IsAlgebraicSeries.of_eventually_eq (u := ∑ i, PowerSeries.mk fun n =>
    (R i).eval (n : L) * coeff n (PowerSeries.rescale (γ i) u))
    (isAlgebraicSeries_sum _ fun i _ =>
      (hu.rescale (γ i)).mk_eval_mul_coeff (R i))
    ⟨N, fun n hn => ?_⟩
  simp only [map_sum, coeff_mk, coeff_rescale, EnumerativeCombinatorics.hadamardProd, hN n hn,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Proposition 6.1.11** (p. 167). Let `K` be a field of characteristic `0`. If `u ∈ K[[x]]` is
algebraic and `v ∈ K[[x]]` is rational, then the Hadamard product `u ∗ v` is algebraic. -/
@[enumerative_combinatorics "prop_6_1_11"]
theorem IsAlgebraicSeries.hadamardProd [CharZero K] {u v : K⟦X⟧} (hu : IsAlgebraicSeries u)
    (hv : IsRationalSeries v) : IsAlgebraicSeries (EnumerativeCombinatorics.hadamardProd u v) := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  rw [← isAlgebraicSeries_map_iff L]
  have hmap : PowerSeries.map (algebraMap K L) (EnumerativeCombinatorics.hadamardProd u v) =
      EnumerativeCombinatorics.hadamardProd (PowerSeries.map (algebraMap K L) u)
        (PowerSeries.map (algebraMap K L) v) := by
    ext n
    simp [EnumerativeCombinatorics.hadamardProd]
  rw [hmap]
  refine ((isAlgebraicSeries_map_iff L u).2 hu).hadamardProd_of_isAlgClosed ?_
  obtain ⟨P, Q, hQ, hPQ⟩ := hv
  refine ⟨P.map (algebraMap K L), Q.map (algebraMap K L), ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (_root_.map_ne_zero _).2 hQ
  · rw [polynomial_map_coe, polynomial_map_coe, ← map_mul, hPQ]

end EnumerativeCombinatorics
