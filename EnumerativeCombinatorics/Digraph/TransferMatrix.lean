/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.Walk
public import EnumerativeCombinatorics.Poset.Differential.Spectrum

/-!
# The transfer-matrix method: basic principles and undirected graphs (Sections 4.7.1-4.7.2)

For a finite digraph `D` with edge weights `w` and adjacency matrix `A`: the entries of `Aⁿ` are
the weights `A_ij(n)` of the walks of length `n` (Theorem 4.7.1); the walk generating function
`F_ij(D, λ)` is the rational function `adj(I - λA)_ij / det(I - λA)` (Theorem 4.7.2), of degree
less than the multiplicity of `0` as an eigenvalue of `A`; the generating function of the closed
walks is `-λ Q'(λ) / Q(λ)` with `Q(λ) = det(I - λA)` (Corollary 4.7.3); and for a real symmetric
`A` the entries of `Aⁿ` are linear combinations of the `n`-th powers of the eigenvalues, with
coefficients read off an orthogonal diagonalization (Corollary 4.7.4).

Identities between rational functions are stated with the denominators cleared, in `R⟦X⟧`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial
open scoped Matrix

/-- The entries of a power of a square matrix (proof of Theorem 4.7.1, p. 573): `(M^L)_ij` is the
sum, over the sequences `i = x₀, x₁, …, x_L = j`, of `∏ₜ M_{x_{t-1} x_t}`. -/
@[enumerative_combinatorics "lem_4_7_p573_matrix_pow_apply"]
theorem matrix_pow_apply_eq_sum_prod {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (M : Matrix V V R) (L : ℕ) (i j : V) :
    (M ^ L) i j = ∑ x ∈ univ.filter (fun x : Fin (L + 1) → V => x 0 = i ∧ x (Fin.last L) = j),
      ∏ t : Fin L, M (x t.castSucc) (x t.succ) := by
  induction L generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Finset.sum_filter]
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
    simp [Equiv.funUnique, ite_and, eq_comm]
  | succ L ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_filter,
      ← (Fin.consEquiv (fun _ : Fin (L + 2) => V)).sum_comp]
    simp only [show ∀ p : V × (Fin (L + 1) → V), Fin.consEquiv (fun _ : Fin (L + 2) => V) p =
      Fin.cons p.1 p.2 from fun _ => rfl, Fintype.sum_prod_type, ih, Finset.sum_filter,
      Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_eq_single i (fun a ha => by simp [ha])]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ,
      Fin.castSucc_zero, ← Fin.succ_castSucc, true_and]
    rw [Fintype.sum_eq_single (y 0) (fun a ha => by simp [Ne.symm ha])]
    split_ifs <;> simp_all

/-- Theorem 4.7.1: the `(u, v)` entry of the `n`-th power of the weighted adjacency matrix is the
weight `A_uv(n)` of the walks of length `n` from `u` to `v` (with `A⁰ = I`). -/
@[enumerative_combinatorics "thm_4_7_1"]
theorem FinDigraph.adjMatrix_pow_apply {V E R : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [CommSemiring R] (D : FinDigraph V E) (w : E → R) (n : ℕ) (u v : V) :
    (D.adjMatrix w ^ n) u v = D.walkWeight w n u v := by
  classical
  induction n generalizing u with
  | zero => simp [walkWeight_zero, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, walkWeight_succ]
    simp only [ih, adjMatrix, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [ite_and]
    split_ifs with he
    · simp [eq_comm]
    · simp

/-- `∑_{n ≥ 0} λⁿ Aⁿ = (I - λA)⁻¹` in matrices over `R⟦λ⟧` (proof of Theorem 4.7.2, p. 574),
stated as `(∑_{n ≥ 0} λⁿ Aⁿ) (I - λA) = I`. -/
@[enumerative_combinatorics "lem_4_7_p574_inverse"]
theorem matrix_mk_pow_mul_one_sub_X_smul {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) :
    Matrix.of (fun i j => PowerSeries.mk fun n => (A ^ n) i j) *
      (1 - (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C) = 1 := by
  ext i j n
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
    map_sub, smul_eq_mul]
  cases n with
  | zero => simp [Matrix.one_apply, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, Matrix.mul_apply, map_sum]
    simp only [Matrix.of_apply, Matrix.map_apply, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
      pow_succ, Matrix.mul_apply, sub_self, Matrix.one_apply]
    split_ifs <;> simp [PowerSeries.coeff_one]

/-- The Neumann series in matrices over `R⟦λ⟧` (proof of Theorem 4.7.2, p. 574): if every entry
of `M` has constant term `0`, then `I - M` is invertible and the `n`-th coefficient of
`(I - M)⁻¹_ij` is that of `(∑_{L ≤ n} M^L)_ij`. -/
@[enumerative_combinatorics "lem_4_7_p574_neumann"]
theorem isUnit_one_sub_and_coeff_inv_one_sub {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M : Matrix V V (PowerSeries R))
    (hM : ∀ i j, PowerSeries.constantCoeff (M i j) = 0) :
    IsUnit (1 - M) ∧ ∀ (n : ℕ) (i j : V), PowerSeries.coeff n ((1 - M)⁻¹ i j) =
      ∑ L ∈ range (n + 1), PowerSeries.coeff n ((M ^ L) i j) := by
  have hdet : IsUnit (1 - M).det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    have : (PowerSeries.constantCoeff (R := R)).mapMatrix (1 - M) = 1 := by
      ext i j
      simp [Matrix.one_apply, hM]
    rw [this, Matrix.det_one]
    exact isUnit_one
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).2 hdet, fun n i j => ?_⟩
  choose M' hM' using fun i j => PowerSeries.X_dvd_iff.2 (hM i j)
  have hMX : M = (PowerSeries.X : PowerSeries R) • Matrix.of M' := by
    ext i j : 1
    simp [hM' i j]
  have hS : ∑ L ∈ range (n + 1), M ^ L = (1 - M)⁻¹ - (1 - M)⁻¹ * M ^ (n + 1) := by
    rw [← mul_one_sub, ← mul_neg_geom_sum, ← mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]
  have h0 : PowerSeries.coeff n (((1 - M)⁻¹ * M ^ (n + 1)) i j) = 0 := by
    rw [hMX, _root_.smul_pow, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rw [← map_sum, ← Matrix.sum_apply, hS, Matrix.sub_apply, map_sub, h0, sub_zero]

/-- Theorem 4.7.2, eq. (4.34), with the denominator cleared:
`F_ij(D, λ) · det(I - λA) = adj(I - λA)_ij`. Here `charpolyRev A = det(I - λA)`, and the adjugate
entry is the signed minor `(-1)^{i+j} det(I - λA : j, i)` of the book
(`Matrix.adjugate_fin_succ_eq_det_submatrix`, for vertices `Fin (p + 1)`). -/
@[enumerative_combinatorics "thm_4_7_2a"]
theorem FinDigraph.walkGF_mul_charpolyRev {V E R : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [CommRing R] (D : FinDigraph V E) (w : E → R) (i j : V) :
    D.walkGF w i j * ((D.adjMatrix w).charpolyRev : PowerSeries R) =
      (((1 - (X : R[X]) • (D.adjMatrix w).map C).adjugate i j : R[X]) : PowerSeries R) := by
  set A := D.adjMatrix w
  set N : Matrix V V (PowerSeries R) := 1 - (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C
  have hN : (Polynomial.coeToPowerSeries.ringHom (R := R)).mapMatrix
      (1 - (X : R[X]) • A.map C) = N := by
    ext k l : 1
    simp [N, Matrix.one_apply]
    split_ifs <;> simp [mul_comm]
  set F : Matrix V V (PowerSeries R) := Matrix.of fun i j => PowerSeries.mk fun n => (A ^ n) i j
  have hF : D.walkGF w i j = F i j := by
    simp [F, FinDigraph.walkGF, A, FinDigraph.adjMatrix_pow_apply]
  have hadj : N.adjugate = N.det • F := by
    calc N.adjugate = (F * N) * N.adjugate := by
          rw [matrix_mk_pow_mul_one_sub_X_smul, Matrix.one_mul]
      _ = N.det • F := by
          rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have h1 : ((A.charpolyRev : R[X]) : PowerSeries R) = N.det := by
    rw [Matrix.charpolyRev, ← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det, hN]
  have h2 : (((1 - (X : R[X]) • A.map C).adjugate i j : R[X]) : PowerSeries R) =
      N.adjugate i j := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← hN, ← RingHom.map_adjugate]
    rfl
  rw [hF, h1, h2, hadj, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- If every entry of row `k` of `M` has degree at most `d k`, then `det M` has degree at most
`∑ k, d k`. -/
theorem natDegree_det_le_sum_of_row_le {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R[X]) (d : V → ℕ) (h : ∀ k l, (M k l).natDegree ≤ d k) :
    M.det.natDegree ≤ ∑ k, d k := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans <| (natDegree_prod_le _ _).trans ?_
  calc ∑ k, (M (σ k) k).natDegree ≤ ∑ k, d (σ k) := sum_le_sum fun k _ => h _ _
    _ = ∑ k, d k := Equiv.sum_comp σ d

/-- `deg det(I - λA) = p - n₀`, where `n₀` is the multiplicity of `0` as a root of `χ_A`. -/
theorem _root_.Matrix.natDegree_charpolyRev_eq_card_sub_rootMultiplicity {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [Nontrivial R] (A : Matrix V V R) :
    A.charpolyRev.natDegree = Fintype.card V - A.charpoly.rootMultiplicity 0 := by
  have h := natDegree_eq_reverse_natDegree_add_natTrailingDegree A.charpoly
  rw [Matrix.charpoly_natDegree_eq_dim, Matrix.reverse_charpoly] at h
  rw [rootMultiplicity_eq_natTrailingDegree']
  omega

/-- The multiplicity of `0` as a root of `χ_A` is at most the size of `A`. -/
theorem _root_.Matrix.rootMultiplicity_zero_charpoly_le_card {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [Nontrivial R] (A : Matrix V V R) :
    A.charpoly.rootMultiplicity 0 ≤ Fintype.card V := by
  rw [rootMultiplicity_eq_natTrailingDegree', ← A.charpoly_natDegree_eq_dim]
  exact natTrailingDegree_le_natDegree (p := A.charpoly)

/-- Every entry of `adj(I - λA)` has degree at most `p - 1`. -/
theorem _root_.Matrix.natDegree_adjugate_one_sub_X_smul_add_one_le {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (A : Matrix V V R) (i j : V) :
    ((1 - (X : R[X]) • A.map C).adjugate i j).natDegree + 1 ≤ Fintype.card V := by
  rw [Matrix.adjugate_apply]
  have key := natDegree_det_le_sum_of_row_le
    ((1 - (X : R[X]) • A.map C).updateRow j (Pi.single i 1))
    (fun k => if k = j then 0 else 1) (by
      intro k l
      by_cases hk : k = j
      · subst hk
        simp only [Matrix.updateRow_self, if_true]
        rcases eq_or_ne l i with rfl | hl
        · simp
        · simp [hl]
      · simp only [Matrix.updateRow_ne hk, if_neg hk, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [Matrix.one_apply]; split_ifs <;> simp
        · exact natDegree_mul_le.trans (by simpa using (natDegree_X_le (R := R))))
  have hcard := Fintype.card_pos_iff.2 ⟨j⟩
  have hs : ∑ k, (if k = j then 0 else 1 : ℕ) + 1 = Fintype.card V := by
    simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem]
    omega
  omega

/-- Theorem 4.7.2, second sentence: `F_ij(D, λ)` is a rational function of degree less than the
multiplicity `n₀` of `0` as an eigenvalue of `A`. With `p` vertices: `deg det(I - λA) = p - n₀`,
`deg adj(I - λA)_ij ≤ p - 1`, and hence `deg adj(I - λA)_ij < deg det(I - λA) + n₀` (also when
the numerator is `0`). -/
@[enumerative_combinatorics "thm_4_7_2b"]
theorem FinDigraph.natDegree_adjugate_lt {V E R : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [CommRing R] [Nontrivial R] (D : FinDigraph V E) (w : E → R) (i j : V) :
    (D.adjMatrix w).charpolyRev.natDegree =
        Fintype.card V - (D.adjMatrix w).charpoly.rootMultiplicity 0 ∧
      ((1 - (X : R[X]) • (D.adjMatrix w).map C).adjugate i j).natDegree + 1 ≤ Fintype.card V ∧
      ((1 - (X : R[X]) • (D.adjMatrix w).map C).adjugate i j).natDegree <
        (D.adjMatrix w).charpolyRev.natDegree + (D.adjMatrix w).charpoly.rootMultiplicity 0 := by
  have h1 := Matrix.natDegree_charpolyRev_eq_card_sub_rootMultiplicity (D.adjMatrix w)
  have h2 := Matrix.natDegree_adjugate_one_sub_X_smul_add_one_le (D.adjMatrix w) i j
  have h3 := Matrix.rootMultiplicity_zero_charpoly_le_card (D.adjMatrix w)
  exact ⟨h1, h2, by omega⟩

/-- The weight `C_D(n)` of the closed walks of length `n` is `∑ᵢ A_ii(n) = tr Aⁿ`
(proof of Corollary 4.7.3, p. 575). -/
@[enumerative_combinatorics "lem_4_7_p575_closed_walk_trace"]
theorem FinDigraph.closedWalkWeight_eq_trace {V E R : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [CommSemiring R] (D : FinDigraph V E) (w : E → R) (n : ℕ) :
    D.closedWalkWeight w n = (D.adjMatrix w ^ n).trace := by
  simp [closedWalkWeight, Matrix.trace, FinDigraph.adjMatrix_pow_apply]

/-- Eq. (4.35): for `n ≥ 1`, `tr Aⁿ = ω₁ⁿ + ⋯ + ω_qⁿ`, where `ω₁, …, ω_q` are the nonzero
eigenvalues of `A` with multiplicity. This is Chapter 3's
`EnumerativeCombinatorics.trace_pow_eq_sum_roots_charpoly` with the zero eigenvalues removed. -/
@[enumerative_combinatorics "lem_4_7_p575_trace_pow"]
theorem trace_pow_eq_sum_nonzero_roots_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (A ^ n).trace = ((A.charpoly.roots.filter (· ≠ 0)).map (· ^ n)).sum := by
  rw [trace_pow_eq_sum_roots_charpoly]
  conv_lhs => rw [← Multiset.filter_add_not (· ≠ 0) A.charpoly.roots]
  rw [Multiset.map_add, Multiset.sum_add, add_eq_left]
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  rw [not_not.mp (Multiset.mem_filter.mp hy).2, zero_pow (by omega)]

/-- Jacobi's formula for a square matrix over `R[X]`: `(det N)' = tr(adj N · N')`, where `N'`
is the entrywise derivative. -/
theorem derivative_det_eq_trace_adjugate_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (N : Matrix n n R[X]) :
    derivative N.det = (N.adjugate * N.map derivative).trace := by
  have h1 : ∀ i, (N.updateCol i (fun k => derivative (N k i))).det =
      ∑ k, N.adjugate i k * derivative (N k i) := by
    intro i
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    simp [Matrix.mulVec, dotProduct]
  have h2 : derivative N.det = ∑ i, (N.updateCol i (fun k => derivative (N k i))).det := by
    simp only [Matrix.det_apply, Units.smul_def, map_sum, map_zsmul,
      Polynomial.derivative_prod_finset]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), mul_comm]
    simp only [Matrix.updateCol_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
  rw [h2, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1 i]
  simp [Matrix.mul_apply]

/-- The matrix form of Corollary 4.7.3 (p. 575), over any commutative ring:
`(∑_{n ≥ 1} tr(Aⁿ) λⁿ) · det(I - λA) = -λ (d/dλ) det(I - λA)`. -/
@[enumerative_combinatorics "lem_4_7_p575_trace_log_deriv"]
theorem mk_trace_pow_mul_charpolyRev {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) :
    PowerSeries.mk (fun n => if n = 0 then 0 else (A ^ n).trace) * (A.charpolyRev : PowerSeries R) =
      ((-(X * derivative A.charpolyRev) : R[X]) : PowerSeries R) := by
  set f : R[X] →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  set N : Matrix V V R[X] := 1 - (X : R[X]) • A.map C
  set Nps : Matrix V V (PowerSeries R) := 1 - (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C
  set G : Matrix V V (PowerSeries R) := Matrix.of (fun i j => PowerSeries.mk fun n => (A ^ n) i j)
  have hAC : f.mapMatrix (A.map C) = A.map PowerSeries.C := by
    ext i j; simp [f]
  have hN : f.mapMatrix N = Nps := by
    simp only [N, Nps, map_sub, map_one, ← hAC]
    ext i j
    simp [f]
    all_goals ring
  have hQ : (A.charpolyRev : PowerSeries R) = Nps.det := by
    rw [Matrix.charpolyRev, ← hN, ← RingHom.map_det]; rfl
  -- `adj(I - λA) = det(I - λA) · (I - λA)⁻¹`, with `(I - λA)⁻¹ = ∑ λⁿ Aⁿ`
  have hadj : Nps.adjugate = Nps.det • G := by
    have h : G * Nps * Nps.adjugate = Nps.adjugate := by
      rw [matrix_mk_pow_mul_one_sub_X_smul A, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at h
    exact h.symm
  have hS : PowerSeries.mk (fun n => if n = 0 then 0 else (A ^ n).trace) =
      PowerSeries.X * (A.map PowerSeries.C * G).trace := by
    ext m
    rcases m with _ | m
    · simp
    · rw [PowerSeries.coeff_succ_X_mul]
      simp [G, Matrix.trace, Matrix.mul_apply, pow_succ', PowerSeries.coeff_C_mul, map_sum]
  have hder : N.map derivative = -(A.map C) := by
    ext i j
    simp only [N, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.neg_apply, derivative_sub, derivative_mul, derivative_X, derivative_C]
    rw [Matrix.one_apply]; split_ifs <;> simp
  have htr : (A.map PowerSeries.C * G).trace * Nps.det =
      (A.map PowerSeries.C * Nps.adjugate).trace := by
    rw [hadj, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  have hmap : (N.adjugate * A.map C).map f = Nps.adjugate * A.map PowerSeries.C := by
    rw [show (N.adjugate * A.map C).map f = f.mapMatrix (N.adjugate * A.map C) from rfl, map_mul,
      RingHom.map_adjugate, hN, hAC]
  change _ = f (-(X * derivative A.charpolyRev))
  rw [hS, hQ, mul_assoc, htr, show A.charpolyRev = N.det from rfl,
    derivative_det_eq_trace_adjugate_mul, hder, Matrix.mul_neg, Matrix.trace_neg, mul_neg, neg_neg,
    map_mul, AddMonoidHom.map_trace f, hmap, Matrix.trace_mul_comm]
  simp [f]

/-- Corollary 4.7.3: with `Q(λ) = det(I - λA)`, `∑_{n ≥ 1} C_D(n) λⁿ = -λ Q'(λ) / Q(λ)`, stated
with `Q` cleared. -/
@[enumerative_combinatorics "cor_4_7_3"]
theorem FinDigraph.mk_closedWalkWeight_mul_charpolyRev {V E R : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [CommRing R] (D : FinDigraph V E) (w : E → R) :
    PowerSeries.mk (fun n => if n = 0 then 0 else D.closedWalkWeight w n) *
        ((D.adjMatrix w).charpolyRev : PowerSeries R) =
      ((-(X * derivative (D.adjMatrix w).charpolyRev) : R[X]) : PowerSeries R) := by
  simp_rw [FinDigraph.closedWalkWeight_eq_trace]
  exact mk_trace_pow_mul_charpolyRev _

/-- Over `ℝ`, the eigenvector unitary of a symmetric matrix `A` diagonalizes it:
`Uᵀ A U = diag(eigenvalues)`. -/
theorem transpose_mul_mul_eigenvectorUnitary_eq_diagonal {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ * A * hA.eigenvectorUnitary =
      Matrix.diagonal hA.eigenvalues := by
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ) with hUdef
  have h1 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hT : Uᵀ = star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  rw [hT]
  conv_lhs => rw [hs]
  simp only [← hUdef]
  have : (RCLike.ofReal ∘ hA.eigenvalues : V → ℝ) = hA.eigenvalues := by
    funext k; simp
  rw [this]
  calc star U * (U * Matrix.diagonal hA.eigenvalues * star U) * U
      = (star U * U) * Matrix.diagonal hA.eigenvalues * (star U * U) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- Corollary 4.7.4, second sentence: if `U` is real orthogonal and `U⁻¹AU = diag(λ₁, …, λ_p)`,
then `(Aⁿ)_ij = ∑ₖ u_ik λₖⁿ u_jk`. Stated for every `n ≥ 0` (the book has `n ≥ 1`). -/
@[enumerative_combinatorics "cor_4_7_4b"]
theorem pow_apply_eq_sum_of_transpose_mul_mul_eq_diagonal {V : Type*} [Fintype V] [DecidableEq V]
    {A U : Matrix V V ℝ} (hU : U ∈ Matrix.orthogonalGroup V ℝ) {d : V → ℝ}
    (hd : Uᵀ * A * U = Matrix.diagonal d) (n : ℕ) (i j : V) :
    (A ^ n) i j = ∑ k, U i k * d k ^ n * U j k := by
  have h1 : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff V ℝ).1 hU
  have h2 : Uᵀ * U = 1 := mul_eq_one_comm.1 h1
  have hA : A = U * Matrix.diagonal d * Uᵀ := by
    rw [← hd]
    calc A = (U * Uᵀ) * A * (U * Uᵀ) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * A * U) * Uᵀ := by simp only [Matrix.mul_assoc]
  have hpow : ∀ m : ℕ, A ^ m = U * Matrix.diagonal (d ^ m) * Uᵀ := by
    intro m
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, ih, hA]
      calc U * Matrix.diagonal (d ^ m) * Uᵀ * (U * Matrix.diagonal d * Uᵀ)
          = U * (Matrix.diagonal (d ^ m) * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (d ^ (m + 1)) * Uᵀ := by
            rw [h2, Matrix.mul_one, Matrix.diagonal_mul_diagonal, pow_succ]
            rfl
  rw [hpow n, Matrix.mul_apply]
  simp [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- Corollary 4.7.4, first sentence: for a real symmetric matrix `A` (such as the adjacency matrix
of a graph) with eigenvalues `λ₁, …, λ_p`, and vertices `i, j`, there are real numbers
`c₁, …, c_p` with `(Aⁿ)_ij = c₁λ₁ⁿ + ⋯ + c_pλ_pⁿ` for all `n ≥ 1`. -/
@[enumerative_combinatorics "cor_4_7_4a"]
theorem exists_pow_apply_eq_sum_eigenvalues_pow {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (i j : V) :
    ∃ c : V → ℝ, ∀ n ≥ 1, (A ^ n) i j = ∑ k, c k * hA.eigenvalues k ^ n := by
  refine ⟨fun k => (hA.eigenvectorUnitary : Matrix V V ℝ) i k *
    (hA.eigenvectorUnitary : Matrix V V ℝ) j k, fun n _ => ?_⟩
  rw [pow_apply_eq_sum_of_transpose_mul_mul_eq_diagonal hA.eigenvectorUnitary.2
    (transpose_mul_mul_eigenvectorUnitary_eq_diagonal hA) n i j]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- A real symmetric matrix is orthogonally diagonalizable (p. 576, the hypothesis of the second
sentence of Corollary 4.7.4): there are a real orthogonal `U` and real `d` with
`Uᵀ A U = diag(d)`. -/
@[enumerative_combinatorics "lem_4_7_p576_orthogonal_diag_exists"]
theorem exists_mem_orthogonalGroup_transpose_mul_mul_eq_diagonal {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    ∃ U ∈ Matrix.orthogonalGroup V ℝ, ∃ d : V → ℝ, Uᵀ * A * U = Matrix.diagonal d :=
  ⟨hA.eigenvectorUnitary, hA.eigenvectorUnitary.2, hA.eigenvalues,
    transpose_mul_mul_eigenvectorUnitary_eq_diagonal hA⟩

end EnumerativeCombinatorics
