/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Polyhedral.RationalPolytope
public import EnumerativeCombinatorics.Polyhedral.EhrhartPoles
public import EnumerativeCombinatorics.Polyhedral.EhrhartRationality
public import EnumerativeCombinatorics.Polyhedral.EhrhartReciprocity
public import EnumerativeCombinatorics.Polyhedral.EhrhartSystem

/-!
# Ehrhart quasipolynomials

Section 4.6.2 of Stanley, *Enumerative Combinatorics* Vol. 1, pp. 567-569: the Ehrhart series
`F(P, λ)` of a rational polytope `P` is a rational function of negative degree with denominator
`∏_{α ∈ V} (1 - λ^{den α})`, so that `i(P, n)` is a quasipolynomial; `λ = 1` is a pole of order
`dim P + 1` and no pole has larger order (Theorem 4.6.8); the reciprocity
`ī(P, n) = (-1)^{dim P} i(P, -n)` (Theorem 4.6.9); and, for an integral polytope, `i(P, n)` and
`ī(P, n)` are polynomials of degree `dim P` related by the same reciprocity (Corollary 4.6.11).
Also the dimension of the monoid `E_P` and the description of `i(P, n)` and `ī(P, n)` through
the solutions of a positive linear system used in the proof of Theorem 4.6.9.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {ι : Type*}

/-- If the nonempty bounded polyhedron `P = {α : α · δᵢ ≤ aᵢ}` lies in the nonnegative orthant,
then the monoid `E_P` spans a rational vector space of dimension `dim P + 1`. -/
@[enumerative_combinatorics "lem_4_6_p568_dim_monoid"]
theorem finrank_span_ehrhartMonoid [Fintype ι] {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}
    {P : Set (ι → ℝ)} (hPδ : P = hPolyhedron δ a) (hne : P.Nonempty)
    (hb : Bornology.IsBounded P) (hnonneg : ∀ α ∈ P, ∀ j, 0 ≤ α j) :
    Module.finrank ℚ (Submodule.span ℚ
      ((fun x : (ι → ℕ) × ℕ => ((fun j => (x.1 j : ℚ)), (x.2 : ℚ))) '' ehrhartMonoid δ a)) =
      polytopeDim P + 1 :=
  finrank_span_natPairCast_ehrhartMonoid hPδ hne hb hnonneg

/-- The counts `i(P, n)` and `ī(P, n)` of a nonempty rational polytope `P` are counts of solutions
of a homogeneous linear system `Φ` with a positive solution and a solution cone of dimension
`dim P + 1`: `i(P, n)` is the number of solutions in `ℕ` whose coordinate `t₀` equals `n`, and,
for `n ≥ 1`, `ī(P, n)` is the number of such solutions with all coordinates positive. -/
@[enumerative_combinatorics "lem_4_6_p568_interior_monoid"]
theorem exists_isPositiveMonoid_ehrhartCount_eq_levelCount [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hne : P.Nonempty) :
    ∃ (m r : ℕ) (Φ : Matrix (Fin r) (Fin m) ℤ) (t₀ : Fin m),
      IsPositiveMonoid Φ ∧ solDim Φ = polytopeDim P + 1 ∧
      (∀ n, ehrhartCount P n = levelCount Φ (Pi.single t₀ 1) n) ∧
      ∀ n, 0 < n → interiorEhrhartCount P n = {α | α ∈ posSolSet Φ ∧ α t₀ = n}.ncard :=
  exists_isPositiveMonoid_ehrhartCount_eq_levelCount_of_isRationalPolytope hP hne

/-- **Theorem 4.6.8**, rationality. The Ehrhart series of the rational polytope `P = conv s` is a
rational function of negative degree with denominator `∏_{α ∈ V} (1 - λ^{den α})`, `V` the vertex
set of `P`. -/
@[enumerative_combinatorics "thm_4_6_8a"]
theorem exists_natDegree_lt_ehrhartSeries_mul_ehrhartDenominator [Fintype ι] {s : Finset (ι → ℚ)}
    (hs : s.Nonempty) {P : Set (ι → ℝ)} (hP : P = convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))) :
    ∃ N : ℚ[X], N.natDegree < (ehrhartDenominator s).natDegree ∧
      ehrhartSeries P * (ehrhartDenominator s : PowerSeries ℚ) = (N : PowerSeries ℚ) := by
  classical
  -- Translate `P` by an integral vector into the nonnegative orthant.
  obtain ⟨γ, hγ⟩ := exists_forall_nonneg_add_intCast hs
  obtain ⟨N, hN, hF⟩ := exists_natDegree_lt_ehrhartSeries_mul_ehrhartDenominator_of_nonneg
    (s := s.image (· + fun j => (γ j : ℚ))) (hs.image _)
    (by
      simp only [Finset.mem_image]
      rintro _ ⟨a, ha, rfl⟩ j
      exact hγ a ha j)
    (convexHull_image_add_intCast s γ).symm
  rw [ehrhartDenominator_image_add_intCast] at hN hF
  rw [ehrhartSeries_intVec_vadd, ← hP] at hF
  exact ⟨N, hN, hF⟩

/-- The Ehrhart series of a rational polytope is a rational function: it can be written as a
quotient `N / D` of coprime polynomials with `D(0) ≠ 0`. -/
@[enumerative_combinatorics "lem_4_6_p567_reduced_exists"]
theorem exists_isCoprime_ehrhartSeries_mul_eq [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) :
    ∃ N D : ℚ[X], IsCoprime N D ∧ D.coeff 0 ≠ 0 ∧
      ehrhartSeries P * (D : PowerSeries ℚ) = (N : PowerSeries ℚ) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨s, hP⟩ := hP
  rcases s.eq_empty_or_nonempty with rfl | hs
  · -- `P = ∅`, so `F(P, λ) = 1`.
    have hP0 : P = ∅ := by simp [hP]
    have hF : ehrhartSeries P = 1 := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [ehrhartSeries]
      · simp [ehrhartSeries, ehrhartCount, hP0, hn, PowerSeries.coeff_one, latticePoints]
    exact ⟨1, 1, isCoprime_one_left, by simp, by simp [hF]⟩
  · obtain ⟨N₀, -, hF⟩ := exists_natDegree_lt_ehrhartSeries_mul_ehrhartDenominator hs hP
    have hD₀ := ehrhartDenominator_ne_zero s
    have hg : gcd N₀ (ehrhartDenominator s) ≠ 0 := fun h => hD₀ ((_root_.gcd_eq_zero_iff _ _).1 h).2
    have hgN := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left N₀ (ehrhartDenominator s))
    have hgD := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right N₀ (ehrhartDenominator s))
    refine ⟨N₀ / gcd N₀ (ehrhartDenominator s),
      ehrhartDenominator s / gcd N₀ (ehrhartDenominator s), isCoprime_div_gcd_div_gcd hD₀,
      fun h0 => ?_, ?_⟩
    · have := congrArg (fun p : ℚ[X] => p.coeff 0) hgD
      simp only [mul_coeff_zero, h0, mul_zero, coeff_zero_ehrhartDenominator] at this
      exact zero_ne_one this
    · have hg' : ((gcd N₀ (ehrhartDenominator s) : ℚ[X]) : PowerSeries ℚ) ≠ 0 := by
        exact_mod_cast hg
      refine mul_left_cancel₀ hg' ?_
      rw [mul_left_comm, ← Polynomial.coe_mul, ← Polynomial.coe_mul, hgD, hgN, hF]

/-- **Theorem 4.6.8**, quasipolynomiality. For the rational polytope `P = conv s`, `i(P, n)` is a
quasipolynomial in `n ≥ 0` whose quasiperiod is the least common multiple of the denominators
of the vertices of `P`; in particular its value at `n = 0` is `i(P, 0) = 1`. -/
@[enumerative_combinatorics "thm_4_6_8b"]
theorem isQuasipolynomial_ehrhartCount [Fintype ι] {s : Finset (ι → ℚ)} (hs : s.Nonempty)
    {P : Set (ι → ℝ)} (hP : P = convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))) :
    IsQuasipolynomial ((polytopeVertices s).lcm vecDen) (fun n => (ehrhartCount P n : ℚ)) := by
  classical
  obtain ⟨N, hN, hF⟩ := exists_natDegree_lt_ehrhartSeries_mul_ehrhartDenominator hs hP
  have hV := polytopeVertices_nonempty hs
  set M := (polytopeVertices s).lcm vecDen with hMdef
  have hM : 0 < M := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [hMdef, Finset.lcm_eq_zero_iff] at h
    obtain ⟨a, -, ha⟩ := h
    exact (vecDen_pos a).ne' ha
  -- `(1 - λ^M)^v = D_s W` with `v = #V`.
  let W : ℚ[X] := ∏ a ∈ polytopeVertices s, ∑ i ∈ range (M / vecDen a), (X ^ vecDen a) ^ i
  have hDW : ehrhartDenominator s * W = (1 - X ^ M) ^ (polytopeVertices s).card := by
    rw [ehrhartDenominator, ← Finset.prod_mul_distrib, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [mul_comm, geom_sum_mul_neg, ← pow_mul, Nat.mul_div_cancel' (Finset.dvd_lcm ha)]
  have hne : ((1 : ℚ[X]) - X ^ M) ^ (polytopeVertices s).card ≠ 0 :=
    pow_ne_zero _ (one_sub_X_pow_ne_zero_of_pos hM)
  have hW : W ≠ 0 := fun h => hne (by rw [← hDW, h, mul_zero])
  have hdegDW : (ehrhartDenominator s).natDegree + W.natDegree =
      M * (polytopeVertices s).card := by
    rw [← natDegree_mul (ehrhartDenominator_ne_zero s) hW, hDW, natDegree_pow,
      natDegree_one_sub_X_pow_of_pos hM, mul_comm]
  have hcard : 0 < (polytopeVertices s).card := Finset.card_pos.2 hV
  have hseries : PowerSeries.mk (fun n => (ehrhartCount P n : ℚ)) = ehrhartSeries P := by
    have hPne : P.Nonempty := hP ▸ (hs.to_set.image _).mono (subset_convexHull ℝ _)
    ext n
    simp only [ehrhartSeries, PowerSeries.coeff_mk]
    split_ifs with hn
    · rw [hn, ehrhartCount_zero hPne, Nat.cast_one]
    · rfl
  have hq := (isQuasipolynomialDegLE_iff_exists_mk_mul_one_sub_X_pow_pow hM
    ((polytopeVertices s).card - 1) (fun n => (ehrhartCount P n : ℚ))).2 ⟨N * W, ?_, ?_⟩
  · obtain ⟨hpos, p, -, hp⟩ := hq
    exact ⟨hpos, p, hp⟩
  · rw [Nat.sub_add_cancel hcard]
    refine (degree_le_natDegree).trans_lt ?_
    have := natDegree_mul_le (p := N) (q := W)
    exact_mod_cast (this.trans_lt (by omega) : (N * W).natDegree < M * (polytopeVertices s).card)
  · rw [Nat.sub_add_cancel hcard, ← hDW, hseries, Polynomial.coe_mul, Polynomial.coe_mul,
      ← mul_assoc, hF]

/-- **Theorem 4.6.8**, the pole at `1`. If the Ehrhart series of a nonempty rational polytope `P`
is written in lowest terms `N / D`, then `λ = 1` is a root of `D` of multiplicity `dim P + 1`. -/
@[enumerative_combinatorics "thm_4_6_8c"]
theorem rootMultiplicity_one_eq_polytopeDim_add_one [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hne : P.Nonempty) {N D : ℚ[X]} (hND : IsCoprime N D)
    (hF : ehrhartSeries P * (D : PowerSeries ℚ) = (N : PowerSeries ℚ)) :
    D.rootMultiplicity 1 = polytopeDim P + 1 := by
  have := Fintype.ofFinite ι
  obtain ⟨s, hs⟩ := id hP
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp [hs] at hne
  exact rootMultiplicity_one_eq_of_isQuasipolynomial_ehrhartCount hP hne
    (isQuasipolynomial_ehrhartCount hsne hs) hND hF

/-- **Theorem 4.6.8**, the order of the poles. If the Ehrhart series of a nonempty rational
polytope `P` is written in lowest terms `N / D`, then no complex number is a root of `D` of
multiplicity greater than `dim P + 1`. -/
@[enumerative_combinatorics "thm_4_6_8d"]
theorem rootMultiplicity_le_polytopeDim_add_one [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hne : P.Nonempty) {N D : ℚ[X]} (hND : IsCoprime N D)
    (hF : ehrhartSeries P * (D : PowerSeries ℚ) = (N : PowerSeries ℚ)) (z : ℂ) :
    (D.map (algebraMap ℚ ℂ)).rootMultiplicity z ≤ polytopeDim P + 1 := by
  have := Fintype.ofFinite ι
  obtain ⟨s, hs⟩ := id hP
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp [hs] at hne
  exact rootMultiplicity_le_of_isQuasipolynomial_ehrhartCount hP hne
    (isQuasipolynomial_ehrhartCount hsne hs) hND hF z

/-- **Theorem 4.6.9** (reciprocity for Ehrhart quasipolynomials). If `q : ℤ → ℚ` is a
quasipolynomial agreeing with `i(P, n)` for `n ≥ 1`, where `P` is a nonempty rational polytope,
then `ī(P, n) = (-1)^{dim P} q(-n)` for `n ≥ 1`. -/
@[enumerative_combinatorics "thm_4_6_9"]
theorem interiorEhrhartCount_eq_neg_one_pow_mul_of_isQuasipolynomialInt [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hne : P.Nonempty) {N : ℕ} {q : ℤ → ℚ}
    (hq : IsQuasipolynomialInt N q) (hqP : ∀ n : ℕ, 0 < n → q n = ehrhartCount P n) :
    ∀ n : ℕ, 0 < n →
      (interiorEhrhartCount P n : ℚ) = (-1) ^ polytopeDim P * q (-(n : ℤ)) := by
  classical
  intro n hn
  obtain ⟨m, r, Φ, t₀, hE, hdim, hcount, hint⟩ :=
    exists_isPositiveMonoid_ehrhartCount_eq_levelCount hP hne
  have h0 : levelCount Φ (Pi.single t₀ 1) 0 = 1 := by rw [← hcount, ehrhartCount_zero hne]
  have hfin := finite_levelSet_single_of_levelCount_zero_eq_one h0
  have hpos : ∃ r : ℕ, 0 < r ∧ 0 < levelCount Φ (Pi.single t₀ 1) r := by
    obtain ⟨α, hα⟩ := hE
    exact ⟨α t₀, hα.2 t₀, (Set.ncard_pos (hfin _)).2 ⟨α, hα.1, sum_single_one_mul t₀ α⟩⟩
  have key := posLevelCount_eq_neg_one_pow_mul_of_isQuasipolynomialInt hE hfin hpos hq
    (fun k hk => by rw [hqP k hk, hcount]) hn
  have hset : {α | α ∈ posSolSet Φ ∧ α t₀ = n} =
      {α | α ∈ posSolSet Φ ∧ ∑ i, (Pi.single t₀ 1 : Fin m → ℤ) i * (α i : ℤ) = n} := by
    ext α
    simp only [Set.mem_ofPred_eq, sum_single_one_mul, Nat.cast_inj]
  rw [hint n hn, hset, key, hdim, pow_add, pow_add]
  ring

/-- **Corollary 4.6.11**, `i(P, n)`. For a nonempty integral polytope `P`, `i(P, n)` is a
polynomial function of `n ≥ 0` of degree `dim P` (with value `1` at `n = 0`). -/
@[enumerative_combinatorics "cor_4_6_11a"]
theorem IsIntegralPolytope.exists_natDegree_eq_ehrhartCount [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) (hne : P.Nonempty) :
    ∃ p : ℚ[X], p.natDegree = polytopeDim P ∧ ∀ n : ℕ, p.eval (n : ℚ) = ehrhartCount P n := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨sZ, hsZ⟩ := id hP
  have hPs := hsZ.trans (convexHull_intVec_eq_convexHull_ratVec_image sZ)
  have hsne : (sZ.image fun z i => (z i : ℚ)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hs0
    rw [hs0, Finset.coe_empty, Set.image_empty, convexHull_empty] at hPs
    exact hne.ne_empty hPs
  obtain ⟨N₀, hdeg, hF⟩ := exists_natDegree_lt_ehrhartSeries_mul_ehrhartDenominator hsne hPs
  rw [ehrhartDenominator_image_intCast] at hdeg hF
  have h1X : (1 - X : ℚ[X]).natDegree = 1 := by
    rw [show (1 - X : ℚ[X]) = -(X - C 1) by simp, natDegree_neg, natDegree_X_sub_C]
  rw [natDegree_pow, h1X, mul_one] at hdeg
  have hF0 : ehrhartSeries P ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    simp [ehrhartSeries] at this
  obtain ⟨j, N₁, hj, hev, hcop, hFj⟩ := exists_reduced_of_mul_one_sub_X_pow hF0 hF hdeg
  have hmult := rootMultiplicity_one_eq_polytopeDim_add_one hP.isRationalPolytope hne hcop hFj
  rw [rootMultiplicity_one_one_sub_X_pow] at hmult
  subst hmult
  have hFf : ehrhartSeries P = PowerSeries.mk fun n => (ehrhartCount P n : ℚ) := by
    ext n
    rw [ehrhartSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs with h
    · rw [h, ehrhartCount_zero hne, Nat.cast_one]
    · rfl
  have hND : N₁.degree ≤ (polytopeDim P : WithBot ℕ) :=
    degree_le_of_natDegree_le (Nat.lt_succ_iff.1 hj)
  have hi : PowerSeries.mk (fun n => (ehrhartCount P n : ℚ)) *
      (1 - PowerSeries.X) ^ (polytopeDim P + 1) = (N₁ : PowerSeries ℚ) := by
    rw [← hFf, ← hFj, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X]
  have htfae := tfae_mk_mul_one_sub_X_pow_sum_choose_shift_polynomial
    (fun n => (ehrhartCount P n : ℚ)) (polytopeDim P)
  have h02 : (∃ P' : ℚ[X], P'.degree ≤ (polytopeDim P : WithBot ℕ) ∧
        PowerSeries.mk (fun n => (ehrhartCount P n : ℚ)) *
          (1 - PowerSeries.X) ^ (polytopeDim P + 1) = (P' : PowerSeries ℚ)) →
      ∃ p : ℚ[X], p.degree ≤ (polytopeDim P : WithBot ℕ) ∧
        ∀ n : ℕ, (ehrhartCount P n : ℚ) = p.eval (n : ℚ) :=
    (htfae.out 0 2).1
  obtain ⟨p, hpd, hp⟩ := h02 ⟨N₁, hND, hi⟩
  have hpdeg := (degree_eq_iff_eval_one_ne_zero_of_mk_mul_one_sub_X_pow hND hi hpd hp).2 hev
  exact ⟨p, natDegree_eq_of_degree_eq_some hpdeg, fun n => (hp n).symm⟩

/-- **Corollary 4.6.11**, `ī(P, n)`. For a nonempty integral polytope `P`, `ī(P, n)` is a
polynomial function of `n ≥ 1` of degree `dim P`. -/
@[enumerative_combinatorics "cor_4_6_11b"]
theorem IsIntegralPolytope.exists_natDegree_eq_interiorEhrhartCount [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) (hne : P.Nonempty) :
    ∃ p : ℚ[X], p.natDegree = polytopeDim P ∧
      ∀ n : ℕ, 0 < n → p.eval (n : ℚ) = interiorEhrhartCount P n := by
  obtain ⟨p₀, hdeg, hp₀⟩ := hP.exists_natDegree_eq_ehrhartCount hne
  refine ⟨C ((-1) ^ polytopeDim P) * p₀.comp (-X), ?_, fun n hn => ?_⟩
  · rw [natDegree_C_mul (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)), natDegree_comp,
      natDegree_neg, natDegree_X, mul_one, hdeg]
  · rw [interiorEhrhartCount_eq_neg_one_pow_mul_of_isQuasipolynomialInt hP.isRationalPolytope hne
      (q := fun k : ℤ => p₀.eval (k : ℚ)) ⟨one_pos, fun _ => p₀, fun _ => rfl⟩
      (fun k _ => by rw [Int.cast_natCast, hp₀]) n hn]
    simp

/-- **Corollary 4.6.11**, reciprocity. If the polynomial `p` gives `i(P, n)` for all `n ≥ 0`,
where `P` is a nonempty integral polytope, then `ī(P, n) = (-1)^{dim P} p(-n)` for `n ≥ 1`. -/
@[enumerative_combinatorics "cor_4_6_11c"]
theorem IsIntegralPolytope.interiorEhrhartCount_eq_neg_one_pow_mul_eval_neg [Finite ι]
    {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) (hne : P.Nonempty) {p : ℚ[X]}
    (hp : ∀ n : ℕ, p.eval (n : ℚ) = ehrhartCount P n) :
    ∀ n : ℕ, 0 < n →
      (interiorEhrhartCount P n : ℚ) = (-1) ^ polytopeDim P * p.eval (-(n : ℚ)) := by
  intro n hn
  have h := interiorEhrhartCount_eq_neg_one_pow_mul_of_isQuasipolynomialInt
    hP.isRationalPolytope hne (q := fun k : ℤ => p.eval (k : ℚ)) ⟨one_pos, fun _ => p, fun _ => rfl⟩
    (fun k _ => by rw [Int.cast_natCast, hp]) n hn
  rw [h]
  push_cast
  rfl

end EnumerativeCombinatorics
