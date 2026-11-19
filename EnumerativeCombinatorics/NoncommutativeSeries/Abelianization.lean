/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Basic

/-!
# The abelianization `φ : K⟨⟨X⟩⟩ → K[[X]]` (p. 197)

Section 6.5 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 197: the
abelianization `φ` is a continuous `K`-algebra homomorphism with `φ(x) = x`; it sends polynomials
to polynomials and rational series to rational power series, `φ(K_rat⟨⟨X⟩⟩) ⊆ K[[X]] ∩ K(X)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section Field

variable {σ K : Type*} [Field K]

/-- A polynomial is a rational power series. -/
theorem isRationalMvSeries_coe (p : MvPolynomial σ K) :
    IsRationalMvSeries (p : MvPowerSeries σ K) :=
  ⟨p, 1, one_ne_zero, by simp⟩

/-- The sum of two rational power series is rational. -/
theorem IsRationalMvSeries.add {F G : MvPowerSeries σ K} (hF : IsRationalMvSeries F)
    (hG : IsRationalMvSeries G) : IsRationalMvSeries (F + G) := by
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hF
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hG
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
  simp only [MvPolynomial.coe_mul, MvPolynomial.coe_add, ← h₁, ← h₂]
  ring

/-- The product of two rational power series is rational. -/
theorem IsRationalMvSeries.mul {F G : MvPowerSeries σ K} (hF : IsRationalMvSeries F)
    (hG : IsRationalMvSeries G) : IsRationalMvSeries (F * G) := by
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hF
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hG
  refine ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
  simp only [MvPolynomial.coe_mul, ← h₁, ← h₂]
  ring

/-- If `F` is a rational power series and `G * F = 1`, then `G` is rational. -/
theorem IsRationalMvSeries.of_mul_eq_one {F G : MvPowerSeries σ K} (hF : IsRationalMvSeries F)
    (hGF : G * F = 1) : IsRationalMvSeries G := by
  obtain ⟨P, Q, hQ, h⟩ := hF
  have hQP : G * (P : MvPowerSeries σ K) = Q := by
    rw [← h, ← mul_assoc, hGF, one_mul]
  refine ⟨Q, P, ?_, hQP⟩
  rintro rfl
  rw [MvPolynomial.coe_zero, mul_zero, eq_comm, MvPolynomial.coe_eq_zero_iff] at hQP
  exact hQ hQP

end Field

namespace NCPowerSeries

variable {X : Type*}

section CommRing

variable {K : Type*} [CommRing K]

/-- The coefficient of `x^n` in `abelianize S` is the sum of the coefficients in `S` of the words
with content `n`. -/
theorem coeff_abelianize (n : X →₀ ℕ) (S : NCPowerSeries X K) :
    MvPowerSeries.coeff n (abelianize S) = ∑ w ∈ wordsWithContent n, coeff w S :=
  rfl

/-- The abelianization is the `K`-algebra homomorphism `φ : K⟨⟨X⟩⟩ → K[[X]]` with `φ(x) = x` for
every letter `x ∈ X` (p. 197). -/
@[enumerative_combinatorics "lem_6_5_p197_abelianize_hom"]
theorem abelianizeAlgHom_ofLetter (x : X) :
    abelianizeAlgHom (ofLetter x : NCPowerSeries X K) = MvPowerSeries.X x :=
  abelianize_ofLetter x

/-- The abelianization is continuous: if `S₁, S₂, …` converges to `S`, then for every monomial
`x^n` only finitely many of the coefficients `[x^n] φ(Sₖ)` differ from `[x^n] φ(S)` (p. 197). -/
@[enumerative_combinatorics "lem_6_5_p197_abelianize_continuous"]
theorem abelianize_continuous {s : ℕ → NCPowerSeries X K} {S : NCPowerSeries X K}
    (h : Converges s S) (n : X →₀ ℕ) :
    {k | MvPowerSeries.coeff n (abelianize (s k)) ≠
      MvPowerSeries.coeff n (abelianize S)}.Finite := by
  refine ((wordsWithContent n).finite_toSet.biUnion fun w _ => h w).subset fun k hk => ?_
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  by_contra hne
  push Not at hne
  rw [Set.mem_ofPred_eq, coeff_abelianize, coeff_abelianize] at hk
  exact hk (Finset.sum_congr rfl hne)

/-- If `S ∈ K⟨X⟩` then `φ(S) ∈ K[X]` (p. 197). -/
@[enumerative_combinatorics "lem_6_5_p197_abelianize_polynomial"]
theorem exists_abelianize_eq_coe_of_mem_polynomials {S : NCPowerSeries X K}
    (hS : S ∈ polynomials) : ∃ p : MvPolynomial X K, abelianize S = (p : MvPowerSeries X K) := by
  have hfin : (content '' {w | coeff w S ≠ 0}).Finite := Set.Finite.image _ hS
  have hsub : ∀ n, MvPowerSeries.coeff n (abelianize S) ≠ 0 → n ∈ hfin.toFinset := by
    intro n hn
    rw [coeff_abelianize] at hn
    obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact hfin.mem_toFinset.mpr ⟨w, hne, mem_wordsWithContent.mp hw⟩
  refine ⟨∑ m ∈ hfin.toFinset,
    MvPolynomial.monomial m (MvPowerSeries.coeff m (abelianize S)), ?_⟩
  ext n
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  classical
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · exact not_not.mp (mt (hsub n) hn)

end CommRing

/-- If `S ∈ K_rat⟨⟨X⟩⟩` then `φ(S) ∈ K_rat[[X]] = K[[X]] ∩ K(X)` (p. 197). -/
@[enumerative_combinatorics "lem_6_5_p197_abelianize_rational"]
theorem IsRational.isRationalMvSeries_abelianize {K : Type*} [Field K] {S : NCPowerSeries X K}
    (hS : IsRational S) : IsRationalMvSeries (abelianize S) := by
  have hpoly : ∀ T ∈ polynomials, IsRationalMvSeries (abelianize (K := K) (X := X) T) := by
    intro T hT
    obtain ⟨p, hp⟩ := exists_abelianize_eq_coe_of_mem_polynomials hT
    rw [hp]
    exact isRationalMvSeries_coe p
  let A : Subalgebra K (NCPowerSeries X K) :=
    { carrier := {S | IsRationalMvSeries (abelianize S)}
      mul_mem' := fun {S T} (hS : IsRationalMvSeries _) (hT : IsRationalMvSeries _) => by
        change IsRationalMvSeries (abelianize (S * T))
        rw [abelianize_mul]
        exact hS.mul hT
      add_mem' := fun {S T} (hS : IsRationalMvSeries _) (hT : IsRationalMvSeries _) => by
        change IsRationalMvSeries (abelianize (S + T))
        rw [abelianize_add]
        exact hS.add hT
      algebraMap_mem' := fun c => hpoly _ (polynomials.algebraMap_mem c) }
  have hle : ratSubalgebra ≤ A := by
    refine sInf_le ⟨hpoly, fun T hT hu => ?_⟩
    refine IsRationalMvSeries.of_mul_eq_one (F := abelianize T) hT ?_
    rw [← abelianize_mul, IsUnit.val_inv_mul, abelianize_one]
  exact hle hS

end NCPowerSeries

end EnumerativeCombinatorics
