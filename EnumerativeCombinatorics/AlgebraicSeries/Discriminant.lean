/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.Basic
public import EnumerativeCombinatorics.AlgebraicSeries.Puiseux.Hensel

/-!
# The discriminant and power-series roots

Page 165 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999). The discriminant of a
polynomial is Mathlib's `Polynomial.discr` (the determinant of the Sylvester matrix of `f` and
`f'`, up to sign). This file proves

* the book's formula `disc(P) = c_d^{2d-2} ∏_{i<j} (αᵢ - αⱼ)²` for `Polynomial.discr`, in terms of
  the roots of `P` in an extension field;
* that the discriminant commutes with ring homomorphisms preserving the degree, so that
  `disc(P(y))|_{x=0}` is the discriminant of `P(0, y)`;
* Proposition 6.1.9: if `P ∈ K[[x]][y]` has a leading coefficient with nonzero constant term and a
  discriminant with nonzero constant term, then every root of `P` in `K^fra((x))` is (the image of)
  an ordinary power series.
-/

@[expose] public section

/-!
## The discriminant: base change and the product over the roots

Stanley, *Enumerative Combinatorics* Vol. 2, p. 165, uses the discriminant of a polynomial
`P = c_d ∏ᵢ (y - αᵢ)` in the form `disc(P) = c_d^{2d-2} ∏_{i<j} (αᵢ - αⱼ)²`, and uses that it is a
polynomial in the coefficients of `P`. Mathlib defines `Polynomial.discr` through the Sylvester
matrix of `f` and `f'`. This file proves that `Polynomial.discr` commutes with ring
homomorphisms which preserve the degree, and the lemma from which
`EnumerativeCombinatorics.discr_eq_prod_roots` (the two definitions agree) follows.

## Main results

* `EnumerativeCombinatorics.discr_map`: `disc(f.map φ) = φ (disc f)` when
  `f.map φ` has the same degree as `f`.
* `EnumerativeCombinatorics.discr_eq_prod_roots_of_natDegree_eq`: the
  discriminant of a polynomial of degree `n ≥ 1` over a field, in an extension field containing
  all its roots, is `c_n^{2n-2} ∏_{i<j} (αᵢ - αⱼ)²`.

## Implementation notes

The root formula is derived from `Polynomial.resultant_deriv`, which expresses
`Res(f, f')` through `Polynomial.discr`, and `Polynomial.resultant_eq_prod_eval`, which evaluates
`Res(f, f')` as `c_d^{d-1} ∏ᵢ f'(αᵢ)`; then `f'(αᵢ) = c_d ∏_{j ≠ i} (αᵢ - αⱼ)`.

## References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][stanley1999]
-/

namespace EnumerativeCombinatorics

open Polynomial Finset

section Map

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The matrix `Polynomial.sylvesterDeriv f`, with the degree `n` of `f` made a parameter, so
that it can be rewritten independently of `f`. -/
noncomputable def sylvesterDerivOfDegree (n : ℕ) (f : R[X]) :
    Matrix (Fin (n - 1 + n)) (Fin (n - 1 + n)) R :=
  if hn : n = 0 then 0
  else
    ((derivative f).sylvester f (n - 1) n).updateRow ⟨2 * n - 2, by omega⟩ fun j ↦
      if (j : ℕ) = n - 2 then 1 else if (j : ℕ) = 2 * n - 2 then (n : R) else 0

/-- `Polynomial.sylvesterDeriv f` is `sylvesterDerivOfDegree` at the degree of `f`. -/
theorem sylvesterDeriv_eq_sylvesterDerivOfDegree (f : R[X]) :
    f.sylvesterDeriv = sylvesterDerivOfDegree f.natDegree f := rfl

/-- Mapping `f` by a ring homomorphism `φ` maps `sylvesterDerivOfDegree n f` entrywise by `φ`. -/
theorem sylvesterDerivOfDegree_map (φ : R →+* S) (n : ℕ) (f : R[X]) :
    sylvesterDerivOfDegree n (f.map φ) = φ.mapMatrix (sylvesterDerivOfDegree n f) := by
  unfold sylvesterDerivOfDegree
  split_ifs with hn
  · simp
  · rw [derivative_map, sylvester_map_map]
    ext i j
    simp only [Matrix.updateRow_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    split_ifs <;> simp

/-- The discriminant commutes with ring homomorphisms that preserve the degree (p. 165:
`disc(P)` is a polynomial in the coefficients of `P`): if `φ : R →+* S` and `f.map φ` has the
same degree as `f`, then `disc(f.map φ) = φ (disc f)`. -/
@[enumerative_combinatorics "lem_6_1_p165_discr_map"]
theorem discr_map (φ : R →+* S) (f : R[X])
    (h : (f.map φ).natDegree = f.natDegree) : (f.map φ).discr = φ f.discr := by
  rw [discr, discr, sylvesterDeriv_eq_sylvesterDerivOfDegree,
    sylvesterDeriv_eq_sylvesterDerivOfDegree, h, sylvesterDerivOfDegree_map, ← RingHom.map_det]
  simp

end Map

section Roots

/-- The number of pairs `i < j` in `Fin n` is `n (n - 1) / 2`. -/
theorem sum_card_Ioi_fin (n : ℕ) : ∑ i : Fin n, #(Ioi i) = n * (n - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - 1 - i) n,
    Finset.sum_range_reflect (fun i ↦ i) n, Finset.sum_range_id]

/-- The product of `αᵢ - αⱼ` over the ordered pairs `i ≠ j` is `(-1)^{n(n-1)/2}` times the
product of `(αᵢ - αⱼ)²` over the pairs `i < j`. -/
theorem prod_prod_erase_sub {L : Type*} [CommRing L] {n : ℕ} (α : Fin n → L) :
    ∏ i, ∏ j ∈ univ.erase i, (α i - α j) =
      (-1) ^ (n * (n - 1) / 2) * ∏ i, ∏ j ∈ Ioi i, (α i - α j) ^ 2 := by
  have h := Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun a b : Fin n ↦ α b - α a)
  simp only [← Finset.compl_singleton] at h ⊢
  rw [← h, ← sum_card_Ioi_fin, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by ring

/-- `discr_eq_prod_roots` with the degree `n` of `f` a separate variable. -/
theorem discr_eq_prod_roots_of_natDegree_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    (f : F[X]) {n : ℕ} (hn : f.natDegree = n) (hf : 1 ≤ n) (α : Fin n → L)
    (hα : (f.map (algebraMap F L)).roots = Finset.univ.val.map α) :
    algebraMap F L f.discr = algebraMap F L f.leadingCoeff ^ (2 * n - 2) *
      ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 := by
  classical
  set g := f.map (algebraMap F L) with hg
  have hdeg : g.natDegree = n := (natDegree_map _).trans hn
  have hlc0 : g.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
  have hcard : g.roots.card = g.natDegree := by simp [hdeg, hα]
  have hprod : g = C g.leadingCoeff * Lagrange.nodal univ α := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
    rw [hα, Multiset.map_map]
    rfl
  have hder (i : Fin n) : (derivative g).eval (α i) =
      g.leadingCoeff * ∏ j ∈ univ.erase i, (α i - α j) := by
    conv_lhs => rw [hprod]
    rw [derivative_C_mul, eval_mul, eval_C,
      Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]
  have h1 := resultant_deriv (natDegree_pos_iff_degree_pos.mp (by omega) : 0 < g.degree)
  rw [resultant_eq_prod_eval g (derivative g) (g.natDegree - 1) (natDegree_derivative_le g)
    (splits_iff_card_roots.mpr hcard), hα, Multiset.map_map, Finset.prod_map_val] at h1
  simp only [Function.comp_apply, hder, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, prod_prod_erase_sub, hdeg] at h1
  rw [← discr_map _ _ (natDegree_map _), ← hg, ← leadingCoeff_map]
  set s : L := (-1) ^ (n * (n - 1) / 2)
  set c := g.leadingCoeff
  have hs : s * s = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  refine mul_left_cancel₀ hlc0 ?_
  rw [← mul_assoc, ← pow_succ', show 2 * n - 2 + 1 = n - 1 + n by omega, pow_add]
  linear_combination (-s) * h1 + (c ^ (n - 1) * c ^ n * ∏ i, ∏ j ∈ Ioi i, (α i - α j) ^ 2
    - c * g.discr) * hs

end Roots

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

open scoped RatFunc

/-- The discriminant as a product over the roots (p. 165): if `f` is a polynomial of degree
`d ≥ 1` over a field `F` with leading coefficient `c_d` and roots `α₁, …, α_d` (with multiplicity)
in an extension field `L`, then `disc(f) = c_d^{2d-2} ∏_{i<j} (αᵢ - αⱼ)²` in `L`. This identifies
the book's definition of the discriminant with Mathlib's `Polynomial.discr`. -/
@[enumerative_combinatorics "lem_6_1_p165_discr_eq_prod"]
theorem discr_eq_prod_roots {F L : Type*} [Field F] [Field L] [Algebra F L] (f : F[X])
    (hf : 1 ≤ f.natDegree) (α : Fin f.natDegree → L)
    (hα : (f.map (algebraMap F L)).roots = Finset.univ.val.map α) :
    algebraMap F L f.discr = algebraMap F L f.leadingCoeff ^ (2 * f.natDegree - 2) *
      ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 :=
  discr_eq_prod_roots_of_natDegree_eq f rfl hf α hα

/-- A polynomial over an algebraically closed field with nonzero discriminant has no repeated
roots. -/
theorem nodup_roots_of_discr_ne_zero {K : Type*} [Field K] [IsAlgClosed K] {f : K[X]}
    (hf : f.discr ≠ 0) : f.roots.Nodup := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [eq_C_of_natDegree_eq_zero h0, roots_C]
    exact Multiset.nodup_zero
  set l := f.roots.toList with hl
  have hlen : l.length = f.natDegree := by
    rw [hl, Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]
  let α : Fin f.natDegree → K := fun i => l[i.1]'(by omega)
  have hofFn : List.ofFn α = l := by
    apply List.ext_getElem (by simp [hlen])
    intro n h₁ h₂
    simp [α]
  have hα : (f.map (algebraMap K K)).roots = Finset.univ.val.map α := by
    rw [Algebra.algebraMap_self, Polynomial.map_id, Fin.univ_val_map, hofFn, hl,
      Multiset.coe_toList]
  have hprod := discr_eq_prod_roots f hpos α hα
  rw [Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at hprod
  rw [hprod] at hf
  have hinj : Function.Injective α := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt <;>
      exact hf (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ _)
        (Finset.prod_eq_zero (Finset.mem_Ioi.2 hlt) (by simp [hij]))))
  rw [← Multiset.coe_toList f.roots, ← hl, ← hofFn, Multiset.coe_nodup]
  exact List.nodup_ofFn.2 hinj

/-- Proposition 6.1.9 (p. 165). Let `K` be algebraically closed of characteristic zero and
`P(y) = F₀(x) + F₁(x) y + ⋯ + F_d(x) y^d` with every `Fⱼ ∈ K[[x]]` and `F_d(0) ≠ 0`. If
`disc(P(y))|_{x=0} ≠ 0` (6.8), then every root of `P(y)` in `K^fra((x))` is an ordinary power
series. -/
@[enumerative_combinatorics "prop_6_1_9"]
theorem exists_eq_powerSeriesToPuiseux_of_mem_roots {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] (P : K⟦X⟧[X]) (hlead : constantCoeff P.leadingCoeff ≠ 0)
    (hdisc : constantCoeff P.discr ≠ 0) :
    ∀ η ∈ (P.map (powerSeriesToPuiseux K)).roots, ∃ f : K⟦X⟧, powerSeriesToPuiseux K f = η := by
  set c := P.leadingCoeff with hcdef
  have hc : IsUnit c := isUnit_iff_constantCoeff.2 (Ne.isUnit hlead)
  set P₁ := Polynomial.C (hc.unit⁻¹ : K⟦X⟧ˣ).1 * P with hP₁
  have hPP₁ : P = Polynomial.C c * P₁ := by
    rw [hP₁, ← mul_assoc, ← Polynomial.C_mul, hc.mul_val_inv, Polynomial.C_1, one_mul]
  have hP₁monic : P₁.Monic := by
    rw [Monic, hP₁, leadingCoeff_mul, leadingCoeff_C, ← hcdef, hc.val_inv_mul]
  have hnodup : (P.map (PowerSeries.constantCoeff (R := K))).roots.Nodup :=
    nodup_roots_of_discr_ne_zero <| by
      rwa [discr_map _ _ (natDegree_map_of_leadingCoeff_ne_zero _ hlead)]
  have hnodup₁ : (P₁.map (PowerSeries.constantCoeff (R := K))).roots.Nodup := by
    rwa [hPP₁, Polynomial.map_mul, Polynomial.map_C, roots_C_mul _ (hcdef ▸ hlead)] at hnodup
  obtain ⟨s, hs⟩ := exists_eq_prod_X_sub_C_of_nodup_roots hP₁monic hnodup₁
  have hφc : powerSeriesToPuiseux K c ≠ 0 := (hc.map _).ne_zero
  intro η hη
  rw [hPP₁, hs, Polynomial.map_mul, Polynomial.map_C, roots_C_mul _ hφc,
    Polynomial.map_multiset_prod, Multiset.map_map] at hη
  have heq : (Multiset.map (Polynomial.map (powerSeriesToPuiseux K) ∘
        fun f => Polynomial.X - Polynomial.C f) s) =
      (s.map (powerSeriesToPuiseux K)).map fun g => Polynomial.X - Polynomial.C g := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun f _ => ?_
    simp
  rw [heq, roots_multiset_prod_X_sub_C] at hη
  exact (Multiset.mem_map.1 hη).imp fun _ => And.right

end EnumerativeCombinatorics
