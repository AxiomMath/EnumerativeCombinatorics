/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Polyhedral.RationalPolytope
public import EnumerativeCombinatorics.Polyhedral.SolutionMonoid
public import EnumerativeCombinatorics.Polyhedral.SolutionReciprocity
public import EnumerativeCombinatorics.RationalSeries.Quasipolynomial

/-!
# Rationality of the Ehrhart series

Auxiliary results for Theorem 4.6.8 of Stanley, *Enumerative Combinatorics* Vol. 1, p. 567: the
denominator `den α` of a rational vector, the vertex set `V` of `conv s` and the degree of the
denominator `∏_{α ∈ V} (1 - λ^{den α})`, the behaviour of these under an integral translation, and
the rationality `F(P, λ) ∏_{α ∈ V} (1 - λ^{den α}) = N(λ)` with `deg N < deg D` for a rational
polytope `P ≥ 0`. The latter writes the monoid `E_P` as the monoid of `ℕ`-solutions of a linear
system with slack variables, so that `F(P, λ)` is the specialization of Lemma 4.5.17 and the
completely fundamental elements of `E_P` are described by Lemma 4.6.7.

## Main results

* `EnumerativeCombinatorics.exists_natDegree_lt_ehrhartSeries_mul_ehrhartDenominator_of_nonneg`:
  Theorem 4.6.8 (rationality) for `P = conv s` with `s ≥ 0`.
* `EnumerativeCombinatorics.ehrhartDenominator_image_add_intCast`: the denominator is unchanged by
  an integral translation of `s`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 1][stanley2012]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial Pointwise

variable {ι : Type*}

/-! ### Denominators of rational vectors -/

/-- If the denominator of `q` divides `m`, then `m q` is an integer. -/
theorem exists_intCast_eq_mul_of_den_dvd {q : ℚ} {m : ℕ} (h : q.den ∣ m) :
    ∃ z : ℤ, (z : ℚ) = m * q := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨c * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

/-- The denominator of each coordinate of `a` divides `den a`. -/
theorem den_dvd_vecDen [Fintype ι] (a : ι → ℚ) (j : ι) : (a j).den ∣ vecDen a :=
  Finset.dvd_lcm (Finset.mem_univ j)

/-- The denominator `den a` of a rational vector is positive. -/
theorem vecDen_pos [Fintype ι] (a : ι → ℚ) : 0 < vecDen a := by
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [vecDen, Finset.lcm_eq_zero_iff] at h
  obtain ⟨j, -, hj⟩ := h
  exact (a j).den_nz hj

/-- For `a ≥ 0`, the vector `(den a) a` lies in `ℕ^ι`. -/
theorem exists_natCast_eq_vecDen_mul [Fintype ι] {a : ι → ℚ} (ha : ∀ j, 0 ≤ a j) :
    ∃ c : ι → ℕ, ∀ j, (c j : ℚ) = vecDen a * a j := by
  choose c hc using fun j => exists_intCast_eq_mul_of_den_dvd (den_dvd_vecDen a j)
  refine ⟨fun j => (c j).toNat, fun j => ?_⟩
  have hz0 : (0 : ℚ) ≤ c j := hc j ▸ mul_nonneg (Nat.cast_nonneg _) (ha j)
  rw [← hc j]
  exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hz0)

/-- Adding an integral vector does not change the denominator of a rational vector. -/
theorem vecDen_add_intCast [Fintype ι] (a : ι → ℚ) (γ : ι → ℤ) :
    vecDen (a + fun j => (γ j : ℚ)) = vecDen a := by
  simp [vecDen, Rat.add_intCast_den]

/-! ### Vertices and the Ehrhart denominator -/

/-- The coordinatewise cast `ℚ^ι → ℝ^ι` is injective. -/
theorem ratVec_injective : Function.Injective (ratVec : (ι → ℚ) → ι → ℝ) :=
  fun _ _ h => funext fun j => Rat.cast_injective (congrFun h j)

/-- A rational vector is a vertex of `conv s` if and only if it lies in `s` and is an extreme
point of `conv s`. -/
theorem mem_polytopeVertices {s : Finset (ι → ℚ)} {a : ι → ℚ} :
    a ∈ polytopeVertices s ↔
      a ∈ s ∧ ratVec a ∈ (convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))).extremePoints ℝ := by
  classical
  unfold polytopeVertices
  exact Finset.mem_filter

/-- The convex hull of a nonempty finite set of rational vectors has a vertex. -/
theorem polytopeVertices_nonempty {s : Finset (ι → ℚ)} (hs : s.Nonempty) :
    (polytopeVertices s).Nonempty := by
  have hc : IsCompact (convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))) :=
    (s.finite_toSet.image ratVec).isCompact_convexHull ℝ
  have hne : (convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))).Nonempty :=
    (hs.to_set.image _).mono (subset_convexHull ℝ _)
  obtain ⟨e, he⟩ := hc.extremePoints_nonempty hne
  obtain ⟨a, ha, rfl⟩ := extremePoints_subset_of_eq_convexHull rfl he
  exact ⟨a, mem_polytopeVertices.2 ⟨ha, he⟩⟩

/-- For `n > 0`, the polynomial `1 - X ^ n` has degree `n`. -/
theorem natDegree_one_sub_X_pow_of_pos {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 0 < n) : ((1 : R[X]) - X ^ n).natDegree = n := by
  rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp [hn]

/-- For `n > 0`, the polynomial `1 - X ^ n` is nonzero. -/
theorem one_sub_X_pow_ne_zero_of_pos {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 0 < n) : ((1 : R[X]) - X ^ n) ≠ 0 :=
  ne_zero_of_natDegree_gt (natDegree_one_sub_X_pow_of_pos (R := R) hn ▸ hn)

/-- The Ehrhart denominator `∏_{α ∈ V} (1 - λ^{den α})` is nonzero. -/
theorem ehrhartDenominator_ne_zero [Fintype ι] (s : Finset (ι → ℚ)) :
    ehrhartDenominator s ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun a _ => one_sub_X_pow_ne_zero_of_pos (vecDen_pos a)

/-- The degree of the Ehrhart denominator is `∑_{α ∈ V} den α`. -/
theorem natDegree_ehrhartDenominator [Fintype ι] (s : Finset (ι → ℚ)) :
    (ehrhartDenominator s).natDegree = ∑ a ∈ polytopeVertices s, vecDen a := by
  unfold ehrhartDenominator
  rw [natDegree_prod _ _ fun a _ => one_sub_X_pow_ne_zero_of_pos (vecDen_pos a)]
  exact Finset.sum_congr rfl fun a _ => natDegree_one_sub_X_pow_of_pos (vecDen_pos a)

/-- For nonempty `s`, the Ehrhart denominator has positive degree. -/
theorem natDegree_ehrhartDenominator_pos [Fintype ι] {s : Finset (ι → ℚ)} (hs : s.Nonempty) :
    0 < (ehrhartDenominator s).natDegree := by
  rw [natDegree_ehrhartDenominator]
  exact Finset.sum_pos (fun a _ => vecDen_pos a) (polytopeVertices_nonempty hs)

/-- The constant coefficient of the Ehrhart denominator is `1`. -/
theorem coeff_zero_ehrhartDenominator [Fintype ι] (s : Finset (ι → ℚ)) :
    (ehrhartDenominator s).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, ehrhartDenominator, eval_prod]
  exact Finset.prod_eq_one fun a _ => by simp [(vecDen_pos a).ne']

/-! ### Integral translations -/

/-- Translating `x` and `A` by the same vector preserves extremality. -/
theorem add_mem_extremePoints_vadd_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (v x : E)
    (A : Set E) : v + x ∈ (v +ᵥ A).extremePoints ℝ ↔ x ∈ A.extremePoints ℝ := by
  have key : ∀ (v x : E) (A : Set E), x ∈ A.extremePoints ℝ →
      v + x ∈ (v +ᵥ A).extremePoints ℝ := by
    intro v x A h
    refine ⟨Set.vadd_mem_vadd_set h.1, ?_⟩
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hseg
    simp only [vadd_eq_add] at hseg ⊢
    rw [mem_openSegment_translate] at hseg
    rw [h.2 hy₁ hy₂ hseg]
  refine ⟨fun h => ?_, key v x A⟩
  have := key (-v) _ _ h
  rwa [neg_add_cancel_left, neg_vadd_vadd] at this

/-- For integral `γ`, the real point of `a + γ` is the translate of the real point of `a` by
`γ`. -/
theorem ratVec_add_intCast (a : ι → ℚ) (γ : ι → ℤ) :
    ratVec (a + fun j => (γ j : ℚ)) = intVec γ + ratVec a := by
  funext j
  simp [ratVec, intVec, add_comm]

/-- Translating `s` by an integral vector `γ` translates its set of real points by `γ`. -/
theorem image_ratVec_image_add_intCast [DecidableEq (ι → ℚ)] (s : Finset (ι → ℚ))
    (γ : ι → ℤ) :
    ratVec '' ((s.image (· + fun j => (γ j : ℚ)) : Finset (ι → ℚ)) : Set (ι → ℚ)) =
      intVec γ +ᵥ ratVec '' (s : Set (ι → ℚ)) := by
  rw [Finset.coe_image, Set.image_image, ← Set.image_vadd, Set.image_image]
  simp only [ratVec_add_intCast, vadd_eq_add]

/-- Translating `s` by an integral vector `γ` translates `conv s` by `γ`. -/
theorem convexHull_image_add_intCast [DecidableEq (ι → ℚ)] (s : Finset (ι → ℚ))
    (γ : ι → ℤ) :
    convexHull ℝ (ratVec '' ((s.image (· + fun j => (γ j : ℚ)) : Finset (ι → ℚ)) :
        Set (ι → ℚ))) =
      intVec γ +ᵥ convexHull ℝ (ratVec '' (s : Set (ι → ℚ))) := by
  rw [image_ratVec_image_add_intCast, convexHull_vadd]

/-- The vertices of the translate of `conv s` by an integral vector `γ` are the translates by `γ`
of the vertices of `conv s`. -/
theorem polytopeVertices_image_add_intCast [DecidableEq (ι → ℚ)]
    (s : Finset (ι → ℚ)) (γ : ι → ℤ) :
    polytopeVertices (s.image (· + fun j => (γ j : ℚ))) =
      (polytopeVertices s).image (· + fun j => (γ j : ℚ)) := by
  ext b
  simp only [mem_polytopeVertices, Finset.mem_image, convexHull_image_add_intCast]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hext⟩
    rw [ratVec_add_intCast, add_mem_extremePoints_vadd_iff] at hext
    exact ⟨a, ⟨ha, hext⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hext⟩, rfl⟩
    rw [ratVec_add_intCast, add_mem_extremePoints_vadd_iff]
    exact ⟨⟨a, ha, rfl⟩, hext⟩

/-- The Ehrhart denominator is unchanged by an integral translation of `s`. -/
theorem ehrhartDenominator_image_add_intCast [Fintype ι] [DecidableEq (ι → ℚ)]
    (s : Finset (ι → ℚ)) (γ : ι → ℤ) :
    ehrhartDenominator (s.image (· + fun j => (γ j : ℚ))) = ehrhartDenominator s := by
  unfold ehrhartDenominator
  rw [polytopeVertices_image_add_intCast, Finset.prod_image fun _ _ _ _ h => add_right_cancel h]
  simp only [vecDen_add_intCast]

/-- The Ehrhart series of `P` is unchanged by an integral translation of `P`. -/
theorem ehrhartSeries_intVec_vadd (γ : ι → ℤ) (P : Set (ι → ℝ)) :
    ehrhartSeries (intVec γ +ᵥ P) = ehrhartSeries P := by
  ext n
  simp [ehrhartSeries, ehrhartCount_intVec_vadd]

/-- Every finite set of rational vectors becomes nonnegative after an integral translation. -/
theorem exists_forall_nonneg_add_intCast {s : Finset (ι → ℚ)} (hs : s.Nonempty) :
    ∃ γ : ι → ℤ, ∀ a ∈ s, ∀ j, 0 ≤ (a + fun j => (γ j : ℚ)) j := by
  refine ⟨fun j => ⌈-(s.inf' hs fun a => a j)⌉, fun a ha j => ?_⟩
  have h₁ := Int.le_ceil (-(s.inf' hs fun a => a j))
  have h₂ := Finset.inf'_le (fun a => a j) ha
  simp only [Pi.add_apply]
  linarith

/-! ### Completely fundamental elements under a bijection -/

/-- An additive map that is a bijection from a submonoid `S` onto `E'` matches the completely
fundamental elements of `S` with those of `E'`. -/
theorem isCompletelyFundamental_iff_of_bijOn {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M']
    (f : M →+ M') (S : AddSubmonoid M) {E' : Set M'} (hf : Set.BijOn f S E') {β : M}
    (hβ : β ∈ S) :
    IsCompletelyFundamental (S : Set M) β ↔ IsCompletelyFundamental E' (f β) := by
  constructor
  · rintro ⟨-, hne, h⟩
    refine ⟨hf.mapsTo hβ, fun h0 => hne (hf.injOn hβ S.zero_mem (by rw [h0, map_zero])), ?_⟩
    intro n hn x hx x' hx' hsum
    obtain ⟨α, hα, rfl⟩ := hf.surjOn hx
    obtain ⟨α', hα', rfl⟩ := hf.surjOn hx'
    obtain ⟨i, hi, h₁, h₂⟩ := h n hn α hα α' hα'
      (hf.injOn (S.nsmul_mem hβ n) (S.add_mem hα hα') (by rw [map_nsmul, map_add, hsum]))
    exact ⟨i, hi, by rw [h₁, map_nsmul], by rw [h₂, map_nsmul]⟩
  · rintro ⟨-, hne, h⟩
    refine ⟨hβ, fun h0 => hne (by rw [h0, map_zero]), ?_⟩
    intro n hn α hα α' hα' hsum
    obtain ⟨i, hi, h₁, h₂⟩ := h n hn (f α) (hf.mapsTo hα) (f α') (hf.mapsTo hα')
      (by rw [← map_nsmul, hsum, map_add])
    exact ⟨i, hi, hf.injOn hα (S.nsmul_mem hβ i) (by rw [h₁, map_nsmul]),
      hf.injOn hα' (S.nsmul_mem hβ _) (by rw [h₂, map_nsmul])⟩

/-! ### The monoid `E_P` as the solutions of a system with slack variables -/

section Slack

variable {μ : Type*}

/-- The projection `(γ, t, w) ↦ (γ, t)` from `ℕ^{(ι ⊔ {t}) ⊔ μ}`, the variables of the system
for `E_P` with slack variables `w`, onto `ℕ^ι × ℕ`. -/
def slackProj (ι μ : Type*) : ((ι ⊕ Unit) ⊕ μ → ℕ) →+ (ι → ℕ) × ℕ where
  toFun β := (fun j => β (Sum.inl (Sum.inl j)), β (Sum.inl (Sum.inr ())))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `slackProj ι μ β` is the pair of the `ι`-coordinates and the `t`-coordinate of `β`. -/
@[simp]
theorem slackProj_apply (β : (ι ⊕ Unit) ⊕ μ → ℕ) :
    slackProj ι μ β = (fun j => β (Sum.inl (Sum.inl j)), β (Sum.inl (Sum.inr ()))) :=
  rfl

/-- The weight `e_t` selecting the coordinate `t` of `ℕ^{(ι ⊔ {t}) ⊔ μ}`. -/
def slackWeight (ι μ : Type*) : (ι ⊕ Unit) ⊕ μ → ℕ :=
  Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 0

/-- The weight `e_t` applied to `β` is the `t`-coordinate of `β`. -/
theorem sum_slackWeight_mul [Fintype ι] [Fintype μ] (β : (ι ⊕ Unit) ⊕ μ → ℕ) :
    ∑ i, slackWeight ι μ i * β i = β (Sum.inl (Sum.inr ())) := by
  simp [slackWeight, Fintype.sum_sum_type]

/-- The weight `e_t` applied to `β` is the `t`-coordinate of `β`, computed in `ℤ`. -/
theorem sum_slackWeight_intCast_mul [Fintype ι] [Fintype μ] (β : (ι ⊕ Unit) ⊕ μ → ℕ) :
    ∑ i, (slackWeight ι μ i : ℤ) * (β i : ℤ) = β (Sum.inl (Sum.inr ())) := by
  exact_mod_cast sum_slackWeight_mul β

/-- The monoid `E_P` of `P = {α : α · δᵢ ≤ aᵢ}` is the image of the monoid of `ℕ`-solutions of an
integer system with one slack variable for each inequality. -/
theorem exists_bijOn_slackProj_solMonoid [Fintype ι] {k : ℕ} (δ : Fin k → ι → ℚ)
    (a : Fin k → ℚ) :
    ∃ Φ : Matrix (Fin 0 ⊕ Fin k) ((ι ⊕ Unit) ⊕ Fin k) ℤ,
      Set.BijOn (slackProj ι (Fin k)) (solMonoid Φ : Set _) (ehrhartMonoid δ a) := by
  set L : ℕ := ∏ i, ((a i).den * ∏ j, (δ i j).den) with hL
  have hLpos : 0 < L := Finset.prod_pos fun i _ =>
    Nat.mul_pos (a i).den_pos (Finset.prod_pos fun j _ => (δ i j).den_pos)
  have hLa : ∀ i, (a i).den ∣ L := fun i =>
    (Dvd.intro _ rfl).trans (Finset.dvd_prod_of_mem _ (mem_univ i))
  have hLδ : ∀ i j, (δ i j).den ∣ L := fun i j =>
    ((Finset.dvd_prod_of_mem (fun j => (δ i j).den) (mem_univ j)).trans
      (Dvd.intro_left _ rfl)).trans
      (Finset.dvd_prod_of_mem (fun i => (a i).den * ∏ j, (δ i j).den) (mem_univ i))
  choose za hza using fun i => exists_intCast_eq_mul_of_den_dvd (hLa i)
  choose zδ hzδ using fun i j => exists_intCast_eq_mul_of_den_dvd (hLδ i j)
  let Φ₀ : Matrix (Fin 0) (ι ⊕ Unit) ℤ := 0
  let Ψ : Matrix (Fin k) (ι ⊕ Unit) ℤ :=
    Matrix.of fun i => Sum.elim (fun j => -zδ i j) fun _ => za i
  have hineq : ∀ b : ι ⊕ Unit → ℕ, b ∈ ineqSolSet Φ₀ Ψ ↔
      ((fun j => b (Sum.inl j)), b (Sum.inr ())) ∈ ehrhartMonoid δ a := by
    intro b
    have h0 : Φ₀.mulVec (fun i => (b i : ℤ)) = 0 := funext fun i => i.elim0
    simp only [ineqSolSet, ehrhartMonoid, Set.mem_ofPred_eq, h0, true_and]
    refine forall_congr' fun i => ?_
    have : ((Ψ.mulVec (fun x => (b x : ℤ)) i : ℤ) : ℚ) =
        L * (a i * b (Sum.inr ()) - ∑ j, (b (Sum.inl j) : ℚ) * δ i j) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Ψ, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, Fintype.univ_unit, Finset.sum_singleton]
      push_cast
      simp only [hza, hzδ, mul_sub, Finset.mul_sum]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    rw [show (0 ≤ Ψ.mulVec (fun i => (b i : ℤ)) i) ↔
        (0 : ℚ) ≤ ((Ψ.mulVec (fun i => (b i : ℤ)) i : ℤ) : ℚ) by norm_cast, this,
      mul_nonneg_iff_of_pos_left (by exact_mod_cast hLpos), sub_nonneg]
  have hσ : Set.BijOn (fun b : ι ⊕ Unit → ℕ => ((fun j => b (Sum.inl j)), b (Sum.inr ())))
      (ineqSolSet Φ₀ Ψ) (ehrhartMonoid δ a) := by
    refine ⟨fun b hb => (hineq b).1 hb, fun b _ b' _ h => ?_,
      fun x hx => ⟨Sum.elim x.1 fun _ => x.2, (hineq _).2 hx, rfl⟩⟩
    simp only [Prod.mk.injEq] at h
    funext y
    rcases y with j | u
    · exact congrFun h.1 j
    · exact h.2
  exact ⟨slackMatrix Φ₀ Ψ, (hσ.comp (bijOn_solMonoid_slackMatrix Φ₀ Ψ)).congr fun _ _ => rfl⟩

variable [Fintype ι] [Fintype μ] {κ : Type*} {k : ℕ} {δ : Fin k → ι → ℚ}
  {a : Fin k → ℚ} {P : Set (ι → ℝ)} {Φ : Matrix κ ((ι ⊕ Unit) ⊕ μ) ℤ}

/-- On the solutions with `t`-coordinate `r`, the projection to the `ι`-coordinates is
injective. -/
theorem injOn_slackLevel (hbij : Set.BijOn (slackProj ι μ) (solMonoid Φ : Set _)
      (ehrhartMonoid δ a)) (r : ℕ) :
    Set.InjOn (fun β j => (β (Sum.inl (Sum.inl j)) : ℤ))
      {β | β ∈ solMonoid Φ ∧ β (Sum.inl (Sum.inr ())) = r} := by
  rintro β ⟨hβ, hβt⟩ β' ⟨hβ', hβt'⟩ h
  refine hbij.injOn hβ hβ' ?_
  rw [slackProj_apply, slackProj_apply, hβt, hβt', Prod.mk.injEq]
  refine ⟨funext fun j => ?_, rfl⟩
  have := congrFun h j
  simp only at this
  exact_mod_cast this

/-- A solution with `t`-coordinate `r` gives a lattice point of `rP`. -/
theorem intVec_mem_smul_of_mem_solMonoid (hPδ : P = hPolyhedron δ a) (hne : P.Nonempty)
    (hb : Bornology.IsBounded P)
    (hbij : Set.BijOn (slackProj ι μ) (solMonoid Φ : Set _) (ehrhartMonoid δ a))
    {β : (ι ⊕ Unit) ⊕ μ → ℕ} (hβ : β ∈ solMonoid Φ) {r : ℕ}
    (hβt : β (Sum.inl (Sum.inr ())) = r) :
    intVec (fun j => (β (Sum.inl (Sum.inl j)) : ℤ)) ∈ (r : ℝ) • P := by
  have hx := hbij.mapsTo hβ
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : slackProj ι μ β = 0 := by
      by_contra h0
      have := ((mem_ehrhartMonoid_iff hPδ hne hb h0).1 hx).1
      rw [slackProj_apply] at this
      exact absurd hβt this.ne'
    rw [Nat.cast_zero, Set.zero_smul_set hne, Set.mem_zero]
    funext j
    have := congrFun (congrArg Prod.fst h0) j
    simp only [slackProj_apply, Prod.fst_zero, Pi.zero_apply] at this
    simp [intVec, this]
  · have hx0 : slackProj ι μ β ≠ 0 := fun h0 => by
      have := congrArg Prod.snd h0
      simp only [slackProj_apply, Prod.snd_zero] at this
      omega
    have hp := ((mem_ehrhartMonoid_iff hPδ hne hb hx0).1 hx).2
    refine Set.mem_smul_set.2 ⟨_, hp, funext fun j => ?_⟩
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [slackProj_apply, hβt, Pi.smul_apply, smul_eq_mul, intVec, Int.cast_natCast]
    field_simp

/-- A lattice point of `rP` comes from a solution with `t`-coordinate `r`. -/
theorem exists_mem_solMonoid_of_intVec_mem_smul (hPδ : P = hPolyhedron δ a) (hne : P.Nonempty)
    (hb : Bornology.IsBounded P) (hnonneg : ∀ α ∈ P, ∀ j, 0 ≤ α j)
    (hbij : Set.BijOn (slackProj ι μ) (solMonoid Φ : Set _) (ehrhartMonoid δ a)) {r : ℕ}
    {z : ι → ℤ} (hz : intVec z ∈ (r : ℝ) • P) :
    ∃ β : (ι ⊕ Unit) ⊕ μ → ℕ, (β ∈ solMonoid Φ ∧ β (Sum.inl (Sum.inr ())) = r) ∧
      (fun j => (β (Sum.inl (Sum.inl j)) : ℤ)) = z := by
  obtain ⟨p, hp, hpz⟩ := Set.mem_smul_set.1 hz
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨0, ⟨(solMonoid Φ).zero_mem, rfl⟩, funext fun j => ?_⟩
    have := congrFun hpz j
    simp only [Nat.cast_zero, zero_smul, Pi.zero_apply, intVec] at this
    simp only [Pi.zero_apply, Nat.cast_zero]
    exact_mod_cast this
  have hpz' : ∀ j, (r : ℝ) * p j = z j := fun j => congrFun hpz j
  have hz0 : ∀ j, 0 ≤ z j := fun j => by
    have : (0 : ℝ) ≤ z j := hpz' j ▸ mul_nonneg (Nat.cast_nonneg _) (hnonneg p hp j)
    exact_mod_cast this
  have hx0 : ((fun j => (z j).toNat, r) : (ι → ℕ) × ℕ) ≠ 0 := fun h => by
    have := congrArg Prod.snd h
    simp only [Prod.snd_zero] at this
    omega
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hxp : (fun j => (((z j).toNat : ℕ) : ℝ) / (r : ℕ)) = p := funext fun j => by
    have h1 : (((z j).toNat : ℕ) : ℝ) = (z j : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hz0 j)
    rw [h1, ← hpz' j]
    field_simp
  obtain ⟨β, hβ, hβx⟩ :=
    hbij.surjOn ((mem_ehrhartMonoid_iff hPδ hne hb hx0).2 ⟨hr, hxp ▸ hp⟩)
  refine ⟨β, ⟨hβ, congrArg Prod.snd hβx⟩, funext fun j => ?_⟩
  have := congrFun (congrArg Prod.fst hβx) j
  simp only [slackProj_apply] at this
  simp only [this, Int.toNat_of_nonneg (hz0 j)]

/-- The elements of `E` at level `r` match the lattice points of `rP`. -/
theorem image_slackLevel_eq_latticePoints (hPδ : P = hPolyhedron δ a) (hne : P.Nonempty)
    (hb : Bornology.IsBounded P) (hnonneg : ∀ α ∈ P, ∀ j, 0 ≤ α j)
    (hbij : Set.BijOn (slackProj ι μ) (solMonoid Φ : Set _) (ehrhartMonoid δ a)) (r : ℕ) :
    (fun β j => (β (Sum.inl (Sum.inl j)) : ℤ)) ''
        {β | β ∈ solMonoid Φ ∧ β (Sum.inl (Sum.inr ())) = r} =
      latticePoints ((r : ℝ) • P) := by
  ext z
  refine ⟨?_, exists_mem_solMonoid_of_intVec_mem_smul hPδ hne hb hnonneg hbij⟩
  rintro ⟨β, ⟨hβ, hβt⟩, rfl⟩
  exact intVec_mem_smul_of_mem_solMonoid hPδ hne hb hbij hβ hβt

/-- The level counts of the slack system are the counts `i(P, r)`. -/
theorem levelCount_slackWeight_eq_ehrhartCount (hPδ : P = hPolyhedron δ a) (hne : P.Nonempty)
    (hb : Bornology.IsBounded P) (hnonneg : ∀ α ∈ P, ∀ j, 0 ≤ α j)
    (hbij : Set.BijOn (slackProj ι μ) (solMonoid Φ : Set _) (ehrhartMonoid δ a)) (r : ℕ) :
    {β | β ∈ solMonoid Φ ∧ ∑ i, (slackWeight ι μ i : ℤ) * (β i : ℤ) = r}.Finite ∧
      levelCount Φ (fun i => (slackWeight ι μ i : ℤ)) r = ehrhartCount P r := by
  have hlevel : {β | β ∈ solMonoid Φ ∧ ∑ i, (slackWeight ι μ i : ℤ) * (β i : ℤ) = r} =
      {β | β ∈ solMonoid Φ ∧ β (Sum.inl (Sum.inr ())) = r} := by
    ext β
    simp only [Set.mem_ofPred_eq, sum_slackWeight_intCast_mul, Nat.cast_inj]
  have himage := image_slackLevel_eq_latticePoints hPδ hne hb hnonneg hbij r
  refine ⟨?_, ?_⟩
  · rw [hlevel]
    exact Set.Finite.of_finite_image (himage.symm ▸ finite_latticePoints_smul hb r)
      (injOn_slackLevel hbij r)
  · change ({β | β ∈ solMonoid Φ ∧ ∑ i, (slackWeight ι μ i : ℤ) * (β i : ℤ) = r}).ncard = _
    rw [hlevel, ehrhartCount, ← himage, (injOn_slackLevel hbij r).ncard_image]

/-- A completely fundamental element `β` of the slack system has `β_t > 0`, `β_γ / β_t` is a
vertex of `P`, and `β_t` is the denominator of that vertex (Lemma 4.6.7). -/
theorem pos_and_ratVec_mem_extremePoints_of_mem_cfSet (hPδ : P = hPolyhedron δ a)
    (hne : P.Nonempty) (hb : Bornology.IsBounded P) (hnonneg : ∀ α ∈ P, ∀ j, 0 ≤ α j)
    (hbij : Set.BijOn (slackProj ι μ) (solMonoid Φ : Set _) (ehrhartMonoid δ a))
    {β : (ι ⊕ Unit) ⊕ μ → ℕ} (hβ : β ∈ cfSet (solMonoid Φ : Set ((ι ⊕ Unit) ⊕ μ → ℕ))) :
    0 < β (Sum.inl (Sum.inr ())) ∧
      ratVec (fun j => (β (Sum.inl (Sum.inl j)) : ℚ) / β (Sum.inl (Sum.inr ()))) ∈
        P.extremePoints ℝ ∧
      β (Sum.inl (Sum.inr ())) =
        vecDen fun j => (β (Sum.inl (Sum.inl j)) : ℚ) / β (Sum.inl (Sum.inr ())) := by
  have hcf := isCompletelyFundamental_ehrhartMonoid_iff hPδ hne hb hnonneg
  have h := (hcf _).1
    ((isCompletelyFundamental_iff_of_bijOn (slackProj ι μ) (solMonoid Φ) hbij hβ.1).1 hβ)
  simp only [slackProj_apply] at h
  refine ⟨h.1, ?_, h.2.2⟩
  convert h.2.1 using 1
  funext j
  simp [ratVec]

/-- Every vertex of `P = conv s` is `β_γ / β_t` for a completely fundamental element `β` of the
slack system. -/
theorem surjOn_cfSet_slack_polytopeVertices {s : Finset (ι → ℚ)} (hs0 : ∀ a ∈ s, ∀ j, 0 ≤ a j)
    (hP : P = convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))) (hPδ : P = hPolyhedron δ a)
    (hne : P.Nonempty) (hb : Bornology.IsBounded P) (hnonneg : ∀ α ∈ P, ∀ j, 0 ≤ α j)
    (hbij : Set.BijOn (slackProj ι μ) (solMonoid Φ : Set _) (ehrhartMonoid δ a)) :
    Set.SurjOn (fun (β : (ι ⊕ Unit) ⊕ μ → ℕ) j =>
          (β (Sum.inl (Sum.inl j)) : ℚ) / β (Sum.inl (Sum.inr ())))
        (cfSet (solMonoid Φ : Set ((ι ⊕ Unit) ⊕ μ → ℕ))) (polytopeVertices s : Set (ι → ℚ)) := by
  intro v hv
  have hcf := isCompletelyFundamental_ehrhartMonoid_iff hPδ hne hb hnonneg
  obtain ⟨hvs, hvext⟩ := mem_polytopeVertices.1 (Finset.mem_coe.1 hv)
  obtain ⟨c, hc⟩ := exists_natCast_eq_vecDen_mul (hs0 v hvs)
  have hq : (vecDen v : ℚ) ≠ 0 := by exact_mod_cast (vecDen_pos v).ne'
  have hcv : (fun j => (c j : ℚ) / (vecDen v : ℕ)) = v := funext fun j => by
    rw [hc j]
    field_simp
  have hxcf : IsCompletelyFundamental (ehrhartMonoid δ a) (c, vecDen v) := by
    refine (hcf _).2 ⟨vecDen_pos v, ?_, (congrArg vecDen hcv).symm⟩
    have : (fun j => ((c j : ℕ) : ℝ) / ((vecDen v : ℕ) : ℝ)) = ratVec v := funext fun j => by
      simp only [ratVec]
      rw [← congrFun hcv j]
      push_cast
      rfl
    simp only
    rw [this, hP]
    exact hvext
  obtain ⟨β, hβ, hβx⟩ := hbij.surjOn hxcf.1
  refine ⟨β, (isCompletelyFundamental_iff_of_bijOn (slackProj ι μ) (solMonoid Φ) hbij hβ).2
    (hβx ▸ hxcf), ?_⟩
  rw [slackProj_apply, Prod.mk.injEq] at hβx
  have h₁ : ∀ j, β (Sum.inl (Sum.inl j)) = c j := fun j => congrFun hβx.1 j
  rw [← hcv]
  funext j
  simp only [h₁, hβx.2]

/-- The completely fundamental elements `β` of the slack system match the vertices `β_γ / β_t` of
`P = conv s`, and `β_t` is the denominator of that vertex (Lemma 4.6.7). -/
theorem bijOn_cfSet_slack_polytopeVertices {s : Finset (ι → ℚ)} (hs0 : ∀ a ∈ s, ∀ j, 0 ≤ a j)
    (hP : P = convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))) (hPδ : P = hPolyhedron δ a)
    (hne : P.Nonempty) (hb : Bornology.IsBounded P) (hnonneg : ∀ α ∈ P, ∀ j, 0 ≤ α j)
    (hbij : Set.BijOn (slackProj ι μ) (solMonoid Φ : Set _) (ehrhartMonoid δ a)) :
    Set.BijOn (fun (β : (ι ⊕ Unit) ⊕ μ → ℕ) j =>
          (β (Sum.inl (Sum.inl j)) : ℚ) / β (Sum.inl (Sum.inr ())))
        (cfSet (solMonoid Φ : Set ((ι ⊕ Unit) ⊕ μ → ℕ))) (polytopeVertices s : Set (ι → ℚ)) ∧
      ∀ β ∈ cfSet (solMonoid Φ : Set ((ι ⊕ Unit) ⊕ μ → ℕ)), β (Sum.inl (Sum.inr ())) =
        vecDen fun j => (β (Sum.inl (Sum.inl j)) : ℚ) / β (Sum.inl (Sum.inr ())) := by
  have key := fun β (hβ : β ∈ cfSet (solMonoid Φ : Set ((ι ⊕ Unit) ⊕ μ → ℕ))) =>
    pos_and_ratVec_mem_extremePoints_of_mem_cfSet hPδ hne hb hnonneg hbij hβ
  refine ⟨⟨fun β hβ => ?_, fun β hβ β' hβ' he => ?_,
    surjOn_cfSet_slack_polytopeVertices hs0 hP hPδ hne hb hnonneg hbij⟩,
    fun β hβ => (key β hβ).2.2⟩
  · obtain ⟨-, hext, -⟩ := key β hβ
    rw [hP] at hext
    obtain ⟨b, hb, hbe⟩ := extremePoints_subset_of_eq_convexHull rfl hext
    refine Finset.mem_coe.2 (mem_polytopeVertices.2 ?_)
    simp only
    rw [← ratVec_injective hbe]
    exact ⟨hb, by rw [hbe]; exact hext⟩
  · have ht : β (Sum.inl (Sum.inr ())) = β' (Sum.inl (Sum.inr ())) := by
      rw [(key β hβ).2.2, (key β' hβ').2.2]
      exact congrArg vecDen he
    refine hbij.injOn hβ.1 hβ'.1 ?_
    rw [slackProj_apply, slackProj_apply, ht, Prod.mk.injEq]
    refine ⟨funext fun j => ?_, rfl⟩
    have := congrFun he j
    simp only at this
    rw [ht, div_left_inj' (by exact_mod_cast (key β' hβ').1.ne')] at this
    exact_mod_cast this

end Slack

/-! ### Rationality for a polytope in the nonnegative orthant -/

/-- If `s ≥ 0`, then every point of `conv s` is `≥ 0`. -/
theorem nonneg_of_mem_convexHull_ratVec {s : Finset (ι → ℚ)} (hs0 : ∀ a ∈ s, ∀ j, 0 ≤ a j) :
    ∀ α ∈ convexHull ℝ (ratVec '' (s : Set (ι → ℚ))), ∀ j, 0 ≤ α j := by
  have : convexHull ℝ (ratVec '' (s : Set (ι → ℚ))) ⊆ Set.Ici 0 := convexHull_min (by
    rintro _ ⟨b, hb, rfl⟩
    rw [Set.mem_Ici, Pi.le_def]
    exact fun j => Rat.cast_nonneg.2 (hs0 b hb j)) (convex_Ici 0)
  exact fun α hα => this hα

/-- **Theorem 4.6.8** (rationality) for `P = conv s` with `s ≥ 0`: `F(P, λ) D_s(λ) = N(λ)` with
`deg N < deg D_s`. -/
theorem exists_natDegree_lt_ehrhartSeries_mul_ehrhartDenominator_of_nonneg [Fintype ι]
    {s : Finset (ι → ℚ)} (hs : s.Nonempty) (hs0 : ∀ a ∈ s, ∀ j, 0 ≤ a j) {P : Set (ι → ℝ)}
    (hP : P = convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))) :
    ∃ N : ℚ[X], N.natDegree < (ehrhartDenominator s).natDegree ∧
      ehrhartSeries P * (ehrhartDenominator s : PowerSeries ℚ) = (N : PowerSeries ℚ) := by
  classical
  obtain ⟨k, δ, a, hPδ, hb⟩ := (isRationalPolytope_iff_exists_hPolyhedron P).1 ⟨s, hP⟩
  have hne : P.Nonempty := hP ▸ (hs.to_set.image _).mono (subset_convexHull ℝ _)
  have hnonneg : ∀ α ∈ P, ∀ j, 0 ≤ α j := fun α hα =>
    nonneg_of_mem_convexHull_ratVec hs0 α (hP ▸ hα)
  obtain ⟨Φ, hbij⟩ := exists_bijOn_slackProj_solMonoid δ a
  have hlev := levelCount_slackWeight_eq_ehrhartCount hPδ hne hb hnonneg hbij
  have hpos : ∃ r : ℕ, 0 < r ∧ 0 < levelCount Φ (fun i => (slackWeight ι (Fin k) i : ℤ)) r := by
    obtain ⟨a₀, ha₀⟩ := hs
    obtain ⟨c, hc⟩ := exists_natCast_eq_vecDen_mul (hs0 a₀ ha₀)
    refine ⟨vecDen a₀, vecDen_pos a₀, ?_⟩
    rw [(hlev _).2]
    refine (Set.ncard_pos (finite_latticePoints_smul hb _)).2 ⟨fun j => c j, ?_⟩
    change intVec (fun j => (c j : ℤ)) ∈ ((vecDen a₀ : ℕ) : ℝ) • P
    refine Set.mem_smul_set.2
      ⟨ratVec a₀, hP ▸ subset_convexHull ℝ _ ⟨a₀, ha₀, rfl⟩, funext fun j => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ratVec, intVec, Int.cast_natCast]
    exact_mod_cast (hc j).symm
  obtain ⟨P₀, hdeg, heq⟩ := exists_levelGF_mul_eq_of_degree_lt (fun r => (hlev r).1) hpos
  obtain ⟨hcfb, hcft⟩ := bijOn_cfSet_slack_polytopeVertices hs0 hP hPδ hne hb hnonneg hbij
  have hD₀ : (∏ᶠ β ∈ cfSet (solMonoid Φ : Set ((ι ⊕ Unit) ⊕ Fin k → ℕ)),
      (1 - X ^ ∑ i, slackWeight ι (Fin k) i * β i) : ℤ[X]) =
        ∏ v ∈ polytopeVertices s, (1 - X ^ vecDen v) := by
    rw [← finprod_mem_coe_finset]
    exact finprod_mem_eq_of_bijOn _ hcfb fun β hβ => by rw [sum_slackWeight_mul, ← hcft β hβ]
  rw [hD₀] at hdeg heq
  have hF : PowerSeries.map (Int.castRingHom ℚ)
      (levelGF Φ fun i => (slackWeight ι (Fin k) i : ℤ)) = ehrhartSeries P := by
    ext n
    simp only [PowerSeries.coeff_map, levelGF, ehrhartSeries, PowerSeries.coeff_mk, (hlev n).2]
    split_ifs with hn
    · subst hn
      simp [ehrhartCount_zero hne]
    · simp
  have hDs : (∏ v ∈ polytopeVertices s, (1 - X ^ vecDen v) : ℤ[X]).map (Int.castRingHom ℚ) =
      ehrhartDenominator s := by
    simp [ehrhartDenominator, Polynomial.map_prod]
  refine ⟨P₀.map (Int.castRingHom ℚ), ?_, ?_⟩
  · have hlt : (P₀.map (Int.castRingHom ℚ)).degree < (ehrhartDenominator s).degree := by
      rw [← hDs, degree_map_eq_of_injective (RingHom.injective_int _),
        degree_map_eq_of_injective (RingHom.injective_int _)]
      exact hdeg
    by_cases hN : P₀.map (Int.castRingHom ℚ) = 0
    · rw [hN, natDegree_zero]
      exact natDegree_ehrhartDenominator_pos hs
    · exact natDegree_lt_natDegree hN hlt
  · rw [← hF, ← hDs, Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, ← map_mul, heq]

end EnumerativeCombinatorics
