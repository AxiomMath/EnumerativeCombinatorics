/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Rational polyhedra: Fourier–Motzkin elimination and the rational Minkowski–Weyl theorem

A subset of `ℝ^κ` cut out by finitely many linear inequalities with rational coefficients is a
*rational H-set*. We prove:

* Fourier–Motzkin elimination: the image of a rational H-set of `ℝ^{ν ⊕ μ}` under the restriction
  to the coordinates in `ν` is a rational H-set of `ℝ^ν`. One coordinate is eliminated at a time:
  the inequalities not involving it are kept, and every pair of inequalities in which it occurs
  with opposite signs is replaced by the positive combination that cancels it.
* A bounded rational H-set is the convex hull of finitely many rational points. By the
  Krein–Milman theorem it is the closed convex hull of its extreme points; every extreme point
  is the unique solution of the equations given by its tight inequalities, and such a solution
  is rational (it solves a nonsingular rational Gram system), so there are finitely many.
* Conversely the convex hull of finitely many rational points is a bounded rational H-set, by
  Fourier–Motzkin elimination of the barycentric weights.

## Main definitions

* `EnumerativeCombinatorics.IsRatHSet`: `S ⊆ ℝ^κ` is cut out by finitely many rational
  inequalities.

## Main results

* `EnumerativeCombinatorics.IsRatHSet.image_inl`: Fourier–Motzkin elimination.
* `EnumerativeCombinatorics.exists_finset_eq_convexHull_of_isBounded`: a bounded rational
  H-set is a rational polytope.
* `EnumerativeCombinatorics.isRatHSet_convexHull`: a rational polytope is a rational H-set.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 1][stanley2012], Section 4.6.2.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

universe u v

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- `S ⊆ ℝ^κ` is cut out by finitely many linear inequalities with rational coefficients. -/
def IsRatHSet (S : Set (κ → ℝ)) : Prop :=
  ∃ (k : ℕ) (c : Fin k → κ → ℚ) (b : Fin k → ℚ), S = hPolyhedron c b

/-- The polyhedron `hPolyhedron c b` cut out by rational inequalities is a rational H-set. -/
theorem isRatHSet_hPolyhedron {k : ℕ} (c : Fin k → κ → ℚ) (b : Fin k → ℚ) :
    IsRatHSet (hPolyhedron c b) := ⟨k, c, b, rfl⟩

/-- A family of rational inequalities indexed by any finite type cuts out a rational H-set. -/
theorem isRatHSet_of_fintype {I : Type*} [Finite I] (c : I → κ → ℚ) (b : I → ℚ) :
    IsRatHSet {x : κ → ℝ | ∀ i, ∑ j, x j * (c i j : ℝ) ≤ (b i : ℝ)} := by
  let _ := Fintype.ofFinite I
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => c (e.symm i), fun i => b (e.symm i), ?_⟩
  ext x
  simp only [hPolyhedron, Set.mem_ofPred_eq]
  exact ⟨fun h i => h _, fun h i => by simpa using h (e i)⟩

/-- The intersection of two rational H-sets is a rational H-set. -/
theorem IsRatHSet.inter {S T : Set (κ → ℝ)} (hS : IsRatHSet S) (hT : IsRatHSet T) :
    IsRatHSet (S ∩ T) := by
  obtain ⟨k, c, b, rfl⟩ := hS
  obtain ⟨k', c', b', rfl⟩ := hT
  convert isRatHSet_of_fintype (Sum.elim c c') (Sum.elim b b') using 1
  ext x
  simp [hPolyhedron, Sum.forall]

/-- Inequalities imposed only for the indices satisfying a condition. -/
theorem isRatHSet_setOf_forall_imp {I : Type*} [Finite I] (P : I → Prop) (c : I → κ → ℚ)
    (b : I → ℚ) :
    IsRatHSet {x : κ → ℝ | ∀ i, P i → ∑ j, x j * (c i j : ℝ) ≤ (b i : ℝ)} := by
  classical
  convert isRatHSet_of_fintype (fun i => if P i then c i else 0)
    (fun i => if P i then b i else 0) using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  by_cases h : P i <;> simp [h]

/-- A family of rational linear equations indexed by a finite type cuts out a rational H-set. -/
theorem isRatHSet_setOf_eq {I : Type*} [Finite I] (c : I → κ → ℚ) (b : I → ℚ) :
    IsRatHSet {x : κ → ℝ | ∀ i, ∑ j, x j * (c i j : ℝ) = (b i : ℝ)} := by
  convert (isRatHSet_of_fintype c b).inter (isRatHSet_of_fintype (-c) (-b)) using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Pi.neg_apply, Rat.cast_neg, mul_neg,
    sum_neg_distrib, neg_le_neg_iff]
  exact ⟨fun h => ⟨fun i => (h i).le, fun i => (h i).ge⟩, fun h i => le_antisymm (h.1 i) (h.2 i)⟩

/-- The preimage of a rational H-set of `ℝ^κ` under the coordinate permutation `y ↦ y ∘ e`
induced by `e : κ ≃ κ'` is a rational H-set of `ℝ^κ'`. -/
theorem IsRatHSet.preimage_comp_equiv {S : Set (κ → ℝ)} (hS : IsRatHSet S) (e : κ ≃ κ') :
    IsRatHSet ((fun y : κ' → ℝ => y ∘ e) ⁻¹' S) := by
  obtain ⟨k, c, b, rfl⟩ := hS
  refine ⟨k, fun i => c i ∘ e.symm, b, ?_⟩
  ext y
  simp only [hPolyhedron, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
  refine forall_congr' fun i => ?_
  have := e.sum_comp (fun j' => y j' * (c i (e.symm j') : ℝ))
  simp only [Equiv.symm_apply_apply] at this
  rw [this]

/-- The image of a rational H-set of `ℝ^κ` under the coordinate permutation `x ↦ x ∘ e`
induced by `e : κ' ≃ κ` is a rational H-set of `ℝ^κ'`. -/
theorem IsRatHSet.image_comp_equiv {S : Set (κ → ℝ)} (hS : IsRatHSet S) (e : κ' ≃ κ) :
    IsRatHSet ((fun x : κ → ℝ => x ∘ e) '' S) := by
  convert hS.preimage_comp_equiv e.symm using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [Function.comp_def] using hx
  · intro hy
    exact ⟨y ∘ e.symm, hy, by ext; simp⟩

/-- Given finitely many lower bounds `L q` (`Q q`) each below every upper bound `U p` (`P p`),
some real number lies between all of them. -/
theorem exists_forall_le_forall_ge {I : Type*} [Finite I] (P Q : I → Prop) (L U : I → ℝ)
    (h : ∀ p q, P p → Q q → L q ≤ U p) :
    ∃ t, (∀ q, Q q → L q ≤ t) ∧ ∀ p, P p → t ≤ U p := by
  classical
  let _ := Fintype.ofFinite I
  by_cases hs : (univ.filter Q).Nonempty
  · exact ⟨(univ.filter Q).sup' hs L, fun q hq => le_sup' L (by simpa using hq),
      fun p hp => sup'_le hs L fun q hq => h p q hp (by simpa using hq)⟩
  · refine ⟨-∑ p, |U p|, fun q hq => absurd ⟨q, by simpa using hq⟩ hs, fun p _ => ?_⟩
    have := single_le_sum (f := fun p => |U p|) (fun p _ => abs_nonneg _) (mem_univ p)
    linarith [neg_abs_le (U p)]

/-- Fourier–Motzkin elimination of one coordinate: forgetting the coordinate `none` of
`ℝ^{Option α}` maps rational H-sets to rational H-sets. -/
theorem IsRatHSet.image_some {α : Type*} [Fintype α] {S : Set (Option α → ℝ)}
    (hS : IsRatHSet S) : IsRatHSet ((fun x j => x (some j)) '' S) := by
  obtain ⟨k, c, b, rfl⟩ := hS
  set s : Fin k → (α → ℝ) → ℝ := fun i y => ∑ j, y j * (c i (some j) : ℝ)
  have key : ∀ (x : Option α → ℝ) i,
      ∑ j, x j * (c i j : ℝ) = x none * c i none + s i (fun j => x (some j)) := by
    intro x i
    simp [s, Fintype.sum_option]
  have hcomb : ∀ (y : α → ℝ) (p q : Fin k),
      ∑ j, y j * ((c p none * c q (some j) - c q none * c p (some j) : ℚ) : ℝ) =
        c p none * s q y - c q none * s p y := by
    intro y p q
    simp only [s, Rat.cast_sub, Rat.cast_mul, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1 <;> exact sum_congr rfl fun j _ => by ring
  have hH : (fun x j => x (some j)) '' hPolyhedron c b =
      {y : α → ℝ | ∀ i, c i none = 0 → ∑ j, y j * (c i (some j) : ℝ) ≤ (b i : ℝ)} ∩
      {y : α → ℝ | ∀ pq : Fin k × Fin k, (0 < c pq.1 none ∧ c pq.2 none < 0) →
        ∑ j, y j * ((c pq.1 none * c pq.2 (some j) - c pq.2 none * c pq.1 (some j) : ℚ) : ℝ) ≤
          ((c pq.1 none * b pq.2 - c pq.2 none * b pq.1 : ℚ) : ℝ)} := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.forall, hcomb]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [hPolyhedron, Set.mem_ofPred_eq, key] at hx
      refine ⟨fun i hi => ?_, fun p q ⟨hp, hq⟩ => ?_⟩
      · simpa [hi, s] using hx i
      · have hp' : (0 : ℝ) < c p none := by exact_mod_cast hp
        have hq' : (c q none : ℝ) < 0 := by exact_mod_cast hq
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left (hx q) hp'.le,
          mul_le_mul_of_nonneg_left (hx p) (neg_nonneg.2 hq'.le)]
    · rintro ⟨h0, h2⟩
      obtain ⟨t, ht1, ht2⟩ := exists_forall_le_forall_ge (fun p => 0 < c p none)
        (fun q => c q none < 0) (fun q => (b q - s q y) / c q none)
        (fun p => (b p - s p y) / c p none) (by
          intro p q hp hq
          have hp' : (0 : ℝ) < c p none := by exact_mod_cast hp
          have hq' : (c q none : ℝ) < 0 := by exact_mod_cast hq
          have := h2 p q ⟨hp, hq⟩
          push_cast at this
          have e1 : b q - s q y = (b q - s q y) / c q none * c q none :=
            (div_mul_cancel₀ _ hq'.ne).symm
          have e2 : b p - s p y = (b p - s p y) / c p none * c p none :=
            (div_mul_cancel₀ _ hp'.ne').symm
          nlinarith [mul_pos hp' (neg_pos.2 hq')])
      refine ⟨fun o => o.elim t y, ?_, rfl⟩
      intro i
      rw [key]
      change t * (c i none : ℝ) + s i y ≤ b i
      rcases lt_trichotomy (c i none) 0 with h | h | h
      · have h' : (c i none : ℝ) < 0 := by exact_mod_cast h
        linarith [(div_le_iff_of_neg h').1 (ht1 i h)]
      · simpa [h, s] using h0 i h
      · have h' : (0 : ℝ) < c i none := by exact_mod_cast h
        linarith [(le_div_iff₀ h').1 (ht2 i h)]
  rw [hH]
  exact (isRatHSet_setOf_forall_imp _ _ _).inter (isRatHSet_setOf_forall_imp
    (fun pq : Fin k × Fin k => 0 < c pq.1 none ∧ c pq.2 none < 0)
    (fun pq j => c pq.1 none * c pq.2 (some j) - c pq.2 none * c pq.1 (some j))
    (fun pq => c pq.1 none * b pq.2 - c pq.2 none * b pq.1))

/-- `Option (ν ⊕ μ) ≃ ν ⊕ Option μ`, sending `none` to `inr none`. -/
def optionSumEquiv (ν μ : Type*) : Option (ν ⊕ μ) ≃ ν ⊕ Option μ where
  toFun o := o.elim (Sum.inr none) (Sum.elim Sum.inl (Sum.inr ∘ some))
  invFun z := z.elim (some ∘ Sum.inl) (fun o => o.elim none (some ∘ Sum.inr))
  left_inv o := by rcases o with _ | _ | _ <;> rfl
  right_inv z := by rcases z with _ | _ | _ <;> rfl

/-- **Fourier–Motzkin elimination.** The restriction `ℝ^{ν ⊕ μ} → ℝ^ν` maps rational H-sets to
rational H-sets. -/
theorem IsRatHSet.image_inl {ν : Type u} {μ : Type v} [Fintype ν] [Fintype μ]
    {S : Set (ν ⊕ μ → ℝ)} (hS : IsRatHSet S) :
    IsRatHSet ((fun x j => x (Sum.inl j)) '' S) := by
  have key : ∀ (μ : Type v) [Fintype μ] (ν : Type u) [Fintype ν] (S : Set (ν ⊕ μ → ℝ)),
      IsRatHSet S → IsRatHSet ((fun x j => x (Sum.inl j)) '' S) := by
    refine Fintype.induction_empty_option ?_ ?_ ?_
    · intro μ μ' _ e ih ν _ S hS
      let _ := Fintype.ofEquiv μ' e.symm
      have := ih ν _ (hS.image_comp_equiv (Equiv.sumCongr (Equiv.refl ν) e))
      convert this using 1
      rw [Set.image_image]
      rfl
    · intro ν _ S hS
      convert hS.image_comp_equiv (Equiv.sumEmpty ν PEmpty).symm using 1
      rfl
    · intro μ _ ih ν _ S hS
      convert ih ν _ (hS.image_comp_equiv (optionSumEquiv ν μ)).image_some using 1
      rw [Set.image_image, Set.image_image]
      rfl
  exact key μ ν S hS

/-! ### Bounded rational H-sets are rational polytopes -/

section Bounded

variable {ι : Type*} [Fintype ι]

open Matrix

/-- A polyhedron cut out by finitely many rational inequalities is closed. -/
theorem isClosed_hPolyhedron {k : ℕ} (δ : Fin k → ι → ℚ) (a : Fin k → ℚ) :
    IsClosed (hPolyhedron δ a) := by
  simp only [hPolyhedron, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

/-- A polyhedron cut out by finitely many rational inequalities is convex. -/
theorem convex_hPolyhedron {k : ℕ} (δ : Fin k → ι → ℚ) (a : Fin k → ℚ) :
    Convex ℝ (hPolyhedron δ a) := by
  intro x hx y hy t₁ t₂ h₁ h₂ h₁₂ i
  have hx' := hx i
  have hy' := hy i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc,
    ← mul_sum] at hx' hy' ⊢
  have : t₁ * (a i : ℝ) + t₂ * a i = a i := by rw [← add_mul, h₁₂, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx' h₁, mul_le_mul_of_nonneg_left hy' h₂]

/-- The real solutions of a system of rational linear equations that has at most one solution
are rational: if every solution `β` of the homogeneous system `β · δᵢ = 0` (`i ∈ T`) is `0`,
then any solution of `α · δᵢ = aᵢ` (`i ∈ T`) is a fixed rational point, the solution of the
nonsingular Gram system `(∑_{i ∈ T} δᵢ δᵢᵀ) α = ∑_{i ∈ T} aᵢ δᵢ`. -/
theorem exists_rat_eq_of_forall_eq_zero {k : ℕ} (δ : Fin k → ι → ℚ) (a : Fin k → ℚ)
    (T : Finset (Fin k)) :
    ∃ q : ι → ℚ, ∀ α : ι → ℝ, (∀ i ∈ T, ∑ j, α j * (δ i j : ℝ) = a i) →
      (∀ β : ι → ℝ, (∀ i ∈ T, ∑ j, β j * (δ i j : ℝ) = 0) → β = 0) → α = ratVec q := by
  classical
  let G : Matrix ι ι ℚ := Matrix.of fun j l => ∑ i ∈ T, δ i j * δ i l
  let r : ι → ℚ := fun j => ∑ i ∈ T, a i * δ i j
  refine ⟨G⁻¹ *ᵥ r, fun α hα hK => ?_⟩
  let GR : Matrix ι ι ℝ := (Rat.castHom ℝ).mapMatrix G
  have hGR : ∀ β : ι → ℝ, GR *ᵥ β = fun j => ∑ i ∈ T, (δ i j : ℝ) * ∑ l, β l * δ i l := by
    intro β
    ext j
    simp only [GR, G, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Rat.coe_castHom, Rat.cast_sum, Rat.cast_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hinj : ∀ β : ι → ℝ, GR *ᵥ β = 0 → β = 0 := by
    intro β hβ
    apply hK
    have h0 : ∑ i ∈ T, (∑ l, β l * (δ i l : ℝ)) ^ 2 = 0 := by
      have := congrArg (fun v => ∑ j, β j * v j) hβ
      simp only [hGR, Pi.zero_apply, mul_zero, sum_const_zero] at this
      rw [← this]
      simp only [sq, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    intro i hi
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h0 i hi)
  have hdetR : GR.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    exact hv (hinj v hv0)
  have hdet : G.det ≠ 0 := by
    intro h
    apply hdetR
    rw [← RingHom.map_det, h, map_zero]
  have hGq : G *ᵥ (G⁻¹ *ᵥ r) = r := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  have h1 : GR *ᵥ ratVec (G⁻¹ *ᵥ r) = ratVec r := by
    ext j
    have := RingHom.map_mulVec (Rat.castHom ℝ) G (G⁻¹ *ᵥ r) j
    rw [hGq] at this
    exact this.symm
  have h2 : GR *ᵥ α = ratVec r := by
    rw [hGR]
    ext j
    simp only [ratVec, r, Rat.cast_sum, Rat.cast_mul]
    exact sum_congr rfl fun i hi => by rw [hα i hi, mul_comm]
  exact sub_eq_zero.1 (hinj _ (by rw [Matrix.mulVec_sub, h1, h2, sub_self]))

/-- At an extreme point `α` of a polyhedron cut out by `α · δᵢ ≤ aᵢ`, the only direction `β` with
`β · δᵢ = 0` for every inequality tight at `α` is `β = 0`. -/
theorem eq_zero_of_mem_extremePoints_hPolyhedron {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}
    {α : ι → ℝ} (hα : α ∈ (hPolyhedron δ a).extremePoints ℝ) (β : ι → ℝ)
    (hβ : ∀ i, ∑ j, α j * (δ i j : ℝ) = a i → ∑ j, β j * (δ i j : ℝ) = 0) : β = 0 := by
  rw [mem_extremePoints] at hα
  obtain ⟨hαP, hext⟩ := hα
  set d : Fin k → ℝ := fun i => ∑ j, β j * (δ i j : ℝ)
  set sl : Fin k → ℝ := fun i => a i - ∑ j, α j * (δ i j : ℝ)
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, 0 < sl i → ε * |d i| < sl i := by
    rw [Filter.eventually_all]
    intro i
    by_cases h : 0 < sl i
    · have ht : Filter.Tendsto (fun ε : ℝ => ε * |d i|) (nhds 0) (nhds 0) :=
        (continuous_mul_const |d i|).tendsto' 0 0 (by simp)
      exact ((ht.eventually_lt_const h).filter_mono nhdsWithin_le_nhds).mono fun ε hε _ => hε
    · exact Filter.Eventually.of_forall fun ε h' => absurd h' h
  obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hεpos' : (0 : ℝ) < ε := hεpos
  have hmem : ∀ σ : ℝ, |σ| ≤ ε → α + σ • β ∈ hPolyhedron δ a := by
    intro σ hσ i
    have hsum : ∑ j, (α + σ • β) j * (δ i j : ℝ) = ∑ j, α j * δ i j + σ * d i := by
      simp [d, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    rw [hsum]
    by_cases ht : ∑ j, α j * (δ i j : ℝ) = a i
    · rw [show d i = 0 from hβ i ht, mul_zero, add_zero, ht]
    · have hpos : 0 < sl i := sub_pos.2 (lt_of_le_of_ne (hαP i) ht)
      have h1 := hε i hpos
      have h2 : σ * d i ≤ ε * |d i| :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hσ (abs_nonneg _))
      simp only [sl] at h1
      linarith
  have hseg : α ∈ openSegment ℝ (α + ε • β) (α + (-ε) • β) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have h0 : ε • β = 0 := by
    simpa using (hext _ (hmem ε (by rw [abs_of_pos hεpos'])) _
      (hmem (-ε) (by rw [abs_neg, abs_of_pos hεpos'])) hseg).1
  exact (smul_eq_zero.1 h0).resolve_left hεpos'.ne'

/-- **Rational Minkowski–Weyl, H ⇒ V.** A bounded polyhedron cut out by finitely many rational
inequalities is the convex hull of finitely many rational points (its vertices). -/
theorem exists_finset_eq_convexHull_of_isBounded {k : ℕ} (δ : Fin k → ι → ℚ) (a : Fin k → ℚ)
    (hb : Bornology.IsBounded (hPolyhedron δ a)) :
    ∃ s : Finset (ι → ℚ), hPolyhedron δ a = convexHull ℝ (ratVec '' (s : Set (ι → ℚ))) := by
  classical
  set P := hPolyhedron δ a
  choose q hq using fun T : Finset (Fin k) => exists_rat_eq_of_forall_eq_zero δ a T
  have hext : ∀ α ∈ P.extremePoints ℝ, ∃ T, α = ratVec (q T) := fun α hα =>
    ⟨univ.filter fun i => ∑ j, α j * (δ i j : ℝ) = a i,
      hq _ α (fun i hi => (mem_filter.1 hi).2) fun β hβ =>
        eq_zero_of_mem_extremePoints_hPolyhedron hα β fun i hi =>
          hβ i (mem_filter.2 ⟨mem_univ _, hi⟩)⟩
  let s := (univ.image q).filter fun x => ratVec x ∈ P.extremePoints ℝ
  have hs : ratVec '' (s : Set (ι → ℚ)) = P.extremePoints ℝ := by
    ext α
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_filter.1 hx).2
    · intro hα
      obtain ⟨T, rfl⟩ := hext α hα
      exact ⟨q T, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), hα⟩, rfl⟩
  refine ⟨s, ?_⟩
  rw [hs]
  have hfin : (P.extremePoints ℝ).Finite := hs ▸ s.finite_toSet.image _
  calc P = closure (convexHull ℝ (P.extremePoints ℝ)) :=
        (closure_convexHull_extremePoints
          (Metric.isCompact_of_isClosed_isBounded (isClosed_hPolyhedron δ a) hb)
          (convex_hPolyhedron δ a)).symm
    _ = convexHull ℝ (P.extremePoints ℝ) := (hfin.isCompact_convexHull ℝ).isClosed.closure_eq

/-- **Rational Minkowski–Weyl, V ⇒ H.** The convex hull of finitely many rational points is cut
out by finitely many rational inequalities: it is the image under the restriction to `ι` of the
rational H-set of pairs `(α, w)` with `w ≥ 0`, `∑ᵥ wᵥ = 1` and `α = ∑ᵥ wᵥ v`. -/
theorem isRatHSet_convexHull (s : Finset (ι → ℚ)) :
    IsRatHSet (convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))) := by
  classical
  let H : Set (ι ⊕ s → ℝ) :=
    {z | ∀ u : s, ∑ j, z j * ((if j = Sum.inr u then -1 else 0 : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ)} ∩
    {z | ∀ _ : Unit, ∑ j, z j * ((Sum.elim (fun _ => 0) (fun _ => 1) j : ℚ) : ℝ) = ((1 : ℚ) : ℝ)} ∩
    {z | ∀ i : ι, ∑ j, z j * ((Sum.elim (fun j => if j = i then 1 else 0)
      (fun u : s => -(u.1 i)) j : ℚ) : ℝ) = ((0 : ℚ) : ℝ)}
  have hH : IsRatHSet H :=
    ((isRatHSet_of_fintype _ _).inter (isRatHSet_setOf_eq _ _)).inter (isRatHSet_setOf_eq _ _)
  have hmem : ∀ z, z ∈ H ↔ (∀ u, 0 ≤ z (Sum.inr u)) ∧ ∑ u, z (Sum.inr u) = 1 ∧
      ∀ i, z (Sum.inl i) = ∑ u : s, z (Sum.inr u) * (u.1 i : ℝ) := by
    intro z
    have hA : ∀ u : s, ∑ j, z j * ((if j = Sum.inr u then -1 else 0 : ℚ) : ℝ) =
        -z (Sum.inr u) := by
      intro u
      rw [Fintype.sum_eq_single (Sum.inr u) fun x hx => by simp [hx]]
      simp
    have hB : ∑ j, z j * ((Sum.elim (fun _ => 0) (fun _ => 1) j : ℚ) : ℝ) =
        ∑ u, z (Sum.inr u) := by
      simp [Fintype.sum_sum_type]
    have hC : ∀ i : ι, ∑ j, z j * ((Sum.elim (fun j => if j = i then 1 else 0)
        (fun u : s => -(u.1 i)) j : ℚ) : ℝ) =
          z (Sum.inl i) - ∑ u : s, z (Sum.inr u) * (u.1 i : ℝ) := by
      intro i
      rw [Fintype.sum_sum_type, Fintype.sum_eq_single i fun x hx => by simp [hx]]
      simp [sub_eq_add_neg]
    simp only [H, Set.mem_inter_iff, Set.mem_ofPred_eq, hA, hB, hC, Rat.cast_zero, Rat.cast_one,
      neg_nonpos, sub_eq_zero, forall_const, and_assoc]
  convert hH.image_inl using 1
  apply Set.Subset.antisymm
  · obtain ⟨k', c', b', hc'⟩ := hH.image_inl
    rw [hc']
    refine convexHull_min ?_ (convex_hPolyhedron c' b')
    rintro _ ⟨v, hv, rfl⟩
    rw [← hc']
    refine ⟨Sum.elim (ratVec v) (fun u => if u = ⟨v, hv⟩ then 1 else 0), (hmem _).2
      ⟨fun u => ?_, ?_, fun i => ?_⟩, rfl⟩
    · simp only [Sum.elim_inr]
      split_ifs <;> norm_num
    · simp
    · simp [ite_mul, ratVec]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h0, h1, h2⟩ := (hmem z).1 hz
    have : (fun j => z (Sum.inl j)) = ∑ u : s, z (Sum.inr u) • ratVec u.1 := by
      ext i
      simp [h2 i, Finset.sum_apply, ratVec]
    change (fun j => z (Sum.inl j)) ∈ _
    rw [this]
    exact (convex_convexHull ℝ _).sum_mem (fun u _ => h0 u) h1
      fun u _ => subset_convexHull ℝ _ ⟨u.1, u.2, rfl⟩

end Bounded

end EnumerativeCombinatorics
