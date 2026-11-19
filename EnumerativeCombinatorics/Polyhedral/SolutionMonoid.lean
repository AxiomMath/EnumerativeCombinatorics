/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# The monoid of `ℕ`-solutions and its cone (Section 4.5, pp. 548-552)

## Linear homogeneous diophantine equations: definitions (Section 4.5, pp. 548-552)

The objects of pp. 548-552 of Stanley, *Enumerative Combinatorics* Vol. 1, that only this part of
Section 4.5 uses: the support of a set of rational vectors. The boundary `∂Γ` and interior `Γ°` of
a triangulation `Γ` of a cone `C`, the monoid `E_Φ`, its positive part, generating functions, the
solution cone, faces, extreme rays, the boundary `∂C`, triangulations, `Γ̂` and the lattice points
`E_σ`, `Ē_σ` are in `EnumerativeCombinatorics.Definitions`.

A convex polyhedral cone (an intersection of finitely many linear half-spaces) is Mathlib's
`PointedCone.DualFG LinearMap.id`, the book's *pointed* cone is `ConvexCone.Salient` (not
`ConvexCone.Pointed`, which means `0 ∈ C`), and a simplicial cone is `PointedCone.IsSimplicial`.

## The monoid of `ℕ`-solutions and its cone (Section 4.5, pp. 548-551)

For an integer matrix `Φ`, the monoid `E = E_Φ` of `ℕ`-solutions of `Φα = 0` (4.10): the
reduction to a positive monoid (p. 548), slack variables for inequalities (pp. 548-549), and the
cone `C` of nonnegative rational solutions (p. 551) — it is a pointed polyhedral cone, its
dimension is `m - rank Φ` when `E` is positive, and its faces correspond to the supports of the
elements of `E`.

The book's cone lives in `ℝ^m`; here it is the cone of nonnegative *rational* solutions, which
has the same dimension, faces and extreme rays.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-- The support `supp X = ⋃_{α ∈ X} supp α` of a set `X ⊆ ℚ^ι` (p. 551). -/
@[enumerative_combinatorics "def_4_5_p551_set_support"]
def setSupp {ι : Type*} (X : Set (ι → ℚ)) : Set ι := {i | ∃ v ∈ X, v i ≠ 0}

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

variable {ι κ : Type*} [Fintype ι]

/-- Membership in the solution monoid of the slack system `[Φ 0; Ψ -I]`. -/
theorem mem_solMonoid_slackMatrix_iff_inr_eq {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : Matrix κ ι ℤ) (Ψ : Matrix μ ι ℤ) (β : ι ⊕ μ → ℕ) :
    β ∈ solMonoid (slackMatrix Φ Ψ) ↔ Φ.mulVec (fun i => (β (Sum.inl i) : ℤ)) = 0 ∧
      ∀ j, (β (Sum.inr j) : ℤ) = Ψ.mulVec (fun i => (β (Sum.inl i) : ℤ)) j := by
  change (slackMatrix Φ Ψ).mulVec _ = 0 ↔ _
  rw [slackMatrix, Matrix.fromBlocks_mulVec]
  have hl : (fun i => (β i : ℤ)) ∘ Sum.inl = fun i => (β (Sum.inl i) : ℤ) := rfl
  have hr : (fun i => (β i : ℤ)) ∘ Sum.inr = fun j => (β (Sum.inr j) : ℤ) := rfl
  simp only [Matrix.zero_mulVec, add_zero, Matrix.neg_mulVec, Matrix.one_mulVec, hl, hr]
  constructor
  · intro h
    refine ⟨funext fun k => congrFun h (Sum.inl k), fun j => ?_⟩
    have := congrFun h (Sum.inr j)
    simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
    linarith
  · rintro ⟨h1, h2⟩
    funext x
    rcases x with k | j
    · exact congrFun h1 k
    · simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
      rw [h2 j]
      ring

/-- The rational image of `Φα` is `Φ_ℚ (castQ α)`. -/
theorem mulVec_castQ (Φ : Matrix κ ι ℤ) (α : ι → ℕ) :
    (Φ.map (Int.cast : ℤ → ℚ)).mulVec (castQ α) =
      fun k => ((Φ.mulVec (fun i => (α i : ℤ)) k : ℤ) : ℚ) := by
  ext k
  simp [Matrix.mulVec, dotProduct, castQ]

/-- When `E` is positive, the linear span of the cone `C` is the kernel of `Φ` over `ℚ`. -/
theorem span_solCone_eq_ker {Φ : Matrix κ ι ℤ} (h : IsPositiveMonoid Φ) :
    Submodule.span ℚ (solCone Φ : Set (ι → ℚ)) =
      LinearMap.ker (Φ.map (Int.cast : ℤ → ℚ)).mulVecLin := by
  set A := Φ.map (Int.cast : ℤ → ℚ)
  refine le_antisymm (Submodule.span_le.mpr fun v hv => hv.2) fun v hv => ?_
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  obtain ⟨α, hα, hpos⟩ := h
  have ha : A.mulVec (castQ α) = 0 := by
    rw [mulVec_castQ]
    funext k
    simp [show Φ.mulVec (fun i => (α i : ℤ)) = 0 from hα]
  set M : ℚ := ∑ i, |v i|
  have hM : (0 : ℚ) ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hMa : M • castQ α ∈ solCone Φ :=
    ⟨fun i => mul_nonneg hM (Nat.cast_nonneg _), by rw [Matrix.mulVec_smul, ha, smul_zero]⟩
  have hw : v + M • castQ α ∈ solCone Φ := by
    refine ⟨fun i => ?_, by rw [Matrix.mulVec_add, Matrix.mulVec_smul, ha, hv]; simp⟩
    have h1 : (1 : ℚ) ≤ castQ α i := by
      simp only [castQ]
      exact_mod_cast hpos i
    have h2 : |v i| ≤ M :=
      Finset.single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [neg_abs_le (v i), le_mul_of_one_le_right hM h1]
  rw [show v = (v + M • castQ α) - M • castQ α by abel]
  exact Submodule.sub_mem _ (Submodule.subset_span hw) (Submodule.subset_span hMa)

/-- If `E ∩ ℙ^m = ∅`, then some coordinate vanishes on all of `E` (p. 548). -/
@[enumerative_combinatorics "lem_4_5_p548_not_positive"]
theorem exists_forall_solMonoid_eq_zero_of_not_isPositiveMonoid {Φ : Matrix κ ι ℤ}
    (h : ¬ IsPositiveMonoid Φ) : ∃ i, ∀ α ∈ solMonoid Φ, α i = 0 := by
  by_contra hc
  push Not at hc
  choose f hf hne using hc
  refine h ⟨∑ i, f i, AddSubmonoid.sum_mem _ fun i _ => hf i, fun i => ?_⟩
  rw [Finset.sum_apply]
  exact (Nat.pos_of_ne_zero (hne i)).trans_le
    (Finset.single_le_sum (f := fun j => f j i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- A positive monoid: the solutions of `α₁ - α₂ = 0` include `(1, 1)`. -/
@[enumerative_combinatorics "lem_4_5_p548_positive_witness"]
theorem isPositiveMonoid_one_neg_one : IsPositiveMonoid !![(1 : ℤ), -1] := by
  refine ⟨![1, 1], ?_, fun i => by fin_cases i <;> simp⟩
  change Matrix.mulVec _ _ = 0
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Slack variables (pp. 548-549): `(α, γ) ↦ α` is a bijection from the `ℕ`-solutions of
`Φα = 0`, `Ψα - γ = 0` onto the `ℕ`-solutions of `Φα = 0`, `Ψα ≥ 0`. -/
@[enumerative_combinatorics "lem_4_5_p549_slack"]
theorem bijOn_solMonoid_slackMatrix {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : Matrix κ ι ℤ) (Ψ : Matrix μ ι ℤ) :
    Set.BijOn (fun β : ι ⊕ μ → ℕ => β ∘ Sum.inl) (solMonoid (slackMatrix Φ Ψ))
      (ineqSolSet Φ Ψ) := by
  refine ⟨fun β hβ => ?_, fun β hβ β' hβ' he => ?_, fun α hα => ?_⟩
  · rw [SetLike.mem_coe, mem_solMonoid_slackMatrix_iff_inr_eq] at hβ
    exact ⟨hβ.1, fun j => (Int.natCast_nonneg _).trans_eq (hβ.2 j)⟩
  · rw [SetLike.mem_coe, mem_solMonoid_slackMatrix_iff_inr_eq] at hβ hβ'
    have he' : ∀ i, β (Sum.inl i) = β' (Sum.inl i) := fun i => congrFun he i
    funext x
    rcases x with i | j
    · exact he' i
    · have := (hβ.2 j).trans ((congrArg (fun f => Ψ.mulVec f j)
        (funext fun i => congrArg Nat.cast (he' i))).trans (hβ'.2 j).symm)
      exact_mod_cast this
  · refine ⟨Sum.elim α fun j => (Ψ.mulVec (fun i => (α i : ℤ)) j).toNat, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_solMonoid_slackMatrix_iff_inr_eq]
    refine ⟨hα.1, fun j => ?_⟩
    simp only [Sum.elim_inr, Sum.elim_inl]
    exact Int.toNat_of_nonneg (hα.2 j)

/-- An `ℕ`-vector is a solution of `Φα = 0` iff it lies in the solution cone `C` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_lattice_cone"]
theorem mem_solMonoid_iff_castQ_mem_solCone {Φ : Matrix κ ι ℤ} {α : ι → ℕ} :
    α ∈ solMonoid Φ ↔ castQ α ∈ solCone Φ := by
  change Φ.mulVec _ = 0 ↔ (∀ i, 0 ≤ castQ α i) ∧ _ = 0
  rw [mulVec_castQ]
  refine ⟨fun h => ⟨fun i => Nat.cast_nonneg _, by simp [h]; rfl⟩, fun h => ?_⟩
  ext k
  simpa using congrFun h.2 k

/-- The solution cone `C` is pointed (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_cone_pointed"]
theorem salient_solCone (Φ : Matrix κ ι ℤ) :
    (solCone Φ : ConvexCone ℚ (ι → ℚ)).Salient := by
  intro x hx hx0 hnx
  exact hx0 (funext fun i => le_antisymm (by simpa using hnx.1 i) (hx.1 i))

/-- The solution cone `C` is a convex polyhedral cone, an intersection of finitely many linear
half-spaces (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_cone_polyhedral"]
theorem dualFG_solCone (Φ : Matrix κ ι ℤ) :
    (solCone Φ).DualFG (LinearMap.id : Module.Dual ℚ (ι → ℚ) →ₗ[ℚ] Module.Dual ℚ (ι → ℚ)) := by
  classical
  set A := Φ.map (Int.cast : ℤ → ℚ)
  -- The row functionals span a finite-dimensional space; a finite spanning set `B` of it cuts
  -- out the same kernel, even when there are infinitely many rows.
  let r : κ → Module.Dual ℚ (ι → ℚ) := fun k => LinearMap.proj k ∘ₗ A.mulVecLin
  obtain ⟨B, hB⟩ : (Submodule.span ℚ (Set.range r)).FG := IsNoetherian.noetherian _
  have hker : ∀ v : ι → ℚ, A.mulVec v = 0 ↔ ∀ b ∈ B, b v = 0 := by
    intro v
    constructor
    · intro hv b hb
      have hle : Submodule.span ℚ (Set.range r) ≤ LinearMap.ker (LinearMap.applyₗ v) := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        simp [r, hv]
      simpa using hle (hB ▸ Submodule.subset_span hb)
    · intro hv
      have hle : Submodule.span ℚ (B : Set (Module.Dual ℚ (ι → ℚ))) ≤
          LinearMap.ker (LinearMap.applyₗ v) := by
        rw [Submodule.span_le]
        intro b hb
        simpa using hv b hb
      ext k
      simpa [r] using hle (hB.symm ▸ Submodule.subset_span ⟨k, rfl⟩ : r k ∈ _)
  refine ⟨Finset.univ.image (fun i => (LinearMap.proj i : Module.Dual ℚ (ι → ℚ))) ∪ B ∪
    B.image Neg.neg, ?_⟩
  ext y
  simp only [PointedCone.mem_dual, LinearMap.id_apply, Finset.coe_union, Finset.coe_image,
    Finset.coe_univ, Set.image_univ, Set.mem_union, Set.mem_range, Set.mem_image,
    Finset.mem_coe]
  change _ ↔ (∀ i, 0 ≤ y i) ∧ A.mulVec y = 0
  rw [hker]
  constructor
  · intro h
    refine ⟨fun i => h (Or.inl (Or.inl ⟨i, rfl⟩)),
      fun b hb => le_antisymm ?_ (h (Or.inl (Or.inr hb)))⟩
    have := h (Or.inr ⟨b, hb, rfl⟩)
    simp only [LinearMap.neg_apply] at this
    linarith
  · rintro ⟨h1, h2⟩ x hx
    rcases hx with (⟨i, rfl⟩ | hx) | ⟨b, hb, rfl⟩
    · exact h1 i
    · exact (h2 x hx).ge
    · simp [h2 b hb]

/-- If `E` is positive, then `d = dim C = m - rank Φ` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_dim_eq"]
theorem solDim_eq_card_sub_rank {Φ : Matrix κ ι ℤ} (h : IsPositiveMonoid Φ) :
    solDim Φ = Fintype.card ι - (Φ.map (Int.cast : ℤ → ℚ)).rank := by
  have := LinearMap.finrank_range_add_finrank_ker (Φ.map (Int.cast : ℤ → ℚ)).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at this
  rw [solDim, span_solCone_eq_ker h, Matrix.rank]
  omega

section SolCone

/-- The face of the solution cone consisting of the vectors vanishing off `S`. -/
def faceOfSupp (Φ : Matrix κ ι ℤ) (S : Set ι) : PointedCone ℚ (ι → ℚ) where
  carrier := {v | v ∈ solCone Φ ∧ ∀ i ∉ S, v i = 0}
  zero_mem' := ⟨(solCone Φ).zero_mem, fun _ _ => rfl⟩
  add_mem' {a b} ha hb := ⟨(solCone Φ).add_mem ha.1 hb.1, fun i hi => by
    simp [ha.2 i hi, hb.2 i hi]⟩
  smul_mem' c v hv := ⟨Submodule.smul_mem (solCone Φ) c hv.1, fun i hi => by
    change (c : ℚ) * v i = 0
    simp [hv.2 i hi]⟩

/-- A vector lies in `faceOfSupp Φ S` iff it lies in the solution cone and vanishes off `S`. -/
@[simp] theorem mem_faceOfSupp_iff {Φ : Matrix κ ι ℤ} {S : Set ι} {v : ι → ℚ} :
    v ∈ faceOfSupp Φ S ↔ v ∈ solCone Φ ∧ ∀ i ∉ S, v i = 0 := Iff.rfl

/-- `faceOfSupp Φ S` is monotone in `S`. -/
theorem faceOfSupp_mono {Φ : Matrix κ ι ℤ} {S T : Set ι} (h : S ⊆ T) :
    faceOfSupp Φ S ≤ faceOfSupp Φ T :=
  fun _ hv => ⟨hv.1, fun i hi => hv.2 i (fun hS => hi (h hS))⟩

/-- Vanishing off `S` cuts out a face of `C`: the face condition holds coordinatewise. -/
theorem isFaceOf_faceOfSupp (Φ : Matrix κ ι ℤ) (S : Set ι) :
    (faceOfSupp Φ S).IsFaceOf (solCone Φ) := by
  refine ⟨fun _ hv => hv.1, fun {x y a} hx hy ha hxy => ⟨hx, fun i hi => ?_⟩⟩
  have h := hxy.2 i hi
  have hx0 := hx.1 i
  have hy0 := hy.1 i
  change (a : ℚ) * x i + y i = 0 at h
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  nlinarith

/-- A face of `C` contains a vector positive on the whole support of the face. -/
theorem exists_pos_mem_face {Φ : Matrix κ ι ℤ} {F : PointedCone ℚ (ι → ℚ)}
    (hF : F.IsFaceOf (solCone Φ)) :
    ∃ y ∈ F, ∀ i ∈ setSupp (F : Set (ι → ℚ)), 0 < y i := by
  have h : ∀ i, ∃ v ∈ F, (i ∈ setSupp (F : Set (ι → ℚ)) → 0 < v i) := by
    intro i
    by_cases hi : i ∈ setSupp (F : Set (ι → ℚ))
    · obtain ⟨v, hv, hvi⟩ := hi
      exact ⟨v, hv, fun _ => lt_of_le_of_ne ((hF.le hv).1 i) (Ne.symm hvi)⟩
    · exact ⟨0, F.zero_mem, fun h => absurd h hi⟩
  choose w hwF hw using h
  refine ⟨∑ j, w j, F.sum_mem fun j _ => hwF j, fun i hi => ?_⟩
  rw [Finset.sum_apply]
  calc 0 < w i i := hw i hi
    _ ≤ ∑ j, w j i :=
      Finset.single_le_sum (f := fun j => w j i) (fun j _ => (hF.le (hwF j)).1 i)
        (Finset.mem_univ i)

/-- A face of `C` is the set of vectors of `C` vanishing off its support. -/
theorem face_eq_faceOfSupp {Φ : Matrix κ ι ℤ} {F : PointedCone ℚ (ι → ℚ)}
    (hF : F.IsFaceOf (solCone Φ)) :
    F = faceOfSupp Φ (setSupp (F : Set (ι → ℚ))) := by
  obtain ⟨y, hyF, hy⟩ := exists_pos_mem_face hF
  have hyC := hF.le hyF
  have hy0 : ∀ i ∉ setSupp (F : Set (ι → ℚ)), y i = 0 := fun i hi =>
    not_not.mp fun h => hi ⟨y, hyF, h⟩
  ext v
  constructor
  · exact fun hv => ⟨hF.le hv, fun i hi => not_not.mp fun h => hi ⟨v, hv, h⟩⟩
  · rintro ⟨hvC, hv0⟩
    set t : ℚ := ∑ j, v j / y j with ht_def
    have hterm : ∀ j, 0 ≤ v j / y j := fun j => div_nonneg (hvC.1 j) (hyC.1 j)
    have ht0 : 0 ≤ t := Finset.sum_nonneg fun j _ => hterm j
    have hle : ∀ i ∈ setSupp (F : Set (ι → ℚ)), v i ≤ t * y i := by
      intro i hi
      have h1 : v i / y i ≤ t :=
        Finset.single_le_sum (f := fun j => v j / y j) (fun j _ => hterm j)
          (Finset.mem_univ i)
      exact (div_le_iff₀ (hy i hi)).mp h1
    have hwC : t • y - v ∈ solCone Φ := by
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i ∈ setSupp (F : Set (ι → ℚ))
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linarith [hle i hi]
        · simp [hy0 i hi, hv0 i hi]
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hyC.2, hvC.2, smul_zero, sub_zero]
    refine hF.mem_of_smul_add_mem (a := 1) hvC hwC one_pos ?_
    have : (⟨t, ht0⟩ : {c : ℚ // 0 ≤ c}) • y ∈ F := Submodule.smul_mem F _ hyF
    convert this using 1
    ext i
    change (1 : ℚ) * v i + (t * y i - v i) = t * y i
    ring

/-- For `α` in the solution monoid, the support of the face of vectors vanishing off the support
of `α` is exactly the support of `α`. -/
theorem setSupp_faceOfSupp_vecSupp {Φ : Matrix κ ι ℤ} {α : ι → ℕ} (hα : α ∈ solMonoid Φ) :
    setSupp ((faceOfSupp Φ (vecSupp α) : PointedCone ℚ (ι → ℚ)) : Set (ι → ℚ)) =
      vecSupp α := by
  ext i
  constructor
  · exact fun ⟨v, hv, hvi⟩ => not_not.mp fun h => hvi (hv.2 i h)
  · intro hi
    refine ⟨castQ α, ⟨mem_solMonoid_iff_castQ_mem_solCone.mp hα, fun j hj => ?_⟩, ?_⟩
    · simp only [vecSupp, Set.mem_ofPred_eq, not_not] at hj
      simp [castQ, hj]
    · simp only [castQ, ne_eq, Nat.cast_eq_zero]
      exact hi

/-- The support of a face of `C` is the support of an `ℕ`-solution: clear the denominators of
a vector of the face positive on its support. -/
theorem exists_solMonoid_vecSupp_eq {Φ : Matrix κ ι ℤ} {F : PointedCone ℚ (ι → ℚ)}
    (hF : F.IsFaceOf (solCone Φ)) :
    ∃ α ∈ solMonoid Φ, vecSupp α = setSupp (F : Set (ι → ℚ)) := by
  obtain ⟨y, hyF, hy⟩ := exists_pos_mem_face hF
  have hyC := hF.le hyF
  set D : ℕ := ∏ i, (y i).den with hD
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (y i).den_pos
  have hint : ∀ i, ∃ m : ℕ, (m : ℚ) = D * y i := by
    intro i
    obtain ⟨k, hk⟩ : (y i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hnum : 0 ≤ (y i).num := Rat.num_nonneg.mpr (hyC.1 i)
    refine ⟨k * (y i).num.toNat, ?_⟩
    rw [hk]
    push_cast
    have h3 : (((y i).num.toNat : ℕ) : ℚ) = ((y i).num : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
    rw [h3, ← Rat.mul_den_eq_num]
    ring
  choose n hn using hint
  have hcast : castQ n = (⟨(D : ℚ), Nat.cast_nonneg D⟩ : {c : ℚ // 0 ≤ c}) • y := by
    ext i
    change (n i : ℚ) = (D : ℚ) * y i
    exact hn i
  refine ⟨n, mem_solMonoid_iff_castQ_mem_solCone.mpr ?_, ?_⟩
  · rw [hcast]
    exact Submodule.smul_mem (solCone Φ) _ hyC
  · ext i
    simp only [vecSupp, Set.mem_ofPred_eq]
    constructor
    · intro hi
      refine ⟨y, hyF, fun h => hi ?_⟩
      have h4 : (n i : ℚ) = 0 := (hn i).trans (by rw [h, mul_zero])
      exact_mod_cast h4
    · intro hi hni
      have := hn i
      rw [hni, Nat.cast_zero] at this
      exact mul_ne_zero (by exact_mod_cast hDpos.ne') (hy i hi).ne' this.symm

end SolCone

/-- The faces of `C` correspond to the supports of the elements of `E`: `F ↦ supp F` is an
isomorphism from the face lattice `L(C)` onto `L(E) = {supp α : α ∈ E}` ordered by inclusion
(p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_support_iso"]
theorem exists_orderIso_faces_solCone (Φ : Matrix κ ι ℤ) :
    ∃ e : {F : PointedCone ℚ (ι → ℚ) // F.IsFaceOf (solCone Φ)} ≃o
        {S : Set ι // ∃ α ∈ solMonoid Φ, vecSupp α = S},
      ∀ F, (e F : Set ι) = setSupp (F : Set (ι → ℚ)) := by
  refine ⟨{
    toFun := fun F => ⟨setSupp ((F : PointedCone ℚ (ι → ℚ)) : Set (ι → ℚ)),
      exists_solMonoid_vecSupp_eq F.2⟩
    invFun := fun S => ⟨faceOfSupp Φ S, isFaceOf_faceOfSupp Φ S⟩
    left_inv := fun F => Subtype.ext (face_eq_faceOfSupp F.2).symm
    right_inv := fun S => by
      obtain ⟨S, α, hα, rfl⟩ := S
      exact Subtype.ext (setSupp_faceOfSupp_vecSupp hα)
    map_rel_iff' := fun {F G} => by
      change setSupp _ ⊆ setSupp _ ↔ F.1 ≤ G.1
      constructor
      · intro h
        rw [face_eq_faceOfSupp F.2, face_eq_faceOfSupp G.2]
        exact faceOfSupp_mono h
      · rintro h i ⟨v, hv, hvi⟩
        exact ⟨v, h hv, hvi⟩ }, fun F => rfl⟩

end EnumerativeCombinatorics
