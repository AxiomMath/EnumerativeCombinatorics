/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Eulerian.CDIndex
public import EnumerativeCombinatorics.Permutation.CDIndex.BetaDescent
public import EnumerativeCombinatorics.Poset.Graded
public import EnumerativeCombinatorics.Poset.Eulerian.Basic
public import EnumerativeCombinatorics.Poset.Join
public import EnumerativeCombinatorics.Poset.Eulerian.PolygonFaces

/-!
# The dimension of the span of flag `h`-vectors of Eulerian posets

Stanley, *Enumerative Combinatorics* Vol. 1, Section 3.17, pp. 361-363: the bounds
`dim 𝓕_n ≤ F_n` (3.84) and `dim 𝓖_n ≤ F_n - 1` (3.85), the multiplicativity (3.87) of the
`ab`-index on the join `P * Q` of posets with `0̂, 1̂`, the face lattices `Q_m` of polygons, the
Eulerian posets `P_w` built from a `cd`-word `w`, and Theorem 3.17.2: `dim 𝓕_n = F_n` and
`dim 𝓖_n = F_n - 1`.

On the way: the injectivity of `v ↦ ∑_S v(S) u_S` on vectors indexed by the subsets of
`[n-1]`, the word of `u_S` being `abWordOfSet 1 (n - 1) S`, and the rank of the span of a set
lying in an affine hyperplane avoiding `0`.

## Main definitions

* `abCombination`: the linear map `v ↦ ∑_S v(S) u_S`.

## Main results

* `coeffW_abCombination`: the coefficient of `u_S` in `∑_T v(T) u_T` is `v(S)`.
* `abCombination_flagH`: `∑_S β_P(S) u_S = Ψ_P`.
* `finrank_vectorSpan_add_one`: if `s` is nonempty and lies in the hyperplane `φ = 1`, then
  `dim vectorSpan s + 1 = dim span s`.

## References

* [Stanley, *Enumerative Combinatorics, Vol. 1*][stanley2012]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset FreeAlgebra

/-- The linear map `v ↦ ∑_{S ⊆ [n-1]} v(S) u_S`. -/
noncomputable def abCombination (n : ℕ) :
    (↥(Icc 1 (n - 1)).powerset → ℤ) →ₗ[ℤ] FreeAlgebra ℤ ABLetter :=
  Fintype.linearCombination ℤ fun S => charMonomial n S.1

/-- `abCombination n v = ∑_S v(S) u_S`. -/
theorem abCombination_apply (n : ℕ) (v : ↥(Icc 1 (n - 1)).powerset → ℤ) :
    abCombination n v = ∑ S, v S • charMonomial n S.1 :=
  Fintype.linearCombination_apply _ _ _

/-- The coefficient of `u_S` in `∑_T v(T) u_T` is `v(S)`. -/
@[simp]
theorem coeffW_abCombination (n : ℕ) (v : ↥(Icc 1 (n - 1)).powerset → ℤ)
    (S : ↥(Icc 1 (n - 1)).powerset) :
    coeffW (abCombination n v) (abWordOfSet 1 (n - 1) S.1) = v S := by
  rw [abCombination_apply, coeffW_sum, Finset.sum_eq_single S]
  · rw [coeffW_zsmul, charMonomial_eq_abMonomial, abMonomial, coeffW_prod_map_ι, if_pos rfl,
      mul_one]
  · intro T _ hT
    rw [coeffW_zsmul, charMonomial_eq_abMonomial, abMonomial, coeffW_prod_map_ι, if_neg, mul_zero]
    exact fun h => hT (Subtype.ext (injOn_abWordOfSet (n := n) T.2 S.2 h))
  · exact fun h => absurd (mem_univ S) h

/-- The linear map `v ↦ ∑_S v(S) u_S` is injective. -/
theorem abCombination_injective (n : ℕ) : Function.Injective (abCombination n) := by
  intro v v' h
  funext S
  rw [← coeffW_abCombination n v S, ← coeffW_abCombination n v' S, h]

/-- `∑_S β_P(S) u_S = Ψ_P` for a graded poset of rank `n` with `0̂, 1̂`. -/
theorem abCombination_flagH {β : Type*} [PartialOrder β] [Fintype β] [BoundedOrder β] {n : ℕ}
    (h : IsGradedOfRank β n) :
    abCombination n (fun S => flagH β S.1) = posetABIndex β := by
  rw [abCombination_apply, posetABIndex, posetRank_top_of_isGradedOfRank h]
  exact Finset.sum_coe_sort _ (fun S => flagH β S • charMonomial n S)

/-- If `s` is a set containing `p` on which the linear functional `φ` is `1`, then
`dim vectorSpan s + 1 = dim span s`. -/
theorem finrank_vectorSpan_add_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (φ : V →ₗ[K] K) {s : Set V} (hs : ∀ v ∈ s, φ v = 1) {p : V}
    (hp : p ∈ s) :
    Module.finrank K (vectorSpan K s) + 1 = Module.finrank K (Submodule.span K s) := by
  have hle : vectorSpan K s ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp [hs x hx, hs y hy]
  have hsup : vectorSpan K s ⊔ Submodule.span K {p} = Submodule.span K s := by
    apply le_antisymm
    · refine sup_le ?_ (Submodule.span_mono (Set.singleton_subset_iff.2 hp))
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact sub_mem (Submodule.subset_span hx) (Submodule.subset_span hy)
    · rw [Submodule.span_le]
      intro x hx
      rw [← sub_add_cancel x p]
      exact Submodule.add_mem_sup (vsub_mem_vectorSpan K hx hp)
        (Submodule.mem_span_singleton_self p)
  have hinf : vectorSpan K s ⊓ Submodule.span K {p} = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx2
    have := hle hx1
    rw [LinearMap.mem_ker, map_smul, hs p hp, smul_eq_mul, mul_one] at this
    simp [this]
  have hp0 : p ≠ 0 := by
    rintro rfl
    simpa using hs 0 hp
  have h := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan K s) (Submodule.span K {p})
  rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hp0] at h
  exact h.symm

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-! ### The upper bounds (3.84), (3.85) -/

/-- (3.84): for `n ≥ 1`, the linear span `𝓕_n` of the flag `h`-vectors of the Eulerian posets
of rank `n` has dimension at most the Fibonacci number `F_n`. -/
@[enumerative_combinatorics "lem_3_17_p362_dim_le"]
theorem finrank_flagHSpan_le (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (flagHSpan n) ≤ Nat.fib n := by
  set W := cdWordsOfWeight (n - 1)
  let g : W → (↥(Icc 1 (n - 1)).powerset → ℝ) := fun w S =>
    ((coeffW (cdSubst (cdMonomial w.1)) (abWordOfSet 1 (n - 1) S.1) : ℤ) : ℝ)
  have hle : flagHSpan n ≤ Submodule.span ℝ (Set.range g) := by
    rw [flagHSpan, Submodule.span_le]
    rintro v ⟨β, _, _, _, _, _, _, hE, hG, rfl⟩
    obtain ⟨Φ, hΦ⟩ := exists_cdSubst_eq_posetABIndex β hE
    obtain ⟨e, he⟩ := exists_eq_sum_cdWordsOfWeight β hE hG Φ hΦ
    have hv : (fun S : ↥(Icc 1 (n - 1)).powerset => (flagH β S.1 : ℝ)) =
        ∑ w ∈ W.attach, (e w.1 : ℝ) • g w := by
      funext S
      have h1 := coeffW_abCombination n (fun S => flagH β S.1) S
      rw [abCombination_flagH hG, ← hΦ, he, map_sum, coeffW_sum] at h1
      simp only [map_zsmul, coeffW_zsmul] at h1
      rw [← h1, ← Finset.sum_attach W]
      simp [g, Finset.sum_apply]
    rw [SetLike.mem_coe, hv]
    exact Submodule.sum_mem _ fun w _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
  calc Module.finrank ℝ (flagHSpan n) ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range g)) :=
        Submodule.finrank_mono hle
    _ ≤ Fintype.card W := finrank_range_le_card g
    _ = Nat.fib n := by
        rw [Fintype.card_coe, card_cdWordsOfWeight, Nat.sub_add_cancel hn]

/-- `β_P(∅) = 1`: the empty rank selection has exactly one maximal chain (the empty one). The book
states it for posets with `0̂, 1̂`; it holds for every finite poset. -/
@[enumerative_combinatorics "lem_3_17_p362_beta_empty"]
theorem flagH_empty (α : Type*) [PartialOrder α] [Fintype α] :
    flagH α ∅ = 1 :=
  flagH_empty_eq_one

/-- Since every flag `h`-vector of an Eulerian poset has `β(∅) = 1`, the direction of their affine
span has dimension one less than their linear span `𝓕_n`. -/
theorem finrank_vectorSpan_eulerianFlagH_add_one {n : ℕ}
    {p : ↥(Icc 1 (n - 1)).powerset → ℝ} (hp : p ∈ eulerianFlagH n) :
    Module.finrank ℝ (vectorSpan ℝ (eulerianFlagH n)) + 1 = Module.finrank ℝ (flagHSpan n) :=
  finrank_vectorSpan_add_one
    (LinearMap.proj (R := ℝ) (φ := fun _ : ↥(Icc 1 (n - 1)).powerset => ℝ)
      ⟨∅, empty_mem_powerset _⟩)
    (fun v hv => by
      obtain ⟨β, _, _, _, _, _, _, -, -, rfl⟩ := hv
      simp [flagH_empty]) hp

/-- (3.85): for `n ≥ 1`, the affine span `𝓖_n` of the flag `h`-vectors of the Eulerian posets of
rank `n` has dimension at most `F_n - 1`. -/
@[enumerative_combinatorics "lem_3_17_p362_affine_dim_le"]
theorem finrank_direction_flagHAffineSpan_le (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (flagHAffineSpan n).direction ≤ Nat.fib n - 1 := by
  rw [flagHAffineSpan, direction_affineSpan]
  rcases (eulerianFlagH n).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h, vectorSpan_empty, finrank_bot]
    exact Nat.zero_le _
  · have h := finrank_vectorSpan_eulerianFlagH_add_one hp
    have := finrank_flagHSpan_le n hn
    omega

/-! ### The join `P * Q` (3.86), (3.87) -/

section Join

variable {β γ : Type*}

/-- A nontrivial finite poset with `0̂, 1̂` that is graded of rank `p` has `1 ≤ p`. -/
theorem one_le_of_isGradedOfRank [PartialOrder β] [BoundedOrder β] [Finite β] [Nontrivial β]
    {p : ℕ} (h : IsGradedOfRank β p) : 1 ≤ p := by
  obtain ⟨-, hg, hmax⟩ := isGradedOfRank_iff.1 h
  have := hg.posetRank_strictMono (bot_lt_top : (⊥ : β) < ⊤)
  have := hmax ⊤ isMax_top
  omega

open Classical in
/-- In an Eulerian poset `P` of rank `p`, `∑_{a ≤ x < 1̂} (-1)^{ρ(x)} = -(-1)^p` for `a ≠ 1̂`. -/
theorem sum_ne_top_ite_le_neg_one_pow [PartialOrder β] [Fintype β] [DecidableEq β]
    [LocallyFiniteOrder β] [BoundedOrder β] {p : ℕ} (hβ : IsEulerian β)
    (hp : IsGradedOfRank β p) (a : {x : β // x ≠ ⊤}) :
    ∑ x : {x : β // x ≠ ⊤}, (if (a : β) ≤ x then (-1 : ℤ) ^ posetRank (x : β) else 0) =
      -(-1) ^ p := by
  rw [sum_subtype_ne_top (fun x : β => if (a : β) ≤ x then (-1 : ℤ) ^ posetRank x else 0)]
  have := (isEulerian_iff_forall_sum_Icc_neg_one_pow_eq_zero hp).1 hβ a ⊤
    (lt_top_iff_ne_top.2 a.2)
  simp only [sum_Icc_eq_sum_ite, le_top, and_true] at this
  rw [this, if_pos le_top, (isGradedOfRank_iff.1 hp).2.2 ⊤ isMax_top, zero_sub]

open Classical in
/-- In an Eulerian poset `Q`, `∑_{0̂ < y ≤ b} (-1)^{k + ρ(y)} = -(-1)^k` for `b ≠ 0̂`. -/
theorem sum_ne_bot_ite_le_neg_one_pow [PartialOrder γ] [Fintype γ] [DecidableEq γ]
    [LocallyFiniteOrder γ] [BoundedOrder γ] {q : ℕ} (hγ : IsEulerian γ)
    (hq : IsGradedOfRank γ q) (k : ℕ) (b : {y : γ // y ≠ ⊥}) :
    ∑ y : {y : γ // y ≠ ⊥}, (if (y : γ) ≤ b then (-1 : ℤ) ^ (k + posetRank (y : γ)) else 0) =
      -(-1) ^ k := by
  rw [sum_subtype_ne_bot (fun y : γ => if y ≤ (b : γ) then (-1 : ℤ) ^ (k + posetRank y) else 0)]
  have := (isEulerian_iff_forall_sum_Icc_neg_one_pow_eq_zero hq).1 hγ ⊥ b
    (bot_lt_iff_ne_bot.2 b.2)
  have hbot : posetRank (⊥ : γ) = 0 := posetRank_eq_zero_of_isMin isMin_bot
  simp only [sum_Icc_eq_sum_ite, bot_le, true_and] at this
  simp only [pow_add, ← mul_ite_zero, ← mul_sum, this, if_pos bot_le, hbot]
  ring

/-- If `P` and `Q` are graded with `0̂, 1̂` of ranks `p, q ≥ 1` (rank `≥ 1` is `Nontrivial`), then
the join `P * Q` is graded of rank `p + q - 1`. -/
@[enumerative_combinatorics "lem_3_17_p362_join_rank"]
theorem isGradedOfRank_posetJoin [PartialOrder β] [PartialOrder γ] [BoundedOrder β]
    [BoundedOrder γ] [Nontrivial β] [Nontrivial γ] {p q : ℕ} (hβ : IsGradedOfRank β p)
    (hγ : IsGradedOfRank γ q) : IsGradedOfRank (posetJoin β γ) (p + q - 1) := by
  intro C hC
  have hL := IsMaxChain.preimage_toLex_inl (X := {x : β // x ≠ ⊤}) (Y := {y : γ // y ≠ ⊥}) hC
  have hR := IsMaxChain.preimage_toLex_inr (X := {x : β // x ≠ ⊤}) (Y := {y : γ // y ≠ ⊥}) hC
  have h1 := hβ _ (IsMaxChain.insert_top_image_val hL)
  have h2 := hγ _ (IsMaxChain.insert_bot_image_val hR)
  rw [encard_insert_top_image_val] at h1
  rw [encard_insert_bot_image_val] at h2
  have e1 := ENat.add_left_injective_of_ne_top ENat.one_ne_top h1
  have e2 := ENat.add_left_injective_of_ne_top ENat.one_ne_top h2
  have hp : p ≠ 0 := by
    rintro rfl
    obtain h | ⟨x, hx, -⟩ := IsMaxChain.mem_of_forall_comparable
      (IsMaxChain.insert_top_image_val hL) (y := ⊥) fun c _ => Or.inr bot_le
    · exact bot_ne_top h
    · rw [Nat.cast_zero, Set.encard_eq_zero] at e1
      simp [e1] at hx
  refine (encard_eq_encard_preimage_toLex_inl_add (X := {x : β // x ≠ ⊤})
    (Y := {y : γ // y ≠ ⊥}) C).trans ?_
  rw [e1, e2]
  norm_cast
  omega

/-- The join of two Eulerian posets of rank `≥ 1` is Eulerian (Exercise 3.191). -/
@[enumerative_combinatorics "lem_3_17_p362_join_eulerian"]
theorem isEulerian_posetJoin [PartialOrder β] [PartialOrder γ] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] [LocallyFiniteOrder β] [LocallyFiniteOrder γ]
    [BoundedOrder β] [BoundedOrder γ] [Nontrivial β] [Nontrivial γ] (hβ : IsEulerian β)
    (hγ : IsEulerian γ) : IsEulerian (posetJoin β γ) := by
  obtain ⟨p, hpβ⟩ := hβ.1
  obtain ⟨q, hqγ⟩ := hγ.1
  have hJ := (posetJoin.isGradedOfRank_and_posetRank hpβ hqγ).1
  have hsβ := (isEulerian_iff_forall_sum_Icc_neg_one_pow_eq_zero hpβ).1 hβ
  have hsγ := (isEulerian_iff_forall_sum_Icc_neg_one_pow_eq_zero hqγ).1 hγ
  have hp := one_le_of_isGradedOfRank hpβ
  have hρl := posetJoin.posetRank_ofLeft hpβ hqγ
  have hρr := posetJoin.posetRank_ofRight hpβ hqγ
  classical
  refine (isEulerian_iff_forall_sum_Icc_neg_one_pow_eq_zero hJ).2 fun s t hst => ?_
  simp only [sum_Icc_eq_sum_ite, posetJoin.sum_eq_sum_add_sum]
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := posetJoin.eq_ofLeft_or_eq_ofRight s <;>
    obtain ⟨a', rfl⟩ | ⟨b', rfl⟩ := posetJoin.eq_ofLeft_or_eq_ofRight t
  · have hR : ∑ y : {y : γ // y ≠ ⊥}, (if posetJoin.ofLeft a ≤ posetJoin.ofRight y ∧
        posetJoin.ofRight y ≤ (posetJoin.ofLeft a' : posetJoin β γ)
        then (-1 : ℤ) ^ posetRank (posetJoin.ofRight y : posetJoin β γ) else 0) = 0 :=
      sum_eq_zero fun y _ => if_neg fun h => posetJoin.not_ofRight_le_ofLeft _ _ h.2
    rw [hR, add_zero]
    simp only [posetJoin.ofLeft_le_ofLeft, hρl]
    rw [sum_subtype_ne_top (fun x : β => if (a : β) ≤ x ∧ x ≤ (a' : β)
      then (-1 : ℤ) ^ posetRank x else 0), ← sum_Icc_eq_sum_ite,
      hsβ _ _ (posetJoin.ofLeft_lt_ofLeft.1 hst),
      if_neg fun h => a'.2 (top_le_iff.1 h.2), sub_zero]
  · simp only [posetJoin.ofLeft_le_ofLeft, posetJoin.ofRight_le_ofRight, hρl, hρr,
      posetJoin.ofLeft_le_ofRight, and_true, true_and]
    rw [sum_ne_top_ite_le_neg_one_pow hβ hpβ a, sum_ne_bot_ite_le_neg_one_pow hγ hqγ (p - 1) b']
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_sub_cancel_left, pow_add]
    ring
  · exact absurd hst.le (posetJoin.not_ofRight_le_ofLeft _ _)
  · have hL : ∑ x : {x : β // x ≠ ⊤}, (if posetJoin.ofRight b ≤ posetJoin.ofLeft x ∧
        posetJoin.ofLeft x ≤ (posetJoin.ofRight b' : posetJoin β γ)
        then (-1 : ℤ) ^ posetRank (posetJoin.ofLeft x : posetJoin β γ) else 0) = 0 :=
      sum_eq_zero fun x _ => if_neg fun h => posetJoin.not_ofRight_le_ofLeft _ _ h.1
    rw [hL, zero_add]
    simp only [posetJoin.ofRight_le_ofRight, hρr]
    rw [sum_subtype_ne_bot (fun y : γ => if (b : γ) ≤ y ∧ y ≤ (b' : γ)
      then (-1 : ℤ) ^ (p - 1 + posetRank y) else 0)]
    have := hsγ _ _ (posetJoin.ofRight_lt_ofRight.1 hst)
    rw [sum_Icc_eq_sum_ite] at this
    simp only [pow_add, ← mul_ite_zero, ← mul_sum, this, mul_zero, zero_sub,
      if_neg fun h : (b : γ) ≤ ⊥ ∧ ⊥ ≤ (b' : γ) => b.2 (le_bot_iff.1 h.1), neg_zero]

/-- (3.87), in `ab`-index form: for `P, Q` graded with `0̂, 1̂` of rank `≥ 1`,
`Ψ_{P * Q} = Ψ_P Ψ_Q` (hence `Φ_{P * Q} = Φ_P Φ_Q` for Eulerian `P, Q`). -/
@[enumerative_combinatorics "lem_3_17_p362_join_ab"]
theorem posetABIndex_posetJoin [PartialOrder β] [PartialOrder γ] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] [BoundedOrder β]
    [BoundedOrder γ] [Nontrivial β] [Nontrivial γ] {p q : ℕ} (hβ : IsGradedOfRank β p)
    (hγ : IsGradedOfRank γ q) :
    posetABIndex (posetJoin β γ) = posetABIndex β * posetABIndex γ := by
  have htβ : posetRank (⊤ : β) = p := (isGradedOfRank_iff.1 hβ).2.2 ⊤ isMax_top
  have htγ : posetRank (⊤ : γ) = q := (isGradedOfRank_iff.1 hγ).2.2 ⊤ isMax_top
  have hp := one_le_of_isGradedOfRank hβ
  have hq := one_le_of_isGradedOfRank hγ
  have htJ : posetRank (⊤ : posetJoin β γ) = p + q - 1 := by
    rw [posetJoin.top_eq_ofRight, posetJoin.posetRank_ofRight hβ hγ]
    change p - 1 + posetRank (⊤ : γ) = p + q - 1
    omega
  unfold posetABIndex
  rw [htJ, htβ, htγ]
  have hIcc : Icc 1 (p + q - 1 - 1) = Icc 1 (p - 1) ∪ (Icc 1 (q - 1)).image (· + (p - 1)) := by
    ext x
    simp only [mem_union, mem_Icc, mem_image]
    constructor
    · intro h
      by_cases hx : x ≤ p - 1
      · exact Or.inl ⟨h.1, hx⟩
      · exact Or.inr ⟨x - (p - 1), ⟨by omega, by omega⟩, by omega⟩
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact ⟨h.1, by omega⟩
      · exact ⟨by omega, by omega⟩
  rw [hIcc, sum_powerset_union_image_add (fun x hx => (mem_Icc.1 hx).2)
    (fun x hx => (mem_Icc.1 hx).1), sum_mul_sum]
  refine sum_congr rfl fun S₁ hS₁ => sum_congr rfl fun S₂ hS₂ => ?_
  rw [mem_powerset] at hS₁ hS₂
  have h₁ : ∀ x ∈ S₁, x ≤ p - 1 := fun x hx => (mem_Icc.1 (hS₁ hx)).2
  have h₂ : ∀ x ∈ S₂, 1 ≤ x := fun x hx => (mem_Icc.1 (hS₂ hx)).1
  rw [posetJoin.flagH_union_image_add hβ hγ h₁ h₂, charMonomial_union_image_add hp hq h₁ h₂,
    smul_mul_smul_comm]

end Join

/-! ### Eulerian posets via alternating sums -/

/-- A finite graded poset `P` with `0̂, 1̂` is Eulerian if and only if
`∑_{u ∈ [s,t]} (-1)^{ρ(u)} = 0` for all `s < t`. -/
@[enumerative_combinatorics "lem_3_17_p362_eulerian_iff_alt_sum"]
theorem isEulerian_iff_sum_Icc_neg_one_pow_posetRank {α : Type*} [PartialOrder α] [Fintype α]
    [DecidableEq α] [LocallyFiniteOrder α] [BoundedOrder α] {n : ℕ} (hn : IsGradedOfRank α n) :
    IsEulerian α ↔ ∀ s t : α, s < t → ∑ u ∈ Finset.Icc s t, (-1 : ℤ) ^ posetRank u = 0 :=
  isEulerian_iff_forall_sum_Icc_neg_one_pow_eq_zero hn

/-! ### Polygons and `B_2` -/

/-- For `m ≥ 3`, the face lattice `Q_m` of an `m`-gon is Eulerian of rank `3`. -/
@[enumerative_combinatorics "lem_3_17_p362_polygon_eulerian"]
theorem isEulerian_polygon (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    IsEulerian (Polygon m) ∧ IsGradedOfRank (Polygon m) 3 :=
  ⟨Polygon.isEulerian_of_three_le hm, (Polygon.isGradedOfRank_three_and_posetRank hm).1⟩

/-- For `m ≥ 3`, `Φ_{Q_m}(c,d) = c² + (m - 2)d`, i.e. `Ψ_{Q_m} = cdSubst (c² + (m - 2)d)`. -/
@[enumerative_combinatorics "lem_3_17_p362_polygon_cd"]
theorem posetABIndex_polygon (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    posetABIndex (Polygon m) =
      cdSubst (FreeAlgebra.ι ℤ CDLetter.c * FreeAlgebra.ι ℤ CDLetter.c +
        (m - 2) • FreeAlgebra.ι ℤ CDLetter.d) := by
  have hρ := (Polygon.isGradedOfRank_three_and_posetRank hm).2
  rw [posetABIndex_of_posetRank_top_eq_three (by rw [hρ, Polygon.faceRank_top]),
    flagH_empty_eq_one, flagH_singleton, flagH_singleton, flagH_pair (by norm_num),
    Polygon.flagF_singleton_one hm, Polygon.flagF_singleton_two hm,
    Polygon.flagF_pair_one_two hm]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp only [map_add, map_mul, map_nsmul, cdSubst, FreeAlgebra.lift_ι_apply,
    Nat.add_sub_cancel]
  push_cast
  simp only [add_mul, mul_add, add_smul, one_smul, smul_add, sub_smul, natCast_zsmul,
    two_mul]
  abel

/-- The boolean algebra `B_2` is Eulerian of rank `2` and `Φ_{B_2} = c`, i.e.
`Ψ_{B_2} = a + b = cdSubst c`. -/
@[enumerative_combinatorics "lem_3_17_p363_boolean_two"]
theorem isEulerian_finset_fin_two :
    IsEulerian (Finset (Fin 2)) ∧ IsGradedOfRank (Finset (Fin 2)) 2 ∧
      posetABIndex (Finset (Fin 2)) = cdSubst (FreeAlgebra.ι ℤ CDLetter.c) := by
  refine ⟨isEulerian_finset_fin 2, isGradedOfRank_finset 2, ?_⟩
  have hmono : StrictMono (posetRank : Finset (Fin 2) → ℕ) := fun x y h => by
    rw [posetRank_finset, posetRank_finset]
    exact card_lt_card h
  have h1 : flagF (Finset (Fin 2)) {1} = 2 := by
    rw [flagF_singleton_eq_card hmono ⟨{0}, by rw [posetRank_finset]; rfl⟩,
      Nat.card_congr (Equiv.subtypeEquivRight (q := fun x : Finset (Fin 2) => x.card = 1)
        fun x => by rw [posetRank_finset]),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  rw [posetABIndex_of_posetRank_top_eq_two (by rw [posetRank_finset]; rfl), flagH_empty_eq_one,
    flagH_singleton, h1]
  simp [cdSubst]

/-! ### The posets `P_w` and Theorem 3.17.2 -/

/-- `h_1 h_2 ⋯ h_r` for a `cd`-word `w = e_1 ⋯ e_r`, where `h_i = c` if `e_i = c` and
`h_i = c² + (m - 2)d` if `e_i = d`: the `cd`-index of `P_w = Q_1 * ⋯ * Q_r`
(`Q_i = B_2` or `Q_m`). -/
noncomputable def polygonCDProduct (m : ℕ) (w : List CDLetter) : FreeAlgebra ℤ CDLetter :=
  (w.map fun x => match x with
    | .c => FreeAlgebra.ι ℤ CDLetter.c
    | .d => FreeAlgebra.ι ℤ CDLetter.c * FreeAlgebra.ι ℤ CDLetter.c +
        (m - 2) • FreeAlgebra.ι ℤ CDLetter.d).prod

/-- For every `cd`-word `w` of weight `n - 1` and every `m ≥ 3` there is an Eulerian poset `P_w`
of rank `n` (an iterated join of copies of `B_2` and `Q_m`) with
`Φ_{P_w} = h_1 ⋯ h_r` (`polygonCDProduct m w`). The rank is written `cdWeight w + 1`. -/
@[enumerative_combinatorics "lem_3_17_p363_cd_poset"]
theorem exists_isEulerian_posetABIndex_eq_polygonCDProduct (w : List CDLetter) (m : ℕ)
    (hm : 3 ≤ m) :
    ∃ (β : Type) (_ : PartialOrder β) (_ : Fintype β) (_ : DecidableEq β) (_ : DecidableLE β)
      (_ : LocallyFiniteOrder β) (_ : BoundedOrder β),
      IsEulerian β ∧ IsGradedOfRank β (cdWeight w + 1) ∧
        posetABIndex β = cdSubst (polygonCDProduct m w) := by
  have : NeZero m := ⟨by omega⟩
  induction w with
  | nil =>
    refine ⟨Finset (Fin 1), inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, isEulerian_finset_fin 1,
      by simpa [cdWeight] using isGradedOfRank_finset 1, ?_⟩
    rw [posetABIndex, posetRank_finset]
    simp [polygonCDProduct, charMonomial, flagH_empty_eq_one]
  | cons x w ih =>
    obtain ⟨β, _, _, _, _, _, _, hE, hG, hΨ⟩ := ih
    have : Nontrivial β := nontrivial_of_isGradedOfRank hG (by omega)
    cases x with
    | c =>
      obtain ⟨hE₂, hG₂, hΨ₂⟩ := isEulerian_finset_fin_two
      refine ⟨posetJoin (Finset (Fin 2)) β, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, isEulerian_posetJoin hE₂ hE, ?_, ?_⟩
      · rw [cdWeight_cons_c, show cdWeight w + 1 + 1 = 2 + (cdWeight w + 1) - 1 by omega]
        exact isGradedOfRank_posetJoin hG₂ hG
      · rw [posetABIndex_posetJoin hG₂ hG, hΨ₂, hΨ, ← map_mul]
        simp [polygonCDProduct]
    | d =>
      obtain ⟨hE₃, hG₃⟩ := isEulerian_polygon m hm
      have : Nontrivial (Polygon m) := nontrivial_of_isGradedOfRank hG₃ (by norm_num)
      refine ⟨posetJoin (Polygon m) β, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, isEulerian_posetJoin hE₃ hE, ?_, ?_⟩
      · rw [cdWeight_cons_d, show cdWeight w + 2 + 1 = 3 + (cdWeight w + 1) - 1 by omega]
        exact isGradedOfRank_posetJoin hG₃ hG
      · rw [posetABIndex_posetJoin hG₃ hG, posetABIndex_polygon m hm, hΨ, ← map_mul]
        simp [polygonCDProduct]

/-- `polygonCDProduct (n + 2) w` is a polynomial in `n` of degree the number `k` of `d`'s in `w`,
with leading coefficient `w`. -/
private theorem exists_coeff_polygonCDProduct (w : List CDLetter) :
    ∃ a : ℕ → FreeAlgebra ℤ CDLetter, a (w.count .d) = cdMonomial w ∧
      (∀ j, w.count .d < j → a j = 0) ∧
      ∀ n : ℕ, polygonCDProduct (n + 2) w =
        ∑ j ∈ range (w.count .d + 1), ((n : ℤ) ^ j) • a j := by
  induction w with
  | nil =>
    refine ⟨fun j => if j = 0 then 1 else 0, by simp [cdMonomial], fun j hj => ?_,
      fun n => by simp [polygonCDProduct]⟩
    simp only [List.count_nil] at hj
    simp [Nat.pos_iff_ne_zero.1 hj]
  | cons x w ih =>
    obtain ⟨a, ha, ha0, hP⟩ := ih
    cases x with
    | c =>
      refine ⟨fun j => FreeAlgebra.ι ℤ CDLetter.c * a j, ?_, fun j hj => ?_, fun n => ?_⟩
      · simp [ha, cdMonomial]
      · simp only [List.count_cons, beq_iff_eq, reduceCtorEq, if_false, add_zero] at hj
        simp [ha0 j hj]
      · have h : polygonCDProduct (n + 2) (CDLetter.c :: w) =
            FreeAlgebra.ι ℤ CDLetter.c * polygonCDProduct (n + 2) w := by
          simp [polygonCDProduct]
        rw [h, hP n, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
    | d =>
      refine ⟨fun j => FreeAlgebra.ι ℤ CDLetter.c * FreeAlgebra.ι ℤ CDLetter.c * a j +
        (if j = 0 then 0 else FreeAlgebra.ι ℤ CDLetter.d * a (j - 1)), ?_, fun j hj => ?_,
        fun n => ?_⟩
      · simp [ha, ha0, cdMonomial]
      · simp only [List.count_cons, beq_iff_eq, if_true] at hj
        simp [ha0 j (by omega), ha0 (j - 1) (by omega)]
      · have h : polygonCDProduct (n + 2) (CDLetter.d :: w) =
            (FreeAlgebra.ι ℤ CDLetter.c * FreeAlgebra.ι ℤ CDLetter.c +
              (n : ℤ) • FreeAlgebra.ι ℤ CDLetter.d) * polygonCDProduct (n + 2) w := by
          simp [polygonCDProduct]
        rw [h, hP n, add_mul, Finset.mul_sum, Finset.mul_sum]
        simp only [List.count_cons, beq_iff_eq, if_true, smul_add, Finset.sum_add_distrib]
        rw [Finset.sum_range_succ _ (w.count .d + 1), Finset.sum_range_succ' _ (w.count .d + 1)]
        simp only [ha0 _ (Nat.lt_succ_self _), mul_zero, smul_zero, add_zero, if_true,
          Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, pow_succ, mul_comm]

/-- The leading term of `Φ_{P_w(m)} = m^k w + O(m^{k-1})` (`k` the number of `d`'s): the span of
the `Φ_{P_w(m)}`, `m ≥ 3`, contains `w`. Over `ℤ` this says that a nonzero integer multiple of
`w` is an integral combination of the `polygonCDProduct m w`, `m ≥ 3` (equivalently, `w` lies
in their `ℚ`-span); it replaces the book's "arbitrarily large coefficient" argument. -/
@[enumerative_combinatorics "lem_3_17_p363_leading"]
theorem exists_smul_cdMonomial_mem_span_polygonCDProduct (w : List CDLetter) :
    ∃ k : ℤ, k ≠ 0 ∧ k • cdMonomial w ∈
      Submodule.span ℤ (Set.range fun m : {m : ℕ // 3 ≤ m} => polygonCDProduct m.1 w) := by
  obtain ⟨a, ha, -, hP⟩ := exists_coeff_polygonCDProduct w
  set K := w.count .d
  set V := Matrix.vandermonde (fun i : Fin (K + 1) => ((i : ℕ) : ℤ) + 1)
  refine ⟨V.det, ?_, ?_⟩
  · rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j h
    simpa [Fin.ext_iff] using h
  · have key : V.det • cdMonomial w = ∑ i : Fin (K + 1),
        V.adjugate (Fin.last K) i • polygonCDProduct ((i : ℕ) + 1 + 2) w := by
      simp_rw [hP, Finset.smul_sum, smul_smul, Finset.sum_range (fun j => _)]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]
      have hV : ∀ j : Fin (K + 1), ∑ i : Fin (K + 1),
          V.adjugate (Fin.last K) i * (((i : ℕ) + 1 : ℕ) : ℤ) ^ (j : ℕ) =
            (V.adjugate * V) (Fin.last K) j := fun j => by
        simp [Matrix.mul_apply, V, Matrix.vandermonde_apply]
      simp_rw [hV, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      simp [ha]
    rw [key]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨(i : ℕ) + 1 + 2, by omega⟩, rfl⟩)

/-- If `w` has weight `n - 1`, every integral combination `x` of the `Φ_{P_w(m)}` has
`cdSubst x = ∑_S z(S) u_S` for an integer vector `z` lying (as a real vector) in `𝓕_n`. -/
theorem exists_abCombination_eq_cdSubst_of_mem_span {n : ℕ} {w : List CDLetter}
    (hw : cdWeight w + 1 = n) {x : FreeAlgebra ℤ CDLetter}
    (hx : x ∈ Submodule.span ℤ
      (Set.range fun m : {m : ℕ // 3 ≤ m} => polygonCDProduct m.1 w)) :
    ∃ z : ↥(Icc 1 (n - 1)).powerset → ℤ, abCombination n z = cdSubst x ∧
      (fun S => (z S : ℝ)) ∈ flagHSpan n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨β, _, _, _, _, _, _, hE, hG, hΨ⟩ :=
      exists_isEulerian_posetABIndex_eq_polygonCDProduct w m.1 m.2
    rw [hw] at hG
    exact ⟨fun S => flagH β S.1, by rw [abCombination_flagH hG, hΨ],
      Submodule.subset_span ⟨β, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, hE, hG, rfl⟩⟩
  | zero =>
    refine ⟨0, by simp, ?_⟩
    convert (flagHSpan n).zero_mem using 1
    funext S
    simp
  | add x y _ _ hx hy =>
    obtain ⟨z₁, h₁, m₁⟩ := hx
    obtain ⟨z₂, h₂, m₂⟩ := hy
    refine ⟨z₁ + z₂, by rw [map_add, h₁, h₂, map_add], ?_⟩
    convert add_mem m₁ m₂ using 1
    funext S
    simp
  | smul a x _ hx =>
    obtain ⟨z, h, hm⟩ := hx
    refine ⟨a • z, by rw [map_smul, h, map_smul], ?_⟩
    convert (flagHSpan n).smul_mem (a : ℝ) hm using 1
    funext S
    simp

/-- Theorem 3.17.2, first part: for `n ≥ 1`, `dim 𝓕_n = F_n`. -/
@[enumerative_combinatorics "thm_3_17_2a"]
theorem finrank_flagHSpan (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (flagHSpan n) = Nat.fib n := by
  set W := cdWordsOfWeight (n - 1)
  have hex : ∀ w : W, ∃ k : ℤ, k ≠ 0 ∧ ∃ z : ↥(Icc 1 (n - 1)).powerset → ℤ,
      abCombination n z = k • cdSubst (cdMonomial w.1) ∧
        (fun S => (z S : ℝ)) ∈ flagHSpan n := by
    intro w
    obtain ⟨k, hk, hmem⟩ := exists_smul_cdMonomial_mem_span_polygonCDProduct w.1
    have hw : cdWeight w.1 + 1 = n := by
      rw [mem_cdWordsOfWeight_iff.1 w.2]
      omega
    obtain ⟨z, hz, hzm⟩ := exists_abCombination_eq_cdSubst_of_mem_span hw hmem
    exact ⟨k, hk, z, by rw [hz, map_zsmul], hzm⟩
  choose k hk z hz hzm using hex
  have hliZ : LinearIndependent ℤ z := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 := congrArg (abCombination n) hg
    simp only [map_sum, map_smul, hz, map_zero, smul_smul] at h1
    have h2 : cdSubst (∑ j ∈ s, (g j * k j) • cdMonomial j.1) = 0 := by
      simpa [map_sum] using h1
    rw [← map_zero cdSubst] at h2
    have h3 := congrArg (coeffW · i.1) (cdSubst_injective h2)
    simp only [coeffW_sum, coeffW_zsmul, cdMonomial,
      coeffW_prod_map_ι, coeffW_zero] at h3
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (fun h => hj (Subtype.ext h)),
      mul_zero]) (fun h => absurd hi h), if_pos rfl, mul_one] at h3
    exact (mul_eq_zero.1 h3).resolve_right (hk i)
  refine le_antisymm (finrank_flagHSpan_le n hn) ?_
  calc Nat.fib n = Fintype.card W := by
        rw [Fintype.card_coe, card_cdWordsOfWeight, Nat.sub_add_cancel hn]
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun w => algebraMap ℤ ℝ ∘ z w)) :=
        (finrank_span_eq_card (linearIndependent_algebraMap_comp_iff.2 hliZ)).symm
    _ ≤ Module.finrank ℝ (flagHSpan n) :=
        Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hzm))

/-- Theorem 3.17.2, second part: for `n ≥ 1`, `dim 𝓖_n = F_n - 1`. -/
@[enumerative_combinatorics "thm_3_17_2b"]
theorem finrank_direction_flagHAffineSpan (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (flagHAffineSpan n).direction = Nat.fib n - 1 := by
  rw [flagHAffineSpan, direction_affineSpan]
  have hF := finrank_flagHSpan n hn
  have hpos : 0 < Nat.fib n := Nat.fib_pos.2 hn
  rcases (eulerianFlagH n).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [flagHSpan, h, Submodule.span_empty, finrank_bot] at hF
    omega
  · have h := finrank_vectorSpan_eulerianFlagH_add_one hp
    omega

end EnumerativeCombinatorics
