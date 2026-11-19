/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricGroupCharacter.WreathCycles

/-!
# The normalizer of `𝔖_k^m` is `𝔖_k § 𝔖_m`

Appendix 2 of Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
p. 449. Transporting along `[m] × [k] ≃ [k m]`, `(i, b) ↦ k i + b`, the Young subgroup
`𝔖_{(k, …, k)}` becomes the group `fstSubgroup k m` of permutations of `[m] × [k]` preserving the
first coordinate, and the block embedding becomes the action `wreathProdHom` of `𝔖_k § 𝔖_m` on
`[m] × [k]`. There the base group maps onto `fstSubgroup k m`, and a permutation normalizing
`fstSubgroup k m` permutes the fibres `{i} × [k]` (each fibre is an orbit of `fstSubgroup k m`),
hence comes from the wreath product.

## Main results

* `wreathToPerm_base_range`: the base group maps onto `𝔖_{(k, …, k)}`;
* `wreathToPerm_injective_and_range`: the block embedding is injective with image
  the normalizer of `𝔖_{(k, …, k)}`;
* `exists_rat_wreathChar`: rational characters `χ`, `θ` give a rational `χ § θ`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Chapter 7, Appendix 2, p. 449
-/

@[expose] public section

namespace EnumerativeCombinatorics

section WreathNormalizer

variable {k m : ℕ}

/-- A permutation applied to the image of `x` under its inverse gives `x`. -/
theorem perm_apply_inv_self {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

/-- The inverse of a permutation applied to the image of `x` gives `x`. -/
theorem perm_inv_apply_self {α : Type*} (f : Equiv.Perm α) (x : α) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

/-- The permutations of `[m] × [k]` preserving the first coordinate. -/
def fstSubgroup (k m : ℕ) : Subgroup (Equiv.Perm (Fin m × Fin k)) where
  carrier := {y | ∀ p, (y p).1 = p.1}
  one_mem' _ := rfl
  mul_mem' {y z} hy hz p := by
    rw [Equiv.Perm.mul_apply, hy, hz]
  inv_mem' {y} hy p := by
    rw [← hy (y⁻¹ p), perm_apply_inv_self]

/-- A permutation lies in `fstSubgroup k m` iff it fixes the first coordinate of every point. -/
theorem mem_fstSubgroup {y : Equiv.Perm (Fin m × Fin k)} :
    y ∈ fstSubgroup k m ↔ ∀ p, (y p).1 = p.1 := Iff.rfl

/-- The action of `x : Wreath k m` on `[m] × [k]` sends `(i, b)` to
`(x.right i, x.left (x.right i) b)`. -/
theorem wreathProdHom_apply (x : Wreath k m) (p : Fin m × Fin k) :
    wreathProdHom k m x p = (x.right p.1, x.left (x.right p.1) p.2) := rfl

/-- The block embedding `wreathToPerm k m` is the action `wreathProdHom k m` transported along
`wreathBlockEquiv k m`. -/
theorem wreathToPerm_eq_comp :
    wreathToPerm k m =
      (Equiv.permCongrHom (wreathBlockEquiv k m)).toMonoidHom.comp (wreathProdHom k m) := rfl

/-- The equivalence `wreathBlockEquiv k m` sends `(i, b)` to `b + k i`. -/
theorem wreathBlockEquiv_val (p : Fin m × Fin k) :
    (wreathBlockEquiv k m p : ℕ) = p.2 + k * p.1 := by
  simp [wreathBlockEquiv, finProdFinEquiv_apply_val]

/-- For `0 < k`, the image of `(i, b)` under `wreathBlockEquiv k m`, divided by `k`, is `i`. -/
theorem wreathBlockEquiv_val_div (hk : 0 < k) (p : Fin m × Fin k) :
    (wreathBlockEquiv k m p : ℕ) / k = p.1 := by
  rw [wreathBlockEquiv_val, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt p.2.isLt, zero_add]

/-- The index of the block of `(k, …, k)` containing `j` is `⌊j / k⌋`. -/
theorem blockComposition_index_val (hk : 0 < k) (j : Fin (k * m)) :
    ((blockComposition k m hk).index j : ℕ) = j / k := by
  set c := blockComposition k m hk
  have hlen : c.length = m := by simp [c, blockComposition, Composition.length]
  have hsize (i : ℕ) (hi : i ≤ m) : c.sizeUpTo i = i * k := by
    change ((List.replicate m k).take i).sum = i * k
    rw [List.take_replicate, List.sum_replicate, min_eq_left hi, smul_eq_mul]
  have hi : (c.index j : ℕ) < m := (c.index j).isLt.trans_eq hlen
  have h1 := c.sizeUpTo_index_le j
  have h2 := c.lt_sizeUpTo_index_succ j
  rw [hsize _ hi.le] at h1
  rw [Fin.val_succ, hsize _ hi] at h2
  exact (Nat.div_eq_of_lt_le h1 h2).symm

/-- A permutation of `[k m]` lies in the Young subgroup `𝔖_{(k, …, k)}` iff its transport to
`[m] × [k]` along `wreathBlockEquiv k m` lies in `fstSubgroup k m`. -/
theorem mem_youngSubgroup_iff (hk : 0 < k) (w : Equiv.Perm (Fin (k * m))) :
    w ∈ youngSubgroup (blockComposition k m hk) ↔
      (Equiv.permCongrHom (wreathBlockEquiv k m)).symm w ∈ fstSubgroup k m := by
  set e := wreathBlockEquiv k m
  have hsymm (p : Fin m × Fin k) :
      (Equiv.permCongrHom e).symm w p = e.symm (w (e p)) := rfl
  have hblk (j : Fin (k * m)) : (j : ℕ) / k = (e.symm j).1 := by
    conv_lhs => rw [← e.apply_symm_apply j]
    exact wreathBlockEquiv_val_div hk _
  change (∀ j, _ = _) ↔ ∀ p, _ = _
  simp only [Fin.ext_iff, blockComposition_index_val hk, hsymm, hblk]
  exact ⟨fun h p => by simpa using h (e p), fun h j => by simpa using h (e.symm j)⟩

/-- The Young subgroup `𝔖_{(k, …, k)}` is the transport of `fstSubgroup k m`. -/
theorem youngSubgroup_eq_map (hk : 0 < k) :
    youngSubgroup (blockComposition k m hk) =
      (fstSubgroup k m).map (Equiv.permCongrHom (wreathBlockEquiv k m)).toMonoidHom := by
  ext w
  rw [Subgroup.mem_map_equiv, mem_youngSubgroup_iff]

/-- The base group acts on `[m] × [k]` as exactly the permutations preserving the first
coordinate. -/
theorem range_wreathProdHom_comp_inl :
    ((wreathProdHom k m).comp SemidirectProduct.inl).range = fstSubgroup k m := by
  ext y
  constructor
  · rintro ⟨f, rfl⟩ p
    rfl
  · intro hy
    have hy' := (fstSubgroup k m).inv_mem hy
    have hfib (y : Equiv.Perm (Fin m × Fin k)) (hy : y ∈ fstSubgroup k m) (i : Fin m)
        (b : Fin k) : ((i, (y (i, b)).2) : Fin m × Fin k) = y (i, b) :=
      Prod.ext (hy (i, b)).symm rfl
    refine ⟨fun i => ⟨fun b => (y (i, b)).2, fun b => (y⁻¹ (i, b)).2, fun b => ?_,
      fun b => ?_⟩, ?_⟩
    · simp only
      rw [hfib y hy, perm_inv_apply_self]
    · simp only
      rw [hfib _ hy', perm_apply_inv_self]
    · ext p
      · exact congrArg Fin.val (hy p).symm
      · rfl

/-- The action of `𝔖_k § 𝔖_m` on `[m] × [k]` is faithful when `k > 0`. -/
theorem wreathProdHom_injective (hk : 0 < k) : Function.Injective (wreathProdHom k m) := by
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  have h (p : Fin m × Fin k) : wreathProdHom k m x p = p := Equiv.congr_fun hx p
  have hr (i : Fin m) : x.right i = i := congrArg Prod.fst (h (i, ⟨0, hk⟩))
  refine SemidirectProduct.ext (funext fun i => Equiv.ext fun b => ?_) (Equiv.ext hr)
  simpa [wreathProdHom_apply, hr] using congrArg Prod.snd (h (i, b))

/-- The image of `𝔖_k § 𝔖_m` in the permutations of `[m] × [k]` normalizes `fstSubgroup k m`. -/
theorem range_wreathProdHom_le_normalizer :
    (wreathProdHom k m).range ≤ Subgroup.normalizer (fstSubgroup k m : Set _) := by
  rintro _ ⟨x, rfl⟩
  refine Subgroup.mem_normalizer_iff.2 fun h => ?_
  set W := wreathProdHom k m x
  have hW (q : Fin m × Fin k) : (W q).1 = x.right q.1 := rfl
  have hWinv (q : Fin m × Fin k) : (W⁻¹ q).1 = x.right⁻¹ q.1 := by
    rw [← map_inv]
    rfl
  refine ⟨fun hh p => ?_, fun hh q => x.right.injective ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hW, hh, hWinv, perm_apply_inv_self]
  · simpa only [Equiv.Perm.mul_apply, perm_inv_apply_self, hW] using hh (W q)

/-- A permutation normalizing `fstSubgroup k m` maps each fibre `{i} × [k]` into one fibre. -/
theorem fst_apply_eq_of_mem_normalizer {W : Equiv.Perm (Fin m × Fin k)}
    (hW : W ∈ Subgroup.normalizer (fstSubgroup k m : Set _)) (i : Fin m) (b b' : Fin k) :
    (W (i, b')).1 = (W (i, b)).1 := by
  rw [Subgroup.mem_normalizer_iff] at hW
  have hs : Equiv.swap (i, b) (i, b') ∈ fstSubgroup k m := by
    intro p
    rcases eq_or_ne p (i, b) with rfl | h1
    · simp
    rcases eq_or_ne p (i, b') with rfl | h2
    · simp
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have := (hW _).1 hs (W (i, b))
  rwa [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, perm_inv_apply_self,
    Equiv.swap_apply_left] at this

/-- Every permutation normalizing `fstSubgroup k m` comes from `𝔖_k § 𝔖_m`, when `k > 0`. -/
theorem normalizer_le_range_wreathProdHom (hk : 0 < k) :
    Subgroup.normalizer (fstSubgroup k m : Set _) ≤ (wreathProdHom k m).range := by
  intro W hW
  have hW' := (Subgroup.normalizer _).inv_mem hW
  let b₀ : Fin k := ⟨0, hk⟩
  have hu (V V' : Equiv.Perm (Fin m × Fin k))
      (hV' : V' ∈ Subgroup.normalizer (fstSubgroup k m : Set _))
      (hVV' : ∀ q, V' (V q) = q) (i : Fin m) : (V' ((V (i, b₀)).1, b₀)).1 = i := by
    rw [fst_apply_eq_of_mem_normalizer hV' _ (V (i, b₀)).2 b₀, Prod.mk.eta, hVV']
  let U : Equiv.Perm (Fin m) :=
    { toFun := fun i => (W (i, b₀)).1
      invFun := fun j => (W⁻¹ (j, b₀)).1
      left_inv := hu W W⁻¹ hW' (perm_inv_apply_self W)
      right_inv := hu W⁻¹ W hW (perm_apply_inv_self W) }
  have hUW (p : Fin m × Fin k) : (W p).1 = U p.1 :=
    fst_apply_eq_of_mem_normalizer hW p.1 b₀ p.2
  have hUWinv (p : Fin m × Fin k) : (W⁻¹ p).1 = U⁻¹ p.1 :=
    fst_apply_eq_of_mem_normalizer hW' p.1 b₀ p.2
  let f : Fin m → Equiv.Perm (Fin k) := fun j =>
    { toFun := fun b => (W (U⁻¹ j, b)).2
      invFun := fun b => (W⁻¹ (j, b)).2
      left_inv := fun b => by
        have : ((j, (W (U⁻¹ j, b)).2) : Fin m × Fin k) = W (U⁻¹ j, b) :=
          Prod.ext (by simp [hUW]) rfl
        simp only
        rw [this, perm_inv_apply_self]
      right_inv := fun b => by
        have : ((U⁻¹ j, (W⁻¹ (j, b)).2) : Fin m × Fin k) = W⁻¹ (j, b) :=
          Prod.ext (hUWinv (j, b)).symm rfl
        simp only
        rw [this, perm_apply_inv_self] }
  refine ⟨⟨f, U⟩, Equiv.ext fun p => ?_⟩
  rw [wreathProdHom_apply]
  refine Prod.ext (hUW p).symm ?_
  change (W (U⁻¹ (U p.1), p.2)).2 = (W p).2
  rw [perm_inv_apply_self]

/-- The image of the base group `𝔖_k^m = {(f, 1)}` of `𝔖_k § 𝔖_m` under the block embedding is
the Young subgroup `𝔖_{(k, …, k)}` of `𝔖_{km}`. -/
@[enumerative_combinatorics "lem_7A2_p449_young_subgroup_base"]
theorem wreathToPerm_base_range (hk : 0 < k) :
    ((wreathToPerm k m).comp SemidirectProduct.inl).range =
      youngSubgroup (blockComposition k m hk) := by
  rw [wreathToPerm_eq_comp, MonoidHom.comp_assoc, MonoidHom.range_comp,
    range_wreathProdHom_comp_inl, youngSubgroup_eq_map]

/-- The block embedding of `𝔖_k § 𝔖_m` into `𝔖_{km}` is injective, and its image is the
normalizer `N(𝔖_k^m)` of the Young subgroup `𝔖_k^m = 𝔖_{(k, …, k)}`; thus
`N(𝔖_k^m) ≅ 𝔖_k § 𝔖_m`. -/
@[enumerative_combinatorics "lem_7A2_p449_normalizer"]
theorem wreathToPerm_injective_and_range (hk : 0 < k) :
    Function.Injective (wreathToPerm k m) ∧
      (wreathToPerm k m).range =
        Subgroup.normalizer
          (youngSubgroup (blockComposition k m hk) : Set (Equiv.Perm (Fin (k * m)))) := by
  refine ⟨(Equiv.permCongrHom (wreathBlockEquiv k m)).injective.comp (wreathProdHom_injective hk),
    ?_⟩
  rw [wreathToPerm_eq_comp, MonoidHom.range_comp, youngSubgroup_eq_map,
    ← Subgroup.map_equiv_normalizer_eq,
    le_antisymm range_wreathProdHom_le_normalizer (normalizer_le_range_wreathProdHom hk)]

/-- If the characters `χ` of `σ` and `θ` of `ρ` take rational values, then so does the character
`χ § θ` of `σ § ρ`. -/
@[enumerative_combinatorics "lem_7A2_p449_wreath_char_rat"]
theorem exists_rat_wreathChar (σ : FDRep ℂ (Equiv.Perm (Fin k)))
    (ρ : FDRep ℂ (Equiv.Perm (Fin m))) (χ : Equiv.Perm (Fin k) → ℚ)
    (hχ : ∀ w, (χ w : ℂ) = σ.character w) (θ : Equiv.Perm (Fin m) → ℚ)
    (hθ : ∀ v, (θ v : ℂ) = ρ.character v) :
    ∃ ψ : Wreath k m → ℚ, ∀ x, (ψ x : ℂ) = wreathChar σ ρ x := by
  choose R hR using fun v : Equiv.Perm (Fin m) => exists_isCycleReps v
  refine ⟨fun x => θ x.right * ∏ i ∈ R x.right, χ (wreathCycleProduct x i), fun x => ?_⟩
  rw [wreathChar_eq_prod σ ρ x (hR x.right)]
  push_cast
  simp only [hθ, hχ]

end WreathNormalizer

end EnumerativeCombinatorics
