/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.LatticePath.PathSwitching
public import EnumerativeCombinatorics.LatticePath.RightDownPath
public import EnumerativeCombinatorics.LatticePath.Splice

/-!
# Lattice paths and determinants (Section 2.7)

The weighted count (2.36) of `n`-paths of a given type, the path-switching involution, and
Theorem 2.7.1 of Stanley, *Enumerative Combinatorics* Vol. 1 (Lindström–Gessel–Viennot): when
`B(w(α), β, γ, w(δ))` is empty for every `w ≠ id`, the weight sum of the nonintersecting
`n`-paths of type `(α, β, γ, δ)` is `det [h(α_j - β_i; γ_i, δ_j)]`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {n : ℕ}

/-- The set `A(α, β, γ, δ)` of `n`-paths of a given type is finite. -/
@[enumerative_combinatorics "lem_2_7_p246_finite"]
theorem nPathsOfType_finite (α β γ δ : Fin n → ℕ) : (nPathsOfType α β γ δ).Finite := by
  rw [nPathsOfType_eq_pi]
  exact Set.Finite.pi fun i => rightDownPathsFrom_finite _ _ _ _

/-- The weighted sum of the lattice paths in `ℕ²` with steps `(1, 0)`, `(0, -1)` from `(b, c)` to
`(a, d)` is `h(a - b; c, d)`. -/
@[enumerative_combinatorics "lem_2_7_p246_path_weight"]
theorem finsum_pathWeight (a b c d : ℕ) :
    ∑ᶠ p ∈ {p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ | IsRightDownPath p ∧
        p.2 0 = ![(b : ℤ), c] ∧ p.2 (Fin.last p.1) = ![(a : ℤ), d]}, pathWeight p =
      chainSum ((a : ℤ) - b) c d :=
  finsum_pathWeight_rightDownPaths b c a d

/-- Equation (2.36): `A(α, β, γ, δ) = ∏ᵢ h(αᵢ - βᵢ; γᵢ, δᵢ)`. -/
@[enumerative_combinatorics "lem_2_7_p246_eq_2_36"]
theorem nPathsWeight_eq_prod (α β γ δ : Fin n → ℕ) :
    nPathsWeight α β γ δ = ∏ i, chainSum ((α i : ℤ) - β i) (γ i) (δ i) := by
  have hS i := rightDownPathsFrom_finite (α i) (β i) (γ i) (δ i)
  have h i : chainSum ((α i : ℤ) - β i) (γ i) (δ i) =
      ∑ p ∈ (hS i).toFinset, pathWeight p := by
    rw [← finsum_pathWeight, ← finsum_mem_eq_finite_toFinset_sum]
    rfl
  simp_rw [h, Finset.prod_univ_sum, nPathsWeight, nPathWeight, nPathsOfType_eq_pi]
  rw [← finsum_mem_coe_finset, Fintype.coe_piFinset]
  simp only [Set.Finite.coe_toFinset]

/-- Equation (2.38): the determinant `det [h(α_j - β_i; γ_i, δ_j)]` expands as
`∑_{w ∈ 𝔖_n} sgn(w) A(w(α), β, γ, w(δ))`. -/
@[enumerative_combinatorics "lem_2_7_p247_eq_2_38"]
theorem det_chainSum_eq_sum_sign_nPathsWeight (α β γ δ : Fin n → ℕ) :
    (Matrix.of fun i j => chainSum ((α j : ℤ) - β i) (γ i) (δ j)).det =
      ∑ w : Equiv.Perm (Fin n), (Equiv.Perm.sign w : ℤ) • nPathsWeight (α ∘ w) β γ (δ ∘ w) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Units.smul_def, nPathsWeight_eq_prod]
  simp [Matrix.transpose_apply, Matrix.of_apply]

/-- The switch of an intersecting `n`-path is intersecting. -/
@[enumerative_combinatorics "lem_2_7_p248_switch_intersecting"]
theorem isIntersecting_pathSwitch {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    (hL : IsIntersecting L) : IsIntersecting (pathSwitch L) := by
  obtain ⟨⟨i, j, s, t⟩, hd⟩ := exists_switchData_eq_some hL
  rw [pathSwitch_eq_of_switchData_eq_some hd]
  exact (switchData_eq_some_iff.1 hd).isIntersecting_update

/-- The canonical intersection data `(i, j, s, t)` of `L*` are those of `L` (for `n`-paths of
lattice paths in `ℕ²` with steps `(1, 0)`, `(0, -1)`). -/
@[enumerative_combinatorics "lem_2_7_p248_switch_data"]
theorem switchData_pathSwitch {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    (hL : ∀ k, IsRightDownPath (L k)) : switchData (pathSwitch L) = switchData L := by
  rcases hd : switchData L with _ | ⟨i, j, s, t⟩
  · rw [pathSwitch_eq_self_of_switchData_eq_none hd, hd]
  · rw [pathSwitch_eq_of_switchData_eq_some hd, switchData_eq_some_iff]
    exact (switchData_eq_some_iff.1 hd).update_splicePath hL

/-- Property (a) of the proof of Theorem 2.7.1: `L** = L`. -/
@[enumerative_combinatorics "lem_2_7_p248_switch_involutive"]
theorem pathSwitch_pathSwitch {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    (hL : ∀ k, IsRightDownPath (L k)) : pathSwitch (pathSwitch L) = L := by
  rcases hd : switchData L with _ | ⟨i, j, s, t⟩
  · rw [pathSwitch_eq_self_of_switchData_eq_none hd, pathSwitch_eq_self_of_switchData_eq_none hd]
  · have hd' := switchData_pathSwitch hL
    rw [hd] at hd'
    rw [pathSwitch_eq_of_switchData_eq_some hd']
    exact (switchData_eq_some_iff.1 hd).update_update_splicePath
      (pathSwitch_eq_of_switchData_eq_some hd)

/-- Property (b) of the proof of Theorem 2.7.1: `Λ(L*) = Λ(L)`. -/
@[simp, enumerative_combinatorics "lem_2_7_p248_switch_weight"]
theorem nPathWeight_pathSwitch (L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) :
    nPathWeight (pathSwitch L) = nPathWeight L := by
  unfold pathSwitch
  split
  · next i j s t hd =>
    obtain ⟨hij, hs, ht, hv⟩ := switchData_eq_some_basic hd
    have key : ∀ g : Fin n → MvPolynomial ℕ ℤ,
        ∏ k, g k = g i * g j * ∏ k ∈ (univ.erase i).erase j, g k := by
      intro g
      rw [mul_assoc, mul_prod_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ _⟩),
        mul_prod_erase _ _ (mem_univ _)]
    rw [nPathWeight, nPathWeight, key, key, Function.update_of_ne hij, Function.update_self,
      Function.update_self, prod_congr rfl (g := fun k => pathWeight (L k)) ?_]
    · rw [pathWeight_splicePath hv, pathWeight_splicePath hv.symm,
        pathWeight_eq_mul_of_le _ hs, pathWeight_eq_mul_of_le _ ht]
      ring
    · intro k hk
      obtain ⟨hkj, hki⟩ : k ≠ j ∧ k ≠ i := by simpa using hk
      rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  · rfl

/-- Property (c) of the proof of Theorem 2.7.1: if `L ∈ A(u(α), β, γ, u(δ))` is intersecting with
canonical data `(i, j, s, t)`, then `L* ∈ A(v(α), β, γ, v(δ))` with `v = u ∘ (i j)`. -/
@[enumerative_combinatorics "lem_2_7_p248_switch_sign"]
theorem pathSwitch_mem_nPathsOfType {α β γ δ : Fin n → ℕ} {u : Equiv.Perm (Fin n)}
    {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} {i j : Fin n} {s t : ℕ}
    (hL : L ∈ nPathsOfType (α ∘ u) β γ (δ ∘ u)) (hd : switchData L = some (i, j, s, t)) :
    pathSwitch L ∈
      nPathsOfType (α ∘ ⇑(u * Equiv.swap i j)) β γ (δ ∘ ⇑(u * Equiv.swap i j)) := by
  obtain ⟨hij, hs, ht, hst⟩ := switchData_spec_of_eq_some hd
  have hi := hL i
  have hj := hL j
  have hP := pathSwitch_eq_of_switchData_eq_some hd
  have key : ∀ {P Q : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} {a b c d : ℕ}, P = Q →
      IsRightDownPath Q ∧ Q.2 0 = ![(b : ℤ), c] ∧ Q.2 (Fin.last Q.1) = ![(a : ℤ), d] →
      IsRightDownPath P ∧ P.2 0 = ![(b : ℤ), c] ∧ P.2 (Fin.last P.1) = ![(a : ℤ), d] := by
    rintro P Q a b c d rfl h
    exact h
  intro k
  simp only [Function.comp_apply, Equiv.Perm.mul_apply]
  by_cases hkj : k = j
  · subst hkj
    rw [Equiv.swap_apply_right]
    refine key (by rw [hP, Function.update_self]) ?_
    exact ⟨isRightDownPath_splicePath_of_meet hj.1 hi.1 ht hs hst.symm,
      splicePath_snd_zero.trans hj.2.1,
      (splicePath_snd_last_of_meet ht hs hst.symm).trans hi.2.2⟩
  by_cases hki : k = i
  · subst hki
    rw [Equiv.swap_apply_left]
    refine key (by rw [hP, Function.update_of_ne hkj, Function.update_self]) ?_
    exact ⟨isRightDownPath_splicePath_of_meet hi.1 hj.1 hs ht hst,
      splicePath_snd_zero.trans hi.2.1,
      (splicePath_snd_last_of_meet hs ht hst).trans hj.2.2⟩
  · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    exact key (by rw [hP, Function.update_of_ne hkj, Function.update_of_ne hki]) (hL k)

/-- An intersecting `n`-path has canonical intersection data `(i, j, s, t)` with `i ≠ j`. -/
theorem exists_switchData_eq_some_of_isIntersecting
    {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} (hL : IsIntersecting L) :
    ∃ i j s t, switchData L = some (i, j, s, t) ∧ i ≠ j := by
  obtain ⟨⟨i, j, s, t⟩, hd⟩ := exists_switchData_eq_some hL
  exact ⟨i, j, s, t, hd, (switchData_spec_of_eq_some hd).1⟩

/-- The transposition `(i j)` of the canonical intersection data of an `n`-path (the identity
when it is nonintersecting). -/
noncomputable def switchPerm (L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) :
    Equiv.Perm (Fin n) :=
  match switchData L with
  | some (i, j, _, _) => Equiv.swap i j
  | none => 1

/-- `switchPerm L = (i j)` when the canonical intersection data of `L` are `(i, j, s, t)`. -/
theorem switchPerm_eq_of_switchData_eq_some {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    {i j : Fin n} {s t : ℕ} (hd : switchData L = some (i, j, s, t)) :
    switchPerm L = Equiv.swap i j := by
  simp [switchPerm, hd]

/-- The sum `∑_w sgn(w) ∑_L Λ(L)` over the intersecting `n`-paths `L ∈ A(w(α), β, γ, w(δ))`
vanishes. -/
theorem sum_sign_sum_intersecting_eq_zero (α β γ δ : Fin n → ℕ)
    [DecidablePred (IsIntersecting : (Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) → Prop)] :
    ∑ w : Equiv.Perm (Fin n), (Equiv.Perm.sign w : ℤ) •
      ∑ L ∈ (nPathsOfType_finite (α ∘ w) β γ (δ ∘ w)).toFinset.filter IsIntersecting,
        nPathWeight L = 0 := by
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.1 * switchPerm x.2, pathSwitch x.2⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨w, L⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
      Set.Finite.mem_toFinset] at hx
    obtain ⟨i, j, s, t, hd, hij⟩ := exists_switchData_eq_some_of_isIntersecting hx.2
    simp only [switchPerm_eq_of_switchData_eq_some hd, nPathWeight_pathSwitch, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hij, Units.val_neg, mul_neg, mul_one,
      neg_smul, add_neg_cancel]
  · rintro ⟨w, L⟩ hx _ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
      Set.Finite.mem_toFinset] at hx
    obtain ⟨i, j, s, t, hd, hij⟩ := exists_switchData_eq_some_of_isIntersecting hx.2
    rw [switchPerm_eq_of_switchData_eq_some hd] at h
    have h1 := congrArg Sigma.fst h
    simp only [mul_eq_left, Equiv.swap_eq_one_iff] at h1
    exact hij h1
  · rintro ⟨w, L⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
      Set.Finite.mem_toFinset] at hx ⊢
    obtain ⟨i, j, s, t, hd, _⟩ := exists_switchData_eq_some_of_isIntersecting hx.2
    rw [switchPerm_eq_of_switchData_eq_some hd]
    exact ⟨pathSwitch_mem_nPathsOfType hx.1 hd, isIntersecting_pathSwitch hx.2⟩
  · rintro ⟨w, L⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
      Set.Finite.mem_toFinset] at hx
    obtain ⟨i, j, s, t, hd, _⟩ := exists_switchData_eq_some_of_isIntersecting hx.2
    have hR : ∀ k, IsRightDownPath (L k) := fun k => (hx.1 k).1
    have hd' : switchData (pathSwitch L) = some (i, j, s, t) := by
      rw [switchData_pathSwitch hR, hd]
    simp only [switchPerm_eq_of_switchData_eq_some hd, switchPerm_eq_of_switchData_eq_some hd',
      pathSwitch_pathSwitch hR, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- The intersecting `n`-paths cancel in `∑_w sgn(w) A(w(α), β, γ, w(δ))`:
`∑_w sgn(w) A(w(α), β, γ, w(δ)) = ∑_w sgn(w) B(w(α), β, γ, w(δ))`. -/
@[enumerative_combinatorics "lem_2_7_p248_sum_sign_eq"]
theorem sum_sign_nPathsWeight_eq (α β γ δ : Fin n → ℕ) :
    ∑ w : Equiv.Perm (Fin n), (Equiv.Perm.sign w : ℤ) • nPathsWeight (α ∘ w) β γ (δ ∘ w) =
      ∑ w : Equiv.Perm (Fin n),
        (Equiv.Perm.sign w : ℤ) • nonintersectingWeight (α ∘ w) β γ (δ ∘ w) := by
  classical
  have key : ∀ w : Equiv.Perm (Fin n),
      nPathsWeight (α ∘ w) β γ (δ ∘ w) = nonintersectingWeight (α ∘ w) β γ (δ ∘ w) +
        ∑ L ∈ (nPathsOfType_finite (α ∘ w) β γ (δ ∘ w)).toFinset.filter IsIntersecting,
          nPathWeight L := by
    intro w
    have hfin := nPathsOfType_finite (α ∘ w) β γ (δ ∘ w)
    have hB : nonintersectingNPaths (α ∘ w) β γ (δ ∘ w) =
        ↑(hfin.toFinset.filter fun L => ¬ IsIntersecting L) := by
      ext L
      simp [nonintersectingNPaths]
    rw [nPathsWeight, nonintersectingWeight, finsum_mem_eq_finite_toFinset_sum _ hfin, hB,
      finsum_mem_coe_finset, add_comm, Finset.sum_filter_add_sum_filter_not]
  simp_rw [key, smul_add, Finset.sum_add_distrib, sum_sign_sum_intersecting_eq_zero, add_zero]

/-- Theorem 2.7.1 (Lindström–Gessel–Viennot): if `B(w(α), β, γ, w(δ))` is empty for every
permutation `w ≠ id`, then `B(α, β, γ, δ) = det [h(α_j - β_i; γ_i, δ_j)]_{i,j=1}^n`, with
`h(m; γ, δ) = 0` when there are no sequences `γ ≥ k₁ ≥ ⋯ ≥ k_m ≥ δ`. -/
@[enumerative_combinatorics "thm_2_7_1"]
theorem nonintersectingWeight_eq_det (α β γ δ : Fin n → ℕ)
    (h : ∀ w : Equiv.Perm (Fin n), w ≠ 1 → nonintersectingNPaths (α ∘ w) β γ (δ ∘ w) = ∅) :
    nonintersectingWeight α β γ δ =
      (Matrix.of fun i j => chainSum ((α j : ℤ) - β i) (γ i) (δ j)).det := by
  rw [det_chainSum_eq_sum_sign_nPathsWeight, sum_sign_nPathsWeight_eq,
    Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro w _ hw
    rw [nonintersectingWeight, h w hw, finsum_mem_empty, smul_zero]
  · simp

end EnumerativeCombinatorics
