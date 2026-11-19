/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Lattice paths with steps `(1, 0)`, `(0, -1)`: finiteness and the weighted count

Along a lattice path with steps `(1, 0)` and `(0, -1)` the quantity `x - y` increases by `1` at
every step, while `y` never increases. Hence a path in `ℕ²` from `(b, c)` to `(a, d)` has length
`(a - b) + (c - d)`, and all of its coordinates lie in `[0, a + c]`. So there are finitely many
such paths.

The lattice paths in `ℕ²` with steps `(1, 0)` and `(0, -1)` from a point `u` to a point `v` form a
finite set, and their weight sum from `(b, c)` to `(a, d)` is the polynomial `h(a - b; c, d)`.
The proof decomposes a path according to its last step: a path ending at `v` is the trivial path
at `v`, or a path ending at `v - (1, 0)` followed by a horizontal step (which contributes the
factor `x_{v₁}`), or a path ending at `v + (0, 1)` followed by a vertical step. The polynomials
`h(m; γ, δ)` satisfy the matching recursion, obtained by splitting on the last term `k_m` of the
sequence: `k_m = δ`, or `k_m ≥ δ + 1`.

## Main definitions

* `rightDownPathsFrom a b c d`: the set of lattice paths in `ℕ²` with steps `(1, 0)`, `(0, -1)`
  from `(b, c)` to `(a, d)`.
* `EnumerativeCombinatorics.rightDownPaths u v`: the lattice paths in `ℕ²` with steps `(1, 0)`,
  `(0, -1)` from `u` to `v`.
* `EnumerativeCombinatorics.snocPath p u`: the path `p` followed by the vertex `u`.

## Main results

* `rightDownPathsFrom_finite`: the set `rightDownPathsFrom a b c d` is finite.
* `nPathsOfType_eq_pi`: the set of `n`-paths of type `(α, β, γ, δ)` is the product of the sets
  `rightDownPathsFrom (α i) (β i) (γ i) (δ i)`.
* `EnumerativeCombinatorics.rightDownPaths_finite`: the set `rightDownPaths u v` is finite.
* `EnumerativeCombinatorics.finsum_pathWeight_rightDownPaths`: their weight sum from `(b, c)` to
  `(a, d)` is `h(a - b; c, d)`.
* `EnumerativeCombinatorics.chainSum_eq_ite_add`: the recursion
  `h(m; γ, δ) = [m = 0, δ = γ] + x_δ h(m - 1; γ, δ) + h(m; γ, δ + 1)`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*, Section 2.7][stanley2012]
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-- The set of lattice paths in `ℕ²` with steps `(1, 0)`, `(0, -1)` from `(b, c)` to `(a, d)`. -/
def rightDownPathsFrom (a b c d : ℕ) : Set (Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) :=
  {p | IsRightDownPath p ∧ p.2 0 = ![(b : ℤ), c] ∧ p.2 (Fin.last p.1) = ![(a : ℤ), d]}

/-- A path lies in `rightDownPathsFrom a b c d` if and only if it is a lattice path in `ℕ²` with
steps `(1, 0)`, `(0, -1)` starting at `(b, c)` and ending at `(a, d)`. -/
@[simp]
theorem mem_rightDownPathsFrom {a b c d : ℕ} {p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} :
    p ∈ rightDownPathsFrom a b c d ↔
      IsRightDownPath p ∧ p.2 0 = ![(b : ℤ), c] ∧ p.2 (Fin.last p.1) = ![(a : ℤ), d] :=
  Iff.rfl

/-- Along a lattice path with steps `(1, 0)`, `(0, -1)`, the quantity `x - y` at vertex `i`
exceeds its initial value by `i`, and `y` never exceeds its initial value. -/
theorem IsLatticePath.sub_eq_and_le_of_rightDown {k : ℕ} {v : Fin (k + 1) → Fin 2 → ℤ}
    (hv : IsLatticePath ({![1, 0], ![0, -1]} : Set (Fin 2 → ℤ)) v) (i : Fin (k + 1)) :
    v i 0 - v i 1 = v 0 0 - v 0 1 + i ∧ v i 1 ≤ v 0 1 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have h := hv i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h
    all_goals
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at e0 e1
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      push_cast
      constructor <;> linarith [ih.1, ih.2]

/-- The set of lattice paths in `ℕ²` with steps `(1, 0)`, `(0, -1)` from `(b, c)` to `(a, d)` is
finite. -/
theorem rightDownPathsFrom_finite (a b c d : ℕ) : (rightDownPathsFrom a b c d).Finite := by
  set K : ℕ := ((a : ℤ) + c - b - d).toNat
  set M : ℤ := a + c
  have hT : (Set.univ.pi fun _ : Fin (K + 1) => Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℤ) M
      ).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hT.image (Sigma.mk K)).subset ?_
  rintro ⟨k, v⟩ ⟨⟨hv, hnn⟩, h0, hl⟩
  dsimp only at hv hnn h0 hl
  have hl0 := congrFun hl 0
  have hl1 := congrFun hl 1
  have h00 := congrFun h0 0
  have h01 := congrFun h0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hl0 hl1 h00 h01
  have hlast := (IsLatticePath.sub_eq_and_le_of_rightDown hv (Fin.last k)).1
  simp only [Fin.val_last] at hlast
  have hk : k = K := by omega
  subst hk
  refine ⟨v, ?_, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro r j
  have hr := IsLatticePath.sub_eq_and_le_of_rightDown hv r
  have hrk : (r : ℕ) ≤ K := Nat.lt_succ_iff.mp r.isLt
  have := hnn r 0
  have := hnn r 1
  refine ⟨hnn r j, ?_⟩
  fin_cases j <;> simp <;> omega

/-- The set of `n`-paths of type `(α, β, γ, δ)` is the product of the sets of single paths
`rightDownPathsFrom (α i) (β i) (γ i) (δ i)`. -/
theorem nPathsOfType_eq_pi {n : ℕ} (α β γ δ : Fin n → ℕ) :
    nPathsOfType α β γ δ = Set.univ.pi fun i => rightDownPathsFrom (α i) (β i) (γ i) (δ i) := by
  ext L
  simp [nPathsOfType, rightDownPathsFrom, Set.mem_pi]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-! ### The polynomials `h(m; γ, δ)` -/

/-- `h(m; γ, δ) = 0` for `m < 0`. -/
theorem chainSum_of_neg {m : ℤ} (hm : m < 0) (γ δ : ℕ) : chainSum m γ δ = 0 := by
  simp [chainSum, hm]

/-- `h(m; γ, δ) = 0` when `γ < δ`. -/
theorem chainSum_of_lt (m : ℤ) {γ δ : ℕ} (h : γ < δ) : chainSum m γ δ = 0 := by
  unfold chainSum
  split_ifs
  · rfl
  · simp [not_le.mpr h]

/-- `h(0; γ, δ)` is `1` if `δ ≤ γ` and `0` otherwise. -/
theorem chainSum_zero (γ δ : ℕ) : chainSum 0 γ δ = if δ ≤ γ then 1 else 0 := by
  simp only [chainSum, lt_self_iff_false, if_false, Int.toNat_zero, Finset.univ_unique,
    IsEmpty.forall_iff, true_and]
  split_ifs with h <;> simp [h]

/-- The sequences whose last term is `δ` contribute `x_δ h(m; γ, δ)`. -/
theorem sum_filter_last_eq_mul_chainSum {m γ δ : ℕ} (hγ : δ ≤ γ) :
    ∑ k : Fin (m + 1) → Fin (γ + 1) with
        ((∀ a b, a ≤ b → k b ≤ k a) ∧ (∀ a, δ ≤ (k a : ℕ)) ∧ δ ≤ γ) ∧ (k (Fin.last m) : ℕ) = δ,
      (∏ a, MvPolynomial.X (k a : ℕ) : MvPolynomial ℕ ℤ) =
    (MvPolynomial.X δ : MvPolynomial ℕ ℤ) * ∑ k : Fin m → Fin (γ + 1) with
        (∀ a b, a ≤ b → k b ≤ k a) ∧ (∀ a, δ ≤ (k a : ℕ)) ∧ δ ≤ γ,
      ∏ a, MvPolynomial.X (k a : ℕ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' Fin.init (fun t => Fin.snoc t ⟨δ, by omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    obtain ⟨⟨hmono, hge, -⟩, -⟩ := hk
    exact ⟨fun a b hab => hmono _ _ (Fin.castSucc_le_castSucc_iff.mpr hab),
      fun a => hge _, hγ⟩
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    obtain ⟨hmono, hge, -⟩ := ht
    refine ⟨⟨?_, ?_, hγ⟩, by simp⟩
    · intro a b hab
      induction b using Fin.lastCases with
      | last =>
        induction a using Fin.lastCases with
        | last => exact le_rfl
        | cast a =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact Fin.mk_le_of_le_val (hge a)
      | cast b =>
        induction a using Fin.lastCases with
        | last => exact absurd hab (not_le.mpr (Fin.castSucc_lt_last b))
        | cast a =>
          simp only [Fin.snoc_castSucc]
          exact hmono _ _ (Fin.castSucc_le_castSucc_iff.mp hab)
    · intro a
      induction a using Fin.lastCases with
      | last => simp
      | cast a => simpa using hge a
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have : (⟨δ, by omega⟩ : Fin (γ + 1)) = k (Fin.last m) := Fin.ext hk.2.symm
    simp only [this, Fin.snoc_init_self]
  · intro t _
    simp [Fin.init_snoc]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [Fin.prod_univ_castSucc, hk.2, mul_comm]
    rfl

/-- The recursion `h(m + 1; γ, δ) = x_δ h(m; γ, δ) + h(m + 1; γ, δ + 1)`, splitting on whether
the last term of the sequence is `δ`. -/
theorem chainSum_natCast_add_one (m γ δ : ℕ) :
    chainSum ((m : ℤ) + 1) γ δ =
      MvPolynomial.X δ * chainSum m γ δ + chainSum ((m : ℤ) + 1) γ (δ + 1) := by
  have h1 : ¬ ((m : ℤ) + 1 < 0) := by omega
  have h2 : ¬ ((m : ℤ) < 0) := by omega
  have h3 : ((m : ℤ) + 1).toNat = m + 1 := by omega
  simp only [chainSum, h1, h2, if_false, Int.toNat_natCast]
  rw [h3]
  by_cases hγ : δ ≤ γ
  swap
  · simp [hγ, show ¬ δ + 1 ≤ γ by omega]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun k : Fin (m + 1) → Fin (γ + 1) =>
    ((k (Fin.last m) : ℕ) = δ))]
  congr 1
  · rw [Finset.filter_filter]
    exact sum_filter_last_eq_mul_chainSum hγ
  · rw [Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun k _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨⟨hmono, hge, -⟩, hne⟩
      have hlast : δ + 1 ≤ (k (Fin.last m) : ℕ) := by
        have := hge (Fin.last m)
        omega
      refine ⟨hmono, fun a => hlast.trans (hmono _ _ (Fin.le_last a) : k (Fin.last m) ≤ k a), ?_⟩
      have := (k (Fin.last m)).isLt
      omega
    · rintro ⟨hmono, hge, -⟩
      refine ⟨⟨hmono, fun a => (hge a).trans' (Nat.le_succ δ), hγ⟩, ?_⟩
      have := hge (Fin.last m)
      omega

/-- The recursion `h(m; γ, δ) = [m = 0, δ = γ] + x_δ h(m - 1; γ, δ) + h(m; γ, δ + 1)`, valid for
every integer `m`. -/
theorem chainSum_eq_ite_add (m : ℤ) (γ δ : ℕ) :
    chainSum m γ δ = (if m = 0 ∧ δ = γ then 1 else 0) +
      MvPolynomial.X δ * chainSum (m - 1) γ δ + chainSum m γ (δ + 1) := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp [chainSum_of_neg hm, chainSum_of_neg (show m - 1 < 0 by omega), hm.ne]
  · rw [chainSum_zero, chainSum_zero, chainSum_of_neg (by norm_num)]
    obtain rfl | h := eq_or_ne δ γ
    · simp
    · by_cases h' : δ ≤ γ
      · simp [h, h', show δ + 1 ≤ γ by omega]
      · simp [h, h', show ¬ δ + 1 ≤ γ by omega]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n : ℤ) + 1 := ⟨m.toNat - 1, by omega⟩
    rw [chainSum_natCast_add_one, if_neg (by omega), zero_add, add_sub_cancel_right]

/-! ### Lattice paths from `u` to `v` -/

/-- The lattice paths in `ℕ²` with steps `(1, 0)`, `(0, -1)` from `u` to `v`. -/
def rightDownPaths (u v : Fin 2 → ℤ) : Set (Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) :=
  {p | IsRightDownPath p ∧ p.2 0 = u ∧ p.2 (Fin.last p.1) = v}

/-- Membership in `rightDownPaths u v`. -/
@[simp]
theorem mem_rightDownPaths_iff {u v : Fin 2 → ℤ} {p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} :
    p ∈ rightDownPaths u v ↔ IsRightDownPath p ∧ p.2 0 = u ∧ p.2 (Fin.last p.1) = v :=
  Iff.rfl

/-- The path `p` followed by one more vertex `u`. -/
def snocPath (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) (u : Fin 2 → ℤ) :
    Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ :=
  ⟨p.1 + 1, Fin.snoc (α := fun _ => Fin 2 → ℤ) p.2 u⟩

/-- Appending a fixed vertex is injective on paths. -/
theorem snocPath_injective (u : Fin 2 → ℤ) : Function.Injective fun p => snocPath p u := by
  rintro ⟨k, f⟩ ⟨k', f'⟩ h
  simp only [snocPath, Sigma.mk.inj_iff, Nat.add_right_cancel_iff] at h
  obtain ⟨rfl, h⟩ := h
  have := congrArg Fin.init (eq_of_heq h)
  simp only [Fin.init_snoc] at this
  rw [this]

/-- Appending a vertex does not change the first vertex. -/
@[simp]
theorem snocPath_zero (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) (u : Fin 2 → ℤ) :
    (snocPath p u).2 0 = p.2 0 := by
  obtain ⟨k, w⟩ := p
  change Fin.snoc (α := fun _ => Fin 2 → ℤ) w u 0 = w 0
  rw [← Fin.castSucc_zero, Fin.snoc_castSucc]

/-- The last vertex of `snocPath p u` is `u`. -/
@[simp]
theorem snocPath_last (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) (u : Fin 2 → ℤ) :
    (snocPath p u).2 (Fin.last (snocPath p u).1) = u := by
  simp [snocPath]

/-- `snocPath p u` is a lattice path in `ℕ²` with steps `(1, 0)`, `(0, -1)` iff `p` is, the
last step `u - p_k` is one of these steps, and `u` lies in `ℕ²`. -/
theorem isRightDownPath_snocPath_iff (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) (u : Fin 2 → ℤ) :
    IsRightDownPath (snocPath p u) ↔ IsRightDownPath p ∧
      u - p.2 (Fin.last p.1) ∈ ({![1, 0], ![0, -1]} : Set (Fin 2 → ℤ)) ∧ ∀ i, 0 ≤ u i := by
  simp only [IsRightDownPath, IsLatticePath, snocPath]
  rw [Fin.forall_fin_succ', Fin.forall_fin_succ']
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  tauto

/-- Appending a horizontal step from `(i, j)` multiplies the weight by `x_j`; appending any other
step leaves it unchanged. -/
theorem pathWeight_snocPath (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) (u : Fin 2 → ℤ) :
    pathWeight (snocPath p u) = pathWeight p *
      if u - p.2 (Fin.last p.1) = ![1, 0] then MvPolynomial.X (p.2 (Fin.last p.1) 1).toNat
      else 1 := by
  obtain ⟨k, w⟩ := p
  change pathWeight ⟨k + 1, Fin.snoc (α := fun _ => Fin 2 → ℤ) w u⟩ = _
  unfold pathWeight
  dsimp only
  rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

/-- There is no lattice path in `ℕ²` to a point outside `ℕ²`. -/
theorem rightDownPaths_eq_empty_of_neg {u v : Fin 2 → ℤ} {i : Fin 2} (h : v i < 0) :
    rightDownPaths u v = ∅ := by
  ext p
  simp only [mem_rightDownPaths_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hp, -, hv⟩
  have := hp.2 (Fin.last p.1) i
  rw [hv] at this
  omega

/-- The `y`-coordinate never increases along a lattice path with steps `(1, 0)`, `(0, -1)`. -/
theorem IsRightDownPath.snd_le {p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} (hp : IsRightDownPath p)
    (r : Fin (p.1 + 1)) : p.2 r 1 ≤ p.2 0 1 := by
  induction r using Fin.induction with
  | zero => exact le_rfl
  | succ r ih =>
    have h := hp.1 r
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;>
    · have := congrFun h 1
      simp at this
      omega

/-- There is no lattice path with steps `(1, 0)`, `(0, -1)` to a point above its start. -/
theorem rightDownPaths_eq_empty_of_lt {u v : Fin 2 → ℤ} (h : u 1 < v 1) :
    rightDownPaths u v = ∅ := by
  ext p
  simp only [mem_rightDownPaths_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hp, hu, hv⟩
  have := hp.snd_le (Fin.last p.1)
  rw [hu, hv] at this
  omega

/-- A lattice path ending at `v` is trivial or extends a path ending at a predecessor of `v`. -/
theorem rightDownPaths_subset_union (u v : Fin 2 → ℤ) :
    rightDownPaths u v ⊆
      ((if u = v then {⟨0, fun _ => u⟩} else ∅) ∪
        (fun q => snocPath q v) '' rightDownPaths u (v - ![1, 0])) ∪
        (fun q => snocPath q v) '' rightDownPaths u (v + ![0, 1]) := by
  intro p
  simp only [mem_rightDownPaths_iff, Set.mem_union, Set.mem_image]
  obtain ⟨k, w⟩ := p
  rintro ⟨hp, hu, hv'⟩
  cases k with
  | zero =>
    refine Or.inl (Or.inl ?_)
    have huv : u = v := by rw [← hu, ← hv']; rfl
    rw [if_pos huv]
    simp only [Set.mem_singleton_iff, Sigma.mk.injEq, heq_eq_eq, true_and]
    funext r
    rw [Fin.fin_one_eq_zero r]
    exact hu
  | succ k =>
    have hw : (⟨k + 1, w⟩ : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) =
        snocPath ⟨k, Fin.init w⟩ v := by
      simp only [snocPath, ← hv']
      rw [Fin.snoc_init_self]
    rw [hw, isRightDownPath_snocPath_iff] at hp
    rw [hw]
    obtain ⟨hq, hstep, -⟩ := hp
    have hq0 : (⟨k, Fin.init w⟩ : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ).2 0 = u := by
      simp only [Fin.init, Fin.castSucc_zero]
      exact hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstep
    rcases hstep with h | h
    · refine Or.inl (Or.inr ⟨_, ⟨hq, hq0, ?_⟩, rfl⟩)
      rw [← h, sub_sub_cancel]
    · right
      refine ⟨_, ⟨hq, hq0, ?_⟩, rfl⟩
      rw [← sub_neg_eq_add, show ![(0 : ℤ), 1] = -![0, -1] by simp, neg_neg, ← h,
        sub_sub_cancel]

/-- Decomposition of a lattice path ending at `v` according to its last step. -/
theorem rightDownPaths_eq_union {u v : Fin 2 → ℤ} (hv : ∀ i, 0 ≤ v i) :
    rightDownPaths u v =
      ((if u = v then {⟨0, fun _ => u⟩} else ∅) ∪
        (fun q => snocPath q v) '' rightDownPaths u (v - ![1, 0])) ∪
        (fun q => snocPath q v) '' rightDownPaths u (v + ![0, 1]) := by
  refine (rightDownPaths_subset_union u v).antisymm ?_
  intro p
  simp only [mem_rightDownPaths_iff, Set.mem_union, Set.mem_image]
  rintro ((h | ⟨q, ⟨hq, hq0, hql⟩, rfl⟩) | ⟨q, ⟨hq, hq0, hql⟩, rfl⟩)
  · split_ifs at h with huv
    · rw [Set.mem_singleton_iff] at h
      subst h huv
      exact ⟨⟨fun i => i.elim0, fun _ i => hv i⟩, rfl, rfl⟩
    · exact absurd h (Set.notMem_empty _)
  · refine ⟨(isRightDownPath_snocPath_iff q v).mpr ⟨hq, ?_, hv⟩, by simpa using hq0,
      snocPath_last q v⟩
    rw [hql, sub_sub_cancel]
    simp
  · refine ⟨(isRightDownPath_snocPath_iff q v).mpr ⟨hq, ?_, hv⟩, by simpa using hq0,
      snocPath_last q v⟩
    rw [hql]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    right
    rw [sub_add_cancel_left]
    ext i
    fin_cases i <;> simp

/-- The trivial path is not obtained by appending a vertex to a path. -/
theorem disjoint_ite_image_snocPath (u v : Fin 2 → ℤ)
    (s : Set (Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ)) :
    Disjoint ((if u = v then {⟨0, fun _ => u⟩} else ∅) : Set (Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ))
      ((fun q => snocPath q v) '' s) := by
  rw [Set.disjoint_left]
  rintro p hp ⟨q, -, rfl⟩
  split_ifs at hp
  · simp only [Set.mem_singleton_iff, snocPath, Sigma.mk.injEq] at hp
    omega
  · exact hp

/-- The three pieces of `rightDownPaths_eq_union` are pairwise disjoint: the paths ending with a
vertical step meet neither the trivial path nor the paths ending with a horizontal step. -/
theorem disjoint_rightDownPaths_union (u v : Fin 2 → ℤ) :
    Disjoint (((if u = v then {⟨0, fun _ => u⟩} else ∅) :
        Set (Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ)) ∪
        (fun q => snocPath q v) '' rightDownPaths u (v - ![1, 0]))
      ((fun q => snocPath q v) '' rightDownPaths u (v + ![0, 1])) := by
  rw [Set.disjoint_left]
  rintro p (hp | ⟨q, ⟨-, -, hq⟩, rfl⟩) ⟨q', ⟨-, -, hq'⟩, h⟩
  · split_ifs at hp
    · rw [Set.mem_singleton_iff] at hp
      subst hp
      simp only [snocPath, Sigma.mk.injEq] at h
      omega
    · exact hp
  · obtain rfl := snocPath_injective _ h
    have := congrFun (hq.symm.trans hq') 1
    simp at this

/-- Appending a horizontal step to the paths ending at `v - (1, 0)` multiplies their weight sum
by `x_{v₁}`. -/
theorem finsum_pathWeight_snocPath_of_sub (u v : Fin 2 → ℤ) :
    ∑ᶠ q ∈ rightDownPaths u (v - ![1, 0]), pathWeight (snocPath q v) =
      (∑ᶠ q ∈ rightDownPaths u (v - ![1, 0]), pathWeight q) * MvPolynomial.X (v 1).toNat := by
  rw [finsum_mem_mul]
  refine finsum_mem_congr rfl fun q hq => ?_
  rw [pathWeight_snocPath, hq.2.2, sub_sub_cancel, if_pos rfl]
  simp

/-- Appending a vertical step to the paths ending at `v + (0, 1)` leaves their weight sum
unchanged. -/
theorem finsum_pathWeight_snocPath_of_add (u v : Fin 2 → ℤ) :
    ∑ᶠ q ∈ rightDownPaths u (v + ![0, 1]), pathWeight (snocPath q v) =
      ∑ᶠ q ∈ rightDownPaths u (v + ![0, 1]), pathWeight q := by
  refine finsum_mem_congr rfl fun q hq => ?_
  rw [pathWeight_snocPath, hq.2.2, if_neg, mul_one]
  intro h
  have := congrFun h 0
  simp [Matrix.vecHead] at this

/-- The weight sum over the trivial-path piece of `rightDownPaths_eq_union` is
`[a - b = 0 ∧ d = c]`. -/
theorem finsum_pathWeight_ite_singleton (b c a d : ℕ) :
    ∑ᶠ p ∈ (if ![(b : ℤ), c] = ![(a : ℤ), d] then {⟨0, fun _ => ![(b : ℤ), c]⟩} else ∅ :
        Set (Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ)), pathWeight p =
      if (a : ℤ) - b = 0 ∧ d = c then 1 else 0 := by
  split_ifs with h1 h2 h2
  · simp [pathWeight]
  · have h0 := congrFun h1 0
    have h1' := congrFun h1 1
    simp at h0 h1'
    omega
  · refine absurd ?_ h1
    ext i
    fin_cases i <;> simp <;> omega
  · simp

/-- The set of lattice paths from `(b, c)` to `(a, d)` is finite, and their weight sum is
`h(a - b; c, d)`. -/
theorem rightDownPaths_finite_and_finsum (b c a d : ℕ) :
    (rightDownPaths ![(b : ℤ), c] ![(a : ℤ), d]).Finite ∧
      ∑ᶠ p ∈ rightDownPaths ![(b : ℤ), c] ![(a : ℤ), d], pathWeight p =
        chainSum ((a : ℤ) - b) c d := by
  by_cases hdc : c < d
  · rw [rightDownPaths_eq_empty_of_lt (by simpa using hdc), chainSum_of_lt _ hdc]
    exact ⟨Set.finite_empty, finsum_mem_empty⟩
  have hv : ∀ i, (0 : ℤ) ≤ ![(a : ℤ), d] i := by
    intro i
    fin_cases i <;> simp
  have hdown : ![(a : ℤ), d] + ![0, 1] = ![(a : ℤ), (d + 1 : ℕ)] := by
    ext i
    fin_cases i <;> simp
  obtain ⟨hfin2, hsum2⟩ := rightDownPaths_finite_and_finsum b c a (d + 1)
  have hright : (rightDownPaths ![(b : ℤ), c] (![(a : ℤ), d] - ![1, 0])).Finite ∧
      ∑ᶠ q ∈ rightDownPaths ![(b : ℤ), c] (![(a : ℤ), d] - ![1, 0]), pathWeight q =
        chainSum ((a : ℤ) - b - 1) c d := by
    cases a with
    | zero =>
      rw [rightDownPaths_eq_empty_of_neg (i := 0) (by simp), chainSum_of_neg (by omega)]
      exact ⟨Set.finite_empty, finsum_mem_empty⟩
    | succ a =>
      have : ![((a + 1 : ℕ) : ℤ), d] - ![1, 0] = ![(a : ℤ), d] := by
        ext i
        fin_cases i <;> simp
      rw [this, show ((a + 1 : ℕ) : ℤ) - b - 1 = (a : ℤ) - b by push_cast; ring]
      exact rightDownPaths_finite_and_finsum b c a d
  obtain ⟨hfin1, hsum1⟩ := hright
  have hfin0 : ((if ![(b : ℤ), c] = ![(a : ℤ), d] then {⟨0, fun _ => ![(b : ℤ), c]⟩} else ∅) :
      Set (Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ)).Finite := by
    split_ifs <;> simp
  have hinj : ∀ s, Set.InjOn (fun q => snocPath q ![(a : ℤ), d]) s :=
    fun _ => (snocPath_injective _).injOn
  have hX : (![(a : ℤ), d] 1).toNat = d := by simp
  rw [← hdown] at hfin2 hsum2
  rw [rightDownPaths_eq_union hv]
  refine ⟨(hfin0.union (hfin1.image _)).union (hfin2.image _), ?_⟩
  rw [finsum_mem_union (disjoint_rightDownPaths_union _ _) (hfin0.union (hfin1.image _))
      (hfin2.image _), finsum_mem_union (disjoint_ite_image_snocPath _ _ _) hfin0 (hfin1.image _),
    finsum_mem_image (hinj _), finsum_mem_image (hinj _), finsum_pathWeight_snocPath_of_sub,
    finsum_pathWeight_snocPath_of_add, hX]
  rw [hsum1, hsum2, chainSum_eq_ite_add ((a : ℤ) - b) c d, mul_comm]
  congr 2
  exact finsum_pathWeight_ite_singleton b c a d
termination_by a + (c + 1 - d)
decreasing_by all_goals omega

/-- The weight sum of the lattice paths from `(b, c)` to `(a, d)` is `h(a - b; c, d)`. -/
theorem finsum_pathWeight_rightDownPaths (b c a d : ℕ) :
    ∑ᶠ p ∈ rightDownPaths ![(b : ℤ), c] ![(a : ℤ), d], pathWeight p =
      chainSum ((a : ℤ) - b) c d :=
  (rightDownPaths_finite_and_finsum b c a d).2

/-- The set of lattice paths in `ℕ²` with steps `(1, 0)`, `(0, -1)` between two points is
finite. -/
theorem rightDownPaths_finite (u v : Fin 2 → ℤ) : (rightDownPaths u v).Finite := by
  by_cases hu : ∀ i, 0 ≤ u i
  · by_cases hv : ∀ i, 0 ≤ v i
    · have key : ∀ w : Fin 2 → ℤ, (∀ i, 0 ≤ w i) →
          w = ![((w 0).toNat : ℤ), ((w 1).toNat : ℤ)] := by
        intro w hw
        ext i
        fin_cases i <;> simp [Int.toNat_of_nonneg (hw _)]
      rw [key u hu, key v hv]
      exact (rightDownPaths_finite_and_finsum _ _ _ _).1
    · simp only [not_forall, not_le] at hv
      obtain ⟨i, hi⟩ := hv
      rw [rightDownPaths_eq_empty_of_neg hi]
      exact Set.finite_empty
  · simp only [not_forall, not_le] at hu
    obtain ⟨i, hi⟩ := hu
    convert Set.finite_empty
    ext p
    simp only [mem_rightDownPaths_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp, hu, -⟩
    have := hp.2 0 i
    rw [hu] at this
    omega

end EnumerativeCombinatorics
