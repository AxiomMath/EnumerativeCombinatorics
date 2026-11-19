/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricGroupCharacter.BorderStripTableau
public import EnumerativeCombinatorics.SymmetricGroupCharacter.PowerSumExpansion
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Kostka
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity

/-!
# Reordering the type of a border-strip tableau, and the staircase

Page 348 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), Section 7.17:

* `borderStripChar_perm`: `χ^{λ/μ}(α)` does not depend on the order of the entries of `α`
  (p. 348, "a remarkable consequence of Corollary 7.17.4"), for skew shapes;
* `borderStripChar_staircaseShape_eq_zero`: `χ^δ(ν) = 0` when `ν` has an even part, `δ` the
  staircase `(m - 1, …, 1)` (the proof of Proposition 7.17.7);
* `schurFun_staircaseShape_mem_adjoin`: Proposition 7.17.7, `s_δ ∈ ℚ[p₁, p₃, p₅, …]`.

The staircase lemma rests on `odd_card_sdiff_staircaseShape`: every nonempty border strip
`δ/μ` has an odd number of cells. Its cells lie on the two outermost diagonals of `δ`, the map
`(i, j) ↦ i - j` is injective on them, and by connectedness its image is an interval of integers
whose two ends come from the outermost diagonal, hence have the same parity.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-! ### `χ^{λ/μ}(α)` does not depend on the order of `α` -/

/-- `χ^{λ/μ}(α) = χ^{λ/μ}(β)` for a rearrangement `β` of `α`, when `μ`, `λ` are the diagrams of
partitions of `n` and `n + |α|`: compare the coefficients of `s_μ p_α = s_μ p_β` in the Schur
basis (Theorem 7.17.3). -/
private lemma borderStripChar_perm_of_partition {n : ℕ} (μ : n.Partition) {α β : List ℕ}
    (h : α.Perm β) (lam : (n + α.sum).Partition) :
    borderStripChar (youngDiagramOf lam) (youngDiagramOf μ) α =
      borderStripChar (youngDiagramOf lam) (youngDiagramOf μ) β := by
  have hα := schurFun_mul_prod_psumFun (R := ℚ) μ α
  have hβ := schurFun_mul_prod_psumFun (R := ℚ) μ β
  rw [← h.sum_eq] at hβ
  obtain ⟨b, hb⟩ := exists_basis_schurFun (R := ℚ) (n + α.sum)
  have hzero : ∑ l, ((borderStripChar (youngDiagramOf l) (youngDiagramOf μ) α : ℚ) -
      borderStripChar (youngDiagramOf l) (youngDiagramOf μ) β) • b l = 0 := by
    apply Subtype.ext
    simp only [sub_smul, sum_sub_distrib, Submodule.coe_sub, Submodule.coe_sum,
      Submodule.coe_smul, hb, Submodule.coe_zero]
    rw [← hα, ← hβ, (h.map _).prod_eq, sub_self]
  exact_mod_cast sub_eq_zero.1 (Fintype.linearIndependent_iff.1 b.linearIndependent _ hzero lam)

/-- `χ^{λ/μ}(α)` does not depend on the order of the entries of `α` (p. 348): if `β` is a
rearrangement of `α`, then `χ^{λ/μ}(α) = χ^{λ/μ}(β)`. -/
@[enumerative_combinatorics "lem_7_17_p348_borderStripChar_perm"]
theorem borderStripChar_perm (lam μ : YoungDiagram) {α β : List ℕ} (h : α.Perm β) :
    borderStripChar lam μ α = borderStripChar lam μ β := by
  have hs : α.sum = β.sum := h.sum_eq
  by_cases hc : lam.cells.card = μ.cells.card + α.sum
  · obtain ⟨n, hn⟩ : ∃ n, μ.cells.card = n := ⟨_, rfl⟩
    obtain ⟨μ', -, rfl⟩ := (bijOn_youngDiagramOf n).surjOn (show μ.cells.card = n from hn)
    obtain ⟨lam', -, rfl⟩ := (bijOn_youngDiagramOf (n + α.sum)).surjOn
      (show lam.cells.card = n + α.sum by omega)
    exact borderStripChar_perm_of_partition μ' h lam'
  · rw [borderStripChar_eq_zero_of_not_exists fun ⟨_, hT⟩ => hc hT.card_cells_eq,
      borderStripChar_eq_zero_of_not_exists fun ⟨_, hT⟩ => hc (hs ▸ hT.card_cells_eq)]

/-! ### Border strips of the staircase have odd size -/

/-- The cells of the staircase `δ = (m - 1, …, 1)` are the `(i, j)` with `i + j + 2 ≤ m`. -/
lemma mem_staircaseShape {m : ℕ} {x : ℕ × ℕ} :
    x ∈ (staircaseShape m).cells ↔ x.1 + x.2 + 2 ≤ m := by
  simp only [staircaseShape, mem_filter, mem_product, mem_range]
  omega

/-- A discrete intermediate value property: along a path of edge-adjacent cells of `S` from `a`
to `b`, the content `i - j` takes every integer value between its values at `a` and `b`. -/
private lemma exists_mem_content_eq {S : Finset (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hab : Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ CellAdj x y) a b) (ha : a ∈ S)
    (t : ℤ) (ht : ((a.1 : ℤ) - a.2 ≤ t ∧ t ≤ (b.1 : ℤ) - b.2) ∨
      ((b.1 : ℤ) - b.2 ≤ t ∧ t ≤ (a.1 : ℤ) - a.2)) :
    ∃ z ∈ S, (z.1 : ℤ) - z.2 = t := by
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_, ha, by omega⟩
  | @head x c hac _ ih =>
    obtain ⟨haS, hcS, hadj⟩ := hac
    by_cases ht' : ((c.1 : ℤ) - c.2 ≤ t ∧ t ≤ (b.1 : ℤ) - b.2) ∨
        ((b.1 : ℤ) - b.2 ≤ t ∧ t ≤ (c.1 : ℤ) - c.2)
    · exact ih hcS ht'
    · refine ⟨x, haS, ?_⟩
      unfold CellAdj at hadj
      omega

/-- Every nonempty border strip `δ/μ` of the staircase `δ = (m - 1, …, 1)` has an odd number of
cells. -/
lemma odd_card_sdiff_staircaseShape {m : ℕ} {μ : YoungDiagram}
    (h : IsBorderStrip (staircaseShape m) μ)
    (hne : ((staircaseShape m).cells \ μ.cells).Nonempty) :
    Odd ((staircaseShape m).cells \ μ.cells).card := by
  set B := (staircaseShape m).cells \ μ.cells with hBdef
  have hup : ∀ x ∈ B, ∀ y : ℕ × ℕ, x ≤ y → y.1 + y.2 + 2 ≤ m → y ∈ B := by
    intro x hx y hxy hy
    rw [hBdef, mem_sdiff] at hx ⊢
    exact ⟨mem_staircaseShape.2 hy, fun hyμ => hx.2 (μ.isLowerSet hxy hyμ)⟩
  have hB : ∀ x ∈ B, x.1 + x.2 + 2 ≤ m := fun x hx => mem_staircaseShape.1 (mem_sdiff.1 hx).1
  -- the cells of `B` lie on the two outermost diagonals of `δ`
  have hdiag : ∀ x ∈ B, m ≤ x.1 + x.2 + 3 := by
    rintro ⟨r, c⟩ hx
    by_contra hlt
    exact h.2.2 r c ⟨hx, hup _ hx _ (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩) (by dsimp only; omega),
      hup _ hx _ (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩) (by dsimp only; omega),
      hup _ hx _ (Prod.mk_le_mk.2 ⟨by omega, by omega⟩) (by dsimp only; omega)⟩
  let g : ℕ × ℕ → ℤ := fun x => (x.1 : ℤ) - x.2
  have hinj : Set.InjOn g B := by
    rintro ⟨r, c⟩ hx ⟨r', c'⟩ hy hxy
    have := hB _ hx
    have := hB _ hy
    have := hdiag _ hx
    have := hdiag _ hy
    simp only [g, Prod.mk.injEq] at hxy this ⊢
    omega
  obtain ⟨x0, hx0, hmin⟩ := exists_min_image B g hne
  obtain ⟨x1, hx1, hmax⟩ := exists_max_image B g hne
  -- the ends of the image of `g` come from the outermost diagonal
  have hx0d : x0.1 + x0.2 + 2 = m := by
    by_contra hne'
    have hy := hup x0 hx0 (x0.1, x0.2 + 1) (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩)
      (by have := hB x0 hx0; dsimp only; omega)
    have := hmin _ hy
    simp only [g] at this
    omega
  have hx1d : x1.1 + x1.2 + 2 = m := by
    by_contra hne'
    have hy := hup x1 hx1 (x1.1 + 1, x1.2) (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩)
      (by have := hB x1 hx1; dsimp only; omega)
    have := hmax _ hy
    simp only [g] at this
    omega
  have himage : B.image g = Icc (g x0) (g x1) := by
    ext t
    simp only [mem_image, mem_Icc]
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨hmin x hx, hmax x hx⟩,
      fun ⟨h1, h2⟩ => exists_mem_content_eq (h.2.1 x0 hx0 x1 hx1) hx0 t (Or.inl ⟨h1, h2⟩)⟩
  have hcard : (B.card : ℤ) = 2 * ((x1.1 : ℤ) - x0.1) + 1 := by
    have := hmin x1 hx1
    rw [← card_image_of_injOn hinj, himage, Int.card_Icc]
    simp only [g] at this ⊢
    omega
  exact ⟨((x1.1 : ℤ) - x0.1).toNat, by omega⟩

/-! ### The staircase -/

/-- For the staircase `δ = (m - 1, m - 2, …, 1)` and a partition `ν` with an even part,
`χ^δ(ν) = 0` (the proof of Proposition 7.17.7, p. 348). -/
@[enumerative_combinatorics "lem_7_17_p348_staircase_borderStripChar_eq_zero"]
theorem borderStripChar_staircaseShape_eq_zero (m : ℕ) {N : ℕ} (ν : N.Partition)
    (h : ∃ i ∈ ν.parts, Even i) :
    borderStripChar (staircaseShape m) ⊥ (ν.parts.sort (· ≥ ·)) = 0 := by
  obtain ⟨e, he, heven⟩ := h
  set L := ν.parts.sort (· ≥ ·)
  -- move the even part `e` to the end
  have hperm : L.Perm (L.erase e ++ [e]) :=
    (List.perm_cons_erase ((Multiset.mem_sort _).2 he)).trans (List.perm_append_singleton e _).symm
  rw [borderStripChar_perm _ _ hperm]
  refine borderStripChar_eq_zero_of_not_exists fun hT => ?_
  obtain ⟨c, -, hlast, hc⟩ := (exists_isBorderStripTableau_iff_chain _ _ _).1 hT
  let i : Fin (L.erase e ++ [e]).length := ⟨(L.erase e).length, by simp⟩
  obtain ⟨hbs, hcard⟩ := hc i
  rw [show i.succ = Fin.last _ from Fin.ext (by simp [i]), hlast] at hbs hcard
  rw [show (L.erase e ++ [e]).get i = e by simp [i]] at hcard
  have hodd := odd_card_sdiff_staircaseShape hbs
    (card_pos.1 (by have := ν.parts_pos he; omega))
  rw [hcard] at hodd
  exact (Nat.not_even_iff_odd.2 hodd) heven

/-- Proposition 7.17.7: for the staircase `δ = (m - 1, m - 2, …, 1)`, the Schur function `s_δ`
is a polynomial in the odd power sums `p₁, p₃, p₅, …`. -/
@[enumerative_combinatorics "prop_7_17_7"]
theorem schurFun_staircaseShape_mem_adjoin (m : ℕ) :
    schurFun ℚ (staircaseShape m) ∈
      Algebra.adjoin ℚ (Set.range fun i : ℕ => psumFun ℚ (2 * i + 1)) := by
  have hN : (staircaseShape m).cells.card =
      (⊥ : YoungDiagram).cells.card + (staircaseShape m).cells.card := by simp
  rw [← skewSchurFun_bot, skewSchurFun_eq_sum_psumPartFun _ _ hN]
  refine Subalgebra.sum_mem _ fun ν _ => ?_
  by_cases hν : ∃ i ∈ ν.parts, Even i
  · rw [borderStripChar_staircaseShape_eq_zero m ν hν]
    simp
  · push Not at hν
    refine Subalgebra.smul_mem _ (Subalgebra.multiset_prod_mem _ fun x hx => ?_) _
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 (hν j hj)
    exact Algebra.subset_adjoin ⟨k, rfl⟩

end EnumerativeCombinatorics
