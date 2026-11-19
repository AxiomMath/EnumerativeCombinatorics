/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricGroupCharacter.Staircase
public import EnumerativeCombinatorics.SymmetricGroupCharacter.PowerSumExpansion
public import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf

/-!
# Orthogonality of the `χ^λ`, the staircase and the degree `χ^λ(1ⁿ)`

Pages 348-349 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), Section 7.17:

* `borderStripChar_perm` (in `SymmetricGroupCharacter.Staircase`): `χ^{λ/μ}(α)` does not
  depend on the order of the entries of `α` (p. 348, "a remarkable consequence of Corollary
  7.17.4"), for skew shapes;
* `sum_charValue_mul_charValue`: Proposition 7.17.6(a),
  `∑_{λ ⊢ n} χ^λ(μ) χ^λ(ν) = z_μ δ_{μν}`;
* `sum_zee_inv_mul_charValue_mul_charValue`: Proposition 7.17.6(b),
  `∑_{ν ⊢ n} z_ν⁻¹ χ^λ(ν) χ^μ(ν) = δ_{λμ}`;
* `borderStripChar_staircaseShape_eq_zero` (in `SymmetricGroupCharacter.Staircase`):
  `χ^δ(ν) = 0` when `ν` has an even part, `δ` the staircase `(m - 1, …, 1)` (the proof of
  Proposition 7.17.7);
* `schurFun_staircaseShape_mem_adjoin` (in `SymmetricGroupCharacter.Staircase`):
  Proposition 7.17.7, `s_δ ∈ ℚ[p₁, p₃, p₅, …]`;
* `borderStripChar_replicate_one`: (7.79), `χ^λ(1ⁿ) = f^λ`.

## The degree `χ^λ(1ⁿ) = f^λ`

Equation (7.79) of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 349.

A label `i` of a border-strip tableau is the book's `i + 1`, and an entry `k` of a standard
Young tableau is the book's `k + 1`, so the two shifts agree in (7.79).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- A label class of `T` is a filter of the cells of `λ` by any entry function extending `T`. -/
private lemma labelCells_eq_filter {lam : YoungDiagram} {k : ℕ}
    (T : ↥(lam.cells \ (⊥ : YoungDiagram).cells) → Fin k) (f : ℕ → ℕ → ℕ)
    (hf : ∀ c, f c.1.1 c.1.2 = T c) (i : Fin k) :
    labelCells T i = lam.cells.filter fun c => f c.1 c.2 = i := by
  ext c
  rw [mem_labelCells_iff, mem_filter]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨(mem_sdiff.1 h).1, hf ⟨c, h⟩⟩
  · rintro ⟨h, hc⟩
    have h' : c ∈ lam.cells \ (⊥ : YoungDiagram).cells := by simpa using h
    exact ⟨h', Fin.ext ((hf ⟨c, h'⟩).symm.trans hc)⟩

section Replicate

variable {lam : YoungDiagram} {n : ℕ}

/-- Every label class of a border-strip tableau of type `1ⁿ` is a single cell. -/
private lemma card_labelCells_of_replicate
    {T : ↥(lam.cells \ (⊥ : YoungDiagram).cells) → Fin (List.replicate n 1).length}
    (hT : IsBorderStripTableau lam ⊥ (List.replicate n 1) T) (i : Fin (List.replicate n 1).length) :
    (labelCells T i).card = 1 := by
  rw [hT.count]
  simp

/-- The entries of a labelling of the cells of `λ`, extended by `0` outside `λ`. -/
private def bstEntry {k : ℕ} (T : ↥(lam.cells \ (⊥ : YoungDiagram).cells) → Fin k) (i j : ℕ) :
    ℕ :=
  if h : (i, j) ∈ lam then T ⟨(i, j), by simpa using h⟩ else 0

/-- `bstEntry T` extends `T`. -/
private lemma bstEntry_of_mem {k : ℕ} (T : ↥(lam.cells \ (⊥ : YoungDiagram).cells) → Fin k)
    (c : ↥(lam.cells \ (⊥ : YoungDiagram).cells)) : bstEntry T c.1.1 c.1.2 = T c := by
  have h : (c.1.1, c.1.2) ∈ lam := (mem_sdiff.1 c.2).1
  rw [bstEntry, dif_pos h]

/-- The standard Young tableau of a border-strip tableau of type `1ⁿ`. -/
private def toSYT (hn : lam.cells.card = n)
    (T : ↥(lam.cells \ (⊥ : YoungDiagram).cells) → Fin (List.replicate n 1).length)
    (hT : IsBorderStripTableau lam ⊥ (List.replicate n 1) T) : StandardYoungTableau lam := by
  -- a border-strip tableau of type `1ⁿ` uses each label at most once
  have hinj : Function.Injective T := by
    intro c d h
    obtain ⟨a, ha⟩ := card_eq_one.1 (card_labelCells_of_replicate hT (T c))
    have hc : c.1 ∈ labelCells T (T c) := mem_labelCells_iff.2 ⟨c.2, rfl⟩
    have hd : d.1 ∈ labelCells T (T c) := mem_labelCells_iff.2 ⟨d.2, h.symm⟩
    rw [ha, mem_singleton] at hc hd
    exact Subtype.ext (hc.trans hd.symm)
  refine ⟨⟨bstEntry T, fun {i j1 j2} hj h2 => ?_, fun {i1 i2 j} hi h2 => ?_,
    fun {i j} h => dif_neg h⟩, fun m => ?_⟩
  · have h1 : (i, j1) ∈ lam := lam.up_left_mem le_rfl hj.le h2
    rw [bstEntry, bstEntry, dif_pos h1, dif_pos h2]
    exact hT.row_mono _ _ rfl hj.le
  · have h1 : (i1, j) ∈ lam := lam.up_left_mem hi.le le_rfl h2
    rw [bstEntry, bstEntry, dif_pos h1, dif_pos h2]
    refine lt_of_le_of_ne (hT.col_mono _ _ rfl hi.le) fun h => hi.ne ?_
    exact congrArg (fun c => c.1.1) (hinj (Fin.ext h))
  · rw [onesExp_apply, hn]
    split_ifs with hm
    · have hm' : m < (List.replicate n 1).length := by simpa using hm
      refine Eq.trans ?_ (card_labelCells_of_replicate hT ⟨m, hm'⟩)
      rw [labelCells_eq_filter T (bstEntry T) (bstEntry_of_mem T)]
      rfl
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun c hc h => hm ?_)
      have hc' : c ∈ lam.cells \ (⊥ : YoungDiagram).cells := by simpa using hc
      have := (T ⟨c, hc'⟩).isLt.trans_eq List.length_replicate
      change bstEntry T c.1 c.2 = m at h
      rw [bstEntry_of_mem T ⟨c, hc'⟩] at h
      omega

/-- The labelling of the cells of `λ` by the entries of a standard Young tableau. -/
private def ofSYT (hn : lam.cells.card = n) (S : StandardYoungTableau lam)
    (c : ↥(lam.cells \ (⊥ : YoungDiagram).cells)) : Fin (List.replicate n 1).length :=
  ⟨S.1 c.1.1 c.1.2, by
    -- the entries of a standard Young tableau of shape `λ ⊢ n` are below `n`
    rw [List.length_replicate]
    by_contra hge
    have h := S.2 (S.1 c.1.1 c.1.2)
    rw [onesExp_apply, hn, if_neg hge, tabContent, card_eq_zero] at h
    exact (eq_empty_iff_forall_notMem.1 h) c.1 (mem_filter.2 ⟨(mem_sdiff.1 c.2).1, rfl⟩)⟩

/-- A standard Young tableau is a border-strip tableau of type `1ⁿ`. -/
private lemma isBorderStripTableau_ofSYT (hn : lam.cells.card = n) (S : StandardYoungTableau lam) :
    IsBorderStripTableau lam ⊥ (List.replicate n 1) (ofSYT hn S) := by
  have hcount : ∀ i, (labelCells (ofSYT hn S) i).card = 1 := fun i => by
    rw [labelCells_eq_filter (ofSYT hn S) S.1 fun c => rfl]
    refine (S.2 i).trans ?_
    rw [onesExp_apply, hn, if_pos (by simpa using i.2)]
  refine ⟨bot_le, fun c d hrow hcol => ?_, fun c d hcol hrow => ?_, fun i => ?_, fun i => ?_⟩
  · change S.1 c.1.1 c.1.2 ≤ S.1 d.1.1 d.1.2
    rw [hrow]
    exact S.1.row_weak_of_le hcol (mem_sdiff.1 d.2).1
  · change S.1 c.1.1 c.1.2 ≤ S.1 d.1.1 d.1.2
    rw [hcol]
    exact S.1.col_weak hrow (mem_sdiff.1 d.2).1
  · rw [hcount]
    simp
  · obtain ⟨a, ha⟩ := card_eq_one.1 (hcount i)
    rw [ha]
    refine ⟨fun c hc d hd => ?_, fun i j h => ?_⟩
    · rw [mem_singleton] at hc hd
      rw [hc, hd]
    · obtain ⟨h1, h2, -, -⟩ := h
      rw [mem_singleton] at h1 h2
      have := congrArg Prod.snd (h2.trans h1.symm)
      simp at this

/-- Border-strip tableaux of shape `λ` and type `1ⁿ` are the standard Young tableaux of shape
`λ`. -/
private def bstEquivSYT (hn : lam.cells.card = n) :
    {T : ↥(lam.cells \ (⊥ : YoungDiagram).cells) → Fin (List.replicate n 1).length //
      IsBorderStripTableau lam ⊥ (List.replicate n 1) T} ≃ StandardYoungTableau lam where
  toFun T := toSYT hn T.1 T.2
  invFun S := ⟨ofSYT hn S, isBorderStripTableau_ofSYT hn S⟩
  left_inv T := Subtype.ext <| funext fun c => Fin.ext (bstEntry_of_mem T.1 c)
  right_inv S := by
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
    change bstEntry (ofSYT hn S) i j = S.1 i j
    rw [bstEntry]
    split_ifs with h
    · rfl
    · exact (S.1.zeros' h).symm

end Replicate

/-- (7.79): for `λ ⊢ n`, `deg χ^λ = χ^λ(1ⁿ) = f^λ`, the number of standard Young tableaux of
shape `λ`. -/
@[enumerative_combinatorics "lem_7_17_p349_eq7_79"]
theorem borderStripChar_replicate_one {n : ℕ} (lam : n.Partition) :
    borderStripChar (youngDiagramOf lam) ⊥ (List.replicate n 1) =
      (numSYT (youngDiagramOf lam) : ℤ) := by
  classical
  have hn := card_cells_youngDiagramOf lam
  -- a border-strip tableau of type `1ⁿ` has height `0`
  have hheight : ∀ {T : ↥((youngDiagramOf lam).cells \ (⊥ : YoungDiagram).cells) →
      Fin (List.replicate n 1).length},
      IsBorderStripTableau (youngDiagramOf lam) ⊥ (List.replicate n 1) T → bstHeight T = 0 := by
    intro T hT
    refine sum_eq_zero fun i _ => ?_
    obtain ⟨a, ha⟩ := card_eq_one.1 (card_labelCells_of_replicate hT i)
    simp [ha, cellsHeight]
  rw [borderStripChar, sum_congr rfl fun T hT => by
    rw [hheight (mem_filter.1 hT).2, pow_zero], sum_const, nsmul_eq_mul,
    mul_one, numSYT, ← Nat.card_congr (bstEquivSYT hn), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

/-- `p_ν = ∑_{λ ⊢ n} χ^λ(ν) s_λ` for a partition `ν ⊢ n`: Corollary 7.17.4 for `α = ν`, its
parts in decreasing order. -/
theorem psumPartFun_eq_sum_charValue_smul_schurFun {n : ℕ} (ν : n.Partition) :
    psumPartFun ℚ ν =
      ∑ lam : n.Partition, (charValue lam ν : ℚ) • schurFun ℚ (youngDiagramOf lam) := by
  have hsum : (ν.parts.sort (· ≥ ·)).sum = n := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, ν.parts_sum]
  rw [psumPartFun, ← Multiset.sort_eq ν.parts (· ≥ ·), Multiset.map_coe, Multiset.prod_coe]
  simp only [charValue]
  generalize ν.parts.sort (· ≥ ·) = α at hsum ⊢
  subst hsum
  exact prod_psumFun_eq_sum_borderStripChar α

/-- Proposition 7.17.6(a): for partitions `μ, ν ⊢ n`,
`∑_{λ ⊢ n} χ^λ(μ) χ^λ(ν) = z_μ δ_{μν}`. -/
@[enumerative_combinatorics "prop_7_17_6a"]
theorem sum_charValue_mul_charValue {n : ℕ} (μ ν : n.Partition) :
    ∑ lam : n.Partition, charValue lam μ * charValue lam ν = if μ = ν then (zee μ : ℤ) else 0 := by
  -- Over `ℚ`, from `⟨p_μ, p_ν⟩ = z_μ δ_{μν}`, `⟨s_λ, s_ρ⟩ = δ_{λρ}` and
  -- `p_ν = ∑_λ χ^λ(ν) s_λ`.
  have hp : ∀ ρ : n.Partition, psumPartFun ℚ ρ ∈ symmetricFunctions ℚ := fun ρ =>
    mem_symmetricFunctions_of_mem_symmetricFunctionsDeg ℚ
      (psumPartFun_mem_symmetricFunctionsDeg ℚ ρ)
  obtain ⟨B, hB⟩ := exists_bilinForm_hallInner ℚ
  let S : n.Partition → symmetricFunctions ℚ := fun lam =>
    ⟨schurFun ℚ (youngDiagramOf lam), schurFun_mem_symmetricFunctions _⟩
  have hP : ∀ ρ : n.Partition,
      (⟨psumPartFun ℚ ρ, hp ρ⟩ : symmetricFunctions ℚ) =
        ∑ lam : n.Partition, (charValue lam ρ : ℚ) • S lam := fun ρ =>
    Subtype.ext (by simpa [S] using psumPartFun_eq_sum_charValue_smul_schurFun ρ)
  have hS : ∀ lam rho : n.Partition, B (S lam) (S rho) = if lam = rho then 1 else 0 := by
    intro lam rho
    rw [hB]
    simpa [Sigma.mk.inj_iff] using hallInner_schurFun ℚ ⟨n, lam⟩ ⟨n, rho⟩
  have h := hallInner_psumPartFun ⟨n, μ⟩ ⟨n, ν⟩
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
  have hrat : ∑ lam : n.Partition, (charValue lam μ : ℚ) * (charValue lam ν : ℚ) =
      if μ = ν then (zee μ : ℚ) else 0 := by
    rw [← h, ← hB ⟨_, hp μ⟩ ⟨_, hp ν⟩, hP, hP]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hS, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun lam _ => mul_comm _ _
  exact_mod_cast hrat

/-- Proposition 7.17.6(b): for partitions `λ, μ ⊢ n`,
`∑_{ν ⊢ n} z_ν⁻¹ χ^λ(ν) χ^μ(ν) = δ_{λμ}`. -/
@[enumerative_combinatorics "prop_7_17_6b"]
theorem sum_zee_inv_mul_charValue_mul_charValue {n : ℕ} (lam μ : n.Partition) :
    ∑ ν : n.Partition, (zee ν : ℚ)⁻¹ * (charValue lam ν : ℚ) * (charValue μ ν : ℚ) =
      if lam = μ then 1 else 0 := by
  classical
  -- The character table `X` satisfies `Xᵀ X = Z`, `Z` diagonal with entries `z_ν`, by (a); so
  -- `Z⁻¹ Xᵀ` is a left inverse of `X`, hence a right inverse.
  set X : Matrix n.Partition n.Partition ℚ := Matrix.of fun a b => (charValue a b : ℚ) with hX
  set D : Matrix n.Partition n.Partition ℚ := Matrix.diagonal fun b => (zee b : ℚ)⁻¹ with hD
  have h6a : ∀ a b : n.Partition,
      ∑ lam : n.Partition, (charValue lam a : ℚ) * (charValue lam b : ℚ) =
        if a = b then (zee a : ℚ) else 0 := fun a b => by
    exact_mod_cast sum_charValue_mul_charValue a b
  have h1 : D * (X.transpose * X) = 1 := by
    ext a b
    rw [hD, Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [hX, Matrix.transpose_apply, Matrix.of_apply, h6a, Matrix.one_apply]
    split_ifs with h
    · subst h
      exact inv_mul_cancel₀ (zee_ne_zero a)
    · exact mul_zero _
  rw [← Matrix.mul_assoc] at h1
  have h2 := congr($(mul_eq_one_comm.mp h1) lam μ)
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hD, Matrix.diagonal_mul]
  simp only [hX, Matrix.transpose_apply, Matrix.of_apply]
  ring

end EnumerativeCombinatorics
