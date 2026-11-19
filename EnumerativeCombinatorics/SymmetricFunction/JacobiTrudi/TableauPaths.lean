/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.JacobiTrudi.RowPath
public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Tableaux and nonintersecting lattice paths

The First Proof of the Jacobi-Trudi identity (Theorem 7.16.1 of Stanley, *Enumerative
Combinatorics* Vol. 2, pp. 342-343) reads row `i < n` of a filling `e` of the skew shape `λ/μ`,
with entries `≤ γ` weakly increasing along rows, as the lattice path `rowPath` from
`(β_i, γ)` to `(α_i, 0)`, where `α = λ + δ` and `β = μ + δ` (`shiftedRows`). The family of these
paths is nonintersecting exactly when the columns of `e` are strictly increasing, that is, when
`e` is a semistandard tableau; and every family of lattice paths of this type comes from such a
filling.

Row `i` and row `i + 1` are compared along the antidiagonals: the vertex number `r` of the path
of row `i` and the vertex number `r + μ_i - μ_{i+1} + 1` of the path of row `i + 1` lie on the same
antidiagonal. Strictly increasing columns keep the path of row `i + 1` strictly to the left of
that of row `i`; a column that is not strictly increasing makes the two paths meet (a discrete
intermediate value theorem).

## Main definitions

* `EnumerativeCombinatorics.tableauPaths`: the family of paths of the rows of a filling.

## Main results

* `EnumerativeCombinatorics.not_isIntersecting_tableauPaths`: strictly increasing columns
  give a nonintersecting family.
* `EnumerativeCombinatorics.isIntersecting_tableauPaths`: a column that is not strictly
  increasing gives an intersecting family.
* `EnumerativeCombinatorics.exists_tableauPaths_eq`: every family of the right type comes
  from a filling.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- If `μ ≤ λ`, then each row of `μ` is at most as long as the corresponding row of `λ`. -/
theorem rowLen_le_rowLen_of_le {mu lam : YoungDiagram} (h : mu ≤ lam) (i : ℕ) :
    mu.rowLen i ≤ lam.rowLen i := by
  by_contra h'
  push Not at h'
  have : (i, lam.rowLen i) ∈ mu := YoungDiagram.mem_iff_lt_rowLen.mpr h'
  exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp (h this))

section TwoRows

variable {lo₁ hi₁ b₁ lo₂ hi₂ b₂ γ : ℕ} {f₁ f₂ : ℕ → ℕ}

/-- If the columns of two consecutive rows are strictly increasing, the lower row has passed at
most `lo₁ - lo₂` more cells along each antidiagonal than the upper row. -/
theorem horizontalStepCount_lower_le (hlo : lo₂ ≤ lo₁) (hhi : hi₂ ≤ hi₁)
    (hcol : ∀ c, lo₁ ≤ c → c < hi₂ → f₁ c < f₂ c) (r : ℕ) :
    horizontalStepCount lo₂ hi₂ f₂ (r + (lo₁ - lo₂ + 1)) ≤
      horizontalStepCount lo₁ hi₁ f₁ r + (lo₁ - lo₂) := by
  calc horizontalStepCount lo₂ hi₂ f₂ (r + (lo₁ - lo₂ + 1))
      ≤ #(Ico lo₂ lo₁ ∪ {c ∈ Ico lo₁ hi₁ | c - lo₁ + f₁ c < r}) := by
        refine card_le_card fun c => ?_
        simp only [mem_filter, mem_Ico, mem_union]
        intro ⟨⟨h1, h2⟩, h3⟩
        by_cases hc : c < lo₁
        · exact Or.inl ⟨h1, hc⟩
        · have := hcol c (by omega) h2
          exact Or.inr ⟨⟨by omega, by omega⟩, by omega⟩
    _ ≤ #(Ico lo₂ lo₁) + horizontalStepCount lo₁ hi₁ f₁ r := card_union_le _ _
    _ = horizontalStepCount lo₁ hi₁ f₁ r + (lo₁ - lo₂) := by rw [Nat.card_Ico, add_comm]

/-- If a column of two consecutive rows is not strictly increasing, their paths meet. -/
theorem exists_pathVertexClamp_rowPath_eq
    (hf₁ : ∀ c c', lo₁ ≤ c → c ≤ c' → c' < hi₁ → f₁ c ≤ f₁ c')
    (hγ₂ : ∀ c, lo₂ ≤ c → c < hi₂ → f₂ c ≤ γ)
    (hf₂ : ∀ c c', lo₂ ≤ c → c ≤ c' → c' < hi₂ → f₂ c ≤ f₂ c')
    (hlo : lo₂ ≤ lo₁) (hhi : hi₂ ≤ hi₁) (hb : b₁ = b₂ + (lo₁ - lo₂ + 1))
    {c : ℕ} (hc : lo₁ ≤ c) (hc' : c < hi₂) (hle : f₂ c ≤ f₁ c) :
    ∃ r ≤ hi₁ - lo₁ + γ, r + (lo₁ - lo₂ + 1) ≤ hi₂ - lo₂ + γ ∧
      pathVertexClamp (rowPath lo₁ hi₁ b₁ γ f₁) r =
        pathVertexClamp (rowPath lo₂ hi₂ b₂ γ f₂) (r + (lo₁ - lo₂ + 1)) := by
  set g := lo₁ - lo₂ + 1 with hg
  set F : ℕ → ℤ := fun r =>
    (horizontalStepCount lo₁ hi₁ f₁ r : ℤ) + g - horizontalStepCount lo₂ hi₂ f₂ (r + g) with hF
  have hγc := hγ₂ c (by omega) hc'
  obtain ⟨r, hr, hFr⟩ : ∃ r ≤ c - lo₁ + f₂ c, F r = 0 := by
    refine exists_eq_zero_of_sub_one_le ?_ ?_ fun j _ => ?_
    · have := horizontalStepCount_le_self (lo := lo₂) (hi := hi₂) (f := f₂) g
      simp only [hF, horizontalStepCount_zero, zero_add]
      omega
    · have h1 := (lt_horizontalStepCount_iff hf₂ (by omega : lo₂ ≤ c) hc'
        (c - lo₁ + f₂ c + g)).mpr (by omega)
      have h2 := (lt_horizontalStepCount_iff hf₁ hc (by omega : c < hi₁) (c - lo₁ + f₂ c)).not.mpr
        (by omega)
      simp only [hF]
      omega
    · have h1 := horizontalStepCount_mono (lo := lo₁) (hi := hi₁) (f := f₁) (by omega : j ≤ j + 1)
      have h2 := horizontalStepCount_succ_le hf₂ (j + g)
      simp only [hF, show j + 1 + g = j + g + 1 by omega]
      omega
  refine ⟨r, by omega, by omega, ?_⟩
  rw [pathVertexClamp_rowPath (by omega), pathVertexClamp_rowPath (by omega)]
  simp only [hF] at hFr
  funext j
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    omega
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    omega

end TwoRows

/-- The path `rowPath lo hi b γ f` depends only on the values of `f` on `[lo, hi)`. -/
theorem rowPath_congr {lo hi b γ : ℕ} {f f' : ℕ → ℕ} (h : ∀ c, lo ≤ c → c < hi → f c = f' c) :
    rowPath lo hi b γ f = rowPath lo hi b γ f' := by
  have : ∀ r, horizontalStepCount lo hi f r = horizontalStepCount lo hi f' r := fun r => by
    unfold horizontalStepCount
    congr 1
    refine filter_congr fun c hc => ?_
    simp only [mem_Ico] at hc
    rw [h c hc.1 hc.2]
  simp only [rowPath, this]

section Tableau

variable (n γ : ℕ) (lam mu : YoungDiagram)

/-- The family of the lattice paths of the rows `i < n` of a filling `e` of `λ/μ`: the path of
row `i` runs from `(μ_i + n - 1 - i, γ)` to `(λ_i + n - 1 - i, 0)`. -/
def tableauPaths (e : ℕ → ℕ → ℕ) : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ :=
  fun i => rowPath (mu.rowLen i) (lam.rowLen i) (shiftedRows n mu i) γ (e i)

variable {n γ lam mu}

/-- The `i`-th entry of `shiftedRows n μ` is `μ_i + n - 1 - i`. -/
theorem shiftedRows_apply (i : Fin n) : shiftedRows n mu i = mu.rowLen i + (n - 1 - i) := rfl

/-- The `i`-th path of `tableauPaths` is the row path of row `i` of the filling. -/
theorem tableauPaths_apply (e : ℕ → ℕ → ℕ) (i : Fin n) :
    tableauPaths n γ lam mu e i =
      rowPath (mu.rowLen i) (lam.rowLen i) (shiftedRows n mu i) γ (e i) := rfl

/-- Strictly increasing columns give a nonintersecting family of paths. -/
theorem not_isIntersecting_tableauPaths {e : ℕ → ℕ → ℕ}
    (hcol : ∀ i, i + 1 < n → ∀ c, mu.rowLen i ≤ c → c < lam.rowLen (i + 1) →
      e i c < e (i + 1) c) :
    ¬ IsIntersecting (tableauPaths n γ lam mu e) := by
  set β : ℕ → ℕ := fun i => mu.rowLen i + (n - 1 - i) with hβ
  set x : ℕ → ℕ → ℤ := fun i r =>
    (β i : ℤ) + horizontalStepCount (mu.rowLen i) (lam.rowLen i) (e i) r with hx
  have hβanti : ∀ i j, i ≤ j → β j ≤ β i := fun i j hij => by
    have := mu.rowLen_anti i j hij
    simp only [hβ]
    omega
  have hstep : ∀ i, i + 1 < n → ∀ r, x (i + 1) (r + (β i - β (i + 1))) < x i r := by
    intro i hi r
    have h1 := mu.rowLen_anti i (i + 1) (Nat.le_succ i)
    have h2 := horizontalStepCount_lower_le h1 (lam.rowLen_anti i (i + 1) (Nat.le_succ i))
      (hcol i hi) r
    have h3 : β i - β (i + 1) = mu.rowLen i - mu.rowLen (i + 1) + 1 := by
      simp only [hβ]
      omega
    simp only [hx, h3]
    simp only [hβ]
    push_cast
    omega
  have hchain : ∀ d i, i + d + 1 < n → ∀ r, x (i + d + 1) (r + (β i - β (i + d + 1))) < x i r := by
    intro d
    induction d with
    | zero => exact fun i hi r => hstep i (by omega) r
    | succ d ih =>
      intro i hi r
      rw [show i + (d + 1) + 1 = i + d + 1 + 1 by omega]
      have h1 := hβanti i (i + d + 1) (by omega)
      have h2 := hβanti (i + d + 1) (i + d + 1 + 1) (by omega)
      have := hstep (i + d + 1) (by omega) (r + (β i - β (i + d + 1)))
      rw [show r + (β i - β (i + d + 1)) + (β (i + d + 1) - β (i + d + 1 + 1)) =
        r + (β i - β (i + d + 1 + 1)) by omega] at this
      exact this.trans (ih i (by omega) r)
  rintro ⟨i, j, hij, s, t, hst⟩
  wlog hlt : i < j generalizing i j s t
  · exact this j i hij.symm t s hst.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  simp only [tableauPaths, rowPath, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1
  have e0 : β i + horizontalStepCount (mu.rowLen i) (lam.rowLen i) (e i) s =
      β j + horizontalStepCount (mu.rowLen j) (lam.rowLen j) (e j) t := by
    simp only [hβ]
    exact_mod_cast h0
  have hji : (i : ℕ) + ((j : ℕ) - i - 1) + 1 = j := by omega
  have := hchain ((j : ℕ) - i - 1) i (by omega) s
  rw [hji] at this
  have hβij := hβanti i j hlt.le
  have ht : (t : ℕ) = s + (β i - β j) := by omega
  simp only [hx, ← ht] at this
  omega

/-- A column that is not strictly increasing makes the paths of two consecutive rows meet. -/
theorem isIntersecting_tableauPaths {e : ℕ → ℕ → ℕ}
    (hγ : ∀ i < n, ∀ c, mu.rowLen i ≤ c → c < lam.rowLen i → e i c ≤ γ)
    (hf : ∀ i < n, ∀ c c', mu.rowLen i ≤ c → c ≤ c' → c' < lam.rowLen i → e i c ≤ e i c')
    {i : ℕ} (hi : i + 1 < n) {c : ℕ} (hc : mu.rowLen i ≤ c) (hc' : c < lam.rowLen (i + 1))
    (hle : e (i + 1) c ≤ e i c) :
    IsIntersecting (tableauPaths n γ lam mu e) := by
  have hmu := mu.rowLen_anti i (i + 1) (Nat.le_succ i)
  have hlam := lam.rowLen_anti i (i + 1) (Nat.le_succ i)
  obtain ⟨r, hr, hr', heq⟩ := exists_pathVertexClamp_rowPath_eq (b₂ := shiftedRows n mu ⟨i + 1, hi⟩)
    (b₁ := shiftedRows n mu ⟨i, by omega⟩) (hf i (by omega)) (hγ (i + 1) hi) (hf (i + 1) hi)
    hmu hlam (by simp only [shiftedRows_apply]; omega) hc hc' hle
  refine ⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, by simp [Fin.ext_iff], ⟨r, Nat.lt_succ_of_le hr⟩,
    ⟨r + (mu.rowLen i - mu.rowLen (i + 1) + 1), Nat.lt_succ_of_le hr'⟩, ?_⟩
  rw [← pathVertexClamp_val, ← pathVertexClamp_val]
  exact heq

/-- The paths of a filling with weakly increasing rows of entries `≤ γ` form an `n`-path of type
`(λ + δ, μ + δ, γ, 0)`. -/
theorem tableauPaths_mem_nPathsOfType {e : ℕ → ℕ → ℕ} (hmu : mu ≤ lam)
    (hγ : ∀ i < n, ∀ c, mu.rowLen i ≤ c → c < lam.rowLen i → e i c ≤ γ)
    (hf : ∀ i < n, ∀ c c', mu.rowLen i ≤ c → c ≤ c' → c' < lam.rowLen i → e i c ≤ e i c') :
    tableauPaths n γ lam mu e ∈
      nPathsOfType (shiftedRows n lam) (shiftedRows n mu) (fun _ => γ) (fun _ => 0) := by
  intro i
  have h := rowLen_le_rowLen_of_le hmu i
  refine ⟨isRightDownPath_rowPath (hγ i i.isLt) (hf i i.isLt), rowPath_snd_zero, ?_⟩
  have hend : shiftedRows n mu i + (lam.rowLen i - mu.rowLen i) = shiftedRows n lam i := by
    simp only [shiftedRows_apply]
    omega
  rw [tableauPaths_apply, rowPath_snd_last (hγ i i.isLt), hend, Nat.cast_zero]

/-- Every `n`-path of type `(λ + δ, μ + δ, γ, 0)` is the family of paths of a filling with weakly
increasing rows of entries `≤ γ`, vanishing outside `λ/μ` and outside the rows `i < n`. -/
theorem exists_tableauPaths_eq (hmu : mu ≤ lam) {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    (hL : L ∈ nPathsOfType (shiftedRows n lam) (shiftedRows n mu) (fun _ => γ) (fun _ => 0)) :
    ∃ e : ℕ → ℕ → ℕ, (∀ i < n, ∀ c, mu.rowLen i ≤ c → c < lam.rowLen i → e i c ≤ γ) ∧
      (∀ i < n, ∀ c c', mu.rowLen i ≤ c → c ≤ c' → c' < lam.rowLen i → e i c ≤ e i c') ∧
      (∀ i c, ¬ (i < n ∧ mu.rowLen i ≤ c ∧ c < lam.rowLen i) → e i c = 0) ∧
      tableauPaths n γ lam mu e = L := by
  have hrow : ∀ i : Fin n, ∃ f : ℕ → ℕ,
      (∀ c, mu.rowLen i ≤ c → c < lam.rowLen i → f c ≤ γ) ∧
      (∀ c c', mu.rowLen i ≤ c → c ≤ c' → c' < lam.rowLen i → f c ≤ f c') ∧
      rowPath (mu.rowLen i) (lam.rowLen i) (shiftedRows n mu i) γ f = L i := by
    intro i
    obtain ⟨hp, h0, hl⟩ := hL i
    have h := rowLen_le_rowLen_of_le hmu i
    have hend : shiftedRows n mu i + (lam.rowLen i - mu.rowLen i) = shiftedRows n lam i := by
      simp only [shiftedRows_apply]
      omega
    refine exists_rowPath_eq hp h0 ?_
    rw [hl, hend, Nat.cast_zero]
  choose f hfγ hfm hfL using hrow
  classical
  refine ⟨fun i c => if h : i < n then
      (if mu.rowLen i ≤ c ∧ c < lam.rowLen i then f ⟨i, h⟩ c else 0) else 0,
    fun i hi c hc hc' => ?_, fun i hi c c' hc hcc' hc' => ?_, fun i c h => ?_, ?_⟩
  · simp only [dif_pos hi, if_pos (And.intro hc hc')]
    exact hfγ ⟨i, hi⟩ c hc hc'
  · simp only [dif_pos hi, if_pos (And.intro hc (lt_of_le_of_lt hcc' hc')),
      if_pos (And.intro (hc.trans hcc') hc')]
    exact hfm ⟨i, hi⟩ c c' hc hcc' hc'
  · dsimp only
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ h
    · rfl
    · rfl
  · funext i
    rw [← hfL i, tableauPaths_apply]
    refine rowPath_congr fun c hc hc' => ?_
    simp only [dif_pos i.isLt, Fin.eta, if_pos (And.intro hc hc')]

/-- The weight of the family of paths of a filling: `∏_{i < n} ∏_{μ_i ≤ c < λ_i} x_{γ - e i c}`. -/
theorem nPathWeight_tableauPaths {e : ℕ → ℕ → ℕ}
    (hγ : ∀ i < n, ∀ c, mu.rowLen i ≤ c → c < lam.rowLen i → e i c ≤ γ)
    (hf : ∀ i < n, ∀ c c', mu.rowLen i ≤ c → c ≤ c' → c' < lam.rowLen i → e i c ≤ e i c') :
    nPathWeight (tableauPaths n γ lam mu e) =
      ∏ i : Fin n, ∏ c ∈ Ico (mu.rowLen i) (lam.rowLen i), MvPolynomial.X (γ - e i c) := by
  simp only [nPathWeight, tableauPaths]
  exact prod_congr rfl fun i _ => pathWeight_rowPath (hγ i i.isLt) (hf i i.isLt)

end Tableau

end EnumerativeCombinatorics
