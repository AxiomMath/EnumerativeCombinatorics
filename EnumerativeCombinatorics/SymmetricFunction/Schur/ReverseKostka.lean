/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic

/-!
# Reverse and ordinary skew Kostka numbers agree (Proposition 7.10.4)

Let `λ/μ` be a skew shape and `α` a weak composition, and choose `N` larger than every index
in the support of `α`. The map `k ↦ N - 1 - k` reverses the order of `[0, N)`; applying it to
the entries of a reverse SSYT of shape `λ/μ` and type `α` (whose entries all lie in `[0, N)`)
gives an SSYT of shape `λ/μ` whose type is `α` with its first `N` parts reversed, and this is a
bijection. Since `s_{λ/μ}` is a symmetric function (Theorem 7.10.2), its coefficients at `α` and
at the reversed composition agree, so `K̂_{λ/μ, α} = K_{λ/μ, α}`.

## Main results

* `reverseEquiv`: the bijection between reverse SSYT of type `α` and SSYT of the
  reversed type.
* `skewKostka_revComp`: skew Kostka numbers are invariant under the reversal.

Proposition 7.10.4 itself is proved from these in
`EnumerativeCombinatorics.SymmetricFunction.Schur.Kostka`.

## References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][stanley1999], Proposition 7.10.4.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries

/-- The involution of `ℕ` reversing `[0, N)`: `k ↦ N - 1 - k` for `k < N`, the identity
elsewhere. -/
def revN (N k : ℕ) : ℕ := if k < N then N - 1 - k else k

/-- `revN N` is an involution. -/
theorem revN_involutive (N : ℕ) : Function.Involutive (revN N) := by
  intro k
  unfold revN
  split_ifs <;> omega

/-- `revN N a = k` if and only if `a = revN N k`. -/
theorem revN_eq_iff {N a k : ℕ} : revN N a = k ↔ a = revN N k := by
  constructor
  · rintro rfl
    exact (revN_involutive N a).symm
  · rintro rfl
    exact revN_involutive N k

/-- On `[0, N)`, `revN N` is order-reversing for `≤`. -/
theorem revN_le_revN {N a b : ℕ} (ha : a < N) (hb : b < N) : revN N a ≤ revN N b ↔ b ≤ a := by
  unfold revN
  rw [if_pos ha, if_pos hb]
  omega

/-- On `[0, N)`, `revN N` is order-reversing for `<`. -/
theorem revN_lt_revN {N a b : ℕ} (ha : a < N) (hb : b < N) : revN N a < revN N b ↔ b < a := by
  unfold revN
  rw [if_pos ha, if_pos hb]
  omega

/-- The reversal of `[0, N)` as a permutation of `ℕ`. -/
def revPerm (N : ℕ) : Equiv.Perm ℕ := (revN_involutive N).toPerm _

/-- `revPerm N` acts as `revN N`. -/
theorem revPerm_apply (N k : ℕ) : revPerm N k = revN N k := rfl

/-- The weak composition `α` with its first `N` parts reversed. -/
noncomputable def revComp (N : ℕ) (α : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.embDomain (revPerm N).toEmbedding α

/-- The `k`-th part of `revComp N α` is the `revN N k`-th part of `α`. -/
theorem revComp_apply (N : ℕ) (α : ℕ →₀ ℕ) (k : ℕ) : revComp N α k = α (revN N k) := by
  conv_lhs => rw [← revN_involutive N k]
  exact Finsupp.embDomain_apply_self _ _ _

variable {lam μ : YoungDiagram}

/-- If `(i₁, j₁)` is weakly up-and-left of `(i₂, j₂)`, `(i₂, j₂) ∈ λ` and `(i₁, j₁) ∉ μ`, then
both cells lie in `λ/μ`. -/
theorem skew_cells {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂)
    (h₂ : (i₂, j₂) ∈ lam) (h₁ : (i₁, j₁) ∉ μ) :
    ((i₁, j₁) ∈ lam ∧ (i₁, j₁) ∉ μ) ∧ ((i₂, j₂) ∈ lam ∧ (i₂, j₂) ∉ μ) :=
  ⟨⟨lam.up_left_mem hi hj h₂, h₁⟩, ⟨h₂, fun h' => h₁ (μ.up_left_mem hi hj h')⟩⟩

/-- A cell lies in `λ.cells \ μ.cells` if and only if it lies in `λ` and not in `μ`. -/
theorem mem_skew_iff {c : ℕ × ℕ} : c ∈ lam.cells \ μ.cells ↔ c ∈ lam ∧ c ∉ μ := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]

/-- Reversing the entries of a reverse SSYT with entries `< N` on `λ/μ` gives an SSYT. -/
def ssytOfReverseTableau (N : ℕ) (T : SkewReverseTableau lam μ)
    (hT : ∀ i j, (i, j) ∈ lam → (i, j) ∉ μ → T.entry i j < N) :
    SkewSemistandardYoungTableau lam μ where
  inner_le := T.inner_le
  entry i j := if (i, j) ∈ lam ∧ (i, j) ∉ μ then revN N (T.entry i j) else 0
  row_weak' {i j₁ j₂} h h₂ h₁ := by
    obtain ⟨c₁, c₂⟩ := skew_cells le_rfl h.le h₂ h₁
    rw [if_pos c₁, if_pos c₂, revN_le_revN (hT _ _ c₁.1 c₁.2) (hT _ _ c₂.1 c₂.2)]
    exact T.row_weak' h h₂ h₁
  col_strict' {i₁ i₂ j} h h₂ h₁ := by
    obtain ⟨c₁, c₂⟩ := skew_cells h.le le_rfl h₂ h₁
    rw [if_pos c₁, if_pos c₂, revN_lt_revN (hT _ _ c₁.1 c₁.2) (hT _ _ c₂.1 c₂.2)]
    exact T.col_strict' h h₂ h₁
  zeros' {i j} h := by
    rw [if_neg]
    rintro ⟨h₁, h₂⟩
    exact h.elim (· h₁) h₂

/-- Reversing the entries of an SSYT with entries `< N` on `λ/μ` gives a reverse SSYT. -/
def reverseTableauOfSSYT (N : ℕ) (S : SkewSemistandardYoungTableau lam μ)
    (hS : ∀ i j, (i, j) ∈ lam → (i, j) ∉ μ → S i j < N) : SkewReverseTableau lam μ where
  inner_le := S.inner_le
  entry i j := if (i, j) ∈ lam ∧ (i, j) ∉ μ then revN N (S i j) else 0
  row_weak' {i j₁ j₂} h h₂ h₁ := by
    obtain ⟨c₁, c₂⟩ := skew_cells le_rfl h.le h₂ h₁
    rw [if_pos c₁, if_pos c₂, revN_le_revN (hS _ _ c₂.1 c₂.2) (hS _ _ c₁.1 c₁.2)]
    exact S.row_weak' h h₂ h₁
  col_strict' {i₁ i₂ j} h h₂ h₁ := by
    obtain ⟨c₁, c₂⟩ := skew_cells h.le le_rfl h₂ h₁
    rw [if_pos c₁, if_pos c₂, revN_lt_revN (hS _ _ c₂.1 c₂.2) (hS _ _ c₁.1 c₁.2)]
    exact S.col_strict' h h₂ h₁
  zeros' {i j} h := by
    rw [if_neg]
    rintro ⟨h₁, h₂⟩
    exact h.elim (· h₁) h₂

/-- The multiplicity of `k` in the type of `ssytOfReverseTableau N T hT` is that of `revN N k` in
the type of `T`. -/
theorem content_ssytOfReverseTableau (N : ℕ) (T : SkewReverseTableau lam μ)
    (hT : ∀ i j, (i, j) ∈ lam → (i, j) ∉ μ → T.entry i j < N) (k : ℕ) :
    (ssytOfReverseTableau N T hT).content k = T.content (revN N k) := by
  unfold SkewSemistandardYoungTableau.content SkewReverseTableau.content
  congr 1
  refine Finset.filter_congr fun c hc => ?_
  change (if (c.1, c.2) ∈ lam ∧ (c.1, c.2) ∉ μ then _ else _) = k ↔ _
  rw [if_pos (mem_skew_iff.mp hc), revN_eq_iff]

/-- The multiplicity of `k` in the type of `reverseTableauOfSSYT N S hS` is that of `revN N k` in
the type of `S`. -/
theorem content_reverseTableauOfSSYT (N : ℕ) (S : SkewSemistandardYoungTableau lam μ)
    (hS : ∀ i j, (i, j) ∈ lam → (i, j) ∉ μ → S i j < N) (k : ℕ) :
    (reverseTableauOfSSYT N S hS).content k = S.content (revN N k) := by
  unfold SkewSemistandardYoungTableau.content SkewReverseTableau.content
  congr 1
  refine Finset.filter_congr fun c hc => ?_
  change (if (c.1, c.2) ∈ lam ∧ (c.1, c.2) ∉ μ then _ else _) = k ↔ _
  rw [if_pos (mem_skew_iff.mp hc), revN_eq_iff]

/-- Every entry `k` of a reverse SSYT on `λ/μ` has a positive multiplicity in its type. -/
theorem reverse_content_pos (T : SkewReverseTableau lam μ) {i j : ℕ}
    (h₁ : (i, j) ∈ lam) (h₂ : (i, j) ∉ μ) : 0 < T.content (T.entry i j) :=
  Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨mem_skew_iff.mpr ⟨h₁, h₂⟩, rfl⟩⟩

/-- Every entry `k` of an SSYT on `λ/μ` has a positive multiplicity in its type. -/
theorem ssyt_content_pos (S : SkewSemistandardYoungTableau lam μ) {i j : ℕ}
    (h₁ : (i, j) ∈ lam) (h₂ : (i, j) ∉ μ) : 0 < S.content (S i j) :=
  Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨mem_skew_iff.mpr ⟨h₁, h₂⟩, rfl⟩⟩

/-- If `α` vanishes from `N` on and `α m > 0`, then `m < N`. -/
theorem lt_of_content_eq {α : ℕ →₀ ℕ} {N : ℕ} (hN : ∀ k, N ≤ k → α k = 0) {m : ℕ}
    (hm : 0 < α m) : m < N := by
  by_contra h
  rw [hN m (not_lt.mp h)] at hm
  exact lt_irrefl 0 hm

/-- Entry reversal is a bijection between reverse SSYT of shape `λ/μ` and type `α` and SSYT of
shape `λ/μ` whose type is `α` with its first `N` parts reversed, when `α` vanishes from `N` on. -/
def reverseEquiv (α : ℕ →₀ ℕ) (N : ℕ) (hN : ∀ k, N ≤ k → α k = 0) :
    {T : SkewReverseTableau lam μ // ∀ k, T.content k = α k} ≃
      {S : SkewSemistandardYoungTableau lam μ // ∀ k, S.content k = revComp N α k} where
  toFun T := ⟨ssytOfReverseTableau N T.1 fun _ _ h₁ h₂ =>
      lt_of_content_eq hN ((T.2 _).symm ▸ reverse_content_pos T.1 h₁ h₂), fun k => by
    rw [content_ssytOfReverseTableau, T.2, revComp_apply]⟩
  invFun S := ⟨reverseTableauOfSSYT N S.1 fun _ _ h₁ h₂ => by
      have hpos := (S.2 _).symm ▸ ssyt_content_pos S.1 h₁ h₂
      rw [revComp_apply] at hpos
      have hlt := lt_of_content_eq hN hpos
      by_contra hge
      unfold revN at hlt
      rw [if_neg hge] at hlt
      exact hge hlt, fun k => by
    rw [content_reverseTableauOfSSYT, S.2, revComp_apply, revN_involutive]⟩
  left_inv T := by
    obtain ⟨⟨hle, e, r, c, z⟩, hT⟩ := T
    refine Subtype.ext ?_
    simp only [reverseTableauOfSSYT, ssytOfReverseTableau]
    congr
    funext i j
    change (if (i, j) ∈ lam ∧ (i, j) ∉ μ then revN N
      (if (i, j) ∈ lam ∧ (i, j) ∉ μ then revN N (e i j) else 0) else 0) = e i j
    by_cases h : (i, j) ∈ lam ∧ (i, j) ∉ μ
    · rw [if_pos h, if_pos h, revN_involutive]
    · rw [if_neg h, z]
      by_cases h' : (i, j) ∈ lam
      · exact Or.inr (not_not.mp fun h'' => h ⟨h', h''⟩)
      · exact Or.inl h'
  right_inv S := by
    obtain ⟨S, hS⟩ := S
    refine Subtype.ext (DFunLike.ext' (funext₂ fun i j => ?_))
    change (if (i, j) ∈ lam ∧ (i, j) ∉ μ then revN N
      (if (i, j) ∈ lam ∧ (i, j) ∉ μ then revN N (S i j) else 0) else 0) = S i j
    by_cases h : (i, j) ∈ lam ∧ (i, j) ∉ μ
    · rw [if_pos h, if_pos h, revN_involutive]
    · rw [if_neg h, eq_comm]
      refine S.zeros' ?_
      by_cases h' : (i, j) ∈ lam
      · exact Or.inr (not_not.mp fun h'' => h ⟨h', h''⟩)
      · exact Or.inl h'

/-- The skew Kostka numbers are invariant under reversing the first `N` parts of the type. -/
theorem skewKostka_revComp (lam μ : YoungDiagram) (α : ℕ →₀ ℕ) (N : ℕ) :
    skewKostka lam μ (revComp N α) = skewKostka lam μ α := by
  by_cases h : μ ≤ lam
  · have hs := (skewSchurFun_mem_symmetricFunctionsDeg ℤ h).1.1
    have hfix : renameEquiv ℤ (revPerm N) (skewSchurFun ℤ lam μ) = skewSchurFun ℤ lam μ :=
      (Algebra.mem_iInf.mp hs) (revPerm N)
    have hc := coeff_embDomain_rename (R := ℤ) (revPerm N).toEmbedding
      (skewSchurFun ℤ lam μ) α
    change coeff (revComp N α) (renameEquiv ℤ (revPerm N) (skewSchurFun ℤ lam μ)) = _ at hc
    rw [hfix] at hc
    change ((skewKostka lam μ (revComp N α) : ℕ) : ℤ) = (skewKostka lam μ α : ℕ) at hc
    exact_mod_cast hc
  · have hE : ∀ d : ℕ →₀ ℕ, skewKostka lam μ d = 0 := fun d => by
      have : IsEmpty {T : SkewSemistandardYoungTableau lam μ // ∀ k, T.content k = d k} :=
        ⟨fun T => h T.1.inner_le⟩
      rw [skewKostka, Nat.card_of_isEmpty]
    rw [hE, hE]

end EnumerativeCombinatorics
