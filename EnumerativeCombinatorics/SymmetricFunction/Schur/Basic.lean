/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.SkewTableau
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf
public import EnumerativeCombinatorics.SymmetricFunction.Schur.BenderKnuth

/-!
# Schur functions (Section 7.10)

This file proves the lemmas behind three elementary facts used in Section 7.10 of Stanley,
*Enumerative Combinatorics* Vol. 2:

* for each weak composition `α`, only finitely many semistandard tableaux of skew shape `λ/μ`
  have type `α`: every entry on `λ/μ` is at most the largest index in the support of `α`, and
  every entry off `λ/μ` is `0`;
* the skew Schur function of shape `λ/∅` is the Schur function of shape `λ`;
* a power series invariant under every interchange of `x_i` and `x_{i+1}` is invariant under
  every permutation of the variables.

Section 7.10 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 309-311,
with the convention of p. 337. The definitions (semistandard tableaux of skew shape, their type,
Kostka numbers, `schurFun`, `skewSchurFun`) are in `EnumerativeCombinatorics.Definitions`;
this file states:

* for each `α` only finitely many SSYT of shape `λ/μ` have type `α` (p. 310);
* `s_{λ/∅} = s_λ` (p. 310);
* `s_{λ/μ} = 0` when `μ ⊄ λ` (the convention of p. 337);
* a series invariant under every interchange of `x_i` and `x_{i+1}` is invariant under every
  permutation of the variables (the "[why?]" of the proof of Theorem 7.10.2, p. 311);
* Theorem 7.10.2: `s_{λ/μ}` is a symmetric function, homogeneous of degree `|λ/μ|`;
* (7.35) `s_λ = ∑_{μ ⊢ n} K_{λμ} m_μ` and (7.36) `s_{λ/ν} = ∑_{μ ⊢ n} K_{λ/ν,μ} m_μ`.

Variables are `0`-indexed: the book's `x_i` is `X (i - 1)`, and a tableau entry `k` is the
book's entry `k + 1`. The size `|λ/μ|` of a skew shape is `(λ.cells \ μ.cells).card`.

## Main results

* `SkewSemistandardYoungTableau.entry_le_sup_support_of_content_eq`: the entries of a skew
  tableau of type `α` are bounded by the largest index in the support of `α`.
* `renameEquiv_eq_of_mem_closure_adjSwaps`: the permutations fixing a series form a
  subgroup, so a series fixed by the adjacent transpositions is fixed by the subgroup they
  generate.

The three facts themselves are stated and proved in
this file.

## Implementation notes

For the last result, the coefficient of `x^d` in the renaming of `f` along a permutation `σ`
is the coefficient of `x^{d ∘ σ}` in `f`; it only depends on `σ` on the finite set
`σ⁻¹ (supp d)`. On a finite set, `σ` agrees with a product of adjacent transpositions, and the
permutations fixing `f` form a subgroup.

## References

* [Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries

variable (R : Type*) [CommRing R]

/-! ### Finiteness of the set of skew tableaux of a given type -/

namespace SkewSemistandardYoungTableau

variable {lam μ : YoungDiagram}

/-- An entry of a skew tableau of type `α` on a cell of `λ` is at most the largest index in the
support of `α`. -/
theorem entry_le_sup_support_of_content_eq {α : ℕ →₀ ℕ} (T : SkewSemistandardYoungTableau lam μ)
    (hT : ∀ k, T.content k = α k) {c : ℕ × ℕ} (hc : c ∈ lam.cells) :
    T c.1 c.2 ≤ α.support.sup id := by
  by_cases hμ : c ∈ μ
  · rw [show T c.1 c.2 = 0 from T.zeros' (Or.inr hμ)]
    exact Nat.zero_le _
  · have hpos : 0 < T.content (T c.1 c.2) :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hc, hμ⟩, rfl⟩⟩
    rw [hT] at hpos
    exact Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hpos.ne')

end SkewSemistandardYoungTableau

/-! ### Invariance under adjacent transpositions -/

section SwapInvariance

/-- The adjacent transpositions `(i, i + 1)` of `ℕ`. -/
def adjSwaps : Set (Equiv.Perm ℕ) := Set.range fun i : ℕ => Equiv.swap i (i + 1)

/-- Every adjacent transposition is a swap. -/
theorem isSwap_of_mem_adjSwaps : ∀ σ ∈ adjSwaps, σ.IsSwap := by
  rintro _ ⟨i, rfl⟩
  exact ⟨i, i + 1, by omega, rfl⟩

/-- Every natural number lies in the orbit of `0` under the adjacent transpositions. -/
theorem mem_orbit_closure_adjSwaps_zero (n : ℕ) :
    n ∈ MulAction.orbit (Subgroup.closure adjSwaps) 0 := by
  induction n with
  | zero => exact MulAction.mem_orbit_self 0
  | succ n ih =>
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp ih
    have hs : Equiv.swap n (n + 1) ∈ Subgroup.closure adjSwaps :=
      Subgroup.subset_closure (Set.mem_range_self n)
    refine MulAction.mem_orbit_iff.mpr ⟨⟨Equiv.swap n (n + 1), hs⟩ * g, ?_⟩
    rw [mul_smul, hg, Subgroup.smul_def]
    exact Equiv.swap_apply_left n (n + 1)

/-- Every transposition of `ℕ` is a product of adjacent transpositions. -/
theorem swap_mem_closure_adjSwaps (x y : ℕ) : Equiv.swap x y ∈ Subgroup.closure adjSwaps := by
  refine (swap_mem_closure_isSwap isSwap_of_mem_adjSwaps).2 ?_
  rw [MulAction.orbit_eq_iff.mpr (mem_orbit_closure_adjSwaps_zero y)]
  exact mem_orbit_closure_adjSwaps_zero x

/-- On a finite set, every permutation of `ℕ` agrees with a product of adjacent
transpositions. -/
theorem exists_mem_closure_adjSwaps_eqOn (g : Equiv.Perm ℕ) (A : Finset ℕ) :
    ∃ ρ ∈ Subgroup.closure adjSwaps, ∀ a ∈ A, ρ a = g a := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1, Subgroup.one_mem _, by simp⟩
  | insert a A ha ih =>
    obtain ⟨ρ, hρ, hρA⟩ := ih
    refine ⟨Equiv.swap (ρ a) (g a) * ρ,
      Subgroup.mul_mem _ (swap_mem_closure_adjSwaps _ _) hρ, ?_⟩
    intro b hb
    rw [Equiv.Perm.mul_apply]
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Equiv.swap_apply_left _ _
    · have hba : b ≠ a := fun h => ha (h ▸ hb)
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => hba (ρ.injective h)), hρA b hb]
      · intro h
        exact hba (g.injective ((hρA b hb).symm.trans h))

/-- The coefficient of `x^d` in the renaming of `f` along `σ` is the coefficient of `x^{d ∘ σ}`
in `f`. -/
theorem coeff_renameEquiv_perm (σ : Equiv.Perm ℕ) (f : MvPowerSeries ℕ R) (d : ℕ →₀ ℕ) :
    coeff d (renameEquiv R σ f) = coeff (d.equivMapDomain σ.symm) f := by
  have hd : d = Finsupp.embDomain σ.toEmbedding (d.equivMapDomain σ.symm) := by
    ext y
    obtain ⟨x, rfl⟩ := σ.surjective y
    rw [show σ x = σ.toEmbedding x from rfl, Finsupp.embDomain_apply_self]
    simp
  conv_lhs => rw [hd]
  exact coeff_embDomain_rename σ.toEmbedding f _

/-- The permutations fixing `f` form a subgroup, so if `f` is fixed by every adjacent
transposition, it is fixed by every product of them. -/
theorem renameEquiv_eq_of_mem_closure_adjSwaps {f : MvPowerSeries ℕ R}
    (hf : ∀ i : ℕ, renameEquiv R (Equiv.swap i (i + 1)) f = f) {ρ : Equiv.Perm ℕ}
    (hρ : ρ ∈ Subgroup.closure adjSwaps) : renameEquiv R ρ f = f := by
  induction hρ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hf i
  | one => exact congrArg (· f) (renameEquiv_refl (R := R) (σ := ℕ))
  | mul x y _ _ hx hy =>
    rw [Equiv.Perm.mul_def, ← renameEquiv_trans, AlgEquiv.trans_apply, hy, hx]
  | inv x _ hx =>
    rw [Equiv.Perm.inv_def, ← renameEquiv_symm]
    conv_lhs => rw [← hx]
    exact (renameEquiv R x).symm_apply_apply f

end SwapInvariance

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries

variable (R : Type*) [CommRing R]

/-- For each weak composition `α` only finitely many SSYT of shape `λ/μ` have type `α`
(implicit in Definition 7.10.1, p. 310), so every coefficient of `s_{λ/μ}` is a finite count. -/
@[enumerative_combinatorics "lem_7_10_p310_finite"]
theorem finite_skewSemistandardYoungTableau (lam μ : YoungDiagram) (α : ℕ →₀ ℕ) :
    Finite {T : SkewSemistandardYoungTableau lam μ // ∀ k, T.content k = α k} := by
  set M := α.support.sup id
  let F : {T : SkewSemistandardYoungTableau lam μ // ∀ k, T.content k = α k} →
      (lam.cells → Fin (M + 1)) := fun T c =>
    ⟨T.1 c.1.1 c.1.2, Nat.lt_succ_of_le
      (T.1.entry_le_sup_support_of_content_eq T.2 c.2)⟩
  refine Finite.of_injective F fun T T' h => ?_
  refine Subtype.ext (DFunLike.coe_injective (funext fun i => funext fun j => ?_))
  by_cases hij : (i, j) ∈ lam
  · have := congrArg Fin.val (congrFun h ⟨(i, j), hij⟩)
    exact this
  · exact (T.1.zeros' (Or.inl hij)).trans (T'.1.zeros' (Or.inl hij)).symm

/-- The skew Schur function of shape `λ/∅` is the Schur function of shape `λ`
(Definition 7.10.1, p. 310: "If `μ = ∅` so `λ/μ = λ`"). -/
@[enumerative_combinatorics "lem_7_10_p310_skew_bot"]
theorem skewSchurFun_bot (lam : YoungDiagram) : skewSchurFun R lam ⊥ = schurFun R lam := by
  funext d
  change ((skewKostka lam ⊥ d : ℕ) : R) = (kostka lam d : R)
  congr 1
  refine Nat.card_congr
    (Equiv.subtypeEquiv (SkewSemistandardYoungTableau.equivOfBot lam) fun T => ?_)
  have hc : ∀ k, T.content k = tabContent (SkewSemistandardYoungTableau.equivOfBot lam T) k := by
    intro k
    simp only [SkewSemistandardYoungTableau.content, YoungDiagram.cells_bot, Finset.sdiff_empty,
      tabContent]
    rfl
  simp only [hc]

/-- If `μ ⊄ λ` then `s_{λ/μ} = 0` (the convention of p. 337: "If `ν' ⊄ λ'` then this number
is `0`"). -/
@[enumerative_combinatorics "lem_7_10_p337_skew_zero"]
theorem skewSchurFun_of_not_le {lam μ : YoungDiagram} (h : ¬ μ ≤ lam) :
    skewSchurFun R lam μ = 0 := by
  ext d
  have : IsEmpty {T : SkewSemistandardYoungTableau lam μ // ∀ k, T.content k = d k} :=
    ⟨fun T => h T.1.inner_le⟩
  rw [map_zero]
  change ((skewKostka lam μ d : ℕ) : R) = 0
  rw [skewKostka, Nat.card_of_isEmpty, Nat.cast_zero]

/-- A series invariant under every interchange of the variables `x_i` and `x_{i+1}` is invariant
under every permutation of the variables (the "[why?]" of the proof of Theorem 7.10.2, p. 311).
Lean's variable `i` is the book's `x_{i+1}`. -/
@[enumerative_combinatorics "lem_7_10_p311_swap"]
theorem mem_permInvariant_iff_renameEquiv_swap (f : MvPowerSeries ℕ R) :
    f ∈ permInvariant R ↔ ∀ i : ℕ, renameEquiv R (Equiv.swap i (i + 1)) f = f := by
  have key : f ∈ permInvariant R ↔ ∀ σ : Equiv.Perm ℕ, renameEquiv R σ f = f := by
    simp only [permInvariant, Algebra.mem_iInf, AlgHom.mem_equalizer]
    rfl
  rw [key]
  refine ⟨fun h i => h _, fun hf σ => ?_⟩
  ext d
  set x := d.equivMapDomain σ.symm
  obtain ⟨ρ, hρ, hρx⟩ := exists_mem_closure_adjSwaps_eqOn σ x.support
  have hx : d.equivMapDomain ρ.symm = x := by
    ext b
    simp only [x, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    by_cases hb : b ∈ x.support
    · rw [hρx b hb]
    · have hxb : d (σ b) = 0 := by
        simpa [x] using hb
      rw [hxb]
      by_contra hne
      set c := σ.symm (ρ b)
      have hc : c ∈ x.support := by
        simpa [x, c] using hne
      have hcb : c = b := ρ.injective ((hρx c hc).trans (by simp [c]))
      exact hb (hcb ▸ hc)
  rw [coeff_renameEquiv_perm,
    show d.equivMapDomain σ.symm = d.equivMapDomain ρ.symm from hx.symm,
    ← coeff_renameEquiv_perm, renameEquiv_eq_of_mem_closure_adjSwaps R hf hρ]

/-- **Theorem 7.10.2.** For any skew shape `λ/μ` (`μ ⊆ λ`), the skew Schur function `s_{λ/μ}` is
a symmetric function; it is homogeneous of degree `|λ/μ|`, i.e. `s_{λ/μ} ∈ Λ^{|λ/μ|}_R`. -/
@[enumerative_combinatorics "thm_7_10_2"]
theorem skewSchurFun_mem_symmetricFunctionsDeg {lam μ : YoungDiagram} (h : μ ≤ lam) :
    skewSchurFun R lam μ ∈ symmetricFunctionsDeg R (lam.cells \ μ.cells).card :=
  skewSchurFun_mem_symmetricFunctionsDeg_aux R (mem_permInvariant_iff_renameEquiv_swap R) h

/-- **Equation (7.35).** For `λ ⊢ n`, `s_λ = ∑_{μ ⊢ n} K_{λμ} m_μ`. -/
@[enumerative_combinatorics "lem_7_10_p311_eq7_35"]
theorem schurFun_eq_sum_kostka_smul_monomialSymm {n : ℕ} (lam : n.Partition) :
    schurFun R (youngDiagramOf lam) =
      ∑ μ : n.Partition, (kostka (youngDiagramOf lam) (partitionExp μ) : R) • monomialSymm R μ := by
  have hmem := skewSchurFun_mem_symmetricFunctionsDeg R (bot_le (a := youngDiagramOf lam))
  rw [skewSchurFun_bot, YoungDiagram.cells_bot, Finset.sdiff_empty,
    card_cells_youngDiagramOf] at hmem
  exact eq_sum_coeff_partitionExp_smul_monomialSymm R hmem

/-- **Equation (7.36).** If `ν ⊆ λ` and `|λ/ν| = n`, then
`s_{λ/ν} = ∑_{μ ⊢ n} K_{λ/ν,μ} m_μ`. -/
@[enumerative_combinatorics "lem_7_10_p311_eq7_36"]
theorem skewSchurFun_eq_sum_skewKostka_smul_monomialSymm {lam ν : YoungDiagram} {n : ℕ}
    (h : ν ≤ lam) (hn : (lam.cells \ ν.cells).card = n) :
    skewSchurFun R lam ν =
      ∑ μ : n.Partition, (skewKostka lam ν (partitionExp μ) : R) • monomialSymm R μ := by
  have hmem := skewSchurFun_mem_symmetricFunctionsDeg R h
  rw [hn] at hmem
  exact eq_sum_coeff_partitionExp_smul_monomialSymm R hmem

end EnumerativeCombinatorics
