/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Schur.SkewAdjoint
public import EnumerativeCombinatorics.SymmetricGroupCharacter.IrreducibleCharacter
public import EnumerativeCombinatorics.SymmetricGroupCharacter.CharacteristicMap
public import EnumerativeCombinatorics.SymmetricGroupCharacter.ClassFunction

/-!
# Nonnegativity of Littlewood-Richardson coefficients and Young's rule

Section 7.18 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 355:

* `lrCoeff_nonneg`: Corollary 7.18.6, the Littlewood-Richardson coefficient `c^λ_{μν}` of (7.64)
  is nonnegative for `μ ⊢ m`, `ν ⊢ n`, `λ ⊢ m + n`;
* `cfInner_eta_chi`: Proposition 7.18.7 (Young's rule), `⟨η^α, χ^λ⟩ = K_{λα}` for a composition
  `α` of `n` and `λ ⊢ n`.

The Kostka number is indexed by the exponent vector `i ↦ α_{i+1}` (`List.toFinsupp` of the
blocks of `α`): a tableau entry `i` is the book's `i + 1`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open CategoryTheory MonoidalCategory MvPowerSeries

/-- The scalar product of functions on a finite group is symmetric. -/
theorem cfInner_comm {G : Type*} [Fintype G] (f g : G → ℚ) : cfInner f g = cfInner g f := by
  simp only [cfInner, mul_comm (f _)]

/-- If `f` and `g` are the characters of finite-dimensional complex representations `A` and `B`,
with `g(x⁻¹) = g(x)`, then `⟨f, g⟩ = dim Hom_G(B, A) ≥ 0`. -/
theorem cfInner_nonneg_of_character {G : Type} [Group G] [Fintype G] (A B : FDRep ℂ G)
    {f g : G → ℚ} (hf : ∀ x, A.character x = f x) (hg : ∀ x, B.character x = g x)
    (hinv : ∀ x, g x⁻¹ = g x) : 0 ≤ cfInner f g := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp)
  have h := FDRep.scalar_product_char_eq_finrank_equivariant B A
  simp only [hf, hg, hinv] at h
  have h' : ((cfInner f g : ℚ) : ℂ) = (Module.finrank ℂ (B ⟶ A) : ℂ) := by
    rw [← h, cfInner, Nat.card_eq_fintype_card]
    push_cast
    rfl
  rw [show cfInner f g = Module.finrank ℂ (B ⟶ A) by exact_mod_cast h']
  positivity

/-- The nonzero exponents of `List.toFinsupp l`, for a list `l` of positive integers, are the
entries of `l`. -/
theorem expMultiset_toFinsupp {l : List ℕ} (h : ∀ x ∈ l, 0 < x) :
    expMultiset l.toFinsupp = (l : Multiset ℕ) := by
  rw [expMultiset, List.toFinsupp_support, Finset.filter_true_of_mem]
  · simp only [Finset.range_val, List.toFinsupp_apply]
    rw [Multiset.range, Multiset.map_coe]
    congr 1
    apply List.ext_getElem (by simp)
    intro i _ h2
    simp [List.getElem?_eq_getElem h2]
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [List.getD_eq_getElem _ _ hi]
    exact (h _ (List.getElem_mem hi)).ne'

/-- Corollary 7.18.6 (p. 355): for `μ ⊢ m`, `ν ⊢ n` and `λ ⊢ m + n`, the Littlewood-Richardson
coefficient `c^λ_{μν} = ⟨s_λ, s_μ s_ν⟩` of (7.64) is nonnegative. -/
@[enumerative_combinatorics "cor_7_18_6"]
theorem lrCoeff_nonneg {m n : ℕ} (μ : m.Partition) (ν : n.Partition) (lam : (m + n).Partition) :
    0 ≤ lrCoeff (youngDiagramOf lam) (youngDiagramOf μ) (youngDiagramOf ν) := by
  have hind : inductionProduct (fun w => (chi μ w : ℚ)) (fun w => (chi ν w : ℚ)) ∈
      classFunctions _ := indClassFun_mem_classFunctions _ _
  rw [lrCoeff, ← charMap_chi lam, ← charMap_chi μ, ← charMap_chi ν,
    ← charMap_inductionProduct (chi_mem_classFunctions μ) (chi_mem_classFunctions ν),
    ← cfInner_eq_hallInner_charMap (chi_mem_classFunctions lam) hind, cfInner_comm,
    inductionProduct, cfInner_indClassFun _ _ (chi_mem_classFunctions lam)]
  obtain ⟨U, -, hU⟩ := exists_simple_character_eq_chi μ
  obtain ⟨W, -, hW⟩ := exists_simple_character_eq_chi ν
  obtain ⟨X, -, hX⟩ := exists_simple_character_eq_chi lam
  refine cfInner_nonneg_of_character
    ((Action.res _ (MonoidHom.fst _ _)).obj U ⊗ (Action.res _ (MonoidHom.snd _ _)).obj W)
    ((Action.res _ (youngEmbed m n)).obj X) (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · rw [FDRep.char_tensor]
    change U.character x.1 * W.character x.2 = _
    simp [hU, hW]
  · change X.character _ = _
    simp [hX]
  · simp [map_inv, chi_inv]

/-- Young's rule, Proposition 7.18.7 (p. 355): for a composition `α` of `n` and `λ ⊢ n`, the
multiplicity `⟨η^α, χ^λ⟩` of the irreducible character `χ^λ` in `η^α` is the Kostka number
`K_{λα}`. -/
@[enumerative_combinatorics "prop_7_18_7"]
theorem cfInner_eta_chi {n : ℕ} (α : Composition n) (lam : n.Partition) :
    cfInner (eta α) (fun w => (chi lam w : ℚ)) =
      kostka (youngDiagramOf lam) α.blocks.toFinsupp := by
  let μ₀ : n.Partition :=
    ⟨α.blocks, fun hi => α.blocks_pos (by simpa using hi), by simp [α.blocks_sum]⟩
  have hη : eta α ∈ classFunctions _ := by
    classical
    exact indClassFun_mem_classFunctions _ _
  rw [cfInner_eq_hallInner_charMap hη (chi_mem_classFunctions lam), charMap_eta, charMap_chi,
    show (α.blocks.map (hsymmFun ℚ)).prod = hsymmPartFun ℚ μ₀ by simp [hsymmPartFun, μ₀],
    ← skewSchurFun_bot, hallInner_hsymmPartFun_skewSchurFun,
    show (skewKostka (youngDiagramOf lam) ⊥ (partitionExp μ₀) : ℚ) =
      kostka (youngDiagramOf lam) (partitionExp μ₀) from
      congrFun (skewSchurFun_bot ℚ (youngDiagramOf lam)) _]
  have hexp : expMultiset α.blocks.toFinsupp = μ₀.parts :=
    expMultiset_toFinsupp fun _ hx => α.blocks_pos hx
  have h := congrArg (coeff α.blocks.toFinsupp)
    (schurFun_eq_sum_kostka_smul_monomialSymm (R := ℚ) lam)
  rw [map_sum, Finset.sum_eq_single μ₀] at h
  · rw [map_smul] at h
    change (kostka (youngDiagramOf lam) α.blocks.toFinsupp : ℚ) =
      _ • (if expMultiset α.blocks.toFinsupp = μ₀.parts then 1 else 0) at h
    rw [h, if_pos hexp, smul_eq_mul, mul_one]
  · intro ν _ hν
    rw [map_smul]
    change _ • (if expMultiset α.blocks.toFinsupp = ν.parts then (1 : ℚ) else 0) = 0
    rw [if_neg fun h' => hν (Nat.Partition.ext (h'.symm.trans hexp)), smul_zero]
  · simp

end EnumerativeCombinatorics
