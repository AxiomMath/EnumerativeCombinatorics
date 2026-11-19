/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricGroupCharacter.ClassFunction
public import EnumerativeCombinatorics.SymmetricGroupCharacter.PowerSumExpansion
public import EnumerativeCombinatorics.SymmetricGroupCharacter.CharacteristicMap
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Kostka
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity
public import EnumerativeCombinatorics.SymmetricFunction.JacobiTrudi
public import EnumerativeCombinatorics.SymmetricGroupCharacter.Representation

/-!
# The functions `χ^λ` are an orthonormal basis of the class functions

Section 7.18 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 354:
`ch χ^λ = s_λ` (by the Murnaghan-Nakayama rule), so the `χ^λ` are orthonormal and span the class
functions on `𝔖ₙ`.

## `χ^λ` is a virtual character

Equation (7.86) of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 354:
`χ^λ = ∑_{σ} sgn(σ) η^{(λ_{σ(i)} - σ(i) + i)ᵢ}`, an integer combination of the characters `η^α`.

The proof applies `ch` to both sides: `ch χ^λ = s_λ`, the Jacobi-Trudi identity expands `s_λ` as
`∑_{σ} sgn(σ) ∏ᵢ h_{λ_{σ(i)} - σ(i) + i}`, each nonzero product is `h_α = ch η^α` for the
composition `α` of the nonzero entries, and `ch` is injective on class functions.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-- `χ^λ` on `𝔖ₙ` is `∑_{ν ⊢ n} χ^λ(ν) f_ν`, `f_ν` the indicator of the cycle type `ν`. -/
theorem chi_eq_sum_indicator {n : ℕ} (lam : n.Partition) :
    (fun w => (chi lam w : ℚ)) = ∑ ν : n.Partition, (charValue lam ν : ℚ) •
      fun w : Equiv.Perm (Fin n) => if w.partition.parts = ν.parts then (1 : ℚ) else 0 := by
  funext w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  let ρ : n.Partition :=
    ⟨w.partition.parts, w.partition.parts_pos, by simpa using w.partition.parts_sum⟩
  symm
  exact (Fintype.sum_eq_single ρ fun ν hν => if_neg fun h => hν (Nat.Partition.ext h.symm)).trans
    (if_pos rfl)

/-- The Frobenius image of `χ^λ` is the Schur function: `ch χ^λ = s_λ` for `λ ⊢ n` (p. 354, by
the Murnaghan-Nakayama rule). -/
@[enumerative_combinatorics "lem_7_18_p354_charMap_chi"]
theorem charMap_chi {n : ℕ} (lam : n.Partition) :
    charMap n (fun w => (chi lam w : ℚ)) = schurFun ℚ (youngDiagramOf lam) := by
  rw [chi_eq_sum_indicator, charMap_sum]
  simp only [charMap_indicator, smul_smul]
  rw [← skewSchurFun_bot, skewSchurFun_eq_sum_psumPartFun (youngDiagramOf lam) ⊥ (N := n)
    (by simp [card_cells_youngDiagramOf])]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [mul_comm]
  rfl

/-- The `χ^λ`, `λ ⊢ n`, are orthonormal for the scalar product of `CFⁿ`:
`⟨χ^λ, χ^μ⟩ = δ_{λμ}`. -/
@[enumerative_combinatorics "lem_7_18_p354_cfInner_chi"]
theorem cfInner_chi {n : ℕ} (lam μ : n.Partition) :
    cfInner (fun w => (chi lam w : ℚ)) (fun w => (chi μ w : ℚ)) = if lam = μ then 1 else 0 := by
  rw [cfInner_eq_hallInner_charMap (chi_mem_classFunctions lam) (chi_mem_classFunctions μ),
    charMap_chi, charMap_chi]
  simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using hallInner_schurFun ℚ ⟨n, lam⟩ ⟨n, μ⟩

/-- Every class function on `𝔖ₙ` is a rational combination `∑_{λ ⊢ n} a_λ χ^λ`. -/
@[enumerative_combinatorics "lem_7_18_p354_exists_eq_sum_chi"]
theorem exists_eq_sum_chi {n : ℕ} {f : Equiv.Perm (Fin n) → ℚ}
    (hf : f ∈ classFunctions (Equiv.Perm (Fin n))) :
    ∃ a : n.Partition → ℚ, f = ∑ lam, a lam • fun w => (chi lam w : ℚ) := by
  obtain ⟨b, hb⟩ := exists_basis_schurFun (R := ℚ) n
  let x : symmetricFunctionsDeg ℚ n := ⟨charMap n f, (bijOn_charMap n).mapsTo hf⟩
  refine ⟨b.repr x, (bijOn_charMap n).injOn hf
    (Submodule.sum_mem _ fun lam _ => Submodule.smul_mem _ _ (chi_mem_classFunctions lam)) ?_⟩
  rw [charMap_sum]
  simpa only [charMap_chi, Submodule.coe_sum, Submodule.coe_smul, hb] using
    (congrArg Subtype.val (b.sum_repr x)).symm

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- The composition of `n` formed by the nonzero entries of a nonnegative integer vector with
sum `n`. -/
private def compOfVec {N n : ℕ} (a : Fin N → ℤ) (h0 : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = n) :
    Composition n where
  blocks := (List.ofFn fun i => (a i).toNat).filter (· ≠ 0)
  blocks_pos := by
    intro i hi
    have := (List.mem_filter.1 hi).2
    simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at this
    omega
  blocks_sum := by
    have sum_filter_ne_zero' : ∀ L : List ℕ, (L.filter (· ≠ 0)).sum = L.sum := by
      intro L
      induction L with
      | nil => rfl
      | cons a L ih =>
        by_cases ha : a = 0
        · subst ha
          rw [List.filter_cons_of_neg (by simp), ih, List.sum_cons, zero_add]
        · rw [List.filter_cons_of_pos (by simpa using ha), List.sum_cons, ih, List.sum_cons]
    rw [sum_filter_ne_zero', List.sum_ofFn]
    have : ((∑ i, (a i).toNat : ℕ) : ℤ) = n := by
      push_cast
      rw [← hs]
      exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (h0 i)
    exact_mod_cast this

/-- `h_α = ∏ᵢ h_{aᵢ}` for the composition `α` of the nonzero entries of `a`. -/
private lemma prod_blocks_compOfVec {N n : ℕ} (a : Fin N → ℤ) (h0 : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = n) :
    ((compOfVec a h0 hs).blocks.map (hsymmFun ℚ)).prod = ∏ i, hsymmInt ℚ (a i) := by
  have prod_map_hsymmFun_filter : ∀ L : List ℕ,
      ((L.filter (· ≠ 0)).map (hsymmFun ℚ)).prod = (L.map (hsymmFun ℚ)).prod := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      by_cases ha : a = 0
      · subst ha
        rw [List.filter_cons_of_neg (by simp), ih, List.map_cons, List.prod_cons, hsymmFun_zero,
          one_mul]
      · rw [List.filter_cons_of_pos (by simpa using ha), List.map_cons, List.prod_cons, ih,
          List.map_cons, List.prod_cons]
  change (((List.ofFn fun i => (a i).toNat).filter (· ≠ 0)).map (hsymmFun ℚ)).prod = _
  rw [prod_map_hsymmFun_filter, List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [hsymmInt, not_lt.2 (h0 i)]

/-- The class function attached to an integer vector `a` with sum `n`: `η^α` for the composition
`α` of its nonzero entries if all entries are nonnegative, and `0` otherwise. -/
private noncomputable def etaVec {N n : ℕ} (a : Fin N → ℤ) (hs : ∑ i, a i = n) :
    Equiv.Perm (Fin n) → ℚ :=
  if h0 : ∀ i, 0 ≤ a i then eta (compOfVec a h0 hs) else 0

/-- The entries `λ_{σ(i)} - σ(i) + i` of the `σ`-term of the Jacobi-Trudi determinant. -/
private def jtVec {n : ℕ} (lam : n.Partition) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℤ :=
  ((youngDiagramOf lam).rowLen (σ i) : ℤ) - (⊥ : YoungDiagram).rowLen i - ((σ i : ℕ) : ℤ) +
    ((i : ℕ) : ℤ)

/-- The entries `λ_{σ(i)} - σ(i) + i` sum to `n`. -/
private lemma sum_jtVec {n : ℕ} (lam : n.Partition) (σ : Equiv.Perm (Fin n)) :
    ∑ i, jtVec lam σ i = n := by
  have rowLen_bot : ∀ i : ℕ, (⊥ : YoungDiagram).rowLen i = 0 := fun i =>
    Nat.eq_zero_of_not_pos fun h => by simpa using YoungDiagram.mem_iff_lt_rowLen.2 h
  have sum_rowLen_youngDiagramOf : ∑ i : Fin n, (youngDiagramOf lam).rowLen i = n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (youngDiagramOf lam).rowLen i)]
    simp only [rowLen_youngDiagramOf]
    exact sum_range_partitionPart lam
  simp only [jtVec, rowLen_bot, Nat.cast_zero, sub_zero, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [Equiv.sum_comp σ (fun i => ((youngDiagramOf lam).rowLen i : ℤ)),
    Equiv.sum_comp σ (fun i : Fin n => ((i : ℕ) : ℤ)), sub_add_cancel]
  exact_mod_cast sum_rowLen_youngDiagramOf

/-- `χ^λ` is a virtual character of `𝔖ₙ`: by (7.86) it is the integer combination
`∑_{σ} sgn(σ) η^{(λ_{σ(i)} - σ(i) + i)ᵢ}` of the characters `η^α` (p. 354). -/
@[enumerative_combinatorics "lem_7_18_p354_chi_mem_virtualCharacters"]
theorem chi_mem_virtualCharacters {n : ℕ} (lam : n.Partition) :
    (fun w => (chi lam w : ℚ)) ∈ virtualCharacters n := by
  have etaVec_mem_virtualCharacters : ∀ {N : ℕ} (a : Fin N → ℤ) (hs : ∑ i, a i = n),
      etaVec a hs ∈ virtualCharacters n := by
    intro N a hs
    unfold etaVec
    split_ifs with h0
    · obtain ⟨V, hV⟩ := exists_fdRep_character_eq_eta (compOfVec a h0 hs)
      let W := FDRep.of (Representation.trivial ℂ (Equiv.Perm (Fin n)) ℂ)
      exact ⟨FDRep.of (Representation.prod V.ρ W.ρ), W, fun w => by
        rw [character_prod]
        simp [hV]⟩
    · exact (virtualCharactersAddSubgroup n).zero_mem
  have charMap_etaVec : ∀ {N : ℕ} (a : Fin N → ℤ) (hs : ∑ i, a i = n),
      charMap n (etaVec a hs) = ∏ i, hsymmInt ℚ (a i) := by
    intro N a hs
    unfold etaVec
    split_ifs with h0
    · rw [charMap_eta, prod_blocks_compOfVec]
    · obtain ⟨i, hi⟩ := not_forall.1 h0
      rw [not_le] at hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hsymmInt, hi])]
      simp [charMap]
  set g : Equiv.Perm (Fin n) → ℚ := ∑ σ : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • etaVec (jtVec lam σ) (sum_jtVec lam σ) with hg
  have hgv : g ∈ virtualCharacters n :=
    sum_zsmul_mem_virtualCharacters _ _ _ fun σ _ => etaVec_mem_virtualCharacters _ _
  suffices h : (fun w => (chi lam w : ℚ)) = g by rw [h]; exact hgv
  refine (bijOn_charMap n).injOn (chi_mem_classFunctions lam)
    (mem_classFunctions_of_mem_virtualCharacters hgv) ?_
  rw [charMap_chi, ← skewSchurFun_bot,
    skewSchurFun_eq_det_hsymmInt ℚ _ ⊥
      ((colLen_zero_youngDiagramOf lam).trans_le (card_parts_le lam)) bot_le, Matrix.det_apply,
    hg]
  simp only [← Int.cast_smul_eq_zsmul ℚ, charMap_sum, charMap_etaVec, Units.smul_def]
  rfl

end EnumerativeCombinatorics
