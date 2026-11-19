/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Attr
public import EnumerativeCombinatorics.Definitions

/-!
# Linear extensions and the Jordan-Hölder set (p. 361)

A linear extension `w` of `P` corresponds to the permutation `π_w = ω ∘ w⁻¹` of `𝓛(P, ω)`, and
`w ↦ π_w` is a bijection from the linear extensions of `P` onto `𝓛(P, ω)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

noncomputable section

section ReversePOmega

variable (R : Type*) [CommRing R] {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
  [DecidableLE α] {p : ℕ}

/-- A linear extension `w : P → [n]` corresponds to the permutation `π_w = ω ∘ w⁻¹` of
`𝓛(P, ω)` (p. 361: "Similarly `w` corresponds to a permutation `π_w ∈ 𝓛(P_{λ/μ}, ω_{λ/μ})`"),
and `w ↦ π_w` is a bijection from the linear extensions of `P` onto `𝓛(P, ω)`. -/
@[enumerative_combinatorics "lem_7_19_p361_bijOn_linearExtensions_jordanHolderSet"]
theorem bijOn_linearExtensions_jordanHolderSet (ω : α ≃ Fin (Fintype.card α)) :
    Set.BijOn (fun w : α ≃ Fin (Fintype.card α) => w.symm.trans ω)
      (linearExtensions α : Set (α ≃ Fin (Fintype.card α)))
      (jordanHolderSet ω : Set (Equiv.Perm (Fin (Fintype.card α)))) := by
  have key : ∀ w : α ≃ Fin (Fintype.card α), ⇑(w.symm.trans ω).symm ∘ ⇑ω = ⇑w := by
    intro w
    funext t
    simp
  refine ⟨fun w hw => ?_, fun w _ w' _ hww' => ?_, fun π hπ => ?_⟩
  · simp only [linearExtensions, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
    simpa only [jordanHolderSet, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, key]
  · exact DFunLike.coe_injective (by
      simpa only [key] using
        congrArg (fun π : Equiv.Perm (Fin (Fintype.card α)) => ⇑π.symm ∘ ⇑ω) hww')
  · simp only [jordanHolderSet, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hπ
    refine ⟨ω.trans π.symm, ?_, ?_⟩
    · simpa only [linearExtensions, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    · ext x
      simp

end ReversePOmega

end

end EnumerativeCombinatorics
