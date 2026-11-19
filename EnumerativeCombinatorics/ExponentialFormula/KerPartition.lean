/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# The partition into the fibres of a map

`Finpartition.kerPartition g s`, the partition of `s` into the nonempty fibres of `g`, and the
membership in its blocks.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

namespace Finpartition

variable {β γ : Type*} [DecidableEq β] {s : Finset β}

/-- The partition of `s` into the nonempty fibres of `g`. -/
def kerPartition [DecidableEq γ] (g : β → γ) (s : Finset β) : Finpartition s :=
  haveI : DecidableRel (Setoid.ker g) := fun a b => decEq (g a) (g b)
  Finpartition.ofSetSetoid (Setoid.ker g) s

/-- `b` lies in the block of `kerPartition g s` containing `a` iff `a, b ∈ s` and `g a = g b`. -/
theorem mem_part_kerPartition [DecidableEq γ] {g : β → γ} {a b : β} :
    b ∈ (kerPartition g s).part a ↔ a ∈ s ∧ b ∈ s ∧ g a = g b := by
  unfold kerPartition
  rw [Finpartition.mem_part_ofSetSetoid_iff_rel]
  exact Iff.rfl

end Finpartition

end EnumerativeCombinatorics
