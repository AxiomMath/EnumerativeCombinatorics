/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.Poset.Eulerian.CDWeight

/-!
# Eulerian posets and the `cd`-index: definitions (Sections 3.16-3.17)

Stanley, *Enumerative Combinatorics* Vol. 1, Sections 3.16 (Eulerian posets) and 3.17 (the
`cd`-index of an Eulerian poset), pp. 353-361: the toric `g`-polynomial, the shift
`Ψ(a,b) ↦ Ψ(a + b, b)` of the `ab`-index, and `cd`-words with their weights. Simplicial posets,
the toric `h`-polynomial, the `ab`-index and the spans of flag `h`-vectors are in
`EnumerativeCombinatorics.Definitions`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

/-! ### The toric `h`- and `g`-polynomials (Section 3.16, (3.74)-(3.76)) -/

section Toric

variable (α : Type*) [PartialOrder α] [OrderBot α] [Fintype α] [DecidableEq α]
  [LocallyFiniteOrder α]

/-- The toric `g`-polynomial `g([0̂,t],x)` of (3.74), (3.75); `g(P,x)` is `toricG α ⊤`. -/
@[enumerative_combinatorics "def_3_16_p355_toric_g"]
noncomputable def toricG (t : α) : ℤ[X] := (toricFG α t).2

end Toric

/-! ### The `ab`-index (Section 3.17, p. 359) -/

section ABIndex

variable (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]
  [BoundedOrder α]

/-- The algebra map `a ↦ a + b`, `b ↦ b` of `ℤ⟨a,b⟩`: `Ψ(a,b) ↦ Ψ(a + b, b)`. -/
@[enumerative_combinatorics "def_3_17_p359_ab_shift"]
noncomputable def abShift : FreeAlgebra ℤ ABLetter →ₐ[ℤ] FreeAlgebra ℤ ABLetter :=
  FreeAlgebra.lift ℤ fun x => match x with
    | .a => FreeAlgebra.ι ℤ ABLetter.a + FreeAlgebra.ι ℤ ABLetter.b
    | .b => FreeAlgebra.ι ℤ ABLetter.b

end ABIndex

/-! ### `cd`-words and their weights (Section 3.17, p. 361) -/

section CDWords

/-- The `cd`-words of weight `k`. -/
def cdWordsOfWeight : ℕ → Finset (List CDLetter)
  | 0 => {[]}
  | 1 => {[.c]}
  | k + 2 =>
    (cdWordsOfWeight (k + 1)).image (List.cons .c) ∪ (cdWordsOfWeight k).image (List.cons .d)

/-- The noncommutative monomial of a `cd`-word. -/
noncomputable def cdMonomial (w : List CDLetter) : FreeAlgebra ℤ CDLetter :=
  (w.map (FreeAlgebra.ι ℤ)).prod

end CDWords

end EnumerativeCombinatorics
