/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Statistics on permutations of a multiset

Section 1.7 of Stanley, *Enumerative Combinatorics* Vol. 1 (p. 62). A permutation of the multiset
`M = {a ^ (m a)}` on a totally ordered set is a word in `wordsOf m`; its descent set, number of
descents, major index and number of inversions are the word statistics `descentSet`, `des`, `maj`
and `numInversions` of Sections 1.3-1.4, applied unchanged. The new objects are the multiset
Eulerian polynomial `A_M(x)` and the descent-set counts `α_M(S)` and `β_M(S)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Polynomial

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- The multiset Eulerian polynomial `A_M(x) = ∑_{w ∈ S_M} x ^ (1 + des w)` of the multiset
`M = {a ^ (m a)}`. -/
@[enumerative_combinatorics "def_1_7_p62_multiset_statistics"]
noncomputable def multisetEulerianPoly (m : α → ℕ) : ℕ[X] :=
  ∑ w ∈ wordsOf m, X ^ (1 + des w)

/-- `α_M(S)`: the number of permutations of the multiset `M = {a ^ (m a)}` whose descent set is
contained in `S`. -/
@[enumerative_combinatorics "def_1_7_p62_multiset_alpha"]
def alphaMultiset (m : α → ℕ) (S : Finset ℕ) : ℕ :=
  ((wordsOf m).filter fun w => descentSet w ⊆ S).card

/-- `β_M(S)`: the number of permutations of the multiset `M = {a ^ (m a)}` whose descent set is
exactly `S`. -/
@[enumerative_combinatorics "def_1_7_p62_multiset_beta"]
def betaMultiset (m : α → ℕ) (S : Finset ℕ) : ℕ :=
  ((wordsOf m).filter fun w => descentSet w = S).card

end EnumerativeCombinatorics
