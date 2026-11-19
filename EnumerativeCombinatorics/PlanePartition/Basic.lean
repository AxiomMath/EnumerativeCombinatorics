/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Plane partitions, boxes and rectangles: definitions

The objects of Sections 7.20 and 7.21 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge,
1999), pp. 365-378, beyond plane partitions, their size, trace and shape, and hook lengths,
contents and `b(λ)`; those, and the objects below that the statements of these sections use (all
but `max(π)`, `RSK′` and the rectangle, which are here), are in
`EnumerativeCombinatorics.Definitions`:

* the numbers of rows `ℓ₁(π)` and columns `ℓ₂(π)` and the largest part `max(π)` of a plane
  partition, symmetric plane partitions, and the sets `𝒫(r, c)`, `𝒫(r)`, `𝒮(r)` (pp. 365-369);
* the reverse RSK algorithm `RSK′` of the proof of Theorem 7.20.1 (p. 368);
* the diagram `D(π) ⊆ ℙ³` of a plane partition and the box `B(r, c, t)` (pp. 371-372);
* the rectangle `⟨c^r⟩` (p. 377).

Indices are `0`-based: `π.toFinsupp (i, j)` is the book's `π_{i+1, j+1}`, and a point `(i, j, k)`
of `D(π)` or `B(r, c, t)` is the book's `(i + 1, j + 1, k + 1)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

namespace PlanePartition

variable (π : PlanePartition)

/-- The largest part `max(π) = π₁₁` of a plane partition (pp. 368, 372); `0` for the empty plane
partition. -/
@[enumerative_combinatorics "def_7_21_p372_max_part"]
def maxPart : ℕ := π.toFinsupp (0, 0)

end PlanePartition

/-- The rectangle `⟨c^r⟩` (p. 377): the Young diagram with `r` rows of length `c`. -/
@[enumerative_combinatorics "def_7_21_p377_rectangle"]
def rectangle (r c : ℕ) : YoungDiagram where
  cells := range r ×ˢ range c
  isLowerSet := fun a b hba ha => by
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at ha ⊢
    exact ⟨lt_of_le_of_lt hba.1 ha.1, lt_of_le_of_lt hba.2 ha.2⟩

/-! ### The reverse RSK algorithm `RSK′` (p. 368) -/

/-- `RSK′`'s comparison: `k` bumps an entry `a` with `a < k` (row insertion into weakly
decreasing rows, the roles of `≤` and `≥` reversed). -/
def rskRevLt : ℕ → ℕ → Bool := fun k a => decide (a < k)

/-- The reverse RSK algorithm `A ↦ (P, Q)` (`RSK′`, p. 368), as row lists: RSK with the roles of
`≤` and `≥` in row insertion reversed, applied to the columns of the two-line array `w_A` from
right to left. This is the book's second description: ordinary RSK applied to the two-line array
with columns `(-u_n, -v_n), …, (-u_1, -v_1)`, with the signs of the entries changed back. -/
@[enumerative_combinatorics "def_7_20_p368_rsk_reverse"]
noncomputable def rskReverse (A : ℕ × ℕ →₀ ℕ) : List (List ℕ) × List (List ℕ) :=
  rskListBy rskRevLt (twoLineArray A).reverse

end EnumerativeCombinatorics
