/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.HorizontalStrip
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.Standardization
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.RectifyOneRow
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.LatticeWindow
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.StandardizationJdt
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.LRTableauCount
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.StraightLRTableau
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Coproduct
public import EnumerativeCombinatorics.YoungTableau.PartitionYoungDiagram

/-!
# The Berenstein-Zelevinsky form of the Littlewood-Richardson rule

Theorem A1.3.11 of Stanley, *Enumerative Combinatorics* Vol. 2 (p. 437): for partitions
`λ, μ, ν` with at most `r` parts and `|λ| = |μ| + |ν|`, the Littlewood-Richardson coefficient
`c^λ_{μν}` is the number of Berenstein-Zelevinsky patterns of type `(r, l, m, n)`, `l, m, n` as in
(A1.151); in particular there are finitely many such patterns.

The proof is a bijection with the Littlewood-Richardson tableaux of shape `λ/ν` and type `μ`,
which `c^λ_{μν} = c^λ_{νμ}` and the Littlewood-Richardson rule (Theorem A1.3.3) count. Such a
tableau `L` is determined by its *LR array*: the number `a_{pq}` of entries `q` in row `p`
(`q ≤ p < r`; rows and entries `0`-indexed). With `λ_p, μ_q, ν_p` the parts, the LR arrays are
the arrays of natural numbers with
* row lengths `ν_p + ∑_{q ≤ p} a_{pq} = λ_p` and content `∑_p a_{pq} = μ_q`;
* column strictness `ν_{p+1} + ∑_{t ≤ j} a_{p+1,t} ≤ ν_p + ∑_{t < j} a_{pt}` (`j ≤ p`);
* the lattice condition `∑_{i ≤ p} a_{i,j+1} ≤ ∑_{i < p} a_{ij}` (`j < p`), which reads the reverse
  reading word right after the letters `j + 1` of row `p`.

The pattern of an array is affine in it: with `Ã(r, q) = μ_{q-1} - μ_q`,
`Ã(p, p) = -(ν_p + ∑_{t < p} a_{pt})` and `Ã(p, q) = a_{pq}` for `q < p < r`, the node
`(i, j, k)` carries `Ã(i + j, i) - Ã(i + j - 1, i - 1)` (the second term `0` when `i = 0`). The
partial sums of a pattern along the three families of lines are then the entries `a_{pq}`, the
slacks of column strictness and the slacks of the lattice condition, and the line sums are the
differences of the parts of `μ`, `ν` and `λ`.

## Main definitions

* `EnumerativeCombinatorics.IsLRArray`: the LR arrays of type `(r, λ, μ, ν)`.
* `EnumerativeCombinatorics.toPattern`, `EnumerativeCombinatorics.ofPattern`: the
  pattern of an array and the array of a pattern.
* `EnumerativeCombinatorics.rowEntryCount`, `EnumerativeCombinatorics.tabOfArray`: the
  numbers of entries in the rows of a tableau and the tableau of an LR array.

## Main results

* `EnumerativeCombinatorics.lrArrayEquiv`: LR arrays correspond to BZ patterns.
* `EnumerativeCombinatorics.lrTableauEquiv`: LR tableaux of shape `λ/ν` and type `μ`
  correspond to LR arrays.
* `EnumerativeCombinatorics.lrCoeff_eq_card_isBZPattern`: Theorem A1.3.11.

## Implementation notes

The book gives no proof (it cites Berenstein and Zelevinsky); the bijection above is the
proof. It goes through the tableaux of shape `λ/ν` and type `μ` rather than `λ/μ` and type `ν`:
with the line directions of `IsBZPattern`, the patterns are affinely equivalent to the arrays of
the former, while no affine map relates them to the arrays of the latter (the commutativity of
the Littlewood-Richardson coefficients is not linear on tableaux).

## References

* [R. Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Appendix 1, Theorem A1.3.11.
* I. Pak and E. Vallejo, *Combinatorics and geometry of Littlewood-Richardson cones*,
  European J. Combin. 26 (2005).
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-! ### LR arrays -/

/-- An LR array of type `(r, λ, μ, ν)` (`lam`, `mu`, `nu` the parts, `0`-indexed): the numbers
`a p q` of entries `q` in row `p` of a Littlewood-Richardson tableau of shape `λ/ν` and type `μ`,
characterized by the row lengths, the content, column strictness and the lattice condition. -/
structure IsLRArray (r : ℕ) (lam mu nu : ℕ → ℕ) (a : ℕ → ℕ → ℤ) : Prop where
  nonneg : ∀ p q, 0 ≤ a p q
  support : ∀ p q, r ≤ p ∨ p < q → a p q = 0
  row : ∀ p < r, (nu p : ℤ) + ∑ q ∈ range (p + 1), a p q = lam p
  content : ∀ q < r, ∑ p ∈ range r, a p q = mu q
  col : ∀ p, p + 1 < r → ∀ j ≤ p,
    (nu (p + 1) : ℤ) + ∑ t ∈ range (j + 1), a (p + 1) t ≤ nu p + ∑ t ∈ range j, a p t
  lattice : ∀ p < r, ∀ j < p, ∑ i ∈ range (p + 1), a i (j + 1) ≤ ∑ i ∈ range p, a i j

section Patterns

variable (r : ℕ) (mu nu : ℕ → ℕ)

/-- The extended array `Ã` of an array `a`: `Ã(r, q) = μ_{q-1} - μ_q`,
`Ã(p, p) = -(ν_p + ∑_{t < p} a_{pt})` and `Ã(p, q) = a_{pq}` otherwise. -/
def arrayAt (a : ℕ → ℕ → ℤ) (p q : ℕ) : ℤ :=
  if p = r then (mu (q - 1) : ℤ) - mu q
  else if q = p then -((nu p : ℤ) + ∑ t ∈ range p, a p t)
  else a p q

/-- The entry at the node `(i, j, r - i - j)` of the pattern of an array:
`Ã(i + j, i) - Ã(i + j - 1, i - 1)`, the second term `0` when `i = 0`. -/
def bzEntry (a : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  arrayAt r mu nu a (i + j) i - if i = 0 then 0 else arrayAt r mu nu a (i + j - 1) (i - 1)

variable {r mu nu}

/-- The partial sums along a `j`-line telescope to entries of the extended array. -/
theorem sum_bzEntry_jline (a : ℕ → ℕ → ℤ) (c s : ℕ) :
    ∑ t ∈ range (s + 1), bzEntry r mu nu a t c = arrayAt r mu nu a (s + c) s := by
  induction s with
  | zero => simp [bzEntry]
  | succ s ih =>
    rw [sum_range_succ, ih, bzEntry, if_neg (Nat.succ_ne_zero s),
      show s + 1 + c - 1 = s + c by omega, Nat.add_sub_cancel]
    ring

/-- The partial sums along the `k`-line `r - p`, in the arrow order: slacks of column
strictness between the rows `p - 1` and `p`. -/
theorem sum_bzEntry_kline (a : ℕ → ℕ → ℤ) {p : ℕ} (hp : 1 ≤ p) (hpr : p < r) {s : ℕ}
    (hs : s ≤ p) :
    ∑ t ∈ range (s + 1), bzEntry r mu nu a (p - t) t =
      ((nu (p - 1) : ℤ) + ∑ t ∈ range (p - 1 - s), a (p - 1) t) -
        ((nu p : ℤ) + ∑ t ∈ range (p - s), a p t) := by
  induction s with
  | zero =>
    simp [bzEntry, arrayAt, hpr.ne, show p ≠ 0 by omega, show p - 1 ≠ r by omega]
    ring
  | succ s ih =>
    rw [sum_range_succ, ih (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, p = s + 1 + m := ⟨p - (s + 1), by omega⟩
    have e1 : s + 1 + m - (s + 1) = m := by omega
    have e2 : m + (s + 1) = s + 1 + m := by omega
    have e3 : s + 1 + m - s = m + 1 := by omega
    have e4 : s + 1 + m - 1 - s = m := by omega
    have e5 : s + 1 + m - 1 - (s + 1) = m - 1 := by omega
    simp only [bzEntry, arrayAt, e1, e2, e3, e4, e5]
    rw [if_neg hpr.ne, if_neg (by omega), sum_range_succ (fun t => a (s + 1 + m) t) m]
    rcases m with _ | m
    · simp
      ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show m + 1 - 1 = m by omega, sum_range_succ (fun t => a (s + 1 + (m + 1) - 1) t) m]
      ring

/-- The partial sums along the `i`-line `c`, in the arrow order, before its last node. -/
theorem sum_bzEntry_iline (a : ℕ → ℕ → ℤ) {c : ℕ} (hc : 1 ≤ c) {s : ℕ} (hs : s + c < r) :
    ∑ t ∈ range (s + 1), bzEntry r mu nu a c (r - c - t) =
      ((mu (c - 1) : ℤ) - mu c) + ∑ t ∈ range s, a (r - 1 - t) c -
        ∑ t ∈ range (s + 1), a (r - 1 - t) (c - 1) := by
  induction s with
  | zero =>
    have h1 : c + (r - c) = r := by omega
    have h3 : r - 1 ≠ r := by omega
    have h4 : c - 1 ≠ r - 1 := by omega
    simp [bzEntry, arrayAt, h1, h3, h4, show c ≠ 0 by omega]
  | succ s ih =>
    rw [sum_range_succ, ih (by omega), sum_range_succ (fun t => a (r - 1 - t) c) s,
      sum_range_succ (fun t => a (r - 1 - t) (c - 1)) (s + 1)]
    have h1 : c + (r - c - (s + 1)) = r - 1 - s := by omega
    have h2 : r - 1 - s - 1 = r - 1 - (s + 1) := by omega
    have h3 : r - 1 - s ≠ r := by omega
    have h4 : c ≠ r - 1 - s := by omega
    have h5 : r - 1 - (s + 1) ≠ r := by omega
    have h6 : c - 1 ≠ r - 1 - (s + 1) := by omega
    simp only [bzEntry, arrayAt, h1, h2, h3, h4, h5, h6, if_false, show c ≠ 0 by omega]
    ring

/-- The sum of a function over `range r`, split at `m`, the upper part read downwards. -/
private theorem sum_range_split {f : ℕ → ℤ} {m r : ℕ} (h : m ≤ r) :
    ∑ p ∈ range r, f p = ∑ p ∈ range m, f p + ∑ t ∈ range (r - m), f (r - 1 - t) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = m + k := ⟨r - m, by omega⟩
  rw [sum_range_add, Nat.add_sub_cancel_left, ← sum_range_reflect (fun t => f (m + t)) k]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range] at ht
  congr 1
  omega

/-- The sum along the whole `i`-line `c` of the pattern of an array with the row lengths of
`λ/ν`: the differences of the parts of `μ`, of the column sums and of the parts of `λ`. -/
theorem sum_bzEntry_iline_total {lam : ℕ → ℕ} (a : ℕ → ℕ → ℤ) {c : ℕ} (hc : 1 ≤ c)
    (hcr : c < r) (hsupp : ∀ p q, p < q → a p q = 0)
    (hrow : ∀ p < r, (nu p : ℤ) + ∑ q ∈ range (p + 1), a p q = lam p) :
    ∑ t ∈ range (r - c + 1), bzEntry r mu nu a c (r - c - t) =
      ((mu (c - 1) : ℤ) - mu c) + (∑ p ∈ range r, a p c - ∑ p ∈ range r, a p (c - 1)) +
        ((lam (c - 1) : ℤ) - lam c) := by
  rw [show r - c + 1 = (r - c - 1) + 1 + 1 by omega, sum_range_succ,
    sum_bzEntry_iline a hc (by omega : r - c - 1 + c < r),
    show r - c - (r - c - 1 + 1) = 0 by omega, show r - c - 1 + 1 = r - c by omega]
  have e1 := sum_range_split (f := fun p => a p c) (m := c + 1) (r := r) (by omega)
  have e2 := sum_range_split (f := fun p => a p (c - 1)) (m := c) (r := r) (by omega)
  rw [show r - (c + 1) = r - c - 1 by omega] at e1
  have e3 : ∑ p ∈ range (c + 1), a p c = a c c := by
    rw [sum_range_succ, sum_eq_zero (fun p hp => hsupp p c (mem_range.1 hp)), zero_add]
  have e4 : ∑ p ∈ range c, a p (c - 1) = a (c - 1) (c - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    rw [sum_range_succ, sum_eq_zero (fun p hp => hsupp p _ (by simp at hp; omega)), zero_add,
      Nat.add_sub_cancel]
  have r1 := hrow c hcr
  have r2 := hrow (c - 1) (by omega)
  rw [sum_range_succ] at r1
  rw [show c - 1 + 1 = c by omega] at r2
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  rw [sum_range_succ] at r2
  simp only [bzEntry, arrayAt, Nat.add_zero, show d + 1 ≠ r by omega,
    show d + 1 - 1 = d by omega, show d ≠ r by omega, if_false, if_true,
    Nat.add_one_ne_zero] at e1 e2 e3 e4 r1 r2 ⊢
  linarith

/-- An `i`-line partial sum as a lattice slack, given the content of the two columns. -/
theorem sum_bzEntry_iline_eq (a : ℕ → ℕ → ℤ) {c s : ℕ} (hc : 1 ≤ c) (hs : s + c < r)
    (h₁ : ∑ p ∈ range r, a p c = mu c) (h₂ : ∑ p ∈ range r, a p (c - 1) = mu (c - 1)) :
    ∑ t ∈ range (s + 1), bzEntry r mu nu a c (r - c - t) =
      ∑ i ∈ range (r - s - 1), a i (c - 1) - ∑ i ∈ range (r - s), a i c := by
  rw [sum_bzEntry_iline a hc hs]
  have e1 := sum_range_split (f := fun p => a p c) (m := r - s) (r := r) (by omega)
  have e2 := sum_range_split (f := fun p => a p (c - 1)) (m := r - s - 1) (r := r) (by omega)
  rw [show r - (r - s) = s by omega] at e1
  rw [show r - (r - s - 1) = s + 1 by omega] at e2
  linarith

/-! ### From arrays to patterns -/

/-- The index set `{(i, j, k) : i, j, k < r, i + j + k = r}` of a BZ pattern. -/
abbrev BZIndex (r : ℕ) : Type :=
  {x : ℕ × ℕ × ℕ // x.1 < r ∧ x.2.1 < r ∧ x.2.2 < r ∧ x.1 + x.2.1 + x.2.2 = r}

variable (r mu nu) in
/-- The pattern of an array: the node `(i, j, k)` carries `bzEntry r mu nu a i j`. -/
def toPattern (a : ℕ → ℕ → ℤ) : BZIndex r → ℤ :=
  fun x => bzEntry r mu nu a x.1.1 x.1.2.1

/-- Reading the pattern of an array at a node. -/
theorem bzAt_toPattern (a : ℕ → ℕ → ℤ) {i j k : ℕ}
    (h : i < r ∧ j < r ∧ k < r ∧ i + j + k = r) :
    bzAt (toPattern r mu nu a) i j k = bzEntry r mu nu a i j := by
  simp [bzAt, h, toPattern]

/-- `bzAt` reads a pattern at a node of its index set. -/
theorem bzAt_eq (y : BZIndex r → ℤ) {i j k : ℕ} (h : i < r ∧ j < r ∧ k < r ∧ i + j + k = r) :
    bzAt y i j k = y ⟨(i, j, k), h⟩ := by
  simp [bzAt, h]

/-- The partial sums of the pattern of an array along an `i`-line. -/
theorem sum_bzAt_toPattern_iline (a : ℕ → ℕ → ℤ) {c s : ℕ} (hc : 1 ≤ c) (hcr : c < r)
    (hs : s ≤ r - c) :
    ∑ t ∈ range (s + 1), bzAt (toPattern r mu nu a) c (r - c - t) t =
      ∑ t ∈ range (s + 1), bzEntry r mu nu a c (r - c - t) := by
  refine sum_congr rfl fun t ht => bzAt_toPattern a ?_
  rw [mem_range] at ht
  omega

/-- The partial sums of the pattern of an array along a `j`-line. -/
theorem sum_bzAt_toPattern_jline (a : ℕ → ℕ → ℤ) {c s : ℕ} (hc : 1 ≤ c) (hcr : c < r)
    (hs : s ≤ r - c) :
    ∑ t ∈ range (s + 1), bzAt (toPattern r mu nu a) t c (r - c - t) =
      ∑ t ∈ range (s + 1), bzEntry r mu nu a t c := by
  refine sum_congr rfl fun t ht => bzAt_toPattern a ?_
  rw [mem_range] at ht
  omega

/-- The partial sums of the pattern of an array along a `k`-line. -/
theorem sum_bzAt_toPattern_kline (a : ℕ → ℕ → ℤ) {c s : ℕ} (hc : 1 ≤ c) (hcr : c < r)
    (hs : s ≤ r - c) :
    ∑ t ∈ range (s + 1), bzAt (toPattern r mu nu a) (r - c - t) t c =
      ∑ t ∈ range (s + 1), bzEntry r mu nu a (r - c - t) t := by
  refine sum_congr rfl fun t ht => bzAt_toPattern a ?_
  rw [mem_range] at ht
  omega

/-- The pattern of an LR array is a BZ pattern. -/
theorem isBZPattern_toPattern {lam l m n : ℕ → ℕ} {a : ℕ → ℕ → ℤ}
    (ha : IsLRArray r lam mu nu a)
    (hl : ∀ c, 1 ≤ c → c < r → (l (r - c) : ℤ) = lam (c - 1) - lam c)
    (hm : ∀ c, 1 ≤ c → c < r → (m (r - c) : ℤ) = mu (r - c - 1) - mu (r - c))
    (hn : ∀ c, 1 ≤ c → c < r → (n (r - c) : ℤ) = nu (r - c - 1) - nu (r - c)) :
    IsBZPattern r l m n (toPattern r mu nu a) := by
  intro c hc hcr
  have hsupp : ∀ p q, p < q → a p q = 0 := fun p q h => ha.support p q (Or.inr h)
  -- the `i`-line
  have itot : ∑ t ∈ range (r - c + 1), bzEntry r mu nu a c (r - c - t) = l (r - c) := by
    rw [sum_bzEntry_iline_total a hc hcr hsupp ha.row, ha.content c hcr,
      ha.content (c - 1) (by omega), hl c hc hcr]
    ring
  -- the `j`-line
  have jtot : ∑ t ∈ range (r - c + 1), bzEntry r mu nu a t c = m (r - c) := by
    rw [sum_bzEntry_jline, show r - c + c = r by omega, arrayAt, if_pos rfl, hm c hc hcr]
  -- the `k`-line
  have kpart : ∀ s ≤ r - c, ∑ t ∈ range (s + 1), bzEntry r mu nu a (r - c - t) t =
      ((nu (r - c - 1) : ℤ) + ∑ t ∈ range (r - c - 1 - s), a (r - c - 1) t) -
        ((nu (r - c) : ℤ) + ∑ t ∈ range (r - c - s), a (r - c) t) :=
    fun s hs => sum_bzEntry_kline a (by omega) (by omega) hs
  refine ⟨⟨?_, fun s hs => ?_⟩, ⟨?_, fun s hs => ?_⟩, ⟨?_, fun s hs => ?_⟩⟩
  · rw [sum_bzAt_toPattern_iline a hc hcr le_rfl, itot]
  · rw [sum_bzAt_toPattern_iline a hc hcr hs]
    rcases hs.lt_or_eq with hs | rfl
    · rw [sum_bzEntry_iline_eq a hc (by omega) (ha.content c hcr) (ha.content _ (by omega))]
      have := ha.lattice (r - s - 1) (by omega) (c - 1) (by omega)
      rw [show r - s - 1 + 1 = r - s by omega, show c - 1 + 1 = c by omega] at this
      linarith
    · rw [itot]
      positivity
  · rw [sum_bzAt_toPattern_jline a hc hcr le_rfl, jtot]
  · rw [sum_bzAt_toPattern_jline a hc hcr hs]
    rcases hs.lt_or_eq with hs | rfl
    · rw [sum_bzEntry_jline, arrayAt, if_neg (by omega), if_neg (by omega)]
      exact ha.nonneg _ _
    · rw [jtot]
      positivity
  · rw [sum_bzAt_toPattern_kline a hc hcr le_rfl, kpart _ le_rfl, hn c hc hcr]
    simp
  · rw [sum_bzAt_toPattern_kline a hc hcr hs, kpart s hs]
    rcases hs.lt_or_eq with hs | rfl
    · have := ha.col (r - c - 1) (by omega) (r - c - 1 - s) (by omega)
      rw [show r - c - 1 + 1 = r - c by omega,
        show r - c - 1 - s + 1 = r - c - s by omega] at this
      linarith
    · simp only [Nat.sub_self, range_zero, sum_empty, add_zero,
        show r - c - 1 - (r - c) = 0 by omega]
      rw [← hn c hc hcr]
      positivity

/-! ### From patterns to arrays -/

variable (r) in
/-- The entry `a p q`, `q < p`, read off a pattern: a partial sum of the `j`-line `p - q`. -/
def offEntry (y : BZIndex r → ℤ) (p q : ℕ) : ℤ :=
  ∑ t ∈ range (q + 1), bzAt y t (p - q) (r - p + q - t)

/-- The array of a pattern: the entries below the diagonal are partial sums of the `j`-lines, the
diagonal entries complete the rows. -/
def ofPattern (r : ℕ) (lam nu : ℕ → ℕ) (y : BZIndex r → ℤ) (p q : ℕ) : ℤ :=
  if p < r then
    if q < p then offEntry r y p q
    else if q = p then (lam p : ℤ) - nu p - ∑ t ∈ range p, offEntry r y p t
    else 0
  else 0

/-- The entries below the diagonal are read back off the pattern of an array. -/
theorem offEntry_toPattern (a : ℕ → ℕ → ℤ) {p q : ℕ} (hqp : q < p) (hpr : p < r) :
    offEntry r (toPattern r mu nu a) p q = a p q := by
  unfold offEntry
  rw [sum_congr rfl fun t ht => bzAt_toPattern a (by rw [mem_range] at ht; omega),
    sum_bzEntry_jline, show q + (p - q) = p by omega]
  simp [arrayAt, hpr.ne, hqp.ne]

/-- An LR array is the array of its pattern. -/
theorem ofPattern_toPattern {lam : ℕ → ℕ} {a : ℕ → ℕ → ℤ} (ha : IsLRArray r lam mu nu a) :
    ofPattern r lam nu (toPattern r mu nu a) = a := by
  funext p q
  unfold ofPattern
  split_ifs with hpr hqp hqp'
  · exact offEntry_toPattern a hqp hpr
  · subst hqp'
    rw [sum_congr rfl fun t ht => offEntry_toPattern a (mem_range.1 ht) hpr]
    have := ha.row q hpr
    rw [sum_range_succ] at this
    linarith
  · exact (ha.support p q (Or.inr (by omega))).symm
  · exact (ha.support p q (Or.inl (by omega))).symm

variable {lam l m n : ℕ → ℕ}

/-- The pattern of the array of a BZ pattern has the same partial sums along the `j`-lines. -/
theorem sum_bzEntry_ofPattern_jline {y : BZIndex r → ℤ} (hy : IsBZPattern r l m n y)
    (hm : ∀ c, 1 ≤ c → c < r → (m (r - c) : ℤ) = mu (r - c - 1) - mu (r - c))
    {c : ℕ} (hc : 1 ≤ c) (hcr : c < r) {s : ℕ} (hs : s ≤ r - c) :
    ∑ t ∈ range (s + 1), bzEntry r mu nu (ofPattern r lam nu y) t c =
      ∑ t ∈ range (s + 1), bzAt y t c (r - c - t) := by
  rw [sum_bzEntry_jline]
  rcases hs.lt_or_eq with hs | rfl
  · rw [arrayAt, if_neg (by omega), if_neg (by omega), ofPattern, if_pos (by omega),
      if_pos (by omega), offEntry, show s + c - s = c by omega]
    refine sum_congr rfl fun t ht => ?_
    rw [show r - (s + c) + s - t = r - c - t by omega]
  · rw [(hy c hc hcr).2.1.1, show r - c + c = r by omega, arrayAt, if_pos rfl, hm c hc hcr]

/-- The array of a BZ pattern gives the pattern back at the nodes off the side `j = 0`. -/
theorem bzEntry_ofPattern_of_pos {y : BZIndex r → ℤ} (hy : IsBZPattern r l m n y)
    (hm : ∀ c, 1 ≤ c → c < r → (m (r - c) : ℤ) = mu (r - c - 1) - mu (r - c))
    {i j k : ℕ} (h : i < r ∧ j < r ∧ k < r ∧ i + j + k = r) (hj : 1 ≤ j) :
    bzEntry r mu nu (ofPattern r lam nu y) i j = bzAt y i j k := by
  -- two sequences with the same partial sums agree
  have hsum : ∀ s ≤ r - j, ∑ t ∈ range (s + 1), bzEntry r mu nu (ofPattern r lam nu y) t j =
      ∑ t ∈ range (s + 1), bzAt y t j (r - j - t) :=
    fun s hs => sum_bzEntry_ofPattern_jline hy hm hj h.2.1 hs
  rw [show k = r - j - i by omega]
  rcases i with _ | i
  · simpa using hsum 0 (by omega)
  · have h1 := hsum (i + 1) (by omega)
    have h0 := hsum i (by omega)
    rw [sum_range_succ _ (i + 1), sum_range_succ (fun t => bzAt y t j (r - j - t)) (i + 1)] at h1
    linarith

/-- The array of a BZ pattern gives the pattern back at every node: on the side `j = 0` by the
sums along the `k`-lines. -/
theorem bzEntry_ofPattern {y : BZIndex r → ℤ} (hy : IsBZPattern r l m n y)
    (hm : ∀ c, 1 ≤ c → c < r → (m (r - c) : ℤ) = mu (r - c - 1) - mu (r - c))
    (hn : ∀ c, 1 ≤ c → c < r → (n (r - c) : ℤ) = nu (r - c - 1) - nu (r - c))
    {i j k : ℕ} (h : i < r ∧ j < r ∧ k < r ∧ i + j + k = r) :
    bzEntry r mu nu (ofPattern r lam nu y) i j = bzAt y i j k := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hi : 1 ≤ i := by omega
    have hk := (hy (r - i) (by omega) (by omega)).2.2.1
    have hn' := hn (r - i) (by omega) (by omega)
    rw [show r - (r - i) = i by omega] at hk hn'
    rw [hn', sum_range_succ'] at hk
    have kl := sum_bzEntry_kline (mu := mu) (nu := nu) (ofPattern r lam nu y) hi h.1
      (le_refl i)
    rw [sum_range_succ', Nat.sub_self, show i - 1 - i = 0 by omega] at kl
    have key : ∀ t ∈ range i, bzEntry r mu nu (ofPattern r lam nu y) (i - (t + 1)) (t + 1) =
        bzAt y (i - (t + 1)) (t + 1) (r - i) := fun t ht =>
      bzEntry_ofPattern_of_pos hy hm (by rw [mem_range] at ht; omega) (by omega)
    rw [sum_congr rfl key] at kl
    simp only [range_zero, sum_empty, add_zero, Nat.sub_zero] at kl hk
    rw [show k = r - i by omega]
    linarith
  · exact bzEntry_ofPattern_of_pos hy hm h hj

/-- A BZ pattern is the pattern of its array. -/
theorem toPattern_ofPattern {y : BZIndex r → ℤ} (hy : IsBZPattern r l m n y)
    (hm : ∀ c, 1 ≤ c → c < r → (m (r - c) : ℤ) = mu (r - c - 1) - mu (r - c))
    (hn : ∀ c, 1 ≤ c → c < r → (n (r - c) : ℤ) = nu (r - c - 1) - nu (r - c)) :
    toPattern r mu nu (ofPattern r lam nu y) = y := by
  funext ⟨⟨i, j, k⟩, h⟩
  rw [← bzAt_eq y h]
  exact bzEntry_ofPattern hy hm hn h

/-- The array of a pattern vanishes outside the rows `p < r` and above the diagonal. -/
theorem ofPattern_eq_zero (y : BZIndex r → ℤ) {p q : ℕ} (h : r ≤ p ∨ p < q) :
    ofPattern r lam nu y p q = 0 := by
  simp only [ofPattern]
  split_ifs <;> omega

/-- The rows of the array of a pattern have the lengths `λ_p - ν_p`. -/
theorem nu_add_sum_ofPattern (y : BZIndex r → ℤ) {p : ℕ} (hp : p < r) :
    (nu p : ℤ) + ∑ q ∈ range (p + 1), ofPattern r lam nu y p q = lam p := by
  rw [sum_range_succ, sum_congr rfl fun q hq => (by
    simp [ofPattern, hp, mem_range.1 hq] : ofPattern r lam nu y p q = offEntry r y p q)]
  simp only [ofPattern, if_pos hp, lt_irrefl, if_false, if_true]
  ring

/-- The entries below the diagonal of the array of a BZ pattern are nonnegative. -/
theorem ofPattern_nonneg_of_lt {y : BZIndex r → ℤ} (hy : IsBZPattern r l m n y) {p q : ℕ}
    (hqp : q < p) (hpr : p < r) : 0 ≤ ofPattern r lam nu y p q := by
  have := (hy (p - q) (by omega) (by omega)).2.1.2 q (by omega)
  simp only [ofPattern, if_pos hpr, if_pos hqp, offEntry]
  refine this.trans_eq (sum_congr rfl fun t ht => ?_)
  congr 1
  omega

/-- The array of a BZ pattern has content `μ`, by the totals of the `i`-lines. -/
theorem sum_ofPattern_eq_mu {y : BZIndex r → ℤ} (hy : IsBZPattern r l m n y)
    (hl : ∀ c, 1 ≤ c → c < r → (l (r - c) : ℤ) = lam (c - 1) - lam c)
    (hm : ∀ c, 1 ≤ c → c < r → (m (r - c) : ℤ) = mu (r - c - 1) - mu (r - c))
    (hn : ∀ c, 1 ≤ c → c < r → (n (r - c) : ℤ) = nu (r - c - 1) - nu (r - c))
    (hsum : ∑ p ∈ range r, (lam p : ℤ) =
      ∑ p ∈ range r, (mu p : ℤ) + ∑ p ∈ range r, (nu p : ℤ)) :
    ∀ q < r, ∑ p ∈ range r, ofPattern r lam nu y p q = mu q := by
  set A := ofPattern r lam nu y with hA
  have hT : IsBZPattern r l m n (toPattern r mu nu A) := by
    rwa [hA, toPattern_ofPattern hy hm hn]
  have hsupp : ∀ p q, r ≤ p ∨ p < q → A p q = 0 := fun p q h => ofPattern_eq_zero y h
  have hrow : ∀ p < r, (nu p : ℤ) + ∑ q ∈ range (p + 1), A p q = lam p :=
    fun p hp => nu_add_sum_ofPattern y hp
  set C : ℕ → ℤ := fun q => ∑ p ∈ range r, A p q with hC
  have hstep : ∀ c, 1 ≤ c → c < r → C c - mu c = C (c - 1) - mu (c - 1) := by
    intro c hc hcr
    have h1 := (hT c hc hcr).1.1
    rw [sum_bzAt_toPattern_iline A hc hcr le_rfl,
      sum_bzEntry_iline_total A hc hcr (fun p q h => hsupp p q (Or.inr h)) hrow,
      hl c hc hcr] at h1
    simp only [hC]
    linarith
  have hconst : ∀ q < r, C q - mu q = C 0 - mu 0 := by
    intro q hq
    induction q with
    | zero => rfl
    | succ q ih => rw [hstep (q + 1) (by omega) hq, Nat.add_sub_cancel, ih (by omega)]
  have hrowsum : ∀ p < r, ∑ q ∈ range r, A p q = lam p - nu p := by
    intro p hp
    rw [← sum_subset (range_subset_range.2 (by omega : p + 1 ≤ r)) fun q _ hq =>
      hsupp p q (Or.inr (by simp at hq; omega))]
    linarith [hrow p hp]
  have htot : ∑ q ∈ range r, (C q - mu q) = r * (C 0 - mu 0) := by
    rw [sum_congr rfl fun q hq => hconst q (mem_range.1 hq), sum_const, card_range, nsmul_eq_mul]
  have htot' : ∑ q ∈ range r, (C q - mu q) = 0 := by
    rw [sum_sub_distrib, hC, sum_comm, sum_congr rfl fun p hp => hrowsum p (mem_range.1 hp),
      sum_sub_distrib, hsum]
    ring
  intro q hq
  change C q = mu q
  rw [htot] at htot'
  have h0 : C 0 - mu 0 = 0 :=
    (mul_eq_zero.1 htot').resolve_left (by exact_mod_cast (by omega : r ≠ 0))
  linarith [hconst q hq]

/-- An array vanishing above the diagonal, satisfying the lattice condition and with a
nonnegative last column sum has nonnegative diagonal entries. -/
theorem diag_nonneg_of_lattice {a : ℕ → ℕ → ℤ} (hsupp : ∀ p q, p < q → a p q = 0)
    (hlat : ∀ p < r, ∀ j < p, ∑ i ∈ range (p + 1), a i (j + 1) ≤ ∑ i ∈ range p, a i j)
    (hlast : 0 ≤ ∑ p ∈ range r, a p (r - 1)) {p : ℕ} (hp : p < r) : 0 ≤ a p p := by
  have hcolumn : ∀ q, ∑ i ∈ range (q + 1), a i q = a q q := by
    intro q
    refine (sum_eq_single q (fun i hi hiq => ?_) (fun h => absurd (mem_range.2 (by omega)) h))
    exact hsupp i q (by rw [mem_range] at hi; omega)
  have hlast' : 0 ≤ a (r - 1) (r - 1) := by
    rwa [← hcolumn (r - 1), show r - 1 + 1 = r by omega]
  have hmono : ∀ q, 1 ≤ q → q < r → a q q ≤ a (q - 1) (q - 1) := by
    intro q hq hqr
    have h1 := hlat q hqr (q - 1) (by omega)
    rw [show q - 1 + 1 = q by omega, hcolumn q] at h1
    obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
    rwa [Nat.add_sub_cancel, hcolumn d] at h1
  have key : ∀ d, ∀ q, q + d = r - 1 → a (r - 1) (r - 1) ≤ a q q := by
    intro d
    induction d with
    | zero =>
      intro q hq
      rw [show q = r - 1 by omega]
    | succ d ih =>
      intro q hq
      exact (ih (q + 1) (by omega)).trans (by
        simpa using hmono (q + 1) (by omega) (by omega))
  exact hlast'.trans (key (r - 1 - p) p (by omega))

/-- The array of a BZ pattern is an LR array. -/
theorem isLRArray_ofPattern {y : BZIndex r → ℤ} (hy : IsBZPattern r l m n y)
    (hl : ∀ c, 1 ≤ c → c < r → (l (r - c) : ℤ) = lam (c - 1) - lam c)
    (hm : ∀ c, 1 ≤ c → c < r → (m (r - c) : ℤ) = mu (r - c - 1) - mu (r - c))
    (hn : ∀ c, 1 ≤ c → c < r → (n (r - c) : ℤ) = nu (r - c - 1) - nu (r - c))
    (hsum : ∑ p ∈ range r, (lam p : ℤ) =
      ∑ p ∈ range r, (mu p : ℤ) + ∑ p ∈ range r, (nu p : ℤ)) :
    IsLRArray r lam mu nu (ofPattern r lam nu y) := by
  set A := ofPattern r lam nu y with hA
  have hT : IsBZPattern r l m n (toPattern r mu nu A) := by
    rwa [hA, toPattern_ofPattern hy hm hn]
  have hsupp : ∀ p q, r ≤ p ∨ p < q → A p q = 0 := fun p q h => ofPattern_eq_zero y h
  have hcont : ∀ q < r, ∑ p ∈ range r, A p q = mu q := sum_ofPattern_eq_mu hy hl hm hn hsum
  have hcol : ∀ p, p + 1 < r → ∀ j ≤ p,
      (nu (p + 1) : ℤ) + ∑ t ∈ range (j + 1), A (p + 1) t ≤ nu p + ∑ t ∈ range j, A p t := by
    intro p hp j hj
    have h1 := (hT (r - (p + 1)) (by omega) (by omega)).2.2.2 (p - j) (by omega)
    rw [sum_bzAt_toPattern_kline A (by omega) (by omega) (by omega),
      show r - (r - (p + 1)) = p + 1 by omega,
      sum_bzEntry_kline A (by omega) (by omega) (by omega),
      show p + 1 - 1 - (p - j) = j by omega, show p + 1 - (p - j) = j + 1 by omega,
      show p + 1 - 1 = p by omega] at h1
    linarith
  have hlat : ∀ p < r, ∀ j < p, ∑ i ∈ range (p + 1), A i (j + 1) ≤ ∑ i ∈ range p, A i j := by
    intro p hp j hj
    have h1 := (hT (j + 1) (by omega) (by omega)).1.2 (r - 1 - p) (by omega)
    rw [sum_bzAt_toPattern_iline A (by omega) (by omega) (by omega),
      sum_bzEntry_iline_eq A (by omega) (by omega) (hcont _ (by omega))
        (hcont _ (by omega)), show r - (r - 1 - p) - 1 = p by omega,
      show r - (r - 1 - p) = p + 1 by omega, Nat.add_sub_cancel] at h1
    linarith
  have hdiag : ∀ p < r, 0 ≤ A p p := fun p hp =>
    diag_nonneg_of_lattice (fun p q h => hsupp p q (Or.inr h)) hlat
      (by rw [hcont (r - 1) (by omega)]; positivity) hp
  exact
    { nonneg := by
        intro p q
        rcases lt_trichotomy q p with h | rfl | h
        · by_cases hpr : p < r
          · exact ofPattern_nonneg_of_lt hy h hpr
          · rw [hsupp p q (Or.inl (by omega))]
        · by_cases hpr : q < r
          · exact hdiag q hpr
          · rw [hsupp q q (Or.inl (by omega))]
        · rw [hsupp p q (Or.inr h)]
      support := hsupp
      row := fun p hp => nu_add_sum_ofPattern y hp
      content := hcont
      col := hcol
      lattice := hlat }

/-- LR arrays of type `(r, λ, μ, ν)` correspond to BZ patterns of type `(r, l, m, n)`, when
`l, m, n` are the differences of the parts of `λ` (read backwards), `μ` and `ν`, and
`|λ| = |μ| + |ν|`. -/
def lrArrayEquiv
    (hl : ∀ c, 1 ≤ c → c < r → (l (r - c) : ℤ) = lam (c - 1) - lam c)
    (hm : ∀ c, 1 ≤ c → c < r → (m (r - c) : ℤ) = mu (r - c - 1) - mu (r - c))
    (hn : ∀ c, 1 ≤ c → c < r → (n (r - c) : ℤ) = nu (r - c - 1) - nu (r - c))
    (hsum : ∑ p ∈ range r, (lam p : ℤ) =
      ∑ p ∈ range r, (mu p : ℤ) + ∑ p ∈ range r, (nu p : ℤ)) :
    {a // IsLRArray r lam mu nu a} ≃ {y // IsBZPattern r l m n y} where
  toFun a := ⟨toPattern r mu nu a.1, isBZPattern_toPattern a.2 hl hm hn⟩
  invFun y := ⟨ofPattern r lam nu y.1, isLRArray_ofPattern y.2 hl hm hn hsum⟩
  left_inv a := Subtype.ext (ofPattern_toPattern a.2)
  right_inv y := Subtype.ext (toPattern_ofPattern y.2 hm hn)

/-- There are finitely many LR arrays of a given type. -/
theorem finite_isLRArray : Finite {a // IsLRArray r lam mu nu a} := by
  refine Finite.of_injective (β := (p : Fin r) → Fin r → Fin (lam p + 1))
    (fun a p q => ⟨(a.1 p q).toNat, ?_⟩)
    fun a a' h => Subtype.ext (funext fun p => funext fun q => ?_)
  · have h1 := a.2.row p p.2
    have h2 : a.1 p q ≤ ∑ t ∈ range (p + 1), a.1 p t := by
      by_cases hq : (q : ℕ) < p + 1
      · exact single_le_sum (fun t _ => a.2.nonneg p t) (mem_range.2 hq)
      · rw [a.2.support p q (Or.inr (by omega))]
        exact sum_nonneg fun t _ => a.2.nonneg p t
    have : a.1 p q ≤ lam p := by linarith
    omega
  · by_cases hp : p < r
    · by_cases hq : q < r
      · have := congrFun (congrFun h ⟨p, hp⟩) ⟨q, hq⟩
        simp only [Fin.mk.injEq] at this
        rw [← Int.toNat_of_nonneg (a.2.nonneg p q), ← Int.toNat_of_nonneg (a'.2.nonneg p q),
          this]
      · rw [a.2.support p q (Or.inr (by omega)), a'.2.support p q (Or.inr (by omega))]
    · rw [a.2.support p q (Or.inl (by omega)), a'.2.support p q (Or.inl (by omega))]

end Patterns

/-! ### Rows of semistandard tableaux -/

/-- In a weakly increasing run `f lo, …, f (hi - 1)`, the entries at most `q` are the first
ones. -/
private theorem le_iff_lt_add_card {f : ℕ → ℕ} {lo hi : ℕ}
    (hf : ∀ c₁ c₂, lo ≤ c₁ → c₁ ≤ c₂ → c₂ < hi → f c₁ ≤ f c₂) {c q : ℕ} (hc₁ : lo ≤ c)
    (hc₂ : c < hi) :
    f c ≤ q ↔ c < lo + #{c' ∈ Ico lo hi | f c' ≤ q} := by
  constructor
  · intro h
    have hsub : Ico lo (c + 1) ⊆ {c' ∈ Ico lo hi | f c' ≤ q} := by
      intro c' hc'
      rw [mem_Ico] at hc'
      rw [mem_filter, mem_Ico]
      exact ⟨⟨hc'.1, by omega⟩, (hf c' c hc'.1 (by omega) hc₂).trans h⟩
    have := card_le_card hsub
    rw [Nat.card_Ico] at this
    omega
  · intro h
    by_contra hq
    have hsub : {c' ∈ Ico lo hi | f c' ≤ q} ⊆ Ico lo c := by
      intro c' hc'
      rw [mem_filter, mem_Ico] at hc'
      rw [mem_Ico]
      refine ⟨hc'.1.1, ?_⟩
      by_contra hcc
      exact hq ((hf c c' hc₁ (by omega) hc'.1.2).trans hc'.2)
    have := card_le_card hsub
    rw [Nat.card_Ico] at this
    omega

/-- The number of entries at most `q` is the sum of the numbers of entries `t ≤ q`. -/
private theorem card_filter_le_eq_sum (f : ℕ → ℕ) (s : Finset ℕ) (q : ℕ) :
    #{c ∈ s | f c ≤ q} = ∑ t ∈ range (q + 1), #{c ∈ s | f c = t} := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hd : Disjoint {c ∈ s | f c ≤ q} {c ∈ s | f c = q + 1} :=
      disjoint_filter.2 fun c _ h1 h2 => by omega
    rw [sum_range_succ, ← ih, ← card_union_of_disjoint hd, ← filter_or]
    exact congrArg card (filter_congr fun c _ => by omega)

/-- A downward closed finite set of numbers is `{0, …, n - 1}`, `n` its size. -/
private theorem mem_iff_lt_card {S : Finset ℕ} (hS : ∀ x ∈ S, ∀ y ≤ x, y ∈ S) (q : ℕ) :
    q ∈ S ↔ q < #S := by
  constructor
  · intro hq
    have := card_le_card (show range (q + 1) ⊆ S from fun y hy =>
      hS q hq y (by rw [mem_range] at hy; omega))
    rw [card_range] at this
    omega
  · intro hq
    by_contra hqS
    have := card_le_card (show S ⊆ range q from fun x hx => by
      rw [mem_range]
      by_contra hxq
      exact hqS (hS x hx q (by omega)))
    rw [card_range] at this
    omega

section Tableaux

variable {N b : ℕ} {lam : N.Partition} {nu : b.Partition}

/-- The cells of `λ/ν` in row `p` are the columns `ν_p ≤ c < λ_p`. -/
theorem mem_cells_youngDiagramOf_sdiff_iff {p c : ℕ} :
    (p, c) ∈ (youngDiagramOf lam).cells \ (youngDiagramOf nu).cells ↔
      partitionPart nu p ≤ c ∧ c < partitionPart lam p := by
  rw [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_youngDiagramOf_iff,
    mem_youngDiagramOf_iff, not_lt]
  exact and_comm

/-- The number of entries `q` in row `p` of a tableau of shape `λ/ν`. -/
def rowEntryCount (T : SkewSemistandardYoungTableau (youngDiagramOf lam) (youngDiagramOf nu))
    (p q : ℕ) : ℕ :=
  #{c ∈ Ico (partitionPart nu p) (partitionPart lam p) | T p c = q}

variable (T : SkewSemistandardYoungTableau (youngDiagramOf lam) (youngDiagramOf nu))

include T in
/-- A tableau of shape `λ/ν` has `ν ⊆ λ`. -/
theorem partitionPart_le_partitionPart (p : ℕ) : partitionPart nu p ≤ partitionPart lam p :=
  (forall_partitionPart_le_iff_youngDiagramOf_le nu lam).2 T.inner_le p

/-- The rows of a semistandard tableau weakly increase. -/
theorem entry_mono {p c₁ c₂ : ℕ} (h₁ : partitionPart nu p ≤ c₁) (h : c₁ ≤ c₂)
    (h₂ : c₂ < partitionPart lam p) : T p c₁ ≤ T p c₂ := by
  rcases h.lt_or_eq with h | rfl
  · exact T.row_weak' h ((mem_youngDiagramOf_iff _ _).2 h₂)
      (by rw [mem_youngDiagramOf_iff, not_lt]; exact h₁)
  · exact le_rfl

/-- In row `p`, the entries at most `q` fill the first `∑_{t ≤ q} a_{pt}` cells. -/
theorem entry_le_iff {p c q : ℕ} (hc₁ : partitionPart nu p ≤ c)
    (hc₂ : c < partitionPart lam p) :
    T p c ≤ q ↔ c < partitionPart nu p + ∑ t ∈ range (q + 1), rowEntryCount T p t := by
  rw [le_iff_lt_add_card (f := T p) (fun c₁ c₂ h₁ h h₂ => entry_mono T h₁ h h₂) hc₁ hc₂,
    card_filter_le_eq_sum]
  rfl

/-- The content of a tableau, row by row. -/
theorem content_eq_sum_rowEntryCount {r : ℕ} (hlam : ∀ p, r ≤ p → partitionPart lam p = 0)
    (k : ℕ) :
    T.content k = ∑ p ∈ range r, rowEntryCount T p k := by
  rw [SkewSemistandardYoungTableau.content, card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := range r)]
  · refine sum_congr rfl fun p _ => ?_
    refine card_bij (fun x _ => x.2) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun c hc => ?_)
    · simp only [mem_filter] at hx ⊢
      obtain ⟨⟨hx, hk⟩, rfl⟩ := hx
      rw [mem_Ico, ← mem_cells_youngDiagramOf_sdiff_iff]
      exact ⟨hx, hk⟩
    · simp only [mem_filter] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) h
    · simp only [mem_filter, mem_Ico] at hc
      refine ⟨(p, c), ?_, rfl⟩
      simp only [mem_filter]
      refine ⟨⟨mem_cells_youngDiagramOf_sdiff_iff.2 hc.1, hc.2⟩, ?_⟩
      simp
  · intro x hx
    rw [mem_coe, mem_filter] at hx
    have := (mem_cells_youngDiagramOf_sdiff_iff (p := x.1) (c := x.2)).1 hx.1
    rw [mem_coe, mem_range]
    by_contra h
    rw [hlam x.1 (by omega)] at this
    omega

end Tableaux

/-! ### The tableau of an array -/

/-- The start `ν_p + b_{p,0} + ⋯ + b_{p,q-1}` of the block of entries `q` in row `p`. -/
def blockStart (nuf : ℕ → ℕ) (b : ℕ → ℕ → ℕ) (p q : ℕ) : ℕ :=
  nuf p + ∑ t ∈ range q, b p t

/-- The entry in the cell `(p, c)` of the tableau of an array: the number of blocks of row `p`
ending at or before `c`. -/
def tabOfArrayEntry (lamf nuf : ℕ → ℕ) (b : ℕ → ℕ → ℕ) (p c : ℕ) : ℕ :=
  if nuf p ≤ c ∧ c < lamf p then #{q ∈ range p | blockStart nuf b p (q + 1) ≤ c} else 0

section ArrayEntry

variable {lamf nuf : ℕ → ℕ} {b : ℕ → ℕ → ℕ}

/-- The blocks of a row follow each other. -/
theorem blockStart_mono {p q₁ q₂ : ℕ} (h : q₁ ≤ q₂) :
    blockStart nuf b p q₁ ≤ blockStart nuf b p q₂ :=
  Nat.add_le_add_left (sum_le_sum_of_subset (range_subset_range.2 h)) _

/-- The rows of the tableau of an array weakly increase. -/
theorem tabOfArrayEntry_mono {p c₁ c₂ : ℕ} (h₁ : nuf p ≤ c₁) (h : c₁ ≤ c₂)
    (h₂ : c₂ < lamf p) :
    tabOfArrayEntry lamf nuf b p c₁ ≤ tabOfArrayEntry lamf nuf b p c₂ := by
  unfold tabOfArrayEntry
  rw [if_pos ⟨h₁, by omega⟩, if_pos ⟨by omega, h₂⟩]
  refine card_le_card fun q hq => ?_
  simp only [mem_filter] at hq ⊢
  exact ⟨hq.1, hq.2.trans h⟩

/-- The entries in row `p` of the tableau of an array are at most `p`. -/
theorem tabOfArrayEntry_le {p c : ℕ} : tabOfArrayEntry lamf nuf b p c ≤ p := by
  unfold tabOfArrayEntry
  split_ifs
  · exact (card_le_card (filter_subset _ _)).trans (card_range p).le
  · exact Nat.zero_le _

/-- In row `p` of the tableau of an array, the entries at most `q` are the cells before the end
of block `q`. -/
theorem tabOfArrayEntry_le_iff {p c q : ℕ} (hrow : blockStart nuf b p (p + 1) = lamf p)
    (h₁ : nuf p ≤ c) (h₂ : c < lamf p) :
    tabOfArrayEntry lamf nuf b p c ≤ q ↔ c < blockStart nuf b p (q + 1) := by
  have hS : ∀ x ∈ {q ∈ range p | blockStart nuf b p (q + 1) ≤ c}, ∀ y ≤ x,
      y ∈ {q ∈ range p | blockStart nuf b p (q + 1) ≤ c} := by
    intro x hx y hy
    simp only [mem_filter, mem_range] at hx ⊢
    exact ⟨by omega, (blockStart_mono (by omega)).trans hx.2⟩
  unfold tabOfArrayEntry
  rw [if_pos ⟨h₁, h₂⟩]
  by_cases hq : q < p
  · rw [← not_lt, ← mem_iff_lt_card hS, mem_filter, mem_range]
    simp [hq]
  · refine iff_of_true ((card_le_card (filter_subset _ _)).trans (by simp; omega)) ?_
    exact lt_of_lt_of_le (hrow ▸ h₂) (blockStart_mono (by omega))

/-- The entries `q` in row `p` of the tableau of an array fill block `q`. -/
theorem tabOfArrayEntry_eq_iff {p c q : ℕ} (hrow : blockStart nuf b p (p + 1) = lamf p)
    (h₁ : nuf p ≤ c) (h₂ : c < lamf p) :
    tabOfArrayEntry lamf nuf b p c = q ↔
      blockStart nuf b p q ≤ c ∧ c < blockStart nuf b p (q + 1) := by
  rcases q with _ | q
  · rw [← Nat.le_zero, tabOfArrayEntry_le_iff hrow h₁ h₂]
    simp [blockStart, h₁]
  · have e1 := tabOfArrayEntry_le_iff (q := q + 1) hrow h₁ h₂
    have e2 := tabOfArrayEntry_le_iff (q := q) hrow h₁ h₂
    constructor
    · intro h
      exact ⟨not_lt.1 fun h' => by have := e2.2 h'; omega, e1.1 h.le⟩
    · rintro ⟨h3, h4⟩
      have := e1.2 h4
      have : ¬ tabOfArrayEntry lamf nuf b p c ≤ q := fun h' => by have := e2.1 h'; omega
      omega

/-- Row `p` of the tableau of an array `b` holds `b p q` entries `q` (`q ≤ p`). -/
theorem card_filter_tabOfArrayEntry_eq {p q : ℕ} (hrow : blockStart nuf b p (p + 1) = lamf p) :
    #{c ∈ Ico (nuf p) (lamf p) | tabOfArrayEntry lamf nuf b p c = q} =
      if q ≤ p then b p q else 0 := by
  split_ifs with hq
  · have : {c ∈ Ico (nuf p) (lamf p) | tabOfArrayEntry lamf nuf b p c = q} =
        Ico (blockStart nuf b p q) (blockStart nuf b p (q + 1)) := by
      ext c
      simp only [mem_filter, mem_Ico]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h⟩
        exact (tabOfArrayEntry_eq_iff hrow h₁ h₂).1 h
      · rintro ⟨h₁, h₂⟩
        have h₁' : nuf p ≤ c := le_trans (by simp [blockStart]) h₁
        have h₂' : c < lamf p := hrow ▸ lt_of_lt_of_le h₂ (blockStart_mono (by omega))
        exact ⟨⟨h₁', h₂'⟩, (tabOfArrayEntry_eq_iff hrow h₁' h₂').2 ⟨h₁, h₂⟩⟩
    rw [this, Nat.card_Ico, blockStart, blockStart, sum_range_succ]
    omega
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun c _ h => ?_)
    have := tabOfArrayEntry_le (lamf := lamf) (nuf := nuf) (b := b) (p := p) (c := c)
    omega

/-- Column strictness between two consecutive rows of the tableau of an array. -/
theorem tabOfArrayEntry_lt_succ {p c : ℕ}
    (hcol : ∀ j ≤ p, blockStart nuf b (p + 1) (j + 1) ≤ blockStart nuf b p j)
    (h₁ : nuf p ≤ c) (h₂ : c < lamf (p + 1)) (hlam : lamf (p + 1) ≤ lamf p)
    (hnu : nuf (p + 1) ≤ nuf p) :
    tabOfArrayEntry lamf nuf b p c < tabOfArrayEntry lamf nuf b (p + 1) c := by
  unfold tabOfArrayEntry
  rw [if_pos ⟨h₁, by omega⟩, if_pos ⟨by omega, h₂⟩]
  set S := {q ∈ range p | blockStart nuf b p (q + 1) ≤ c}
  set S' := {q ∈ range (p + 1) | blockStart nuf b (p + 1) (q + 1) ≤ c}
  have h0 : 0 ∉ S.image (· + 1) := by simp
  have hsub : insert 0 (S.image (· + 1)) ⊆ S' := by
    intro x hx
    simp only [S, S', mem_insert, mem_image, mem_filter, mem_range] at hx ⊢
    rcases hx with rfl | ⟨q, ⟨hq, hqc⟩, rfl⟩
    · exact ⟨by omega, (hcol 0 (Nat.zero_le _)).trans (by simpa [blockStart] using h₁)⟩
    · exact ⟨by omega, (hcol (q + 1) (by omega)).trans hqc⟩
  calc #S = #(S.image (· + 1)) := (card_image_of_injective _ (add_left_injective 1)).symm
    _ < #(insert 0 (S.image (· + 1))) := by rw [card_insert_of_notMem h0]; omega
    _ ≤ #S' := card_le_card hsub

end ArrayEntry

/-! ### Lists -/

/-- Counting a value in the concatenation of the lists `B 0, …, B (p - 1)`. -/
private theorem count_flatMap_range (B : ℕ → List ℕ) (x p : ℕ) :
    ((List.range p).flatMap B).count x = ∑ i ∈ range p, (B i).count x := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.range_succ, List.flatMap_append, List.count_append, ih, sum_range_succ]
    simp

/-- The first `m` lists of a concatenation form a prefix of it. -/
private theorem prefix_flatMap_range (B : ℕ → List ℕ) {m n : ℕ} (h : m ≤ n) :
    (List.range m).flatMap B <+: (List.range n).flatMap B := by
  induction n with
  | zero => rw [show m = 0 by omega]
  | succ n ih =>
    rcases h.lt_or_eq with h | rfl
    · rw [List.range_succ, List.flatMap_append]
      exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

/-- A nonempty prefix of a concatenation of `m` lists lies between the concatenations of the
first `p` and the first `p + 1` of them, for some `p < m`. -/
private theorem exists_prefix_between (B : ℕ → List ℕ) {P : List ℕ} {m : ℕ}
    (hP : P <+: (List.range m).flatMap B) :
    P = [] ∨
      ∃ p < m, (List.range p).flatMap B <+: P ∧ P <+: (List.range (p + 1)).flatMap B := by
  induction m with
  | zero => exact Or.inl (List.prefix_nil.1 (by simpa using hP))
  | succ m ih =>
    rcases List.prefix_or_prefix_of_prefix hP (prefix_flatMap_range B (Nat.le_succ m)) with h | h
    · rcases ih h with h' | ⟨p, hp, h1, h2⟩
      · exact Or.inl h'
      · exact Or.inr ⟨p, by omega, h1, h2⟩
    · exact Or.inr ⟨m, by omega, h, hP⟩

/-- In a weakly decreasing list, all the letters `x` come before the letters less than `x`. -/
private theorem count_takeWhile_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (x : ℕ) :
    (l.takeWhile fun y => decide (x ≤ y)).count x = l.count x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hxy : x ≤ y
    · rw [List.takeWhile_cons_of_pos (by simpa using hxy), List.count_cons, List.count_cons,
        ih hl.2]
    · rw [List.takeWhile_cons_of_neg (by simpa using hxy), List.count_nil, List.count_cons,
        List.count_eq_zero.2 fun hx => hxy (hl.1 x hx)]
      simp only [zero_add]
      split_ifs with h
      · simp at h
        omega
      · rfl

/-! ### The reverse reading word, row by row -/

/-- An empty row reads as the empty word. -/
theorem rowWord_eq_nil {F : SkewFilling} {i : ℕ} (h : ∀ j, (i, j) ∉ F.cells) :
    rowWord F i = [] := by
  simp [rowWord, h]

section ReadingWord

variable {N b : ℕ} {lam : N.Partition} {nu : b.Partition}
  (T : SkewSemistandardYoungTableau (youngDiagramOf lam) (youngDiagramOf nu))

/-- The columns of the cells are below the bound of the reading word. -/
private theorem lt_sup_snd {p c : ℕ}
    (h : (p, c) ∈ (youngDiagramOf lam).cells \ (youngDiagramOf nu).cells) :
    c < (SkewFilling.ofSkewSSYT T).cells.sup Prod.snd + 1 :=
  Nat.lt_succ_of_le (le_sup (f := Prod.snd) (s := (SkewFilling.ofSkewSSYT T).cells) h)

/-- Row `p` of the reading word holds `rowEntryCount T p x` letters `x`. -/
theorem count_rowWord (p x : ℕ) :
    (rowWord (SkewFilling.ofSkewSSYT T) p).count x = rowEntryCount T p x := by
  have hcount : ∀ (M x : ℕ) (P : ℕ → Bool) (g : ℕ → ℕ),
      (((List.range M).filter P).map g).count x = #{j ∈ range M | P j ∧ g j = x} := by
    intro M x P g
    rw [List.count_eq_countP, List.countP_map, List.countP_filter, List.countP_eq_length_filter,
      Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
      Multiset.coe_card]
    congr 1
    apply List.filter_congr
    intro j _
    rw [Bool.eq_iff_iff]
    cases P j <;> simp
  rw [rowWord, hcount, rowEntryCount]
  congr 1
  ext c
  simp only [mem_filter, mem_range, mem_Ico, decide_eq_true_eq]
  constructor
  · rintro ⟨-, h, hx⟩
    have h' : (p, c) ∈ (youngDiagramOf lam).cells \ (youngDiagramOf nu).cells := h
    rw [ofSkewSSYT_entry T h'] at hx
    exact ⟨mem_cells_youngDiagramOf_sdiff_iff.1 h', hx⟩
  · rintro ⟨h, hx⟩
    have h' := mem_cells_youngDiagramOf_sdiff_iff.2 h
    exact ⟨lt_sup_snd T h', h', (ofSkewSSYT_entry T h').trans hx⟩

/-- Row `p` of the reading word has `λ_p - ν_p` letters. -/
theorem length_rowWord (p : ℕ) :
    (rowWord (SkewFilling.ofSkewSSYT T) p).length =
      partitionPart lam p - partitionPart nu p := by
  have hlen : ∀ (M : ℕ) (P : ℕ → Bool) (g : ℕ → ℕ),
      (((List.range M).filter P).map g).length = #{j ∈ range M | P j} := by
    intro M P g
    rw [List.length_map, Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range,
      Multiset.filter_coe, Multiset.coe_card]
    congr 1
    apply List.filter_congr
    intro j _
    simp
  rw [rowWord, hlen, ← Nat.card_Ico]
  congr 1
  ext c
  simp only [mem_filter, mem_range, mem_Ico, decide_eq_true_eq]
  constructor
  · rintro ⟨-, h⟩
    exact mem_cells_youngDiagramOf_sdiff_iff.1 h
  · intro h
    have h' := mem_cells_youngDiagramOf_sdiff_iff.2 h
    exact ⟨lt_sup_snd T h', h'⟩

/-- Each row of the reading word weakly increases. -/
theorem pairwise_rowWord (p : ℕ) :
    (rowWord (SkewFilling.ofSkewSSYT T) p).Pairwise (· ≤ ·) := by
  rw [rowWord, List.pairwise_map]
  refine ((List.pairwise_lt_range).filter _).imp_of_mem fun {c₁ c₂} h₁ h₂ h => ?_
  simp only [List.mem_filter, decide_eq_true_eq] at h₁ h₂
  have h₁' : (p, c₁) ∈ (youngDiagramOf lam).cells \ (youngDiagramOf nu).cells := h₁.2
  have h₂' : (p, c₂) ∈ (youngDiagramOf lam).cells \ (youngDiagramOf nu).cells := h₂.2
  rw [ofSkewSSYT_entry T h₁', ofSkewSSYT_entry T h₂']
  exact entry_mono T (mem_cells_youngDiagramOf_sdiff_iff.1 h₁').1 h.le
    (mem_cells_youngDiagramOf_sdiff_iff.1 h₂').2

/-- The reverse reading word: the rows from the top down, each read from right to left. -/
theorem revReadingWord_eq {r : ℕ} (hlam : ∀ p, r ≤ p → partitionPart lam p = 0) :
    revReadingWord T =
      (List.range r).flatMap fun p => (rowWord (SkewFilling.ofSkewSSYT T) p).reverse := by
  rw [revReadingWord, readingWord_eq_flatMap_rowWord, List.reverse_flatMap, List.reverse_reverse]
  set F := SkewFilling.ofSkewSSYT T
  set R := F.cells.sup Prod.fst + 1
  have hR : ∀ i, R ≤ i → (List.reverse ∘ rowWord F) i = [] := by
    intro i hi
    rw [Function.comp_apply, rowWord_eq_nil fun j hj => ?_, List.reverse_nil]
    have := le_sup (f := Prod.fst) hj
    simp only at this
    omega
  have hr : ∀ i, r ≤ i → (List.reverse ∘ rowWord F) i = [] := by
    intro i hi
    rw [Function.comp_apply, rowWord_eq_nil fun j hj => ?_, List.reverse_nil]
    have := (mem_cells_youngDiagramOf_sdiff_iff (p := i) (c := j)).1 hj
    rw [hlam i hi] at this
    omega
  -- empty lists at the end do not change a concatenation
  have hnil : ∀ (B : ℕ → List ℕ) {M : ℕ}, (∀ i, M ≤ i → B i = []) → ∀ {m : ℕ}, M ≤ m →
      (List.range m).flatMap B = (List.range M).flatMap B := by
    intro B M hB m hm
    induction m with
    | zero => rw [show M = 0 by omega]
    | succ m ih =>
      rcases hm.lt_or_eq with hm | hm
      · rw [List.range_succ, List.flatMap_append, ih (by omega), List.flatMap_singleton,
          hB m (by omega), List.append_nil]
      · rw [hm]
  rw [← hnil _ hR (le_max_left R r), hnil _ hr (le_max_right R r)]
  rfl

/-- The reverse reading word of a tableau of shape `λ/ν` has `|λ| - |ν|` letters. -/
theorem length_revReadingWord_eq_sub {r : ℕ} (hlam : ∀ p, r ≤ p → partitionPart lam p = 0)
    (hnu : ∀ p, r ≤ p → partitionPart nu p = 0) : (revReadingWord T).length = N - b := by
  have hlen : ∀ (B : ℕ → List ℕ) (p : ℕ),
      ((List.range p).flatMap B).length = ∑ i ∈ range p, (B i).length := by
    intro B p
    induction p with
    | zero => simp
    | succ p ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, sum_range_succ]
      simp
  rw [revReadingWord_eq T hlam, hlen]
  simp only [List.length_reverse, length_rowWord]
  rw [sum_tsub_distrib _ fun p _ => partitionPart_le_partitionPart T p,
    sum_partitionPart lam hlam, sum_partitionPart nu hnu]

end ReadingWord

/-! ### LR tableaux and LR arrays -/

section LRTableaux

variable {N a b r : ℕ} {lam : N.Partition} {mu : a.Partition} {nu : b.Partition}
  (T : SkewSemistandardYoungTableau (youngDiagramOf lam) (youngDiagramOf nu))

/-- The lattice condition on the numbers of entries `j` and `j + 1` in the rows of an LR
tableau: the first `p + 1` rows hold at most as many `j + 1`'s as the first `p` rows hold
`j`'s. -/
theorem sum_rowEntryCount_succ_le (hlam : ∀ p, r ≤ p → partitionPart lam p = 0)
    (hlen : (revReadingWord T).length = a) (hT : IsLRTableau mu T) {p : ℕ} (hp : p < r)
    (j : ℕ) :
    ∑ i ∈ range (p + 1), rowEntryCount T i (j + 1) ≤ ∑ i ∈ range p, rowEntryCount T i j := by
  set B : ℕ → List ℕ := fun p => (rowWord (SkewFilling.ofSkewSSYT T) p).reverse with hB
  have hL : revReadingWord T = (List.range r).flatMap B := revReadingWord_eq T hlam
  -- the prefix of the reverse reading word up to the last letter `j + 1` of row `p`
  set P := (List.range p).flatMap B ++ (B p).takeWhile fun y => decide (j + 1 ≤ y)
    with hPdef
  have hP : P <+: revReadingWord T := by
    rw [hL]
    refine List.IsPrefix.trans ?_ (prefix_flatMap_range B (show p + 1 ≤ r by omega))
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (List.prefix_append_right_inj _).2 (List.takeWhile_prefix _)
  have hPlen : P.length ≤ a := hlen ▸ hP.length_le
  have hlat := hT.2.2 P.length hPlen j
  rw [← count_take_eq_card_filter hlen, ← count_take_eq_card_filter hlen,
    ← List.prefix_iff_eq_take.1 hP] at hlat
  have hpw : (B p).Pairwise (· ≥ ·) := List.pairwise_reverse.2 (pairwise_rowWord T p)
  have h0 : ((B p).takeWhile fun y => decide (j + 1 ≤ y)).count j = 0 :=
    List.count_eq_zero.2 fun h => by
      have := List.mem_takeWhile_imp h
      simp at this
  rw [hPdef, List.count_append, List.count_append, count_flatMap_range, count_flatMap_range,
    count_takeWhile_of_pairwise hpw, h0] at hlat
  simp only [hB, List.count_reverse, count_rowWord] at hlat
  rw [sum_range_succ]
  omega

/-- The entries in row `p` of an LR tableau are at most `p`. -/
theorem rowEntryCount_eq_zero_of_lt (hlam : ∀ p, r ≤ p → partitionPart lam p = 0)
    (hlen : (revReadingWord T).length = a) (hT : IsLRTableau mu T) :
    ∀ p q, p < q → rowEntryCount T p q = 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro q hq
  by_cases hp : p < r
  · obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
    have h1 := sum_rowEntryCount_succ_le T hlam hlen hT hp j
    have h2 : ∑ i ∈ range p, rowEntryCount T i j = 0 :=
      sum_eq_zero fun i hi => ih i (mem_range.1 hi) j (by rw [mem_range] at hi; omega)
    rw [sum_range_succ, h2] at h1
    omega
  · simp [rowEntryCount, hlam p (by omega)]

/-- The entries in row `p` of an LR tableau are at most `p`, cell by cell. -/
theorem entry_le_row (hlam : ∀ p, r ≤ p → partitionPart lam p = 0)
    (hlen : (revReadingWord T).length = a) (hT : IsLRTableau mu T) {p c : ℕ}
    (h₁ : partitionPart nu p ≤ c) (h₂ : c < partitionPart lam p) : T p c ≤ p := by
  by_contra h
  have := rowEntryCount_eq_zero_of_lt T hlam hlen hT p (T p c) (by omega)
  rw [rowEntryCount, card_eq_zero, filter_eq_empty_iff] at this
  exact this (mem_Ico.2 ⟨h₁, h₂⟩) rfl

/-- Row `p` of an LR tableau has `λ_p - ν_p` entries, all at most `p`. -/
theorem sum_rowEntryCount_row (hlam : ∀ p, r ≤ p → partitionPart lam p = 0)
    (hlen : (revReadingWord T).length = a) (hT : IsLRTableau mu T) (p : ℕ) :
    ∑ q ∈ range (p + 1), rowEntryCount T p q = partitionPart lam p - partitionPart nu p := by
  simp only [rowEntryCount]
  rw [← card_filter_le_eq_sum (T p) _ p, filter_true_of_mem fun c hc =>
    entry_le_row T hlam hlen hT (mem_Ico.1 hc).1 (mem_Ico.1 hc).2, Nat.card_Ico]

/-- Column strictness of an LR tableau in terms of its numbers of entries: the entries at most
`j` of row `p + 1` sit below the entries less than `j` of row `p` and below `ν`. -/
theorem rowEntryCount_col (hlam : ∀ p, r ≤ p → partitionPart lam p = 0)
    (hlen : (revReadingWord T).length = a) (hT : IsLRTableau mu T) {p : ℕ} {j : ℕ}
    (hj : j ≤ p) :
    partitionPart nu (p + 1) + ∑ t ∈ range (j + 1), rowEntryCount T (p + 1) t ≤
      partitionPart nu p + ∑ t ∈ range j, rowEntryCount T p t := by
  by_contra hcon
  rw [not_le] at hcon
  set c := partitionPart nu p + ∑ t ∈ range j, rowEntryCount T p t with hc
  have hrow1 := sum_rowEntryCount_row T hlam hlen hT (p + 1)
  have hmono : ∑ t ∈ range (j + 1), rowEntryCount T (p + 1) t ≤
      ∑ t ∈ range (p + 1 + 1), rowEntryCount T (p + 1) t :=
    sum_le_sum_of_subset (range_subset_range.2 (by omega))
  have hnu : partitionPart nu (p + 1) ≤ partitionPart nu p :=
    antitone_partitionPart nu (by omega)
  have hlam' : partitionPart lam (p + 1) ≤ partitionPart lam p :=
    antitone_partitionPart lam (by omega)
  have hle1 := partitionPart_le_partitionPart T (p + 1)
  have hc1 : partitionPart nu (p + 1) ≤ c := by omega
  have hc2 : c < partitionPart lam (p + 1) := by omega
  have hT1 : T (p + 1) c ≤ j := (entry_le_iff T hc1 hc2).2 hcon
  have hlt : T p c < T (p + 1) c :=
    T.col_strict' (Nat.lt_succ_self p) ((mem_youngDiagramOf_iff _ _).2 hc2)
      (by rw [mem_youngDiagramOf_iff]; dsimp only; omega)
  rcases j with _ | j
  · omega
  · have := (entry_le_iff T (q := j) (by omega : partitionPart nu p ≤ c) (by omega)).1
      (by omega)
    omega

/-- The numbers of entries of an LR tableau form an LR array. -/
theorem isLRArray_rowEntryCount (hlam : ∀ p, r ≤ p → partitionPart lam p = 0)
    (hlen : (revReadingWord T).length = a) (hT : IsLRTableau mu T) :
    IsLRArray r (partitionPart lam) (partitionPart mu) (partitionPart nu)
      fun p q => (rowEntryCount T p q : ℤ) where
  nonneg p q := Int.natCast_nonneg _
  support p q h := by
    rcases h with h | h
    · simp [rowEntryCount, hlam p h]
    · exact_mod_cast rowEntryCount_eq_zero_of_lt T hlam hlen hT p q h
  row p _ := by
    have := sum_rowEntryCount_row T hlam hlen hT p
    have := partitionPart_le_partitionPart T p
    rw [← Nat.cast_sum]
    omega
  content q _ := by
    rw [← Nat.cast_sum, ← content_eq_sum_rowEntryCount T hlam, hT.1 q]
  col p hp j hj := by exact_mod_cast rowEntryCount_col T hlam hlen hT hj
  lattice p hp j _ := by exact_mod_cast sum_rowEntryCount_succ_le T hlam hlen hT hp j

end LRTableaux

/-! ### The LR tableau of an LR array -/

section TabOfArray

variable {N a b r : ℕ} {lam : N.Partition} {mu : a.Partition} {nu : b.Partition}
  {x : ℕ → ℕ → ℤ}

/-- The blocks of row `p` of an LR array end at `λ_p`. -/
theorem blockStart_toNat_row (hx : IsLRArray r (partitionPart lam) (partitionPart mu)
    (partitionPart nu) x) {p : ℕ} (hp : p < r) :
    blockStart (partitionPart nu) (fun p q => (x p q).toNat) p (p + 1) =
      partitionPart lam p := by
  have h := hx.row p hp
  rw [← sum_congr rfl fun q _ => Int.toNat_of_nonneg (hx.nonneg p q), ← Nat.cast_sum] at h
  rw [blockStart]
  exact_mod_cast h

/-- Column strictness of an LR array, in terms of the blocks of its rows. -/
theorem blockStart_toNat_col (hx : IsLRArray r (partitionPart lam) (partitionPart mu)
    (partitionPart nu) x) {p : ℕ} (hp : p + 1 < r) {j : ℕ} (hj : j ≤ p) :
    blockStart (partitionPart nu) (fun p q => (x p q).toNat) (p + 1) (j + 1) ≤
      blockStart (partitionPart nu) (fun p q => (x p q).toNat) p j := by
  have h := hx.col p hp j hj
  rw [← sum_congr rfl fun q _ => Int.toNat_of_nonneg (hx.nonneg (p + 1) q),
    ← sum_congr rfl fun q _ => Int.toNat_of_nonneg (hx.nonneg p q), ← Nat.cast_sum,
    ← Nat.cast_sum] at h
  simp only [blockStart]
  exact_mod_cast h

/-- An LR array of type `(r, λ, μ, ν)` forces `ν ⊆ λ`. -/
theorem partitionPart_le_of_isLRArray
    (hx : IsLRArray r (partitionPart lam) (partitionPart mu) (partitionPart nu) x)
    (hnu : ∀ p, r ≤ p → partitionPart nu p = 0) (p : ℕ) :
    partitionPart nu p ≤ partitionPart lam p := by
  by_cases hp : p < r
  · have := blockStart_toNat_row hx hp
    rw [blockStart] at this
    omega
  · rw [hnu p (by omega)]
    exact Nat.zero_le _

/-- The semistandard tableau of shape `λ/ν` whose row `p` holds `x p q` entries `q`, for an LR
array `x`: row `p` is filled, from left to right, with `x p 0` zeros, `x p 1` ones, …. -/
def tabOfArray (hx : IsLRArray r (partitionPart lam) (partitionPart mu) (partitionPart nu) x)
    (hlam : ∀ p, r ≤ p → partitionPart lam p = 0)
    (hnu : ∀ p, r ≤ p → partitionPart nu p = 0) :
    SkewSemistandardYoungTableau (youngDiagramOf lam) (youngDiagramOf nu) where
  inner_le := (forall_partitionPart_le_iff_youngDiagramOf_le nu lam).1
    (partitionPart_le_of_isLRArray hx hnu)
  entry := tabOfArrayEntry (partitionPart lam) (partitionPart nu) fun p q => (x p q).toNat
  row_weak' := by
    intro i j₁ j₂ hj h₂ h₁
    rw [mem_youngDiagramOf_iff] at h₂ h₁
    exact tabOfArrayEntry_mono (not_lt.1 h₁) hj.le h₂
  col_strict' := by
    intro i₁ i₂ j hi h₂ h₁
    rw [mem_youngDiagramOf_iff] at h₂ h₁
    dsimp only at h₂ h₁
    rw [not_lt] at h₁
    obtain ⟨k, rfl⟩ : ∃ k, i₂ = i₁ + 1 + k := ⟨i₂ - (i₁ + 1), by omega⟩
    have hr : ∀ i, j < partitionPart lam i → i < r := fun i hi' => by
      by_contra h
      rw [hlam i (by omega)] at hi'
      omega
    induction k with
    | zero =>
      exact tabOfArrayEntry_lt_succ (fun j' hj' => blockStart_toNat_col hx (hr _ h₂) hj') h₁ h₂
        (antitone_partitionPart lam (by omega)) (antitone_partitionPart nu (by omega))
    | succ k ih =>
      have hl : partitionPart lam (i₁ + 1 + (k + 1)) ≤ partitionPart lam (i₁ + 1 + k) :=
        antitone_partitionPart lam (by omega)
      refine (ih (by omega) (lt_of_lt_of_le h₂ hl)).trans ?_
      have h' := tabOfArrayEntry_lt_succ (lamf := partitionPart lam) (p := i₁ + 1 + k) (c := j)
        (fun j' hj' => blockStart_toNat_col hx (by have := hr _ h₂; omega) hj')
        ((antitone_partitionPart nu (by omega)).trans h₁) (by simpa [add_assoc] using h₂)
        (antitone_partitionPart lam (by omega)) (antitone_partitionPart nu (by omega))
      simpa [add_assoc] using h'
  zeros' := by
    intro i j h
    show tabOfArrayEntry _ _ _ i j = 0
    rw [tabOfArrayEntry, if_neg]
    rintro ⟨h1, h2⟩
    rcases h with h | h <;> rw [mem_youngDiagramOf_iff] at h <;> dsimp only at h <;> omega

/-- The tableau of an LR array `x` has `x p q` entries `q` in row `p`. -/
theorem rowEntryCount_tabOfArray (hx : IsLRArray r (partitionPart lam) (partitionPart mu)
    (partitionPart nu) x) (hlam : ∀ p, r ≤ p → partitionPart lam p = 0)
    (hnu : ∀ p, r ≤ p → partitionPart nu p = 0) (p q : ℕ) :
    (rowEntryCount (tabOfArray hx hlam hnu) p q : ℤ) = x p q := by
  by_cases hp : p < r
  · have h := card_filter_tabOfArrayEntry_eq (q := q) (blockStart_toNat_row hx hp)
    rw [rowEntryCount]
    change (#{c ∈ Ico _ _ | tabOfArrayEntry _ _ _ p c = q} : ℤ) = x p q
    rw [h]
    split_ifs with hq
    · exact Int.toNat_of_nonneg (hx.nonneg p q)
    · rw [hx.support p q (Or.inr (by omega))]
      rfl
  · rw [hx.support p q (Or.inl (by omega))]
    simp [rowEntryCount, hlam p (by omega)]

/-- The tableau of an LR array of type `(r, λ, μ, ν)` has type `μ`. -/
theorem content_tabOfArray (hx : IsLRArray r (partitionPart lam) (partitionPart mu)
    (partitionPart nu) x) (hlam : ∀ p, r ≤ p → partitionPart lam p = 0)
    (hmu : ∀ p, r ≤ p → partitionPart mu p = 0) (hnu : ∀ p, r ≤ p → partitionPart nu p = 0)
    (k : ℕ) : (tabOfArray hx hlam hnu).content k = partitionPart mu k := by
  rw [content_eq_sum_rowEntryCount _ hlam]
  by_cases hk : k < r
  · have := hx.content k hk
    rw [← sum_congr rfl fun p _ => rowEntryCount_tabOfArray hx hlam hnu p k,
      ← Nat.cast_sum] at this
    exact_mod_cast this
  · rw [hmu k (by omega)]
    refine sum_eq_zero fun p hp => ?_
    have := rowEntryCount_tabOfArray hx hlam hnu p k
    rw [hx.support p k (Or.inr (by rw [mem_range] at hp; omega))] at this
    exact_mod_cast this

/-- The tableau of an LR array is a Littlewood-Richardson tableau: any prefix of its reverse
reading word lies between the first `p` rows and the first `p + 1` rows, so the lattice
condition of the array bounds its letters. -/
theorem isLRTableau_tabOfArray (hx : IsLRArray r (partitionPart lam) (partitionPart mu)
    (partitionPart nu) x) (hlam : ∀ p, r ≤ p → partitionPart lam p = 0)
    (hmu : ∀ p, r ≤ p → partitionPart mu p = 0) (hnu : ∀ p, r ≤ p → partitionPart nu p = 0)
    (hsize : N = a + b) : IsLRTableau mu (tabOfArray hx hlam hnu) := by
  set T := tabOfArray hx hlam hnu
  set B : ℕ → List ℕ := fun p => (rowWord (SkewFilling.ofSkewSSYT T) p).reverse with hB
  have hL : revReadingWord T = (List.range r).flatMap B := revReadingWord_eq T hlam
  have hlen : (revReadingWord T).length = a := by
    rw [length_revReadingWord_eq_sub T hlam hnu]
    omega
  have hcount : ∀ p q, (B p).count q = (x p q).toNat := by
    intro p q
    rw [hB, List.count_reverse, count_rowWord, ← rowEntryCount_tabOfArray hx hlam hnu p q,
      Int.toNat_natCast]
  have hcont := content_tabOfArray hx hlam hmu hnu
  refine ⟨hcont, fun i => ?_, fun j hj i => ?_⟩
  · simp only
    rw [← count_eq_card_filter hlen, hL, count_flatMap_range, ← hcont i,
      content_eq_sum_rowEntryCount _ hlam]
    refine sum_congr rfl fun p _ => ?_
    rw [hcount, ← rowEntryCount_tabOfArray hx hlam hnu p i, Int.toNat_natCast]
  · simp only
    rw [← count_take_eq_card_filter hlen, ← count_take_eq_card_filter hlen]
    have hP : (revReadingWord T).take j <+: (List.range r).flatMap B :=
      hL ▸ List.take_prefix _ _
    rcases exists_prefix_between B hP with h | ⟨p, hp, h1, h2⟩
    · rw [h]
      simp
    · refine (h2.count_le _).trans (le_trans ?_ (h1.count_le _))
      rw [count_flatMap_range, count_flatMap_range]
      simp only [hcount]
      by_cases hip : i < p
      · have := hx.lattice p hp i hip
        rw [← sum_congr rfl fun t _ => Int.toNat_of_nonneg (hx.nonneg t (i + 1)),
          ← sum_congr rfl fun t _ => Int.toNat_of_nonneg (hx.nonneg t i), ← Nat.cast_sum,
          ← Nat.cast_sum] at this
        exact_mod_cast this
      · rw [sum_eq_zero fun t ht => ?_]
        · exact Nat.zero_le _
        · rw [hx.support t (i + 1) (Or.inr (by rw [mem_range] at ht; omega))]
          rfl

end TabOfArray

/-! ### LR tableaux, LR arrays and BZ patterns -/

section Equiv

variable {N a b r : ℕ} {lam : N.Partition} {mu : a.Partition} {nu : b.Partition}

/-- The reverse reading word of a tableau of shape `λ/ν` has `|μ|` letters when
`|λ| = |μ| + |ν|`. -/
theorem length_revReadingWord_eq (T : SkewSemistandardYoungTableau (youngDiagramOf lam)
    (youngDiagramOf nu)) (hlam : ∀ p, r ≤ p → partitionPart lam p = 0)
    (hnu : ∀ p, r ≤ p → partitionPart nu p = 0) (hsize : N = a + b) :
    (revReadingWord T).length = a := by
  rw [length_revReadingWord_eq_sub T hlam hnu]
  omega

/-- An LR tableau is the tableau of its numbers of entries. -/
theorem tabOfArray_rowEntryCount (T : SkewSemistandardYoungTableau (youngDiagramOf lam)
    (youngDiagramOf nu)) (hT : IsLRTableau mu T)
    (hlam : ∀ p, r ≤ p → partitionPart lam p = 0) (hnu : ∀ p, r ≤ p → partitionPart nu p = 0)
    (hlen : (revReadingWord T).length = a) :
    tabOfArray (isLRArray_rowEntryCount T hlam hlen hT) hlam hnu = T := by
  apply DFunLike.coe_injective
  funext p c
  change tabOfArrayEntry (partitionPart lam) (partitionPart nu)
    (fun p q => ((rowEntryCount T p q : ℤ)).toNat) p c = T p c
  simp only [Int.toNat_natCast]
  unfold tabOfArrayEntry
  split_ifs with hc
  · rw [← card_range (T p c)]
    congr 1
    ext q
    simp only [mem_filter, mem_range, blockStart]
    rw [← not_lt, ← entry_le_iff T hc.1 hc.2, not_le]
    have := entry_le_row T hlam hlen hT hc.1 hc.2
    omega
  · symm
    apply T.zeros'
    rcases not_and_or.1 hc with h | h
    · exact Or.inr ((mem_youngDiagramOf_iff _ _).2 (by dsimp only; omega))
    · exact Or.inl (by rw [mem_youngDiagramOf_iff]; dsimp only; omega)

/-- LR tableaux of shape `λ/ν` and type `μ` correspond to LR arrays of type `(r, λ, μ, ν)`, by
their numbers of entries in each row. -/
def lrTableauEquiv (hlam : ∀ p, r ≤ p → partitionPart lam p = 0)
    (hmu : ∀ p, r ≤ p → partitionPart mu p = 0) (hnu : ∀ p, r ≤ p → partitionPart nu p = 0)
    (hsize : N = a + b) :
    {T : SkewSemistandardYoungTableau (youngDiagramOf lam) (youngDiagramOf nu) //
        IsLRTableau mu T} ≃
      {x // IsLRArray r (partitionPart lam) (partitionPart mu) (partitionPart nu) x} where
  toFun T := ⟨fun p q => rowEntryCount T.1 p q,
    isLRArray_rowEntryCount T.1 hlam (length_revReadingWord_eq T.1 hlam hnu hsize) T.2⟩
  invFun x := ⟨tabOfArray x.2 hlam hnu, isLRTableau_tabOfArray x.2 hlam hmu hnu hsize⟩
  left_inv T := Subtype.ext
    (tabOfArray_rowEntryCount T.1 T.2 hlam hnu (length_revReadingWord_eq T.1 hlam hnu hsize))
  right_inv x := Subtype.ext
    (funext fun p => funext fun q => rowEntryCount_tabOfArray x.2 hlam hnu p q)

end Equiv

/-- Theorem A1.3.11 (p. 437): for partitions `λ`, `μ`, `ν` with at most `r` parts and
`|λ| = |μ| + |ν|`, the Littlewood-Richardson coefficient `c^λ_{μν}` is the number of
Berenstein-Zelevinsky patterns of type `(r, l, m, n)`, with `l`, `m`, `n` given by (A1.151); in
particular there are finitely many such patterns. The book states it without proof
(Berenstein-Zelevinsky). The vectors are indexed by the book's `1, …, r - 1`, and the pattern by
`{(i, j, k) : 0 ≤ i, j, k < r, i + j + k = r}`, with the line directions of `IsBZPattern`. -/
@[enumerative_combinatorics "thm_7A1_3_11"]
theorem lrCoeff_eq_card_isBZPattern {N a b r : ℕ} (lam : N.Partition) (mu : a.Partition)
    (nu : b.Partition) (hlam : lam.parts.card ≤ r) (hmu : mu.parts.card ≤ r)
    (hnu : nu.parts.card ≤ r) (h : N = a + b) :
    lrCoeff (youngDiagramOf lam) (youngDiagramOf mu) (youngDiagramOf nu) =
        Nat.card {y // IsBZPattern r (bzL r lam) (bzM mu) (bzM nu) y} ∧
      Finite {y // IsBZPattern r (bzL r lam) (bzM mu) (bzM nu) y} := by
  have hlam0 : ∀ p, r ≤ p → partitionPart lam p = 0 := fun p hp =>
    partitionPart_eq_zero lam (hlam.trans hp)
  have hmu0 : ∀ p, r ≤ p → partitionPart mu p = 0 := fun p hp =>
    partitionPart_eq_zero mu (hmu.trans hp)
  have hnu0 : ∀ p, r ≤ p → partitionPart nu p = 0 := fun p hp =>
    partitionPart_eq_zero nu (hnu.trans hp)
  have hl : ∀ c, 1 ≤ c → c < r →
      (bzL r lam (r - c) : ℤ) = partitionPart lam (c - 1) - partitionPart lam c := by
    intro c hc hcr
    rw [bzL, show r - (r - c) - 1 = c - 1 by omega, show r - (r - c) = c by omega,
      Nat.cast_sub (antitone_partitionPart lam (by omega))]
  have hm : ∀ c, 1 ≤ c → c < r →
      (bzM mu (r - c) : ℤ) = partitionPart mu (r - c - 1) - partitionPart mu (r - c) := by
    intro c hc hcr
    rw [bzM, Nat.cast_sub (antitone_partitionPart mu (by omega))]
  have hn : ∀ c, 1 ≤ c → c < r →
      (bzM nu (r - c) : ℤ) = partitionPart nu (r - c - 1) - partitionPart nu (r - c) := by
    intro c hc hcr
    rw [bzM, Nat.cast_sub (antitone_partitionPart nu (by omega))]
  have hsum : ∑ p ∈ range r, (partitionPart lam p : ℤ) =
      ∑ p ∈ range r, (partitionPart mu p : ℤ) + ∑ p ∈ range r, (partitionPart nu p : ℤ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, sum_partitionPart lam hlam0,
      sum_partitionPart mu hmu0, sum_partitionPart nu hnu0, h]
    push_cast
    ring
  have := finite_isLRArray (r := r) (lam := partitionPart lam) (mu := partitionPart mu)
    (nu := partitionPart nu)
  refine ⟨?_, Finite.of_equiv _ (lrArrayEquiv hl hm hn hsum)⟩
  rw [lrCoeff_comm, lrCoeff_eq_card_isLRTableau mu,
    Nat.card_congr ((lrTableauEquiv hlam0 hmu0 hnu0 h).trans (lrArrayEquiv hl hm hn hsum))]

end

end EnumerativeCombinatorics
